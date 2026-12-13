"""A made mainnet chain that locks CSV in and then passes the CSV timeout (issue 288).

Usage:
  python3 -I scripts/made_signalling_chain.py OUTPUT_FILE [LAST]

The chain starts at the mainnet genesis block and holds the blocks up to height LAST (default
40,320). It is valid only with `check_pow` false: no block has a proof of work. The script builds
it in about a second, so no fixture file is committed. The output has the format of `blocks.bin`
of scripts/fetch_blocks.py: for each block the height and the length as 4-byte little-endian
integers, then the block.

Each block after the genesis block is fixed:

- The header has version 0x20000001: the top bits 001 of BIP 9 and bit 0, the CSV bit, so every
  block signals CSV. It has the hash of the block below, the Merkle root of its one transaction,
  the time below, nonce 0, and the nBits that GetNextWorkRequired gives. That is 0x1e0ffff0, the
  nBits of the genesis block, below height 240. At the retarget at 240 the spacing of 240 seconds
  is above the target spacing of 60 seconds, so the new target is above the proof-of-work limit
  and is the limit, 0x1e0fffff. It stays the limit at each later retarget, because the spacing
  never falls below 60 seconds (src/pow.cpp, lines 50 to 72, and src/dogecoin.cpp, lines 41 to 87).
- The one transaction is the coinbase of scripts/made_chain.py: its input script pushes the height,
  so no two coinbases have one transaction ID, and its output pays 1 DOGE.

The periods of 10,080 blocks end at the boundaries 10,079, 20,159, 30,239 and 40,319. Every block
of a period has a time 240 seconds after the block below, and the first block of a period can jump:

- Period 0, heights 1 to 10,079: from the genesis time. The median time past of 10,079 is below
  the CSV start, 2016-05-01, so CSV is DEFINED there.
- Periods 1 and 2, heights 10,080 to 30,239: from 1,000 seconds after the CSV start. Both medians
  are in the window. CSV is STARTED at 20,159, and every block of period 2 signals, so it is
  LOCKED_IN at 30,239.
- Period 3, heights 30,240 to 40,319: from 1,000 seconds after the CSV timeout, 2017-05-01. CSV goes
  from LOCKED_IN to ACTIVE at 40,319. SegWit is DEFINED below its start time and FAILED at 40,319.

So a block at 40,320 reads the state ACTIVE. Core's GetStateFor gives these states
(src/versionbits.cpp, lines 24 to 106). The shortcut of design record 0010, section 4, gives
FAILED at 40,319.

All citations refer to Dogecoin Core at e0a1c157791544e818c901bd9341896965afbf9d.
"""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import made_chain  # noqa: E402
import campaign_node_blocks  # noqa: E402

PERIOD = 10080
CSV_START = 1462060800
CSV_TIMEOUT = 1493596800
VERSION = 0x20000001
BITS_GENESIS = 0x1e0ffff0
BITS_LIMIT = 0x1e0fffff
SPACING = 240
DEFAULT_LAST = 4 * PERIOD
# The states that GetStateFor gives for the block after each boundary, derived above.
STATES = {
    PERIOD - 1: {'csv': 'defined', 'segwit': 'defined'},
    2 * PERIOD - 1: {'csv': 'started', 'segwit': 'defined'},
    3 * PERIOD - 1: {'csv': 'locked_in', 'segwit': 'defined'},
    4 * PERIOD - 1: {'csv': 'active', 'segwit': 'failed'},
}


def time_at(height: int) -> int:
    if height < PERIOD:
        return made_chain.GENESIS_TIME + SPACING * height
    if height < 3 * PERIOD:
        return CSV_START + 1000 + SPACING * (height - PERIOD)
    return CSV_TIMEOUT + 1000 + SPACING * (height - 3 * PERIOD)


def bits_at(height: int) -> int:
    return BITS_GENESIS if height < 240 else BITS_LIMIT


def block(height: int, prev: bytes) -> bytes:
    """The block at `height` above the block whose hash is `prev`, in internal byte order."""
    coinbase = made_chain.coinbase(height)
    header = (VERSION.to_bytes(4, 'little') + prev + made_chain.sha256d(coinbase)
              + time_at(height).to_bytes(4, 'little') + bits_at(height).to_bytes(4, 'little') + bytes(4))
    return header + b'\x01' + coinbase


def blocks(last: int = DEFAULT_LAST) -> list[bytes]:
    """The blocks from the genesis block to `last`."""
    chain = [campaign_node_blocks.genesis('mainnet')]
    for height in range(1, last + 1):
        chain.append(block(height, made_chain.sha256d(chain[-1][:80])))
    return chain


def entry(height: int, raw: bytes) -> dict:
    """The `chain` entry of `block.validate` for a block: its height, time, bits and version."""
    return {'height': height, 'time': int.from_bytes(raw[68:72], 'little'),
            'bits': int.from_bytes(raw[72:76], 'little'), 'version': int.from_bytes(raw[:4], 'little')}


def write(path: pathlib.Path, chain: list[bytes]) -> None:
    with open(path, 'wb') as out:
        for height, raw in enumerate(chain):
            out.write(height.to_bytes(4, 'little') + len(raw).to_bytes(4, 'little') + raw)


def main(argv: list[str]) -> int:
    if len(argv) not in (2, 3):
        print(__doc__, file=sys.stderr)
        return 2
    write(pathlib.Path(argv[1]), blocks(int(argv[2]) if len(argv) == 3 else DEFAULT_LAST))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
