"""The request domain of the rejection search, and a sweep of its requests without either program.

The rejection search of design record 0013 sends requests of six operations to the oracle and to the
Core harness: `block.validate`, `block.header_sequence`, `block.check`, `block.contextual_check_body`,
`block.contextual_check` and `tx.check`. The search compares the two responses. A request that one
program refuses as a request, or that ends in a documented adapter error, has no verdict to compare,
so the search reports it as a candidate. Such a request is a fault of the generator, not of a program.

`faults(request)` lists each condition of the request domain that a request breaks. A condition is in
`CONDITIONS` only with its source: a section of `docs/oracle.md`, or the line of the oracle's adapter or
of the harness that gives the error. The domain is the intersection of the two programs' domains: an
argument that only one program reads, such as `coins_in_memory`, is outside it.

The checker decides each condition from the request alone, with the files that it names. It does not
decide a condition that depends on a verdict of a program, such as the link of a block to the last
accepted block, and it does not run a check of consensus. `docs/campaign.md` lists these limits.
A request of another operation, or one that the checker cannot read, is a fault, not a pass.

`python3 -I scripts/request_domain.py sweep` makes the cases of the rejection search for a seed, as
`campaign.py run --campaign rejection` makes them, with the signer and the derived states but without
either program. It checks each request and each R4 and R3 twin. It fails on a request fault, and on an
exception of generation other than the skips that `make_cases` counts.
"""

import argparse
import collections
import decimal
import hashlib
import json
import mmap
import os
import pathlib
import struct
import sys
import time
import traceback

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))

import fetch_blocks  # noqa: E402
from fetch_blocks import CHECKPOINTS, MAX_SIZE, FetchError, Reader, sha256d  # noqa: E402

V = 'harness/core/core_block_validate.inc'
H = 'harness/core/core_oracle.cpp'
VL = 'DogeLib/Block/Exports/Validate.lean'
OL = 'DogeLib/Block/Exports/Oracle.lean'
SL = 'DogeLib/Block/Exports/Snapshot.lean'
DOC = 'docs/oracle.md'

# Each condition of the domain, with its source. A fault message starts with the name of its condition.
CONDITIONS = {
    'operation': 'the six operations of the rejection search (scripts/campaign_blocks.py, `build`); '
                 'another operation is outside the checker',
    'unchecked': 'a request that the checker cannot decide is a fault, not a pass',
    'object': f'{DOC}#requests: a request is one JSON object',
    'unknown-argument': f'{DOC}#requests: a field that the operation does not read is a request error; '
                        f'{H}:338-345 (`checkArgs`)',
    'missing-argument': f'{DOC}#operations: the required arguments; {H}:138 (`missing argument`)',
    'mode': f'{OL}:91-95 (`argMode`); {H}:385-392 (`headerStreamVersion`)',
    'boolean': f'{DOC}#requests, type Boolean; {H}:366-371 (`argBool`)',
    'adjusted-time': f'{DOC}#requests, type signed `adjusted_time`; {VL}:323; {OL}:233; {V}:606',
    'network': f'{DOC}#requests, type Network; {H}:373-382 (`selectWorkNetwork`)',
    'bytes': f'{DOC}#requests, type Bytes; {H}:150-162 (`argHex`)',
    'read': f'{DOC}#errors: kind `read` and `trailing_bytes`, as Core\'s stream reads the bytes '
            '(src/primitives/transaction.h, lines 211 to 243, src/primitives/block.h, lines 36 to 49, and '
            'src/auxpow.h at e0a1c157)',
    # block.validate
    'coins-source': f'{DOC}#block-validation: exactly one of `coins` and `coins_file`, and `coins_file` needs '
                    f'`blocks_file`; {SL}:291; {V}:594',
    'blocks-source': f'{DOC}#block-validation: exactly one of `blocks_hex` and `blocks_file`; {V}:581-586',
    'path': f'{VL}:545; {SL}:292-293; {V}:593-595: `blocks_file` and `coins_file` are strings',
    'chain-entry': f'{DOC}#block-validation: each entry `{{height, time, bits}}`, with `version` in '
                   f'`block.validate` alone; {VL}:173-182; {V}:619-631; {H}:1091-1096, 1217-1223',
    'chain-height': f'{DOC}#block-validation and #contextual-block-body: a predecessor at height 2,147,483,646 '
                    f'or above is a request error; {V}:631 (0 to 2147483645); {OL}:346-347; {H}:1094, 1221',
    'chain-heights': f'{DOC}#work-arguments: adjacent heights differ by one; {V}:634-635; {H}:1097, 1224; '
                     'DogeLib/Work/NextWork.lean:59-67 (`inconsistentHeights`)',
    'median-view': f'{DOC}#contextual-header-validation: the view holds min(11, predecessor height + 1) entries; '
                   f'{V}:735; {H}:1249-1250',
    'boundary-view': f'{DOC}#contextual-block-body: the chain reaches the aligned version-bits boundary and its '
                     f'predecessors; {V}:737-738; {OL}:350-360; {H}:1115-1121',
    'csv-gap': f'{DOC}#contextual-block-body: a boundary in the case-3 gap of CSV is an adapter error; '
               f'{OL}:430, 484 (`versionBitsGapError`); {H}:1129-1133',
    'csv-window': f'{DOC}#the-csv-window: the chain reaches the base and its ten predecessors, or height 0 for the '
                  f'null base, and every entry above the base has a version; a short history needs the CSV timeout; '
                  f'{VL}:184-297; {V}:715-764',
    'bip34-ancestor': f'{DOC}#block-validation: a hash exactly when the predecessor is at or above 1,034,383, and '
                      f'the previous hash of the first block at that height; {VL}:327-334, 387-388; {V}:651-654, 844-845',
    'coins': f'{DOC}#block-validation: each entry `{{txid_hex, coinbase, height, outputs}}`, each output '
             f'`{{n, value, script_hex}}`; {VL}:81-107; {V}:466-497',
    'coin-output-index': f'{DOC}#block-validation: `n` below 1,048,576, once in an entry; {VL}:97-98; {V}:488-489',
    'coin-value': f'{DOC}#the-arithmetic-domain: a supplied value above MAX_MONEY is the error '
                  f'`coin_value_out_of_range`; {VL}:101; {V}:492',
    'coin-spendable': f'{DOC}#block-validation: a script that Core\'s `IsUnspendable` rejects is a request error; '
                      f'{VL}:103-104; {V}:494-496',
    'coin-txid': f'{DOC}#block-validation: a transaction ID occurs once; {VL}:115; {V}:500',
    'version-bits-heights': f'{VL}:309-316; {V}:450-462: heights from 0 to 2147483646 in increasing order. '
                            f'A height of the predecessor reads its view before the first block ({VL}:300-306, 347; '
                            f'{V}:766-768, 787)',
    'genesis': f'{DOC}#block-validation: the genesis block is valid only as the first block of an empty chain; '
               f'{DOC}#errors-1 (`genesis_after_start`, `no_predecessor`); {VL}:380-383; {V}:840-842',
    'link': f'{DOC}#block-validation: each block extends the supplied predecessor or an earlier block; '
            f'{DOC}#errors-1 (`not_linked`); {VL}:384-392',
    'blocks-file': f'{DOC}#blocks-from-a-file: the format, a length at most 33,554,432 bytes, and the height of '
                   f'each record; {VL}:498-528; {V}:797-810',
    'coins-file': f'{DOC}#coin-set-snapshots: the checks of a snapshot, in the order of its table',
    'no-coinbase': 'DogeLib/Block/ContextualBody.lean:120-121, 171-177: a block with no coinbase input after the '
                   'finality check is the adapter error `no_coinbase`',
    # block.header_sequence
    'sequence-arrays': f'{DOC}#header-sequence-validation: each array has at most 4096 members; {OL}:269-273; '
                       f'{H}:549-551',
    'index-entry': f'{DOC}#header-sequence-validation: the fields of an index entry; {OL}:239-256; {H}:560-582',
    'index-hash': f'{DOC}#header-sequence-validation: duplicate index keys are request errors; {OL}:275-276; '
                  f'{H}:570',
    'well-formed': f'{DOC}#header-sequence-validation: indices that `checkWellFormed` rejects are request errors; '
                   f'DogeLib/Block/HeaderSequence.lean:164-184; {H}:585-609',
    'header-size': f'{DOC}#header-sequence-validation: each full header at most 1 MiB, together at most 16 MiB; '
                   f'{OL}:283-287; {H}:614-622',
    # block.contextual_check
    'header-bytes': f'{DOC}#contextual-header-validation: exactly 80 bytes; {OL}:209-212; {H}:1232',
    'checkpoints': f'{DOC}#contextual-header-validation: heights of the network\'s checkpoint table; '
                   f'{OL}:217-223; {H}:1237-1247; scripts/fetch_blocks.py `CHECKPOINTS`',
    'retarget-view': f'{DOC}#contextual-header-validation: the ancestors that next-work selection needs; '
                     f'{H}:466-482 (`checkWorkHistory`); DogeLib/Work/NextWork.lean:69-77',
}

INT64_MIN, INT64_MAX = -2**63, 2**63 - 1
MAX_MONEY = 10_000_000_000 * 100_000_000        # src/amount.h, as in scripts/oracle_block_check.py
MAX_SCRIPT_SIZE = 10000                          # src/script/script.h
OP_RETURN = 0x6a
BIP34_HEIGHT = 1034383                           # src/chainparams.cpp, mainnet
PERIOD = 10080                                   # nMinerConfirmationWindow of mainnet
CSV_START, CSV_TIMEOUT = 1462060800, 1493596800  # harness/core/core_oracle.cpp, lines 1127 and 1131
AUXPOW_BIT = 0x100                               # the AuxPoW flag of the version, src/primitives/pureheader.h
GENESIS = {                                      # DogeLib/Block/HeaderSequence.lean, lines 128 to 131
    'mainnet': '1a91e3dace36e2be3bf030a65679fe821aa1d6ef92e7c9902eb318182c355691',
    'testnet': 'bb0a78264637406b6360aad926284d544d7049f45189db5664f3c4d07350559e',
    'regtest': '3d2160a3b5dc4a9d62e7e66a295f70313ac808440ef7400d6c0772171ce973a5',
}
OPERATIONS = ('block.validate', 'block.header_sequence', 'block.check', 'block.contextual_check_body',
              'block.contextual_check', 'tx.check')


class Fault(Exception):
    """One broken condition. `faults` stops a request's checks at the first fault that hides the rest."""

    def __init__(self, condition: str, detail: str):
        assert condition in CONDITIONS, condition
        super().__init__(f'{condition}: {detail}')
        self.condition = condition


def condition_of(message: str) -> str:
    return message.split(':', 1)[0]


# ---------------------------------------------------------------------------
# Argument types (docs/oracle.md, Requests)


def show(value) -> str:
    """A value for a message. A number that `load` read keeps its exact decimal text."""
    if isinstance(value, decimal.Decimal):
        return str(value)
    return json.dumps(value, default=str)


def load(text: str):
    """One request of JSON text. A number with a fraction or an exponent becomes an exact `Decimal`, so
    that `9007199254740992.5` stays a fraction (docs/oracle.md, Requests: each notation of an integer value
    is accepted, and `adjusted_time` is checked exactly without floating-point conversion). `NaN` and
    `Infinity` are not JSON, and raise ValueError."""
    def constant(name):
        raise ValueError(f'{name} is not a JSON number')
    return json.loads(text, parse_float=decimal.Decimal, parse_constant=constant)


def is_integer(value) -> bool:
    """A number with an integer value: `5`, `5.0`, `5e0` and `50e-1` are all 5 (docs/oracle.md, type u32)."""
    if isinstance(value, bool):
        return False
    if isinstance(value, decimal.Decimal):
        return value.is_finite() and value == value.to_integral_value()
    return isinstance(value, int) or (isinstance(value, float) and value.is_integer())


def in_range(value, low: int, high: int) -> bool:
    """An integer value from `low` to `high`. The range test comes before any conversion to `int`."""
    return is_integer(value) and low <= value <= high


def integer(args: dict, key: str, low: int, high: int, condition: str) -> int:
    value = args[key]
    if not in_range(value, low, high):
        raise Fault(condition, f'{key} must be an integer from {low} to {high}, not {show(value)[:40]}')
    return int(value)


def hex_bytes(value, key: str, length: int | None = None, condition: str = 'bytes') -> bytes:
    """Bytes: hexadecimal digits, two per byte, upper or lower case."""
    if not isinstance(value, str) or len(value) % 2 or not all(c in '0123456789abcdefABCDEF' for c in value):
        raise Fault(condition, f'{key} must be hexadecimal digits, two per byte')
    data = bytes.fromhex(value)
    if length is not None and len(data) != length:
        raise Fault(condition, f'{key} must contain exactly {length} bytes, not {len(data)}')
    return data


def arguments(req: dict, required: tuple, optional: tuple = ()):
    for key in req:
        if key not in required and key not in optional and key not in ('op', 'id'):
            raise Fault('unknown-argument', f'{key} for operation {req["op"]}')
    for key in required:
        if key not in req:
            raise Fault('missing-argument', key)


def boolean(req: dict, key: str) -> bool:
    if not isinstance(req[key], bool):
        raise Fault('boolean', f'{key} must be true or false')
    return req[key]


def mode(req: dict) -> bool:
    """True for `allow_witness`, false for `base`."""
    if req['mode'] not in ('base', 'allow_witness'):
        raise Fault('mode', f'mode must be base or allow_witness, not {show(req["mode"])[:40]}')
    return req['mode'] == 'allow_witness'


def adjusted_time(req: dict):
    integer(req, 'adjusted_time', INT64_MIN, INT64_MAX - 7200, 'adjusted-time')


def network(req: dict) -> str:
    if req['network'] not in GENESIS:
        raise Fault('network', f'network must be mainnet, testnet or regtest, not {show(req["network"])[:40]}')
    return req['network']


# ---------------------------------------------------------------------------
# Reading bytes as Core's stream reads them


def read_transaction(reader: Reader, witness: bool):
    """One transaction, as Core's `UnserializeTransaction` reads it (src/primitives/transaction.h, lines 211
    to 243). In the base mode an empty input list is an empty list. With witness data allowed it is the
    marker of the extended form. Returns the inputs, each (outpoint, sequence), the lock time and the end."""
    def read_inputs():
        out = []
        for _ in range(reader.compact_size()):
            outpoint = reader.take(36)
            reader.take(reader.compact_size())
            out.append((outpoint, int.from_bytes(reader.take(4), 'little')))
        return out

    def read_outputs():
        for _ in range(reader.compact_size()):
            reader.take(8)
            reader.take(reader.compact_size())

    reader.take(4)
    flags = 0
    inputs = read_inputs()
    if not inputs and witness:
        # The empty input list is the marker. The next byte is the flags, and with flags 0 the
        # transaction has no output either.
        flags = reader.take(1)[0]
        if flags != 0:
            inputs = read_inputs()
            read_outputs()
    else:
        read_outputs()
    if flags & 1:
        flags ^= 1
        for _ in inputs:
            for _ in range(reader.compact_size()):
                reader.take(reader.compact_size())
    if flags:
        raise FetchError('unknown optional data')
    lock = int.from_bytes(reader.take(4), 'little')
    return inputs, lock


def skip_auxpow(reader: Reader):
    """Skip a `CAuxPow` (src/auxpow.h) with the reader of scripts/fetch_blocks.py."""
    fetch_blocks.read_transaction(reader)
    reader.take(32)
    reader.hashes()
    reader.take(4)
    reader.hashes()
    reader.take(4)
    reader.take(80)


def read_block(data: bytes, witness: bool):
    """The header, its time, and the inputs and lock time of each transaction of a block that is all of
    `data`, as Core reads a `CBlock`: the 80-byte header, the `CAuxPow` payload when the version has the
    AuxPoW bit (src/auxpow.h), the count and the transactions. Raise `Fault('read', ...)` on a read error."""
    reader = Reader(data)
    try:
        header = reader.take(80)
        if int.from_bytes(header[:4], 'little') & AUXPOW_BIT:
            skip_auxpow(reader)
        txs = [read_transaction(reader, witness) for _ in range(reader.compact_size())]
    except FetchError as error:
        raise Fault('read', f'the block does not read: {error}') from None
    if reader.pos != len(data):
        raise Fault('read', f'{len(data) - reader.pos} bytes after the block')
    return header, txs


def read_full_header(data: bytes, witness: bool):
    """A full header that is all of `data`: 80 bytes and the AuxPoW payload when flagged."""
    reader = Reader(data)
    try:
        header = reader.take(80)
        if int.from_bytes(header[:4], 'little') & AUXPOW_BIT:
            skip_auxpow(reader)
    except FetchError as error:
        raise Fault('read', f'the header does not read: {error}') from None
    if reader.pos != len(data):
        raise Fault('read', f'{len(data) - reader.pos} bytes after the header')


# ---------------------------------------------------------------------------
# Chain views


def median_time(times: list[int]) -> int:
    """Core's `GetMedianTimePast` over the times of an entry and up to ten predecessors, newest first."""
    ordered = sorted(times[:11])
    return ordered[len(ordered) // 2]


def chain_entries(req: dict, versions: bool, top: int) -> list[dict]:
    """A copy of the entries of `chain`, newest first, with each field as an `int`. `top` is the greatest
    height that a program accepts. The request keeps its own notation."""
    chain = req['chain']
    if not isinstance(chain, list):
        raise Fault('chain-entry', 'chain must be an array')
    fields = {'height', 'time', 'bits'} | ({'version'} if versions else set())
    out = []
    for entry in chain:
        if not isinstance(entry, dict) or not {'height', 'time', 'bits'} <= set(entry) <= fields:
            raise Fault('chain-entry', f'an entry must have the fields {sorted(fields)}')
        normal = {key: integer(entry, key, 0, 2**32 - 1, 'chain-entry') for key in entry}
        integer(entry, 'height', 0, top, 'chain-height')
        out.append(normal)
    for newer, older in zip(out, out[1:]):
        if newer['height'] != older['height'] + 1:
            raise Fault('chain-heights', f'height {newer["height"]} follows {older["height"]}')
    return out


def boundary_reads(view: list[dict], versions: bool):
    """The reads of the version-bits state below the predecessor `view[0]`, as the harness makes them for
    `block.validate` (core_block_validate.inc, lines 715 to 764). `view` is newest first and holds
    `height`, `time` and, for `block.validate`, `version`."""
    top = view[0]['height']
    oldest = view[-1]['height']
    if top - min(10, top) < oldest:
        raise Fault('median-view', f'the chain below the predecessor {top} is too short for the median time')
    aligned = top - (top + 1) % PERIOD
    if aligned < 0:
        return
    if aligned - min(10, aligned) < oldest:
        raise Fault('boundary-view', f'the chain does not reach the boundary {aligned} and its predecessors')
    mtp = median_time([e['time'] for e in view[top - aligned:]])
    if mtp < CSV_START:
        return
    if not versions:
        if mtp >= CSV_TIMEOUT:
            return
        raise Fault('csv-gap', f'the boundary {aligned} has a median time in the CSV window')
    # The backward walk of GetStateFor: to a boundary below the CSV start, or to the null boundary below
    # the first period. A chain that holds neither has a short history.
    base = aligned
    while median_time([e['time'] for e in view[top - base:]]) >= CSV_START:
        if base < PERIOD:
            if oldest > 0 or any('version' not in e for e in view):
                raise Fault('csv-window', f'the walk under {aligned} reaches the null boundary, and an entry '
                            'from height 0 is missing or has no version')
            return
        below = base - PERIOD
        if below - min(10, below) < oldest:
            if mtp >= CSV_TIMEOUT:
                return  # The assumed state FAILED (docs/oracle.md, "The CSV window").
            raise Fault('csv-window', f'the chain does not reach a boundary below the CSV start under {aligned}')
        base = below
    if any('version' not in e for e in view[:top - base]):
        raise Fault('csv-window', f'an entry above the base {base} has no version')


# ---------------------------------------------------------------------------
# block.validate


def coin_entries(coins) -> None:
    if not isinstance(coins, list):
        raise Fault('coins', 'coins must be an array')
    seen = set()
    for entry in coins:
        if not isinstance(entry, dict) or set(entry) != {'txid_hex', 'coinbase', 'height', 'outputs'}:
            raise Fault('coins', 'an entry must have exactly txid_hex, coinbase, height and outputs')
        txid = hex_bytes(entry['txid_hex'], 'txid_hex', 32, 'coins')
        if not isinstance(entry['coinbase'], bool):
            raise Fault('coins', 'coinbase must be true or false')
        integer(entry, 'height', 0, 2147483646, 'coins')
        outputs = entry['outputs']
        if not isinstance(outputs, list) or not outputs:
            raise Fault('coins', 'an entry needs an array of at least one output')
        indices = set()
        for output in outputs:
            if not isinstance(output, dict) or set(output) != {'n', 'value', 'script_hex'}:
                raise Fault('coins', 'an output must have exactly n, value and script_hex')
            n = integer(output, 'n', 0, 1048575, 'coin-output-index')
            if n in indices:
                raise Fault('coin-output-index', f'the output index {n} repeats in {entry["txid_hex"]}')
            indices.add(n)
            value = output['value']
            if not (isinstance(value, str) and value.isascii() and value.isdigit()
                    and (value == '0' or value[0] != '0') and int(value) < 2**64):
                raise Fault('coins', 'value must be decimal digits with no sign and no leading zero, below 2^64')
            if int(value) > MAX_MONEY:
                raise Fault('coin-value', f'the value {value} is above MAX_MONEY')
            script = hex_bytes(output['script_hex'], 'script_hex', None, 'coins')
            if len(script) > MAX_SCRIPT_SIZE or (script and script[0] == OP_RETURN):
                raise Fault('coin-spendable', f'the script of output {n} of {entry["txid_hex"]} is unspendable')
        if txid in seen:
            raise Fault('coin-txid', f'the transaction ID {entry["txid_hex"]} repeats')
        seen.add(txid)


def file_blocks(path: str):
    """The (height, bytes) records of a file in the format of `blocks.bin` of scripts/fetch_blocks.py."""
    try:
        data = pathlib.Path(path).read_bytes()
    except OSError as error:
        raise Fault('blocks-file', f'{path} does not read: {error.strerror}') from None
    out, pos = [], 0
    while pos < len(data):
        if pos + 8 > len(data):
            raise Fault('blocks-file', f'the file ends inside the 8 bytes before record {len(out)}')
        height, length = struct.unpack_from('<II', data, pos)
        if length > MAX_SIZE:
            raise Fault('blocks-file', f'record {len(out)} has the length {length}, above {MAX_SIZE}')
        if pos + 8 + length > len(data):
            raise Fault('blocks-file', f'the file ends inside record {len(out)}')
        out.append((height, data[pos + 8:pos + 8 + length]))
        pos += 8 + length
    return out


# A snapshot record before its script: tag, transaction ID, output index, height, coinbase byte, amount.
RECORD = struct.Struct('<B32sIIBQ')
SNAPSHOT_CACHE = {}


def snapshot_fault(path: str) -> str | None:
    """The first fault of a snapshot in the order of the table of docs/oracle.md, *Coin-set snapshots*, or
    None. The result is cached by path, size and modification time."""
    try:
        stat = os.stat(path)
    except OSError as error:
        return f'{path} does not open: {error.strerror}'
    key = (os.path.realpath(path), stat.st_size, stat.st_mtime_ns)
    if key not in SNAPSHOT_CACHE:
        SNAPSHOT_CACHE[key] = scan_snapshot(path, stat.st_size)
    return SNAPSHOT_CACHE[key]


def scan_snapshot(path: str, size: int) -> str | None:
    if size == 0:
        return None
    with open(path, 'rb') as handle, mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as data:
        pos, record, last = 0, 0, None
        unpack = RECORD.unpack_from
        while pos < size:
            if pos + 51 > size:
                return f'coins_file_truncated at record {record}'
            tag, txid, n, height, coinbase, amount = unpack(data, pos)
            if tag != 2:
                return f'coins_file_tag at record {record}'
            if n >= 1048576:
                return f'coins_file_index at record {record}'
            if height > 2147483646:
                return f'coins_file_height at record {record}'
            if coinbase > 1:
                return f'coins_file_coinbase at record {record}'
            if amount > MAX_MONEY:
                return f'coins_file_value at record {record}'
            first = data[pos + 50]
            pos += 51
            if first < 253:
                length = first
            else:
                width = {253: 2, 254: 4, 255: 8}[first]
                if pos + width > size:
                    return f'coins_file_truncated at record {record}'
                length = int.from_bytes(data[pos:pos + width], 'little')
                pos += width
                if length < {253: 253, 254: 0x10000, 255: 0x100000000}[first]:
                    return f'coins_file_script_length at record {record}'
            if length > MAX_SCRIPT_SIZE:
                return f'coins_file_script at record {record}'
            if pos + length > size:
                return f'coins_file_truncated at record {record}'
            if length and data[pos] == OP_RETURN:
                return f'coins_file_script at record {record}'
            pos += length
            if last is not None:
                if (txid, n) <= (last[0], last[1]):
                    return f'coins_file_order at record {record}'
                if txid == last[0] and (height, coinbase) != (last[2], last[3]):
                    return f'coins_file_entry at record {record}'
            last = (txid, n, height, coinbase)
            record += 1
    return None


def is_final(inputs: list, lock: int, height: int, cutoff: int) -> bool:
    """Core's `IsFinalTx` (src/validation.cpp at e0a1c157): lock time 0, or below the height or the cutoff
    by its threshold, or every input with the final sequence."""
    if lock == 0 or lock < (height if lock < 500000000 else cutoff):
        return True
    return all(sequence == 0xffffffff for _, sequence in inputs)


def validate_faults(req: dict) -> None:
    optional = ('coins', 'coins_file', 'blocks_hex', 'blocks_file', 'version_bits_heights')
    arguments(req, ('mode', 'check_pow', 'check_merkle_root', 'adjusted_time', 'chain', 'bip34_ancestor_hex'),
              optional)
    if ('coins' in req) == ('coins_file' in req) or ('coins_file' in req and 'blocks_file' not in req):
        raise Fault('coins-source', 'exactly one of coins and coins_file, and coins_file needs blocks_file')
    if ('blocks_hex' in req) == ('blocks_file' in req):
        raise Fault('blocks-source', 'exactly one of blocks_hex and blocks_file')
    for key in ('blocks_file', 'coins_file'):
        if key in req and not isinstance(req[key], str):
            raise Fault('path', f'{key} must be a string')
    witness = mode(req)
    boolean(req, 'check_pow')
    boolean(req, 'check_merkle_root')
    adjusted_time(req)
    chain = chain_entries(req, versions=True, top=2147483645)
    heights = []
    if 'version_bits_heights' in req:
        heights = req['version_bits_heights']
        if not isinstance(heights, list) or not all(in_range(h, 0, 2147483646) for h in heights):
            raise Fault('version-bits-heights', 'version_bits_heights must be heights in increasing order')
        heights = [int(h) for h in heights]
        if any(a >= b for a, b in zip(heights, heights[1:])):
            raise Fault('version-bits-heights', 'version_bits_heights must be heights in increasing order')
    ancestor = req['bip34_ancestor_hex']
    above = bool(chain) and chain[0]['height'] >= BIP34_HEIGHT
    if (ancestor is not None) != above:
        raise Fault('bip34-ancestor', 'a hash exactly when the predecessor is at or above height 1034383')
    if above:
        ancestor = hex_bytes(ancestor, 'bip34_ancestor_hex', 32, 'bip34-ancestor')
    if 'coins' in req:
        coin_entries(req['coins'])
    else:
        fault = snapshot_fault(req['coins_file'])
        if fault is not None:
            raise Fault('coins-file', fault)
    if 'blocks_hex' in req:
        if not isinstance(req['blocks_hex'], list):
            raise Fault('bytes', 'blocks_hex must be an array')
        records = [(None, hex_bytes(raw, 'blocks_hex')) for raw in req['blocks_hex']]
    else:
        records = file_blocks(req['blocks_file'])
    # Both programs report the state after the supplied predecessor before the first block, when
    # version_bits_heights names its height (Validate.lean, line 347; core_block_validate.inc, line 787).
    if chain and chain[0]['height'] in heights:
        boundary_reads(chain, versions=True)
    # The view below each block: the supplied chain and the request's blocks that it extends.
    views = {}          # block hash -> (height, view newest first)
    tip_hash = None     # the hash that the first block names as its predecessor
    for index, (file_height, data) in enumerate(records):
        header, txs = read_block(data, witness)
        block_hash = sha256d(header)
        prev = header[4:36]
        if block_hash[::-1].hex() == GENESIS['mainnet']:
            if chain or index > 0:
                raise Fault('genesis', f'the genesis block at position {index} does not start an empty chain')
            height, view = 0, []
        elif prev in views:
            height, view = views[prev][0] + 1, views[prev][1]
        elif not chain and not views:
            raise Fault('genesis', f'block {index} is not the genesis block, and the chain is empty')
        elif chain and (tip_hash is None or prev == tip_hash):
            if tip_hash is None and chain[0]['height'] == BIP34_HEIGHT and prev != ancestor:
                raise Fault('bip34-ancestor', 'the first block does not name bip34_ancestor_hex at height 1034383')
            tip_hash = prev
            height, view = chain[0]['height'] + 1, chain
        else:
            raise Fault('link', f'block {index} names neither the predecessor nor an earlier block')
        if file_height is not None and file_height != height:
            raise Fault('blocks-file', f'record {index} has the height {file_height}, not {height}')
        if view:
            boundary_reads(view, versions=True)
        entry = {'height': height, 'time': int.from_bytes(header[68:72], 'little'),
                 'bits': 0, 'version': int.from_bytes(header[:4], 'little')}
        views.setdefault(block_hash, (height, [entry] + view))


# ---------------------------------------------------------------------------
# The other operations


def header_sequence_faults(req: dict) -> None:
    arguments(req, ('network', 'mode', 'adjusted_time', 'checkpoints_enabled', 'index', 'failed_blocks', 'headers'))
    net = network(req)
    witness = mode(req)
    adjusted_time(req)
    boolean(req, 'checkpoints_enabled')
    index, failed, headers = req['index'], req['failed_blocks'], req['headers']
    if not all(isinstance(x, list) and len(x) <= 4096 for x in (index, failed, headers)):
        raise Fault('sequence-arrays', 'index, failed_blocks and headers must be arrays of at most 4096 members')
    entries = {}
    fields = {'header_hex', 'height', 'anchor', 'failed_valid', 'failed_child', 'scripts_valid', 'chain_work'}
    for entry in index:
        if not isinstance(entry, dict) or set(entry) != fields:
            raise Fault('index-entry', f'an index entry must have exactly the fields {sorted(fields)}')
        header = hex_bytes(entry['header_hex'], 'header_hex', 80, 'index-entry')
        integer(entry, 'height', 0, 2147483646, 'index-entry')
        if not all(isinstance(entry[k], bool) for k in ('anchor', 'failed_valid', 'failed_child', 'scripts_valid')):
            raise Fault('index-entry', 'anchor and the three flags must be true or false')
        hex_bytes(entry['chain_work'], 'chain_work', 32, 'index-entry')
        key = sha256d(header)
        if key in entries:
            raise Fault('index-hash', f'the index hash {key[::-1].hex()} repeats')
        entries[key] = (header, entry)
    for key, (header, entry) in entries.items():
        height = int(entry['height'])
        if not entry['anchor'] and height != 0:
            parent = entries.get(header[4:36])
            if parent is None or int(parent[1]['height']) + 1 != height:
                raise Fault('well-formed', f'the entry at height {height} has no predecessor in the index')
        elif height == 0 and key[::-1].hex() != GENESIS[net]:
            raise Fault('well-formed', 'an entry at height 0 is not the genesis block of the network')
    for display in failed:
        key = hex_bytes(display, 'failed_blocks', 32)[::-1]
        if key not in entries or not entries[key][1]['failed_valid']:
            raise Fault('well-formed', f'the failed block {display} has no index entry with failed_valid')
    total = 0
    for raw in headers:
        if not isinstance(raw, str):
            raise Fault('bytes', 'headers must contain hexadecimal strings')
        if len(raw) > 2097152:
            raise Fault('header-size', 'a header exceeds 1 MiB')
        total += len(raw) // 2
    if total > 16777216:
        raise Fault('header-size', 'the headers exceed 16 MiB')
    for raw in headers:
        read_full_header(hex_bytes(raw, 'headers'), witness)


def contextual_body_faults(req: dict) -> None:
    arguments(req, ('block_hex', 'mode', 'chain'))
    witness = mode(req)
    _, txs = read_block(hex_bytes(req['block_hex'], 'block_hex'), witness)
    data = bytes.fromhex(req['block_hex'])
    chain = chain_entries(req, versions=False, top=2147483646)
    if chain and chain[0]['height'] >= 2147483646:
        raise Fault('chain-height', 'the predecessor is at height 2147483646 or above')
    height = chain[0]['height'] + 1 if chain else 0
    if chain:
        top = chain[0]['height']
        aligned = top - (top + 1) % PERIOD
        if aligned >= 0:
            if top - aligned >= len(chain):
                raise Fault('boundary-view', f'the chain does not reach the boundary {aligned}')
            below = chain[top - aligned:]
            if len(below) < min(11, aligned + 1):
                raise Fault('boundary-view', f'the chain holds no median time of the boundary {aligned}')
            mtp = median_time([e['time'] for e in below])
            if CSV_START <= mtp < CSV_TIMEOUT:
                raise Fault('csv-gap', f'the boundary {aligned} has a median time in the CSV window')
    # The finality loop runs first. A block without a coinbase input that passes it is an adapter error.
    cutoff = int.from_bytes(data[68:72], 'little')
    if (not txs or not txs[0][0]) and all(is_final(inputs, lock, height, cutoff) for inputs, lock in txs):
        raise Fault('no-coinbase', 'the block has no coinbase input')


def contextual_check_faults(req: dict) -> None:
    arguments(req, ('bytes_hex', 'network', 'chain', 'adjusted_time', 'checkpoints_enabled', 'known_checkpoints'))
    hex_bytes(req['bytes_hex'], 'bytes_hex', 80, 'header-bytes')
    net = network(req)
    chain = chain_entries(req, versions=False, top=2147483646)
    adjusted_time(req)
    boolean(req, 'checkpoints_enabled')
    known = req['known_checkpoints']
    if not isinstance(known, list):
        raise Fault('checkpoints', 'known_checkpoints must be an array')
    if net != 'mainnet':
        raise Fault('unchecked', f'the checker has the checkpoint table and the work history of mainnet only, not {net}')
    for height in known:
        if not in_range(height, 0, 2**31 - 1) or int(height) not in CHECKPOINTS:
            raise Fault('checkpoints', f'{show(height)[:20]} is not a height of the checkpoint table')
    if not chain or len(chain) < min(11, chain[0]['height'] + 1):
        raise Fault('median-view', 'the view is empty or too short for the median time')
    # checkWorkHistory on mainnet, which allows no minimum-difficulty block.
    last = chain[0]['height']
    interval = 1 if last >= 145000 else 240
    if (last + 1) % interval == 0:
        back = interval - 1 if last + 1 == interval else interval
        if back > last or back >= len(chain):
            raise Fault('retarget-view', f'the view lacks the retarget ancestor {back} blocks below {last}')


def block_check_faults(req: dict) -> None:
    arguments(req, ('block_hex', 'mode', 'check_pow', 'check_merkle_root'))
    witness = mode(req)
    boolean(req, 'check_pow')
    boolean(req, 'check_merkle_root')
    read_block(hex_bytes(req['block_hex'], 'block_hex'), witness)


def tx_check_faults(req: dict) -> None:
    arguments(req, ('tx_hex', 'mode', 'check_duplicate_inputs'))
    witness = mode(req)
    boolean(req, 'check_duplicate_inputs')
    data = hex_bytes(req['tx_hex'], 'tx_hex')
    reader = Reader(data)
    try:
        read_transaction(reader, witness)
    except FetchError as error:
        raise Fault('read', f'the transaction does not read: {error}') from None
    if reader.pos != len(data):
        raise Fault('read', f'{len(data) - reader.pos} bytes after the transaction')


CHECKS = {'block.validate': validate_faults, 'block.header_sequence': header_sequence_faults,
          'block.check': block_check_faults, 'block.contextual_check_body': contextual_body_faults,
          'block.contextual_check': contextual_check_faults, 'tx.check': tx_check_faults}
assert set(CHECKS) == set(OPERATIONS)


def faults(req) -> list[str]:
    """The broken conditions of a request, each as `<condition>: <detail>`. The checks of one request stop
    at its first fault, so the list has at most one entry. An empty list means that the request is in the
    domain, as far as the checker decides it."""
    if not isinstance(req, dict):
        return [str(Fault('object', 'the request is not a JSON object'))]
    if req.get('op') not in CHECKS:
        return [str(Fault('operation', f'the checker does not cover {show(req.get("op"))[:60]}'))]
    try:
        CHECKS[req['op']](req)
    except Fault as fault:
        return [str(fault)]
    return []


# ---------------------------------------------------------------------------
# The sweep: generation alone, without either program


def check_cases(cases: list[dict], work: pathlib.Path) -> tuple[collections.Counter, dict]:
    """Check each request of `cases` and each of its R4 and R3 twins (`campaign_blocks.twins_of`). The twins
    of a derived case name files that `twins_of` writes under `work`. Returns the number of requests of
    each kind, and the faults by operation, kind and condition, each with its count and first case."""
    import campaign_blocks as cb
    import children
    counts = collections.Counter()
    bad = collections.OrderedDict()
    for case in cases:
        children.checkpoint()
        plan = case['plan']
        requests = [('request', r) for r in case['requests']] + list(cb.twins_of(case, work))
        for kind, req in requests:
            counts[kind] += 1
            for fault in faults(req):
                entry = bad.setdefault(f'{plan["op"]} {kind}: {condition_of(fault)}',
                                       {'count': 0, 'fault': fault, 'case': case.get('case_index'),
                                        'plan': json.dumps(plan, sort_keys=True)[:1500]})
                entry['count'] += 1
    return counts, bad


def sweep(args) -> dict:
    """The cases of one seed, as `campaign.py run --campaign rejection` makes them, and the check of each
    request and twin. A generation error other than the counted skips is a fault, and so is a request fault."""
    import campaign
    import campaign_blocks as cb
    import children
    errors = collections.OrderedDict()

    def on_error(plan, error):
        frame = traceback.extract_tb(error.__traceback__)[-1]
        key = f'{type(error).__name__} at {pathlib.Path(frame.filename).name}:{frame.lineno}'
        entry = errors.setdefault(key, {'count': 0, 'message': str(error)[:300],
                                        'plan': json.dumps(plan, sort_keys=True)[:1500]})
        entry['count'] += 1

    work = pathlib.Path(args.output)
    work.mkdir(parents=True, exist_ok=True)
    options = argparse.Namespace(seed=args.seed, cases=args.cases, free_derived=args.free_derived,
                                 free_headers=args.free_headers, ranges=args.ranges, derived=args.derived,
                                 corpus=args.corpus, harness=args.harness, timeout=args.timeout, signer=args.signer)
    started = time.monotonic()
    with children.guard():
        cases, stats = cb.make_cases(options, None, on_error=on_error)
        made = time.monotonic() - started
        counts, bad = check_cases(cases, work / 'twins')
    digest = hashlib.sha256(campaign.canonical([c['requests'] for c in cases]).encode()).hexdigest()
    return {'seed': args.seed, 'cases': len(cases), 'requests': counts['request'], 'r4': counts['r4'],
            'r3': counts['r3'], 'cases_sha256': digest, 'skipped': stats['skipped'],
            'payload_changed': stats['payload_changed'], 'signed': stats['signed'],
            'generation_seconds': round(made, 1), 'seconds': round(time.monotonic() - started, 1),
            'generation_errors': [{'error': k, **v} for k, v in errors.items()],
            'request_faults': [{'key': k, **v} for k, v in bad.items()]}


def passed(report: dict) -> bool:
    """A sweep passes when it checked at least one case and one request, with no generation error and no
    request fault. A sweep that made no case has no evidence, and fails."""
    return report['cases'] > 0 and report['requests'] > 0 and not report['generation_errors'] \
        and not report['request_faults']


def count(minimum: int):
    """An argparse type: an integer of at least `minimum`."""
    def parse(text: str) -> int:
        value = int(text)
        if value < minimum:
            raise argparse.ArgumentTypeError(f'must be at least {minimum}, not {value}')
        return value
    return parse


def parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    commands = parser.add_subparsers(dest='command', required=True)
    check = commands.add_parser('check', help='check the requests of a JSON Lines file, one request a line')
    check.add_argument('requests')
    run = commands.add_parser('sweep', help='make the cases of a seed and check each request and twin')
    run.add_argument('--signer', required=True, help='core-signer, which signs the made spends')
    run.add_argument('--seed', type=int, required=True)
    run.add_argument('--cases', type=count(1), default=373)
    run.add_argument('--free-derived', type=count(0), default=8)
    run.add_argument('--free-headers', type=count(0), default=16)
    run.add_argument('--ranges', nargs='*', default=['short', 'D'])
    run.add_argument('--derived', default=str(ROOT / 'build/derived'))
    run.add_argument('--corpus', default=str(ROOT / 'build/conformance'))
    run.add_argument('--harness', default=str(ROOT / 'build/core-harness/core-oracle-trap'),
                     help='the harness that derives a state that the directory of --derived lacks')
    run.add_argument('--timeout', type=float, default=300)
    run.add_argument('--output', required=True, help='a directory for the files of the R4 twins of derived cases')
    return parser


def main(argv=None) -> int:
    args = parser().parse_args(argv)
    if args.command == 'check':
        failed = 0
        with open(args.requests) as handle:
            for number, line in enumerate(handle, 1):
                try:
                    req = load(line)
                except ValueError:
                    req = None
                for fault in faults(req):
                    failed += 1
                    print(f'line {number}: {fault}')
        print('FAIL' if failed else 'PASS', f'{failed} request faults')
        return 1 if failed else 0
    report = sweep(args)
    print(json.dumps(report, sort_keys=True))
    ok = passed(report)
    print('PASS' if ok else 'FAIL', f"seed {report['seed']}: {report['cases']} cases, "
          f"{report['requests'] + report['r4'] + report['r3']} requests and twins checked, "
          f"{len(report['generation_errors'])} generation errors, {len(report['request_faults'])} request faults",
          file=sys.stderr)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
