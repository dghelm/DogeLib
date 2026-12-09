#!/usr/bin/env python3
"""Print two made transactions for statement 4 of `branch_sound`.

The script uses Python's hashlib only. It does not read DogeLib, and it does
not run Dogecoin Core. No transaction is from a chain.

Result. A transaction `t`, a hash `b` and a transaction `u` of 64 bytes whose
bytes are `txid(t) ++ b`. Those 64 bytes are one step of a Merkle branch: the
running hash `txid(t)`, then the branch hash `b`. `txid(u)` is their double
SHA-256. So the fold of `txid(t)` along the branch `[b]` with index 0 gives
the Merkle root of the list `[u]`, which is `txid(u)`.

Method. A base transaction of 64 bytes with one input, an empty scriptSig and
one output with a script of 4 bytes has this layout:

    bytes  0 to  3  version
    byte   4        number of inputs, 1
    bytes  5 to 36  hash of the outpoint
    bytes 37 to 40  index of the outpoint
    byte  41        length of the scriptSig, 0
    bytes 42 to 45  sequence
    byte  46        number of outputs, 1
    bytes 47 to 54  value
    byte  55        length of the output script, 4
    bytes 56 to 59  output script
    bytes 60 to 63  lock time

Bytes 0 to 31 are `txid(t)`, so byte 4 of `txid(t)` must be 1. The script
tries the lock times of the transaction `t` below in the order 0, 1, 2. It
takes the first one that gives that byte. Bytes 32 to 63 are `b`, which the
script sets: they complete the layout.

Inputs. The fixed bytes of `t` and of `b` in this file, and nothing else.

`t` has version 1 and one input. The outpoint has a hash of 32 bytes 0x22 and
the index 0. The scriptSig is 0x51, and the sequence is 0xffffffff. The one
output has the value 0 and the script 0x51.

`b` holds bytes 32 to 63 of `u`. The last 5 bytes of the outpoint hash are
0x33, and the outpoint index is 0. The scriptSig is empty, and the sequence is
0xffffffff. The one output has the value 0 and the script 0x51 0x51 0x51 0x51.
The lock time is 0.

Output. Each value in hexadecimal, in the order of the bytes: no hash is
reversed. `tests/KnownAnswers/Block.lean` holds the printed values.

Usage: python3 -I tests/block/make_branch_step_transactions.py
"""

import hashlib


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def transaction_t(lock_time: int) -> bytes:
    return (
        (1).to_bytes(4, "little")
        + b"\x01"
        + b"\x22" * 32
        + (0).to_bytes(4, "little")
        + b"\x01\x51"
        + b"\xff\xff\xff\xff"
        + b"\x01"
        + (0).to_bytes(8, "little")
        + b"\x01\x51"
        + lock_time.to_bytes(4, "little")
    )


BRANCH_HASH = (
    b"\x33" * 5
    + (0).to_bytes(4, "little")
    + b"\x00"
    + b"\xff\xff\xff\xff"
    + b"\x01"
    + (0).to_bytes(8, "little")
    + b"\x04\x51\x51\x51\x51"
    + (0).to_bytes(4, "little")
)


def main() -> None:
    assert len(BRANCH_HASH) == 32
    lock_time = 0
    while sha256d(transaction_t(lock_time))[4] != 1:
        lock_time += 1
    t = transaction_t(lock_time)
    txid_t = sha256d(t)
    u = txid_t + BRANCH_HASH
    assert len(u) == 64 and u[4] == 1 and u[41] == 0 and u[46] == 1 and u[55] == 4
    print("lock time of t:", lock_time)
    print("t:", t.hex())
    print("txid(t):", txid_t.hex())
    print("b:", BRANCH_HASH.hex())
    print("u:", u.hex())
    print("txid(u), the root:", sha256d(u).hex())


if __name__ == "__main__":
    main()
