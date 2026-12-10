"""Requests and independent expectations for `merkle.branch` and `merkle.root_from_branch`.

Design record 0015, section 11 and stage 4. The two operations are the builder and
the fold of a Merkle branch: Core's `ComputeMerkleBranch` and
`ComputeMerkleRootFromBranch` (src/consensus/merkle.cpp, lines 139 to 156, at the
Dogecoin pin).

Three sets:

1. Fixtures. Each position of each list of tests/block/merkle-branch.json, whose
   README records the provenance. The file gives the expected branch and root.
2. Mutations. The cases of section 5.3 of the record, each with an expected
   result that this file derives without either program: an index with bits above
   the branch, a copy position, a branch that is shorter and one that is longer
   than the depth, and positions outside the list.
3. Generated. Requests from `random.Random(SEED)`, with no expected result: the
   comparator requires that the two programs agree on each.

No function calls the oracle or the harness. The tree code here is this file's own:
it holds every level, as tests/block/derive_merkle_branches.py does.
Each hash of a request is in internal order, the order of the digest bytes.
"""

import hashlib
import json
import pathlib
import random

ROOT = pathlib.Path(__file__).resolve().parent.parent

SEED = 20261209
GENERATED_SET = f"Merkle branch generated seed {SEED}"

# The made transactions of the known answers `merkleInnerTransaction` and
# `merkleBranchAlternatives` (tests/KnownAnswers/Block.lean). None is from a chain.
# The 64 bytes of `t` are txid(a) ++ txid(b), so txid(t) is the root of [a, b].
ID_A = "9b8e849701bffec5d09b50502cf0bebda5647719b835f6708c26dd53a0a57c24"
ID_B = "50b0f5b04a9c4a149100ac8860ae01adafc095bed4640804c05cb887add36899"
# The 64 bytes of `u` are txid(t4) ++ B4, one step of a fold, so txid(u) is the
# result of that step (tests/block/make_branch_step_transactions.py).
ID_T4 = "730d6d4e010f4cdb2cc6d388c55f4229aa8e76858d875f2686c26f934b65e8db"
B4 = "33333333330000000000ffffffff010000000000000000045151515100000000"


def sha256d(data: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def levels(leaves: list[bytes]) -> list[list[bytes]]:
    """Every level of the tree, leaves first. An odd level pairs its last hash with itself."""
    result = [leaves]
    while len(result[-1]) > 1:
        level = result[-1]
        padded = level + [level[-1]] if len(level) % 2 else level
        result.append([sha256d(padded[i] + padded[i + 1]) for i in range(0, len(padded), 2)])
    return result


def branch_of(leaves: list[bytes], position: int) -> list[bytes]:
    """The other hash of the pair of the position, at each level below the root."""
    branch = []
    for level in levels(leaves)[:-1]:
        other = position ^ 1
        branch.append(level[other] if other < len(level) else level[position])
        position //= 2
    return branch


def fold(leaf: bytes, branch: list[bytes], index: int) -> bytes:
    for h in branch:
        leaf = sha256d(h + leaf) if index & 1 else sha256d(leaf + h)
        index >>= 1
    return leaf


def real_position(sizes: list[int], index: int) -> int:
    """The position that the walk from the root reaches. `sizes` has the length of each level, leaves first.

    The walk reads the bits of the index from the top. A child position past the end
    of its level becomes the last node of that level.
    """
    position = 0
    for k in range(len(sizes) - 2, -1, -1):
        position = min(2 * position + (index >> k & 1), sizes[k] - 1)
    return position


def branch_request(leaves: list[bytes], position: int) -> dict:
    return {"op": "merkle.branch", "leaves_hex": [h.hex() for h in leaves], "position": position}


def fold_request(leaf: bytes, branch: list[bytes], index: int) -> dict:
    return {"op": "merkle.root_from_branch", "leaf_hex": leaf.hex(),
            "branch_hex": [h.hex() for h in branch], "index": index}


def root_fields(root: bytes) -> dict:
    return {"root_hex": root.hex(), "root_display": root[::-1].hex()}


def fixture_lists() -> list[dict]:
    """The 17 lists of the fixture, with each hash in internal order."""
    data = json.loads((ROOT / "tests/block/merkle-branch.json").read_text())
    internal = lambda h: bytes.fromhex(h)[::-1]
    lists = [{"leaves": [internal(h) for h in r["leaves"]], "root": internal(r["root"]), "depth": r["depth"],
              "branches": [[internal(h) for h in b] for b in r["branches"]]}
             for r in data["deterministic"] + [data["mainnet"]]]
    assert len(lists) == 17 and sum(len(r["leaves"]) for r in lists) == 221
    return lists


def branch_fixtures() -> list[tuple[dict, dict]]:
    """One builder and one fold request for each position, with the branch and the root of the fixture."""
    cases = []
    for r in fixture_lists():
        for position, (leaf, branch) in enumerate(zip(r["leaves"], r["branches"])):
            cases.append((branch_request(r["leaves"], position), {"branch_hex": [h.hex() for h in branch]}))
            cases.append((fold_request(leaf, branch, position), root_fields(r["root"])))
    assert len(cases) == 442
    return cases


def branch_mutations() -> list[tuple[dict, dict]]:
    """The cases of section 5.3 of design record 0015, with expected results from the fixture and this file."""
    cases = []
    for r in fixture_lists():
        leaves, root, depth, count = r["leaves"], r["root"], r["depth"], len(r["leaves"])
        # An index with bits above the branch: the fold ignores them.
        for position in sorted({0, count - 1}):
            for high in (1 << depth, 1 << 31, (0xffffffff >> depth) << depth):
                cases.append((fold_request(leaves[position], r["branches"][position], position | high),
                              root_fields(root)))
        # A copy position: an index at or above the number of leaves, with the leaf and the branch of
        # its real position. Each step past the end of a level has the node itself as its branch hash.
        sizes = [len(level) for level in levels(leaves)]
        for index in range(count, 1 << depth):
            position = real_position(sizes, index)
            cases.append((fold_request(leaves[position], r["branches"][position], index), root_fields(root)))
        # The builder outside the list: Core adds no hash.
        for position in (count, count + 1, 0xffffffff):
            cases.append((branch_request(leaves, position), {"branch_hex": []}))
    empty = []
    for position in (0, 1, 0xffffffff):
        cases.append((branch_request(empty, position), {"branch_hex": []}))
    # A branch that is shorter than the depth: the empty branch of txid(t) gives the root of [a, b].
    id_a, id_b = bytes.fromhex(ID_A), bytes.fromhex(ID_B)
    id_t = sha256d(id_a + id_b)
    assert levels([id_a, id_b])[-1] == [id_t]
    for index in (0, 1, 0xffffffff):
        cases.append((fold_request(id_t, [], index), root_fields(id_t)))
    cases.append((branch_request([id_a, id_b], 0), {"branch_hex": [id_b.hex()]}))
    cases.append((fold_request(id_a, [id_b], 0), root_fields(id_t)))
    # A branch that is longer than the depth: the branch [B4] of txid(t4) gives txid(u), the root of [u].
    id_t4, b4 = bytes.fromhex(ID_T4), bytes.fromhex(B4)
    id_u = sha256d(id_t4 + b4)
    cases.append((fold_request(id_t4, [b4], 0), root_fields(id_u)))
    cases.append((branch_request([id_u], 0), {"branch_hex": []}))
    cases.append((fold_request(id_u, [], 0), root_fields(id_u)))
    # The other side of the same step is another digest.
    cases.append((fold_request(id_t4, [b4], 1), root_fields(sha256d(b4 + id_t4))))
    return cases


def branch_generated() -> list[dict]:
    """Seeded requests. The generator is this function's own, so no other seeded set depends on it."""
    rng = random.Random(SEED)
    hash32 = lambda: rng.randbytes(32)
    requests = []
    sizes = list(range(71)) + [rng.randrange(100, 301) for _ in range(5)]
    for number, count in enumerate(sizes):
        leaves = [hash32() for _ in range(count)]
        if count >= 2 and number % 7 == 3:
            # Two equal neighbours, so a branch hash can equal the running hash.
            at = rng.randrange(count - 1)
            leaves[at + 1] = leaves[at]
        inside = sorted(rng.sample(range(count), min(count, 3)))
        for position in inside + [count, count + 1 + rng.randrange(1000), rng.getrandbits(32)]:
            requests.append(branch_request(leaves, position))
        depth = len(levels(leaves)) - 1 if leaves else 0
        for position in inside:
            leaf, branch = leaves[position], branch_of(leaves, position)
            assert fold(leaf, branch, position) == levels(leaves)[-1][0]
            requests.append(fold_request(leaf, branch, position))
            requests.append(fold_request(leaf, branch, (position | rng.getrandbits(32) << depth) & 0xffffffff))
            requests.append(fold_request(leaf, branch, rng.getrandbits(32)))
            if branch:
                requests.append(fold_request(leaf, branch[:-1], position))
            requests.append(fold_request(leaf, branch + [hash32()], position))
    for _ in range(300):
        # A random branch. A length above 32 has steps past the width of the index.
        branch = [hash32() for _ in range(rng.randrange(41))]
        requests.append(fold_request(hash32(), branch, rng.getrandbits(32)))
    return requests


def branch_sets() -> list[tuple[str, list[dict]]]:
    return [("Merkle branch fixtures", [r for r, _ in branch_fixtures()]),
            ("Merkle branch mutations", [r for r, _ in branch_mutations()]),
            (GENERATED_SET, branch_generated())]
