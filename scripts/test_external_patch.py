#!/usr/bin/env python3
"""Check external Core patches against the genesis block at height zero."""

import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compare_branch_bound import record, run, version
from oracle_block_validate import genesis_block, request

# Context from Dogecoin Core e0a1c15, src/validation.cpp, ConnectBlock (MIT).
# The inserted rule rejects genesis when active and reports the first transaction.
PATCH = """--- a/src/validation.cpp
+++ b/src/validation.cpp
@@ -1785,6 +1785,11 @@
 {
     AssertLockHeld(cs_main);
\x20
+    if (harnessPatch.height >= 0 && pindex->nHeight >= harnessPatch.height) {
+        harnessPatch.index = 0;
+        harnessPatch.total = block.vtx.size();
+        return state.DoS(100, false, REJECT_INVALID, "test-genesis");
+    }
     const Consensus::Params& consensus = Params().GetConsensus(pindex->nHeight);
     int64_t nTimeStart = GetTimeMicros();
\x20
"""


def hashes(build):
    return {name: hashlib.sha256((build / name).read_bytes()).hexdigest()
            for name in ("core-oracle", "core-oracle-trap", "core-signer")}


def check_reset(program, block, baseline):
    # The first block reaches the patch before the second fails to parse.
    failed = dict(block, activation_height=0, blocks_hex=block["blocks_hex"] + [""])
    error, after = run(program, [failed, block], 30)
    if error.get("error", {}).get("index") != 1:
        raise RuntimeError(f"expected a failure at the second block: {error}")
    return after == baseline


def main(repo, directory, oracle):
    build = Path(directory)
    command = ["scripts/build_core_harness.sh", "--trap-overflow"]
    subprocess.run([*command, repo, directory], check=True)
    before = hashes(build)
    core = build / "core-oracle"
    block = request([genesis_block()], check_pow=True)
    active = dict(block, activation_height=0)
    for program in (core, oracle):
        accepted, refused = run(program, [block, active], 30)
        if record(accepted)["valid"] is not True or "unknown argument activation_height" not in refused.get(
                "error", {}).get("message", ""):
            raise RuntimeError(f"{program}: expected acceptance then refusal of activation_height")

    with tempfile.TemporaryDirectory(dir=build) as tmp:
        path = Path(tmp) / "test.patch"

        def compile_patch(text, label, failure=None):
            path.write_text(text)
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            if failure == "SHA-256 mismatch":
                digest = "0" * 64
            result = subprocess.run([*command, "--external-patch", path, digest, label, repo, directory],
                                    capture_output=True, text=True)
            program = build / ("core-oracle-" + label)
            if failure:
                if not result.returncode or failure not in result.stderr or program.exists():
                    raise RuntimeError(f"expected {failure}: {result.stderr[-500:]}")
            elif result.returncode or version(program).get("patched") != label or hashes(build) != before:
                raise RuntimeError(f"failed build, label or digest check: {result.stderr[-1500:]}")
            return program

        compile_patch(PATCH, "bad-hash", "SHA-256 mismatch")
        compile_patch(PATCH.replace("AssertLockHeld", "MissingContext"), "bad-context", "patch failed")
        patched = compile_patch(PATCH, "genesis-test")
        requests = [block, active, block, dict(block, activation_height=1),
                    dict(active, coins_db_cache_mb=1), block]
        baseline = run(core, [block] * len(requests), 30)
        replies = run(patched, requests, 30)
        for i in (0, 2, 3, 5):
            if replies[i] != baseline[i]:
                raise RuntimeError(f"inactive response differs at request {i}")
        rejection = record(replies[1])
        if (rejection["valid"] is not False or rejection["reject_reason"] != "test-genesis"
                or rejection["index"] != 0 or rejection["total"] != 1):
            raise RuntimeError(f"wrong rejection: {rejection}")
        if replies[4].get("error", {}).get("kind") != "request":
            raise RuntimeError("expected an argument error after activation")
        if not check_reset(patched, block, baseline[1]):
            raise RuntimeError("height persisted after a failed request")

        # Keep a private copy of the height even after the harness clears it.
        faulty = PATCH.replace("+1785,11", "+1785,13").replace(
            "+    if (harnessPatch.height >= 0 && pindex->nHeight >= harnessPatch.height) {",
            "+    static int saved = -1;\n+    if (harnessPatch.height >= 0) saved = harnessPatch.height;\n"
            "+    if (saved >= 0 && pindex->nHeight >= saved) {")
        if check_reset(compile_patch(faulty, "stale-height"), block, baseline[1]):
            raise RuntimeError("missed a planted height after a failed request")
    print("External patch checks passed, including the planted height and three unpatched digests.")


if __name__ == "__main__":
    main(*sys.argv[1:])
