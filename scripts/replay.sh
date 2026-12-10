#!/usr/bin/env bash
# Replay every declaration of DogeLib into Lean's kernel with the replay function of leanchecker.
# Adapted from EthLib, scripts/replay.sh at commit b4070a856 (CC0 1.0).
# The changes are the library name, this note, the comment on Mathlib, the example of the crash of Lean v4.36.0,
# the argument LIBRARY, the module inventory, which replays every module without a source filter,
# and the second planted fixture, a changed inductive type.
#
# Usage: scripts/replay.sh [LIBRARY]
#        scripts/replay.sh --package DIR
# LIBRARY is the directory of a library of the root package, `DogeLib` by default.
# The modules are its root file LIBRARY.lean and every `.lean` file under LIBRARY/.
# Run it after `lake build`, which writes the `.olean` files that it reads.
#
# `--package DIR` replays the library of a separate Lake package in the directory DIR, such as `CurveProofs`
# (design record 0016, section 8.5). The library has the name of the directory.
# Its modules are the root file DIR/DIR.lean and every `.lean` file under DIR/DIR/.
# The lakefile and the build directory of the package are not modules of the library.
# Each replay takes its environment from `lake -d DIR env`, so its Lean path has the build of the package
# and of each dependency, such as Mathlib. The modules of a dependency are imports and are not replayed here.
# Run it after `lake -d DIR build`.
# `scripts/test_replay.sh` runs it on a small planted library, with `REPLAY_LEAN_PATH` for its `.olean` files.
#
# The replay reads the private part of each module, so it checks proof bodies again.
# It finds a declaration that a metaprogram added without the kernel check.
# `scripts/ReplayModule.lean` also requires each stored constant to equal the one in the replayed environment.
# That finds a stored inductive type that differs from the one the kernel generates (Lean issues 16730 and 16688).
# It uses the same kernel as Lean, so it does not check the kernel itself.
#
# leanchecker replays every module whose name starts with its argument, in one process.
# With more than one such module, leanchecker from Lean v4.36.0 can crash:
# `lake env leanchecker DogeLib.Proposals.RelativeLockTime` ends with SIGSEGV.
# So `scripts/ReplayModule.lean` calls its replay on one module alone, and each module has its own process.
# Each replay loads all imports of its module and keeps that memory until it exits.
# The script runs `REPLAY_JOBS` replays at a time.
set -euo pipefail
cd "$(dirname "$0")/.."
repo="$PWD"

package=""
if [ "${1:-}" = --package ]; then
  if [ "$#" -ne 2 ] || [ -z "$2" ]; then
    echo "usage: scripts/replay.sh [LIBRARY] | scripts/replay.sh --package DIR" >&2
    exit 2
  fi
  package="${2%/}"
  if [ ! -f "$package/lakefile.lean" ] && [ ! -f "$package/lakefile.toml" ]; then
    echo "the package $package needs a lakefile in $package" >&2
    exit 2
  fi
  library="$package/$(basename "$package")"
else
  library="${1:-DogeLib}"
  library="${library%/}"
fi
if [ ! -d "$library" ] || [ ! -f "$library.lean" ]; then
  echo "the library $library needs the directory $library and the root file $library.lean" >&2
  exit 2
fi
# The environment of the module replays: the root package, or the separate package.
if [ -n "$package" ]; then
  replay_env=(lake -d "$package" env)
else
  replay_env=(lake env)
fi
extra_path="${REPLAY_LEAN_PATH:-}"

# First, the replay must reject a theorem that the kernel never checked.
fixture_dir="$(mktemp -d)"
trap 'rm -rf "$fixture_dir"' EXIT
lake env lean -o "$fixture_dir/ReplayFixture.olean" scripts/ReplayFixture.lean
if lake env bash -c \
    'LEAN_PATH="$1:$LEAN_PATH" REPLAY_MODULE=ReplayFixture lean "$2"' \
    _ "$fixture_dir" "$repo/scripts/ReplayModule.lean" > "$fixture_dir/fixture.log" 2>&1; then
  cat "$fixture_dir/fixture.log"
  echo "the replay accepted a theorem that the kernel never checked" >&2
  exit 1
fi
# A failure for another reason, such as a missing LeanChecker module, must not pass for a rejection.
expected="while replaying declaration 'ReplayFixture.unchecked'"
if ! grep -q "$expected" "$fixture_dir/fixture.log"; then
  cat "$fixture_dir/fixture.log"
  echo "the replay failed on the fixture for another reason" >&2
  exit 1
fi
echo "the replay rejects the unchecked fixture theorem"

# Second, the replay must reject a stored inductive type that differs from the one the kernel generates (Lean issue 16730).
lake env lean -o "$fixture_dir/ForgedInductive.olean" scripts/replay-fixtures/ForgedInductive.lean
if lake env bash -c \
    'LEAN_PATH="$1:$LEAN_PATH" REPLAY_MODULE=ForgedInductive lean "$2"' \
    _ "$fixture_dir" "$repo/scripts/ReplayModule.lean" > "$fixture_dir/forged.log" 2>&1; then
  cat "$fixture_dir/forged.log"
  echo "the replay accepted a changed inductive type" >&2
  exit 1
fi
expected="the stored inductive type 'PB2' differs from the one that the kernel generated, in \[numParams, numIndices\]"
if ! grep -q "$expected" "$fixture_dir/forged.log"; then
  cat "$fixture_dir/forged.log"
  echo "the replay failed on the changed inductive type for another reason" >&2
  exit 1
fi
echo "the replay rejects the changed fixture inductive type"

# Every module is replayed: the root and each file under the library directory.
# The source text does not decide which modules to skip, because a file can declare something in a form that a pattern misses.
# A module that only imports replays quickly, because it has no constants of its own.
jobs="${REPLAY_JOBS:-2}"
targets="$(mktemp)"
trap 'rm -rf "$fixture_dir" "$targets"' EXIT
base="$(dirname "$library")"
name="$(basename "$library")"
{
  echo "$name"
  (cd "$base" && find "$name" -name '*.lean' -print | sed 's/\.lean$//; s#/#.#g')
} | LC_ALL=C sort > "$targets"
echo "replaying $(wc -l < "$targets") modules of $name, $jobs at a time"
start=$SECONDS
# A proof can make the kernel evaluate a large computation that the build did not evaluate.
# Its replay can then run for hours and fill the memory of the runner.
# So each module has a time budget, and a module that exceeds it fails the replay by name.
budget="${REPLAY_BUDGET:-300}"
# `xargs` runs every module and fails if one fails.
# The kernel names the declaration that it rejects.
# A module without an `.olean` file fails too, because the replay cannot read it.
LEAN_NUM_THREADS=1 "${replay_env[@]}" bash -c '
  [ -n "$1" ] && export LEAN_PATH="$1:$LEAN_PATH"
  shift
  exec xargs -P "$@"' _ "$extra_path" "$jobs" -n 1 bash -c '
  begin=$SECONDS
  status=0
  REPLAY_MODULE="$3" timeout "$1" lean "$2" || status=$?
  if [ "$status" -eq 0 ]; then
    echo "$3 replayed in $((SECONDS - begin)) s"
  elif [ "$status" -eq 124 ]; then
    echo "$3 did not replay within the budget of $1 s" >&2
  else
    echo "$3 failed to replay after $((SECONDS - begin)) s" >&2
  fi
  exit "$((status != 0))"' _ "$budget" "$repo/scripts/ReplayModule.lean" < "$targets"
echo "replayed in $((SECONDS - start)) s"
