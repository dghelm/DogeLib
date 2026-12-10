#!/usr/bin/env bash
# The import check of the optional package CurveProofs (design record 0016, section 5) must pass
# on the package as it is, and fail when a module of the package imports a proposed revision.
# The check must also refuse a package that it does not know.
#
# The rules for Aeneas and Refinement cannot be planted: the package does not require them, so a
# module that imports one does not compile. Those two rules hold by the dependencies of the lakefile.
#
# Run from anywhere, after `lake build` and `lake -d CurveProofs build`.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
FAIL=0
mkdir -p .lane
WORK=$(mktemp -d .lane/curve-proofs-boundaries.XXXXXX)
PLANTED=CurveProofs/CurveProofs/ImportBoundaryPlanted.lean
OUT=CurveProofs/.lake/build/lib/lean/CurveProofs/ImportBoundaryPlanted
if [[ -e "$PLANTED" ]]; then
  echo "FAIL: fixture path $PLANTED already exists"; exit 1
fi
trap 'rm -rf "$WORK"; rm -f "$PLANTED" "$OUT".*' EXIT

check() { lake -d CurveProofs env lean --run scripts/CheckImportBoundaries.lean --package "$@"; }

if check CurveProofs >"$WORK/default" 2>&1; then
  echo "ok:   the package passes"
else
  echo "FAIL: the package does not pass"; cat "$WORK/default"; FAIL=1
fi

# Plant a module of the package that imports the proposal library of the root package.
cat >"$PLANTED" <<'EOF'
module
public import DogeLib.Proposals
EOF
if ! lake -d CurveProofs env lean -o "$OUT.olean" "$PLANTED" >"$WORK/build" 2>&1; then
  echo "FAIL: the planted module does not compile"; cat "$WORK/build"; exit 1
fi
if check CurveProofs CurveProofs.ImportBoundaryPlanted >"$WORK/planted" 2>&1; then
  echo "FAIL: a module of the package that imports DogeLib.Proposals passed"; cat "$WORK/planted"; FAIL=1
elif grep -qx 'forbidden import in the package CurveProofs: DogeLib.Proposals' "$WORK/planted" \
    && grep -qx 'forbidden import in the package CurveProofs: DogeLib.Proposals.Framework.Script' "$WORK/planted"; then
  echo "ok:   a module of the package that imports DogeLib.Proposals fails, and the check names the proposal modules"
else
  echo "FAIL: the planted proposal import was not named"; cat "$WORK/planted"; FAIL=1
fi

check Unknown >"$WORK/unknown" 2>&1
if [[ $? -eq 2 ]] && grep -q 'unknown package Unknown' "$WORK/unknown"; then
  echo "ok:   an unknown package is refused"
else
  echo "FAIL: an unknown package was not refused"; cat "$WORK/unknown"; FAIL=1
fi

exit "$FAIL"
