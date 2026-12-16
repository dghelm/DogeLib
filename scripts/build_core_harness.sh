#!/usr/bin/env bash
# Build the Dogecoin Core harness, harness/core/core_oracle.cpp, against
# Core's own libraries at the commit that SOURCES.md pins. The harness links
# Core's server library, and harness/core/core_validation.cpp includes Core's
# src/validation.cpp and src/timedata.cpp as text.
#
# Usage: scripts/build_core_harness.sh [--trap-overflow [--planted-set-fault]] [--coverage] [--branch-bound-patch | --external-patch FILE SHA256 LABEL] [--revision COMMIT] <core-git-repo> <build-dir>
#
# --trap-overflow also builds <build-dir>/core-oracle-trap, the harness of the
# Core pass (design record 0011, section 3.2). It compiles Core's
# src/validation.cpp (through harness/core/core_validation.cpp) and
# src/coins.cpp, which hold the sums of ConnectBlock, with
# -fsanitize=signed-integer-overflow -fno-sanitize-recover. A signed overflow
# in those files then ends the program instead of being undefined behaviour.
# The libraries and core-oracle are the same as without the option.
#
# --planted-set-fault, with --trap-overflow, also builds
# <build-dir>/core-oracle-planted-set for the self-test of design record 0013,
# stage 4, exit condition 1. It is core-oracle-trap with one more define,
# CORE_PLANTED_SET_FAULT, in the harness unit: the map that carries the coin
# set (harness/core/core_block_validate.inc) loses the coinbase flag of each
# entry that it returns. Core's CCoinsViewDB, the other carrier, does not. Its
# --version output has "planted": "set-fault", and no replay counts it as Core.
# The other programs are the same as without the option.
#
# --coverage also builds <build-dir>/core-oracle-coverage, a measurement tool
# outside CI (design record 0013, section 9.2, and decision 13). It compiles
# harness/core/core_validation.cpp, the unit that includes Core's
# src/validation.cpp, with gcc's --coverage at -O0, so that each line keeps its
# own count. The object and its notes file stay in <build-dir>/coverage. Each
# run of core-oracle-coverage adds its counts to
# <build-dir>/coverage/core_validation.gcda, and gcov reads them from there.
# The other units, the libraries and core-oracle are the same as without the
# option. No verdict comes from this build.
#
# --external-patch FILE SHA256 LABEL builds core-oracle-LABEL from a copy
# of validation.cpp. See docs/core-harness.md for the patch interface.
#
# --branch-bound-patch also builds <build-dir>/core-oracle-branch-bound, a
# second implementation of the proposed revision AuxPowCoinbaseBranchBound
# (design record 0018, section 10.5). It copies the pinned src/validation.cpp
# to <build-dir>/branch-bound, applies
# harness/core/patches/auxpow-coinbase-branch-bound.patch to the copy, and
# compiles the two harness units with -DCORE_PATCH_LABEL and that
# directory first on the include path. The copy, the objects and every other
# file of this step stay in <build-dir>/branch-bound. The exported tree of
# Core does not change. The program takes the argument
# `coinbase_branch_bound_height` of block.validate, and its --version output
# has "patched": "auxpow-coinbase-branch-bound". It is not Core: no gate of the
# baseline uses it. The other programs are built by the same commands as
# without the option, which removes core-oracle-branch-bound.
#
# --revision builds against another Core commit for a labelled replay
# (design record 0009, section 9.2). It needs a build directory other than
# build/core-harness. The first line of core.stamp is then
# `revision <commit>` instead of `pin <commit>`, <build-dir>/core.revision
# holds the commit, and both programs report it as `core_revision` in their
# --version output. Without --revision the build and
# its output are unchanged. The option never changes the pin.
#
# The script exports the pinned tree with `git archive`, so the build never
# touches the clone's working tree, and the clone may be checked out at any
# commit that contains the pin. It writes <build-dir>/core-oracle and <build-dir>/core-signer.
#
# The Core libraries are reused when <build-dir>/core.stamp matches the pin,
# this script, the compilers and the flags. The harness itself is always
# compiled again.
#
# The build needs the development files of OpenSSL and libevent.
# scripts/core_boost.sh supplies Boost: an installed one that BOOST_ROOT names,
# or Boost 1.70.0, which it builds into <build-dir>/boost.
#
# Environment: JOBS (default 8), CC, CXX, BOOST_ROOT, BOOST_ARCHIVE.
set -euo pipefail

PIN=e0a1c157791544e818c901bd9341896965afbf9d
revision=
trap=
coverage=
branch_bound=
external=
planted=
usage="usage: $0 [--trap-overflow [--planted-set-fault]] [--coverage] [--branch-bound-patch | --external-patch FILE SHA256 LABEL] [--revision COMMIT] <core-git-repo> <build-dir>"
while :; do
  case "${1:-}" in
    --trap-overflow) trap=1; shift ;;
    --coverage) coverage=1; shift ;;
    --branch-bound-patch) branch_bound=1; shift ;;
    --external-patch)
      [ "$#" -ge 4 ] && [ -z "$external" ] || { echo "$usage" >&2; exit 2; }
      external=1
      patch_file=$2
      expected=$3
      label=$4
      shift 4 ;;
    --planted-set-fault) planted=1; shift ;;
    *) break ;;
  esac
done
if [ "${1:-}" = --revision ]; then
  [ "$#" -eq 4 ] || { echo "$usage" >&2; exit 2; }
  revision=$2
  shift 2
fi

if [ "$#" -ne 2 ]; then
  echo "$usage" >&2
  exit 2
fi
if [ -n "$planted" ] && [ -z "$trap" ]; then
  echo "error: --planted-set-fault needs --trap-overflow" >&2
  exit 2
fi

repo=$1
revision_flags=()
if [ -n "$revision" ]; then
  PIN=$(git -C "$repo" rev-parse --verify "$revision^{commit}")
  # An explicit replay build cannot reuse the default CI directory.
  case "$(realpath -m "$2")" in
    "$(realpath -m "$(dirname "$0")/../build/core-harness")")
      echo "error: use a separate directory for --revision" >&2; exit 2 ;;
  esac
  revision_flags=("-DCORE_BUILD_REVISION=\"$PIN\"")
fi
mkdir -p "$2"
build=$(cd "$2" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
# shellcheck source=scripts/core_boost.sh
. "$here/scripts/core_boost.sh"
jobs=${JOBS:-8}
cc=${CC:-gcc}
cxx=${CXX:-g++}
tree=$build/core
src=$tree/src

if [ -n "$external" ]; then
  if [ -n "$branch_bound$revision" ] || ! [[ $label =~ ^[a-z0-9][a-z0-9_-]*$ ]]; then
    echo "error: use one labelled patch at the pin" >&2; exit 2
  fi
  case "$label" in
    trap|coverage|planted-*|branch-bound|auxpow-coinbase-branch-bound)
      echo "error: reserved patch label" >&2; exit 2 ;;
  esac
  patch_dir=$build/patch-$label
  program=$build/core-oracle-$label
elif [ -n "$branch_bound" ]; then
  patch_file=$here/harness/core/patches/auxpow-coinbase-branch-bound.patch
  expected=9af2ba16191c348bdf14f622d335176b23e3d355b40b00f53bf8b7a5765be12c
  label=auxpow-coinbase-branch-bound
  patch_dir=$build/branch-bound
  program=$build/core-oracle-branch-bound
fi

if [ -n "$external$branch_bound" ]; then
  # Check and apply the same bytes before the library build. Keep Git
  # outside the enclosing worktree so paths start at the copy's root.
  rm -f "$program"
  rm -rf "$patch_dir"
  mkdir -p "$patch_dir/src"
  cp -- "$patch_file" "$patch_dir/change.patch"
  actual=$(sha256sum < "$patch_dir/change.patch" | cut -d' ' -f1)
  if [ "$actual" != "$expected" ]; then
    echo "error: patch SHA-256 mismatch" >&2; exit 1
  fi
  git -C "$repo" show "$PIN:src/validation.cpp" > "$patch_dir/src/validation.cpp"
  (
    cd "$patch_dir"
    export GIT_CEILING_DIRECTORIES="$build"
    paths=$(git apply --numstat change.patch | cut -f3-)
    if [ "$paths" != src/validation.cpp ]; then
      echo "error: patch must change only src/validation.cpp" >&2; exit 1
    fi
    git apply change.patch
    test -f src/validation.cpp && test ! -L src/validation.cpp || exit 1
  )
  patch_flags=("-DCORE_PATCH_LABEL=\"$label\"")
  if [ -n "$branch_bound" ]; then patch_flags+=(-DCORE_BRANCH_BOUND_PATCH); fi
fi

# Core's configure adds -std=c++11 to CXX. The harness is compiled the same way.
core_cxxflags="-O2 -ffunction-sections -fdata-sections"
core_cflags="-O2"
# The options of scripts/build_core_node.sh. The daemon stays enabled, so that
# configure sets up libdogecoin_server.a, but the build never links dogecoind.
configure_options=(--without-gui --disable-wallet --disable-tests --disable-bench --disable-zmq
  --without-miniupnpc --disable-scrypt-sse2 --disable-shared --with-pic)

stamp_text() {
  if [ -n "$revision" ]; then echo "revision $PIN"; else echo "pin $PIN"; fi
  echo "script $(sha256sum "$here/scripts/build_core_harness.sh" | cut -d' ' -f1)"
  echo "boost script $(sha256sum "$here/scripts/core_boost.sh" | cut -d' ' -f1)"
  echo "cc $("$cc" --version | head -n1)"
  echo "cxx $("$cxx" --version | head -n1)"
  echo "machine $(uname -m)"
  echo "scrypt generic (--disable-scrypt-sse2)"
  boost_stamp_line
  echo "configure ${configure_options[*]}"
  echo "cflags $core_cflags"
  echo "cxxflags $core_cxxflags"
}

# The signer links these objects and libraries, as it did before the harness
# linked the server library.
signer_libs=(
  "$build/checkpoints.o"
  "$build/auxpow.o"
  "$build/pow.o"
  "$build/chain.o"
  "$build/dogecoin.o"
  "$build/chainparams.o"
  "$build/chainparamsbase.o"
  "$src/libdogecoin_consensus.a"
  "$src/crypto/libdogecoin_crypto.a"
  "$src/secp256k1/.libs/libsecp256k1.a"
)

# The harness links what dogecoind links (src/Makefile.am, dogecoind_LDADD),
# in that order.
oracle_libs=(
  "$src/libdogecoin_server.a"
  "$src/libdogecoin_common.a"
  "$src/univalue/.libs/libunivalue.a"
  "$src/libdogecoin_util.a"
  "$src/libdogecoin_consensus.a"
  "$src/crypto/libdogecoin_crypto.a"
  "$src/leveldb/libleveldb.a"
  "$src/leveldb/libmemenv.a"
  "$src/secp256k1/.libs/libsecp256k1.a"
)

libs_present() {
  local f
  for f in "${signer_libs[@]}" "${oracle_libs[@]}"; do
    [ -f "$f" ] || return 1
  done
}

if [ -f "$build/core.stamp" ] && [ "$(cat "$build/core.stamp")" = "$(stamp_text)" ] && libs_present; then
  echo "core libraries: reusing $build/core.stamp"
else
  if ! git -C "$repo" cat-file -e "$PIN^{commit}" 2>/dev/null; then
    echo "error: $repo does not contain commit $PIN" >&2
    exit 1
  fi
  rm -rf "$tree" "$build/core.stamp"
  mkdir -p "$tree"
  git -C "$repo" archive "$PIN" | tar -x -C "$tree"

  [ -n "${BOOST_ROOT:-}" ] || build_boost "$build" "$jobs"
  boost=$(boost_root "$build")
  (
    cd "$tree"
    ./autogen.sh
    ./configure "${configure_options[@]}" --with-boost="$boost" --with-boost-libdir="$boost/lib" \
      CC="$cc" CXX="$cxx" CFLAGS="$core_cflags" CXXFLAGS="$core_cxxflags"
    make -C src -j"$jobs" libdogecoin_server.a libdogecoin_common.a libdogecoin_util.a \
      libdogecoin_consensus.a crypto/libdogecoin_crypto.a univalue/libunivalue.la \
      leveldb/libleveldb.a leveldb/libmemenv.a secp256k1/libsecp256k1.la
    # The harness needs the archives, the headers and two source files. The
    # objects would only enlarge a cached build directory.
    find src -name '*.o' -delete
  )
  # The signer gets work and parameter objects without the rest of the server.
  # The linker discards unrelated functions and their server dependencies.
  for unit in checkpoints auxpow pow chain dogecoin chainparams chainparamsbase; do
    "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H \
      -I"$src" -I"$src/config" -I"$src/univalue/include" -isystem "$boost/include" \
      -c "$src/$unit.cpp" -o "$build/$unit.o"
  done
  libs_present || { echo "error: a Core library is missing after the build" >&2; exit 1; }
  stamp_text > "$build/core.stamp"
fi

boost=$(boost_root "$build")

# The harness. core_validation.cpp is the unit that includes validation.cpp.
set -x
"$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H \
  -I"$src" -I"$src/config" -I"$src/univalue/include" -I"$src/secp256k1/include" \
  -I"$src/leveldb/include" -isystem "$boost/include" \
  -o "$build/core-oracle" \
  "${revision_flags[@]}" "$here/harness/core/core_oracle.cpp" "$here/harness/core/core_validation.cpp" \
  "${oracle_libs[@]}" \
  -L"$boost/lib" -lboost_system -lboost_filesystem -lboost_program_options -lboost_thread -lboost_chrono \
  -lssl -lcrypto -levent_pthreads -levent -pthread
set +x
echo "built $build/core-oracle against:"
cat "$build/core.stamp"

if [ -n "$trap" ]; then
  # The same harness, with the two files of ConnectBlock's sums under the
  # sanitizer. core_validation.cpp includes validation.cpp as text. The object
  # of coins.cpp comes before the libraries, so the link takes no archive
  # member that defines the same symbols.
  trap_flags=(-fsanitize=signed-integer-overflow -fno-sanitize-recover=signed-integer-overflow)
  includes=(-I"$src" -I"$src/config" -I"$src/univalue/include" -I"$src/secp256k1/include"
    -I"$src/leveldb/include" -isystem "$boost/include")
  set -x
  "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H -DCORE_TRAP_OVERFLOW "${includes[@]}" "${revision_flags[@]}" \
    -c "$here/harness/core/core_oracle.cpp" -o "$build/trap-core_oracle.o"
  "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H "${trap_flags[@]}" "${includes[@]}" \
    -c "$here/harness/core/core_validation.cpp" -o "$build/trap-core_validation.o"
  "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H "${trap_flags[@]}" "${includes[@]}" \
    -c "$src/coins.cpp" -o "$build/trap-coins.o"
  "$cxx" -std=c++11 "${trap_flags[@]}" -o "$build/core-oracle-trap" \
    "$build/trap-core_oracle.o" "$build/trap-core_validation.o" "$build/trap-coins.o" \
    "${oracle_libs[@]}" \
    -L"$boost/lib" -lboost_system -lboost_filesystem -lboost_program_options -lboost_thread -lboost_chrono \
    -lssl -lcrypto -levent_pthreads -levent -pthread
  set +x
  echo "built $build/core-oracle-trap"
  if [ -n "$planted" ]; then
    # Only the harness unit changes. The objects of validation.cpp and coins.cpp
    # are those of core-oracle-trap.
    set -x
    "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H -DCORE_TRAP_OVERFLOW -DCORE_PLANTED_SET_FAULT "${includes[@]}" \
      "${revision_flags[@]}" -c "$here/harness/core/core_oracle.cpp" -o "$build/planted-core_oracle.o"
    "$cxx" -std=c++11 "${trap_flags[@]}" -o "$build/core-oracle-planted-set" \
      "$build/planted-core_oracle.o" "$build/trap-core_validation.o" "$build/trap-coins.o" \
      "${oracle_libs[@]}" \
      -L"$boost/lib" -lboost_system -lboost_filesystem -lboost_program_options -lboost_thread -lboost_chrono \
      -lssl -lcrypto -levent_pthreads -levent -pthread
    set +x
    rm -f "$build/planted-core_oracle.o"
    echo "built $build/core-oracle-planted-set"
  else
    rm -f "$build/core-oracle-planted-set"
  fi
  rm -f "$build/trap-core_oracle.o" "$build/trap-core_validation.o" "$build/trap-coins.o"
fi

if [ -n "$coverage" ]; then
  # The same harness, with the unit that includes validation.cpp under gcc's
  # coverage option. -O0 keeps one count for each line of Core's source. The
  # object stays in coverage/, beside its notes file core_validation.gcno, and
  # a run writes core_validation.gcda there. A new build removes old counts.
  covdir=$build/coverage
  rm -rf "$covdir"
  mkdir -p "$covdir"
  includes=(-I"$src" -I"$src/config" -I"$src/univalue/include" -I"$src/secp256k1/include"
    -I"$src/leveldb/include" -isystem "$boost/include")
  set -x
  "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H "${includes[@]}" "${revision_flags[@]}" \
    -c "$here/harness/core/core_oracle.cpp" -o "$covdir/core_oracle.o"
  "$cxx" -std=c++11 -O0 --coverage -DHAVE_CONFIG_H "${includes[@]}" \
    -c "$here/harness/core/core_validation.cpp" -o "$covdir/core_validation.o"
  "$cxx" -std=c++11 --coverage -o "$build/core-oracle-coverage" \
    "$covdir/core_oracle.o" "$covdir/core_validation.o" \
    "${oracle_libs[@]}" \
    -L"$boost/lib" -lboost_system -lboost_filesystem -lboost_program_options -lboost_thread -lboost_chrono \
    -lssl -lcrypto -levent_pthreads -levent -pthread
  set +x
  rm -f "$covdir/core_oracle.o"
  echo "built $build/core-oracle-coverage, with counts in $covdir"
fi

if [ -n "$external$branch_bound" ]; then
  includes=(-I"$patch_dir/src" -I"$src" -I"$src/config" -I"$src/univalue/include" -I"$src/secp256k1/include"
    -I"$src/leveldb/include" -isystem "$boost/include")
  set -x
  "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H "${patch_flags[@]}" "${includes[@]}" "${revision_flags[@]}" \
    -c "$here/harness/core/core_oracle.cpp" -o "$patch_dir/core_oracle.o"
  "$cxx" -std=c++11 $core_cxxflags -DHAVE_CONFIG_H "${patch_flags[@]}" "${includes[@]}" \
    -c "$here/harness/core/core_validation.cpp" -o "$patch_dir/core_validation.o"
  "$cxx" -std=c++11 -o "$program" \
    "$patch_dir/core_oracle.o" "$patch_dir/core_validation.o" \
    "${oracle_libs[@]}" \
    -L"$boost/lib" -lboost_system -lboost_filesystem -lboost_program_options -lboost_thread -lboost_chrono \
    -lssl -lcrypto -levent_pthreads -levent -pthread
  set +x
  echo "built $program, with the patched source in $patch_dir"
elif [ -z "$external" ]; then
  rm -rf "$build/branch-bound" "$build/core-oracle-branch-bound"
fi

# UniValue parses the signer's requests. Compile every library source that the
# pinned sources.mk lists.
univalue_sources=$(sed -n 's|^UNIVALUE_LIB_SOURCES_INT += %reldir%/\(.*\.cpp\)$|\1|p' "$src/univalue/sources.mk")
if [ -z "$univalue_sources" ]; then
  echo "error: no UniValue sources in $src/univalue/sources.mk" >&2
  exit 1
fi
univalue_paths=()
for f in $univalue_sources; do
  univalue_paths+=("$src/univalue/$f")
done

# The fixture signer uses Core's key and randomness code, plus its secure pool.
"$cxx" -std=c++11 $core_cxxflags -Wl,--gc-sections -DHAVE_CONFIG_H \
  -I"$src" -I"$src/config" -I"$src/univalue/include" -I"$src/secp256k1/include" \
  -isystem "$boost/include" \
  "-DCORE_SIGNER_BLOB=\"$(git hash-object "$here/harness/core/core_signer.cpp")\"" \
  "-DCORE_SIGNER_REQUEST_BLOB=\"$(git hash-object "$here/harness/core/core_signer_main.cpp")\"" \
  -o "$build/core-signer" \
  "${revision_flags[@]}" "$here/harness/core/core_signer_main.cpp" "$src/key.cpp" "$src/random.cpp" \
  "$src/support/lockedpool.cpp" "$src/support/cleanse.cpp" "${univalue_paths[@]}" \
  "${signer_libs[@]}" -lcrypto -pthread
echo "built $build/core-signer"

# Explicit replay builds label their binaries without changing default output.
# A pin build removes the label of an earlier revision build in the same directory.
if [ -n "$revision" ]; then
  printf "%s\n" "$PIN" > "$build/core.revision"
else
  rm -f "$build/core.revision"
fi
