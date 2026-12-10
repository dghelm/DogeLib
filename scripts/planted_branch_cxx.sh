#!/usr/bin/env bash
# A C++ compiler for the planted branch-fault build of the Core harness
# (design record 0015, stage 4, exit condition 2; docs/core-harness.md).
#
# It runs the compiler that PLANTED_CXX names, g++ by default, with the define
# CORE_PLANTED_BRANCH_FAULT. With that define, `merkle.root_from_branch` of
# harness/core/core_oracle.cpp folds with the low bit of the index inverted.
# Pass the absolute path of this file as CXX to scripts/build_core_harness.sh,
# with a build directory other than build/core-harness. No gate uses the
# resulting program as Core.
exec "${PLANTED_CXX:-g++}" -DCORE_PLANTED_BRANCH_FAULT "$@"
