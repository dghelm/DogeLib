#!/usr/bin/env bash
# A C++ compiler for the planted build of the Core harness with a fault in
# `merkle.partial_tree_extract` (design record 0015, stage 7; docs/core-harness.md).
#
# It runs the compiler that PLANTED_CXX names, g++ by default, with the define
# CORE_PLANTED_PMT_FAULT. With that define, `merkle.partial_tree_extract` of
# harness/core/core_oracle.cpp reports each position of a match one too high.
# Pass the absolute path of this file as CXX to scripts/build_core_harness.sh,
# with a build directory other than build/core-harness. No gate uses the
# resulting program as Core.
exec "${PLANTED_CXX:-g++}" -DCORE_PLANTED_PMT_FAULT "$@"
