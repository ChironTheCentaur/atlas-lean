/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Good–Turing estimate of the missing mass

All definitions and theorems (`expect_missingMass` and `expect_massSeen`) are now proved in
`Domains.Biology.StatisticalGenetics.GoodTuring`, which this module re-exports.

Sources: I. J. Good, "The population frequencies of species and the estimation of population
parameters", Biometrika 40 (1953) 237–264, doi:10.1093/biomet/40.3-4.237, eqs. 6, 9, 11 and 15.
-/
module

public import Domains.Biology.StatisticalGenetics.GoodTuring
