/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Mantel–Haenszel summary chi-square and summary odds ratio

All definitions and theorems (`expectedCount`, `countVariance`, `summaryOddsRatio`,
`summaryChiSquare`, `sub_expectedCount`, `correctedChiSquare_eq`, `summaryOddsRatio_eq_weighted`,
`summaryOddsRatio_eq_of_common`, `summaryOddsRatio_eq_one_iff`, and `summaryChiSquare_eq_zero_iff`)
are now proved in `Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel`, which
this module re-exports.

Sources: N. Mantel and W. Haenszel, "Statistical aspects of the analysis of data from
retrospective studies of disease", J. Natl. Cancer Inst. 22 (1959) 719–748, pp. 734–736.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel
