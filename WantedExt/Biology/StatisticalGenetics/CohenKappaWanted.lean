/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cohen's kappa and its maximum for fixed margins

Two raters classify the same items into `k` categories with joint table `pᵢⱼ` (a probability
table: entries nonnegative, summing to `1`), row margins `pᵢ.` and column margins `p.ⱼ`. The
observed agreement is `p_o = ∑ᵢ pᵢᵢ`, the chance agreement is `p_e = ∑ᵢ pᵢ. p.ᵢ`, and Cohen's
kappa is `κ = (p_o - p_e) / (1 - p_e)`.

All definitions and theorems (`kappa_eq_one_iff`, `kappa_eq_zero_of_independent`, and
`kappa_le_kappaMax`) are now proved in `Domains.Biology.StatisticalGenetics.CohenKappa`, which
this module re-exports.

Sources: J. Cohen, "A coefficient of agreement for nominal scales", Educ. Psychol. Meas. 20
(1960) 37–46, doi:10.1177/001316446002000104.
-/
module

public import Domains.Biology.StatisticalGenetics.CohenKappa
