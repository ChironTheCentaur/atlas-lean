/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Collapsibility and the noncollapsibility of the odds ratio

All definitions and theorems (`odds`, `crudeRisk_eq_mixture`, `riskDifference_riskRatio_collapse`,
`marginalOddsRatio_strictly_between`, and `marginalOddsRatio_eq_of_no_assoc`) are now proved in
`Domains.Biology.StatisticalGenetics.AssociationTests.RiskEffectCollapsibility`, which this module
re-exports.

Sources: S. Greenland, J. M. Robins and J. Pearl, "Confounding and collapsibility in causal
inference", Statist. Sci. 14 (1999) 29–46, pp. 37–39 and Tables 1–2, crediting M. H. Gail
(1986) for the odds-ratio statement.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.RiskEffectCollapsibility
