/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The population attributable fraction: Levin and Miettinen formulas

All definitions and theorems (`miettinen`, `riskExposed`, `riskUnexposed`, `crudeRR`,
`exposedStandardizedRR`, `casePrevalence`, `levin_crudeRR_eq_causalPAF`, `levin_eq_miettinen`,
`miettinen_exposedRR_eq_causalPAF`, and `exists_levin_totalRR_ne_causalPAF`) are now proved in
`Domains.Biology.StatisticalGenetics.PopulationAttributableFraction`, which this module
re-exports.

Sources: M. L. Levin, "The occurrence of lung cancer in man", Acta Unio Int. Contra Cancrum 9
(1953) 531–541; O. S. Miettinen, "Proportion of disease caused or prevented by a given exposure,
trait or intervention", Am. J. Epidemiol. 99 (1974) 325–332; exposition in A. Khosravi,
M. Nazemipour, T. Shinozaki and M. A. Mansournia, "Population attributable fraction in
textbooks: Time to revise" (2021), formulas (4) and (5).
-/
module

public import Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
