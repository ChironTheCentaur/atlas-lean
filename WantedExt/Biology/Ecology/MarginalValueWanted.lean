/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Charnov's marginal value theorem

All definitions and theorems (`intakeRate`, `IsGainFamily`, `deriv_eq_intakeRate_of_isMaxOn`,
`isMaxOn_of_deriv_eq`, and `eq_of_intakeRate_eq`) are now proved in
`Domains.Biology.Ecology.MarginalValue`, which this module re-exports.

Sources: E. L. Charnov, "Optimal foraging, the marginal value theorem", Theor. Popul. Biol. 9
(1976) 129–136, doi:10.1016/0040-5809(76)90040-X; É. Wajnberg, P. Bernhard, F. Hamelin and
G. Boivin, "Optimal patch time allocation for time-limited foragers", Behav. Ecol. Sociobiol. 60
(2006) 1–10, doi:10.1007/s00265-005-0131-7.
-/
module

public import Domains.Biology.Ecology.MarginalValue
