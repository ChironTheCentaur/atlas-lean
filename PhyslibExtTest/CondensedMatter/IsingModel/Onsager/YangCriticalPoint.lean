/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangCriticalPoint

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.YangCriticalPoint`
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangCriticalPoint

open StatMech StatMech.Onsager

example : Ising.betaC 2 = (1 / 2) * Real.log (1 + Real.sqrt 2) :=
  ising2D_betaC_eq_half_log

example : Ising.magnetization 2 (Ising.betaC 2) = 0 :=
  ising2D_magnetization_at_betaC_eq_zero

example : FK.fkPc 2 2 = Real.sqrt 2 / (1 + Real.sqrt 2) :=
  fkPc_two_two_eq_sqrt_div

example (β : ℝ) (hβ : 0 ≤ β) : Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_nonneg hβ

#print axioms ising2D_magnetization_mono
#print axioms ising2D_magnetization_zero
#print axioms ising2D_magnetization_eq_zero_of_le
#print axioms ising2D_magnetization_eq_yang_of_nonneg
#print axioms ising2D_betaC_eq_ons_betaC
#print axioms ising2D_betaC_eq_half_log
#print axioms ising2D_magnetization_at_betaC_eq_zero
#print axioms fkPc_two_two_eq_two_sub_sqrt_two
#print axioms fkPc_two_two_eq_sqrt_div

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangCriticalPoint
