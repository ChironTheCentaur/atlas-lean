/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningAddition

/-! Tests: the spinning addition theorem (P39-C4c). -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningAddition

open MvPolynomial
open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaSpin
open StatMech.Ising.Criticality.Bootstrap3D.VermaPoly

/-- #118's named Prop, at spin `2`. -/
example : SpinWardAddition 2 := spinWardAddition 2

/-- #116's pinned Prop at spin `4`, with no hypothesis left. -/
example : HRWardCompletenessSpin 4 := hrWardCompletenessSpin (by decide)

/-- `RadialGegenbauerPositivity` at spins `0` and `3`. -/
example : RadialGegenbauerPositivity 0 ∧ RadialGegenbauerPositivity 3 :=
  ⟨radialGegenbauerPositivity_all 0, radialGegenbauerPositivity_all 3⟩

/-- Infinitesimal rotation covariance of the spin-`2` Ward ket at `Δ = 7/2`. -/
example (x : Fin 3 → ℝ) (n : ℕ) :
    evx x (DT 2 0 (Ψf (ℓ := 2) (Δ := 7 / 2) (by norm_num) n)) =
      -mW 2 0 (spinWardKet (ℓ := 2) (7 / 2) x n) :=
  evx_DT_Ψf (by norm_num) 2 0 n x

/-- The spin content of `ψ_3(e₃)` at spin `2` stops at `5`. -/
example : Polynomial.aeval casW (Lagrange.nodal (Finset.range (2 + 3 + 1)) rEig)
    (spinWardKet (ℓ := 2) (7 / 2) e3 3) = 0 :=
  aeval_nodal_casW (by norm_num) 3

/-- The zonal Legendre lemma at the point `(3/5, 0, 4/5)`. -/
example {G : V} {N j : ℕ} (hG : G.IsHomogeneous N) (h01 : lRot 0 1 G = 0)
    (hΩ : omg G = C (-(2 * ((j : ℝ) * (j + 1)))) * G) :
    eval ![3 / 5, 0, 4 / 5] G = eval e3 G * (legP j).eval (4 / 5) :=
  (zonal_legendre hG h01 hΩ (by norm_num)).1

/-- The `Λ = 7` headline needs only the Casimir recursion. -/
example (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧ 1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_proved hP S

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningAddition
