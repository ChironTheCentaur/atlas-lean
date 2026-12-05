/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureStateExtension

open scoped ComplexOrder

open MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState

namespace MathlibExtTest.Analysis.CStarAlgebra.KadisonSinger.PureStateExtension

noncomputable section

-- Truncations are nested contractions.
example (n : ℕ) : trunc n * trunc (n + 1) = trunc n ∧ ‖trunc n‖ ≤ 1 :=
  ⟨trunc_mul_trunc (Nat.le_succ n), norm_trunc_le n⟩

-- The `n × n` block of an operator is no larger than the operator.
open scoped Matrix.Norms.L2Operator in
example (n : ℕ) (X : Op) : ‖finMatrix n X‖ ≤ ‖X‖ := norm_finMatrix_le n X

-- The colour classes of any colouring partition the identity.
example (col : ℕ → Fin 3) : ∑ j, diagProj (col ⁻¹' {j}) = 1 := sum_diagProj_preimage col

-- Infinite paving, applied to `H = 0`.
example (ε : ℝ) (hε : 0 < ε) : ∃ r : ℕ, 0 < r ∧ ∃ col : ℕ → Fin r, ∀ j,
    ‖diagProj (col ⁻¹' {j}) * (0 : Op) * diagProj (col ⁻¹' {j})‖ ≤ ε := by
  obtain ⟨r, hr, h⟩ := paving_ell2 ε hε
  refine ⟨r, hr, h 0 ?_ (fun i => by simp [diagEntry]) (by simp)⟩
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_zero]

-- Off-diagonal parts are invisible to every extension of a pure diagonal state.
example (φ : Op → ℂ) (hφ : IsPureDiagonalState φ) (ψ : Op →ₗ[ℂ] ℂ) (hψ : IsState ψ)
    (hext : ∀ T, IsDiagonal T → ψ T = φ T) (T : Op) : ψ (T - diagExpect T) = 0 :=
  hφ.map_eq_zero_of_diagEntry hψ hext (diagEntry_sub_diagExpect T)

-- Two state extensions of a pure diagonal state agree everywhere.
example (φ : Op → ℂ) (hφ : IsPureDiagonalState φ) (ψ ψ' : Op →ₗ[ℂ] ℂ) (hψ : IsState ψ)
    (hψ' : IsState ψ') (hext : ∀ T, IsDiagonal T → ψ T = φ T)
    (hext' : ∀ T, IsDiagonal T → ψ' T = φ T) : ψ = ψ' :=
  LinearMap.ext fun T => by
    rw [hφ.map_eq_comp_diagExpect hψ hext, hφ.map_eq_comp_diagExpect hψ' hext']

-- The headline theorem.
example : pureStateUniqueExtension := pureStateUniqueExtension_holds

end

#print axioms norm_le_of_forall_trunc
#print axioms paving_ell2
#print axioms IsPureDiagonalState.map_eq_zero_of_norm_le_one
#print axioms IsPureDiagonalState.map_eq_comp_diagExpect
#print axioms pureStateUniqueExtension_holds

end MathlibExtTest.Analysis.CStarAlgebra.KadisonSinger.PureStateExtension
