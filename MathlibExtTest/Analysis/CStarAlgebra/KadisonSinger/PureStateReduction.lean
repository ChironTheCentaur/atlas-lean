/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureStateReduction

open scoped ComplexOrder

open MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState

namespace MathlibExtTest.Analysis.CStarAlgebra.KadisonSinger.PureStateReduction

noncomputable section

-- `diagExpect` fixes the identity and the diagonal projections.
example : diagExpect 1 = 1 := diagExpect_one

example (S : Set ℕ) : diagExpect (diagProj S) = diagProj S :=
  diagExpect_of_isDiagonal (isDiagonal_diagProj S)

-- `P_S` and `P_{Sᶜ}` are complementary self-adjoint idempotents.
example (S : Set ℕ) : diagProj S * diagProj S = diagProj S ∧ star (diagProj S) = diagProj S ∧
    diagProj S + diagProj Sᶜ = 1 :=
  ⟨diagProj_mul_self S, star_diagProj S, diagProj_add_compl S⟩

-- `P_∅ = 0` and `P_univ = 1`, checked on the basis.
example : diagProj ∅ = 0 := ext_basisVec fun j => by
  rw [diagProj_basisVec]; simp

example : diagProj Set.univ = 1 := ext_basisVec fun j => by
  rw [diagProj_basisVec]; simp

/-- The point evaluation `T ↦ ⟪e_0, T e_0⟫` restricted to diagonal operators. -/
def evalZero (T : Op) : ℂ := diagEntry T 0

lemma evalZero_isDiagonalState : IsDiagonalState evalZero := by
  refine ⟨fun S T _ _ => rfl, fun a T _ => rfl, ?_, fun T hT => ?_⟩
  · simp [evalZero, diagEntry, basisVec_apply]
  · have h := hT.star.mul_apply_basisVec hT 0
    simp only [evalZero, diagEntry] at h ⊢
    rw [h, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
    simp only [ite_true, smul_eq_mul, mul_one]
    rw [hT.star_apply_basisVec, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]
    simp only [ite_true, smul_eq_mul, mul_one, diagEntry]
    rw [mul_comm, Complex.mul_conj']
    norm_cast
    positivity

-- The existence theorem applies to the point evaluation at `0`.
example : ∃ ψ : Op →ₗ[ℂ] ℂ, IsState ψ ∧ ∀ T, IsDiagonal T → ψ T = evalZero T :=
  exists_state_extension evalZero evalZero_isDiagonalState

-- Its extension is a compression by `P_{0}` and is bounded on self-adjoint operators.
example (ψ : Op →ₗ[ℂ] ℂ) (hψ : IsState ψ) (hext : ∀ T, IsDiagonal T → ψ T = evalZero T)
    (T : Op) : ψ T = ψ (diagProj {0} * T * diagProj {0}) := by
  refine state_extension_compress hψ hext ?_ T
  simp [evalZero, diagEntry, diagProj_basisVec, basisVec_apply]

example (ψ : Op →ₗ[ℂ] ℂ) (hψ : IsState ψ) (S : Op) (hS : IsSelfAdjoint S) : ‖ψ S‖ ≤ ‖S‖ :=
  state_norm_le_of_isSelfAdjoint hψ hS

-- Pure diagonal states are `{0,1}`-valued on diagonal projections.
example (φ : Op → ℂ) (hφ : IsPureDiagonalState φ) (S : Set ℕ) :
    φ (diagProj S) = 0 ∨ φ (diagProj S) = 1 :=
  hφ.diagProj_eq_zero_or_one S

end

#print axioms exists_state_extension
#print axioms IsPureDiagonalState.diagProj_eq_zero_or_one
#print axioms IsPureDiagonalState.exists_state_extension
#print axioms IsStateOn.norm_map_star_mul_sq_le
#print axioms IsStateOn.map_eq_map_compress
#print axioms IsStateOn.norm_map_le_of_isSelfAdjoint
#print axioms state_extension_compress
#print axioms state_norm_le_of_isSelfAdjoint
#print axioms diagExpect_star_mul_self

end MathlibExtTest.Analysis.CStarAlgebra.KadisonSinger.PureStateReduction
