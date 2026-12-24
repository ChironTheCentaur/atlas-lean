/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldJoint
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldJoint`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldJoint

/--
info: 'StatMech.Ising.Scaling.Field.limitField_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.limitField_joint

/--
info: 'StatMech.Ising.Scaling.Field.JointSchwingerProperties.reflectionPositive_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.JointSchwingerProperties.reflectionPositive_complex

open MeasureTheory Filter SchwartzMap StatMech.Ising.Scaling.Field StatMech.SchwartzKernel
open scoped Matrix

/-- Inside every sequence of scales there is a limit field whose two-point function `S₂` is a
nonzero symmetric tempered distribution on `(ℝ³)²`, invariant under translations, with
`0 ≤ S₂ (ΘF ⊗ F)` for the reflection `Θ` in every plane. -/
example {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (θ : ℕ → ℕ) (μ : ProbabilityMeasure (Test 3 → ℝ)) (S₂ : 𝓢(Fin 2 → Fin 3 → ℝ, ℝ) →L[ℝ] ℝ),
      IsFieldLimit (fun n => ψ (θ n)) μ ∧ S₂ ≠ 0 ∧ (∀ F, S₂ (permS (Equiv.swap 0 1) F) = S₂ F) ∧
      (∀ b F, S₂ (shiftK b F) = S₂ F) ∧
      ∀ (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 → ∀ (c : ℝ) (F : 𝓢(Fin 1 → Fin 3 → ℝ, ℝ)),
        (∀ x, F x ≠ 0 → c ≤ u ⬝ᵥ x 0) → 0 ≤ S₂ (appendS (reflectK u c F) F) := by
  obtain ⟨K, α, -, -, hK⟩ := limitField_joint
  obtain ⟨θ, μ, hθ, hμ, -⟩ := exists_limitField_properties hψ
  obtain ⟨T, S, hT, hS⟩ := hK hμ (hψ.comp hθ)
  refine ⟨θ, μ, S 2, hμ, fun h0 => ?_, hS.symmetric 2 _, fun b F => ?_, fun u hu c F hF => ?_⟩
  · obtain ⟨f, hf⟩ := hT.nonzero
    have h1 := hS.product 2 fun _ => f
    rw [h0] at h1
    simp only [zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    linarith
  · rw [← euclidK_one, hS.euclid]
  · let G : ∀ n : Fin 2, 𝓢(Fin n → Fin 3 → ℝ, ℝ) := Fin.cons 0 (Fin.cons F finZeroElim)
    have h1 := hS.reflectionPositive u hu c 2 G fun n x hx i => by
      fin_cases n
      · exact i.elim0
      · fin_cases i; exact hF x hx
    have e0 : G 0 = 0 := rfl
    have e1 : G 1 = F := rfl
    have z1 : ∀ (m n : ℕ) (H : 𝓢(Fin n → Fin 3 → ℝ, ℝ)), S (m + n) (appendS 0 H) = 0 :=
      fun m n H => by rw [← appendB_apply, map_zero, LinearMap.zero_apply, map_zero]
    have z2 : ∀ (m n : ℕ) (H : 𝓢(Fin m → Fin 3 → ℝ, ℝ)), S (m + n) (appendS H 0) = 0 :=
      fun m n H => by rw [← appendB_apply, map_zero, map_zero]
    simp only [Fin.sum_univ_two, e0, e1, map_zero, z1, z2, zero_add] at h1
    exact h1

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldJoint
