/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Mazur's Scottish Book Problem 91

Proves `mazur91_refuted`: the 2-dimensional real Banach space `ℓ^∞(2)` (`ULift (Fin 2 → ℝ)` with
the supremum norm) is linearly isometric to its strong dual `ℓ^1(2)` via the `π/4`-rotated map
`v ↦ (x ↦ ((v 0 + v 1) / 2) * x 0 + ((v 0 - v 1) / 2) * x 1)`, yet violates the parallelogram law
at `![1, 0]` and `![0, 1]`, so its norm is not induced by any inner product.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.ScottishBook91Wanted

/-- **Mazur's Problem 91 (Scottish Book), Banach-space form.** This is the proposition that
every finite-dimensional real normed space $E$ that is linearly isometric to its dual
space $E^*$ (the continuous linear functionals on $E$ with the operator norm) is an inner
product space, that is, its norm is induced by some inner product on $E$.

Mazur's original formulation asks whether, for every $n$, a convex body in $\mathbb{R}^n$
that is affinely equivalent to its conjugate (polar) body is necessarily an ellipsoid. -/
def ScottishBookProblem91Claim : Prop :=
  ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E],
    Module.finrank ℝ E = n →
    (∃ _ : E ≃ₗᵢ[ℝ] StrongDual ℝ E, True) →
    ∃ _ : InnerProductSpace ℝ E, True

private theorem norm_fin2 (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1)

private theorem half_abs_add_add_half_abs_sub (a b : ℝ) :
    |a + b| / 2 + |a - b| / 2 = max |a| |b| := by
  rcases le_total (a + b) 0 with h1 | h1 <;> rcases le_total (a - b) 0 with h2 | h2 <;>
    rcases le_total a 0 with h3 | h3 <;> rcases le_total b 0 with h4 | h4 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, max_def, h1, h2, h3, h4] <;>
    split_ifs <;> linarith

private noncomputable def dualMapLinear (v : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (v 0 + v 1) / 2 * x 0 + (v 0 - v 1) / 2 * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def dualMap (v : Fin 2 → ℝ) : StrongDual ℝ (Fin 2 → ℝ) :=
  (dualMapLinear v).mkContinuous ‖v‖ fun x => by
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    have hnorm : ‖v‖ = |v 0 + v 1| / 2 + |v 0 - v 1| / 2 := by
      rw [norm_fin2, half_abs_add_add_half_abs_sub]
    rw [Real.norm_eq_abs, hnorm]
    change |(v 0 + v 1) / 2 * x 0 + (v 0 - v 1) / 2 * x 1| ≤ _
    calc |(v 0 + v 1) / 2 * x 0 + (v 0 - v 1) / 2 * x 1|
        ≤ |(v 0 + v 1) / 2 * x 0| + |(v 0 - v 1) / 2 * x 1| := abs_add_le _ _
      _ = |v 0 + v 1| / 2 * |x 0| + |v 0 - v 1| / 2 * |x 1| := by simp [abs_mul, abs_div]
      _ ≤ |v 0 + v 1| / 2 * ‖x‖ + |v 0 - v 1| / 2 * ‖x‖ := by gcongr
      _ = (|v 0 + v 1| / 2 + |v 0 - v 1| / 2) * ‖x‖ := by ring

private theorem dualMap_apply (v x : Fin 2 → ℝ) :
    dualMap v x = (v 0 + v 1) / 2 * x 0 + (v 0 - v 1) / 2 * x 1 := rfl

private theorem norm_dualMap (v : Fin 2 → ℝ) : ‖dualMap v‖ = ‖v‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
  · let x : Fin 2 → ℝ :=
      ![if 0 ≤ v 0 + v 1 then (1 : ℝ) else -1, if 0 ≤ v 0 - v 1 then (1 : ℝ) else -1]
    have hx : ‖x‖ = 1 := by
      rw [norm_fin2]
      change max |if 0 ≤ v 0 + v 1 then (1 : ℝ) else -1|
        |if 0 ≤ v 0 - v 1 then (1 : ℝ) else -1| = 1
      split_ifs <;> norm_num
    have hval : dualMap v x = ‖v‖ := by
      rw [dualMap_apply, norm_fin2, ← half_abs_add_add_half_abs_sub]
      change (v 0 + v 1) / 2 * (if 0 ≤ v 0 + v 1 then 1 else -1) +
        (v 0 - v 1) / 2 * (if 0 ≤ v 0 - v 1 then 1 else -1) = _
      by_cases h1 : 0 ≤ v 0 + v 1 <;> by_cases h2 : 0 ≤ v 0 - v 1 <;>
        simp only [h1, h2, ↓reduceIte]
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; ring
      · rw [abs_of_nonneg h1, abs_of_neg (lt_of_not_ge h2)]; ring
      · rw [abs_of_neg (lt_of_not_ge h1), abs_of_nonneg h2]; ring
      · rw [abs_of_neg (lt_of_not_ge h1), abs_of_neg (lt_of_not_ge h2)]; ring
    have hle := (dualMap v).le_opNorm x
    rw [hval, hx, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] at hle
    exact hle

private noncomputable def dualIso : (Fin 2 → ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (Fin 2 → ℝ) where
  toFun := dualMap
  map_add' u v := by
    ext x
    simp only [dualMap_apply, FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c v := by
    ext x
    simp only [dualMap_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
  invFun f := ![f ![1, 0] + f ![0, 1], f ![1, 0] - f ![0, 1]]
  left_inv v := by
    ext i
    fin_cases i <;> simp [dualMap_apply] <;> ring
  right_inv f := by
    ext x
    have hx : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • (![0, 1] : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_rhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, dualMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  norm_map' := norm_dualMap

private noncomputable def uliftDownIso.{u} :
    ULift.{u} (Fin 2 → ℝ) ≃ₗᵢ[ℝ] (Fin 2 → ℝ) where
  toFun := ULift.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

private noncomputable def uliftDownCLM.{u} :
    ULift.{u} (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  uliftDownIso.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def uliftUpCLM.{u} :
    (Fin 2 → ℝ) →L[ℝ] ULift.{u} (Fin 2 → ℝ) :=
  uliftDownIso.symm.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def uliftDualIso.{u} :
    ULift.{u} (Fin 2 → ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (ULift.{u} (Fin 2 → ℝ)) where
  toFun v := (dualIso v.down).comp uliftDownCLM
  map_add' u v := by
    ext x
    simp only [ULift.add_down, map_add, ContinuousLinearMap.comp_apply,
      FunLike.coe_add, Pi.add_apply]
  map_smul' c v := by
    ext x
    simp only [ULift.smul_down, map_smul, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
  invFun f := ULift.up (dualIso.symm (f.comp uliftUpCLM))
  left_inv v := by
    apply ULift.ext
    have hcomp :
        ((dualIso v.down).comp uliftDownCLM.{u}).comp uliftUpCLM.{u} = dualIso v.down := by
      ext x; rfl
    change dualIso.symm (((dualIso v.down).comp uliftDownCLM.{u}).comp uliftUpCLM.{u}) = v.down
    rw [hcomp]
    exact dualIso.symm_apply_apply v.down
  right_inv f := by
    ext x
    change (dualIso (dualIso.symm (f.comp uliftUpCLM))) x.down = f x
    simp only [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
    rfl
  norm_map' v := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x => ?_
      change ‖dualIso v.down x.down‖ ≤ ‖v‖ * ‖x‖
      calc ‖dualIso v.down x.down‖ ≤ ‖dualIso v.down‖ * ‖x.down‖ := (dualIso v.down).le_opNorm _
        _ = ‖v‖ * ‖x‖ := by rw [dualIso.norm_map]; rfl
    · have hle : ‖dualIso v.down‖ ≤ ‖(dualIso v.down).comp uliftDownCLM‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        exact ((dualIso v.down).comp uliftDownCLM).le_opNorm (ULift.up x)
      simpa [dualIso.norm_map] using hle

/--
**Mazur's Problem 91 has a negative answer.** There is a finite-dimensional real normed
space $E$ that is linearly isometric to its dual space $E^*$ (the continuous linear
functionals on $E$ with the operator norm) but whose norm is not induced by any inner
product on $E$. Thus the Banach-space form of Mazur's Problem 91 is false.

Source: S. Mazur, Problem 91 of the Scottish Book. The typescript itself
records the negative answer when `n` is even (for example, `ℓ¹ 2`, whose unit
ball is a diamond, is linearly isometric to its dual `ℓ^∞ 2` but is not a
Hilbert space, since its norm does not satisfy the parallelogram law); the
odd-dimensional case is not needed to refute the universal claim.
-/
theorem mazur91_refuted : ¬ ScottishBookProblem91Claim := by
  intro hclaim
  have : FiniteDimensional ℝ (ULift (Fin 2 → ℝ)) :=
    Module.Finite.equiv uliftDownIso.toLinearEquiv.symm
  have hfin : Module.finrank ℝ (ULift (Fin 2 → ℝ)) = 2 := by
    rw [uliftDownIso.toLinearEquiv.finrank_eq]
    exact Module.finrank_fin_fun ℝ
  obtain ⟨hIP, -⟩ := hclaim 2 (ULift (Fin 2 → ℝ)) hfin ⟨uliftDualIso, trivial⟩
  let : InnerProductSpace ℝ (ULift (Fin 2 → ℝ)) := hIP
  have hpar := parallelogram_law_with_norm (𝕜 := ℝ)
    (ULift.up (![1, 0] : Fin 2 → ℝ)) (ULift.up ![0, 1])
  have h1 : ‖ULift.up (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    rw [ULift.norm_up, norm_fin2]; norm_num
  have h2 : ‖ULift.up (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
    rw [ULift.norm_up, norm_fin2]; norm_num
  have h3 : ‖ULift.up (![1, 0] : Fin 2 → ℝ) + ULift.up ![0, 1]‖ = 1 := by
    change ‖(![1, 0] : Fin 2 → ℝ) + ![0, 1]‖ = 1
    rw [norm_fin2]
    change max |(1 : ℝ) + 0| |(0 : ℝ) + 1| = 1
    norm_num
  have h4 : ‖ULift.up (![1, 0] : Fin 2 → ℝ) - ULift.up ![0, 1]‖ = 1 := by
    change ‖(![1, 0] : Fin 2 → ℝ) - ![0, 1]‖ = 1
    rw [norm_fin2]
    change max |(1 : ℝ) - 0| |(0 : ℝ) - 1| = 1
    norm_num
  rw [h1, h2, h3, h4] at hpar
  norm_num at hpar

end MathlibExt.Analysis.FunctionalAnalysis.ScottishBook91Wanted
