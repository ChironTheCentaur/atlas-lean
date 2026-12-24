/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reading an Integral at a Prescribed Planar Position (rung TS3, step 1)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: "Fubini at fixed offsets". The two central labels of the two-block moment
are smeared in the planar positions against `ρ` and a phase; the contraction rule evaluates the
remaining kernel at those positions. This file gives that Fubini step without choosing coordinates.

* `PosMap E P`: an affine position `pos x = ℓ x + c` with a linear section `D` of `ℓ`, and
  `move x y = x + D (y - pos x)`, the point `x` moved to position `y`;
* `measurePreserving_swap`: `(x, y) ↦ (move x y, pos x)` is a volume-preserving involution
  (its linear part squares to the identity, so its determinant is `±1`);
* `integral_eq_integral_move`: for a weight `m` with `∫ m = 1`,
  `∫ F = ∫ y, ∫ x, m (pos x) • F (move x y)`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory

/-- An affine position map `x ↦ ℓ x + c` with a linear section `D` of its linear part. -/
structure PosMap (E P : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup P] [Module ℝ P] where
  /-- The linear part. -/
  ℓ : E →ₗ[ℝ] P
  /-- The section. -/
  D : P →ₗ[ℝ] E
  /-- The origin. -/
  c : P
  ℓ_D : ∀ p, ℓ (D p) = p

namespace PosMap

section Algebra

variable {E P : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup P] [Module ℝ P]
  (Q : PosMap E P)

/-- The position of `x`. -/
def pos (x : E) : P := Q.ℓ x + Q.c

/-- The point `x` moved along the section to position `y`. -/
def move (x : E) (y : P) : E := x + Q.D (y - Q.pos x)

@[simp] theorem pos_move (x : E) (y : P) : Q.pos (Q.move x y) = y := by
  simp only [pos, move, map_add, Q.ℓ_D]; abel

theorem move_move (x : E) (y y' : P) : Q.move (Q.move x y) y' = Q.move x y' := by
  rw [move, Q.pos_move, move, move, add_assoc, ← map_add]; congr 2; abel

@[simp] theorem move_pos (x : E) : Q.move x (Q.pos x) = x := by simp [move]

/-- Moving to `y` is moving to `0` and translating by `D y`. -/
theorem move_eq (x : E) (y : P) : Q.move x y = Q.move x 0 + Q.D y := by
  simp only [move, map_sub, map_zero]; abel

/-- The swap `(x, y) ↦ (move x y, pos x)`. -/
def swap (p : E × P) : E × P := (Q.move p.1 p.2, Q.pos p.1)

theorem swap_swap (p : E × P) : Q.swap (Q.swap p) = p := by
  simp [swap, move_move]

/-- The linear part of the swap. -/
def swapLin : E × P →ₗ[ℝ] E × P :=
  (LinearMap.fst ℝ E P + Q.D ∘ₗ (LinearMap.snd ℝ E P - Q.ℓ ∘ₗ LinearMap.fst ℝ E P)).prod
    (Q.ℓ ∘ₗ LinearMap.fst ℝ E P)

theorem swapLin_apply (p : E × P) :
    Q.swapLin p = (p.1 + Q.D (p.2 - Q.ℓ p.1), Q.ℓ p.1) := rfl

theorem swapLin_comp : Q.swapLin ∘ₗ Q.swapLin = LinearMap.id := by
  ext1 <;> ext1 x <;> simp [swapLin_apply, Q.ℓ_D]

theorem swap_eq (p : E × P) : Q.swap p = Q.swapLin p + (-Q.D Q.c, Q.c) := by
  simp only [swap, swapLin_apply, move, pos, Prod.mk_add_mk, map_sub, map_add]
  congr 1; abel

theorem abs_det_swapLin : |LinearMap.det Q.swapLin| = 1 := by
  have h : LinearMap.det Q.swapLin * LinearMap.det Q.swapLin = 1 := by
    rw [← LinearMap.det_comp, swapLin_comp, LinearMap.det_id]
  rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]

end Algebra

section Measure

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasureSpace P] [BorelSpace P] [(volume : Measure P).IsAddHaarMeasure]
  (Q : PosMap E P)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [FiniteDimensional ℝ P] [MeasureSpace P] [BorelSpace P]
  [(volume : Measure P).IsAddHaarMeasure] in
theorem continuous_pos : Continuous Q.pos :=
  Q.ℓ.continuous_of_finiteDimensional.add continuous_const

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [MeasureSpace P] [BorelSpace P] [(volume : Measure P).IsAddHaarMeasure] in
theorem continuous_move : Continuous fun p : E × P => Q.move p.1 p.2 :=
  continuous_fst.add (Q.D.continuous_of_finiteDimensional.comp
    (continuous_snd.sub (Q.continuous_pos.comp continuous_fst)))

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [MeasureSpace P] [BorelSpace P] [(volume : Measure P).IsAddHaarMeasure] in
theorem continuous_swap : Continuous Q.swap :=
  Q.continuous_move.prodMk (Q.continuous_pos.comp continuous_fst)

/-- **The swap preserves the volume.** -/
theorem measurePreserving_swap :
    MeasurePreserving Q.swap (volume : Measure (E × P)) volume := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real P
  have hH : (volume : Measure (E × P)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure E).prod (volume : Measure P)).IsAddHaarMeasure
  have hdet : LinearMap.det Q.swapLin ≠ 0 := fun h => by
    have := Q.abs_det_swapLin; rw [h, abs_zero] at this; exact zero_ne_one this
  have h1 : MeasurePreserving Q.swapLin (volume : Measure (E × P)) volume := by
    refine ⟨Q.swapLin.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, abs_inv, Q.abs_det_swapLin]
    simp
  have h2 := (measurePreserving_add_right (volume : Measure (E × P)) (-Q.D Q.c, Q.c)).comp h1
  have e : Q.swap = (fun p => p + (-Q.D Q.c, Q.c)) ∘ Q.swapLin := funext Q.swap_eq
  rwa [e]

/-- The swap as a measurable equivalence. -/
def swapEquiv : E × P ≃ᵐ E × P where
  toFun := Q.swap
  invFun := Q.swap
  left_inv := Q.swap_swap
  right_inv := Q.swap_swap
  measurable_toFun := by
    have := FiniteDimensional.proper_real E
    exact Q.continuous_swap.measurable
  measurable_invFun := by
    have := FiniteDimensional.proper_real E
    exact Q.continuous_swap.measurable

/-- **Reading an integral at a prescribed position**: for a weight `m` of total mass one,
`∫ F = ∫ y, ∫ x, m (pos x) • F (move x y)`. -/
theorem integral_eq_integral_move {F : E → ℂ} (hF : Integrable F) {m : P → ℝ}
    (hm : Integrable m) (hm1 : ∫ p, m p = 1) :
    ∫ x, F x = ∫ y, ∫ x, (m (Q.pos x) : ℂ) * F (Q.move x y) := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real P
  have hmc : Integrable fun p => (m p : ℂ) := hm.ofReal
  have hint : Integrable (fun p : E × P => F p.1 * (m p.2 : ℂ)) := hF.mul_prod hmc
  have h1 : ∫ p : E × P, F p.1 * (m p.2 : ℂ) = ∫ x, F x := by
    have h := integral_prod_mul (μ := (volume : Measure E)) (ν := (volume : Measure P)) F
      (fun p => (m p : ℂ))
    have h' : ∫ p, (m p : ℂ) = 1 := by rw [integral_complex_ofReal, hm1, Complex.ofReal_one]
    rw [h', mul_one] at h
    exact h
  have hmp := Q.measurePreserving_swap
  have he : MeasurableEmbedding Q.swap := Q.swapEquiv.measurableEmbedding
  have hint' : Integrable (fun p : E × P => F (Q.move p.1 p.2) * (m (Q.pos p.1) : ℂ)) :=
    (hmp.integrable_comp_emb he).2 hint
  rw [← h1, ← hmp.integral_comp he]
  refine (integral_prod_symm _ hint').trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

end Measure

end PosMap

end StatMech.Ising.Scaling.Law.TwoSep
