/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Chart-free pieces of the witness family (tensor rigidity 5d, step 6)

The family of `HANDOFF_FAMILY.md` (herglotz-d1/t3-scat-4f/5d/step6) is the preimage under the
polar map `Ψ` of a straight line, reparametrised by a clamp `σ` that is the identity while the line
is in the ball and keeps the curve inside the set where the frame is independent.
The two chart-free lemmas:

* `hasDerivAt_vel_of_line`: a curve that is straight after `Ψ` solves the frame geodesic ODE
  `vel' = -Γ(vel, vel)` (the converse of `TrueFamNoGoCore3D.hasDerivAt_frameVel` and
  `hasDerivAt_dPsi_vel`), given the Christoffel law, `DΨ` injective and frame independence.
* `clamp a b δ`: a `C¹` map `ℝ → ℝ` with `clamp = id` on `[a, b]` (`a ≤ 0 ≤ b`), derivative
  `clampK > 0` continuous, and `clamp t ∈ (b, b + 2δ)` for `t > b`, `∈ (a - 2δ, a)` for `t < a`.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The frame geodesic ODE from a straight line -/

/-- **A curve that is straight after `Ψ` solves the frame geodesic ODE** (converse of
`TrueFamNoGoCore3D.hasDerivAt_frameVel` + `hasDerivAt_dPsi_vel`). If `γ' = Σ vel_i V_i(γ)`,
`DΨ(γ) γ'` is constant near `t`, `vel` is differentiable at `t`, `DΨ` is injective, the Christoffel
law holds and the frame is independent at `γ t`, then `vel' = -Γ(vel, vel)` at `t`. -/
theorem hasDerivAt_vel_of_line {V : E3 → Fin 3 → E3}
    (hV : ∀ i, Differentiable ℝ fun w => V w i)
    {Γ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {C : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hcov : ∀ w i j, fderiv ℝ (fun w => V w j) w (V w i) + C w (V w i) (V w j) =
      ∑ k, Γ w k i j • V w k)
    {Ψ : E3 → E3} (hΨ : ContDiff ℝ 2 Ψ)
    (hlaw : ∀ w a b, fderiv ℝ Ψ w (C w a b) = fderiv ℝ (fderiv ℝ Ψ) w a b)
    (hinj : ∀ w, Function.Injective (fderiv ℝ Ψ w))
    {γ vel : ℝ → E3} {t : ℝ} {u D : E3}
    (hγ : HasDerivAt γ (∑ i, vel t i • V (γ t) i) t)
    (hline : ∀ᶠ s in 𝓝 t, fderiv ℝ Ψ (γ s) (∑ i, vel s i • V (γ s) i) = u)
    (hvel : HasDerivAt vel D t)
    (hind : ∀ c : Fin 3 → ℝ, ∑ k, c k • V (γ t) k = 0 → ∀ k, c k = 0) :
    HasDerivAt vel
      (WithLp.toLp 2 fun k => -∑ i, ∑ j, Γ (γ t) k i j * vel t i * vel t j) t := by
  set W := ∑ i, vel t i • V (γ t) i with hW
  -- the derivative of `W(s) = Σ vel_i(s) V_i(γ s)`
  have hvi : ∀ i, HasDerivAt (fun s => vel s i) (D i) t := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hvel
    simpa [Function.comp_def] using this
  have hVi : ∀ i, HasDerivAt (fun s => V (γ s) i) (fderiv ℝ (fun w => V w i) (γ t) W) t :=
    fun i => ((hV i) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  set W' := ∑ i, (vel t i • fderiv ℝ (fun w => V w i) (γ t) W + D i • V (γ t) i) with hW'
  have hWd : HasDerivAt (fun s => ∑ i, vel s i • V (γ s) i) W' t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hvi i).smul (hVi i))
  -- `DΨ(γ) W` is constant, so `D²Ψ(W, W) + DΨ(W') = 0`
  have hD1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (m := 1) (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (γ t)) (γ t) :=
    (hD1.differentiable one_ne_zero (γ t)).hasFDerivAt
  have h1 := (hD.comp_hasDerivAt t hγ).clm_apply hWd
  have h2 : HasDerivAt (fun s => fderiv ℝ Ψ (γ s) (∑ i, vel s i • V (γ s) i)) 0 t :=
    (hasDerivAt_const t u).congr_of_eventuallyEq hline
  have h12 := h1.unique h2
  simp only [Function.comp_apply] at h12
  have hW'eq : W' = -C (γ t) W W := by
    apply hinj (γ t)
    rw [map_neg, hlaw, eq_neg_iff_add_eq_zero, add_comm]
    exact h12
  -- frame coordinates
  have hcoord : ∑ k, (D k + ∑ i, ∑ j, Γ (γ t) k i j * vel t i * vel t j) • V (γ t) k = 0 := by
    have hDV : ∀ i, fderiv ℝ (fun w => V w i) (γ t) W =
        ∑ j, vel t j • (∑ k, Γ (γ t) k j i • V (γ t) k - C (γ t) (V (γ t) j) (V (γ t) i)) := by
      intro i
      rw [hW, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← hcov (γ t) j i, add_sub_cancel_right]
    have hW'2 := hW'eq
    rw [hW'] at hW'2
    simp only [hDV] at hW'2
    rw [hW] at hW'2
    simp only [Fin.sum_univ_three, map_add, map_smul, add_apply,
      smul_apply, smul_sub, smul_add, add_smul] at hW'2 ⊢
    rw [← sub_eq_zero] at hW'2
    convert hW'2 using 1
    module
  refine hvel.congr_deriv ?_
  ext k
  have := hind _ hcoord k
  linarith

/-! ## The clamp -/

/-- The clamp density: `1` on `[a, b]`, decaying like `δ² / dist²` outside. -/
def clampK (a b δ s : ℝ) : ℝ := (1 + ((max 0 (s - b) + max 0 (a - s)) / δ) ^ 2)⁻¹

/-- The clamp `σ(t) = ∫₀ᵗ k`: the identity on `[a, b]` (when `a ≤ 0 ≤ b`), with range in
`(a - 2δ, b + 2δ)`. -/
def clamp (a b δ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, clampK a b δ s

variable {a b δ : ℝ}

lemma clampK_pos (s : ℝ) : 0 < clampK a b δ s := inv_pos.2 (by positivity)

lemma continuous_clampK : Continuous (clampK a b δ) := by
  have h : Continuous fun s : ℝ => max 0 (s - b) + max 0 (a - s) :=
    ((continuous_const (y := (0 : ℝ))).max ((continuous_id (X := ℝ)).sub
      (continuous_const (y := b)))).add ((continuous_const (y := (0 : ℝ))).max
      ((continuous_const (y := a)).sub (continuous_id (X := ℝ))))
  exact (((h.div_const δ).pow 2).const_add 1).inv₀ fun s =>
    ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))

lemma hasDerivAt_clamp (t : ℝ) : HasDerivAt (clamp a b δ) (clampK a b δ t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_clampK.intervalIntegrable _ _)
    continuous_clampK.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_clampK.continuousAt

lemma clampK_eq_one {s : ℝ} (hs : s ∈ Icc a b) : clampK a b δ s = 1 := by
  simp [clampK, max_eq_left (sub_nonpos.2 hs.2), max_eq_left (sub_nonpos.2 hs.1)]

lemma clamp_eq_self (ha : a ≤ 0) (hb : 0 ≤ b) {t : ℝ} (ht : t ∈ Icc a b) : clamp a b δ t = t := by
  unfold clamp
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => clampK_eq_one ?_]
  · simp
  · rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs; exact ⟨by linarith [hs.1], hs.2.trans ht.2⟩
    · rw [uIcc_of_ge h] at hs; exact ⟨ht.1.trans hs.1, by linarith [hs.2]⟩

/-- The right tail: `∫_b^t k = δ arctan((t - b)/δ)`. -/
lemma integral_clampK_right (hab : a ≤ b) (hδ : 0 < δ) {t : ℝ} (ht : b ≤ t) :
    ∫ s in b..t, clampK a b δ s = δ * arctan ((t - b) / δ) := by
  have hF : ∀ s ∈ uIcc b t, HasDerivAt (fun s => δ * arctan ((s - b) / δ))
      (clampK a b δ s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h1 := (((hasDerivAt_id s).sub_const b).div_const δ).arctan.const_mul δ
    refine h1.congr_deriv ?_
    unfold clampK
    rw [max_eq_right (sub_nonneg.2 hs.1), max_eq_left (by linarith [hs.1] : a - s ≤ 0), add_zero]
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (continuous_clampK.intervalIntegrable _ _)]
  simp

/-- The left tail: `∫_t^a k = δ arctan((a - t)/δ)`. -/
lemma integral_clampK_left (hab : a ≤ b) (hδ : 0 < δ) {t : ℝ} (ht : t ≤ a) :
    ∫ s in t..a, clampK a b δ s = δ * arctan ((a - t) / δ) := by
  have hF : ∀ s ∈ uIcc t a, HasDerivAt (fun s => -(δ * arctan ((a - s) / δ)))
      (clampK a b δ s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h1 := ((((hasDerivAt_id s).const_sub a).div_const δ).arctan.const_mul δ).neg
    refine h1.congr_deriv ?_
    unfold clampK
    rw [max_eq_left (by linarith [hs.2] : s - b ≤ 0), max_eq_right (sub_nonneg.2 hs.2), zero_add]
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (continuous_clampK.intervalIntegrable _ _)]
  simp

lemma clamp_right (ha : a ≤ 0) (hb : 0 ≤ b) (hδ : 0 < δ) {t : ℝ} (ht : b < t) :
    b < clamp a b δ t ∧ clamp a b δ t < b + 2 * δ := by
  have hsplit : clamp a b δ t = clamp a b δ b + ∫ s in b..t, clampK a b δ s :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_clampK.intervalIntegrable _ _)
      (continuous_clampK.intervalIntegrable _ _)).symm
  rw [hsplit, clamp_eq_self ha hb ⟨by linarith, le_rfl⟩, integral_clampK_right (ha.trans hb) hδ
    ht.le]
  have hpos : 0 < arctan ((t - b) / δ) := arctan_pos.2 (div_pos (by linarith) hδ)
  have hlt : arctan ((t - b) / δ) < 2 := (arctan_lt_pi_div_two _).trans (by linarith [pi_lt_four])
  constructor <;> nlinarith

lemma clamp_left (ha : a ≤ 0) (hb : 0 ≤ b) (hδ : 0 < δ) {t : ℝ} (ht : t < a) :
    a - 2 * δ < clamp a b δ t ∧ clamp a b δ t < a := by
  have hsplit : clamp a b δ t = clamp a b δ a - ∫ s in t..a, clampK a b δ s := by
    rw [eq_sub_iff_add_eq]
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_clampK.intervalIntegrable _ _) (continuous_clampK.intervalIntegrable _ _)
  rw [hsplit, clamp_eq_self ha hb ⟨le_rfl, by linarith⟩, integral_clampK_left (ha.trans hb) hδ
    ht.le]
  have hpos : 0 < arctan ((a - t) / δ) := arctan_pos.2 (div_pos (by linarith) hδ)
  have hlt : arctan ((a - t) / δ) < 2 := (arctan_lt_pi_div_two _).trans (by linarith [pi_lt_four])
  constructor <;> nlinarith


end MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D
