/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D

/-!
# A sharper two-annuli bound for Haberman's Lemma 3.3 on `ℝ³` (MS1a)

First rung (MS1a) of the band Strichartz estimate with gain above `1/4` needed for stability of
the magnetic Calderón problem with unbounded magnetic potentials (Haberman's class). It sits on
top of `HabermanLemma33Strichartz3D` (AH81, rung 3), whose two-annuli bound
`lintegral_Ann3_inter_le` estimates every `z`-section `{z | L ≤ z² ≤ L + 4ab}` by its worst
(tangential) size `2√(4ab)`. That loses a factor `√(a/b)` away from tangency and is the main reason
AH81's gain is `5/24` instead of `1/3`.

Here:

* `volume_sq_mem_le_div`: for `α > 0`, `|{t | α ≤ t² ≤ α + L}| ≤ L / √α`;
* `lintegral_Ann3_inter_le_sharp`: if `Lmin := (a - b)² - (ρ/2 + 2ab/ρ)² > 0`, two thin annuli
  whose centres are `ρ` apart meet in a set of measure `≤ 2b · (4ab/ρ) · (4ab/√Lmin)`;
* `lintegral_Ann3_inter_eq_zero`: they are disjoint once `ρ > 2(a + b)`;
* the same two statements for the cylinder-annulus `habCyl0` in `ℝ³`
  (`lintegral_habCyl0_inter_le_sharp`, `lintegral_habCyl0_inter_eq_zero`), through the exact
  change of coordinates `lintegral_habCyl0_inter_eq_Ann3`.

The cut-off at `ρ > 2(a + b)` is part of the rung on purpose: without it the capped section alone
only gives the rate `δ^{5/2}` in the outer integral (rung MS1b), not `δ³ log(1/δ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set
open scoped ENNReal

section SharpSections

open Real

/-- **Sharp one-dimensional section.** For `α > 0` the set where `t²` lies in `[α, α + L]` has
measure at most `L / √α` (instead of `2√L`). -/
theorem volume_sq_mem_le_div {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) :
    volume {t : ℝ | α ≤ t ^ 2 ∧ t ^ 2 ≤ α + L} ≤ ENNReal.ofReal (L / √α) := by
  set c := √α
  set d := √(α + L)
  have hc : 0 < c := Real.sqrt_pos.2 hα
  have hsub : {t : ℝ | α ≤ t ^ 2 ∧ t ^ 2 ≤ α + L} ⊆ {t : ℝ | c ≤ |t| ∧ |t| ≤ d} := by
    intro t ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
  refine (measure_mono hsub).trans ((volume_abs_mem_Icc_le c d).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hcsq : c ^ 2 = α := Real.sq_sqrt hα.le
  have hdsq : d ^ 2 = α + L := Real.sq_sqrt (by linarith)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hcd : c ≤ d := Real.sqrt_le_sqrt (by linarith)
  -- `2 (d - c) · c ≤ (d - c)(d + c) = L`
  rw [le_div_iff₀ hc]
  nlinarith

/-- **Two-annuli bound, sharp form (MS1a).** Two thin annuli whose centres are `ρ > 0` apart (in
the circle plane) meet in a set of measure `≤ 2b · (4ab/ρ) · (4ab/√Lmin)`, where
`Lmin = (a - b)² - (ρ/2 + 2ab/ρ)² > 0`. -/
theorem lintegral_Ann3_inter_le_sharp {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (s ρ : ℝ)
    (hρ : 0 < ρ) (hL : 0 < (a - b) ^ 2 - (ρ / 2 + 2 * a * b / ρ) ^ 2) :
    ∫⁻ y, (Ann3 a b).indicator 1 y * (Ann3 a b).indicator 1 (y - vec3 s ρ 0) ≤
      ENNReal.ofReal (2 * b) * ENNReal.ofReal (4 * a * b / ρ) *
        ENNReal.ofReal (4 * a * b / √((a - b) ^ 2 - (ρ / 2 + 2 * a * b / ρ) ^ 2)) := by
  have hm := measurableSet_Ann3 a b
  have ha : 0 < a := lt_of_lt_of_le hb hab
  rw [lintegral_fin3 (by
    exact ((measurable_one.indicator hm).mul ((measurable_one.indicator hm).comp
      (measurable_id.sub_const _))))]
  set Lm := (a - b) ^ 2 - (ρ / 2 + 2 * a * b / ρ) ^ 2 with hLm
  set J := Icc (ρ / 2 - 2 * a * b / ρ) (ρ / 2 + 2 * a * b / ρ)
  set Q : ℝ → Set ℝ := fun y =>
    {z : ℝ | (a - b) ^ 2 - y ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ (a - b) ^ 2 - y ^ 2 + 4 * a * b}
  have hQm : ∀ y, MeasurableSet (Q y) := fun y =>
    (measurableSet_le measurable_const (by fun_prop : Measurable fun z : ℝ => z ^ 2)).inter
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ => z ^ 2) measurable_const)
  have hind : ∀ (S : Set ℝ) (t : ℝ), S.indicator (1 : ℝ → ℝ≥0∞) t ≠ ⊤ := fun S t => by
    by_cases h : t ∈ S <;> simp [h]
  have hpt : ∀ x y z, (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x y z) *
      (Ann3 a b).indicator 1 (vec3 x y z - vec3 s ρ 0) ≤
      ((Icc (-b) b).indicator 1 x * J.indicator 1 y) * (Q y).indicator 1 z := by
    intro x y z
    rw [vec3_sub]
    by_cases h1 : vec3 x y z ∈ Ann3 a b
    · by_cases h2 : vec3 (x - s) (y - ρ) (z - 0) ∈ Ann3 a b
      · rw [indicator_of_mem h1, indicator_of_mem h2]
        obtain ⟨hx, hq1, hq2⟩ := h1
        obtain ⟨-, hr1, hr2⟩ := h2
        simp only [vec3_zero, vec3_one, vec3_two, sub_zero] at hx hq1 hq2 hr1 hr2
        have hxI : x ∈ Icc (-b) b := abs_le.mp hx
        have hyJ : y ∈ J := by
          have hlo : -(4 * a * b) ≤ 2 * ρ * y - ρ ^ 2 := by nlinarith
          have hhi : 2 * ρ * y - ρ ^ 2 ≤ 4 * a * b := by nlinarith
          have h1 : ρ / 2 - y ≤ 2 * a * b / ρ := by rw [le_div_iff₀ hρ]; nlinarith
          have h2 : y - ρ / 2 ≤ 2 * a * b / ρ := by rw [le_div_iff₀ hρ]; nlinarith
          constructor <;> linarith
        have hz : z ∈ Q y := ⟨by linarith, by nlinarith⟩
        rw [indicator_of_mem hxI, indicator_of_mem hyJ, indicator_of_mem hz]
        simp
      · rw [indicator_of_notMem h2, mul_zero]; exact zero_le
    · rw [indicator_of_notMem h1, zero_mul]; exact zero_le
  set K := ENNReal.ofReal (4 * a * b / √Lm)
  -- on `J` the lower end `(a - b)² - y²` of the section is at least `Lm > 0`
  have hsec : ∀ y, J.indicator (1 : ℝ → ℝ≥0∞) y * volume (Q y) ≤ J.indicator 1 y * K := by
    intro y
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      refine mul_le_mul' le_rfl ?_
      obtain ⟨hy1, hy2⟩ := hy
      have hu : 0 ≤ ρ / 2 + 2 * a * b / ρ := by positivity
      have hyabs : |y| ≤ ρ / 2 + 2 * a * b / ρ := by
        rw [abs_le]; constructor
        · have : 0 ≤ 2 * a * b / ρ := by positivity
          linarith
        · exact hy2
      have hy2' : y ^ 2 ≤ (ρ / 2 + 2 * a * b / ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyabs 2
      have hα : Lm ≤ (a - b) ^ 2 - y ^ 2 := by rw [hLm]; linarith
      have hα0 : 0 < (a - b) ^ 2 - y ^ 2 := lt_of_lt_of_le hL hα
      refine (volume_sq_mem_le_div hα0 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hL)
        (Real.sqrt_le_sqrt hα)
    · rw [indicator_of_notMem hy]; simp
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, (Ann3 a b).indicator 1 (vec3 x y z) *
          (Ann3 a b).indicator 1 (vec3 x y z - vec3 s ρ 0)
      ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, ((Icc (-b) b).indicator 1 x * J.indicator 1 y) *
          (Q y).indicator 1 z :=
        lintegral_mono fun x => lintegral_mono fun y => lintegral_mono fun z => hpt x y z
    _ ≤ ∫⁻ x, ∫⁻ y, ((Icc (-b) b).indicator 1 x * J.indicator 1 y) * K := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hind _ _) (hind _ _)),
          lintegral_indicator_one (hQm y), mul_assoc, mul_assoc]
        exact mul_le_mul' le_rfl (hsec y)
    _ = ENNReal.ofReal (2 * b) * ENNReal.ofReal (4 * a * b / ρ) * K := by
        have hJ : ∀ x, ∫⁻ y, ((Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) x * J.indicator 1 y) * K =
            (Icc (-b) b).indicator 1 x * ENNReal.ofReal (4 * a * b / ρ) * K := by
          intro x
          rw [lintegral_mul_const (f := fun y => (Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) x *
              J.indicator 1 y) _ (measurable_const.mul
              (measurable_one.indicator measurableSet_Icc)), lintegral_const_mul' _ _ (hind _ _),
            lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
          congr 3; ring
        simp_rw [hJ]
        have hIm : Measurable ((Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞)) :=
          measurable_one.indicator measurableSet_Icc
        rw [lintegral_mul_const _ (hIm.mul_const _), lintegral_mul_const _ hIm,
          lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        congr 3; ring

/-- **Far centres (MS1a).** Two annuli of outer radius `a + b` whose centres are more than
`2(a + b)` apart (in the circle plane) are disjoint. -/
theorem lintegral_Ann3_inter_eq_zero {a b : ℝ} (hab : 0 ≤ a + b) (s ρ : ℝ)
    (hρ : 2 * (a + b) < ρ) :
    ∫⁻ y, (Ann3 a b).indicator 1 y * (Ann3 a b).indicator 1 (y - vec3 s ρ 0) = 0 := by
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  by_cases h1 : y ∈ Ann3 a b
  · by_cases h2 : y - vec3 s ρ 0 ∈ Ann3 a b
    · exfalso
      obtain ⟨-, -, hq⟩ := h1
      obtain ⟨-, -, hr⟩ := h2
      have e1 : (y - vec3 s ρ 0) 1 = y 1 - ρ := rfl
      have e2 : (y - vec3 s ρ 0) 2 = y 2 - 0 := rfl
      rw [e1, e2, sub_zero] at hr
      have h1' : (y 1) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (y 2)]
      have h2' : (y 1 - ρ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (y 2)]
      have k1 := abs_le_of_sq_le_sq' h1' hab
      have k2 := abs_le_of_sq_le_sq' h2' hab
      linarith [k1.1, k2.2]
    · simp [indicator_of_notMem h2]
  · simp [indicator_of_notMem h1]

end SharpSections

section SharpCylinder

open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Exact change of coordinates** for the pairwise intersection of two cylinder-annuli: it is the
`Ann3` intersection with the shift `(⟨e, w⟩, √(perpSq e w), 0)`. -/
theorem lintegral_habCyl0_inter_eq_Ann3 {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (w : R3)
    (hw : 0 < perpSq e w) :
    ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) =
      ∫⁻ y, (Ann3 a δ).indicator 1 y *
        (Ann3 a δ).indicator 1 (y - vec3 (inner ℝ e w) (√(perpSq e w)) 0) := by
  set ρ := √(perpSq e w) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hw
  set w' := w - inner ℝ e w • e
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hw'sq : ‖w'‖ ^ 2 = perpSq e w := by
    rw [perpSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
      real_inner_comm e w, RCLike.conj_to_real]
    ring
  have hw'n : ‖w'‖ = ρ := by
    rw [hρdef, ← hw'sq, Real.sqrt_sq (norm_nonneg _)]
  set u := ρ⁻¹ • w'
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, hw'n, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
  have heu : inner ℝ e u = 0 := by
    simp only [u, w', inner_smul_right, inner_sub_right, hee]; ring
  obtain ⟨B, hB0, hB1⟩ := exists_basis_01 he hu heu
  have hwdec : w = inner ℝ e w • e + ρ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, w']; abel
  have hcw : coordEquiv B w = vec3 (inner ℝ e w) ρ 0 := by
    have h20 : inner ℝ (B 2) e = (0 : ℝ) := by
      rw [← hB0]; exact B.orthonormal.2 (by decide)
    have h21 : inner ℝ (B 2) u = (0 : ℝ) := by
      rw [← hB1]; exact B.orthonormal.2 (by decide)
    have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    funext i
    fin_cases i
    · simp [coordEquiv_apply, hB0]
    · simp only [coordEquiv_apply, hB1, Fin.mk_one, vec3_one]
      conv_lhs => rw [hwdec]
      rw [inner_add_right, inner_smul_right, inner_smul_right, huu, real_inner_comm e u, heu]
      ring
    · simp only [coordEquiv_apply]
      change inner ℝ (B 2) w = 0
      rw [hwdec, inner_add_right, inner_smul_right, inner_smul_right, h20, h21]; ring
  rw [← lintegral_comp_coordEquiv B]
  congr 1; funext v
  rw [indicator_habCyl0 B hB0, indicator_habCyl0 B hB0, coordEquiv_sub, hcw]

/-- **Sharp two-annuli bound in `ℝ³` (MS1a).** With `ρ = ‖w_⊥‖ > 0` and
`(a - δ)² - (ρ/2 + 2aδ/ρ)² > 0`. -/
theorem lintegral_habCyl0_inter_le_sharp {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ)
    (haδ : δ ≤ a) (w : R3) (hw : 0 < perpSq e w)
    (hL : 0 < (a - δ) ^ 2 - (√(perpSq e w) / 2 + 2 * a * δ / √(perpSq e w)) ^ 2) :
    ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) ≤
      ENNReal.ofReal (2 * δ) * ENNReal.ofReal (4 * a * δ / √(perpSq e w)) *
        ENNReal.ofReal (4 * a * δ /
          √((a - δ) ^ 2 - (√(perpSq e w) / 2 + 2 * a * δ / √(perpSq e w)) ^ 2)) := by
  rw [lintegral_habCyl0_inter_eq_Ann3 he w hw]
  exact lintegral_Ann3_inter_le_sharp hδ haδ _ _ (Real.sqrt_pos.2 hw) hL

/-- **Far centres in `ℝ³` (MS1a).** If `‖w_⊥‖ > 2(a + δ)` the two cylinder-annuli are disjoint. -/
theorem lintegral_habCyl0_inter_eq_zero {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ)
    (haδ : δ ≤ a) (w : R3) (hw : 2 * (a + δ) < √(perpSq e w)) :
    ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) = 0 := by
  have hw0 : 0 < perpSq e w := Real.sqrt_pos.1 (by linarith)
  rw [lintegral_habCyl0_inter_eq_Ann3 he w hw0]
  exact lintegral_Ann3_inter_eq_zero (by linarith) _ _ hw

end SharpCylinder

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
