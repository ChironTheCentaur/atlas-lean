/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma33Sharp3D

/-!
# Triple self-convolution of the thin cylinder-annulus with a logarithm (MS1b)

Second rung (MS1b) of the band Strichartz estimate with gain above `1/4`, for stability of the
magnetic Calderón problem with unbounded magnetic potentials (Haberman's class, `A` real).

Pointwise bounds on the pair overlap `pairI e a δ w = ∫ 1_{C₀}(v) 1_{C₀}(v - w) dv` in terms of
`ρ = ‖w_⊥‖` (from MS1a and AH81):

* `pairI_le_near`: `ρ ≤ 3a/2 ⇒ pairI ≤ 2464 a δ³ / max δ ρ`;
* `pairI_le_far`: `3a/2 < ρ ⇒ pairI ≤ (64/3) δ³ √a / √(max δ (a - ρ/2 - 7δ/3))`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set
open scoped ENNReal

section PairBounds

open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Overlap of the cylinder-annulus `C₀ = habCyl0 e a δ` with its translate by `w`. -/
def pairI (e : R3) (a δ : ℝ) (w : R3) : ℝ≥0∞ :=
  ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w)

theorem pairI_le_volume {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : 8 * δ ≤ a)
    (w : R3) : pairI e a δ w ≤ ENNReal.ofReal (77 * a * δ ^ 2) := by
  refine (lintegral_mono fun v => ?_).trans (volume_habCyl0_le he hδ haδ)
  by_cases h : v - w ∈ habCyl0 e a δ
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

/-- **Near pair bound.** For `64 δ ≤ a` and `ρ = ‖w_⊥‖ ≤ 3a/2`: `pairI ≤ 2464 a δ³ / max δ ρ`. -/
theorem pairI_le_near {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : 64 * δ ≤ a)
    (w : R3) (hρ : √(perpSq e w) ≤ 3 * a / 2) :
    pairI e a δ w ≤ ENNReal.ofReal (2464 * a * δ ^ 3 / max δ (√(perpSq e w))) := by
  set ρ := √(perpSq e w) with hρdef
  have ha : 0 < a := by linarith
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  rcases lt_or_ge ρ (32 * δ) with hsm | hbig
  · refine (pairI_le_volume he hδ (by linarith) w).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm : 0 < max δ ρ := lt_max_of_lt_left hδ
    have hm' : max δ ρ ≤ 32 * δ := max_le (by linarith) hsm.le
    rw [le_div_iff₀ hm]
    have : 0 ≤ a * δ ^ 2 := by positivity
    nlinarith
  · have hρpos : 0 < ρ := by linarith
    have hw : 0 < perpSq e w := Real.sqrt_pos.1 hρpos
    have hq : 2 * a * δ / ρ ≤ a / 16 := by
      rw [div_le_iff₀ hρpos]; nlinarith
    have hq0 : 0 ≤ 2 * a * δ / ρ := by positivity
    have hL : a ^ 2 / 4 ≤ (a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2 := by
      nlinarith
    have hLpos : 0 < (a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2 := by
      have : 0 < a ^ 2 / 4 := by positivity
      linarith
    have hsq : a / 2 ≤ √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2) := by
      rw [Real.le_sqrt (by linarith) hLpos.le]; nlinarith
    refine (lintegral_habCyl0_inter_le_sharp he hδ (by linarith) w hw hLpos).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_right (by linarith)]
    have h1 : 4 * a * δ / √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2) ≤ 8 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc 2 * δ * (4 * a * δ / ρ) * (4 * a * δ / √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2))
        ≤ 2 * δ * (4 * a * δ / ρ) * (8 * δ) := by gcongr
      _ = 64 * a * δ ^ 3 / ρ := by field_simp; ring
      _ ≤ 2464 * a * δ ^ 3 / ρ := by gcongr; norm_num

/-- **Far pair bound.** For `64 δ ≤ a` and `ρ = ‖w_⊥‖ > 3a/2`:
`pairI ≤ (64/3) δ³ √a / √(max δ (a - ρ/2 - 7δ/3))`. -/
theorem pairI_le_far {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : 64 * δ ≤ a)
    (w : R3) (hρ : 3 * a / 2 < √(perpSq e w)) :
    pairI e a δ w ≤ ENNReal.ofReal (64 / 3 * δ ^ 3 * √a /
      √(max δ (a - √(perpSq e w) / 2 - 7 * δ / 3))) := by
  set ρ := √(perpSq e w) with hρdef
  have ha : 0 < a := by linarith
  have hρpos : 0 < ρ := by linarith
  have hw : 0 < perpSq e w := Real.sqrt_pos.1 hρpos
  have hq : 2 * a * δ / ρ ≤ 4 * δ / 3 := by
    rw [div_le_iff₀ hρpos]; nlinarith
  have hq0 : 0 ≤ 2 * a * δ / ρ := by positivity
  have h4 : 4 * a * δ / ρ ≤ 8 * δ / 3 := by
    rw [div_le_iff₀ hρpos]; nlinarith
  set g := a - ρ / 2 - 7 * δ / 3
  rcases le_or_gt δ g with hg | hg
  · -- sharp bound, `Lmin ≥ g a`
    have hL : g * a ≤ (a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2 := by
      set X := ρ / 2 + 2 * a * δ / ρ
      have h1 : g ≤ a - δ - X := by simp only [g, X]; linarith
      have h2 : a ≤ a - δ + X := by simp only [X]; linarith
      have hfac : (a - δ) ^ 2 - X ^ 2 = (a - δ - X) * (a - δ + X) := by ring
      rw [hfac]
      exact mul_le_mul h1 h2 ha.le (by linarith)
    have hga : 0 < g * a := mul_pos (by linarith) ha
    have hLpos : 0 < (a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2 := by linarith
    refine (lintegral_habCyl0_inter_le_sharp he hδ (by linarith) w hw hLpos).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_right hg]
    have hsg : 0 < √g := Real.sqrt_pos.2 (by linarith)
    have hsL : √g * √a ≤ √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2) := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hL
    have hsa : 0 < √a := Real.sqrt_pos.2 ha
    have h5 : 4 * a * δ / √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2) ≤
        4 * δ * √a / √g := by
      rw [div_le_div_iff₀ (by positivity) hsg]
      have h := Real.mul_self_sqrt ha.le
      calc 4 * a * δ * √g = 4 * δ * √a * (√g * √a) := by linear_combination (-(4 * δ * √g)) * h
        _ ≤ 4 * δ * √a * √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2) := by gcongr
    calc 2 * δ * (4 * a * δ / ρ) * (4 * a * δ / √((a - δ) ^ 2 - (ρ / 2 + 2 * a * δ / ρ) ^ 2))
        ≤ 2 * δ * (8 * δ / 3) * (4 * δ * √a / √g) := by gcongr
      _ = 64 / 3 * δ ^ 3 * √a / √g := by field_simp; ring
  · -- capped bound (AH81)
    refine (lintegral_habCyl0_inter_le he hδ (by linarith) w hw).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_left hg.le]
    have hsd : 0 < √δ := Real.sqrt_pos.2 hδ
    have h6 : 2 * √(4 * a * δ) = 4 * √a * √δ := by
      rw [show 4 * a * δ = 2 ^ 2 * (a * δ) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_mul ha.le]; ring
    rw [h6]
    have hδs := Real.mul_self_sqrt hδ.le
    calc 2 * δ * (4 * a * δ / ρ) * (4 * √a * √δ) ≤ 2 * δ * (8 * δ / 3) * (4 * √a * √δ) := by
          gcongr
      _ = 64 / 3 * δ ^ 3 * √a / √δ := by
          rw [eq_div_iff hsd.ne']
          linear_combination (64 / 3 * δ ^ 2 * √a) * hδs

end PairBounds

section OneDim

open Real

theorem rpow_neg_anti {x y : ℝ≥0∞} {s : ℝ} (h : x ≤ y) (hs : 0 ≤ s) :
    y ^ (-s) ≤ x ^ (-s) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hs)

/-- `1 / max δ |x| ≤ δ^{-θ} |x|^{θ - 1}`. -/
theorem inv_max_le_rpow {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : ℝ) :
    (ENNReal.ofReal (max δ |x|))⁻¹ ≤
      ENNReal.ofReal δ ^ (-θ) * ENNReal.ofReal |x| ^ (-(1 - θ)) := by
  set m := ENNReal.ofReal (max δ |x|)
  have hm0 : m ≠ 0 := by
    simp only [m, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact lt_max_of_lt_left hδ
  have hmt : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsplit : m⁻¹ = m ^ (-θ) * m ^ (-(1 - θ)) := by
    rw [← ENNReal.rpow_add _ _ hm0 hmt, show -θ + -(1 - θ) = -1 by ring, ENNReal.rpow_neg_one]
  rw [hsplit]
  exact mul_le_mul' (rpow_neg_anti (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hθ0)
    (rpow_neg_anti (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by linarith))

/-- `∫_{[-R, R]} 1 / max δ |y - c| dy ≤ δ^{-θ} · 2 (3R)^θ / θ` for every `c` and `0 < θ < 1`. -/
theorem lintegral_inv_max_le {δ θ R : ℝ} (hδ : 0 < δ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    (c : ℝ) :
    ∫⁻ y in Icc (-R) R, (ENNReal.ofReal (max δ |y - c|))⁻¹ ≤
      ENNReal.ofReal δ ^ (-θ) * (2 * ENNReal.ofReal ((3 * R) ^ θ / θ)) := by
  have h := lintegral_Icc_abs_sub_rpow_neg (α := 1 - θ) (by linarith) (by linarith) hR c
  rw [show (1 : ℝ) - (1 - θ) = θ by ring] at h
  calc ∫⁻ y in Icc (-R) R, (ENNReal.ofReal (max δ |y - c|))⁻¹
      ≤ ∫⁻ y in Icc (-R) R, ENNReal.ofReal δ ^ (-θ) * ENNReal.ofReal |y - c| ^ (-(1 - θ)) :=
        lintegral_mono fun y => inv_max_le_rpow hδ hθ0.le hθ1.le _
    _ = ENNReal.ofReal δ ^ (-θ) * ∫⁻ y in Icc (-R) R, ENNReal.ofReal |y - c| ^ (-(1 - θ)) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ _ := mul_le_mul' le_rfl h

/-- **Annulus section with tangency.** The section of the planar annulus at height `y` has length
`≤ 5 √a δ / √(max δ (a - δ - |y|))`. -/
theorem volume_annulus_section_le_sharp {a δ y : ℝ} (hδ : 0 < δ) (haδ : 8 * δ ≤ a) :
    volume {x : ℝ | (a - δ) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (a + δ) ^ 2} ≤
      ENNReal.ofReal (5 * √a * δ / √(max δ (a - δ - |y|))) := by
  have ha : 0 < a := by linarith
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  set m := a - δ - |y|
  rcases le_or_gt δ m with hm | hm
  · set α := (a - δ) ^ 2 - y ^ 2
    have hαm : m * (7 * a / 8) ≤ α := by
      have : α = m * (a - δ + |y|) := by simp only [α, m]; rw [hy2]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg y]) (by linarith)
    have hα : 0 < α := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hαm
    have hsub : {x : ℝ | (a - δ) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (a + δ) ^ 2} ⊆
        {t : ℝ | α ≤ t ^ 2 ∧ t ^ 2 ≤ α + 4 * a * δ} := by
      intro t ⟨h1, h2⟩; exact ⟨by simp only [α]; linarith, by simp only [α]; nlinarith⟩
    refine (measure_mono hsub).trans ((volume_sq_mem_le_div hα (by positivity)).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_right hm]
    have hsm : 0 < √m := Real.sqrt_pos.2 (by linarith)
    have hsα : 0 < √α := Real.sqrt_pos.2 hα
    rw [div_le_div_iff₀ hsα hsm]
    have key : √(16 * a ^ 2 * m) ≤ √(25 * a * α) := Real.sqrt_le_sqrt (by nlinarith)
    have e1 : √(16 * a ^ 2 * m) = 4 * a * √m := by
      rw [show 16 * a ^ 2 * m = (4 * a) ^ 2 * m by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have e2 : √(25 * a * α) = 5 * √a * √α := by
      rw [show 25 * a * α = 5 ^ 2 * (a * α) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num), Real.sqrt_mul ha.le]; ring
    rw [e1, e2] at key
    nlinarith
  · set c := (a + δ) ^ 2 - y ^ 2
    have hya : a - 2 * δ < |y| := by simp only [m] at hm; linarith
    have hc : c ≤ 6 * a * δ := by
      have : (a - 2 * δ) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by linarith) hya.le 2
      simp only [c]; rw [hy2]; nlinarith
    have hsub : {x : ℝ | (a - δ) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (a + δ) ^ 2} ⊆
        Icc (-√(6 * a * δ)) (√(6 * a * δ)) := by
      intro t ⟨_, h2⟩
      exact abs_le.mp (Real.abs_le_sqrt (by simp only [c] at hc; linarith))
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_left hm.le]
    have hsd : 0 < √δ := Real.sqrt_pos.2 hδ
    have e3 : 5 * √a * δ / √δ = 5 * √a * √δ := by
      rw [div_eq_iff hsd.ne']
      have := Real.mul_self_sqrt hδ.le
      linear_combination (-(5 * √a)) * this
    rw [e3]
    have key : √(24 * a * δ) ≤ √(25 * a * δ) := Real.sqrt_le_sqrt (by nlinarith)
    have e4 : √(24 * a * δ) = 2 * √(6 * a * δ) := by
      rw [show 24 * a * δ = 2 ^ 2 * (6 * a * δ) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have e5 : √(25 * a * δ) = 5 * √a * √δ := by
      rw [show 25 * a * δ = 5 ^ 2 * (a * δ) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_mul ha.le]; ring
    rw [e4, e5] at key
    linarith

end OneDim

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
