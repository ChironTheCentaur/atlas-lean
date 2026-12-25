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

Outer integral over `C₀` (no band count needed): the near part by AH81's good-halves slicing, the
far part by slicing along the centre direction with the sharp section
`volume_annulus_section_le_sharp`, the geometry `far_geom` (the cut-off `ρ ≤ 2(a+δ)` is used
there) and `1/(√M √W) ≤ 1/M + 1/W`. One-dimensional integrals are bounded by powers
(`lintegral_inv_max_le`), which costs `(a/δ)^θ` instead of a logarithm.

Main results: `tripleConv_habCyl_le_sharp` (explicit constants) and
`tripleConv_habCyl_le_rpow`: for `64 δ ≤ a` and `0 < θ < 1`,
`tripleConv(1_{c + C₀})(η) ≤ 10⁶/θ · a^{1+θ} δ^{5-θ}`, against AH81's `a^{7/4} δ^{17/4}`
(`tripleConv_habCyl_le`). In the band Strichartz estimate this is the gain `1/3 - θ/6` instead of
`5/24`.

MS1c: `habLemma33_12_rpow`, Haberman's (12) with gain `(l/τ)^{2-θ}` (AH81: `(l/τ)^{5/4}`), and
`habShellGain_body_of_lt_third`, the body of MS2's interface `HabShellGain a (10⁵/(2 - 6a))` for
every `a ∈ (1/6, 1/3)`.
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

section Outer

open Real

/-- **Near outer integral.** For any planar point `(p₁, p₂)`:
`∫_{Ann3} K / max δ ρ ≤ 2 · 2δ · (K δ^{-θ} 2 (12a/5)^θ/θ) · 12δ`, `ρ = |(p₁, p₂) - (v₁, v₂)|`. -/
theorem lintegral_Ann3_near_le {a δ θ K : ℝ} (hδ : 0 < δ) (haδ : 8 * δ ≤ a) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hK : 0 ≤ K) (p₁ p₂ : ℝ) :
    ∫⁻ v, (Ann3 a δ).indicator 1 v *
        ENNReal.ofReal (K / max δ (√((p₁ - v 1) ^ 2 + (p₂ - v 2) ^ 2))) ≤
      2 * (ENNReal.ofReal (2 * δ) * (ENNReal.ofReal K * (ENNReal.ofReal δ ^ (-θ) *
        (2 * ENNReal.ofReal ((3 * (4 * a / 5)) ^ θ / θ)))) * ENNReal.ofReal (12 * δ)) := by
  have ha : 0 < a := by linarith
  have hR : 0 < 4 * a / 5 := by positivity
  have hdiv : ∀ M : ℝ, 0 < M → ENNReal.ofReal (K / M) = ENNReal.ofReal K * (ENNReal.ofReal M)⁻¹ :=
    fun M hM => by rw [ENNReal.ofReal_div_of_pos hM, div_eq_mul_inv]
  have hmono : ∀ M M' : ℝ, 0 < M → M ≤ M' →
      ENNReal.ofReal (K / M') ≤ ENNReal.ofReal K * (ENNReal.ofReal M)⁻¹ := fun M M' hM hMM' => by
    rw [← hdiv M hM]; exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hK hM hMM')
  have h := lintegral_Ann3_le (a := a) (b := δ)
    (Φ := fun y z => ENNReal.ofReal (K / max δ (√((p₁ - y) ^ 2 + (p₂ - z) ^ 2))))
    (g₁ := fun y => ENNReal.ofReal K * (ENNReal.ofReal (max δ |y - p₁|))⁻¹)
    (g₂ := fun z => ENNReal.ofReal K * (ENNReal.ofReal (max δ |z - p₂|))⁻¹) hδ haδ
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun y z => hmono _ _ (lt_max_of_lt_left hδ) (max_le_max le_rfl (by
      rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))))
    (fun y z => hmono _ _ (lt_max_of_lt_left hδ) (max_le_max le_rfl (by
      rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))))
  refine h.trans ?_
  have hI : ∀ c : ℝ, ∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5),
      ENNReal.ofReal K * (ENNReal.ofReal (max δ |y - c|))⁻¹ ≤
      ENNReal.ofReal K * (ENNReal.ofReal δ ^ (-θ) *
        (2 * ENNReal.ofReal ((3 * (4 * a / 5)) ^ θ / θ))) := fun c => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_inv_max_le hδ hθ0 hθ1 hR c)
  exact (add_le_add (mul_le_mul' (mul_le_mul' le_rfl (hI p₁)) le_rfl)
    (mul_le_mul' (mul_le_mul' le_rfl (hI p₂)) le_rfl)).trans_eq (two_mul _).symm

/-- **Slicing with the sharp section.** If `Φ y z ≤ g y` on the planar annulus, the integral of
`Φ` over `Ann3 a δ` is `≤ 2δ ∫_{|y| ≤ a+δ} g(y) · 5√a δ / √(max δ (a - δ - |y|)) dy`. -/
theorem lintegral_Ann3_slice_le {a δ : ℝ} (hδ : 0 < δ) (haδ : 8 * δ ≤ a)
    {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g)
    (hΦg : ∀ y z, (a - δ) ^ 2 ≤ z ^ 2 + y ^ 2 → z ^ 2 + y ^ 2 ≤ (a + δ) ^ 2 → Φ y z ≤ g y) :
    ∫⁻ v, (Ann3 a δ).indicator 1 v * Φ (v 1) (v 2) ≤
      ENNReal.ofReal (2 * δ) * ∫⁻ y in Icc (-(a + δ)) (a + δ),
        g y * ENNReal.ofReal (5 * √a * δ / √(max δ (a - δ - |y|))) := by
  set I := Icc (-(a + δ)) (a + δ)
  set Sec : ℝ → Set ℝ := fun y =>
    {z : ℝ | (a - δ) ^ 2 ≤ z ^ 2 + y ^ 2 ∧ z ^ 2 + y ^ 2 ≤ (a + δ) ^ 2}
  have hSm : ∀ y, MeasurableSet (Sec y) := fun y =>
    (measurableSet_le measurable_const (by fun_prop : Measurable fun z : ℝ => z ^ 2 + y ^ 2)).inter
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ => z ^ 2 + y ^ 2) measurable_const)
  have hm := measurableSet_Ann3 a δ
  have hA : Measurable ((Ann3 a δ).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hm
  have hΦv : Measurable fun v : Fin 3 → ℝ => Φ (v 1) (v 2) :=
    hΦ.comp (f := fun v : Fin 3 → ℝ => (v 1, v 2)) (by fun_prop)
  have hpt : ∀ x y z, (Ann3 a δ).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x y z) * Φ y z ≤
      ((Icc (-δ) δ).indicator 1 x * I.indicator g y) * (Sec y).indicator 1 z := by
    intro x y z
    by_cases h1 : vec3 x y z ∈ Ann3 a δ
    · obtain ⟨hx, hq1, hq2⟩ := id h1
      simp only [vec3_zero, vec3_one, vec3_two] at hx hq1 hq2
      have hz : z ∈ Sec y := ⟨by linarith, by linarith⟩
      have hy : y ∈ I := by
        have : y ^ 2 ≤ (a + δ) ^ 2 := by nlinarith
        exact abs_le.mp (abs_le_of_sq_le_sq' this (by linarith) |> fun h => abs_le.mpr h)
      rw [indicator_of_mem h1, indicator_of_mem hy, indicator_of_mem (abs_le.mp hx),
        indicator_of_mem hz]
      simpa using hΦg y z (by linarith) (by linarith)
    · rw [indicator_of_notMem h1, zero_mul]; exact zero_le
  have hIg : Measurable (I.indicator g) := hg.indicator measurableSet_Icc
  have hIm : Measurable ((Icc (-δ) δ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Icc
  have hind : ∀ (S : Set ℝ) (t : ℝ), S.indicator (1 : ℝ → ℝ≥0∞) t ≠ ⊤ := fun S t => by
    by_cases h : t ∈ S <;> simp [h]
  have hT : Measurable fun v : Fin 3 → ℝ =>
      (Ann3 a δ).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) v * Φ (v 1) (v 2) := hA.mul hΦv
  set w : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (5 * √a * δ / √(max δ (a - δ - |y|)))
  have hw : Measurable w := by fun_prop
  rw [lintegral_fin3 hT]
  simp only [vec3_one, vec3_two]
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, (Ann3 a δ).indicator 1 (vec3 x y z) * Φ y z
      ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, ((Icc (-δ) δ).indicator 1 x * I.indicator g y) *
          (Sec y).indicator 1 z :=
        lintegral_mono fun x => lintegral_mono fun y => lintegral_mono fun z => hpt x y z
    _ ≤ ∫⁻ x, ∫⁻ y, ((Icc (-δ) δ).indicator 1 x * I.indicator g y) * w y := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hSm y)),
          lintegral_indicator_one (hSm y)]
        exact mul_le_mul' le_rfl (volume_annulus_section_le_sharp hδ haδ)
    _ = ENNReal.ofReal (2 * δ) * ∫⁻ y in I, g y * w y := by
        have hJ : ∀ x, ∫⁻ y, ((Icc (-δ) δ).indicator (1 : ℝ → ℝ≥0∞) x * I.indicator g y) * w y =
            (Icc (-δ) δ).indicator 1 x * ∫⁻ y in I, g y * w y := by
          intro x
          simp_rw [mul_assoc]
          rw [lintegral_const_mul' _ _ (hind _ _), ← lintegral_indicator measurableSet_Icc]
          congr 1; refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ I
          · rw [indicator_of_mem hy, indicator_of_mem hy]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
        simp_rw [hJ]
        rw [lintegral_mul_const _ hIm, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        congr 2; ring

end Outer

section FarGeometry

open Real

/-- **Far-region geometry.** For a planar point `(y, z)` of the annulus and a centre `(q, 0)`,
`q ≥ 0`, at distance `ρ ∈ (3a/2, 2(a+δ)]`, the gap `a - ρ/2 - 7δ/3` controls the distance of `y`
to `y* = (q² - 3a²)/(2q)`: `max δ |y - y*| ≤ 40 max δ (a - ρ/2 - 7δ/3)`. -/
theorem far_geom {a δ q y z : ℝ} (hδ : 0 < δ) (haδ : 64 * δ ≤ a) (hq : 0 ≤ q)
    (h1 : (a - δ) ^ 2 ≤ z ^ 2 + y ^ 2) (h2 : z ^ 2 + y ^ 2 ≤ (a + δ) ^ 2)
    (hρ1 : 3 * a / 2 < √((q - y) ^ 2 + z ^ 2)) (hρ2 : √((q - y) ^ 2 + z ^ 2) ≤ 2 * (a + δ)) :
    max δ |y - (q ^ 2 - 3 * a ^ 2) / (2 * q)| ≤
      40 * max δ (a - √((q - y) ^ 2 + z ^ 2) / 2 - 7 * δ / 3) := by
  set ρ := √((q - y) ^ 2 + z ^ 2) with hρdef
  have ha : 0 < a := by linarith
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ ^ 2 = (q - y) ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hy : -(a + δ) ≤ y := by nlinarith [sq_nonneg z]
  -- `ρ ≤ q + a + δ`, so `q > a/2 - δ`
  have hρq : ρ ≤ q + a + δ := by
    have : ρ ^ 2 ≤ (q + a + δ) ^ 2 := by nlinarith
    nlinarith
  have hq' : a / 2 - δ < q := by linarith
  have hqpos : 0 < q := by linarith
  have hδq : 31 * δ < q := by linarith
  set D := 2 * q * y - q ^ 2 + 3 * a ^ 2 with hD
  have hyD : y - (q ^ 2 - 3 * a ^ 2) / (2 * q) = D / (2 * q) := by
    field_simp; ring
  rw [hyD]
  have h2q : 0 < 2 * q := by positivity
  -- cut-off: `D ≥ -11 a δ`, so `D/(2q) ≥ -12 δ`
  have hDlo : -(11 * a * δ) ≤ D := by nlinarith
  have hlo : -(12 * δ) ≤ D / (2 * q) := by
    rw [le_div_iff₀ h2q]; nlinarith
  rcases le_or_gt (D / (2 * q)) (40 * δ) with hup | hup
  · have : max δ |D / (2 * q)| ≤ 40 * δ :=
      max_le (by linarith) (abs_le.mpr ⟨by linarith, hup⟩)
    exact this.trans (by nlinarith [le_max_left δ (a - ρ / 2 - 7 * δ / 3)])
  · have hDbig : 80 * q * δ < D := by
      rw [lt_div_iff₀ h2q] at hup; linarith
    have e0 : D - 3 * a * δ ≤ (2 * a - ρ) * (2 * a + ρ) := by nlinarith
    have hpos : 0 < 2 * a - ρ := by
      by_contra hneg
      push Not at hneg
      have : (2 * a - ρ) * (2 * a + ρ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
      nlinarith
    have e1 : D - 3 * a * δ ≤ (2 * a - ρ) * (4 * a + 2 * δ) :=
      e0.trans (mul_le_mul_of_nonneg_left (by linarith) hpos.le)
    set G := a - ρ / 2 - 7 * δ / 3
    have e2 : 40 * q * (D - 3 * a * δ) ≤ 40 * q * ((2 * a - ρ) * (4 * a + 2 * δ)) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have hD0 : 0 ≤ D := by nlinarith
    have h9 : 4 * a + 2 * δ ≤ 9 * q := by linarith
    have e3 : 31 * q * D ≤ D * (40 * q - 4 * a - 2 * δ) := by
      have := mul_le_mul_of_nonneg_left h9 hD0
      nlinarith [this]
    have e4 : 2480 * q ^ 2 * δ ≤ 31 * q * D := by nlinarith
    have e5 : q * δ * (120 * a + 2240 / 3 * a + 1120 / 3 * δ) ≤ 1900 * q ^ 2 * δ := by
      have : 120 * a + 2240 / 3 * a + 1120 / 3 * δ ≤ 1900 * q := by linarith
      have hqd : 0 ≤ q * δ := by positivity
      calc q * δ * (120 * a + 2240 / 3 * a + 1120 / 3 * δ) ≤ q * δ * (1900 * q) :=
            mul_le_mul_of_nonneg_left this hqd
        _ = 1900 * q ^ 2 * δ := by ring
    have key : (4 * a + 2 * δ) * D ≤ (4 * a + 2 * δ) * (80 * q * G) := by
      have hq2 : 0 ≤ q ^ 2 * δ := by positivity
      simp only [G]; linarith [e2, e3, e4, e5]
    have hG : D ≤ 80 * q * G := le_of_mul_le_mul_left key (by linarith)
    have hDq : D / (2 * q) ≤ 40 * G := by
      rw [div_le_iff₀ h2q]
      calc D ≤ 80 * q * G := hG
        _ = 40 * G * (2 * q) := by ring
    have habs : |D / (2 * q)| = D / (2 * q) := abs_of_pos (by linarith)
    rw [habs, max_eq_right (by linarith)]
    exact hDq.trans (mul_le_mul_of_nonneg_left (le_max_right δ G) (by norm_num))

end FarGeometry

section FarOuter

open Real

/-- The far part of the pair bound, as a function of `ρ = ‖w_⊥‖`. -/
def farFun (a δ : ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  (Ioc (3 * a / 2) (2 * (a + δ))).indicator
    (fun ρ => ENNReal.ofReal (64 / 3 * δ ^ 3 * √a / √(max δ (a - ρ / 2 - 7 * δ / 3)))) ρ

theorem measurable_farFun (a δ : ℝ) : Measurable (farFun a δ) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

theorem div_sqrt_mul_le {C M W : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hW : 0 < W) :
    C / (√M * √W) ≤ C / M + C / W := by
  rcases le_total M W with h | h
  · have : M ≤ √M * √W := by
      calc M = √M * √M := (Real.mul_self_sqrt hM.le).symm
        _ ≤ √M * √W := by gcongr
    have := div_le_div_of_nonneg_left hC hM this
    have : 0 ≤ C / W := div_nonneg hC hW.le
    linarith
  · have : W ≤ √M * √W := by
      calc W = √W * √W := (Real.mul_self_sqrt hW.le).symm
        _ ≤ √M * √W := by gcongr
    have := div_le_div_of_nonneg_left hC hW this
    have : 0 ≤ C / M := div_nonneg hC hM.le
    linarith

theorem inv_max_abs_abs_le {δ c : ℝ} (hδ : 0 < δ) (y : ℝ) :
    1 / max δ (|(|y| - c)|) ≤ 1 / max δ |y - c| + 1 / max δ |y + c| := by
  have h1 : 0 < max δ |y - c| := lt_max_of_lt_left hδ
  have h2 : 0 < max δ |y + c| := lt_max_of_lt_left hδ
  have h1' : 0 ≤ 1 / max δ |y - c| := by positivity
  have h2' : 0 ≤ 1 / max δ |y + c| := by positivity
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hy, show -y - c = -(y + c) by ring, abs_neg]; linarith

/-- **Far outer integral.** With the centre at `(q, 0)`, `q ≥ 0`, and `C = (64/3)√40 δ³√a · 5√aδ`:
`∫_{Ann3} farFun(ρ) ≤ 2δ · 5 · ofReal C · δ^{-θ} · 2 (3(a+δ))^θ/θ`. -/
theorem lintegral_Ann3_far_le {a δ θ q : ℝ} (hδ : 0 < δ) (haδ : 64 * δ ≤ a) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hq : 0 ≤ q) :
    ∫⁻ v, (Ann3 a δ).indicator 1 v * farFun a δ (√((q - v 1) ^ 2 + (0 - v 2) ^ 2)) ≤
      ENNReal.ofReal (2 * δ) * (5 * (ENNReal.ofReal (64 / 3 * δ ^ 3 * √a * √40 *
        (5 * √a * δ)) * (ENNReal.ofReal δ ^ (-θ) *
          (2 * ENNReal.ofReal ((3 * (a + δ)) ^ θ / θ))))) := by
  have ha : 0 < a := by linarith
  set K := 64 / 3 * δ ^ 3 * √a
  set C := K * √40 * (5 * √a * δ)
  have hK : 0 ≤ K := by positivity
  have hC : 0 ≤ C := by positivity
  set ys := (q ^ 2 - 3 * a ^ 2) / (2 * q)
  set g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (K * √40 / √(max δ |y - ys|))
  have hg : Measurable g := by fun_prop
  have hΦ : Measurable (Function.uncurry fun y z : ℝ =>
      farFun a δ (√((q - y) ^ 2 + (0 - z) ^ 2))) :=
    (measurable_farFun a δ).comp (by fun_prop)
  have hpt : ∀ y z, (a - δ) ^ 2 ≤ z ^ 2 + y ^ 2 → z ^ 2 + y ^ 2 ≤ (a + δ) ^ 2 →
      farFun a δ (√((q - y) ^ 2 + (0 - z) ^ 2)) ≤ g y := by
    intro y z h1 h2
    have hz : (0 - z) ^ 2 = z ^ 2 := by ring
    rw [hz]
    unfold farFun
    by_cases hmem : √((q - y) ^ 2 + z ^ 2) ∈ Ioc (3 * a / 2) (2 * (a + δ))
    · rw [indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfar := far_geom hδ haδ hq h1 h2 hmem.1 hmem.2
      set M := max δ |y - ys|
      set G := max δ (a - √((q - y) ^ 2 + z ^ 2) / 2 - 7 * δ / 3)
      have hM : 0 < M := lt_max_of_lt_left hδ
      have hG : 0 < G := lt_max_of_lt_left hδ
      have hsM : 0 < √M := Real.sqrt_pos.2 hM
      have hsG : 0 < √G := Real.sqrt_pos.2 hG
      rw [div_le_div_iff₀ hsG hsM]
      have : √M ≤ √40 * √G := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hfar
      calc K * √M ≤ K * (√40 * √G) := mul_le_mul_of_nonneg_left this hK
        _ = K * √40 * √G := by ring
    · rw [indicator_of_notMem hmem]; exact zero_le
  refine (lintegral_Ann3_slice_le hδ (by linarith) hΦ hg hpt).trans ?_
  refine mul_le_mul' le_rfl ?_
  set c := a - δ
  have hint : ∀ y ∈ Icc (-(a + δ)) (a + δ),
      g y * ENNReal.ofReal (5 * √a * δ / √(max δ (a - δ - |y|)))
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - ys|))⁻¹ +
        2 * (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - c|))⁻¹) +
        2 * (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y + c|))⁻¹) := by
    intro y hy
    set M := max δ |y - ys|
    set W := max δ (a - δ - |y|)
    have hM : 0 < M := lt_max_of_lt_left hδ
    have hW : 0 < W := lt_max_of_lt_left hδ
    have hm1 : 0 < max δ |y - c| := lt_max_of_lt_left hδ
    have hm2 : 0 < max δ |y + c| := lt_max_of_lt_left hδ
    have hWu : max δ |(|y| - c)| ≤ 2 * W := by
      have hyb : |y| ≤ a + δ := abs_le.mpr hy
      refine max_le (by linarith [le_max_left δ (a - δ - |y|)]) ?_
      rcases le_total (|y|) c with hc | hc
      · rw [abs_of_nonpos (by linarith)]
        have : -(|y| - c) ≤ W := by simp only [W, c]; exact le_max_of_le_right (by linarith)
        linarith [le_max_left δ (a - δ - |y|)]
      · rw [abs_of_nonneg (by linarith)]
        have : δ ≤ W := le_max_left _ _
        simp only [c] at hc ⊢; linarith
    have hu0 : 0 < max δ |(|y| - c)| := lt_max_of_lt_left hδ
    have hreal : K * √40 / √M * (5 * √a * δ / √W) ≤
        C / M + 2 * (C / max δ |y - c|) + 2 * (C / max δ |y + c|) := by
      have e : K * √40 / √M * (5 * √a * δ / √W) = C / (√M * √W) := by
        simp only [C]; field_simp
      rw [e]
      refine (div_sqrt_mul_le hC hM hW).trans ?_
      have h1 : C / W ≤ 2 * (C / max δ |(|y| - c)|) := by
        rw [div_le_iff₀ hW]
        have : C / max δ |(|y| - c)| * max δ |(|y| - c)| = C := div_mul_cancel₀ _ hu0.ne'
        nlinarith [div_nonneg hC hu0.le]
      have h2 := inv_max_abs_abs_le hδ y (c := c)
      have h3 : C / max δ |(|y| - c)| ≤ C / max δ |y - c| + C / max δ |y + c| := by
        have := mul_le_mul_of_nonneg_left h2 hC
        simpa [div_eq_mul_inv, mul_add] using this
      linarith
    have hpos : 0 ≤ K * √40 / √M := by positivity
    simp only [g]
    rw [← ENNReal.ofReal_mul hpos]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_div_of_pos hm1,
      ENNReal.ofReal_div_of_pos hm2]
    simp only [div_eq_mul_inv, ENNReal.ofReal_ofNat]
  have hR : 0 < a + δ := by linarith
  have hJ : ∀ c' : ℝ, ∫⁻ y in Icc (-(a + δ)) (a + δ),
      ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - c'|))⁻¹ ≤
      ENNReal.ofReal C * (ENNReal.ofReal δ ^ (-θ) *
        (2 * ENNReal.ofReal ((3 * (a + δ)) ^ θ / θ))) := fun c' => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_inv_max_le hδ hθ0 hθ1 hR c')
  have hJ' : ∀ c' : ℝ, ∫⁻ y in Icc (-(a + δ)) (a + δ),
      ENNReal.ofReal C * (ENNReal.ofReal (max δ |y + c'|))⁻¹ ≤
      ENNReal.ofReal C * (ENNReal.ofReal δ ^ (-θ) *
        (2 * ENNReal.ofReal ((3 * (a + δ)) ^ θ / θ))) := fun c' => by
    simpa [sub_neg_eq_add] using hJ (-c')
  set X := ENNReal.ofReal C * (ENNReal.ofReal δ ^ (-θ) *
    (2 * ENNReal.ofReal ((3 * (a + δ)) ^ θ / θ)))
  calc ∫⁻ y in Icc (-(a + δ)) (a + δ),
        g y * ENNReal.ofReal (5 * √a * δ / √(max δ (a - δ - |y|)))
      ≤ ∫⁻ y in Icc (-(a + δ)) (a + δ), (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - ys|))⁻¹ +
          2 * (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - c|))⁻¹) +
          2 * (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y + c|))⁻¹)) :=
        setLIntegral_mono' measurableSet_Icc hint
    _ ≤ X + 2 * X + 2 * X := by
        have e1 : ∫⁻ y in Icc (-(a + δ)) (a + δ),
            2 * (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - c|))⁻¹) =
            2 * ∫⁻ y in Icc (-(a + δ)) (a + δ),
              ENNReal.ofReal C * (ENNReal.ofReal (max δ |y - c|))⁻¹ :=
          lintegral_const_mul' _ _ (by norm_num)
        have e2 : ∫⁻ y in Icc (-(a + δ)) (a + δ),
            2 * (ENNReal.ofReal C * (ENNReal.ofReal (max δ |y + c|))⁻¹) =
            2 * ∫⁻ y in Icc (-(a + δ)) (a + δ),
              ENNReal.ofReal C * (ENNReal.ofReal (max δ |y + c|))⁻¹ :=
          lintegral_const_mul' _ _ (by norm_num)
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), e1, e2]
        exact add_le_add (add_le_add (hJ ys) (mul_le_mul' le_rfl (hJ c)))
          (mul_le_mul' le_rfl (hJ' c))
    _ = 5 * X := by ring

end FarOuter

section Assembly

open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Every pair overlap is bounded by the near term plus the far term. -/
theorem pairI_le_split {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : 64 * δ ≤ a)
    (w : R3) :
    pairI e a δ w ≤ ENNReal.ofReal (2464 * a * δ ^ 3 / max δ (√(perpSq e w))) +
      farFun a δ (√(perpSq e w)) := by
  rcases le_or_gt (√(perpSq e w)) (3 * a / 2) with h1 | h1
  · exact (pairI_le_near he hδ haδ w h1).trans le_self_add
  · rcases le_or_gt (√(perpSq e w)) (2 * (a + δ)) with h2 | h2
    · refine (pairI_le_far he hδ haδ w h1).trans (le_of_eq_of_le ?_ le_add_self)
      unfold farFun; rw [indicator_of_mem (Set.mem_Ioc.2 ⟨h1, h2⟩)]
    · have : pairI e a δ w = 0 := lintegral_habCyl0_inter_eq_zero he hδ (by linarith) w h2
      rw [this]; exact zero_le

/-- An orthonormal basis with `B 0 = e` in which `p` has coordinates `(⟨e, p⟩, ‖p_⊥‖, 0)`. -/
theorem exists_basis_aligned {e : R3} (he : ‖e‖ = 1) (p : R3) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ R3, B 0 = e ∧ coordEquiv B p 1 = √(perpSq e p) ∧
      coordEquiv B p 2 = 0 := by
  rcases le_or_gt (perpSq e p) 0 with hp | hp
  · obtain ⟨B, hB⟩ := exists_basis_0 he
    have h := perpSq_eq_coord B hB p
    have s1 := sq_nonneg (coordEquiv B p 1)
    have s2 := sq_nonneg (coordEquiv B p 2)
    have h1 : coordEquiv B p 1 = 0 := by
      apply pow_eq_zero_iff (n := 2) (by norm_num) |>.1; linarith
    have h2 : coordEquiv B p 2 = 0 := by
      apply pow_eq_zero_iff (n := 2) (by norm_num) |>.1; linarith
    exact ⟨B, hB, by rw [h1, Real.sqrt_eq_zero'.2 hp], h2⟩
  · set ρ := √(perpSq e p) with hρdef
    have hρ : 0 < ρ := Real.sqrt_pos.2 hp
    set w' := p - inner ℝ e p • e
    have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    have hw'sq : ‖w'‖ ^ 2 = perpSq e p := by
      rw [perpSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
        real_inner_comm e p, RCLike.conj_to_real]
      ring
    have hw'n : ‖w'‖ = ρ := by rw [hρdef, ← hw'sq, Real.sqrt_sq (norm_nonneg _)]
    set u := ρ⁻¹ • w'
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, hw'n, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
    have heu : inner ℝ e u = 0 := by
      simp only [u, w', inner_smul_right, inner_sub_right, hee]; ring
    obtain ⟨B, hB0, hB1⟩ := exists_basis_01 he hu heu
    have hpdec : p = inner ℝ e p • e + ρ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, w']; abel
    have h20 : inner ℝ (B 2) e = (0 : ℝ) := by rw [← hB0]; exact B.orthonormal.2 (by decide)
    have h21 : inner ℝ (B 2) u = (0 : ℝ) := by rw [← hB1]; exact B.orthonormal.2 (by decide)
    have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    refine ⟨B, hB0, ?_, ?_⟩
    · rw [coordEquiv_apply, hB1]
      conv_lhs => rw [hpdec]
      rw [inner_add_right, inner_smul_right, inner_smul_right, huu, real_inner_comm e u, heu]
      ring
    · rw [coordEquiv_apply]
      conv_lhs => rw [hpdec]
      rw [inner_add_right, inner_smul_right, inner_smul_right, h20, h21]; ring

/-- **Outer integral (MS1b).** For every `p` and `0 < θ < 1`:
`∫_{C₀} pairI(p - s) ds ≤ NEAR + FAR` (explicit constants, see `lintegral_Ann3_near_le`,
`lintegral_Ann3_far_le`). -/
theorem lintegral_habCyl0_pairI_le {e : R3} (he : ‖e‖ = 1) {a δ θ : ℝ} (hδ : 0 < δ)
    (haδ : 64 * δ ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (p : R3) :
    ∫⁻ s, (habCyl0 e a δ).indicator 1 s * pairI e a δ (p - s) ≤
      2 * (ENNReal.ofReal (2 * δ) * (ENNReal.ofReal (2464 * a * δ ^ 3) *
        (ENNReal.ofReal δ ^ (-θ) * (2 * ENNReal.ofReal ((3 * (4 * a / 5)) ^ θ / θ)))) *
          ENNReal.ofReal (12 * δ)) +
      ENNReal.ofReal (2 * δ) * (5 * (ENNReal.ofReal (64 / 3 * δ ^ 3 * √a * √40 *
        (5 * √a * δ)) * (ENNReal.ofReal δ ^ (-θ) *
          (2 * ENNReal.ofReal ((3 * (a + δ)) ^ θ / θ))))) := by
  have ha : 0 < a := by linarith
  obtain ⟨B, hB0, hp1, hp2⟩ := exists_basis_aligned he p
  set q := √(perpSq e p)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  set F : (Fin 3 → ℝ) → ℝ≥0∞ := fun y => (Ann3 a δ).indicator 1 y *
    (ENNReal.ofReal (2464 * a * δ ^ 3 / max δ (√((q - y 1) ^ 2 + (0 - y 2) ^ 2))) +
      farFun a δ (√((q - y 1) ^ 2 + (0 - y 2) ^ 2)))
  have hpt : ∀ s, (habCyl0 e a δ).indicator 1 s * pairI e a δ (p - s) ≤ F (coordEquiv B s) := by
    intro s
    have hρ : perpSq e (p - s) = (q - coordEquiv B s 1) ^ 2 + (0 - coordEquiv B s 2) ^ 2 := by
      rw [perpSq_eq_coord B hB0, coordEquiv_sub]
      simp only [Pi.sub_apply, hp1, hp2]
    simp only [F]
    rw [indicator_habCyl0 B hB0, ← hρ]
    exact mul_le_mul' le_rfl (pairI_le_split he hδ haδ _)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_comp_coordEquiv B F]
  have hsplit : ∫⁻ y, F y = ∫⁻ y, ((Ann3 a δ).indicator 1 y *
      ENNReal.ofReal (2464 * a * δ ^ 3 / max δ (√((q - y 1) ^ 2 + (0 - y 2) ^ 2))) +
      (Ann3 a δ).indicator 1 y * farFun a δ (√((q - y 1) ^ 2 + (0 - y 2) ^ 2))) :=
    lintegral_congr fun y => mul_add _ _ _
  have hA : Measurable ((Ann3 a δ).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_Ann3 a δ)
  have hm : Measurable fun y : Fin 3 → ℝ => (Ann3 a δ).indicator 1 y *
      ENNReal.ofReal (2464 * a * δ ^ 3 / max δ (√((q - y 1) ^ 2 + (0 - y 2) ^ 2))) :=
    hA.mul (by fun_prop)
  rw [hsplit, lintegral_add_left hm]
  have hN := lintegral_Ann3_near_le (a := a) (δ := δ) (θ := θ) (K := 2464 * a * δ ^ 3) hδ
    (by linarith) hθ0 hθ1 (by positivity) q 0
  have hF := lintegral_Ann3_far_le (a := a) (δ := δ) (θ := θ) (q := q) hδ haδ hθ0 hθ1 hq
  exact add_le_add hN hF

/-- **Triple self-convolution of the thin cylinder-annulus, sharp form (MS1b).** For every centre
`c`, every `η` and `0 < θ < 1`, when `64 δ ≤ a`, `tripleConv(1_{c + C₀})(η) ≤ NEAR + FAR`. -/
theorem tripleConv_habCyl_le_sharp {e : R3} (he : ‖e‖ = 1) {a δ θ : ℝ} (hδ : 0 < δ)
    (haδ : 64 * δ ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (c η : R3) :
    tripleConv ({k | k - c ∈ habCyl0 e a δ}.indicator 1) η ≤
      2 * (ENNReal.ofReal (2 * δ) * (ENNReal.ofReal (2464 * a * δ ^ 3) *
        (ENNReal.ofReal δ ^ (-θ) * (2 * ENNReal.ofReal ((3 * (4 * a / 5)) ^ θ / θ)))) *
          ENNReal.ofReal (12 * δ)) +
      ENNReal.ofReal (2 * δ) * (5 * (ENNReal.ofReal (64 / 3 * δ ^ 3 * √a * √40 *
        (5 * √a * δ)) * (ENNReal.ofReal δ ^ (-θ) *
          (2 * ENNReal.ofReal ((3 * (a + δ)) ^ θ / θ))))) := by
  set C0 := habCyl0 e a δ
  have hC : ∀ k, {k | k - c ∈ C0}.indicator (1 : R3 → ℝ≥0∞) k = C0.indicator 1 (k - c) := by
    intro k
    by_cases h : k - c ∈ C0
    · rw [indicator_of_mem (show k ∈ {k | k - c ∈ C0} from h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show k ∉ {k | k - c ∈ C0} from h), indicator_of_notMem h]
  have hneg : ∀ k, C0.indicator (1 : R3 → ℝ≥0∞) (-k) = C0.indicator 1 k := by
    intro k
    by_cases h : k ∈ C0
    · rw [indicator_of_mem h, indicator_of_mem (neg_mem_habCyl0.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (neg_mem_habCyl0.1 h'))]
  have hind : ∀ k, C0.indicator (1 : R3 → ℝ≥0∞) k ≠ ⊤ := fun k => by
    by_cases h : k ∈ C0 <;> simp [h]
  unfold tripleConv
  simp_rw [hC]
  have hinner : ∀ t, ∫⁻ u, C0.indicator 1 (t - c) * C0.indicator 1 (u - c) *
      C0.indicator 1 (η - t - u - c) = C0.indicator 1 (t - c) * pairI e a δ (η - t - 2 • c) := by
    intro t
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ (hind _)]
    congr 1
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure R3)) _ c]
    unfold pairI
    congr 1; funext v
    rw [add_sub_cancel_right, ← hneg (v - (η - t - 2 • c))]
    congr 3
    rw [two_smul]; abel
  simp_rw [hinner]
  rw [← lintegral_add_right_eq_self (μ := (volume : Measure R3)) _ c]
  simp_rw [add_sub_cancel_right]
  have hrw : ∀ s, η - (s + c) - 2 • c = (η - 3 • c) - s := by
    intro s; rw [succ_nsmul c 2, two_smul]; abel
  simp_rw [hrw]
  exact lintegral_habCyl0_pairI_le he hδ haδ hθ0 hθ1 _

/-- **Clean form (MS1b).** For `64 δ ≤ a` and `0 < θ < 1`:
`sup_η tripleConv(1_{c + C₀})(η) ≤ 10⁶/θ · a^{1+θ} δ^{5-θ}` (gain `1/3 - θ/6` in (12)). -/
theorem tripleConv_habCyl_le_rpow {e : R3} (he : ‖e‖ = 1) {a δ θ : ℝ} (hδ : 0 < δ)
    (haδ : 64 * δ ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) (c η : R3) :
    tripleConv ({k | k - c ∈ habCyl0 e a δ}.indicator 1) η ≤
      ENNReal.ofReal (10 ^ 6 / θ * a ^ (1 + θ) * δ ^ (5 - θ)) := by
  have ha : 0 < a := by linarith
  refine (tripleConv_habCyl_le_sharp he hδ haδ hθ0 hθ1 c η).trans ?_
  set t := δ ^ (-θ)
  set A1 := (3 * (4 * a / 5)) ^ θ
  set A2 := (3 * (a + δ)) ^ θ
  have ht : 0 < t := Real.rpow_pos_of_pos hδ _
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  set nearR := 2 * (2 * δ * (2464 * a * δ ^ 3 * (t * (2 * (A1 / θ)))) * (12 * δ))
  set farR := 2 * δ * (5 * (64 / 3 * δ ^ 3 * √a * √40 * (5 * √a * δ) * (t * (2 * (A2 / θ)))))
  have hE : 2 * (ENNReal.ofReal (2 * δ) * (ENNReal.ofReal (2464 * a * δ ^ 3) *
        (ENNReal.ofReal δ ^ (-θ) * (2 * ENNReal.ofReal (A1 / θ)))) * ENNReal.ofReal (12 * δ)) +
      ENNReal.ofReal (2 * δ) * (5 * (ENNReal.ofReal (64 / 3 * δ ^ 3 * √a * √40 *
        (5 * √a * δ)) * (ENNReal.ofReal δ ^ (-θ) * (2 * ENNReal.ofReal (A2 / θ))))) =
      ENNReal.ofReal (nearR + farR) := by
    rw [ENNReal.ofReal_rpow_of_pos hδ, ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [nearR, farR]
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_ofNat]
    ring
  rw [hE]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := a ^ θ
  have hu : 0 ≤ u := by positivity
  have hA1u : A1 ≤ 12 / 5 * u := by
    simp only [A1, u]
    rw [show 3 * (4 * a / 5) = 12 / 5 * a by ring, Real.mul_rpow (by norm_num) ha.le]
    gcongr
    calc (12 / 5 : ℝ) ^ θ ≤ (12 / 5 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
      _ = 12 / 5 := Real.rpow_one _
  have hA2u : A2 ≤ 4 * u := by
    simp only [A2, u]
    calc (3 * (a + δ)) ^ θ ≤ (4 * a) ^ θ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hθ0.le
      _ = 4 ^ θ * a ^ θ := Real.mul_rpow (by norm_num) ha.le
      _ ≤ 4 * a ^ θ := by
          gcongr
          calc (4 : ℝ) ^ θ ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
            _ = 4 := Real.rpow_one _
  have hs : √a * √a = a := Real.mul_self_sqrt ha.le
  have h40 : √40 ≤ 7 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : a ^ (1 + θ) = a * u := by
    rw [Real.rpow_add ha, Real.rpow_one]
  have h2 : δ ^ (5 - θ) = δ ^ 5 * t := by
    rw [sub_eq_add_neg, Real.rpow_add hδ]
    congr 1
    exact_mod_cast Real.rpow_natCast δ 5
  rw [h1, h2]
  set Z := a * δ ^ 5 * t / θ
  have hZ : 0 ≤ Z := by positivity
  have hN : nearR ≤ 236544 * Z * (12 / 5 * u) := by
    calc nearR = 236544 * Z * A1 := by simp only [nearR, Z]; ring
      _ ≤ _ := by gcongr
  have hF : farR ≤ 6400 / 3 * 7 * Z * (4 * u) := by
    calc farR = 6400 / 3 * √40 * (√a * √a) * (δ ^ 5 * t / θ) * A2 := by
          simp only [farR]; ring
      _ = 6400 / 3 * √40 * Z * A2 := by rw [hs]; simp only [Z]; ring
      _ ≤ _ := by gcongr
  have hT : 10 ^ 6 / θ * (a * u) * (δ ^ 5 * t) = 10 ^ 6 * Z * u := by
    simp only [Z]; ring
  rw [hT]
  nlinarith [mul_nonneg hZ hu]

end Assembly

section ShellGain

open Real FourierTransform

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem shell_const_rpow_le {τ l θ : ℝ} (hτ : 0 < τ) (hl : 0 < l) (hθ0 : 0 < θ) :
    10 ^ 6 / θ * (τ / (2 * π)) ^ (1 + θ) * (l / (2 * π)) ^ (5 - θ) * (2 / (τ * l)) ^ 3 ≤
      10 ^ 5 / θ * (l / τ) ^ (2 - θ) := by
  have h2π : 0 < 2 * π := by positivity
  set A := τ / (2 * π) with hA
  set D := l / (2 * π) with hD
  have hA0 : 0 < A := by positivity
  have hD0 : 0 < D := by positivity
  have hτA : τ = 2 * π * A := by rw [hA]; field_simp
  have hlD : l = 2 * π * D := by rw [hD]; field_simp
  have hlt : l / τ = D / A := by rw [hτA, hlD]; field_simp
  set Aθ := A ^ θ
  set Dm := D ^ (-θ)
  have hAθ : 0 < Aθ := Real.rpow_pos_of_pos hA0 _
  have hDm : 0 < Dm := Real.rpow_pos_of_pos hD0 _
  have e1 : A ^ (1 + θ) = A * Aθ := by rw [Real.rpow_add hA0, Real.rpow_one]
  have e2 : D ^ (5 - θ) = D ^ 5 * Dm := by
    rw [sub_eq_add_neg, Real.rpow_add hD0]; congr 1; exact_mod_cast Real.rpow_natCast D 5
  have e3 : (D / A) ^ (2 - θ) = D ^ 2 / A ^ 2 * (Dm * Aθ) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.div_rpow hD0.le hA0.le,
      Real.div_rpow hD0.le hA0.le, Real.rpow_neg hA0.le]
    have : (D : ℝ) ^ (2 : ℝ) = D ^ 2 := by exact_mod_cast Real.rpow_natCast D 2
    have h' : (A : ℝ) ^ (2 : ℝ) = A ^ 2 := by exact_mod_cast Real.rpow_natCast A 2
    rw [this, h']; field_simp
    rfl
  rw [hlt, e1, e2, e3, hτA, hlD]
  have hpi : (6 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hpi6 : (80 : ℝ) ≤ (2 * π) ^ 6 := by
    have : (6 : ℝ) ^ 6 ≤ (2 * π) ^ 6 := pow_le_pow_left₀ (by norm_num) hpi 6
    linarith
  have key : 10 ^ 6 / θ * (A * Aθ) * (D ^ 5 * Dm) * (2 / (2 * π * A * (2 * π * D))) ^ 3 =
      8 / (2 * π) ^ 6 * (10 ^ 6 / θ * (D ^ 2 / A ^ 2 * (Dm * Aθ))) := by
    field_simp; ring
  rw [key]
  have hX : 0 ≤ 10 ^ 6 / θ * (D ^ 2 / A ^ 2 * (Dm * Aθ)) := by positivity
  have h8 : 8 / (2 * π) ^ 6 ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  calc 8 / (2 * π) ^ 6 * (10 ^ 6 / θ * (D ^ 2 / A ^ 2 * (Dm * Aθ)))
      ≤ 1 / 10 * (10 ^ 6 / θ * (D ^ 2 / A ^ 2 * (Dm * Aθ))) := by gcongr
    _ = 10 ^ 5 / θ * (D ^ 2 / A ^ 2 * (Dm * Aθ)) := by ring

/-- **Haberman's (12) on `ℝ³` with gain `(l/τ)^{(2-θ)/6}` (MS1c).** For `0 < θ < 1`, on a dyadic
modulation shell `l/2 < m(2πξ) ≤ l` with `8 l ≤ τ`: `‖g‖₆⁶ ≤ (10⁵/θ) (l/τ)^{2-θ} ‖g‖⁶_{X^{1/2}_ζ}`.
AH81's `habLemma33_12` has `(l/τ)^{5/4}`; the paper's (12) has `(l/τ)^2`. -/
theorem habLemma33_12_rpow {τ l θ : ℝ} (hτ : 0 < τ) (hl : 0 < l) (h8 : 8 * l ≤ τ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (F : HabFrame)
    {G : R3 → ℂ} (hGm : Measurable G) (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGE : ∀ ξ, G ξ ≠ 0 → l / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ l) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
      ENNReal.ofReal (10 ^ 5 / θ * (l / τ) ^ (2 - θ)) * habXHat τ F (1 / 2) G ^ 3 := by
  have hx0 : 0 < l / τ := div_pos hl hτ
  rcases lt_or_ge τ (64 * l) with hsmall | hbig
  · -- `8 l ≤ τ < 64 l`: AH81's bound suffices, since `l/τ > 1/64`
    refine (habLemma33_12 hτ hl h8 F hGm hG1 hG2 hGE).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hx1 : l / τ ≤ 1 := by rw [div_le_one hτ]; linarith
    have hx64 : 1 / 64 ≤ l / τ := by
      rw [div_le_div_iff₀ (by norm_num) hτ]; linarith
    have h1 : (l / τ) ^ (5 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
    have h2 : (1 / 64 : ℝ) ^ (2 : ℝ) ≤ (l / τ) ^ (2 - θ) := by
      calc (1 / 64 : ℝ) ^ (2 : ℝ) ≤ (1 / 64 : ℝ) ^ (2 - θ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ ≤ (l / τ) ^ (2 - θ) := Real.rpow_le_rpow (by norm_num) hx64 (by linarith)
    have h3 : (1 / 64 : ℝ) ^ (2 : ℝ) = 1 / 4096 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h3] at h2
    have hθ' : 10 ^ 5 ≤ 10 ^ 5 / θ := by
      rw [le_div_iff₀ hθ0]; nlinarith
    have : (16 : ℝ) ≤ 10 ^ 5 / θ * (1 / 4096) := by nlinarith
    nlinarith [Real.rpow_nonneg hx0.le (5 / 4 : ℝ)]
  · have h2π : (0 : ℝ) < 2 * π := by positivity
    set a := τ / (2 * π) with ha_def
    set δ := l / (2 * π) with hδ_def
    have hδ : 0 < δ := by positivity
    have haδ : 64 * δ ≤ a := by
      rw [hδ_def, ha_def, mul_div_assoc']; exact div_le_div_of_nonneg_right hbig h2π.le
    set S := {ξ : R3 | ξ - a • F.e2 ∈ habCyl0 F.e1 a δ}
    have hS : MeasurableSet S :=
      (measurableSet_habCyl0 _ _ _).preimage (by fun_prop : Measurable fun ξ : R3 => ξ - a • F.e2)
    have hGS : ∀ ξ, ξ ∉ S → G ξ = 0 := by
      intro ξ hξ
      by_contra h0
      apply hξ
      have hm := sub_mem_habCyl0_of_habMod_le h8 hl F (hGE ξ h0).2
      rw [freq_sub_smul] at hm
      have hm' := mem_habCyl0_of_smul h2π hm
      change ξ - a • F.e2 ∈ habCyl0 F.e1 a δ
      exact hm'
    set K := ENNReal.ofReal (10 ^ 6 / θ * a ^ (1 + θ) * δ ^ (5 - θ))
    have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
    have step1 := eLpNorm_fourierInv_six_pow_le hS hGm hG1 hG2 hGS hK
      (fun η => tripleConv_habCyl_le_rpow F.norm_e1 hδ haδ hθ0 hθ1 (a • F.e2) η)
    have hL2 : ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (2 / (τ * l)) * habXHat τ F (1 / 2) G := by
      rw [habXHat, two_mul_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      by_cases h0 : G ξ = 0
      · simp [h0]
      obtain ⟨h1, h2⟩ := hGE ξ h0
      have hp := habSym_norm_ge hτ hl h8 F h1 h2
      have h1le : 1 ≤ ENNReal.ofReal (2 / (τ * l)) *
          (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
        rw [ENNReal.rpow_one]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
          _ ≤ ENNReal.ofReal (2 / (τ * l) * ‖habSym τ F (freq ξ)‖) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
          _ = ENNReal.ofReal (2 / (τ * l)) * ‖habSym τ F (freq ξ)‖ₑ := by
              rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
          _ ≤ _ := mul_le_mul' le_rfl le_self_add
      calc ‖G ξ‖ₑ ^ 2 = 1 * ‖G ξ‖ₑ ^ 2 := (one_mul _).symm
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl
    have step2 : eLpNorm G 2 volume ^ 6 ≤
        ENNReal.ofReal (2 / (τ * l)) ^ 3 * habXHat τ F (1 / 2) G ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, eLpNorm_two_pow hGm.aestronglyMeasurable,
        ← mul_pow]
      exact pow_le_pow_left₀ zero_le hL2 3
    have hKr : K * ENNReal.ofReal (2 / (τ * l)) ^ 3 ≤
        ENNReal.ofReal (10 ^ 5 / θ * (l / τ) ^ (2 - θ)) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (shell_const_rpow_le hτ hl hθ0)
    calc eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤ K * eLpNorm G 2 volume ^ 6 := step1
      _ ≤ K * (ENNReal.ofReal (2 / (τ * l)) ^ 3 * habXHat τ F (1 / 2) G ^ 3) :=
          mul_le_mul' le_rfl step2
      _ = (K * ENNReal.ofReal (2 / (τ * l)) ^ 3) * habXHat τ F (1 / 2) G ^ 3 :=
          (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul' hKr le_rfl

/-- **The shell gain for every `a ∈ (1/6, 1/3)` (MS1c).** This is the body of the interface
`HabShellGain a C` (MS2, `UnboundedMagneticUniformA3D`) with `C = 10⁵/(2 - 6a)`; there
`HabShellGain a (10 ^ 5 / (2 - 6 * a))` follows by `exact habShellGain_body_of_lt_third ha₁ ha₂`. -/
theorem habShellGain_body_of_lt_third {a : ℝ} (ha₁ : 1 / 6 < a) (ha₂ : a < 1 / 3) :
    ∀ (τ l : ℝ) (F : HabFrame) (G : R3 → ℂ), 0 < τ → 0 < l → 8 * l ≤ τ → Measurable G →
      Integrable G → MemLp G 2 →
      (∀ ξ, G ξ ≠ 0 → l / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ l) →
      eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
        ENNReal.ofReal (10 ^ 5 / (2 - 6 * a) * (l / τ) ^ (6 * a)) *
          habXHat τ F (1 / 2) G ^ 3 := by
  intro τ l F G hτ hl h8 hGm hG1 hG2 hGE
  have h := habLemma33_12_rpow (θ := 2 - 6 * a) hτ hl h8 (by linarith) (by linarith) F hGm hG1
    hG2 hGE
  rwa [show (2 : ℝ) - (2 - 6 * a) = 6 * a by ring] at h

end ShellGain

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
