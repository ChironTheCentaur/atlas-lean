/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# `W^{t,3}` bound of the Newton field `∇Φ * f` (A² representation, kill test K3)

For `f ∈ L^r(ℝ³)` supported in `closedBall 0 R`, `3/2 < r < 3`, and `0 < t < 2 − 3/r`,
`slobNorm t ((∇Φ * f)ⱼ) ≤ C ‖f‖_{L^r}` (`slobNorm_newtConv_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D

open MeasureTheory Real Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D
  MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `(∇Φ * f)ⱼ (x) = ∫ Kⱼ(x − y) f(y) dy`. -/
def newtConv (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y, ((newtK (x - y) j : ℝ) : ℂ) * f y

theorem enorm_newtK_apply_le (z : R3) (j : Fin 3) : ‖((newtK z j : ℝ) : ℂ)‖ₑ ≤ ‖newtK z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (newtK z) j)

theorem measurable_newtConv_integrand (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) :
    Measurable fun p : R3 × R3 => ((newtK (p.1 - p.2) j : ℝ) : ℂ) * f p.2 := by
  have hK : Measurable fun p : R3 × R3 => newtK (p.1 - p.2) j :=
    (by fun_prop : Measurable fun v : R3 => v j).comp (measurable_newtK.comp measurable_sub)
  exact (Complex.measurable_ofReal.comp hK).mul (hf.comp measurable_snd)

theorem stronglyMeasurable_newtConv (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) :
    StronglyMeasurable (newtConv j f) :=
  (measurable_newtConv_integrand j hf).stronglyMeasurable.integral_prod_right'

theorem enorm_newtConv_le (j : Fin 3) (f : R3 → ℂ) (x : R3) :
    ‖newtConv j f x‖ₑ ≤ ∫⁻ y, ‖newtK (x - y)‖ₑ * ‖f y‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [eNorm_mul]
  exact mul_le_mul_left (enorm_newtK_apply_le _ _) _

/-- The Young exponent `q` with `1/q + 1/r = 4/3`. -/
def youngQ (r : ℝ) : ℝ := 3 * r / (4 * r - 3)

theorem youngQ_spec {r : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) :
    1 < youngQ r ∧ youngQ r < 3 / 2 ∧ 1 / youngQ r + 1 / r = 4 / 3 := by
  have h1 : 0 < 4 * r - 3 := by linarith
  unfold youngQ
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h1]; linarith
  · rw [div_lt_iff₀ h1]; linarith
  · field_simp; ring

/-- Hölder on a ball: `∫ F ≤ |B_R|^{1/p} (∫ F^r)^{1/r}` for `F` supported in `B_R`. -/
theorem lintegral_le_of_support {r R : ℝ} (hr : 1 < r) {F : R3 → ℝ≥0∞} (hF : Measurable F)
    (hsupp : ∀ y, y ∉ closedBall (0 : R3) R → F y = 0) :
    ∫⁻ y, F y ≤ volume (closedBall (0 : R3) R) ^ (1 / r.conjExponent) *
      (∫⁻ y, F y ^ r) ^ (1 / r) := by
  have hpq : r.conjExponent.HolderConjugate r := (Real.HolderConjugate.conjExponent hr).symm
  have e : (fun y => F y) = fun y => ((closedBall (0 : R3) R).indicator (1 : R3 → ℝ≥0∞) * F) y := by
    funext y
    by_cases hy : y ∈ closedBall (0 : R3) R
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy, hsupp y hy]
  rw [e]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    ((measurable_one.indicator measurableSet_closedBall).aemeasurable) hF.aemeasurable).trans
    (le_of_eq ?_)
  congr 2
  have e2 : ∀ y, (closedBall (0 : R3) R).indicator (1 : R3 → ℝ≥0∞) y ^ r.conjExponent =
      (closedBall (0 : R3) R).indicator 1 y := fun y =>
    by
    rw [indicator_rpow (lt_trans zero_lt_one hpq.lt) y]; congr 1; funext w; simp
  simp_rw [e2]
  rw [lintegral_indicator measurableSet_closedBall]
  simp

/-- `∫ (|K| * F)³ ≤ C (∫ F^r)^{3/r}` for `F` supported in `B_R`, `3/2 < r < 3`. -/
theorem lintegral_newtK_conv_cube_le {r R : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (_hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : R3 → ℝ≥0∞, Measurable F →
      (∀ y, y ∉ closedBall (0 : R3) R → F y = 0) →
      ∫⁻ x, (∫⁻ y, ‖newtK (x - y)‖ₑ * F y) ^ (3 : ℝ) ≤ C * (∫⁻ y, F y ^ r) ^ (3 / r) := by
  obtain ⟨hq1, hq, hqr⟩ := youngQ_spec hr hr3
  set q := youngQ r
  set c : ℝ := (4 * π)⁻¹
  set kn : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal c *
    (closedBall (0 : R3) 1).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))) z
  set kf : R3 → ℝ≥0∞ := fun z => ENNReal.ofReal c *
    (closedBall (0 : R3) 1)ᶜ.indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))) z
  have hkn : Measurable kn := measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall)
  have hkf : Measurable kf := measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
    ENNReal.ofReal (‖w‖ ^ (-(2 : ℝ)))).indicator measurableSet_closedBall.compl)
  have hsplit : ∀ z, ‖newtK z‖ₑ ≤ kn z + kf z := by
    intro z
    refine (enorm_newtK_le z).trans ?_
    by_cases hz : z ∈ closedBall (0 : R3) 1
    · simp only [kn, kf, indicator_of_mem hz]; exact le_self_add
    · simp only [kn, kf, indicator_of_mem (show z ∈ (closedBall (0 : R3) 1)ᶜ from hz)]
      exact le_add_self
  set Kq := ∫⁻ z, kn z ^ q
  set K3 := ∫⁻ z, kf z ^ (3 : ℝ)
  set V := volume (closedBall (0 : R3) R)
  have hKq : Kq ≠ ⊤ := by
    simp only [Kq, kn]
    rw [lintegral_ball_pow (by positivity) (by linarith) (by linarith) one_pos]
    exact ENNReal.ofReal_ne_top
  have hK3 : K3 ≠ ⊤ := by
    simp only [K3, kf]
    rw [lintegral_compl_ball_pow (by positivity) (by norm_num) (by norm_num) one_pos]
    exact ENNReal.ofReal_ne_top
  have hV : V ≠ ⊤ := measure_closedBall_lt_top.ne
  set p := r.conjExponent
  refine ⟨4 * (Kq ^ (3 / q) + K3 * V ^ (3 / p)), ?_, ?_⟩
  · have hp : 0 < p := (Real.HolderConjugate.conjExponent (by linarith : 1 < r)).symm.pos
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg
      (by positivity) hKq, ENNReal.mul_ne_top hK3 (ENNReal.rpow_ne_top_of_nonneg
        (by positivity) hV)⟩)
  intro F hF hsupp
  set Ir := ∫⁻ y, F y ^ r
  have hp : 0 < p := (Real.HolderConjugate.conjExponent (by linarith : 1 < r)).symm.pos
  have hpt : ∀ x, (∫⁻ y, ‖newtK (x - y)‖ₑ * F y) ^ (3 : ℝ) ≤
      4 * ((∫⁻ y, kn (x - y) * F y) ^ (3 : ℝ) + (∫⁻ y, kf (x - y) * F y) ^ (3 : ℝ)) := by
    intro x
    have hle : ∫⁻ y, ‖newtK (x - y)‖ₑ * F y ≤
        (∫⁻ y, kn (x - y) * F y) + ∫⁻ y, kf (x - y) * F y := by
      refine (lintegral_mono fun y => ?_).trans (le_of_eq (lintegral_add_left
        (f := fun y => kn (x - y) * F y) (g := fun y => kf (x - y) * F y)
        ((hkn.comp (measurable_const.sub measurable_id)).mul hF)))
      dsimp only
      rw [← add_mul]; exact mul_le_mul_left (hsplit _) _
    refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans ?_
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)).trans (le_of_eq ?_)
    norm_num
  have hn := lintegral_conv_cube_le hkn hF hq1.le (by linarith) (by linarith) hr3.le hqr
  have hf := lintegral_conv_cube_le hkf hF (q := 3) (r := 1) (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num)
  have hL1 := lintegral_le_of_support (by linarith : 1 < r) hF hsupp
  have hL1' : (∫⁻ z, F z ^ (1 : ℝ)) ^ (3 / (1 : ℝ)) ≤ V ^ (3 / p) * Ir ^ (3 / r) := by
    simp only [ENNReal.rpow_one, div_one]
    refine (ENNReal.rpow_le_rpow hL1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2 <;> ring
  have hK3' : (∫⁻ z, kf z ^ (3 : ℝ)) ^ (3 / (3 : ℝ)) = K3 := by
    rw [div_self (by norm_num : (3 : ℝ) ≠ 0), ENNReal.rpow_one]
  calc ∫⁻ x, (∫⁻ y, ‖newtK (x - y)‖ₑ * F y) ^ (3 : ℝ)
      ≤ ∫⁻ x, 4 * ((∫⁻ y, kn (x - y) * F y) ^ (3 : ℝ) + (∫⁻ y, kf (x - y) * F y) ^ (3 : ℝ)) :=
        lintegral_mono hpt
    _ = 4 * ((∫⁻ x, (∫⁻ y, kn (x - y) * F y) ^ (3 : ℝ)) +
          ∫⁻ x, (∫⁻ y, kf (x - y) * F y) ^ (3 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left]
        exact (Measurable.lintegral_prod_right ((hkn.comp measurable_sub).mul
          (hF.comp measurable_snd))).pow_const _
    _ ≤ 4 * (Kq ^ (3 / q) * Ir ^ (3 / r) + K3 * (V ^ (3 / p) * Ir ^ (3 / r))) := by
        refine mul_le_mul' le_rfl (add_le_add hn ?_)
        rw [← hK3']; exact hf.trans (mul_le_mul' le_rfl hL1')
    _ = 4 * (Kq ^ (3 / q) + K3 * V ^ (3 / p)) * Ir ^ (3 / r) := by ring

/-! ## The Gagliardo integral from translation bounds -/

theorem enorm_rpow_eq_ofReal (h : R3) {e : ℝ} (he : 0 ≤ e) :
    ‖h‖ₑ ^ e = ENNReal.ofReal (‖h‖ ^ e) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he]

/-- If `∫ |g(x+h) − g(x)|³ dx ≤ A |h|^{3α}` and `≤ B` for every `h ≠ 0`, and `0 ≤ t < α`, then the
Gagliardo integral of order `t` is at most `4π (A/(3α − 3t) + B/(3t))`. -/
theorem gagliardo_le {g : R3 → ℂ} (hg : Measurable g) {t α : ℝ} (ht : 0 < t) (htα : t < α)
    {A B : ℝ≥0∞}
    (hA : ∀ h : R3, h ≠ 0 → ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (3 : ℝ) ≤ A * ENNReal.ofReal (‖h‖ ^ (3 * α)))
    (hB : ∀ h : R3, h ≠ 0 → ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (3 : ℝ) ≤ B) :
    ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤
      A * (ENNReal.ofReal (4 * π) * ENNReal.ofReal (1 ^ (3 - (3 + 3 * t - 3 * α)) /
        (3 - (3 + 3 * t - 3 * α)))) +
      B * (ENNReal.ofReal (4 * π) * ENNReal.ofReal (1 ^ (3 - (3 + 3 * t)) / (3 + 3 * t - 3))) := by
  set Φ : R3 → R3 → ℝ≥0∞ := fun x y => ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)
  have hΦ : Measurable fun p : R3 × R3 => Φ p.1 (p.1 + p.2) := by
    simp only [Φ]
    have h1 : Measurable fun p : R3 × R3 => g p.1 - g (p.1 + p.2) :=
      (hg.comp measurable_fst).sub (hg.comp (measurable_fst.add measurable_snd))
    exact (h1.eNorm.pow_const _).div
      ((measurable_fst.sub (measurable_fst.add measurable_snd)).eNorm.pow_const _)
  have e1 : ∀ x, ∫⁻ y, Φ x y = ∫⁻ h, Φ x (x + h) := fun x =>
    (lintegral_add_left_eq_self (fun y => Φ x y) x).symm
  show ∫⁻ x, ∫⁻ y, Φ x y ≤ _
  simp_rw [e1]
  rw [lintegral_lintegral_swap hΦ.aemeasurable]
  have hb : 3 + 3 * t - 3 * α < 3 := by linarith
  have ha : 3 < 3 + 3 * t := by linarith
  have hpt : ∀ᵐ h : R3, ∫⁻ x, Φ x (x + h) ≤
      A * (closedBall (0 : R3) 1).indicator
          (fun w => ENNReal.ofReal (‖w‖ ^ (-(3 + 3 * t - 3 * α)))) h +
        B * (closedBall (0 : R3) 1)ᶜ.indicator
          (fun w => ENNReal.ofReal (‖w‖ ^ (-(3 + 3 * t)))) h := by
    have h0 : ∀ᵐ h : R3, h ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton 0
    filter_upwards [h0] with h hh
    have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
    have ee : ∫⁻ x, Φ x (x + h) = (∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (3 : ℝ)) *
        ENNReal.ofReal (‖h‖ ^ (-(3 + 3 * t))) := by
      simp only [Φ]
      have : ∀ x : R3, ‖g x - g (x + h)‖ₑ ^ (3 : ℝ) / ‖x - (x + h)‖ₑ ^ (3 + 3 * t) =
          ‖g (x + h) - g x‖ₑ ^ (3 : ℝ) * ENNReal.ofReal (‖h‖ ^ (-(3 + 3 * t))) := by
        intro x
        rw [sub_add_cancel_left, eNorm_neg, eNorm_sub_rev, div_eq_mul_inv,
          enorm_rpow_eq_ofReal h (by linarith), ← ENNReal.ofReal_inv_of_pos (by positivity),
          Real.rpow_neg hn.le]
      simp_rw [this]
      exact lintegral_mul_const _
        ((by fun_prop : Measurable fun x : R3 => g (x + h) - g x).eNorm.pow_const _)
    rw [ee]
    by_cases h1 : h ∈ closedBall (0 : R3) 1
    · rw [indicator_of_mem h1, indicator_of_notMem (show h ∉ (closedBall (0 : R3) 1)ᶜ from
        fun hc => hc h1), mul_zero, add_zero]
      refine (mul_le_mul' (hA h hh) le_rfl).trans (le_of_eq ?_)
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn]
      congr 3; ring
    · rw [indicator_of_notMem h1, indicator_of_mem (show h ∈ (closedBall (0 : R3) 1)ᶜ from h1),
        mul_zero, zero_add]
      exact mul_le_mul' (hB h hh) le_rfl
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left, lintegral_const_mul, lintegral_const_mul,
    lintegral_closedBall_rpow hb one_pos, lintegral_compl_closedBall_rpow ha one_pos]
  · exact (by fun_prop : Measurable fun w : R3 =>
      ENNReal.ofReal (‖w‖ ^ (-(3 + 3 * t)))).indicator measurableSet_closedBall.compl
  · exact (by fun_prop : Measurable fun w : R3 =>
      ENNReal.ofReal (‖w‖ ^ (-(3 + 3 * t - 3 * α)))).indicator measurableSet_closedBall
  · exact measurable_const.mul ((by fun_prop : Measurable fun w : R3 =>
      ENNReal.ofReal (‖w‖ ^ (-(3 + 3 * t - 3 * α)))).indicator measurableSet_closedBall)

/-! ## Translation bounds for `∇Φ * f` -/

/-- The Hölder exponent `α = 3/q − 2 = 2 − 3/r` of `∇Φ * f`. -/
def newtAlpha (r : ℝ) : ℝ := 3 / youngQ r - 2

theorem integrable_newtConv_integrand (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) {x : R3}
    (hx : ∫⁻ y, ‖newtK (x - y)‖ₑ * ‖f y‖ₑ < ⊤) :
    Integrable fun y => ((newtK (x - y) j : ℝ) : ℂ) * f y := by
  refine ⟨((measurable_newtConv_integrand j hf).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hx
  rw [eNorm_mul]
  exact mul_le_mul_left (enorm_newtK_apply_le _ _) _

theorem newtConv_translate_le (j : Fin 3) {r R : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (hR : 0 < R) :
    ∃ C0 : ℝ≥0∞, C0 ≠ ⊤ ∧ ∃ Cd : ℝ≥0∞, Cd ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f →
      (∀ y, y ∉ closedBall (0 : R3) R → f y = 0) → ∫⁻ y, ‖f y‖ₑ ^ r ≠ ⊤ →
      (∫⁻ x, ‖newtConv j f x‖ₑ ^ (3 : ℝ) ≤ C0 * (∫⁻ y, ‖f y‖ₑ ^ r) ^ (3 / r)) ∧
      ∀ h : R3, h ≠ 0 → ∫⁻ x, ‖newtConv j f (x + h) - newtConv j f x‖ₑ ^ (3 : ℝ) ≤
        (Cd * (∫⁻ y, ‖f y‖ₑ ^ r) ^ (3 / r)) * ENNReal.ofReal (‖h‖ ^ (3 * newtAlpha r)) := by
  obtain ⟨hq1, hq, hqr⟩ := youngQ_spec hr hr3
  set q := youngQ r
  obtain ⟨C0, hC0, hconv⟩ := lintegral_newtK_conv_cube_le hr hr3 hR
  obtain ⟨Cq, hCq, hdom⟩ := lintegral_domK_rpow_le hq1 hq
  refine ⟨C0, hC0, Cq ^ (3 / q), ENNReal.rpow_ne_top_of_nonneg (by positivity) hCq, ?_⟩
  intro f hf hsupp hIr
  set F : R3 → ℝ≥0∞ := fun y => ‖f y‖ₑ
  have hF : Measurable F := hf.eNorm
  have hFs : ∀ y, y ∉ closedBall (0 : R3) R → F y = 0 := fun y hy => by simp [F, hsupp y hy]
  set Ir := ∫⁻ y, F y ^ r
  set Φ : R3 → ℝ≥0∞ := fun x => ∫⁻ y, ‖newtK (x - y)‖ₑ * F y
  have hΦm : Measurable Φ := Measurable.lintegral_prod_right
    ((measurable_newtK.eNorm.comp measurable_sub).mul (hF.comp measurable_snd))
  have hcube := hconv F hF hFs
  refine ⟨(lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_newtConv_le j f x)
    (by norm_num)).trans hcube, ?_⟩
  intro h hh
  have hfin : ∫⁻ x, Φ x ^ (3 : ℝ) ≠ ⊤ :=
    (lt_of_le_of_lt hcube (ENNReal.mul_lt_top hC0.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIr))).ne
  have hae : ∀ᵐ x, Φ x < ⊤ := by
    filter_upwards [ae_lt_top (hΦm.pow_const _) hfin] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hx
  have hae' : ∀ᵐ x : R3, Φ (x + h) < ⊤ :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hae
  have hpt : ∀ᵐ x, ‖newtConv j f (x + h) - newtConv j f x‖ₑ ^ (3 : ℝ) ≤
      (∫⁻ y, domK h (x - y) * F y) ^ (3 : ℝ) := by
    filter_upwards [hae, hae'] with x hx hx'
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have i1 := integrable_newtConv_integrand j hf hx'
    have i2 := integrable_newtConv_integrand j hf hx
    rw [newtConv, newtConv, ← integral_sub i1 i2]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [← sub_mul, eNorm_mul, ← Complex.ofReal_sub, show x + h - y = (x - y) + h by abel]
    refine mul_le_mul_left ((le_trans ?_ (enorm_newtK_sub_le_domK h (x - y)))) _
    rw [← PiLp.sub_apply, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
  have hY := lintegral_conv_cube_le (measurable_domK h) hF hq1.le (by linarith) (by linarith)
    hr3.le hqr
  calc ∫⁻ x, ‖newtConv j f (x + h) - newtConv j f x‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ x, (∫⁻ y, domK h (x - y) * F y) ^ (3 : ℝ) := lintegral_mono_ae hpt
    _ ≤ (∫⁻ z, domK h z ^ q) ^ (3 / q) * Ir ^ (3 / r) := hY
    _ ≤ (Cq * ENNReal.ofReal (‖h‖ ^ (3 - 2 * q))) ^ (3 / q) * Ir ^ (3 / r) := by
        gcongr; exact hdom h hh
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
            (norm_nonneg _)]
        have hq0 : q ≠ 0 := by linarith
        rw [show (3 - 2 * q) * (3 / q) = 3 * newtAlpha r by
          change (3 - 2 * q) * (3 / q) = 3 * (3 / q - 2); field_simp]
        ring

theorem newtConv_translate_le_const (j : Fin 3) (f : R3 → ℂ) (hf : Measurable f) (h : R3) :
    ∫⁻ x, ‖newtConv j f (x + h) - newtConv j f x‖ₑ ^ (3 : ℝ) ≤
      8 * ∫⁻ x, ‖newtConv j f x‖ₑ ^ (3 : ℝ) := by
  have hg : Measurable (newtConv j f) := (stronglyMeasurable_newtConv j hf).measurable
  calc ∫⁻ x, ‖newtConv j f (x + h) - newtConv j f x‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ x, 4 * (‖newtConv j f (x + h)‖ₑ ^ (3 : ℝ) + ‖newtConv j f x‖ₑ ^ (3 : ℝ)) := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.rpow_le_rpow (eNorm_sub_le) (by norm_num)).trans ?_
        refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)).trans (le_of_eq ?_)
        norm_num
    _ = 4 * ((∫⁻ x, ‖newtConv j f (x + h)‖ₑ ^ (3 : ℝ)) + ∫⁻ x, ‖newtConv j f x‖ₑ ^ (3 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left]
        exact ((hg.comp (measurable_id.add_const h)).eNorm.pow_const _)
    _ = 8 * ∫⁻ x, ‖newtConv j f x‖ₑ ^ (3 : ℝ) := by
        rw [lintegral_add_right_eq_self (fun x => ‖newtConv j f x‖ₑ ^ (3 : ℝ)) h, ← two_mul,
          ← mul_assoc]
        norm_num

/-! ## The kill test K3 -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D in
/-- **K3**: for `f ∈ L^r` supported in `closedBall 0 R`, `3/2 < r < 3`, and
`0 < t < newtAlpha r = 2 − 3/r`, `‖(∇Φ * f)ⱼ‖_{W^{t,3}} ≤ C ‖f‖_{L^r}`, with `C` depending only on
`r, t, R`. -/
theorem slobNorm_newtConv_le (j : Fin 3) {r t R : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < newtAlpha r) (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f →
      (∀ y, y ∉ closedBall (0 : R3) R → f y = 0) →
      slobNorm t (newtConv j f) ≤ C * eLpNorm f (ENNReal.ofReal r) volume := by
  obtain ⟨C0, hC0, Cd, hCd, hT⟩ := newtConv_translate_le j hr hr3 hR
  set c1 : ℝ≥0∞ := ENNReal.ofReal (4 * π) *
    ENNReal.ofReal (1 ^ (3 - (3 + 3 * t - 3 * newtAlpha r)) / (3 - (3 + 3 * t - 3 * newtAlpha r)))
  set c2 : ℝ≥0∞ := ENNReal.ofReal (4 * π) * ENNReal.ofReal (1 ^ (3 - (3 + 3 * t)) / (3 + 3 * t - 3))
  set K : ℝ≥0∞ := Cd * c1 + 8 * C0 * c2
  have hK : K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCd (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top), ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩
  refine ⟨1 + (C0 ^ (1 / 3 : ℝ) + K ^ (1 / 3 : ℝ)), ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC0,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK⟩⟩, ?_⟩
  intro f hf hsupp
  have hr0 : (0 : ℝ) < r := by linarith
  have hLr : eLpNorm f (ENNReal.ofReal r) volume = (∫⁻ y, ‖f y‖ₑ ^ r) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
  set Ir := ∫⁻ y, ‖f y‖ₑ ^ r
  by_cases hIr : Ir = ⊤
  · rw [hLr, hIr, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simp)]
    exact le_top
  obtain ⟨hL3, hD⟩ := hT f hf hsupp hIr
  set g := newtConv j f
  have hg : Measurable g := (stronglyMeasurable_newtConv j hf).measurable
  have hcub : ∀ X : ℝ≥0∞, (X * Ir ^ (3 / r)) ^ (1 / 3 : ℝ) = X ^ (1 / 3 : ℝ) * Ir ^ (1 / r) := by
    intro X
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    congr 2; ring
  have h3 : eLpNorm g 3 volume ≤ C0 ^ (1 / 3 : ℝ) * Ir ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
      show (3 : ℝ≥0∞).toReal = 3 by norm_num, ← hcub]
    exact ENNReal.rpow_le_rpow hL3 (by norm_num)
  have hgag := gagliardo_le hg ht htr (A := Cd * Ir ^ (3 / r)) (B := 8 * (C0 * Ir ^ (3 / r)))
    hD (fun h _ => (newtConv_translate_le_const j f hf h).trans (mul_le_mul' le_rfl hL3))
  have hgag' : ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤ K * Ir ^ (3 / r) := by
    refine hgag.trans (le_of_eq ?_)
    simp only [K]; ring
  unfold slobNorm
  rw [hLr]
  calc eLpNorm g 3 volume +
        (∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) ^ (1 / 3 : ℝ)
      ≤ C0 ^ (1 / 3 : ℝ) * Ir ^ (1 / r) + K ^ (1 / 3 : ℝ) * Ir ^ (1 / r) := by
        refine add_le_add h3 ?_
        rw [← hcub]; exact ENNReal.rpow_le_rpow hgag' (by norm_num)
    _ ≤ (1 + (C0 ^ (1 / 3 : ℝ) + K ^ (1 / 3 : ℝ))) * Ir ^ (1 / r) := by
        rw [← add_mul]; exact mul_le_mul' le_add_self le_rfl

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
