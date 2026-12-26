/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D

open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The Gagliardo double integral (the cube of the seminorm part of `slobNorm`). -/
def gagl (t : ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)

/-- Near/far bound for the multiplier part of the Gagliardo kernel. -/
def multK (t M L : ℝ) (z : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (L ^ 3) * (closedBall (0 : R3) 1).indicator
      (fun z => ENNReal.ofReal (‖z‖ ^ (-(3 * t)))) z +
    ENNReal.ofReal (8 * M ^ 3) * (closedBall (0 : R3) 1)ᶜ.indicator
      (fun z => ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * t)))) z

theorem measurable_multK (t M L : ℝ) : Measurable (multK t M L) := by
  unfold multK
  refine (Measurable.const_mul ?_ _).add (Measurable.const_mul ?_ _)
  · exact (by fun_prop : Measurable fun z : R3 => ENNReal.ofReal (‖z‖ ^ (-(3 * t)))).indicator
      measurableSet_closedBall
  · exact (by fun_prop : Measurable fun z : R3 =>
      ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * t)))).indicator measurableSet_closedBall.compl

theorem lintegral_multK_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (M L : ℝ) :
    ∫⁻ z, multK t M L z ≠ ⊤ := by
  unfold multK
  rw [lintegral_add_left ((by fun_prop : Measurable fun z : R3 =>
      ENNReal.ofReal (‖z‖ ^ (-(3 * t)))).indicator measurableSet_closedBall |>.const_mul _),
    lintegral_const_mul _ ((by fun_prop : Measurable fun z : R3 =>
      ENNReal.ofReal (‖z‖ ^ (-(3 * t)))).indicator measurableSet_closedBall),
    lintegral_const_mul _ ((by fun_prop : Measurable fun z : R3 =>
      ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * t)))).indicator measurableSet_closedBall.compl),
    lintegral_closedBall_rpow (by linarith) one_pos,
    lintegral_compl_closedBall_rpow (by linarith) one_pos]
  simp [ENNReal.mul_eq_top]

theorem real_near {Δ d L t : ℝ} (hΔ : 0 ≤ Δ) (hd : 0 < d) (hΔL : Δ ≤ L * d) :
    Δ ^ (3 : ℝ) / d ^ (3 + 3 * t) ≤ L ^ 3 * d ^ (-(3 * t)) := by
  rw [rpow_add hd, rpow_neg hd.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast,
    rpow_natCast]
  have h3 : Δ ^ 3 ≤ (L * d) ^ 3 := pow_le_pow_left₀ hΔ hΔL 3
  have hp : 0 < d ^ 3 := by positivity
  have hq : 0 < d ^ (((3 : ℕ) : ℝ) * t) := rpow_pos_of_pos hd _
  rw [div_le_iff₀ (mul_pos hp hq)]
  calc Δ ^ 3 ≤ (L * d) ^ 3 := h3
    _ = L ^ 3 * (d ^ (((3 : ℕ) : ℝ) * t))⁻¹ * (d ^ 3 * d ^ (((3 : ℕ) : ℝ) * t)) := by
        field_simp

theorem real_far {Δ d M t : ℝ} (hΔ : 0 ≤ Δ) (hd : 0 < d) (hΔM : Δ ≤ 2 * M) :
    Δ ^ (3 : ℝ) / d ^ (3 + 3 * t) ≤ 8 * M ^ 3 * d ^ (-(3 + 3 * t)) := by
  rw [rpow_neg hd.le, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (rpow_nonneg hd.le _)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  calc Δ ^ 3 ≤ (2 * M) ^ 3 := pow_le_pow_left₀ hΔ hΔM 3
    _ = 8 * M ^ 3 := by ring

theorem enorm_rpow_div {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    ENNReal.ofReal a ^ (3 : ℝ) / ENNReal.ofReal d ^ e = ENNReal.ofReal (a ^ (3 : ℝ) / d ^ e) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ENNReal.ofReal_rpow_of_pos hd,
    ENNReal.ofReal_div_of_pos (rpow_pos_of_pos hd _)]

/-- The pointwise multiplier-kernel bound. -/
theorem multK_bound {t M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {ψ : R3 → ℂ}
    (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) (x y : R3) :
    ‖ψ x - ψ y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤ multK t M L (x - y) := by
  by_cases hxy : x = y
  · subst hxy
    simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [← ofReal_norm, ← ofReal_norm, enorm_rpow_div (norm_nonneg _) hd]
  unfold multK
  by_cases h1 : ‖x - y‖ ≤ 1
  · have hm : x - y ∈ closedBall (0 : R3) 1 := by simpa using h1
    rw [indicator_of_mem hm, indicator_of_notMem (fun h => h hm : x - y ∉ (closedBall (0 : R3) 1)ᶜ)]
    refine le_add_right ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (real_near (norm_nonneg _) hd (hψL x y))
  · have hm : x - y ∉ closedBall (0 : R3) 1 := by simpa using h1
    rw [indicator_of_notMem hm, indicator_of_mem (hm : x - y ∈ (closedBall (0 : R3) 1)ᶜ)]
    refine le_add_left ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (real_far (norm_nonneg _) hd ?_)
    calc ‖ψ x - ψ y‖ ≤ ‖ψ x‖ + ‖ψ y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hψb x, hψb y]

theorem enorm_le_ofReal {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) :
    ‖z‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal (M ^ 3) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  exact pow_le_pow_left₀ (norm_nonneg _) h 3

/-- The pointwise product split `ψg(x) − ψg(y) = ψ(y)(g x − g y) + (ψ x − ψ y) g(x)`. -/
theorem mult_pt {t M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {ψ : R3 → ℂ}
    (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) (g : R3 → ℂ) (x y : R3) :
    ‖ψ x * g x - ψ y * g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤
      4 * ENNReal.ofReal (M ^ 3) * (‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
        4 * (‖g x‖ₑ ^ (3 : ℝ) * multK t M L (x - y)) := by
  have e : ψ x * g x - ψ y * g y = ψ y * (g x - g y) + (ψ x - ψ y) * g x := by ring
  set a := ‖ψ y‖ₑ * ‖g x - g y‖ₑ
  set b := ‖ψ x - ψ y‖ₑ * ‖g x‖ₑ
  have h1 : ‖ψ x * g x - ψ y * g y‖ₑ ^ (3 : ℝ) ≤ 4 * (a ^ (3 : ℝ) + b ^ (3 : ℝ)) := by
    rw [e]
    calc ‖ψ y * (g x - g y) + (ψ x - ψ y) * g x‖ₑ ^ (3 : ℝ) ≤ (a + b) ^ (3 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_mul, eNorm_mul]
      _ ≤ 2 ^ ((3 : ℝ) - 1) * (a ^ (3 : ℝ) + b ^ (3 : ℝ)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
      _ = 4 * (a ^ (3 : ℝ) + b ^ (3 : ℝ)) := by norm_num
  have ha : a ^ (3 : ℝ) ≤ ENNReal.ofReal (M ^ 3) * ‖g x - g y‖ₑ ^ (3 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact mul_le_mul' (enorm_le_ofReal (hψb y)) le_rfl
  have hb : b ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤ ‖g x‖ₑ ^ (3 : ℝ) * multK t M L (x - y) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm, mul_div_assoc]
    exact mul_le_mul' le_rfl (multK_bound hM hL hψb hψL x y)
  calc _ ≤ 4 * (a ^ (3 : ℝ) + b ^ (3 : ℝ)) / ‖x - y‖ₑ ^ (3 + 3 * t) := by gcongr
    _ = 4 * (a ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
        4 * (b ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) := by
        rw [mul_div_assoc, ENNReal.add_div, mul_add]
    _ ≤ _ := by
        refine add_le_add ?_ (mul_le_mul' le_rfl hb)
        calc 4 * (a ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t))
            ≤ 4 * (ENNReal.ofReal (M ^ 3) * ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) :=
              mul_le_mul' le_rfl (ENNReal.div_le_div_right ha _)
          _ = _ := by rw [mul_div_assoc, mul_assoc]

/-- The Gagliardo integral of a product with a bounded Lipschitz multiplier. -/
theorem gagl_mul_le {t M L : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M) (hL : 0 ≤ L) {ψ : R3 → ℂ}
    (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) {g : R3 → ℂ}
    (hg : Measurable g) :
    gagl t (fun x => ψ x * g x) ≤ 4 * ENNReal.ofReal (M ^ 3) * gagl t g +
      4 * (∫⁻ z, multK t M L z) * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) := by
  have hc4 : (4 : ℝ≥0∞) * ENNReal.ofReal (M ^ 3) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  have hgx : ∀ x, ‖g x‖ₑ ^ (3 : ℝ) ≠ ⊤ := fun x =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top
  unfold gagl
  calc _ ≤ ∫⁻ x, ∫⁻ y, (4 * ENNReal.ofReal (M ^ 3) *
          (‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
          4 * (‖g x‖ₑ ^ (3 : ℝ) * multK t M L (x - y))) :=
        lintegral_mono fun x => lintegral_mono fun y => mult_pt hM hL hψb hψL g x y
    _ = ∫⁻ x, (4 * ENNReal.ofReal (M ^ 3) *
          ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
          4 * (‖g x‖ₑ ^ (3 : ℝ) * ∫⁻ z, multK t M L z) := by
        refine lintegral_congr fun x => ?_
        have hm : Measurable fun y => 4 * (‖g x‖ₑ ^ (3 : ℝ) * multK t M L (x - y)) :=
          (((measurable_multK t M L).comp (measurable_const.sub measurable_id)).const_mul
            _).const_mul _
        rw [lintegral_add_right _ hm,
          lintegral_const_mul' _ _ hc4, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (hgx x)]
        congr 3
        exact lintegral_sub_left_eq_self (multK t M L) x
    _ = 4 * ENNReal.ofReal (M ^ 3) * (∫⁻ x, ∫⁻ y,
          ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
          4 * (∫⁻ z, multK t M L z) * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) := by
        rw [lintegral_add_right _ (((hg.eNorm.pow_const _).mul_const _).const_mul _),
          lintegral_const_mul' _ _ hc4, lintegral_const_mul' _ _ (by simp),
          lintegral_mul_const' _ _ (lintegral_multK_ne_top ht0 ht1 M L)]
        ring

theorem slobNorm_eq_gagl (t : ℝ) (f : R3 → ℂ) :
    slobNorm t f = eLpNorm f 3 volume + gagl t f ^ (1 / 3 : ℝ) := rfl

theorem eLpNorm_three {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm f 3 volume = (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  norm_num

/-- **Multiplier lemma.** A bounded Lipschitz multiplier is bounded on `W^{t,3}(ℝ³)`,
`0 < t < 1`, with a constant depending only on `t` and the bounds `M`, `L`. -/
theorem slobNorm_mul_le {t M L : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ψ : R3 → ℂ}, (∀ x, ‖ψ x‖ ≤ M) →
      (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → ∀ {g : R3 → ℂ}, Measurable g →
      slobNorm t (fun x => ψ x * g x) ≤ C * slobNorm t g := by
  set cK := ∫⁻ z, multK t M L z
  have hcK : cK ≠ ⊤ := lintegral_multK_ne_top ht0 ht1 M L
  set α := (4 * ENNReal.ofReal (M ^ 3)) ^ (1 / 3 : ℝ)
  set β := (4 * cK) ^ (1 / 3 : ℝ)
  have hα : α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (by simp) (by simp))
  have hβ : β ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (by simp) hcK)
  refine ⟨ENNReal.ofReal M + α + β, by simp [hα, hβ], fun {ψ} hψb hψL {g} hg => ?_⟩
  set E := eLpNorm g 3 volume
  set G := gagl t g ^ (1 / 3 : ℝ)
  have h1 : eLpNorm (fun x => ψ x * g x) 3 volume ≤ ENNReal.ofReal M * E := by
    have hψc : Continuous ψ := (LipschitzWith.of_dist_le' (K := L) fun x y => by
      simpa [dist_eq_norm] using hψL x y).continuous
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hψc.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_) 3
    rw [Pi.mul_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (hψb x) (norm_nonneg _)
  have h2 : gagl t (fun x => ψ x * g x) ^ (1 / 3 : ℝ) ≤ α * G + β * E := by
    calc _ ≤ (4 * ENNReal.ofReal (M ^ 3) * gagl t g + 4 * cK * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^
          (1 / 3 : ℝ) := ENNReal.rpow_le_rpow (gagl_mul_le ht0 ht1 hM hL hψb hψL hg) (by norm_num)
      _ ≤ (4 * ENNReal.ofReal (M ^ 3) * gagl t g) ^ (1 / 3 : ℝ) +
          (4 * cK * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
      _ = α * G + β * E := by
          have hE3 : E = (∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := eLpNorm_three hg
          rw [ENNReal.mul_rpow_of_nonneg (4 * ENNReal.ofReal (M ^ 3)) (gagl t g) (by norm_num),
            ENNReal.mul_rpow_of_nonneg (4 * cK) _ (by norm_num), hE3]
  rw [slobNorm_eq_gagl, slobNorm_eq_gagl]
  calc _ ≤ ENNReal.ofReal M * E + (α * G + β * E) := add_le_add h1 h2
    _ ≤ (ENNReal.ofReal M + α + β) * (E + G) := by
        have hE : E ≤ E + G := le_self_add
        have hG : G ≤ E + G := le_add_self
        calc ENNReal.ofReal M * E + (α * G + β * E)
            ≤ ENNReal.ofReal M * (E + G) + (α * (E + G) + β * (E + G)) := by gcongr
          _ = (ENNReal.ofReal M + α + β) * (E + G) := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
