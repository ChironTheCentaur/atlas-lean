/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSliceSobolev3D
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Phase sup bound by the `W^{σ,3}` norm, uniform in the frame (MS3c-1)

Lemma U1(ii) core (Theorem A, `A` real): combining MS3a (`enorm_integral_inv_mul_le`, planar
Cauchy transform ≤ `L³` slice norm) with MS3b (`lintegral_plane_rpow_three_le`, slice `L³` ≤
`W^{σ,3}` for `σ > 1/3`): for continuous `g` vanishing off a ball,

  `‖∫ w, w⁻¹ g(x - P w)‖ₑ ≤ C (‖g‖₃³ + [g]³_{σ,3})^{1/3}`

uniformly in the plane `P` and the point `x`. Also: the `L³` norm and the Slobodeckij double
integral are invariant under every linear isometry of `ℝ³` (rotation invariance of `W^{σ,3}`);
convolution with an `L¹` kernel (`P_{≤100τ}`) and multiplication by a bounded Lipschitz cutoff `χ`
are bounded on both (`slobD_convK_le`, `slobD_mul_le`, `0 < σ < 1` for the cutoff).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Metric
open scoped ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **MS3c-1: uniform phase sup bound.** -/
theorem enorm_cauchy_plane_le {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : 𝔼 → ℂ, Continuous g → (∀ z, ρ < ‖z‖ → g z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] 𝔼) (x : 𝔼),
        ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ ≤
          C * ((∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + slobD σ g) ^ (1 / (3 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := lintegral_plane_rpow_three_le hσ
  refine ⟨phaseL3Const ρ * C ^ (1 / (3 : ℝ)), ENNReal.mul_ne_top (phaseL3Const_ne_top ρ)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC), fun g hg hgρ P x => ?_⟩
  refine (enorm_integral_inv_mul_le P hg.measurable hgρ x).trans ?_
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hb g hg P x) (by norm_num))

/-- `L³` is invariant under linear isometries of `ℝ³`. -/
theorem lintegral_rpow_comp_isometry (U : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (f : 𝔼 → ℂ) :
    ∫⁻ a, ‖f (U a)‖ₑ ^ (3 : ℝ) = ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) :=
  U.measurePreserving.lintegral_comp_emb U.toMeasurableEquiv.measurableEmbedding
    (fun b => ‖f b‖ₑ ^ (3 : ℝ))

/-- The Slobodeckij double integral is invariant under linear isometries of `ℝ³`. -/
theorem slobD_comp_isometry (σ : ℝ) (U : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (f : 𝔼 → ℂ) :
    slobD σ (fun a => f (U a)) = slobD σ f := by
  have hU := U.measurePreserving
  have hE := U.toMeasurableEquiv.measurableEmbedding
  unfold slobD
  have inner : ∀ a : 𝔼, ∫⁻ b, ‖f (U a) - f (U b)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) =
      ∫⁻ b, ‖f (U a) - f b‖ₑ ^ (3 : ℝ) / ‖U a - b‖ₑ ^ (3 + 3 * σ) := by
    intro a
    have e : ∀ b, ‖a - b‖ₑ = ‖U a - U b‖ₑ := fun b => by
      rw [← map_sub, LinearIsometryEquiv.enorm_map]
    simp_rw [e]
    exact hU.lintegral_comp_emb hE
      (fun b' => ‖f (U a) - f b'‖ₑ ^ (3 : ℝ) / ‖U a - b'‖ₑ ^ (3 + 3 * σ))
  simp_rw [inner]
  exact hU.lintegral_comp_emb hE
    (fun a' => ∫⁻ b, ‖f a' - f b‖ₑ ^ (3 : ℝ) / ‖a' - b‖ₑ ^ (3 + 3 * σ))

/-! ### Convolution with an `L¹` kernel is bounded on `L³` and on the Slobodeckij integral

This covers `P_{≤100τ}` (convolution with an integrable kernel, uniformly in `τ`). -/

/-- Weighted Jensen for cubes: `(∫ k g)³ ≤ (∫ k)² ∫ k g³`. -/
theorem lintegral_mul_rpow_three_le_weighted {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {k g : α → ℝ≥0∞} (hk : AEMeasurable k μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, k x * g x ∂μ) ^ (3 : ℝ) ≤
      (∫⁻ x, k x ∂μ) ^ (2 : ℝ) * ∫⁻ x, k x * g x ^ (3 : ℝ) ∂μ := by
  have H := lintegral_mul_rpow_three_le μ (g := fun x => k x ^ (1 / 3 : ℝ) * g x)
    (h := fun x => k x ^ (2 / 3 : ℝ)) ((hk.pow_const _).mul hg) (hk.pow_const _)
  have e1 : ∀ x, k x ^ (1 / 3 : ℝ) * g x * k x ^ (2 / 3 : ℝ) = k x * g x := fun x => by
    rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ x, (k x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = k x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (k x ^ (1 / 3 : ℝ) * g x) ^ (3 : ℝ) = k x * g x ^ (3 : ℝ) := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  simp only [e1, e2, e3] at H
  exact H

/-- Convolution as a Bochner integral. -/
def convK (K f : 𝔼 → ℂ) (a : 𝔼) : ℂ := ∫ z, K z * f (a - z)

theorem enorm_convK_rpow_le {K f : 𝔼 → ℂ} (hK : Measurable K) (hf : Measurable f) (a : 𝔼) :
    ‖convK K f a‖ₑ ^ (3 : ℝ) ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * ‖f (a - z)‖ₑ ^ (3 : ℝ) := by
  calc ‖convK K f a‖ₑ ^ (3 : ℝ) ≤ (∫⁻ z, ‖K z‖ₑ * ‖f (a - z)‖ₑ) ^ (3 : ℝ) := by
        refine ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans_eq ?_)
          (by norm_num)
        exact lintegral_congr fun z => enorm_mul _ _
    _ ≤ _ := lintegral_mul_rpow_three_le_weighted _ hK.eNorm.aemeasurable
        (hf.comp (measurable_const.sub measurable_id)).eNorm.aemeasurable

/-- **`L³` bound for convolution.** -/
theorem lintegral_convK_rpow_le {K f : 𝔼 → ℂ} (hK : Measurable K) (hf : Measurable f) :
    ∫⁻ a, ‖convK K f a‖ₑ ^ (3 : ℝ) ≤ (∫⁻ z, ‖K z‖ₑ) ^ (3 : ℝ) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) := by
  have hm : Measurable fun q : 𝔼 × 𝔼 => ‖K q.2‖ₑ * ‖f (q.1 - q.2)‖ₑ ^ (3 : ℝ) :=
    (hK.comp measurable_snd).eNorm.mul
      ((hf.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const _)
  calc ∫⁻ a, ‖convK K f a‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ a, (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * ‖f (a - z)‖ₑ ^ (3 : ℝ) :=
        lintegral_mono fun a => enorm_convK_rpow_le hK hf a
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * ∫⁻ a, ‖f (a - z)‖ₑ ^ (3 : ℝ) := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right',
          lintegral_lintegral_swap hm.aemeasurable]
        congr 1
        refine lintegral_congr fun z => ?_
        have hz : Measurable fun a : 𝔼 => ‖f (a - z)‖ₑ ^ (3 : ℝ) :=
          (hf.comp (measurable_id.sub measurable_const)).eNorm.pow_const _
        exact lintegral_const_mul (‖K z‖ₑ) hz
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ((∫⁻ z, ‖K z‖ₑ) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) := by
        congr 1
        simp_rw [lintegral_sub_right_eq_self (fun a => ‖f a‖ₑ ^ (3 : ℝ))]
        exact lintegral_mul_const _ hK.eNorm
    _ = _ := by
        rw [← mul_assoc, show (3 : ℝ) = 2 + 1 by norm_num,
          ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]

theorem measurable_convIntegrand {β : Type*} [MeasurableSpace β] {K f : 𝔼 → ℂ}
    (hK : Measurable K) (hf : Measurable f) (p : ℝ) {z a b : β → 𝔼} (hz : Measurable z)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun q => ‖K (z q)‖ₑ * ‖f (a q - z q) - f (b q - z q)‖ₑ ^ (3 : ℝ) /
      ‖a q - b q‖ₑ ^ p :=
  ((hK.comp hz).eNorm.mul (((hf.comp (ha.sub hz)).sub (hf.comp (hb.sub hz))).eNorm.pow_const _)).div
    ((ha.sub hb).eNorm.pow_const _)

/-- **Slobodeckij bound for convolution** (given the two translates are integrable against `K`). -/
theorem slobD_convK_le {K f : 𝔼 → ℂ} (hK : Measurable K) (hf : Measurable f) (σ : ℝ)
    (hint : ∀ a, Integrable (fun z => K z * f (a - z))) :
    slobD σ (convK K f) ≤ (∫⁻ z, ‖K z‖ₑ) ^ (3 : ℝ) * slobD σ f := by
  set p := 3 + 3 * σ
  have hdiff : ∀ a b, convK K f a - convK K f b = ∫ z, K z * (f (a - z) - f (b - z)) := by
    intro a b
    rw [convK, convK, ← integral_sub (hint a) (hint b)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [mul_sub])
  have hpt : ∀ a b, ‖convK K f a - convK K f b‖ₑ ^ (3 : ℝ) ≤ (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) *
      ∫⁻ z, ‖K z‖ₑ * ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) := by
    intro a b
    rw [hdiff]
    calc ‖∫ z, K z * (f (a - z) - f (b - z))‖ₑ ^ (3 : ℝ)
        ≤ (∫⁻ z, ‖K z‖ₑ * ‖f (a - z) - f (b - z)‖ₑ) ^ (3 : ℝ) := by
          refine ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans_eq ?_)
            (by norm_num)
          exact lintegral_congr fun z => enorm_mul _ _
      _ ≤ _ := lintegral_mul_rpow_three_le_weighted _ hK.eNorm.aemeasurable
          ((hf.comp (measurable_const.sub measurable_id)).sub
            (hf.comp (measurable_const.sub measurable_id))).eNorm.aemeasurable
  set N := ∫⁻ z, ‖K z‖ₑ
  have hm : Measurable fun q : (𝔼 × 𝔼) × 𝔼 => ‖K q.2‖ₑ *
      ‖f (q.1.1 - q.2) - f (q.1.2 - q.2)‖ₑ ^ (3 : ℝ) / ‖q.1.1 - q.1.2‖ₑ ^ p :=
    measurable_convIntegrand hK hf p measurable_snd (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)
  unfold slobD
  calc ∫⁻ a, ∫⁻ b, ‖convK K f a - convK K f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p
      ≤ ∫⁻ a, ∫⁻ b, N ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ *
          ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p := by
        refine lintegral_mono fun a => lintegral_mono fun b => ?_
        have hzb : Measurable fun z => ‖K z‖ₑ * ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) :=
          hK.eNorm.mul (((hf.comp (measurable_const.sub measurable_id)).sub
            (hf.comp (measurable_const.sub measurable_id))).eNorm.pow_const _)
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ hzb, ← mul_assoc]
        exact mul_le_mul' (hpt a b) le_rfl
    _ = N ^ (2 : ℝ) * ∫⁻ z, ∫⁻ a, ∫⁻ b, ‖K z‖ₑ *
          ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p := by
        have hΦ : Measurable fun q : 𝔼 × 𝔼 => ∫⁻ z, ‖K z‖ₑ *
            ‖f (q.1 - z) - f (q.2 - z)‖ₑ ^ (3 : ℝ) / ‖q.1 - q.2‖ₑ ^ p :=
          hm.lintegral_prod_right'
        have hΦa : Measurable fun a : 𝔼 => ∫⁻ b, ∫⁻ z, ‖K z‖ₑ *
            ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p :=
          hΦ.lintegral_prod_right'
        have hbz : ∀ a : 𝔼, Measurable fun q : 𝔼 × 𝔼 => ‖K q.2‖ₑ *
            ‖f (a - q.2) - f (q.1 - q.2)‖ₑ ^ (3 : ℝ) / ‖a - q.1‖ₑ ^ p := fun a =>
          measurable_convIntegrand hK hf p measurable_snd measurable_const measurable_fst
        have haz : Measurable fun q : 𝔼 × 𝔼 => ∫⁻ b, ‖K q.2‖ₑ *
            ‖f (q.1 - q.2) - f (b - q.2)‖ₑ ^ (3 : ℝ) / ‖q.1 - b‖ₑ ^ p := by
          have h : Measurable fun r : (𝔼 × 𝔼) × 𝔼 => ‖K r.1.2‖ₑ *
              ‖f (r.1.1 - r.1.2) - f (r.2 - r.1.2)‖ₑ ^ (3 : ℝ) / ‖r.1.1 - r.2‖ₑ ^ p :=
            measurable_convIntegrand hK hf p (measurable_snd.comp measurable_fst)
              (measurable_fst.comp measurable_fst) measurable_snd
          exact h.lintegral_prod_right'
        calc ∫⁻ a, ∫⁻ b, N ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ *
              ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p
            = ∫⁻ a, N ^ (2 : ℝ) * ∫⁻ b, ∫⁻ z, ‖K z‖ₑ *
              ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p :=
              lintegral_congr fun a => lintegral_const_mul _
                (measurable_convIntegrand hK hf p measurable_snd measurable_const
                  measurable_fst).lintegral_prod_right'
          _ = N ^ (2 : ℝ) * ∫⁻ a, ∫⁻ b, ∫⁻ z, ‖K z‖ₑ *
              ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p := lintegral_const_mul _ hΦa
          _ = N ^ (2 : ℝ) * ∫⁻ a, ∫⁻ z, ∫⁻ b, ‖K z‖ₑ *
              ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p := by
              congr 1
              exact lintegral_congr fun a => lintegral_lintegral_swap (hbz a).aemeasurable
          _ = _ := by
              congr 1
              exact lintegral_lintegral_swap haz.aemeasurable
    _ = N ^ (2 : ℝ) * (N * ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) := by
        congr 1
        set D := ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p
        have ht : ∀ z, ∫⁻ a, ∫⁻ b, ‖K z‖ₑ * ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) /
            ‖a - b‖ₑ ^ p = ‖K z‖ₑ * D := by
          intro z
          have e : ∀ a b, ‖K z‖ₑ * ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p =
              ‖K z‖ₑ * (‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖(a - z) - (b - z)‖ₑ ^ p) := by
            intro a b; rw [sub_sub_sub_cancel_right, mul_div_assoc]
          simp_rw [e]
          rw [lintegral_congr fun a => lintegral_const_mul' _ _ eNorm_ne_top,
            lintegral_const_mul' _ _ eNorm_ne_top]
          congr 1
          calc ∫⁻ a, ∫⁻ b, ‖f (a - z) - f (b - z)‖ₑ ^ (3 : ℝ) / ‖(a - z) - (b - z)‖ₑ ^ p
              = ∫⁻ a, ∫⁻ b, ‖f (a - z) - f b‖ₑ ^ (3 : ℝ) / ‖(a - z) - b‖ₑ ^ p :=
                lintegral_congr fun a => lintegral_sub_right_eq_self
                  (fun b => ‖f (a - z) - f b‖ₑ ^ (3 : ℝ) / ‖(a - z) - b‖ₑ ^ p) z
            _ = D := lintegral_sub_right_eq_self
                  (fun a => ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) z
        simp_rw [ht]
        exact lintegral_mul_const _ hK.eNorm
    _ = _ := by
        have h3 : N ^ (3 : ℝ) = N ^ (2 : ℝ) * N := by
          rw [show (3 : ℝ) = 2 + 1 by norm_num,
            ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
        rw [h3, mul_assoc]

/-! ### Multiplication by a bounded Lipschitz cutoff `χ` (MS3c-3) -/

/-- Dominating kernel for the difference quotient of a bounded Lipschitz cutoff. -/
def cutKer (M L σ : ℝ) (h : 𝔼) : ℝ≥0∞ :=
  (ball (0 : 𝔼) 1).indicator (fun h => ENNReal.ofReal (L ^ 3 * ‖h‖ ^ (-(3 * σ)))) h +
    ENNReal.ofReal ((2 * M) ^ 3 * 2 ^ (3 + 3 * σ) * (1 + ‖h‖) ^ (-(3 + 3 * σ)))

theorem real_cut_le {M L σ d t : ℝ} (hσ0 : 0 < σ) (hM : 0 ≤ M) (ht : 0 < t)
    (hd0 : 0 ≤ d) (hdM : d ≤ 2 * M) (hdL : d ≤ L * t) :
    d ^ 3 / t ^ (3 + 3 * σ) ≤ (if t < 1 then L ^ 3 * t ^ (-(3 * σ)) else 0) +
      (2 * M) ^ 3 * 2 ^ (3 + 3 * σ) * (1 + t) ^ (-(3 + 3 * σ)) := by
  have hp : 0 < t ^ (3 + 3 * σ) := Real.rpow_pos_of_pos ht _
  have hfar : 0 ≤ (2 * M) ^ 3 * 2 ^ (3 + 3 * σ) * (1 + t) ^ (-(3 + 3 * σ)) := by positivity
  split_ifs with h1
  · have e : t ^ (3 + 3 * σ) = t ^ 3 * t ^ (3 * σ) := by
      rw [Real.rpow_add ht]; norm_cast
    have hn : 0 < t ^ (3 * σ) := Real.rpow_pos_of_pos ht _
    calc d ^ 3 / t ^ (3 + 3 * σ) ≤ (L * t) ^ 3 / t ^ (3 + 3 * σ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hd0 hdL 3) hp.le
      _ = L ^ 3 * t ^ (-(3 * σ)) := by
          rw [e, Real.rpow_neg ht.le]; field_simp
      _ ≤ _ := le_add_of_nonneg_right hfar
  · push Not at h1
    have h2 : (1 + t) ^ (3 + 3 * σ) ≤ 2 ^ (3 + 3 * σ) * t ^ (3 + 3 * σ) := by
      rw [← Real.mul_rpow (by norm_num) ht.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hq : 0 < (1 + t) ^ (3 + 3 * σ) := Real.rpow_pos_of_pos (by linarith) _
    rw [zero_add, Real.rpow_neg (by linarith)]
    calc d ^ 3 / t ^ (3 + 3 * σ) ≤ (2 * M) ^ 3 / t ^ (3 + 3 * σ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hd0 hdM 3) hp.le
      _ ≤ (2 * M) ^ 3 * 2 ^ (3 + 3 * σ) * ((1 + t) ^ (3 + 3 * σ))⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv, le_div_iff₀ hq]
          calc (t ^ (3 + 3 * σ))⁻¹ * (1 + t) ^ (3 + 3 * σ) ≤ (t ^ (3 + 3 * σ))⁻¹ *
              (2 ^ (3 + 3 * σ) * t ^ (3 + 3 * σ)) := by
                exact mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 ^ (3 + 3 * σ) := by field_simp

theorem enorm_rpow_div_le_cutKer {χ : 𝔼 → ℂ} {M L σ : ℝ} (hσ0 : 0 < σ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hχM : ∀ a, ‖χ a‖ ≤ M) (hχL : ∀ a b, ‖χ a - χ b‖ ≤ L * ‖a - b‖) (a b : 𝔼) :
    ‖χ a - χ b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) ≤ cutKer M L σ (a - b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have ht : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hd0 : 0 ≤ ‖χ a - χ b‖ := norm_nonneg _
  have hdM : ‖χ a - χ b‖ ≤ 2 * M := by
    calc ‖χ a - χ b‖ ≤ ‖χ a‖ + ‖χ b‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hχM a, hχM b]
  have key := real_cut_le hσ0 hM ht hd0 hdM (hχL a b)
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hd0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg ht.le (by positivity),
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht _)]
  have e3 : ‖χ a - χ b‖ ^ (3 : ℝ) = ‖χ a - χ b‖ ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
  rw [e3]
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity), cutKer]
  refine add_le_add ?_ le_rfl
  split_ifs with h1
  · rw [indicator_of_mem (mem_ball_zero_iff.2 h1)]
  · simp

theorem lintegral_cutKer_ne_top {M L σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∫⁻ h, cutKer M L σ h ≠ ⊤ := by
  have hdim : Module.finrank ℝ 𝔼 = 3 := finrank_euclideanSpace_fin
  unfold cutKer
  rw [lintegral_add_left ((Measurable.indicator (by fun_prop) measurableSet_ball))]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [lintegral_indicator measurableSet_ball]
    have hi : IntegrableOn (fun h : 𝔼 => L ^ 3 * ‖h‖ ^ (-(3 * σ))) (ball 0 1) := by
      refine integrableOn_ball_of_norm_le_rpow (C := |L ^ 3|) (α := 3 * σ) (by rw [hdim]; norm_num)
        (by rw [hdim]; push_cast; linarith) (Filter.Eventually.of_forall fun h => ?_)
        (measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hi.lintegral_lt_top).ne
  · have hfin := finite_integral_one_add_norm (μ := (volume : Measure 𝔼)) (r := 3 + 3 * σ)
      (by rw [hdim]; push_cast; linarith)
    have e : ∀ h : 𝔼, ENNReal.ofReal ((2 * M) ^ 3 * 2 ^ (3 + 3 * σ) * (1 + ‖h‖) ^ (-(3 + 3 * σ))) ≤
        ENNReal.ofReal (|(2 * M) ^ 3| * 2 ^ (3 + 3 * σ)) *
          ENNReal.ofReal ((1 + ‖h‖) ^ (-(3 + 3 * σ))) := fun h => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono e)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne

theorem measurable_cutKer (M L σ : ℝ) : Measurable (cutKer M L σ) := by
  unfold cutKer
  refine Measurable.add (Measurable.indicator ?_ measurableSet_ball) ?_
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_norm.pow_const _))
  · exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_const.add measurable_norm).pow_const _))

theorem measurable_slobIntegrand {β : Type*} [MeasurableSpace β] {f : 𝔼 → ℂ} (hf : Measurable f)
    (p : ℝ) {u v : β → 𝔼} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun q => ‖f (u q) - f (v q)‖ₑ ^ (3 : ℝ) / ‖u q - v q‖ₑ ^ p :=
  (((hf.comp hu).sub (hf.comp hv)).eNorm.pow_const _).div ((hu.sub hv).eNorm.pow_const _)

theorem enorm_mul_sub_rpow_le {χ f : 𝔼 → ℂ} {M : ℝ} (hχM : ∀ a, ‖χ a‖ ≤ M) (a b : 𝔼) :
    ‖χ a * f a - χ b * f b‖ₑ ^ (3 : ℝ) ≤
      4 * (ENNReal.ofReal (M ^ 3) * ‖f a - f b‖ₑ ^ (3 : ℝ) +
        ‖f b‖ₑ ^ (3 : ℝ) * ‖χ a - χ b‖ₑ ^ (3 : ℝ)) := by
  have e : χ a * f a - χ b * f b = χ a * (f a - f b) + (χ a - χ b) * f b := by ring
  have h1 : ‖χ a * f a - χ b * f b‖ₑ ≤ ‖χ a‖ₑ * ‖f a - f b‖ₑ + ‖χ a - χ b‖ₑ * ‖f b‖ₑ := by
    rw [e, ← enorm_mul, ← enorm_mul]; exact eNorm_add_le _ _
  have hM : ‖χ a‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal (M ^ 3) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ‖χ a‖ ^ (3 : ℝ) = ‖χ a‖ ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
    rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) (hχM a) 3
  calc ‖χ a * f a - χ b * f b‖ₑ ^ (3 : ℝ)
      ≤ (‖χ a‖ₑ * ‖f a - f b‖ₑ + ‖χ a - χ b‖ₑ * ‖f b‖ₑ) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ ≤ 2 ^ ((3 : ℝ) - 1) * ((‖χ a‖ₑ * ‖f a - f b‖ₑ) ^ (3 : ℝ) +
          (‖χ a - χ b‖ₑ * ‖f b‖ₑ) ^ (3 : ℝ)) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
    _ ≤ _ := by
        have h4 : (2 : ℝ≥0∞) ^ ((3 : ℝ) - 1) = 4 := by
          rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
        rw [h4, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm (‖χ a - χ b‖ₑ ^ (3 : ℝ))]
        exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' hM le_rfl) le_rfl)

/-- **MS3c-3: a bounded Lipschitz cutoff acts on the Slobodeckij integral.** -/
theorem slobD_mul_le {χ f : 𝔼 → ℂ} (hχ : Measurable χ) (hf : Measurable f) {M L σ : ℝ}
    (hσ0 : 0 < σ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hχM : ∀ a, ‖χ a‖ ≤ M)
    (hχL : ∀ a b, ‖χ a - χ b‖ ≤ L * ‖a - b‖) :
    slobD σ (fun a => χ a * f a) ≤
      4 * (ENNReal.ofReal (M ^ 3) * slobD σ f +
        (∫⁻ h, cutKer M L σ h) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) := by
  set p := 3 + 3 * σ
  set c3 := ENNReal.ofReal (M ^ 3)
  have hA : Measurable fun q : 𝔼 × 𝔼 => c3 * (‖f q.1 - f q.2‖ₑ ^ (3 : ℝ) / ‖q.1 - q.2‖ₑ ^ p) :=
    measurable_const.mul (measurable_slobIntegrand hf p measurable_fst measurable_snd)
  have hB : Measurable fun q : 𝔼 × 𝔼 => ‖f q.2‖ₑ ^ (3 : ℝ) * cutKer M L σ (q.1 - q.2) :=
    ((hf.comp measurable_snd).eNorm.pow_const _).mul
      ((measurable_cutKer M L σ).comp (measurable_fst.sub measurable_snd))
  have hpt : ∀ a b, ‖χ a * f a - χ b * f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p ≤
      4 * (c3 * (‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) +
        ‖f b‖ₑ ^ (3 : ℝ) * cutKer M L σ (a - b)) := by
    intro a b
    calc _ ≤ 4 * (c3 * ‖f a - f b‖ₑ ^ (3 : ℝ) + ‖f b‖ₑ ^ (3 : ℝ) * ‖χ a - χ b‖ₑ ^ (3 : ℝ)) /
          ‖a - b‖ₑ ^ p := ENNReal.div_le_div_right (enorm_mul_sub_rpow_le hχM a b) _
      _ = 4 * (c3 * (‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) +
          ‖f b‖ₑ ^ (3 : ℝ) * (‖χ a - χ b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p)) := by
          rw [mul_div_assoc, ENNReal.add_div, mul_div_assoc, mul_div_assoc]
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
          (enorm_rpow_div_le_cutKer hσ0 hM hL hχM hχL a b)))
  unfold slobD
  calc ∫⁻ a, ∫⁻ b, ‖χ a * f a - χ b * f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p
      ≤ ∫⁻ a, ∫⁻ b, 4 * (c3 * (‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) +
          ‖f b‖ₑ ^ (3 : ℝ) * cutKer M L σ (a - b)) :=
        lintegral_mono fun a => lintegral_mono fun b => hpt a b
    _ = 4 * (c3 * (∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) +
          ∫⁻ a, ∫⁻ b, ‖f b‖ₑ ^ (3 : ℝ) * cutKer M L σ (a - b)) := by
        have hAa : ∀ a, Measurable fun b : 𝔼 => c3 * (‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ p) :=
          fun a => hA.comp (measurable_const.prodMk measurable_id)
        have hBa : ∀ a, Measurable fun b : 𝔼 => ‖f b‖ₑ ^ (3 : ℝ) * cutKer M L σ (a - b) :=
          fun a => hB.comp (measurable_const.prodMk measurable_id)
        simp_rw [lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)]
        congr 1
        simp_rw [lintegral_add_left (hAa _)]
        rw [lintegral_add_left hA.lintegral_prod_right']
        congr 1
        rw [← lintegral_const_mul _
          (measurable_slobIntegrand hf p measurable_fst measurable_snd).lintegral_prod_right']
        exact lintegral_congr fun a => lintegral_const_mul _
          (measurable_slobIntegrand hf p measurable_const measurable_id)
    _ = _ := by
        congr 2
        rw [lintegral_lintegral_swap hB.aemeasurable]
        rw [mul_comm, ← lintegral_mul_const _ ((hf.eNorm.pow_const _))]
        refine lintegral_congr fun b => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
        congr 1
        exact lintegral_sub_right_eq_self (cutKer M L σ) b

/-- `L³` bound for multiplication by a bounded cutoff. -/
theorem lintegral_mul_rpow_le {χ f : 𝔼 → ℂ} {M : ℝ} (hχM : ∀ a, ‖χ a‖ ≤ M) :
    ∫⁻ a, ‖χ a * f a‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal (M ^ 3) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine mul_le_mul' ?_ le_rfl
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ‖χ a‖ ^ (3 : ℝ) = ‖χ a‖ ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
  rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) (hχM a) 3

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
