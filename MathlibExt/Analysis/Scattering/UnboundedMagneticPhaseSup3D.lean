/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSliceSobolev3D

/-!
# Phase sup bound by the `W^{σ,3}` norm, uniform in the frame (MS3c-1)

Lemma U1(ii) core (Theorem A, `A` real): combining MS3a (`enorm_integral_inv_mul_le`, planar
Cauchy transform ≤ `L³` slice norm) with MS3b (`lintegral_plane_rpow_three_le`, slice `L³` ≤
`W^{σ,3}` for `σ > 1/3`): for continuous `g` vanishing off a ball,

  `‖∫ w, w⁻¹ g(x - P w)‖ₑ ≤ C (‖g‖₃³ + [g]³_{σ,3})^{1/3}`

uniformly in the plane `P` and the point `x`. Also: the `L³` norm and the Slobodeckij double
integral are invariant under every linear isometry of `ℝ³` (rotation invariance of `W^{σ,3}`).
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

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
