/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
public import MathlibExt.Analysis.Scattering.HabermanSectorFourier3D

/-!
# Unbounded magnetic stability: piece `III` of Haberman's Lemma aq, on every frame

Haberman, arXiv 1512.01580, Lemma aq, piece `III` (`magnetic-paper.tex` l.766-773): the pairs
`μ_j < A(λ_k, τ)` with amplitude `b_{[λ, N]}`. Each term is `∫ q_λ b_{[λ,N]} conj(Q_μ v)`,
bounded by Hölder `(3, 2, 6)`: `‖q_λ‖₃ ≲ λ^{1-t} M`, `‖b_{[λ,N]}‖₂ ≤ λ⁻¹ ‖∇b‖₂` (Plancherel), and
the shell Strichartz bound `‖Q_μ v‖₆ ≲ (μ/τ)^{5/24} X^{1/2}`; the bottom shell `Q_{≤μ_J} v` by
the volume bound `‖·‖₆ ≤ vol^{1/3} ‖·‖₂`. Rate `τ^{-ε}`, `0 < ε < t`, `ε ≤ 1/4`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D (eLpNorm_fourierInv_six_le)
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)
open Real Filter Topology LineDeriv

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Hölder `(3, 2, 6)` and the band of `b` as one Fourier multiplier -/

theorem tri_le' {f β w : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hβ : AEStronglyMeasurable β volume) (hw : AEStronglyMeasurable w volume) :
    ‖tri f β w‖ₑ ≤ eLpNorm f 3 volume * (eLpNorm β 2 volume * eLpNorm w 6 volume) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hwc : AEStronglyMeasurable (fun x => conj (w x)) volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hw
  calc ∫⁻ x, ‖f x * β x * conj (w x)‖ₑ = ∫⁻ x, ‖f x‖ₑ * (‖conj (w x)‖ₑ * ‖β x‖ₑ) := by
        congr 1; funext x; rw [eNorm_mul, eNorm_mul, mul_assoc, mul_comm (‖β x‖ₑ)]
    _ ≤ eLpNorm f 3 volume * (eLpNorm (fun x => conj (w x)) 6 volume * eLpNorm β 2 volume) :=
        lintegral_mul_mul_le hf hwc hβ
    _ = _ := by rw [eLpNorm_conj, mul_comm (eLpNorm w 6 volume)]

theorem fourierInv_sub_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f - g) = 𝓕⁻ f - 𝓕⁻ g := by
  have hn : 𝓕⁻ (-g) = -𝓕⁻ g := by
    funext x; simp [Real.fourierInv_eq, integral_neg]
  rw [sub_eq_add_neg, fourierInv_add_of_integrable hf hg.neg, hn, ← sub_eq_add_neg]

/-- The Fourier side of `b_{[c₁, c₂]}`. -/
def bandG (c1 c2 : ℝ) (b : R3 → ℂ) : R3 → ℂ :=
  (fun ξ => lpBump (c2⁻¹ • ξ) * 𝓕 b ξ) - (fun ξ => lpBump (c1⁻¹ • ξ) * 𝓕 b ξ)

theorem integrable_bandG {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ}
    (hb : Integrable b) : Integrable (bandG c1 c2 b) :=
  (integrable_piece h2 lpBump hb).sub (integrable_piece h1 lpBump hb)

theorem moment_bandG {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ}
    (hb : Integrable b) : Integrable (fun ξ => ‖ξ‖ * ‖bandG c1 c2 b ξ‖) := by
  refine ((moment_piece h2 lpBump hb).add (moment_piece h1 lpBump hb)).mono'
    (continuous_norm.aestronglyMeasurable.mul (integrable_bandG h1 h2 hb).aestronglyMeasurable.norm)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), bandG, Pi.sub_apply, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

theorem bBand_eq {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ} (hb : Integrable b) :
    bBand c1 c2 b = 𝓕⁻ (bandG c1 c2 b) := by
  rw [bandG, fourierInv_sub_of_integrable (integrable_piece h2 lpBump hb)
    (integrable_piece h1 lpBump hb)]
  rfl

theorem bBand_db_eq {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ} (hb : Integrable b)
    (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b)) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (i : Fin 3) :
    bBand c1 c2 (db i) = 𝓕⁻ (dMul (habE i) (bandG c1 c2 b)) := by
  rw [bBand_eq h1 h2 (integrable_db hb' hdb i)]
  congr 1; funext ξ
  simp only [bandG, Pi.sub_apply, dMul, fourier_db hb hbd hb' hdb i ξ]
  ring

/-- IBP for a term whose amplitude is `𝓕⁻ G` with `G`, `|ξ| G` integrable. -/
theorem aqW_ibp_gen {cq : ℝ} (hcq : 0 < cq) (mq : 𝓢(R3, ℂ)) (f0 : R3 → ℂ)
    {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) {G : R3 → ℂ} (hG : Integrable G)
    (hvG : Integrable (fun ξ => ‖ξ‖ * ‖G ξ‖)) {S : Set R3} (hS : MeasurableSet S)
    (v : 𝓢(R3, ℂ)) :
    aqW f0 (fun i => mcut mq cq (g i)) (𝓕⁻ G) (fun i => 𝓕⁻ (dMul (habE i) G)) (vCut S v)
      (vCutD S v) =
      tri f0 (𝓕⁻ G) (vCut S v) + ∑ i, tri (mcutD mq cq (g i) i) (𝓕⁻ G) (vCut S v) :=
  aqW_ibp (fun i => integrable_mcut hcq mq (hg i))
    (fun i => integrable_fourierInv_dMul_piece _ hcq mq (hg i)) (memLp_top_fourierInv hG)
    (fun i => memLp_top_fourierInv (integrable_dMul _ hvG hG.aestronglyMeasurable))
    (fun i ξ => fourier_deriv_mul (integrable_piece hcq mq (hg i)) (moment_piece hcq mq (hg i))
      hG hvG (integrable_mcut hcq mq (hg i))
      (fun e => integrable_fourierInv_dMul_piece e hcq mq (hg i)) (habE i) ξ) hS v

/-- The `(k, j)` term with amplitude `b_{[c₁, c₂]}` after moving the derivative onto `q`. -/
theorem aqKJ_band_eq {τ c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) (F : HabFrame) (J : ℕ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ))
    (k j : ℕ) :
    aqKJ τ F J g0 g (bBand c1 c2 b) (fun i => bBand c1 c2 (db i)) v k j =
      tri (qLad k g0) (bBand c1 c2 b) (vCut (modSet τ F J j) v) + ∑ i,
        tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) (bBand c1 c2 b) (vCut (modSet τ F J j) v) := by
  have hS : MeasurableSet (modSet τ F J j) := measurableSet_modSet τ F J j
  have e : aqKJ τ F J g0 g (bBand c1 c2 b) (fun i => bBand c1 c2 (db i)) v k j =
      aqW (qLad k g0) (fun i => mcut (qm k) ((2 : ℝ) ^ k) (g i)) (𝓕⁻ (bandG c1 c2 b))
        (fun i => 𝓕⁻ (dMul (habE i) (bandG c1 c2 b))) (vCut (modSet τ F J j) v)
        (vCutD (modSet τ F J j) v) := by
    rw [bBand_eq h1 h2 hb]
    simp only [aqKJ, aqP_eq, qLad_eq_mcut]
    congr 1
    funext i
    rw [bBand_db_eq h1 h2 hb hbd hb' hdb i]
  rw [e, aqW_ibp_gen (by positivity) (qm k) _ hg (integrable_bandG h1 h2 hb)
    (moment_bandG h1 h2 hb) hS v, ← bBand_eq h1 h2 hb, qLad_eq_mcut]

/-! ### `‖b_{[c₁, c₂]}‖₂ ≤ c₁⁻¹ ‖∇b‖₂` (Plancherel) -/

theorem inner_habE (ξ : R3) (i : Fin 3) : inner ℝ ξ (habE i) = ξ i := by
  simp [habE, EuclideanSpace.inner_single_right]

theorem norm_bandG_sq_le {c1 c2 : ℝ} (h1 : 0 < c1) (hc : c1 ≤ c2) {b : R3 → ℂ} (hb : Integrable b)
    (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b)) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (ξ : R3) :
    ‖bandG c1 c2 b ξ‖ ^ 2 ≤ (2 * π * c1)⁻¹ ^ 2 * ∑ i, ‖𝓕 (db i) ξ‖ ^ 2 := by
  have h2 : 0 < c2 := h1.trans_le hc
  have hH : ∀ i, ‖𝓕 (db i) ξ‖ ^ 2 = (2 * π) ^ 2 * ξ i ^ 2 * ‖𝓕 b ξ‖ ^ 2 := by
    intro i
    rw [fourier_db hb hbd hb' hdb i ξ, dMul, inner_habE, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg pi_pos.le]
  have hsum : ∑ i, ‖𝓕 (db i) ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 b ξ‖ ^ 2 := by
    simp only [hH, norm_sq_eq_sum ξ, Finset.mul_sum, Finset.sum_mul]
  rw [hsum]
  by_cases hξ : ‖ξ‖ ≤ c1
  · have e1 : lpBump (c1⁻¹ • ξ) = 1 := by
      rw [lpBump_apply]; refine bumpF_eq_one ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h1).le, inv_mul_le_iff₀ h1, mul_one]; exact hξ
    have e2 : lpBump (c2⁻¹ • ξ) = 1 := by
      rw [lpBump_apply]; refine bumpF_eq_one ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h2).le, inv_mul_le_iff₀ h2, mul_one]
      exact hξ.trans hc
    simp only [bandG, Pi.sub_apply, e1, e2, sub_self, norm_zero]
    have := pi_pos
    rw [zero_pow two_ne_zero]; positivity
  · push Not at hξ
    have hG : ‖bandG c1 c2 b ξ‖ ≤ ‖𝓕 b ξ‖ := by
      simp only [bandG, Pi.sub_apply, ← sub_mul, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [lpBump_apply, lpBump_apply, bumpF, bumpF, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [lpBumpR.nonneg (x := c2⁻¹ • ξ), lpBumpR.le_one (x := c2⁻¹ • ξ),
        lpBumpR.nonneg (x := c1⁻¹ • ξ), lpBumpR.le_one (x := c1⁻¹ • ξ)]
    calc ‖bandG c1 c2 b ξ‖ ^ 2 ≤ ‖𝓕 b ξ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
      _ = (2 * π * c1)⁻¹ ^ 2 * ((2 * π) ^ 2 * c1 ^ 2 * ‖𝓕 b ξ‖ ^ 2) := by
          field_simp
      _ ≤ (2 * π * c1)⁻¹ ^ 2 * ((2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 b ξ‖ ^ 2) := by
          gcongr

theorem eLpNorm_bBand_two_le {c1 c2 : ℝ} (h1 : 0 < c1) (hc : c1 ≤ c2) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    (hb2 : MemLp (fderiv ℝ b) 2 volume) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) :
    eLpNorm (bBand c1 c2 b) 2 volume ≤ ENNReal.ofReal c1⁻¹ * eLpNorm (fderiv ℝ b) 2 volume := by
  have h2 : 0 < c2 := h1.trans_le hc
  set G := bandG c1 c2 b
  set c : ℝ := (2 * π * c1)⁻¹ ^ 2
  set D := eLpNorm (fderiv ℝ b) 2 volume
  have hpt : ∀ i x, ‖db i x‖ ≤ ‖fderiv ℝ b x‖ := fun i x => by
    rw [hdb i]
    exact ((fderiv ℝ b x).le_opNorm _).trans (by rw [norm_habE, mul_one])
  have hdb2 : ∀ i, MemLp (db i) 2 volume := fun i =>
    hb2.of_le (integrable_db hb' hdb i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hpt i x)
  have hdbD : ∀ i, eLpNorm (𝓕 (db i)) 2 volume ≤ D := fun i => by
    rw [eLpNorm_fourier_two_eq (integrable_db hb' hdb i) (hdb2 i)]
    exact eLpNorm_mono (integrable_db hb' hdb i).aestronglyMeasurable fun x => hpt i x
  have hHm : ∀ i, AEStronglyMeasurable (𝓕 (db i)) volume := fun i =>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (integrable_db hb' hdb i)).aestronglyMeasurable
  have hGm : AEStronglyMeasurable G volume := (integrable_bandG h1 h2 hb).aestronglyMeasurable
  have hsq : eLpNorm G 2 volume ^ 2 ≤ ENNReal.ofReal c * ∑ i, eLpNorm (𝓕 (db i)) 2 volume ^ 2 := by
    rw [eLpNorm_two_pow hGm]
    simp only [eLpNorm_two_pow (hHm _)]
    rw [← lintegral_finsetSum' _ (fun i _ => ((hHm i).aemeasurable.eNorm.pow_const 2)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    have h := norm_bandG_sq_le h1 hc hb hbd hb' hdb ξ
    calc ‖G ξ‖ₑ ^ 2 = ENNReal.ofReal (‖G ξ‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ ≤ ENNReal.ofReal (c * ∑ i, ‖𝓕 (db i) ξ‖ ^ 2) := ENNReal.ofReal_le_ofReal h
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hc3 : ENNReal.ofReal c * 3 ≤ ENNReal.ofReal (c1⁻¹ ^ 2) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hπ : 3 < π := pi_gt_three
    simp only [c]
    rw [mul_inv, mul_pow]
    have : (2 * π)⁻¹ ^ 2 * 3 ≤ 1 := by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; nlinarith
    nlinarith [sq_nonneg c1⁻¹]
  have hsq' : eLpNorm (bBand c1 c2 b) 2 volume ^ 2 ≤ ENNReal.ofReal (c1⁻¹ ^ 2) * D ^ 2 := by
    have hGfin : eLpNorm G 2 volume < ⊤ := by
      have : eLpNorm G 2 volume ^ 2 < ⊤ := hsq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.sum_lt_top.2 fun i _ => ENNReal.pow_lt_top
          ((hdbD i).trans_lt hb2.eLpNorm_lt_top)))
      by_contra hT
      rw [not_lt, top_le_iff] at hT
      rw [hT, ENNReal.top_pow two_ne_zero] at this
      exact lt_irrefl _ this
    rw [bBand_eq h1 h2 hb, eLpNorm_fourierInv_two_eq (integrable_bandG h1 h2 hb) hGfin]
    refine hsq.trans ?_
    calc ENNReal.ofReal c * ∑ i, eLpNorm (𝓕 (db i)) 2 volume ^ 2
        ≤ ENNReal.ofReal c * ∑ _i : Fin 3, D ^ 2 := by gcongr with i; exact hdbD i
      _ = ENNReal.ofReal c * 3 * D ^ 2 := by simp [Finset.sum_const]; ring
      _ ≤ _ := by gcongr
  refine (rpow_half_le_of_sq_le hsq').trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-! ### `L⁶` bounds for the modulation cuts of `v` -/

theorem eLpNorm_vCut_shell_six_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hj : j < J)
    (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (modSet τ F J j) v) 6 volume ≤
      ENNReal.ofReal ((16 * (habLev τ j / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have hl : 0 < habLev τ j := by unfold habLev; positivity
  have h8 : 8 * habLev τ j ≤ τ := by
    unfold habLev
    rw [show 8 * (τ / (8 * 2 ^ j)) = τ / 2 ^ j by field_simp]
    exact div_le_self hτ.le (one_le_pow₀ (by norm_num))
  have e : vCut (modSet τ F J j) v = habQ τ F (habLev τ j) v := by
    simp only [modSet, if_pos hj]; rfl
  rw [e]
  refine (eLpNorm_habQ_six_le hτ hl h8 F v).trans ?_
  gcongr
  exact (ENNReal.le_tsum j).trans (tsum_habQX_le hτ F v)

/-- The bottom shell: `‖Q_{≤μ_J} v‖₆ ≤ vol^{1/3} ‖Q_{≤μ_J} v‖₂ ≤ (77 a δ²)^{1/3} τ^{-1/2} X^{1/2}`,
`a = τ/(2π)`, `δ = μ_J/(2π)`. -/
theorem eLpNorm_vCut_tail_six_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (J : ℕ) (v : 𝓢(R3, ℂ)) :
    eLpNorm (vCut (modSet τ F J J) v) 6 volume ≤
      ENNReal.ofReal ((77 * (τ / (2 * π)) * (habLev τ J / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) *
        τ⁻¹ ^ (1 / 2 : ℝ)) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set l := habLev τ J
  have hl : 0 < l := by simp only [l, habLev]; positivity
  have h8 : 8 * l ≤ τ := by
    simp only [l, habLev]
    rw [show 8 * (τ / (8 * 2 ^ J)) = τ / 2 ^ J by field_simp]
    exact div_le_self hτ.le (one_le_pow₀ (by norm_num))
  set a := τ / (2 * π)
  set δ := l / (2 * π)
  have hδ : 0 < δ := by positivity
  have haδ : 8 * δ ≤ a := by
    simp only [δ, a]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h8 h2π.le
  set T := habTail τ F J
  have hT : MeasurableSet T := measurableSet_habTail τ F J
  have eT : modSet τ F J J = T := by simp [modSet, T]
  set H : 𝓢(R3, ℂ) := 𝓕 v
  set g := T.indicator ⇑H
  set S := {ξ : R3 | ξ - a • F.e2 ∈ habCyl0 F.e1 a δ}
  have hS : MeasurableSet S :=
    (measurableSet_habCyl0 _ _ _).preimage (by fun_prop : Measurable fun ξ : R3 => ξ - a • F.e2)
  have hgS : ∀ ξ, ξ ∉ S → g ξ = 0 := by
    intro ξ hξ
    by_contra h0
    apply hξ
    have hmem : ξ ∈ T := by
      by_contra hn; exact h0 (indicator_of_notMem hn _)
    have hm := sub_mem_habCyl0_of_habMod_le h8 hl F hmem
    rw [freq_sub_smul] at hm
    exact mem_habCyl0_of_smul h2π hm
  have hg1 : Integrable g := H.integrable.indicator hT
  have hg2 : MemLp g 2 volume := (H.memLp 2).indicator hT.nullMeasurableSet
  have hvS : volume S ≤ ENNReal.ofReal (77 * a * δ ^ 2) := by
    have : S = (fun ξ : R3 => ξ + -(a • F.e2)) ⁻¹' habCyl0 F.e1 a δ := by
      ext ξ; simp [S, sub_eq_add_neg]
    rw [this, measure_preimage_add_right, ← lintegral_indicator_one (measurableSet_habCyl0 _ _ _)]
    exact volume_habCyl0_le F.norm_e1 hδ haδ
  have h2 : eLpNorm g 2 volume ≤ ENNReal.ofReal (τ⁻¹) ^ (1 / 2 : ℝ) *
      habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
    refine rpow_half_le_of_sq_le ?_
    rw [eLpNorm_two_pow hg1.aestronglyMeasurable, habX, habXHat, two_mul_half,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    have hgξ : ‖g ξ‖ₑ ≤ ‖H ξ‖ₑ := by
      simp only [g]; by_cases h : ξ ∈ T
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]; simp
    have h1le : 1 ≤ ENNReal.ofReal τ⁻¹ * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
      rw [ENNReal.rpow_one, ← ENNReal.ofReal_one]
      calc ENNReal.ofReal 1 = ENNReal.ofReal τ⁻¹ * ENNReal.ofReal τ := by
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hτ.ne']
        _ ≤ _ := mul_le_mul' le_rfl le_add_self
    calc ‖g ξ‖ₑ ^ 2 ≤ 1 * ‖H ξ‖ₑ ^ 2 := by rw [one_mul]; gcongr
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl
  rw [eT]
  calc eLpNorm (vCut T v) 6 volume ≤ volume S ^ (1 / 3 : ℝ) * eLpNorm (𝓕⁻ g) 2 volume :=
        eLpNorm_fourierInv_six_le hS hg1 hg2 hgS
    _ ≤ ENNReal.ofReal (77 * a * δ ^ 2) ^ (1 / 3 : ℝ) *
          (ENNReal.ofReal (τ⁻¹) ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        rw [eLpNorm_fourierInv_two_eq hg1 hg2]; gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]

/-! ### The dyadic sums of piece `III` (real numbers) -/

/-- The shell sum of piece `III` for one rung: `Σ_{μ_j < A} (μ_j/τ)^a ≤ (A/τ)^γ / (1 - 2^{γ-a})`. -/
theorem sum_shell_low_le {τ A a γ : ℝ} (hτ : 0 < τ) (hA : 0 < A) (hγ : 0 < γ) (hγa : γ < a)
    (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (if ¬ A ≤ τ / (8 * 2 ^ j) then
      (τ / (8 * 2 ^ j) / τ) ^ a else 0) ≤ (A / τ) ^ γ / (1 - (2 : ℝ) ^ (γ - a)) := by
  set r : ℝ := (2 : ℝ) ^ (γ - a)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpt : ∀ j : ℕ, (if ¬ A ≤ τ / (8 * 2 ^ j) then (τ / (8 * 2 ^ j) / τ) ^ a else 0) ≤
      (A / τ) ^ γ * r ^ j := by
    intro j
    rcases le_or_gt A (τ / (8 * 2 ^ j)) with h | h
    · rw [if_neg (not_not.2 h)]; exact mul_nonneg (by positivity) (pow_nonneg hr0 j)
    · rw [if_pos (not_le.2 h)]
      have hx : 0 < τ / (8 * 2 ^ j) / τ := by positivity
      have hx' : τ / (8 * 2 ^ j) / τ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [div_div, div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]
      rw [show a = γ + (a - γ) by ring, Real.rpow_add hx]
      refine mul_le_mul (Real.rpow_le_rpow hx.le (div_le_div_of_nonneg_right h.le hτ.le) hγ.le)
        ?_ (by positivity) (by positivity)
      calc (τ / (8 * 2 ^ j) / τ) ^ (a - γ) ≤ (((2 : ℝ) ^ j)⁻¹) ^ (a - γ) :=
              Real.rpow_le_rpow hx.le hx' (by linarith)
          _ = r ^ j := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
  calc _ ≤ ∑ j ∈ Finset.range (J + 1), (A / τ) ^ γ * r ^ j := Finset.sum_le_sum fun j _ => hpt j
    _ = (A / τ) ^ γ * ∑ j ∈ Finset.range (J + 1), r ^ j := by rw [Finset.mul_sum]
    _ ≤ (A / τ) ^ γ * (1 - r)⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ => by positivity
    _ = _ := by ring

/-- `(A(λ,τ)/τ)^{ε/(2-2ε)} = (λ/τ)^ε`. -/
theorem cutA_div_rpow {ε τ lam : ℝ} (hε1 : ε < 1) (hτ : 0 < τ) (hl : 0 < lam) :
    (lam ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) / τ) ^ (ε / (2 - 2 * ε)) = (lam / τ) ^ ε := by
  have h22 : 0 < 2 - 2 * ε := by linarith
  have e : lam ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) / τ = (lam / τ) ^ (2 - 2 * ε) := by
    rw [Real.div_rpow hl.le hτ.le, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ, ← Real.rpow_neg hτ.le]
    congr 1; ring
  rw [e, ← Real.rpow_mul (by positivity)]
  congr 1; field_simp

/-- The bottom-shell factor: `(77 (τ/2π)(μ/2π)²)^{1/3} τ^{-1/2} ≤ τ^{-ε}` once `μ < τ^{-1+2ε}`. -/
theorem tail_factor_le {ε τ μ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hτ : 1 ≤ τ) (hμ : 0 < μ)
    (hμA : μ < τ ^ (-1 + 2 * ε)) :
    (77 * (τ / (2 * π)) * (μ / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) * τ⁻¹ ^ (1 / 2 : ℝ) ≤ τ ^ (-ε) := by
  have hτ0 : 0 < τ := by linarith
  have h2π : 6 < 2 * π := by linarith [pi_gt_three]
  have hb : 77 * (τ / (2 * π)) * (μ / (2 * π)) ^ 2 ≤ τ ^ (-1 + 4 * ε) := by
    have h1 : 77 * (τ / (2 * π)) * (μ / (2 * π)) ^ 2 = 77 / (2 * π) ^ 3 * (τ * μ ^ 2) := by
      field_simp
    have h2 : 77 / (2 * π) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num) h2π.le 3]
    have h3 : τ * μ ^ 2 ≤ τ ^ (-1 + 4 * ε) := by
      have : μ ^ 2 ≤ (τ ^ (-1 + 2 * ε)) ^ 2 := pow_le_pow_left₀ hμ.le hμA.le 2
      calc τ * μ ^ 2 ≤ τ * (τ ^ (-1 + 2 * ε)) ^ 2 := by gcongr
        _ = τ ^ (-1 + 4 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
            nth_rewrite 1 [← Real.rpow_one τ]
            rw [← Real.rpow_add hτ0]
            congr 1; push_cast; ring
    rw [h1]
    calc 77 / (2 * π) ^ 3 * (τ * μ ^ 2) ≤ 1 * (τ * μ ^ 2) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h3
  calc (77 * (τ / (2 * π)) * (μ / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) * τ⁻¹ ^ (1 / 2 : ℝ)
      ≤ (τ ^ (-1 + 4 * ε)) ^ (1 / 3 : ℝ) * τ⁻¹ ^ (1 / 2 : ℝ) := by gcongr
    _ = τ ^ ((-1 + 4 * ε) / 3 - 1 / 2) := by
        rw [← Real.rpow_mul hτ0.le, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le,
          ← Real.rpow_add hτ0]
        congr 1; ring
    _ ≤ τ ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hτ (by linarith)

theorem shellW_le {x : ℝ} (hx : 0 ≤ x) :
    (16 * x ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) ≤ 2 * x ^ (5 / 24 : ℝ) := by
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx]
  have : (16 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ (4 * (1 / 6) : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [show (5 / 4 : ℝ) * (1 / 6) = 5 / 24 by norm_num]
  gcongr

/-- The full dyadic sum of piece `III`: rate `τ^{-ε}`, `0 < ε < t`, `ε ≤ 1/4`. -/
theorem sumIII_real_le {ε t τ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hεt : ε < t) (hτ : 1 ≤ τ)
    (K J : ℕ) (hJ : τ / (8 * 2 ^ J) < τ ^ (-1 + 2 * ε)) :
    ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
      (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then 0 else
        ((2 : ℝ) ^ k) ^ (-t) * (if j < J then (16 * (τ / (8 * 2 ^ j) / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)
          else (77 * (τ / (2 * π)) * (τ / (8 * 2 ^ J) / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) *
            τ⁻¹ ^ (1 / 2 : ℝ))) ≤
      (2 / (1 - (2 : ℝ) ^ (ε / (2 - 2 * ε) - 5 / 24)) + 1) / (1 - (2 : ℝ) ^ (ε - t)) *
        τ ^ (-ε) := by
  have hτ0 : 0 < τ := by linarith
  set γ := ε / (2 - 2 * ε)
  set ra : ℝ := (2 : ℝ) ^ (γ - 5 / 24)
  set rk : ℝ := (2 : ℝ) ^ (ε - t)
  set Tt := (77 * (τ / (2 * π)) * (τ / (8 * 2 ^ J) / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) *
    τ⁻¹ ^ (1 / 2 : ℝ)
  have hγ0 : 0 < γ := div_pos hε0 (by linarith)
  have hγa : γ < 5 / 24 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hra : ra < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrk0 : 0 ≤ rk := by positivity
  have hrk : rk < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hTt0 : 0 ≤ Tt := by positivity
  have hTt : Tt ≤ τ ^ (-ε) :=
    tail_factor_le hε0 hε hτ (by positivity) hJ
  set C1 := 2 / (1 - ra) + 1
  have hC1 : 0 ≤ C1 := by have : 0 < 1 - ra := by linarith
                          positivity
  have hk : ∀ k : ℕ, ∑ j ∈ Finset.range (J + 1),
      (if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then 0 else
        ((2 : ℝ) ^ k) ^ (-t) * (if j < J then (16 * (τ / (8 * 2 ^ j) / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)
          else Tt)) ≤ C1 * τ ^ (-ε) * rk ^ k := by
    intro k
    have hl : (0 : ℝ) < 2 ^ k := by positivity
    have hl1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    set A := ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε)
    have hA : 0 < A := by positivity
    have hpt : ∀ j ∈ Finset.range (J + 1),
        (if A ≤ τ / (8 * 2 ^ j) then 0 else ((2 : ℝ) ^ k) ^ (-t) *
          (if j < J then (16 * (τ / (8 * 2 ^ j) / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) else Tt)) ≤
        ((2 : ℝ) ^ k) ^ (-t) * (2 * (if ¬ A ≤ τ / (8 * 2 ^ j) then
          (τ / (8 * 2 ^ j) / τ) ^ (5 / 24 : ℝ) else 0) + (if j = J then Tt else 0)) := by
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hx : 0 ≤ τ / (8 * 2 ^ j) / τ := by positivity
      have hW := shellW_le hx
      by_cases h1 : A ≤ τ / (8 * 2 ^ j)
      · rw [if_pos h1, if_neg (not_not.2 h1), mul_zero, zero_add]
        split_ifs <;> positivity
      · rw [if_neg h1, if_pos h1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases h2 : j < J
        · rw [if_pos h2, if_neg (by omega)]
          have : 0 ≤ (τ / (8 * 2 ^ j) / τ) ^ (5 / 24 : ℝ) := by positivity
          linarith
        · rw [if_neg h2, if_pos (by omega)]
          have : 0 ≤ (τ / (8 * 2 ^ j) / τ) ^ (5 / 24 : ℝ) := by positivity
          linarith
    calc _ ≤ ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ k) ^ (-t) * (2 * (if ¬ A ≤ τ / (8 * 2 ^ j) then
          (τ / (8 * 2 ^ j) / τ) ^ (5 / 24 : ℝ) else 0) + (if j = J then Tt else 0)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ k) ^ (-t) * (2 * ∑ j ∈ Finset.range (J + 1), (if ¬ A ≤ τ / (8 * 2 ^ j) then
          (τ / (8 * 2 ^ j) / τ) ^ (5 / 24 : ℝ) else 0) + Tt) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq' (Finset.range (J + 1)) J, if_pos (Finset.self_mem_range_succ J)]
      _ ≤ ((2 : ℝ) ^ k) ^ (-t) * (2 * ((A / τ) ^ γ / (1 - ra)) + τ ^ (-ε)) := by
          gcongr
          exact sum_shell_low_le hτ0 hA hγ0 hγa J
      _ = ((2 : ℝ) ^ k) ^ (-t) * (2 / (1 - ra) * ((2 : ℝ) ^ k) ^ ε * τ ^ (-ε) + τ ^ (-ε)) := by
          rw [cutA_div_rpow (by linarith) hτ0 hl, Real.div_rpow hl.le hτ0.le,
            Real.rpow_neg hτ0.le]
          ring
      _ ≤ ((2 : ℝ) ^ k) ^ (-t) * (2 / (1 - ra) * ((2 : ℝ) ^ k) ^ ε * τ ^ (-ε) +
            ((2 : ℝ) ^ k) ^ ε * τ ^ (-ε)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hl1 hε0.le)
      _ = C1 * τ ^ (-ε) * (((2 : ℝ) ^ k) ^ (-t) * ((2 : ℝ) ^ k) ^ ε) := by ring
      _ = C1 * τ ^ (-ε) * rk ^ k := by
          rw [← Real.rpow_add hl, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 2; ring
  calc _ ≤ ∑ k ∈ Finset.range (K + 1), C1 * τ ^ (-ε) * rk ^ k := Finset.sum_le_sum fun k _ => hk k
    _ = C1 * τ ^ (-ε) * ∑ k ∈ Finset.range (K + 1), rk ^ k := by rw [Finset.mul_sum]
    _ ≤ C1 * τ ^ (-ε) * (1 - rk)⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hrk0 hrk]
        exact (summable_geometric_of_lt_one hrk0 hrk).sum_le_tsum _ fun k _ => by positivity
    _ = _ := by ring

/-! ### One term of piece `III`, and the piece -/

theorem aqKJ_band_le {t τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (F : HabFrame) {J j : ℕ} {k K : ℕ}
    (hkK : k ≤ K) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b)
    (hb' : Integrable (fderiv ℝ b)) (hb2 : MemLp (fderiv ℝ b) 2 volume) {db : Fin 3 → R3 → ℂ}
    (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) {W : ℝ} (hW : 0 ≤ W)
    (hw : eLpNorm (vCut (modSet τ F J j) v) 6 volume ≤
      ENNReal.ofReal W * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :
    ‖aqKJ τ F J g0 g (bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) b)
        (fun i => bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) (db i)) v k j‖ₑ ≤
      (kLow + wD t + cD t) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t) * W) * dataNorm t g0 g *
        eLpNorm (fderiv ℝ b) 2 volume * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hlN : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
  rw [aqKJ_band_eq hl (by positivity) F J hg hb hbd hb' hdb v k j]
  set w := vCut (modSet τ F J j) v
  set β := bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) b
  set Λ := ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - t))
  set D := eLpNorm (fderiv ℝ b) 2 volume
  set Xh := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  have hwm : AEStronglyMeasurable w volume :=
    (memLp_top_vCut (measurableSet_modSet τ F J j) v).aestronglyMeasurable
  have hβm : AEStronglyMeasurable β volume :=
    (memLp_top_bBand hl (by positivity) hb).aestronglyMeasurable
  have hβ2 : eLpNorm β 2 volume ≤ ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * D :=
    eLpNorm_bBand_two_le hl hlN hb hbd hb' hb2 hdb
  have hBW : eLpNorm β 2 volume * eLpNorm w 6 volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * D * (ENNReal.ofReal W * Xh) := mul_le_mul' hβ2 hw
  have h0 : ‖tri (qLad k g0) β w‖ₑ ≤
      (kLow + wD t) * Λ * slobNorm t g0 * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * D *
        (ENNReal.ofReal W * Xh)) :=
    (tri_le' (integrable_qLad k hg0).aestronglyMeasurable hβm hwm).trans
      (mul_le_mul' (eLpNorm_qLad_le ht0 ht1 k hg0) hBW)
  have h1 : ∀ i, ‖tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w‖ₑ ≤
      cD t * Λ * slobNorm t (g i) * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * D *
        (ENNReal.ofReal W * Xh)) := fun i =>
    (tri_le' (integrable_fourierInv_dMul_piece _ hl (qm k) (hg i)).aestronglyMeasurable
      hβm hwm).trans (mul_le_mul' (eLpNorm_qLadD_le ht0 ht1 k (hg i) i) hBW)
  have hR : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-t) * W) =
      Λ * ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * ENNReal.ofReal W := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by positivity)]
    congr 2; ring
  rw [hR]
  calc ‖tri (qLad k g0) β w + ∑ i, tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w‖ₑ
      ≤ ‖tri (qLad k g0) β w‖ₑ + ∑ i, ‖tri (mcutD (qm k) ((2 : ℝ) ^ k) (g i) i) β w‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ ≤ (kLow + wD t) * Λ * slobNorm t g0 * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * D *
          (ENNReal.ofReal W * Xh)) + ∑ i, cD t * Λ * slobNorm t (g i) *
          (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * D * (ENNReal.ofReal W * Xh)) :=
        add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i)
    _ = ((kLow + wD t) * slobNorm t g0 + cD t * ∑ i, slobNorm t (g i)) *
          (Λ * ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * ENNReal.ofReal W * D * Xh) := by
        rw [add_mul (a := (kLow + wD t) * slobNorm t g0), Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (kLow + wD t + cD t) * dataNorm t g0 g *
          (Λ * ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ * ENNReal.ofReal W * D * Xh) := by
        gcongr
        unfold dataNorm
        rw [mul_add]
        exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
    _ = _ := by ring

/-- **Piece `III` on every frame** (H:l.766-773): rate `τ^{-ε}` for `0 < ε < t ≤ 1`, `ε ≤ 1/4`,
with the bottom shell below `A(1, τ)` (`hJ`, as for piece `I`). -/
theorem aqIII_le {ε t : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hεt : ε < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 1 ≤ τ → ∀ (F : HabFrame) (K J : ℕ),
      habLev τ J < cutA ε 1 τ → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {b : R3 → ℂ}
      {db : Fin 3 → R3 → ℂ}, Integrable g0 → (∀ i, Integrable (g i)) → Integrable b →
      Differentiable ℝ b → Integrable (fderiv ℝ b) → MemLp (fderiv ℝ b) 2 volume →
      (∀ i, db i = fun x => fderiv ℝ b x (habE i)) → ∀ v : 𝓢(R3, ℂ),
      ‖aqIII τ F K J ε g0 g b db v‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-ε)) * dataNorm t g0 g *
        ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := hε.trans hεt
  set c := (2 / (1 - (2 : ℝ) ^ (ε / (2 - 2 * ε) - 5 / 24)) + 1) / (1 - (2 : ℝ) ^ (ε - t))
  have hc : 0 ≤ c := by
    have h1 : (2 : ℝ) ^ (ε / (2 - 2 * ε) - 5 / 24) < 1 := by
      refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
      have : ε / (2 - 2 * ε) < 5 / 24 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have h2 : (2 : ℝ) ^ (ε - t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 < 1 - (2 : ℝ) ^ (ε / (2 - 2 * ε) - 5 / 24) := by linarith
    have : 0 < 1 - (2 : ℝ) ^ (ε - t) := by linarith
    positivity
  set cIII := kLow + wD t + cD t
  have hcIII : cIII ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨kLow_ne_top,
    wD_ne_top ht0 ht1⟩, cD_ne_top ht0 ht1⟩
  refine ⟨cIII * ENNReal.ofReal c, ENNReal.mul_ne_top hcIII ENNReal.ofReal_ne_top, ?_⟩
  intro τ hτ1 F K J hJ g0 g b db hg0 hg hb hbd hb' hb2 hdb v
  have hτ : 0 < τ := by linarith
  have hJ' : τ / (8 * 2 ^ J) < τ ^ (-1 + 2 * ε) := by
    have := hJ; simp only [habLev, cutA, Real.one_rpow, one_mul] at this; exact this
  set P := dataNorm t g0 g * eLpNorm (fderiv ℝ b) 2 volume * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set Tt := (77 * (τ / (2 * π)) * (τ / (8 * 2 ^ J) / (2 * π)) ^ 2) ^ (1 / 3 : ℝ) *
    τ⁻¹ ^ (1 / 2 : ℝ)
  set s : ℕ → ℕ → ℝ := fun k j =>
    if ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) then 0 else
      ((2 : ℝ) ^ k) ^ (-t) * (if j < J then (16 * (τ / (8 * 2 ^ j) / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)
        else Tt)
  have hs0 : ∀ k j, 0 ≤ s k j := fun k j => by
    simp only [s, Tt]; split_ifs <;> positivity
  have hpt : ∀ k ∈ Finset.range (K + 1), ∀ j ∈ Finset.range (J + 1),
      ‖(if isI ε τ k j then 0 else aqKJ τ F J g0 g (bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) b)
        (fun i => bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) (db i)) v k j)‖ₑ ≤
        cIII * ENNReal.ofReal (s k j) * P := by
    intro k hk j hj
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [s]
    by_cases h1 : isI ε τ k j
    · have h1' : ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) := h1
      rw [if_pos h1, if_pos h1']; simp
    · have h1' : ¬ ((2 : ℝ) ^ k) ^ (2 - 2 * ε) * τ ^ (-1 + 2 * ε) ≤ τ / (8 * 2 ^ j) := h1
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : j < J
      · simp only [h2, ↓reduceIte]
        refine (aqKJ_band_le ht0 ht1 F hkK hg0 hg hb hbd hb' hb2 hdb v
          (by unfold habLev; positivity)
          (eLpNorm_vCut_shell_six_le hτ F h2 v)).trans (le_of_eq ?_)
        simp only [P, habLev]; ring
      · simp only [h2, ↓reduceIte]
        have hjJ' : j = J := by omega
        subst hjJ'
        refine (aqKJ_band_le ht0 ht1 F hkK hg0 hg hb hbd hb' hb2 hdb v
          (by unfold habLev; positivity)
          (eLpNorm_vCut_tail_six_le hτ F j v)).trans (le_of_eq ?_)
        simp only [P, Tt, habLev]; ring
  have hsum : ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), s k j ≤ c * τ ^ (-ε) :=
    sumIII_real_le hε hε4 hεt hτ1 K J hJ'
  have hD : eLpNorm (fderiv ℝ b) 2 volume ≤ ampNorm τ b := le_add_self
  calc ‖aqIII τ F K J ε g0 g b db v‖ₑ
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1),
          ‖(if isI ε τ k j then 0 else aqKJ τ F J g0 g (bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) b)
            (fun i => bBand ((2 : ℝ) ^ k) ((2 : ℝ) ^ K) (db i)) v k j)‖ₑ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => eNorm_sum_le _ _)
    _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), cIII * ENNReal.ofReal (s k j) * P :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj => hpt k hk j hj
    _ = cIII * ENNReal.ofReal (∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), s k j) *
          P := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => hs0 k j]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hs0 k j, Finset.mul_sum, Finset.sum_mul]
    _ ≤ cIII * ENNReal.ofReal (c * τ ^ (-ε)) * P := by gcongr
    _ ≤ cIII * ENNReal.ofReal c * ENNReal.ofReal (τ ^ (-ε)) * dataNorm t g0 g * ampNorm τ b *
          habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul hc]
        simp only [P]
        calc cIII * (ENNReal.ofReal c * ENNReal.ofReal (τ ^ (-ε))) *
              (dataNorm t g0 g * eLpNorm (fderiv ℝ b) 2 volume * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))
            ≤ cIII * (ENNReal.ofReal c * ENNReal.ofReal (τ ^ (-ε))) *
              (dataNorm t g0 g * ampNorm τ b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by gcongr
          _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D
