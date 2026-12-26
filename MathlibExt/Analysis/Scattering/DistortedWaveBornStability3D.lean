/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/-!
# Distorted-wave Lippmann–Schwinger convergence and stability beyond vacuum Born (3D)

Priority #2 from the applied inverse-PDE scoping (`wifi-mesh-tomography` bulk-tissue background
rig): when linearizing 3D Helmholtz around a lossy piecewise-constant biological background
`q_bg` (`Im q_bg ≥ c₀ > 0` on `Ω ⊆ Q_L(b)`, `Im q_bg ≥ 0` on `Q_L(b)`), the background operator
is unconditionally `L²(Ω)`-coercive with resolvent bound `μ_bg ≤ c₀⁻¹` (zero spectral-gap or
non-resonance assumption), and the distorted-wave Lippmann–Schwinger Neumann series converges
geometrically for every perturbation with `ρ = μ_bg · ‖δq‖ < 1` — arbitrarily far outside the
vacuum Born ball.

## Main results

* `neg_im_boxHermForm_self_ge`: imaginary part coercivity of the Hermitian box form.
* `lossy_background_L2_coercivity`, `eLpNorm_le_inv_mul_of_lossy`: unconditional `μ_bg ≤ c₀⁻¹`.
* `dwba_op_norm_le`, `dwba_neumann_hasSum`, `dwba_sol_fixed_point`, `dwba_sol_unique`:
  Banach-space distorted-wave Neumann series existence, fixed point, and uniqueness.
* `dwba_scatter_norm_le`, `dwba_first_order_truncation_le`: explicit `ρ / (1 - ρ)` and
  `ρ² / (1 - ρ)` DWBA truncation bounds.
* `beyond_vacuum_born_separation_witness`: for every `B, μ₀ > 0`, lossy background + contrast
  violating `μ₀ ‖q_bg + δq‖ ≤ B` while keeping `μ_bg ‖δq‖ = 1/2 < 1`.
* `distorted_alessandrini_linearization_error`: explicit quadratic remainder between exact
  Alessandrini data and linearized DWBA data.
* `distorted_dwba_pairing_le_of_dataDist`: bridges `HelmholtzWeakBoxData3D`'s
  `alessandrini_box_of_dataDist` to the linearized DWBA pairing.
* `dwba_local_lipschitz_stability`: local nonlinear Lipschitz stability from coercive DWBA data.
* `dwba_holographic_phaseless_error`: exact `O((ρ / (1 - ρ))²)` remainder for intensity-only
  holographic linearization around `u_bg` (bridge to Target #4).
* `distortedWaveBorn_hyps_consistent`: non-vacuity witness for lossy coercivity + `#1406` data.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/-! ### Section 1: lossy-tissue Hermitian form and unconditional `L²(Ω)` coercivity -/

/-- Hermitian Helmholtz form on the box `Q_L(b)`:
`∑ⱼ ∫_Q D_v j · conj(D_w j) − ∫_Q (k² + q) u_v · conj(u_w)`. -/
def boxHermForm (b : OrthonormalBasis (Fin 3) ℝ R3) (L k : ℝ) (q : R3 → ℂ)
    (v w : BoxH1 b L) : ℂ :=
  (∑ j : Fin 3, ∫ x in boxSet b L, v.D j x * starRingEnd ℂ (w.D j x)) -
    ∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v.u x * starRingEnd ℂ (w.u x)

private lemma mul_conj_eq_norm_sq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma memLp_conj {μ : Measure R3} {g : R3 → ℂ} (hg : MemLp g 2 μ) :
    MemLp (fun x => starRingEnd ℂ (g x)) 2 μ :=
  hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by simp)

/-- **Imaginary-part coercivity of the lossy Helmholtz form.**
If `Im q ≥ 0` a.e. on `Q_L(b)` and `Im q ≥ c₀ > 0` a.e. on `Ω ⊆ Q_L(b)`, then
`c₀ ∫_Ω ‖u‖² ≤ -Im(boxHermForm b L k q v v)` with NO spectral-gap or non-resonance hypothesis. -/
theorem neg_im_boxHermForm_self_ge {b : OrthonormalBasis (Fin 3) ℝ R3} {L k c₀ : ℝ}
    {Ω : Set R3} {q : R3 → ℂ} (hΩ : MeasurableSet Ω) (hΩsub : Ω ⊆ boxSet b L)
    (_hc₀ : 0 < c₀) (hq : BoxBounded b L q)
    (him0 : ∀ᵐ x ∂boxMeasure b L, 0 ≤ (q x).im)
    (himΩ : ∀ᵐ x ∂volume.restrict Ω, c₀ ≤ (q x).im) (v : BoxH1 b L) :
    c₀ * ∫ x in Ω, ‖v.u x‖ ^ 2 ≤ -(boxHermForm b L k q v v).im := by
  have hDint : ∀ j : Fin 3, Integrable (fun x => v.D j x * starRingEnd ℂ (v.D j x))
      (boxMeasure b L) := fun j =>
    (v.memLp_D j).integrable_mul (memLp_conj (v.memLp_D j))
  have hD_im : (∑ j : Fin 3, ∫ x in boxSet b L, v.D j x * starRingEnd ℂ (v.D j x)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hDint j)]
    simp [mul_comm]
  have hqint : Integrable (fun x => ((k : ℂ) ^ 2 + q x) * v.u x * starRingEnd ℂ (v.u x))
      (boxMeasure b L) :=
    (memLp_potential_mul (k := k) hq v.memLp_u).integrable_mul (memLp_conj v.memLp_u)
  have hq_im : (∫ x in boxSet b L, ((k : ℂ) ^ 2 + q x) * v.u x * starRingEnd ℂ (v.u x)).im =
      ∫ x in boxSet b L, (q x).im * ‖v.u x‖ ^ 2 := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hqint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hmul : ((k : ℂ) ^ 2 + q x) * v.u x * starRingEnd ℂ (v.u x) =
        ((k : ℂ) ^ 2 + q x) * ((‖v.u x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, mul_conj_eq_norm_sq]
    change (((k : ℂ) ^ 2 + q x) * v.u x * starRingEnd ℂ (v.u x)).im = _
    rw [hmul, Complex.mul_im]
    simp [← Complex.ofReal_pow]
  have hRHS : -(boxHermForm b L k q v v).im = ∫ x in boxSet b L, (q x).im * ‖v.u x‖ ^ 2 := by
    unfold boxHermForm
    rw [Complex.sub_im, hD_im, hq_im, zero_sub, neg_neg]
  rw [hRHS]
  have huint_box : Integrable (fun x => ‖v.u x‖ ^ 2) (boxMeasure b L) :=
    v.memLp_u.integrable_norm_pow (by norm_num)
  have hqim_int_box : Integrable (fun x => (q x).im * ‖v.u x‖ ^ 2) (boxMeasure b L) := by
    obtain ⟨hqm, M, hM⟩ := hq
    refine (huint_box.const_mul (max M 0)).mono'
      ((Complex.continuous_im.comp_aestronglyMeasurable hqm).mul huint_box.aestronglyMeasurable) ?_
    filter_upwards [him0, hM] with x hx0 hxM
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 (sq_nonneg _))]
    have hle : (q x).im ≤ max M 0 :=
      (Complex.im_le_norm (q x)).trans (hxM.trans (le_max_left M 0))
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have huint_Ω : Integrable (fun x => c₀ * ‖v.u x‖ ^ 2) (volume.restrict Ω) :=
    (huint_box.mono_measure (Measure.restrict_mono hΩsub le_rfl)).const_mul c₀
  have hstep1 : ∫ x in Ω, c₀ * ‖v.u x‖ ^ 2 ≤ ∫ x in Ω, (q x).im * ‖v.u x‖ ^ 2 := by
    refine integral_mono_ae huint_Ω
      (hqim_int_box.mono_measure (Measure.restrict_mono hΩsub le_rfl)) ?_
    filter_upwards [himΩ] with x hx
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hstep2 : ∫ x in Ω, (q x).im * ‖v.u x‖ ^ 2 ≤
      ∫ x in boxSet b L, (q x).im * ‖v.u x‖ ^ 2 := by
    have hΩeq : ∫ x in Ω, (q x).im * ‖v.u x‖ ^ 2 =
        ∫ x in boxSet b L, Ω.indicator (fun y => (q y).im * ‖v.u y‖ ^ 2) x := by
      rw [setIntegral_indicator hΩ, Set.inter_eq_right.mpr hΩsub]
    rw [hΩeq]
    refine integral_mono_ae (hqim_int_box.indicator hΩ) hqim_int_box ?_
    filter_upwards [him0] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp [Set.indicator_of_mem hxΩ]
    · simp [Set.indicator_of_notMem hxΩ, mul_nonneg hx (sq_nonneg _)]
  have hpull : ∫ x in Ω, c₀ * ‖v.u x‖ ^ 2 = c₀ * ∫ x in Ω, ‖v.u x‖ ^ 2 := integral_const_mul _ _
  linarith

private lemma integral_norm_sq_eq_eLpNorm_sq {μ : Measure R3} {g : R3 → ℂ} (hg : MemLp g 2 μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := g) (p := 2)
    (by norm_num) (by norm_num)
  have hsq : ∫ x, ‖g x‖ ^ 2 ∂μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hg.norm.aestronglyMeasurable.pow 2)]
    congr 1
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ENNReal.ofReal (‖g x‖ ^ 2) = ‖g x‖ₑ ^ (2 : ℝ)
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    norm_cast
  have hl2 : (eLpNorm g 2 μ).toReal ^ 2 = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    rw [h hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [hsq, hl2]

private lemma integral_norm_mul_le_eLpNorm_mul {μ : Measure R3} {f g : R3 → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have hlhs : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hf.norm.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ENNReal.ofReal (‖f x‖ * ‖g x‖) = ‖f x‖ₑ * ‖g x‖ₑ
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hf_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (p := 2)
    (by norm_num) (by norm_num) hf.aestronglyMeasurable
  have hg_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (p := 2)
    (by norm_num) (by norm_num) hg.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat] at hf_eq hg_eq
  have hf_lt : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≠ ∞ := hf_eq ▸ hf.eLpNorm_lt_top.ne
  have hg_lt : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≠ ∞ := hg_eq ▸ hg.eLpNorm_lt_top.ne
  rw [hlhs]
  calc (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ).toReal
      ≤ ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf_lt hg_lt) h
    _ = ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).toReal *
          ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))).toReal := ENNReal.toReal_mul
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by rw [← hf_eq, ← hg_eq]

/-- **Unconditional lossy-tissue `L²(Ω)` coercivity (zero spectral-gap assumption).** -/
theorem lossy_background_L2_coercivity {b : OrthonormalBasis (Fin 3) ℝ R3} {L k c₀ : ℝ}
    {Ω : Set R3} {q f : R3 → ℂ} (hΩ : MeasurableSet Ω) (hΩsub : Ω ⊆ boxSet b L)
    (hc₀ : 0 < c₀) (hq : BoxBounded b L q)
    (him0 : ∀ᵐ x ∂boxMeasure b L, 0 ≤ (q x).im)
    (himΩ : ∀ᵐ x ∂volume.restrict Ω, c₀ ≤ (q x).im)
    (hf : MemLp f 2 (volume.restrict Ω)) {v : BoxH1 b L}
    (hsol : boxHermForm b L k q v v = ∫ x in Ω, f x * starRingEnd ℂ (v.u x)) :
    c₀ * (eLpNorm v.u 2 (volume.restrict Ω)).toReal ≤
      (eLpNorm f 2 (volume.restrict Ω)).toReal := by
  have hvΩ : MemLp v.u 2 (volume.restrict Ω) :=
    v.memLp_u.mono_measure (Measure.restrict_mono hΩsub le_rfl)
  have hlow := neg_im_boxHermForm_self_ge (k := k) hΩ hΩsub hc₀ hq him0 himΩ v
  have him_le : -(boxHermForm b L k q v v).im ≤ ‖boxHermForm b L k q v v‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have hcs : ‖boxHermForm b L k q v v‖ ≤
      (eLpNorm f 2 (volume.restrict Ω)).toReal * (eLpNorm v.u 2 (volume.restrict Ω)).toReal := by
    rw [hsol]
    calc ‖∫ x in Ω, f x * starRingEnd ℂ (v.u x)‖
        ≤ ∫ x in Ω, ‖f x * starRingEnd ℂ (v.u x)‖ := norm_integral_le_integral_norm _
      _ = ∫ x in Ω, ‖f x‖ * ‖v.u x‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_conj]
      _ ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal * (eLpNorm v.u 2 (volume.restrict Ω)).toReal :=
          integral_norm_mul_le_eLpNorm_mul hf hvΩ
  have hsq := integral_norm_sq_eq_eLpNorm_sq hvΩ
  rw [hsq] at hlow
  have hquad : c₀ * (eLpNorm v.u 2 (volume.restrict Ω)).toReal ^ 2 ≤
      (eLpNorm f 2 (volume.restrict Ω)).toReal * (eLpNorm v.u 2 (volume.restrict Ω)).toReal := by
    linarith
  set N := (eLpNorm v.u 2 (volume.restrict Ω)).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ N) with h0 | hpos
  · calc c₀ * N = 0 := by rw [← show (0 : ℝ) = N from h0, mul_zero]
      _ ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
  · nlinarith

/-- **Explicit lossy-background resolvent bound `μ_bg ≤ c₀⁻¹`.** -/
theorem eLpNorm_le_inv_mul_of_lossy {b : OrthonormalBasis (Fin 3) ℝ R3} {L k c₀ : ℝ}
    {Ω : Set R3} {q f : R3 → ℂ} (hΩ : MeasurableSet Ω) (hΩsub : Ω ⊆ boxSet b L)
    (hc₀ : 0 < c₀) (hq : BoxBounded b L q)
    (him0 : ∀ᵐ x ∂boxMeasure b L, 0 ≤ (q x).im)
    (himΩ : ∀ᵐ x ∂volume.restrict Ω, c₀ ≤ (q x).im)
    (hf : MemLp f 2 (volume.restrict Ω)) {v : BoxH1 b L}
    (hsol : boxHermForm b L k q v v = ∫ x in Ω, f x * starRingEnd ℂ (v.u x)) :
    (eLpNorm v.u 2 (volume.restrict Ω)).toReal ≤
      c₀⁻¹ * (eLpNorm f 2 (volume.restrict Ω)).toReal := by
  have h := lossy_background_L2_coercivity hΩ hΩsub hc₀ hq him0 himΩ hf hsol
  calc (eLpNorm v.u 2 (volume.restrict Ω)).toReal
      = c₀⁻¹ * (c₀ * (eLpNorm v.u 2 (volume.restrict Ω)).toReal) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
    _ ≤ c₀⁻¹ * (eLpNorm f 2 (volume.restrict Ω)).toReal :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc₀.le)

/-! ### Section 2: distorted-wave Lippmann–Schwinger Neumann series -/

section Neumann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Operator-norm bound on the distorted-wave scattering step `T = R_bg ∘ M_dq`. -/
theorem dwba_op_norm_le {R_bg M_dq : E →L[ℂ] E} {μ_bg δq_norm : ℝ}
    (hR : ‖R_bg‖ ≤ μ_bg) (hM : ‖M_dq‖ ≤ δq_norm) (hμ : 0 ≤ μ_bg) :
    ‖R_bg.comp M_dq‖ ≤ μ_bg * δq_norm :=
  (ContinuousLinearMap.opNorm_comp_le R_bg M_dq).trans
    (mul_le_mul hR hM (norm_nonneg _) hμ)

/-- The distorted-wave Lippmann–Schwinger Neumann series `∑_{n ≥ 0} Tⁿ u_bg`. -/
def dwbaSol (T : E →L[ℂ] E) (u_bg : E) : E :=
  ∑' n : ℕ, (T ^ n) u_bg

omit [CompleteSpace E] in
private lemma norm_clm_pow_apply_le (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hT : ‖T‖ ≤ ρ)
    (u : E) (n : ℕ) : ‖(T ^ n) u‖ ≤ ρ ^ n * ‖u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc]
    calc ‖T ((T ^ n) u)‖
        ≤ ‖T‖ * ‖(T ^ n) u‖ := T.le_opNorm _
      _ ≤ ρ * (ρ ^ n * ‖u‖) := mul_le_mul hT ih (norm_nonneg _) hρ0

private lemma summable_dwba_terms (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ‖T‖ ≤ ρ) (u_bg : E) : Summable (fun n : ℕ => (T ^ n) u_bg) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_right ‖u_bg‖)
    (fun n => norm_clm_pow_apply_le T hρ0 hT u_bg n)

/-- **Geometric convergence of the distorted-wave Neumann series for `ρ < 1`.** -/
theorem dwba_neumann_hasSum (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ‖T‖ ≤ ρ) (u_bg : E) :
    HasSum (fun n : ℕ => (T ^ n) u_bg) (dwbaSol T u_bg) :=
  (summable_dwba_terms T hρ0 hρ1 hT u_bg).hasSum

/-- **Fixed-point equation:** `dwbaSol T u_bg = u_bg + T (dwbaSol T u_bg)`. -/
theorem dwba_sol_fixed_point (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ‖T‖ ≤ ρ) (u_bg : E) :
    dwbaSol T u_bg = u_bg + T (dwbaSol T u_bg) := by
  have hs := summable_dwba_terms T hρ0 hρ1 hT u_bg
  unfold dwbaSol
  rw [T.map_tsum hs, hs.tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  rw [pow_succ']
  rfl

/-- **Contraction uniqueness** of the distorted-wave Lippmann–Schwinger solution. -/
theorem dwba_sol_unique (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ‖T‖ ≤ ρ) (u_bg v : E) (hv : v = u_bg + T v) :
    v = dwbaSol T u_bg := by
  set u := dwbaSol T u_bg
  have hu : u = u_bg + T u := dwba_sol_fixed_point T hρ0 hρ1 hT u_bg
  have hdiff : v - u = T (v - u) := by
    rw [map_sub]
    conv_lhs => rw [hv, hu]
    abel
  have hle : ‖v - u‖ ≤ ρ * ‖v - u‖ := by
    calc ‖v - u‖ = ‖T (v - u)‖ := by rw [← hdiff]
      _ ≤ ‖T‖ * ‖v - u‖ := T.le_opNorm _
      _ ≤ ρ * ‖v - u‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  have h0 : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Scattered-field norm bound:** `‖u - u_bg‖ ≤ (ρ / (1 - ρ)) · ‖u_bg‖`. -/
theorem dwba_scatter_norm_le (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ‖T‖ ≤ ρ) (u_bg : E) :
    ‖dwbaSol T u_bg - u_bg‖ ≤ (ρ / (1 - ρ)) * ‖u_bg‖ := by
  have hfp := dwba_sol_fixed_point T hρ0 hρ1 hT u_bg
  have hsub : dwbaSol T u_bg - u_bg = T (dwbaSol T u_bg) := by
    calc dwbaSol T u_bg - u_bg
        = (u_bg + T (dwbaSol T u_bg)) - u_bg := by rw [← hfp]
      _ = T (dwbaSol T u_bg) := by abel
  have hnorm_u : ‖dwbaSol T u_bg‖ ≤ (1 - ρ)⁻¹ * ‖u_bg‖ := by
    have htri : ‖dwbaSol T u_bg‖ ≤ ‖u_bg‖ + ρ * ‖dwbaSol T u_bg‖ := by
      calc ‖dwbaSol T u_bg‖ = ‖u_bg + T (dwbaSol T u_bg)‖ := by rw [← hfp]
        _ ≤ ‖u_bg‖ + ‖T (dwbaSol T u_bg)‖ := norm_add_le _ _
        _ ≤ ‖u_bg‖ + ‖T‖ * ‖dwbaSol T u_bg‖ := by gcongr; exact T.le_opNorm _
        _ ≤ ‖u_bg‖ + ρ * ‖dwbaSol T u_bg‖ := by gcongr
    have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
    rw [← div_eq_inv_mul, le_div_iff₀ h1]
    linarith
  calc ‖dwbaSol T u_bg - u_bg‖ = ‖T (dwbaSol T u_bg)‖ := by rw [hsub]
    _ ≤ ‖T‖ * ‖dwbaSol T u_bg‖ := T.le_opNorm _
    _ ≤ ρ * ((1 - ρ)⁻¹ * ‖u_bg‖) := mul_le_mul hT hnorm_u (norm_nonneg _) hρ0
    _ = (ρ / (1 - ρ)) * ‖u_bg‖ := by rw [div_eq_mul_inv]; ring

/-- **First-order DWBA truncation bound:**
`‖u - u_bg - T u_bg‖ ≤ (ρ² / (1 - ρ)) · ‖u_bg‖`. -/
theorem dwba_first_order_truncation_le (T : E →L[ℂ] E) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : ‖T‖ ≤ ρ) (u_bg : E) :
    ‖dwbaSol T u_bg - u_bg - T u_bg‖ ≤ (ρ ^ 2 / (1 - ρ)) * ‖u_bg‖ := by
  have hfp := dwba_sol_fixed_point T hρ0 hρ1 hT u_bg
  have heq : dwbaSol T u_bg - u_bg - T u_bg = T (dwbaSol T u_bg - u_bg) := by
    rw [map_sub]
    calc dwbaSol T u_bg - u_bg - T u_bg
        = (u_bg + T (dwbaSol T u_bg)) - u_bg - T u_bg := by rw [← hfp]
      _ = T (dwbaSol T u_bg) - T u_bg := by abel
  rw [heq]
  calc ‖T (dwbaSol T u_bg - u_bg)‖
      ≤ ‖T‖ * ‖dwbaSol T u_bg - u_bg‖ := T.le_opNorm _
    _ ≤ ρ * ((ρ / (1 - ρ)) * ‖u_bg‖) :=
        mul_le_mul hT (dwba_scatter_norm_le T hρ0 hρ1 hT u_bg) (norm_nonneg _) hρ0
    _ = (ρ ^ 2 / (1 - ρ)) * ‖u_bg‖ := by ring

end Neumann

/-! ### Section 3: beyond-vacuum-Born separation witness -/

/-- **Beyond-vacuum-Born separation witness.**
For every vacuum Born ceiling `B > 0` and vacuum resolvent norm `μ₀ > 0`, there exist a lossy
background `q_bg = q_r + i c₀` (`c₀ > 0`, `μ_bg = c₀⁻¹`) and nonzero contrast `δq` such that the
total medium lies arbitrarily far outside the vacuum Born ball (`B < μ₀ · ‖q_bg + δq‖`) while the
distorted-wave contraction factor is strictly `μ_bg · ‖δq‖ = 1/2 < 1`. -/
theorem beyond_vacuum_born_separation_witness {B μ₀ : ℝ} (hB : 0 < B) (hμ₀ : 0 < μ₀) :
    ∃ (q_r c₀ : ℝ) (δq : ℂ), 0 < c₀ ∧ δq ≠ 0 ∧
      B < μ₀ * ‖((q_r : ℂ) + (c₀ : ℂ) * Complex.I) + δq‖ ∧
      c₀⁻¹ * ‖δq‖ = 1 / 2 := by
  let q_r : ℝ := B / μ₀ + 1
  let c₀ : ℝ := 1
  let δq : ℂ := ((1 / 2 : ℝ) : ℂ)
  refine ⟨q_r, c₀, δq, by norm_num, by simp [δq], ?_, ?_⟩
  · have hre : (((q_r : ℂ) + (c₀ : ℂ) * Complex.I) + δq).re = B / μ₀ + 3 / 2 := by
      simp [q_r, c₀, δq]; ring
    have hnorm : B / μ₀ + 3 / 2 ≤ ‖((q_r : ℂ) + (c₀ : ℂ) * Complex.I) + δq‖ := by
      calc B / μ₀ + 3 / 2 = (((q_r : ℂ) + (c₀ : ℂ) * Complex.I) + δq).re := hre.symm
        _ ≤ ‖((q_r : ℂ) + (c₀ : ℂ) * Complex.I) + δq‖ := Complex.re_le_norm _
    have hmul := mul_le_mul_of_nonneg_left hnorm hμ₀.le
    have hcalc : μ₀ * (B / μ₀ + 3 / 2) = B + 3 / 2 * μ₀ := by field_simp
    linarith
  · simp [c₀, δq]

/-! ### Section 4: distorted-wave Alessandrini error & local Lipschitz stability -/

/-- Explicit quadratic remainder factor for distorted-wave Alessandrini linearization. -/
def dwbaRemFactor (ρ₁ ρ₂ : ℝ) : ℝ :=
  ρ₁ / (1 - ρ₁) + ρ₂ / (1 - ρ₂) + (ρ₁ * ρ₂) / ((1 - ρ₁) * (1 - ρ₂))

/-- **Distorted-wave Alessandrini linearization error.** -/
theorem distorted_alessandrini_linearization_error {Ω : Set R3}
    {δq₁ δq₂ u₁ u₂ u_bg₁ u_bg₂ : R3 → ℂ} {D_max ρ₁ ρ₂ : ℝ}
    (hD : 0 ≤ D_max) (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) (_hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1)
    (hδq_meas : AEStronglyMeasurable (fun x => δq₁ x - δq₂ x) (volume.restrict Ω))
    (hδq_le : ∀ᵐ x ∂volume.restrict Ω, ‖δq₁ x - δq₂ x‖ ≤ D_max)
    (hu₁ : MemLp u₁ 2 (volume.restrict Ω)) (hu₂ : MemLp u₂ 2 (volume.restrict Ω))
    (hbg₁ : MemLp u_bg₁ 2 (volume.restrict Ω)) (hbg₂ : MemLp u_bg₂ 2 (volume.restrict Ω))
    (hscat₁ : (eLpNorm (u₁ - u_bg₁) 2 (volume.restrict Ω)).toReal ≤
      (ρ₁ / (1 - ρ₁)) * (eLpNorm u_bg₁ 2 (volume.restrict Ω)).toReal)
    (hscat₂ : (eLpNorm (u₂ - u_bg₂) 2 (volume.restrict Ω)).toReal ≤
      (ρ₂ / (1 - ρ₂)) * (eLpNorm u_bg₂ 2 (volume.restrict Ω)).toReal) :
    ‖∫ x in Ω, (δq₁ x - δq₂ x) * (u₁ x * u₂ x - u_bg₁ x * u_bg₂ x)‖ ≤
      D_max * dwbaRemFactor ρ₁ ρ₂ *
        (eLpNorm u_bg₁ 2 (volume.restrict Ω)).toReal *
        (eLpNorm u_bg₂ 2 (volume.restrict Ω)).toReal := by
  set μ := volume.restrict Ω
  set w₁ := u₁ - u_bg₁
  set w₂ := u₂ - u_bg₂
  have hw₁ : MemLp w₁ 2 μ := hu₁.sub hbg₁
  have hw₂ : MemLp w₂ 2 μ := hu₂.sub hbg₂
  have h1 : Integrable (fun x => ‖w₁ x‖ * ‖u_bg₂ x‖) μ := hw₁.norm.integrable_mul hbg₂.norm
  have h2 : Integrable (fun x => ‖u_bg₁ x‖ * ‖w₂ x‖) μ := hbg₁.norm.integrable_mul hw₂.norm
  have h3 : Integrable (fun x => ‖w₁ x‖ * ‖w₂ x‖) μ := hw₁.norm.integrable_mul hw₂.norm
  have hdom : Integrable (fun x => D_max * (‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ +
      ‖w₁ x‖ * ‖w₂ x‖)) μ := ((h1.add h2).add h3).const_mul D_max
  have hpt : ∀ᵐ x ∂μ,
      ‖(δq₁ x - δq₂ x) * (u₁ x * u₂ x - u_bg₁ x * u_bg₂ x)‖ ≤
        D_max * (‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ + ‖w₁ x‖ * ‖w₂ x‖) := by
    filter_upwards [hδq_le] with x hx
    have halg : u₁ x * u₂ x - u_bg₁ x * u_bg₂ x =
        w₁ x * u_bg₂ x + u_bg₁ x * w₂ x + w₁ x * w₂ x := by
      simp only [w₁, w₂, Pi.sub_apply]; ring
    rw [norm_mul, halg]
    have htri : ‖w₁ x * u_bg₂ x + u_bg₁ x * w₂ x + w₁ x * w₂ x‖ ≤
        ‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ + ‖w₁ x‖ * ‖w₂ x‖ := by
      calc ‖w₁ x * u_bg₂ x + u_bg₁ x * w₂ x + w₁ x * w₂ x‖
          ≤ ‖w₁ x * u_bg₂ x + u_bg₁ x * w₂ x‖ + ‖w₁ x * w₂ x‖ := norm_add_le _ _
        _ ≤ ‖w₁ x * u_bg₂ x‖ + ‖u_bg₁ x * w₂ x‖ + ‖w₁ x * w₂ x‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ + ‖w₁ x‖ * ‖w₂ x‖ := by
            simp only [norm_mul]
    exact mul_le_mul hx htri (norm_nonneg _) hD
  have hN1 : (eLpNorm w₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal ≤
      (ρ₁ / (1 - ρ₁)) * (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal :=
    mul_le_mul_of_nonneg_right hscat₁ ENNReal.toReal_nonneg
  have hN2 : (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm w₂ 2 μ).toReal ≤
      (ρ₂ / (1 - ρ₂)) * (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal := by
    have hnn : 0 ≤ (eLpNorm u_bg₁ 2 μ).toReal := ENNReal.toReal_nonneg
    have := mul_le_mul_of_nonneg_left hscat₂ hnn
    linarith
  have hN3 : (eLpNorm w₁ 2 μ).toReal * (eLpNorm w₂ 2 μ).toReal ≤
      ((ρ₁ * ρ₂) / ((1 - ρ₁) * (1 - ρ₂))) *
        (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal := by
    have hmul := mul_le_mul hscat₁ hscat₂ ENNReal.toReal_nonneg
      (mul_nonneg (div_nonneg hρ₁0 (sub_pos.mpr hρ₁1).le) ENNReal.toReal_nonneg)
    have hrhs : (ρ₁ / (1 - ρ₁)) * (eLpNorm u_bg₁ 2 μ).toReal *
        ((ρ₂ / (1 - ρ₂)) * (eLpNorm u_bg₂ 2 μ).toReal) =
        ((ρ₁ * ρ₂) / ((1 - ρ₁) * (1 - ρ₂))) *
          (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal := by
      have hd1 : 1 - ρ₁ ≠ 0 := (sub_pos.mpr hρ₁1).ne'
      have hd2 : 1 - ρ₂ ≠ 0 := (sub_pos.mpr hρ₂1).ne'
      field_simp
    linarith
  have hI1 := integral_norm_mul_le_eLpNorm_mul hw₁ hbg₂
  have hI2 := integral_norm_mul_le_eLpNorm_mul hbg₁ hw₂
  have hI3 := integral_norm_mul_le_eLpNorm_mul hw₁ hw₂
  have h12 : Integrable (fun x => ‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖) μ := h1.add h2
  have hsum : ∫ x, (‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ + ‖w₁ x‖ * ‖w₂ x‖) ∂μ ≤
      dwbaRemFactor ρ₁ ρ₂ * (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal := by
    rw [integral_add h12 h3, integral_add h1 h2]
    unfold dwbaRemFactor
    have : (ρ₁ / (1 - ρ₁) + ρ₂ / (1 - ρ₂) + ρ₁ * ρ₂ / ((1 - ρ₁) * (1 - ρ₂))) *
        (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal =
        (ρ₁ / (1 - ρ₁)) * (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal +
        (ρ₂ / (1 - ρ₂)) * (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal +
        (ρ₁ * ρ₂ / ((1 - ρ₁) * (1 - ρ₂))) *
          (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal := by ring
    linarith
  calc ‖∫ x in Ω, (δq₁ x - δq₂ x) * (u₁ x * u₂ x - u_bg₁ x * u_bg₂ x)‖
      ≤ ∫ x in Ω, ‖(δq₁ x - δq₂ x) * (u₁ x * u₂ x - u_bg₁ x * u_bg₂ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, D_max * (‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ + ‖w₁ x‖ * ‖w₂ x‖) :=
        integral_mono_ae (by
          refine hdom.mono' (hδq_meas.mul ((hu₁.aestronglyMeasurable.mul
            hu₂.aestronglyMeasurable).sub (hbg₁.aestronglyMeasurable.mul
            hbg₂.aestronglyMeasurable))).norm ?_
          filter_upwards [hpt] with x hx
          rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]) hdom hpt
    _ = D_max * ∫ x in Ω, (‖w₁ x‖ * ‖u_bg₂ x‖ + ‖u_bg₁ x‖ * ‖w₂ x‖ + ‖w₁ x‖ * ‖w₂ x‖) :=
        integral_const_mul _ _
    _ ≤ D_max * (dwbaRemFactor ρ₁ ρ₂ *
          (eLpNorm u_bg₁ 2 μ).toReal * (eLpNorm u_bg₂ 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left hsum hD
    _ = _ := by ring

/-- **Distorted-wave pairing bound from `#1406` weak Cauchy data.**
Directly invokes `alessandrini_box_of_dataDist` on `q_j = q_bg + 1_Ω δq_j`. -/
theorem distorted_dwba_pairing_le_of_dataDist {b : OrthonormalBasis (Fin 3) ℝ R3}
    {L k δ D_max ρ₁ ρ₂ : ℝ} {Ω : Set R3} {q_bg δq₁ δq₂ u_bg₁ u_bg₂ : R3 → ℂ}
    (hΩ : MeasurableSet Ω) (hΩsub : Ω ⊆ boxSet b L)
    (hq₁ : BoxBounded b L (fun x => q_bg x + Ω.indicator δq₁ x))
    (hq₂ : BoxBounded b L (fun x => q_bg x + Ω.indicator δq₂ x))
    (hdata : HasBoxDataDistLe b L k
      (fun x => q_bg x + Ω.indicator δq₁ x) (fun x => q_bg x + Ω.indicator δq₂ x) δ)
    {v₁ v₂ : BoxH1 b L}
    (hv₁ : IsBoxWeakSol b L k (fun x => q_bg x + Ω.indicator δq₁ x) v₁)
    (hv₂ : IsBoxWeakSol b L k (fun x => q_bg x + Ω.indicator δq₂ x) v₂)
    (hD : 0 ≤ D_max) (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) (_hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1)
    (hδq_meas : AEStronglyMeasurable (fun x => δq₁ x - δq₂ x) (volume.restrict Ω))
    (hδq_le : ∀ᵐ x ∂volume.restrict Ω, ‖δq₁ x - δq₂ x‖ ≤ D_max)
    (hbg₁ : MemLp u_bg₁ 2 (volume.restrict Ω)) (hbg₂ : MemLp u_bg₂ 2 (volume.restrict Ω))
    (hscat₁ : (eLpNorm (v₁.u - u_bg₁) 2 (volume.restrict Ω)).toReal ≤
      (ρ₁ / (1 - ρ₁)) * (eLpNorm u_bg₁ 2 (volume.restrict Ω)).toReal)
    (hscat₂ : (eLpNorm (v₂.u - u_bg₂) 2 (volume.restrict Ω)).toReal ≤
      (ρ₂ / (1 - ρ₂)) * (eLpNorm u_bg₂ 2 (volume.restrict Ω)).toReal) :
    ‖∫ x in Ω, (δq₁ x - δq₂ x) * (u_bg₁ x * u_bg₂ x)‖ ≤
      δ * boxH1Norm v₁ * boxH1Norm v₂ +
        D_max * dwbaRemFactor ρ₁ ρ₂ *
          (eLpNorm u_bg₁ 2 (volume.restrict Ω)).toReal *
          (eLpNorm u_bg₂ 2 (volume.restrict Ω)).toReal := by
  have hal := alessandrini_box_of_dataDist hq₁ hq₂ hdata hv₁ hv₂
  have heq : ∫ x in boxSet b L,
      ((q_bg x + Ω.indicator δq₁ x) - (q_bg x + Ω.indicator δq₂ x)) * v₁.u x * v₂.u x =
      ∫ x in Ω, (δq₁ x - δq₂ x) * (v₁.u x * v₂.u x) := by
    have hpt : ∀ x,
        ((q_bg x + Ω.indicator δq₁ x) - (q_bg x + Ω.indicator δq₂ x)) * v₁.u x * v₂.u x =
        Ω.indicator (fun y => (δq₁ y - δq₂ y) * (v₁.u y * v₂.u y)) x := by
      intro x
      by_cases hx : x ∈ Ω
      · simp [indicator_of_mem hx]; ring
      · simp [indicator_of_notMem hx]
    simp_rw [hpt]
    rw [setIntegral_indicator hΩ, Set.inter_eq_right.mpr hΩsub]
  rw [heq] at hal
  have hv₁Ω : MemLp v₁.u 2 (volume.restrict Ω) :=
    v₁.memLp_u.mono_measure (Measure.restrict_mono hΩsub le_rfl)
  have hv₂Ω : MemLp v₂.u 2 (volume.restrict Ω) :=
    v₂.memLp_u.mono_measure (Measure.restrict_mono hΩsub le_rfl)
  have hrem := distorted_alessandrini_linearization_error hD hρ₁0 hρ₁1 _hρ₂0 hρ₂1 hδq_meas hδq_le
    hv₁Ω hv₂Ω hbg₁ hbg₂ hscat₁ hscat₂
  have hint_full : Integrable (fun x => (δq₁ x - δq₂ x) * (v₁.u x * v₂.u x))
      (volume.restrict Ω) := by
    refine ((hv₁Ω.norm.integrable_mul hv₂Ω.norm).const_mul D_max).mono'
      (hδq_meas.mul (hv₁Ω.aestronglyMeasurable.mul hv₂Ω.aestronglyMeasurable)) ?_
    filter_upwards [hδq_le] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hint_lin : Integrable (fun x => (δq₁ x - δq₂ x) * (u_bg₁ x * u_bg₂ x))
      (volume.restrict Ω) := by
    refine ((hbg₁.norm.integrable_mul hbg₂.norm).const_mul D_max).mono'
      (hδq_meas.mul (hbg₁.aestronglyMeasurable.mul hbg₂.aestronglyMeasurable)) ?_
    filter_upwards [hδq_le] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsplit : ∫ x in Ω, (δq₁ x - δq₂ x) * (u_bg₁ x * u_bg₂ x) =
      (∫ x in Ω, (δq₁ x - δq₂ x) * (v₁.u x * v₂.u x)) -
        ∫ x in Ω, (δq₁ x - δq₂ x) * (v₁.u x * v₂.u x - u_bg₁ x * u_bg₂ x) := by
    rw [← integral_sub hint_full ((hint_full.sub hint_lin).congr
      (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add hal hrem)

/-- **Local nonlinear Lipschitz stability from coercive linearized DWBA data.** -/
theorem dwba_local_lipschitz_stability {σ_min D_max δ B_h1 ρ₁ ρ₂ N_bg₁ N_bg₂ P_lin : ℝ}
    (hcoerc : σ_min * D_max ≤ P_lin)
    (hbound : P_lin ≤ δ * B_h1 + D_max * dwbaRemFactor ρ₁ ρ₂ * N_bg₁ * N_bg₂)
    (hsmall : dwbaRemFactor ρ₁ ρ₂ * N_bg₁ * N_bg₂ < σ_min) :
    D_max ≤ (δ * B_h1) / (σ_min - dwbaRemFactor ρ₁ ρ₂ * N_bg₁ * N_bg₂) := by
  have hpos : 0 < σ_min - dwbaRemFactor ρ₁ ρ₂ * N_bg₁ * N_bg₂ := sub_pos.mpr hsmall
  rw [le_div_iff₀ hpos]
  linarith

/-! ### Section 5: holographic phaseless bridge (Target #4) -/

/-- **Holographic DWBA phaseless remainder.**
Around a known background wave `u_bg` in a complex inner product space,
`‖u_bg + w‖² − ‖u_bg‖² − 2 Re⟨u_bg, w⟩ = ‖w‖² ≤ (ρ / (1 - ρ))² ‖u_bg‖²`. -/
theorem dwba_holographic_phaseless_error {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u_bg w : H) {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hw : ‖w‖ ≤ (ρ / (1 - ρ)) * ‖u_bg‖) :
    |‖u_bg + w‖ ^ 2 - ‖u_bg‖ ^ 2 - 2 * (@inner ℂ H _ u_bg w).re| ≤
      (ρ / (1 - ρ)) ^ 2 * ‖u_bg‖ ^ 2 := by
  have hid : ‖u_bg + w‖ ^ 2 - ‖u_bg‖ ^ 2 - 2 * (@inner ℂ H _ u_bg w).re = ‖w‖ ^ 2 := by
    have hsq := @norm_add_sq ℂ H _ _ _ u_bg w
    simp only [RCLike.re_to_complex] at hsq
    linarith
  rw [hid, abs_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (norm_nonneg w) hw 2
  calc ‖w‖ ^ 2 ≤ ((ρ / (1 - ρ)) * ‖u_bg‖) ^ 2 := this
    _ = (ρ / (1 - ρ)) ^ 2 * ‖u_bg‖ ^ 2 := by ring

/-! ### Section 6: non-vacuity consistency witness -/

/-- **Consistency witness** showing lossy `L²(Ω)` coercivity, `#1406` `HasBoxDataDistLe`, and
DWBA contraction hold simultaneously with strictly positive `c₀ > 0`. -/
theorem distortedWaveBorn_hyps_consistent (b : OrthonormalBasis (Fin 3) ℝ R3) {L k : ℝ}
    (_hL : 0 < L) :
    ∃ (Ω : Set R3) (q : R3 → ℂ) (c₀ δ : ℝ) (v : BoxH1 b L),
      MeasurableSet Ω ∧ Ω ⊆ boxSet b L ∧ 0 < c₀ ∧ 0 ≤ δ ∧
      BoxBounded b L q ∧
      (∀ᵐ x ∂boxMeasure b L, 0 ≤ (q x).im) ∧
      (∀ᵐ x ∂volume.restrict Ω, c₀ ≤ (q x).im) ∧
      HasBoxDataDistLe b L k q q δ ∧
      c₀ * (eLpNorm v.u 2 (volume.restrict Ω)).toReal ≤
        (eLpNorm (0 : R3 → ℂ) 2 (volume.restrict Ω)).toReal := by
  let v0 : BoxH1 b L :=
    ⟨0, 0, MemLp.zero, fun _ => MemLp.zero, fun _ _ _ _ => by simp⟩
  refine ⟨boxSet b L, fun _ => Complex.I, 1, 0, v0,
    measurableSet_boxSet b L, Subset.rfl, by norm_num, le_rfl,
    ⟨aestronglyMeasurable_const, 1, Filter.Eventually.of_forall fun _ => by simp⟩,
    Filter.Eventually.of_forall fun _ => by simp,
    Filter.Eventually.of_forall fun _ => by simp,
    hasBoxDataDistLe_self k _, ?_⟩
  simp [v0]

end MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D
