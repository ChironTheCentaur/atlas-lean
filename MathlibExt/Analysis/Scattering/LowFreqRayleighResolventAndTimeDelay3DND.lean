/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

/-!
# Low-Frequency 3D Scattering: Neumann Resolvent, Rayleigh Law, Rayleigh Cross Section &
Wigner–Smith Time Delay

Builds on Track A Steps 46/48/50 (`ScatteringMatrixUnitarity3DND`): for a contrast
`η ∈ L²(X)`, `X ⊆ closedBall 0 R ⊂ ℝ³`, the Lippmann–Schwinger operator is
`G_k η = helmholtzVolumeBilin k … η` with `‖G_k η‖ ≤ k² √(R / 2π) ‖η‖`.

## Main results

1. **Small-`k` invertibility** (`Section 1`). With `c = √(R / 2π) ‖η‖`:
   `isUnit_and_norm_resolvent_le_of_lowFreq`: `k² c < 1 ⇒ 1 - G_k η` invertible and
   `‖(1 - G_k η)⁻¹‖ ≤ 1 / (1 - k² c)`. The explicit threshold `lowFreqThreshold R η > 0`
   gives `k² c ≤ 1/2` and `|k| ≤ 1` for `|k| ≤ lowFreqThreshold R η`;
   `planeWaveTotalField3D_lowFreq`: there `‖u_θ‖ ≤ 2` and `‖u_θ - e^{i k ⟨·, θ⟩}‖ ≤ 2 k² c`.
2. **Rayleigh law for the full nonlinear amplitude** (`Section 2`).
   `norm_farFieldAmplitude3D_sub_rayleigh_le`: for ANY `u ∈ L^∞(X)`,
   `‖A(ω) - (k²/4π) ∫_X η‖ ≤ (k²/4π) √|X| ‖η‖ (|k| R ‖θ - ω‖ + ‖u - e^{i k ⟨·, θ⟩}‖)`;
   `norm_farFieldKernel3D_sub_rayleigh_le`: `‖A_∞(ω; θ) - (k²/4π) ∫_X η‖ ≤ C_A |k|³` for unit
   `θ, ω` and `|k| ≤ lowFreqThreshold R η`; `farFieldKernel3D_sub_rayleigh_isBigO` (`O(k³)` at
   `k → 0`); `tendsto_farFieldKernel3D_div_sq` (`A_∞ / k² → (1/4π) ∫_X η`).
3. **Rayleigh total cross section** (`Section 3`). `σS2_real_univ : |S²| = 4π`;
   `totalCrossSection3D θ = ∫_{S²} |A_∞(ω; θ)|² dσ(ω)`;
   `abs_totalCrossSection3D_sub_rayleigh_le`: `|σ_tot - (k⁴/4π) |∫_X η|²| ≤ C_σ |k|⁵`;
   `totalCrossSection3D_sub_rayleigh_isBigO` (`O(k⁵)`).
4. **Low-frequency scattering matrix** (`Section 4`). `norm_scatteringMatrix3D_sub_one_le_lowFreq`:
   `‖S(k) - 1‖ ≤ |k|³ √|X| ‖η‖ / π`; `scatteringMatrix3D_mem_unitary_lowFreq`: lossless `η`,
   `0 < k ≤ lowFreqThreshold R η` ⇒ `S(k)` unitary with NO non-resonance hypothesis.
5. **Wigner–Smith time delay** (`Section 5`). `wignerSmithOp S S' = -i S* S'`.
   `star_mul_deriv_skewAdjoint_of_eventually_unitary` (any normed `*`-algebra):
   `S* S = 1` near `k` and `S` differentiable at `k` ⇒ `S* S'` is skew-adjoint;
   `isSelfAdjoint_wignerSmithOp`, `deriv_eq_I_smul_mul_wignerSmithOp` (`S' = i S Q`);
   `scatteringMatrix3D_wignerSmith_isSelfAdjoint` (lossless, non-resonant near `k`) and
   `scatteringMatrix3D_wignerSmith_isSelfAdjoint_lowFreq` (lossless, `0 < k < threshold`).

## Scope (honest)
* Differentiability of `k ↦ S(k)` is a HYPOTHESIS in Section 5 (not proved here).
* The Born-level all-order Rayleigh expansion and moment tomography are J5 (atlas-lean #603);
  this file is the full nonlinear (non-Born) amplitude, to `O(k³)` only.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND

open scoped RealInnerProductSpace ComplexConjugate Topology
open MeasureTheory Filter Metric Set
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

noncomputable section

/-! ## Section 1: Neumann resolvent bound and small-`k` invertibility -/

section Resolvent

/-- A solution of `u - T u = v` with `‖T‖ ≤ q < 1` obeys `‖u‖ ≤ ‖v‖/(1-q)` and
`‖u - v‖ ≤ q ‖v‖/(1-q)`. -/
theorem norm_le_of_sub_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {q : ℝ} (hT : ‖T‖ ≤ q) (hq : q < 1) {u v : E} (hu : u - T u = v) :
    ‖u‖ ≤ ‖v‖ / (1 - q) ∧ ‖u - v‖ ≤ q * ‖v‖ / (1 - q) := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hT
  have hpos : 0 < 1 - q := by linarith
  have h1 : u - v = T u := by rw [← hu, sub_sub_cancel]
  have hTu : ‖T u‖ ≤ q * ‖u‖ :=
    (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have h2 : ‖u‖ ≤ ‖v‖ + q * ‖u‖ := by
    have : u = v + T u := by rw [← h1]; abel
    calc ‖u‖ = ‖v + T u‖ := by rw [← this]
      _ ≤ ‖v‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ ‖v‖ + q * ‖u‖ := by linarith
  have h3 : ‖u‖ ≤ ‖v‖ / (1 - q) := by rw [le_div_iff₀ hpos]; linarith
  refine ⟨h3, ?_⟩
  rw [h1, mul_div_assoc]
  exact hTu.trans (mul_le_mul_of_nonneg_left h3 hq0)

/-- Neumann series: `‖T‖ ≤ q < 1` ⇒ `1 - T` invertible with `‖(1 - T)⁻¹‖ ≤ 1 / (1 - q)`. -/
theorem isUnit_and_norm_ringInverse_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} {q : ℝ} (hT : ‖T‖ ≤ q) (hq : q < 1) :
    IsUnit (1 - T) ∧ ‖Ring.inverse (1 - T)‖ ≤ 1 / (1 - q) := by
  have hlt : ‖T‖ < 1 := lt_of_le_of_lt hT hq
  have hunit : IsUnit (1 - T) := ⟨Units.oneSub T hlt, Units.val_oneSub T hlt⟩
  refine ⟨hunit, ?_⟩
  have hpos : 0 < 1 - q := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hmul : (1 - T) * Ring.inverse (1 - T) = 1 := Ring.mul_inverse_cancel _ hunit
  have hsol : Ring.inverse (1 - T) v - T (Ring.inverse (1 - T) v) = v := by
    have h1 : (1 - T) (Ring.inverse (1 - T) v) = v := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
    rw [sub_apply] at h1
    simpa using h1
  have := (norm_le_of_sub_apply_eq hT hq hsol).1
  rw [one_div_mul_eq_div]; exact this

/-- Low-frequency constant `c = √(R / 2π) ‖η‖`, so that `‖G_k η‖ ≤ k² c`. -/
def lowFreqConst (R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  Real.sqrt (R / (2 * Real.pi)) * ‖η‖

theorem lowFreqConst_nonneg (R : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) : 0 ≤ lowFreqConst R η := by
  unfold lowFreqConst; positivity

theorem norm_helmholtzVolumeBilin_apply_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    ‖helmholtzVolumeBilin k hX hR hXsub η‖ ≤ k ^ 2 * lowFreqConst R η := by
  unfold lowFreqConst
  calc ‖helmholtzVolumeBilin k hX hR hXsub η‖ ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
        mul_le_mul_of_nonneg_right (norm_helmholtzVolumeBilin_le k hX hR hXsub) (norm_nonneg _)
    _ = k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖) := by ring

/-- **Small-`k` invertibility**: `k² c < 1 ⇒ 1 - G_k η` is invertible on `L^∞(X)` with
`‖(1 - G_k η)⁻¹‖ ≤ 1/(1 - k² c)`. -/
theorem isUnit_and_norm_resolvent_le_of_lowFreq {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hk : k ^ 2 * lowFreqConst R η < 1) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) ∧
      ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ ≤
        1 / (1 - k ^ 2 * lowFreqConst R η) :=
  isUnit_and_norm_ringInverse_le (norm_helmholtzVolumeBilin_apply_le k hX hR hXsub η) hk

/-- Explicit low-frequency threshold `k₀ = √(1 / (2 (c + 1)))`. -/
def lowFreqThreshold (R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  Real.sqrt (1 / (2 * (lowFreqConst R η + 1)))

theorem lowFreqThreshold_pos (R : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) : 0 < lowFreqThreshold R η := by
  unfold lowFreqThreshold
  have := lowFreqConst_nonneg R η
  exact Real.sqrt_pos.mpr (by positivity)

/-- Below the threshold: `k² c ≤ 1/2`, `|k| ≤ 1`. -/
theorem lowFreq_bounds_of_abs_le {k R : ℝ} {X : Set R3} {hX : MeasurableSet X}
    {η : SupportedL2 X hX} (hk : |k| ≤ lowFreqThreshold R η) :
    k ^ 2 * lowFreqConst R η ≤ 1 / 2 ∧ |k| ≤ 1 := by
  have hc := lowFreqConst_nonneg R η
  have hpos : 0 < 2 * (lowFreqConst R η + 1) := by positivity
  have hk2 : k ^ 2 ≤ 1 / (2 * (lowFreqConst R η + 1)) := by
    have h0 : 0 ≤ |k| := abs_nonneg k
    have := pow_le_pow_left₀ h0 hk 2
    rwa [sq_abs, lowFreqThreshold, Real.sq_sqrt (by positivity)] at this
  refine ⟨?_, ?_⟩
  · calc k ^ 2 * lowFreqConst R η ≤ 1 / (2 * (lowFreqConst R η + 1)) * lowFreqConst R η :=
          mul_le_mul_of_nonneg_right hk2 hc
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]; linarith
  · have hk2' : k ^ 2 ≤ 1 := hk2.trans (by rw [div_le_one hpos]; linarith)
    have : |k| ^ 2 ≤ 1 := by rwa [sq_abs]
    nlinarith [abs_nonneg k]

/-- **Low-frequency total field**: for `|k| ≤ lowFreqThreshold R η`, `1 - G_k η` is invertible,
`‖u_θ‖ ≤ 2` and `‖u_θ - e^{i k ⟨·, θ⟩}‖ ≤ 2 k² c`. -/
theorem planeWaveTotalField3D_lowFreq {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hk : |k| ≤ lowFreqThreshold R η) (θ : R3) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) ∧
      ‖planeWaveTotalField3D k hX hR hXsub η θ‖ ≤ 2 ∧
      ‖planeWaveTotalField3D k hX hR hXsub η θ - incidentPlaneWave k θ X‖ ≤
        2 * (k ^ 2 * lowFreqConst R η) := by
  obtain ⟨hq, -⟩ := lowFreq_bounds_of_abs_le hk
  have hq1 : k ^ 2 * lowFreqConst R η < 1 := by linarith
  have hq0 : 0 ≤ k ^ 2 * lowFreqConst R η := mul_nonneg (sq_nonneg k) (lowFreqConst_nonneg R η)
  have hunit := (isUnit_and_norm_resolvent_le_of_lowFreq hX hR hXsub η hq1).1
  have hLS := planeWaveTotalField3D_lippmannSchwinger k hX hR hXsub hunit θ
  obtain ⟨h1, h2⟩ := norm_le_of_sub_apply_eq (norm_helmholtzVolumeBilin_apply_le k hX hR hXsub η)
    hq1 hLS
  have hinc := norm_incidentPlaneWave_le_one k θ X
  have hpos : 0 < 1 - k ^ 2 * lowFreqConst R η := by linarith
  refine ⟨hunit, ?_, ?_⟩
  · refine h1.trans ?_
    rw [div_le_iff₀ hpos]; linarith
  · refine h2.trans ?_
    rw [div_le_iff₀ hpos]; nlinarith
end Resolvent

/-! ## Section 2: Rayleigh law for the nonlinear far-field amplitude -/

section Rayleigh

/-- The monopole moment `∫_X η`. -/
def monopole {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℂ :=
  ∫ y in X, (η : L2R 3) y

private theorem norm_exp_neg_phase (k : ℝ) (y ω : R3) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
  have hrw : -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrw, Complex.norm_exp_ofReal_mul_I]

private theorem exp_neg_phase_mul_planeWaveFun (k : ℝ) (y ω : R3) :
    Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * planeWaveFun k ω y = 1 := by
  unfold planeWaveFun; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem integrable_eta_and_bound {X : Set R3} {hX : MeasurableSet X}
    (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX) :
    Integrable (fun y : R3 => (η : L2R 3) y) ((volume : Measure R3).restrict X) ∧
      ∫ y in X, ‖(η : L2R 3) y‖ ≤ Real.sqrt (volume X).toReal * ‖η‖ := by
  set u0 := incidentPlaneWave 0 (0 : R3) X
  obtain ⟨hi, hb⟩ := integrable_eta_mul_u_X hXfin η u0
  have hae : (fun y : R3 => (η : L2R 3) y * u0 y) =ᵐ[(volume : Measure R3).restrict X]
      fun y => (η : L2R 3) y := by
    filter_upwards [incidentPlaneWave_coeFn 0 (0 : R3) X] with y hy
    rw [hy]; simp [planeWaveFun]
  refine ⟨hi.congr hae, ?_⟩
  have hu0 : ‖u0‖ ≤ 1 := norm_incidentPlaneWave_le_one 0 0 X
  calc ∫ y in X, ‖(η : L2R 3) y‖ = ∫ y in X, ‖(η : L2R 3) y * u0 y‖ :=
        integral_congr_ae (hae.mono fun y hy => by simp only at hy ⊢; rw [hy])
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖u0‖ := hb
    _ ≤ Real.sqrt (volume X).toReal * ‖η‖ * 1 :=
        mul_le_mul_of_nonneg_left hu0 (by positivity)
    _ = _ := mul_one _

/-- **Rayleigh law, any total field**: for every `u ∈ L^∞(X)` and directions `θ, ω`,
`‖A(ω) - (k²/4π) ∫_X η‖ ≤ (k²/4π) √|X| ‖η‖ (|k| R ‖θ - ω‖ + ‖u - e^{i k ⟨·, θ⟩}‖)`. -/
theorem norm_farFieldAmplitude3D_sub_rayleigh_le (k : ℝ) (θ ω : R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 ≤ R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    ‖farFieldAmplitude3D k η u ω - ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monopole η‖ ≤
      k ^ 2 / (4 * Real.pi) * (Real.sqrt (volume X).toReal * ‖η‖) *
        (|k| * R * ‖θ - ω‖ + ‖u - incidentPlaneWave k θ X‖) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  set w : LInfR3 X := u - incidentPlaneWave k θ X
  set K : ℝ := |k| * R * ‖θ - ω‖
  obtain ⟨hηu, -⟩ := integrable_eta_mul_u_X hXfin η u
  obtain ⟨hηw, hηwb⟩ := integrable_eta_mul_u_X hXfin η w
  obtain ⟨hη, hηb⟩ := integrable_eta_and_bound hXfin η
  set f : R3 → ℂ := fun y =>
    Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u y)
  have hexp_cont : Continuous (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg)
  have hf : Integrable f ((volume : Measure R3).restrict X) := by
    refine hηu.norm.mono' (hexp_cont.aestronglyMeasurable.mul hηu.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [f, norm_mul, norm_exp_neg_phase, one_mul, le_refl]
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖f y - (η : L2R 3) y‖ ≤ ‖(η : L2R 3) y * w y‖ + ‖(η : L2R 3) y‖ * K := by
    filter_upwards [Lp.coeFn_sub u (incidentPlaneWave k θ X), incidentPlaneWave_coeFn k θ X,
      ae_restrict_mem hX] with y hw hinc hy
    have hyR : ‖y‖ ≤ R := by simpa using hXsub hy
    have hsplit : f y - (η : L2R 3) y =
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * w y) +
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          ((η : L2R 3) y * (planeWaveFun k θ y - planeWaveFun k ω y)) := by
      have h1 := exp_neg_phase_mul_planeWaveFun k y ω
      simp only [f, w, hw, Pi.sub_apply, hinc]
      linear_combination (η : L2R 3) y * h1
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, norm_exp_neg_phase, one_mul]
    · rw [norm_mul, norm_exp_neg_phase, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_planeWaveFun_sub_dir_le k θ ω hyR) (norm_nonneg _)
  have hint_sub : ‖(∫ y in X, f y) - ∫ y in X, (η : L2R 3) y‖ ≤
      ∫ y in X, (‖(η : L2R 3) y * w y‖ + ‖(η : L2R 3) y‖ * K) := by
    rw [← integral_sub hf hη]
    exact norm_integral_le_of_norm_le (hηw.norm.add (hη.norm.mul_const K)) hpt
  rw [integral_add hηw.norm (hη.norm.mul_const K), integral_mul_const] at hint_sub
  have hK : 0 ≤ K := by positivity
  have hbound : ‖(∫ y in X, f y) - ∫ y in X, (η : L2R 3) y‖ ≤
      Real.sqrt (volume X).toReal * ‖η‖ * (K + ‖w‖) := by
    nlinarith [mul_le_mul_of_nonneg_right hηb hK]
  have hc : (0 : ℝ) ≤ k ^ 2 / (4 * Real.pi) := by positivity
  have heq : farFieldAmplitude3D k η u ω - ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monopole η =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ((∫ y in X, f y) - ∫ y in X, (η : L2R 3) y) := by
    unfold farFieldAmplitude3D monopole; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound hc

/-- Constant of the cubic Rayleigh remainder,
`C_A = (1/4π) √|X| ‖η‖ (2R + 2c)`. -/
def rayleighAmpConst (R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  1 / (4 * Real.pi) * (Real.sqrt (volume X).toReal * ‖η‖) * (2 * R + 2 * lowFreqConst R η)

/-- **Nonlinear Rayleigh law with cubic remainder**: for unit `θ, ω` and
`|k| ≤ lowFreqThreshold R η`, `‖A_∞(ω; θ) - (k²/4π) ∫_X η‖ ≤ C_A |k|³`. -/
theorem norm_farFieldKernel3D_sub_rayleigh_le {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hk : |k| ≤ lowFreqThreshold R η) {θ ω : R3} (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    ‖farFieldKernel3D k hX hR hXsub η ω θ - ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monopole η‖ ≤
      rayleighAmpConst R η * |k| ^ 3 := by
  obtain ⟨-, -, hu⟩ := planeWaveTotalField3D_lowFreq hX hR hXsub η hk θ
  obtain ⟨-, hk1⟩ := lowFreq_bounds_of_abs_le hk
  have h := norm_farFieldAmplitude3D_sub_rayleigh_le k θ ω hR.le hXsub η
    (planeWaveTotalField3D k hX hR hXsub η θ)
  have hθω : ‖θ - ω‖ ≤ 2 := (norm_sub_le θ ω).trans (by rw [hθ, hω]; norm_num)
  have hc := lowFreqConst_nonneg R η
  set a := Real.sqrt (volume X).toReal * ‖η‖
  have ha : 0 ≤ a := by positivity
  have hk0 := abs_nonneg k
  have hinner : |k| * R * ‖θ - ω‖ + ‖planeWaveTotalField3D k hX hR hXsub η θ -
      incidentPlaneWave k θ X‖ ≤ |k| * (2 * R + 2 * lowFreqConst R η) := by
    have h1 : |k| * R * ‖θ - ω‖ ≤ |k| * R * 2 :=
      mul_le_mul_of_nonneg_left hθω (by positivity)
    have h2 : k ^ 2 * lowFreqConst R η ≤ |k| * lowFreqConst R η := by
      rw [← sq_abs]; exact mul_le_mul_of_nonneg_right (by nlinarith) hc
    nlinarith
  unfold farFieldKernel3D
  refine h.trans ?_
  have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  calc k ^ 2 / (4 * Real.pi) * a * (|k| * R * ‖θ - ω‖ +
        ‖planeWaveTotalField3D k hX hR hXsub η θ - incidentPlaneWave k θ X‖)
      ≤ k ^ 2 / (4 * Real.pi) * a * (|k| * (2 * R + 2 * lowFreqConst R η)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = rayleighAmpConst R η * |k| ^ 3 := by unfold rayleighAmpConst; rw [hk2]; ring

/-- **`A_∞(ω; θ) = (k²/4π) ∫_X η + O(k³)`** as `k → 0`, for unit `θ, ω`. -/
theorem farFieldKernel3D_sub_rayleigh_isBigO {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {θ ω : R3} (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    (fun k : ℝ => farFieldKernel3D k hX hR hXsub η ω θ -
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monopole η) =O[𝓝 0] (fun k : ℝ => k ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (rayleighAmpConst R η) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lowFreqThreshold_pos R η)] with k hk
  have hk' : |k| ≤ lowFreqThreshold R η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk; exact hk.le
  rw [norm_pow, Real.norm_eq_abs]
  exact norm_farFieldKernel3D_sub_rayleigh_le hX hR hXsub η hk' hθ hω

/-- **Monopole recovery**: `A_∞(ω; θ) / k² → (1/4π) ∫_X η` as `k → 0`, `k ≠ 0`. -/
theorem tendsto_farFieldKernel3D_div_sq {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {θ ω : R3} (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    Tendsto (fun k : ℝ => farFieldKernel3D k hX hR hXsub η ω θ / ((k : ℂ) ^ 2)) (𝓝[≠] 0)
      (𝓝 (monopole η / (4 * Real.pi))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℝ => rayleighAmpConst R η * |k|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => rayleighAmpConst R η * |k|) (𝓝 0)
        (𝓝 (rayleighAmpConst R η * |0|)) :=
      tendsto_const_nhds.mul (continuous_abs.tendsto 0)
    rw [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hball : Metric.ball (0 : ℝ) (lowFreqThreshold R η) ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (lowFreqThreshold_pos R η))
  filter_upwards [hball, self_mem_nhdsWithin] with k hk hk0
  have hk' : |k| ≤ lowFreqThreshold R η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk; exact hk.le
  have hk0' : k ≠ 0 := hk0
  have hkc : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk0')
  have hpos : 0 < |k| ^ 2 := by positivity
  have heq : farFieldKernel3D k hX hR hXsub η ω θ / ((k : ℂ) ^ 2) - monopole η / (4 * Real.pi) =
      (farFieldKernel3D k hX hR hXsub η ω θ - ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monopole η) /
        ((k : ℂ) ^ 2) := by
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [sub_div]
    congr 1
    have hk0c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0'
    push_cast
    field_simp
  rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hpos]
  calc _ ≤ rayleighAmpConst R η * |k| ^ 3 :=
        norm_farFieldKernel3D_sub_rayleigh_le hX hR hXsub η hk' hθ hω
    _ = rayleighAmpConst R η * |k| * |k| ^ 2 := by ring

end Rayleigh

/-! ## Section 3: Rayleigh total cross section `σ_tot = (k⁴/4π) |∫ η|² + O(k⁵)` -/

section CrossSection

/-- `|S²| = 4π` for the surface measure `σS2 = volume.toSphere`. -/
theorem σS2_real_univ : σS2.real Set.univ = 4 * Real.pi := by
  rw [Measure.real_def, Measure.toSphere_apply_univ]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Total scattering cross section `σ_tot(θ) = ∫_{S²} |A_∞(ω; θ)|² dσ(ω)`. -/
def totalCrossSection3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (θ : R3) : ℝ :=
  ∫ ω : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ‖ ^ 2 ∂σS2

private theorem integrable_norm_sq_farFieldKernel3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (θ : R3) :
    Integrable (fun ω : S2 => ‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ‖ ^ 2) σS2 := by
  have hc : Continuous (fun ω : S2 => ‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ‖ ^ 2) :=
    ((continuous_farFieldKernel3D k hX hR hXsub η).comp
      (continuous_subtype_val.prodMk continuous_const)).norm.pow 2
  refine Integrable.of_bound hc.aestronglyMeasurable
    (farFieldKernelBound3D k hX hR hXsub η ^ 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_farFieldKernel3D_le k hX hR hXsub η _ _) 2

/-- **Cross-section perturbation**: if `‖A_∞(ω; θ) - b‖ ≤ E` on `S²` then
`|σ_tot(θ) - 4π ‖b‖²| ≤ 4π E (2 ‖b‖ + E)`. -/
theorem abs_totalCrossSection3D_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (θ : R3) (b : ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hA : ∀ ω : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ - b‖ ≤ E) :
    |totalCrossSection3D k hX hR hXsub η θ - 4 * Real.pi * ‖b‖ ^ 2| ≤
      4 * Real.pi * (E * (2 * ‖b‖ + E)) := by
  have hsub : totalCrossSection3D k hX hR hXsub η θ - 4 * Real.pi * ‖b‖ ^ 2 =
      ∫ ω : S2, (‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ‖ ^ 2 - ‖b‖ ^ 2) ∂σS2 := by
    rw [integral_sub (integrable_norm_sq_farFieldKernel3D k hX hR hXsub η θ)
      (integrable_const _), integral_const, σS2_real_univ, smul_eq_mul]
    rfl
  rw [hsub, ← Real.norm_eq_abs, mul_comm (4 * Real.pi), ← σS2_real_univ]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => ?_)
  set a := farFieldKernel3D k hX hR hXsub η (ω : R3) θ
  have h1 : |‖a‖ - ‖b‖| ≤ E := (abs_norm_sub_norm_le a b).trans (hA ω)
  have h2 : ‖a‖ ≤ ‖b‖ + E := by linarith [(abs_le.mp h1).2]
  rw [Real.norm_eq_abs, show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ + ‖b‖)]
  exact mul_le_mul h1 (by linarith) (by positivity) hE

/-- Constant of the quintic Rayleigh cross-section remainder. -/
def rayleighCrossConst (R : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) : ℝ :=
  4 * Real.pi * rayleighAmpConst R η * (‖monopole η‖ / (2 * Real.pi) + rayleighAmpConst R η)

theorem rayleighAmpConst_nonneg (R : ℝ) (hR : 0 ≤ R) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) : 0 ≤ rayleighAmpConst R η := by
  unfold rayleighAmpConst; have := lowFreqConst_nonneg R η; positivity

/-- **Rayleigh total cross section**: for unit `θ` and `|k| ≤ lowFreqThreshold R η`,
`|σ_tot(θ) - (k⁴/4π) |∫_X η|²| ≤ C_σ |k|⁵`. -/
theorem abs_totalCrossSection3D_sub_rayleigh_le {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hk : |k| ≤ lowFreqThreshold R η) {θ : R3} (hθ : ‖θ‖ = 1) :
    |totalCrossSection3D k hX hR hXsub η θ - k ^ 4 / (4 * Real.pi) * ‖monopole η‖ ^ 2| ≤
      rayleighCrossConst R η * |k| ^ 5 := by
  set b : ℂ := ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * monopole η
  set CA := rayleighAmpConst R η
  have hCA : 0 ≤ CA := rayleighAmpConst_nonneg R hR.le η
  have hk0 := abs_nonneg k
  have hk1 := (lowFreq_bounds_of_abs_le hk).2
  have hE : 0 ≤ CA * |k| ^ 3 := by positivity
  have hmain := abs_totalCrossSection3D_sub_le k hX hR hXsub η θ b hE fun ω =>
    norm_farFieldKernel3D_sub_rayleigh_le hX hR hXsub η hk hθ (by
      simp)
  have hb : ‖b‖ = |k| ^ 2 / (4 * Real.pi) * ‖monopole η‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq_abs]
  have hbsq : 4 * Real.pi * ‖b‖ ^ 2 = k ^ 4 / (4 * Real.pi) * ‖monopole η‖ ^ 2 := by
    have h4 : (|k| ^ 2) ^ 2 = k ^ 4 := by rw [sq_abs]; ring
    rw [hb, mul_pow, div_pow, h4]
    field_simp
  rw [hbsq] at hmain
  refine hmain.trans ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk3 : |k| ^ 3 ≤ |k| ^ 2 := by
    have := pow_le_pow_of_le_one hk0 hk1 (by norm_num : 2 ≤ 3); exact this
  have hm := norm_nonneg (monopole η)
  rw [hb]
  unfold rayleighCrossConst
  set m := ‖monopole η‖
  have key : CA * |k| ^ 3 * (2 * (|k| ^ 2 / (4 * Real.pi) * m) + CA * |k| ^ 3) ≤
      CA * (m / (2 * Real.pi) + CA) * |k| ^ 5 := by
    have e1 : CA * |k| ^ 3 * (2 * (|k| ^ 2 / (4 * Real.pi) * m)) =
        CA * (m / (2 * Real.pi)) * |k| ^ 5 := by field_simp; ring
    have e2 : CA * |k| ^ 3 * (CA * |k| ^ 3) ≤ CA * CA * |k| ^ 5 := by
      have : |k| ^ 3 * |k| ^ 3 ≤ |k| ^ 2 * |k| ^ 3 :=
        mul_le_mul_of_nonneg_right hk3 (by positivity)
      calc CA * |k| ^ 3 * (CA * |k| ^ 3) = CA * CA * (|k| ^ 3 * |k| ^ 3) := by ring
        _ ≤ CA * CA * (|k| ^ 2 * |k| ^ 3) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg hCA hCA)
        _ = CA * CA * |k| ^ 5 := by ring
    nlinarith
  nlinarith [key]

/-- **`σ_tot(θ) = (k⁴/4π) |∫_X η|² + O(k⁵)`** as `k → 0`, for unit `θ`. -/
theorem totalCrossSection3D_sub_rayleigh_isBigO {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {θ : R3} (hθ : ‖θ‖ = 1) :
    (fun k : ℝ => totalCrossSection3D k hX hR hXsub η θ -
        k ^ 4 / (4 * Real.pi) * ‖monopole η‖ ^ 2) =O[𝓝 0] (fun k : ℝ => k ^ 5) := by
  refine Asymptotics.IsBigO.of_bound (rayleighCrossConst R η) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lowFreqThreshold_pos R η)] with k hk
  have hk' : |k| ≤ lowFreqThreshold R η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hk; exact hk.le
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
  exact abs_totalCrossSection3D_sub_rayleigh_le hX hR hXsub η hk' hθ

end CrossSection

/-! ## Section 4: Low-frequency scattering matrix -/

section LowFreqSMatrix

/-- **`S(k) = 1 + O(k³)`**: `‖S(k) - 1‖ ≤ |k|³ √|X| ‖η‖ / π` for `|k| ≤ lowFreqThreshold R η`. -/
theorem norm_scatteringMatrix3D_sub_one_le_lowFreq {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hk : |k| ≤ lowFreqThreshold R η) :
    ‖scatteringMatrix3D k hX hR hXsub η - 1‖ ≤
      |k| ^ 3 * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ / Real.pi := by
  obtain ⟨hq, -⟩ := lowFreq_bounds_of_abs_le hk
  have hq1 : k ^ 2 * lowFreqConst R η < 1 := by linarith
  have hinv := (isUnit_and_norm_resolvent_le_of_lowFreq hX hR hXsub η hq1).2
  have hinv2 : ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ ≤ 2 := by
    refine hinv.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hF := norm_farFieldOp3D_le k hX hR hXsub η
  rw [σS2_real_univ] at hF
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS : scatteringMatrix3D k hX hR hXsub η - 1 =
      (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) • farFieldOp3D k hX hR hXsub η := by
    unfold scatteringMatrix3D; abel
  rw [hS, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hKB : farFieldKernelBound3D k hX hR hXsub η ≤
      k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * 2 := by
    unfold farFieldKernelBound3D
    exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  calc |k| / (2 * Real.pi) * ‖farFieldOp3D k hX hR hXsub η‖
      ≤ |k| / (2 * Real.pi) *
          (k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * 2 *
            (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_right hKB (by positivity)))
          (by positivity)
    _ = |k| ^ 3 * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ / Real.pi := by
        rw [← sq_abs k]; field_simp

/-- **Low-frequency unitarity without a non-resonance hypothesis**: for lossless `η` and
`0 < k ≤ lowFreqThreshold R η`, `S(k)` is unitary. -/
theorem scatteringMatrix3D_mem_unitary_lowFreq {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hk0 : k ≤ lowFreqThreshold R η)
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    scatteringMatrix3D k hX hR hXsub η ∈ unitary (L2S2 →L[ℂ] L2S2) := by
  have hunit := (planeWaveTotalField3D_lowFreq hX hR hXsub η
    (by rwa [abs_of_pos hk]) 0).1
  exact (scatteringMatrix3D_mem_unitary_of_lossless hk hX hR hXsub hunit hreal).2.2

end LowFreqSMatrix

/-! ## Section 5: Wigner–Smith time-delay operator `Q = -i S* S'` -/

section WignerSmith

/-- **Unitarity forces skew-adjointness of `S* S'`**: in any normed `*`-algebra over `ℝ`, if
`S* S = 1` near `k` and `S` has derivative `S'` at `k`, then `(S* S')* = -(S* S')`. -/
theorem star_mul_deriv_skewAdjoint_of_eventually_unitary {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] {S : ℝ → A} {S' : A}
    {k : ℝ} (hS : HasDerivAt S S' k) (hU : ∀ᶠ κ in 𝓝 k, star (S κ) * S κ = 1) :
    star (star (S k) * S') = -(star (S k) * S') := by
  have hd : HasDerivAt (fun κ => star (S κ) * S κ) (star S' * S k + star (S k) * S') k :=
    hS.star.mul hS
  have h0 : HasDerivAt (fun κ => star (S κ) * S κ) 0 k :=
    (hasDerivAt_const k (1 : A)).congr_of_eventuallyEq hU
  have hsum : star S' * S k + star (S k) * S' = 0 := hd.unique h0
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left hsum

/-- The Wigner–Smith time-delay operator `Q = -i S* S'`. -/
def wignerSmithOp {A : Type*} [Mul A] [Star A] [SMul ℂ A] (S S' : A) : A :=
  (-Complex.I) • (star S * S')

/-- **The Wigner–Smith operator is self-adjoint** whenever `S` is unitary near `k` and
differentiable at `k`. -/
theorem isSelfAdjoint_wignerSmithOp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [StarModule ℂ A] [ContinuousStar A] {S : ℝ → A} {S' : A} {k : ℝ} (hS : HasDerivAt S S' k)
    (hU : ∀ᶠ κ in 𝓝 k, star (S κ) * S κ = 1) :
    IsSelfAdjoint (wignerSmithOp (S k) S') := by
  have hskew := star_mul_deriv_skewAdjoint_of_eventually_unitary hS hU
  unfold IsSelfAdjoint wignerSmithOp
  rw [star_smul, hskew, smul_neg, ← neg_smul]
  congr 1
  simp [Complex.conj_I]

/-- **`S' = i S Q`** when `S S* = 1` at `k`. -/
theorem deriv_eq_I_smul_mul_wignerSmithOp {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    {S S' : A} (hU : S * star S = 1) :
    S' = Complex.I • (S * wignerSmithOp S S') := by
  unfold wignerSmithOp
  rw [mul_smul_comm, smul_smul, ← mul_assoc, hU, one_mul]
  simp [Complex.I_mul_I]

/-- **Wigner–Smith self-adjointness for the nonlinear 3D scattering matrix**: lossless `η`,
`1 - G_κ η` invertible and `κ > 0` for `κ` near `k`, and `κ ↦ S(κ)` differentiable at `k`
(HYPOTHESIS) ⇒ `Q = -i S(k)* S'(k)` is self-adjoint and `S'(k) = i S(k) Q`. -/
theorem scatteringMatrix3D_wignerSmith_isSelfAdjoint {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {k : ℝ} (hnr : ∀ᶠ κ in 𝓝 k, 0 < κ ∧ IsUnit (1 - helmholtzVolumeBilin κ hX hR hXsub η))
    {S' : L2S2 →L[ℂ] L2S2}
    (hS : HasDerivAt (fun κ => scatteringMatrix3D κ hX hR hXsub η) S' k) :
    IsSelfAdjoint (wignerSmithOp (scatteringMatrix3D k hX hR hXsub η) S') ∧
      S' = Complex.I • (scatteringMatrix3D k hX hR hXsub η *
        wignerSmithOp (scatteringMatrix3D k hX hR hXsub η) S') := by
  have hU : ∀ᶠ κ in 𝓝 k, star (scatteringMatrix3D κ hX hR hXsub η) *
      scatteringMatrix3D κ hX hR hXsub η = 1 :=
    hnr.mono fun κ hκ => (scatteringMatrix3D_mem_unitary_of_lossless hκ.1 hX hR hXsub hκ.2
      hreal).1
  obtain ⟨hk, hunit⟩ := hnr.self_of_nhds
  refine ⟨isSelfAdjoint_wignerSmithOp hS hU, deriv_eq_I_smul_mul_wignerSmithOp ?_⟩
  exact (scatteringMatrix3D_mem_unitary_of_lossless hk hX hR hXsub hunit hreal).2.1

/-- **Low-frequency Wigner–Smith**: lossless `η`, `0 < k < lowFreqThreshold R η`, and
`κ ↦ S(κ)` differentiable at `k` (HYPOTHESIS) ⇒ `Q` self-adjoint, `S' = i S Q`. -/
theorem scatteringMatrix3D_wignerSmith_isSelfAdjoint_lowFreq {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {k : ℝ} (hk : 0 < k) (hk0 : k < lowFreqThreshold R η) {S' : L2S2 →L[ℂ] L2S2}
    (hS : HasDerivAt (fun κ => scatteringMatrix3D κ hX hR hXsub η) S' k) :
    IsSelfAdjoint (wignerSmithOp (scatteringMatrix3D k hX hR hXsub η) S') ∧
      S' = Complex.I • (scatteringMatrix3D k hX hR hXsub η *
        wignerSmithOp (scatteringMatrix3D k hX hR hXsub η) S') := by
  refine scatteringMatrix3D_wignerSmith_isSelfAdjoint hX hR hXsub hreal ?_ hS
  filter_upwards [Ioo_mem_nhds hk hk0] with κ hκ
  exact ⟨hκ.1, (planeWaveTotalField3D_lowFreq hX hR hXsub η
    (by rw [abs_of_pos hκ.1]; exact hκ.2.le) 0).1⟩

end WignerSmith

end

end MathlibExt.Analysis.Scattering.LowFreqRayleighResolventAndTimeDelay3DND
