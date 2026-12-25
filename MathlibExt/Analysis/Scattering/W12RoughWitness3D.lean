/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
public import MathlibExt.Analysis.Scattering.RoughJumpWitness3D
public import MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D

/-!
# Rough conductivities covered by the `W^{1,2}` Calderón theorem (RC1 witness rung)

Two explicit conductivities meeting every hypothesis that `calderon_w12_of_traceDecay` puts on
a conductivity (`HabConductivityW12`).

* `betaW_habConductivityW12`: the AH97b background `β = 1 + ψ ‖x‖^{1/2} / 4` (`W^{1,3}`, not
  Lipschitz) is also a `W^{1,2}` conductivity.
* The **oscillating conductivity** `γ = 1 + ψ (1 + sin log ‖x‖) / 8` (`gammaO`), with `ψ` the
  bump `= 1` on `B(0, 1/2)`, support `B(0, 1)`:
  - `gammaO_habConductivityW12`: it is a `W^{1,2}` conductivity, `1 ≤ γ ≤ 5/4`, `γ = 1` off
    `B(0, 1)`, weak gradient `dphiO ∈ L²` (`|∇γ| ~ 1/(8 ‖x‖)` at the origin);
  - `not_habConductivityW13_gammaO`: it is NOT a Haberman `W^{1,3}` conductivity for any weak
    gradient and any constants, so the earlier `W^{1,3}` theorem does not apply to it;
  - `not_exists_continuous_ae_eq_gammaO`: no continuous function equals it a.e. (hence no
    Lipschitz and no `C¹` version, `not_exists_lipschitz_ae_eq_gammaO`,
    `not_exists_C1_ae_eq_gammaO`): the roughness is not an artefact of the representative.
* `calderon_w12_gammaO_nonvacuous`: `calderon_w12_of_traceDecay` applied to `γ₁ = γ₂ = gammaO`
  with an explicit cutoff and frame (the trace-decay input from `w12TraceDecay_self`).
* `calderon_w12_dtn_gammaO`: the unconditional `W^{1,2}` theorem (`calderon_w12`): any `W^{1,2}`
  conductivity with the same box DtN map as `gammaO` equals `gammaO` a.e.; no named input.
  `calderon_w12_dtn_gammaO_nonvacuous`: its hypotheses met with `γ₂ = gammaO`, box side `6`.

Route for `not_habConductivityW13_gammaO`: weak gradients are unique a.e.
(`ae_eq_of_hasWeakGrad_grad`), and `‖dphiO‖³ ≥ (16 ‖x‖)^{-3}` on the shells
`log ‖x‖ ∈ [-2π(k+1) - π/3, -2π(k+1) + π/3]`, each of which contributes the same positive amount
to `∫ ‖dphiO‖³`, so the integral is infinite.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RoughWitness3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `L³` with bounded support is `L²`; the AH97b background -/

theorem memLp_two_of_memLp_three {d : R3 → R3} {R : ℝ} (h3 : MemLp d 3 volume)
    (hout : ∀ x, R < ‖x‖ → d x = 0) : MemLp d 2 volume := by
  have he : d = (closedBall (0 : R3) R).indicator d := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact hout x (by simpa [mem_closedBall_zero_iff] using hx)
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  rw [he, memLp_indicator_iff_restrict isClosed_closedBall.measurableSet.nullMeasurableSet]
  exact (h3.restrict _).mono_exponent (by norm_num)

/-- The AH97b rough background is a `W^{1,2}` conductivity. -/
theorem betaW_habConductivityW12 : HabConductivityW12 betaW dphiW 1 (5 / 4) 1 where
  meas := betaW_habConductivityW13.meas
  meas_grad := betaW_habConductivityW13.meas_grad
  pos := one_pos
  lower := betaW_habConductivityW13.lower
  upper := betaW_habConductivityW13.upper
  out := betaW_habConductivityW13.out
  out_grad := betaW_habConductivityW13.out_grad
  grad2 := memLp_two_of_memLp_three memLp_dphiW betaW_habConductivityW13.out_grad
  weak := betaW_habConductivityW13.weak

/-! ## Section 2: the oscillating conductivity -/

/-- The smoothed phase `L_δ(x) = log (‖x‖² + δ) / 2` (`= log ‖x‖` at `δ = 0`). -/
def phaseD (δ : ℝ) (x : R3) : ℝ := Real.log (‖x‖ ^ 2 + δ) / 2

/-- `φ_δ(x) = ψ(x) (1 + sin L_δ(x)) / 8`. -/
def phiOD (δ : ℝ) (x : R3) : ℝ := psiW x * (1 + Real.sin (phaseD δ x)) / 8

/-- `φ(x) = ψ(x) (1 + sin log ‖x‖) / 8`. -/
def phiO : R3 → ℝ := phiOD 0

/-- **The oscillating conductivity** `γ = 1 + ψ (1 + sin log ‖x‖) / 8`. -/
def gammaO (x : R3) : ℝ := 1 + phiO x

/-- The weak gradient of `φ` (and of `γ`). -/
def dphiO (x : R3) : R3 :=
  (1 / 8 : ℝ) • ((1 + Real.sin (phaseD 0 x)) • gradient psiW x +
    (psiW x * Real.cos (phaseD 0 x) * (‖x‖ ^ 2)⁻¹) • x)

theorem phaseD_zero (x : R3) : phaseD 0 x = Real.log ‖x‖ := by
  rw [phaseD, add_zero, Real.log_pow]; push_cast; ring

theorem gammaO_apply (x : R3) :
    gammaO x = 1 + psiW x * (1 + Real.sin (Real.log ‖x‖)) / 8 := by
  rw [gammaO, phiO, phiOD, phaseD_zero]

theorem phiOD_nonneg (δ : ℝ) (x : R3) : 0 ≤ phiOD δ x := by
  unfold phiOD
  have := psiW_nonneg x
  have := Real.neg_one_le_sin (phaseD δ x)
  have : 0 ≤ 1 + Real.sin (phaseD δ x) := by linarith
  positivity

theorem phiOD_le (δ : ℝ) (x : R3) : phiOD δ x ≤ 1 / 4 := by
  unfold phiOD
  have h1 := psiW_nonneg x
  have h2 := psiW_le_one x
  have h3 := Real.sin_le_one (phaseD δ x)
  have h4 := Real.neg_one_le_sin (phaseD δ x)
  nlinarith [mul_le_mul h2 (show 1 + Real.sin (phaseD δ x) ≤ 2 by linarith)
    (by linarith) zero_le_one]

theorem abs_phiOD_le (δ : ℝ) (x : R3) : |phiOD δ x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [phiOD_nonneg δ x, phiOD_le δ x]

theorem phiOD_eq_zero {δ : ℝ} {x : R3} (hx : 1 ≤ ‖x‖) : phiOD δ x = 0 := by
  simp [phiOD, psiW_eq_zero hx]

/-! ### Smoothness and the derivative of the smoothed function -/

theorem hasFDerivAt_phaseD {δ : ℝ} (hδ : 0 < δ) (x : R3) :
    HasFDerivAt (phaseD δ) ((2 : ℝ)⁻¹ • ((‖x‖ ^ 2 + δ)⁻¹ • (2 • innerSL ℝ x))) x := by
  have hpos : ‖x‖ ^ 2 + δ ≠ 0 := by positivity
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const δ).log hpos
  have h2 := h1.mul_const (2⁻¹ : ℝ)
  have e : phaseD δ = fun y => Real.log (‖y‖ ^ 2 + δ) * 2⁻¹ := by
    funext y; simp [phaseD, div_eq_mul_inv]
  rw [e]
  convert h2 using 1

theorem fderiv_phaseD_apply {δ : ℝ} (hδ : 0 < δ) (x v : R3) :
    fderiv ℝ (phaseD δ) x v = (‖x‖ ^ 2 + δ)⁻¹ * ⟪x, v⟫ := by
  rw [(hasFDerivAt_phaseD hδ x).fderiv]
  simp
  ring

theorem contDiff_phaseD {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (phaseD δ) := by
  unfold phaseD
  exact ((contDiff_norm_sq ℝ |>.add contDiff_const).log fun y => by positivity).div_const _

theorem contDiff_phiOD {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (phiOD δ) := by
  unfold phiOD
  exact (psiW.contDiff.mul
    (contDiff_const.add (Real.contDiff_sin.comp (contDiff_phaseD hδ)))).div_const _

theorem fderiv_phiOD_apply {δ : ℝ} (hδ : 0 < δ) (x v : R3) :
    fderiv ℝ (phiOD δ) x v = (1 / 8 : ℝ) * ((1 + Real.sin (phaseD δ x)) * fderiv ℝ psiW x v +
      psiW x * Real.cos (phaseD δ x) * (‖x‖ ^ 2 + δ)⁻¹ * ⟪x, v⟫) := by
  have hL := hasFDerivAt_phaseD hδ x
  have hS := (hL.sin).const_add 1
  have hψ := ((psiW.contDiff (n := 1)).differentiable (by norm_num) x).hasFDerivAt
  have h := (hψ.mul hS).mul_const (8⁻¹ : ℝ)
  have e : phiOD δ = fun y => psiW y * (1 + Real.sin (phaseD δ y)) * 8⁻¹ := by
    funext y; simp [phiOD, div_eq_mul_inv]
  rw [e]
  have e2 : (fun y => psiW y * (1 + Real.sin (phaseD δ y)) * 8⁻¹) =
      fun y => (⇑psiW * fun x => 1 + Real.sin (phaseD δ x)) y * 8⁻¹ := rfl
  rw [e2, h.fderiv]
  simp
  ring

/-! ### Pointwise bounds -/

/-- `(‖x‖² + δ)⁻¹ |⟨x, v⟩| ≤ ‖x‖^{-1} ‖v‖`. -/
theorem inv_inner_le (x v : R3) {δ : ℝ} (hδ : 0 ≤ δ) :
    (‖x‖ ^ 2 + δ)⁻¹ * |⟪x, v⟫| ≤ ‖x‖ ^ (-1 : ℝ) * ‖v‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Real.rpow_neg_one]
  have h1 : (‖x‖ ^ 2 + δ)⁻¹ ≤ (‖x‖ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  calc (‖x‖ ^ 2 + δ)⁻¹ * |⟪x, v⟫| ≤ (‖x‖ ^ 2)⁻¹ * (‖x‖ * ‖v‖) :=
        mul_le_mul h1 (abs_real_inner_le_norm x v) (abs_nonneg _) (by positivity)
    _ = ‖x‖⁻¹ * ‖v‖ := by field_simp

theorem inner_dphiO (x v : R3) :
    ⟪dphiO x, v⟫ = (1 / 8 : ℝ) * ((1 + Real.sin (phaseD 0 x)) * fderiv ℝ psiW x v +
      psiW x * Real.cos (phaseD 0 x) * (‖x‖ ^ 2 + 0)⁻¹ * ⟪x, v⟫) := by
  simp only [dphiO, real_inner_smul_left, inner_add_left, inner_gradient, add_zero]

/-! ### The smoothing parameter and the limits -/

theorem tendsto_phaseD {x : R3} (hx : x ≠ 0) :
    Tendsto (fun n => phaseD (δn n) x) atTop (𝓝 (phaseD 0 x)) := by
  have hpos : ‖x‖ ^ 2 + 0 ≠ 0 := by rw [add_zero]; positivity
  exact (((Real.continuousAt_log hpos).tendsto).comp
    (tendsto_const_nhds.add tendsto_δn)).div_const 2

theorem tendsto_inv_sq {x : R3} (hx : x ≠ 0) :
    Tendsto (fun n => (‖x‖ ^ 2 + δn n)⁻¹) atTop (𝓝 (‖x‖ ^ 2 + 0)⁻¹) := by
  have hpos : ‖x‖ ^ 2 + 0 ≠ 0 := by rw [add_zero]; positivity
  exact (tendsto_const_nhds.add tendsto_δn).inv₀ hpos

theorem ae_ne_zero : ∀ᵐ x : R3 ∂volume, x ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : R3))

theorem locallyIntegrable_rpow_neg_one :
    LocallyIntegrable (fun x : R3 => ‖x‖ ^ (-1 : ℝ)) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
    (Eventually.of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

/-! ### The weak gradient -/

theorem hasWeakGrad_phiO : HasWeakGrad phiO dphiO := by
  intro g hg hgc v
  have hg1 : Continuous fun x => fderiv ℝ g x v := continuous_fderiv_apply hg v
  have hg1c : HasCompactSupport fun x => fderiv ℝ g x v := hasCompactSupport_fderiv_apply hgc v
  have hgint : Integrable (fun x => fderiv ℝ g x v) volume :=
    hg1.integrable_of_hasCompactSupport hg1c
  have hψ1 : Continuous fun x => fderiv ℝ psiW x v :=
    (psiW.contDiff (n := 1)).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hn : ∀ n, ∫ x, phiOD (δn n) x * fderiv ℝ g x v =
      -∫ x, fderiv ℝ (phiOD (δn n)) x v * g x := fun n => by
    have := hasWeakGrad_of_C1 (contDiff_phiOD (δn_pos n)) (psiW.hasCompactSupport.mono
      fun y hy => by intro h; apply hy; simp [phiOD, h]) g hg hgc v
    simpa only [inner_gradient] using this
  -- the left sides
  have hL : Tendsto (fun n => ∫ x, phiOD (δn n) x * fderiv ℝ g x v) atTop
      (𝓝 (∫ x, phiO x * fderiv ℝ g x v)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |fderiv ℝ g x v|)
      (fun n => ((contDiff_phiOD (δn_pos n)).continuous.mul hg1).aestronglyMeasurable)
      hgint.abs (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_phiOD_le _ x)
    · filter_upwards [ae_ne_zero] with x hx
      refine Tendsto.mul_const _ ?_
      exact ((((Real.continuous_sin.tendsto _).comp (tendsto_phaseD hx)).const_add 1).const_mul
        (psiW x)).div_const 8
  -- the right sides
  have hR : Tendsto (fun n => ∫ x, fderiv ℝ (phiOD (δn n)) x v * g x) atTop
      (𝓝 (∫ x, ⟪dphiO x, v⟫ * g x)) := by
    have hB : Integrable (fun x => (1 / 8 : ℝ) * (2 * |fderiv ℝ psiW x v| * |g x| +
        ‖v‖ * (‖x‖ ^ (-1 : ℝ) * |g x|))) volume := by
      have h1 : Integrable (fun x => |fderiv ℝ psiW x v| * |g x|) volume :=
        (hψ1.abs.mul hg.continuous.abs).integrable_of_hasCompactSupport hgc.norm.mul_left
      have h2 : Integrable (fun x => |g x| • ‖x‖ ^ (-1 : ℝ)) volume :=
        locallyIntegrable_rpow_neg_one.integrable_smul_left_of_hasCompactSupport
          hg.continuous.abs hgc.norm
      refine (((h1.const_mul 2).add (h2.const_mul ‖v‖)).const_mul (1 / 8)).congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, smul_eq_mul]; ring
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ?_) hB (fun n => Eventually.of_forall fun x => ?_) ?_
    · exact (((contDiff_phiOD (δn_pos n)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const |>.mul hg.continuous).aestronglyMeasurable
    · rw [fderiv_phiOD_apply (δn_pos n), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      set s := Real.sin (phaseD (δn n) x)
      set c := Real.cos (phaseD (δn n) x)
      have hs1 := Real.sin_le_one (phaseD (δn n) x)
      have hs2 := Real.neg_one_le_sin (phaseD (δn n) x)
      have hc := Real.abs_cos_le_one (phaseD (δn n) x)
      have hq : 0 ≤ (‖x‖ ^ 2 + δn n)⁻¹ := by have := δn_pos n; positivity
      have hI := inv_inner_le x v (δn_pos n).le
      have hgx := abs_nonneg (g x)
      have hψ0 := psiW_nonneg x
      have hψ1' := psiW_le_one x
      have hA : |(1 + s) * fderiv ℝ psiW x v| ≤ 2 * |fderiv ℝ psiW x v| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hC : |psiW x * c * (‖x‖ ^ 2 + δn n)⁻¹ * ⟪x, v⟫| ≤ ‖x‖ ^ (-1 : ℝ) * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hψ0, abs_of_nonneg hq]
        have h0 : 0 ≤ (‖x‖ ^ 2 + δn n)⁻¹ * |⟪x, v⟫| := mul_nonneg hq (abs_nonneg _)
        calc psiW x * |c| * (‖x‖ ^ 2 + δn n)⁻¹ * |⟪x, v⟫|
            = (psiW x * |c|) * ((‖x‖ ^ 2 + δn n)⁻¹ * |⟪x, v⟫|) := by ring
          _ ≤ 1 * ((‖x‖ ^ 2 + δn n)⁻¹ * |⟪x, v⟫|) :=
            mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg c]) h0
          _ ≤ ‖x‖ ^ (-1 : ℝ) * ‖v‖ := by rw [one_mul]; exact hI
      calc |(1 / 8 : ℝ) * ((1 + s) * fderiv ℝ psiW x v +
            psiW x * c * (‖x‖ ^ 2 + δn n)⁻¹ * ⟪x, v⟫)| * |g x|
          ≤ (1 / 8 : ℝ) * (2 * |fderiv ℝ psiW x v| + ‖x‖ ^ (-1 : ℝ) * ‖v‖) * |g x| := by
            refine mul_le_mul_of_nonneg_right ?_ hgx
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hC))
              (by norm_num)
        _ = (1 / 8 : ℝ) * (2 * |fderiv ℝ psiW x v| * |g x| +
            ‖v‖ * (‖x‖ ^ (-1 : ℝ) * |g x|)) := by ring
    · filter_upwards [ae_ne_zero] with x hx
      simp only [fderiv_phiOD_apply (δn_pos _), inner_dphiO]
      refine Tendsto.mul_const _ (Tendsto.const_mul _ (Tendsto.add
        ((((Real.continuous_sin.tendsto _).comp (tendsto_phaseD hx)).const_add 1).mul_const _) ?_))
      exact ((((Real.continuous_cos.tendsto _).comp (tendsto_phaseD hx)).const_mul _).mul
        (tendsto_inv_sq hx)).mul_const _
  exact tendsto_nhds_unique (hL.congr hn) hR.neg

theorem measurable_phiO : Measurable phiO := by
  have hψ := psiW.continuous.measurable
  unfold phiO phiOD phaseD
  fun_prop

theorem hasWeakGrad_gammaO : HasWeakGrad gammaO dphiO := by
  intro g hg hgc v
  have hg1 : Continuous fun x => fderiv ℝ g x v := continuous_fderiv_apply hg v
  have hg1c : HasCompactSupport fun x => fderiv ℝ g x v := hasCompactSupport_fderiv_apply hgc v
  have h0 := integral_fderiv_apply_eq_zero hg hgc v
  have hφ := hasWeakGrad_phiO g hg hgc v
  have hA : Integrable (fun x => fderiv ℝ g x v) volume := hg1.integrable_of_hasCompactSupport hg1c
  have hB : Integrable (fun x => phiO x * fderiv ℝ g x v) volume := by
    refine hA.bdd_mul (c := 1) measurable_phiO.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact abs_phiOD_le 0 x
  simp only [gammaO, add_mul, one_mul]
  rw [integral_add hA hB, h0, zero_add, hφ]

/-! ### `∇γ ∈ L²` and the conductivity bounds -/

theorem measurable_dphiO : Measurable dphiO := by
  have hg := continuous_gradient_psiW.measurable
  have hψ := psiW.continuous.measurable
  unfold dphiO phaseD
  fun_prop

theorem fderiv_psiW_eq_zero_of_lt {x : R3} (hx : ‖x‖ < 1 / 2) : fderiv ℝ psiW x = 0 := by
  have h : (psiW : R3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact psiW_eq_one (mem_ball_zero_iff.mp hy).le
  rw [h.fderiv_eq]; simp

theorem gradient_psiW_eq_zero_of_lt {x : R3} (hx : ‖x‖ < 1 / 2) : gradient psiW x = 0 := by
  simp [gradient, fderiv_psiW_eq_zero_of_lt hx]

theorem dphiO_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : dphiO x = 0 := by
  simp [dphiO, gradient_psiW_eq_zero hx, psiW_eq_zero hx]

theorem norm_dphiO_le {G : ℝ} (hG : ∀ x, ‖gradient psiW x‖ ≤ G) (x : R3) :
    ‖dphiO x‖ ≤ (1 / 8) * (2 * G + 1) * ‖x‖ ^ (-1 : ℝ) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [show dphiO 0 = 0 by simp [dphiO, gradient_psiW_eq_zero_of_lt (x := (0 : R3)) (by simp)],
      norm_zero]
    positivity
  by_cases hx1 : 1 ≤ ‖x‖
  · rw [dphiO_eq_zero hx1, norm_zero]; positivity
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hle : 1 ≤ ‖x‖ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact one_le_inv₀ hn |>.mpr (not_le.mp hx1).le
  have hpos : 0 ≤ ‖x‖ ^ (-1 : ℝ) := by positivity
  have hs1 := Real.sin_le_one (phaseD 0 x)
  have hs2 := Real.neg_one_le_sin (phaseD 0 x)
  have hc := Real.abs_cos_le_one (phaseD 0 x)
  unfold dphiO
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have hA : ‖(1 + Real.sin (phaseD 0 x)) • gradient psiW x‖ ≤ 2 * G * ‖x‖ ^ (-1 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [hG x, norm_nonneg (gradient psiW x)]
  have hB : ‖(psiW x * Real.cos (phaseD 0 x) * (‖x‖ ^ 2)⁻¹) • x‖ ≤ ‖x‖ ^ (-1 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (psiW_nonneg x),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖x‖ ^ 2)⁻¹), Real.rpow_neg_one]
    have e : (‖x‖ ^ 2)⁻¹ * ‖x‖ = ‖x‖⁻¹ := by field_simp
    calc psiW x * |Real.cos (phaseD 0 x)| * (‖x‖ ^ 2)⁻¹ * ‖x‖
        = (psiW x * |Real.cos (phaseD 0 x)|) * ((‖x‖ ^ 2)⁻¹ * ‖x‖) := by ring
      _ ≤ 1 * ‖x‖⁻¹ := by
          rw [e]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [psiW_nonneg x, psiW_le_one x, abs_nonneg (Real.cos (phaseD 0 x))])
            (by positivity)
      _ = ‖x‖⁻¹ := one_mul _
  nlinarith [norm_add_le ((1 + Real.sin (phaseD 0 x)) • gradient psiW x)
    ((psiW x * Real.cos (phaseD 0 x) * (‖x‖ ^ 2)⁻¹) • x)]

theorem memLp_dphiO : MemLp dphiO 2 volume := by
  obtain ⟨G, hG⟩ := exists_bound_gradient_psiW
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set C := (1 / 8) * (2 * G + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  have hmeas : AEStronglyMeasurable dphiO volume := measurable_dphiO.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (by norm_num) (by simp)]
  have hball : IntegrableOn (fun x => ‖dphiO x‖ ^ ((2 : ENNReal).toReal)) (ball (0 : R3) 1)
      volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C ^ 2) (α := 2) (by simp)
      (by simp; norm_num) (Eventually.of_forall fun x => ?_)
      ((measurable_dphiO.norm.pow_const _).aestronglyMeasurable)
    have h2 : ((2 : ENNReal).toReal) = (2 : ℕ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h2, Real.rpow_natCast]
    have hx := norm_dphiO_le hG x
    calc ‖dphiO x‖ ^ 2 ≤ (C * ‖x‖ ^ (-1 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = C ^ 2 * ‖x‖ ^ (-2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-1 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
          norm_num
  refine hball.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [mem_ball_zero_iff, not_lt] at hx
  rw [dphiO_eq_zero hx, norm_zero, Real.zero_rpow (by simp)]

/-- **The oscillating conductivity is a `W^{1,2}` conductivity.** -/
theorem gammaO_habConductivityW12 : HabConductivityW12 gammaO dphiO 1 (5 / 4) 1 where
  meas := measurable_const.add measurable_phiO
  meas_grad := measurable_dphiO
  pos := one_pos
  lower := fun x => by simp only [gammaO, phiO]; linarith [phiOD_nonneg 0 x]
  upper := fun x => by simp only [gammaO, phiO]; linarith [phiOD_le 0 x]
  out := fun x hx => by simp [gammaO, phiO, phiOD_eq_zero hx.le]
  out_grad := fun x hx => dphiO_eq_zero hx.le
  grad2 := memLp_dphiO
  weak := hasWeakGrad_gammaO

/-! ## Section 3: weak gradients are unique, and `γ` is not `W^{1,3}` -/

/-- **Weak gradients are unique a.e.** (for `Lᵖ` gradients, `p ≥ 1`). -/
theorem ae_eq_of_hasWeakGrad_grad {f : R3 → ℝ} {a b : R3 → R3} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (ha : HasWeakGrad f a) (hb : HasWeakGrad f b) (hap : MemLp a p volume)
    (hbq : MemLp b q volume) : a =ᵐ[volume] b := by
  have hcoord : ∀ i : Fin 3, ∀ᵐ x ∂volume,
      (fun x => ⟪a x, EuclideanSpace.single i 1⟫ - ⟪b x, EuclideanSpace.single i 1⟫) x = 0 := by
    intro i
    set v : R3 := EuclideanSpace.single i 1
    have hA : LocallyIntegrable (fun x => ⟪a x, v⟫) volume :=
      (hap.inner_const v).locallyIntegrable hp
    have hB : LocallyIntegrable (fun x => ⟪b x, v⟫) volume :=
      (hbq.inner_const v).locallyIntegrable hq
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hA.sub hB) fun g hg hgc => ?_
    have h1 := ha g hg hgc v
    have h2 := hb g hg hgc v
    have iA : Integrable (fun x => g x • ⟪a x, v⟫) volume :=
      hA.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
    have iB : Integrable (fun x => g x • ⟪b x, v⟫) volume :=
      hB.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
    have e : (fun x => g x • (fun x => ⟪a x, v⟫ - ⟪b x, v⟫) x) =
        fun x => g x • ⟪a x, v⟫ - g x • ⟪b x, v⟫ := by
      funext x; simp only [smul_sub]
    rw [e, integral_sub iA iB]
    have eA : ∫ x, g x • ⟪a x, v⟫ = ∫ x, ⟪a x, v⟫ * g x := by
      congr 1; funext x; rw [smul_eq_mul, mul_comm]
    have eB : ∫ x, g x • ⟪b x, v⟫ = ∫ x, ⟪b x, v⟫ * g x := by
      congr 1; funext x; rw [smul_eq_mul, mul_comm]
    rw [eA, eB]
    linarith
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  ext i
  have := hx i
  simp only [EuclideanSpace.inner_single_right, one_mul] at this
  simpa [sub_eq_zero] using this

/-- The shell `exp a ≤ ‖x‖ ≤ exp b`. -/
def shell (a b : ℝ) : Set R3 := {x | Real.exp a ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp b}

theorem shell_eq (a b : ℝ) :
    shell a b = closedBall (0 : R3) (Real.exp b) \ ball 0 (Real.exp a) := by
  ext x; simp [shell, and_comm]

theorem measurableSet_shell (a b : ℝ) : MeasurableSet (shell a b) := by
  rw [shell_eq]; exact measurableSet_closedBall.diff measurableSet_ball

theorem volume_shell {a b : ℝ} (hab : a ≤ b) :
    volume (shell a b) =
      ENNReal.ofReal (Real.exp b ^ 3 - Real.exp a ^ 3) * volume (ball (0 : R3) 1) := by
  have hsub : ball (0 : R3) (Real.exp a) ⊆ closedBall 0 (Real.exp b) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (Real.exp_le_exp.mpr hab))
  rw [shell_eq, measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall _ _ (Real.exp_pos b).le,
    Measure.addHaar_ball _ _ (Real.exp_pos a).le,
    finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (by positivity)]

theorem volume_shell_pos {a b : ℝ} (hab : a < b) : volume (shell a b) ≠ 0 := by
  rw [volume_shell hab.le]
  refine mul_ne_zero ?_ (measure_ball_pos volume (0 : R3) one_pos).ne'
  rw [ENNReal.ofReal_ne_zero_iff, sub_pos]
  exact pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hab) (Real.exp_pos a).le (by norm_num)

theorem norm_pos_of_mem_shell {a b : ℝ} {x : R3} (hx : x ∈ shell a b) : 0 < ‖x‖ :=
  (Real.exp_pos a).trans_le hx.1

theorem log_mem_of_mem_shell {a b : ℝ} {x : R3} (hx : x ∈ shell a b) :
    a ≤ Real.log ‖x‖ ∧ Real.log ‖x‖ ≤ b := by
  have hn := norm_pos_of_mem_shell hx
  exact ⟨(Real.le_log_iff_exp_le hn).mpr hx.1, (Real.log_le_iff_le_exp hn).mpr hx.2⟩

theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  norm_num at this ⊢; linarith

theorem norm_lt_half_of_mem_shell {a b : ℝ} (hb : b ≤ -1) {x : R3} (hx : x ∈ shell a b) :
    ‖x‖ < 1 / 2 :=
  hx.2.trans_lt ((Real.exp_le_exp.mpr hb).trans_lt exp_neg_one_lt_half)

/-- `cos t ≥ 1/2` within `π/3` of a multiple of `2π`. -/
theorem half_le_cos {t : ℝ} (m : ℤ) (h : |t - m * (2 * Real.pi)| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos t := by
  have e : Real.cos t = Real.cos |t - m * (2 * Real.pi)| := by
    rw [Real.cos_abs, ← Real.cos_add_int_mul_two_pi (t - m * (2 * Real.pi)) m]; ring_nf
  rw [e, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h

/-- The centre `-2π(k+1)` of the `k`-th shell. -/
def cK (k : ℕ) : ℝ := -(2 * Real.pi) * ((k : ℝ) + 1)

theorem cK_eq (k : ℕ) : cK k = ((-((k : ℤ) + 1) : ℤ) : ℝ) * (2 * Real.pi) := by
  unfold cK; push_cast; ring

theorem cK_le (k : ℕ) : cK k ≤ -(2 * Real.pi) := by
  unfold cK; have := Real.pi_pos; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- The `k`-th shell, `log ‖x‖ ∈ [cK k - π/3, cK k + π/3]`. -/
def shellK (k : ℕ) : Set R3 := shell (cK k - Real.pi / 3) (cK k + Real.pi / 3)

theorem shellK_b_le (k : ℕ) : cK k + Real.pi / 3 ≤ -1 := by
  linarith [cK_le k, Real.pi_gt_three]

theorem norm_dphiO_ge {k : ℕ} {x : R3} (hx : x ∈ shellK k) :
    1 / (16 * Real.exp (cK k + Real.pi / 3)) ≤ ‖dphiO x‖ := by
  have hn := norm_pos_of_mem_shell hx
  have hh := norm_lt_half_of_mem_shell (shellK_b_le k) hx
  have hlog := log_mem_of_mem_shell hx
  have hcos : 1 / 2 ≤ Real.cos (phaseD 0 x) := by
    rw [phaseD_zero]
    refine half_le_cos (-((k : ℤ) + 1)) ?_
    rw [← cK_eq, abs_le]; constructor <;> linarith
  have e : dphiO x = ((1 / 8 : ℝ) * (Real.cos (phaseD 0 x) * (‖x‖ ^ 2)⁻¹)) • x := by
    simp only [dphiO, gradient_psiW_eq_zero_of_lt hh, psiW_eq_one hh.le, smul_zero, zero_add,
      one_mul, smul_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖x‖ ≤ Real.exp (cK k + Real.pi / 3) := hx.2
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 8 : ℝ) * (Real.cos (phaseD 0 x) * (‖x‖ ^ 2)⁻¹) * ‖x‖ * (16 * ‖x‖) =
      2 * Real.cos (phaseD 0 x) := by field_simp; norm_num
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity :
    (0 : ℝ) ≤ (1 / 8 : ℝ) * (Real.cos (phaseD 0 x) * (‖x‖ ^ 2)⁻¹) * ‖x‖ * 16)]

theorem shellK_disjoint_of_lt {k l : ℕ} (hkl : k < l) {x : R3} (hk : x ∈ shellK k)
    (hl : x ∈ shellK l) : False := by
  have h1 := log_mem_of_mem_shell hk
  have h2 := log_mem_of_mem_shell hl
  have : cK l ≤ cK k - 2 * Real.pi := by
    unfold cK
    have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    nlinarith [Real.pi_pos]
  linarith [Real.pi_pos]

theorem pairwise_disjoint_shellK : Pairwise (Function.onFun Disjoint shellK) := by
  intro k l hkl
  rw [Function.onFun, Set.disjoint_left]
  intro x hk hl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact shellK_disjoint_of_lt h hk hl
  · exact shellK_disjoint_of_lt h hl hk

/-- Each shell contributes the same amount to `∫ ‖dphiO‖³`. -/
theorem shellK_contribution (k : ℕ) :
    ENNReal.ofReal ((1 - Real.exp (-(2 * Real.pi))) / 4096) * volume (ball (0 : R3) 1) ≤
      ∫⁻ x in shellK k, ENNReal.ofReal (‖dphiO x‖ ^ (3 : ℝ)) := by
  set b := cK k + Real.pi / 3
  set a := cK k - Real.pi / 3
  have hab : a ≤ b := by simp only [a, b]; linarith [Real.pi_pos]
  have hea : Real.exp a = Real.exp b * Real.exp (-(2 * Real.pi / 3)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlow : ∀ x ∈ shellK k, ENNReal.ofReal ((1 / (16 * Real.exp b)) ^ 3) ≤
      ENNReal.ofReal (‖dphiO x‖ ^ (3 : ℝ)) := fun x hx => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (norm_dphiO_ge hx) 3
  calc ENNReal.ofReal ((1 - Real.exp (-(2 * Real.pi))) / 4096) * volume (ball (0 : R3) 1)
      = ENNReal.ofReal ((1 / (16 * Real.exp b)) ^ 3) * volume (shellK k) := by
        rw [shellK, volume_shell hab, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [hea, mul_pow, show Real.exp (-(2 * Real.pi)) = Real.exp (-(2 * Real.pi / 3)) ^ 3 by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
        have := Real.exp_pos b
        field_simp
        ring
    _ = ∫⁻ x in shellK k, ENNReal.ofReal ((1 / (16 * Real.exp b)) ^ 3) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in shellK k, ENNReal.ofReal (‖dphiO x‖ ^ (3 : ℝ)) :=
        setLIntegral_mono ((measurable_dphiO.norm.pow_const _).ennreal_ofReal) hlow

/-- **`∇γ ∉ L³`.** -/
theorem not_memLp_dphiO_three : ¬ MemLp dphiO 3 volume := by
  intro h
  have hmeas : AEStronglyMeasurable dphiO volume := measurable_dphiO.aestronglyMeasurable
  have hint := (integrable_norm_rpow_iff hmeas (by norm_num) (by simp)).mpr h
  have hfin := hint.lintegral_lt_top
  have h3 : ((3 : ℝ≥0∞).toReal) = 3 := by simp
  rw [h3] at hfin
  have hC : ENNReal.ofReal ((1 - Real.exp (-(2 * Real.pi))) / 4096) * volume (ball (0 : R3) 1)
      ≠ 0 := by
    refine mul_ne_zero ?_ (measure_ball_pos volume (0 : R3) one_pos).ne'
    rw [ENNReal.ofReal_ne_zero_iff]
    have : Real.exp (-(2 * Real.pi)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    linarith
  have htop : ∑' _k : ℕ, ENNReal.ofReal ((1 - Real.exp (-(2 * Real.pi))) / 4096) *
      volume (ball (0 : R3) 1) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hC
  have hle : ∑' _k : ℕ, ENNReal.ofReal ((1 - Real.exp (-(2 * Real.pi))) / 4096) *
      volume (ball (0 : R3) 1) ≤ ∫⁻ x, ENNReal.ofReal (‖dphiO x‖ ^ (3 : ℝ)) :=
    calc _ ≤ ∑' k, ∫⁻ x in shellK k, ENNReal.ofReal (‖dphiO x‖ ^ (3 : ℝ)) :=
          tsum_le_tsum shellK_contribution
      _ = ∫⁻ x in ⋃ k, shellK k, ENNReal.ofReal (‖dphiO x‖ ^ (3 : ℝ)) :=
          (lintegral_iUnion (fun k => measurableSet_shell _ _) pairwise_disjoint_shellK _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [htop] at hle
  exact absurd (top_le_iff.mp hle) hfin.ne

/-- **The oscillating conductivity is not a `W^{1,3}` conductivity**, for any weak gradient and
any constants: the `W^{1,3}` Calderón theorem does not apply to it. -/
theorem not_habConductivityW13_gammaO (d : R3 → R3) (c C R : ℝ) :
    ¬ HabConductivityW13 gammaO d c C R := by
  intro h
  have hae : d =ᵐ[volume] dphiO :=
    ae_eq_of_hasWeakGrad_grad (p := 3) (q := 2) (by norm_num) (by norm_num) h.weak
      hasWeakGrad_gammaO h.grad3 memLp_dphiO
  exact not_memLp_dphiO_three (h.grad3.ae_eq hae)

/-! ## Section 4: no continuous version -/

theorem exists_eq_of_ae_eq {g : R3 → ℝ} (h : g =ᵐ[volume] gammaO) {S : Set R3}
    (hS : volume S ≠ 0) : ∃ x ∈ S, g x = gammaO x := by
  by_contra hne
  push Not at hne
  exact hS (measure_mono_null (fun x hx => hne x hx) (ae_iff.mp h))

theorem gammaO_ge_of_mem {k : ℕ} {x : R3}
    (hx : x ∈ shell (cK k + Real.pi / 2 - Real.pi / 3) (cK k + Real.pi / 2 + Real.pi / 3)) :
    1 + 3 / 16 ≤ gammaO x := by
  have hh := norm_lt_half_of_mem_shell (by linarith [cK_le k, Real.pi_gt_three]) hx
  have hlog := log_mem_of_mem_shell hx
  have hs : 1 / 2 ≤ Real.sin (Real.log ‖x‖) := by
    rw [← Real.cos_sub_pi_div_two]
    refine half_le_cos (-((k : ℤ) + 1)) ?_
    rw [← cK_eq, abs_le]; constructor <;> linarith
  rw [gammaO_apply, psiW_eq_one hh.le]; linarith

theorem gammaO_le_of_mem {k : ℕ} {x : R3}
    (hx : x ∈ shell (cK k - Real.pi / 2 - Real.pi / 3) (cK k - Real.pi / 2 + Real.pi / 3)) :
    gammaO x ≤ 1 + 1 / 16 := by
  have hh := norm_lt_half_of_mem_shell (by linarith [cK_le k, Real.pi_gt_three]) hx
  have hlog := log_mem_of_mem_shell hx
  have hs : 1 / 2 ≤ -Real.sin (Real.log ‖x‖) := by
    rw [← Real.cos_add_pi_div_two]
    refine half_le_cos (-((k : ℤ) + 1)) ?_
    rw [← cK_eq, abs_le]; constructor <;> linarith
  rw [gammaO_apply, psiW_eq_one hh.le]; linarith

/-- **No continuous function equals the oscillating conductivity a.e.** -/
theorem not_exists_continuous_ae_eq_gammaO :
    ¬ ∃ g : R3 → ℝ, Continuous g ∧ g =ᵐ[volume] gammaO := by
  rintro ⟨g, hg, hae⟩
  obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hg 0 (1 / 32) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (-Real.log r)
  have htop : cK k + Real.pi / 2 + Real.pi / 3 < Real.log r := by
    unfold cK
    have := Real.pi_gt_three
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hsmall : ∀ {a b : ℝ}, b ≤ cK k + Real.pi / 2 + Real.pi / 3 → ∀ x ∈ shell a b,
      dist x 0 < r := fun {a b} hb x hx => by
    rw [dist_zero_right]
    calc ‖x‖ ≤ Real.exp b := hx.2
      _ < Real.exp (Real.log r) := Real.exp_lt_exp.mpr (by linarith)
      _ = r := Real.exp_log hr
  obtain ⟨p, hp, hgp⟩ := exists_eq_of_ae_eq hae (volume_shell_pos
    (show cK k + Real.pi / 2 - Real.pi / 3 < cK k + Real.pi / 2 + Real.pi / 3 by
      linarith [Real.pi_pos]))
  obtain ⟨q, hq, hgq⟩ := exists_eq_of_ae_eq hae (volume_shell_pos
    (show cK k - Real.pi / 2 - Real.pi / 3 < cK k - Real.pi / 2 + Real.pi / 3 by
      linarith [Real.pi_pos]))
  have h1 := hball p (hsmall le_rfl p hp)
  have h2 := hball q (hsmall (by linarith [Real.pi_pos]) q hq)
  rw [Real.dist_eq] at h1 h2
  have hp' := gammaO_ge_of_mem hp
  have hq' := gammaO_le_of_mem hq
  rw [abs_lt] at h1 h2
  linarith

theorem not_exists_lipschitz_ae_eq_gammaO :
    ¬ ∃ (g : R3 → ℝ) (K : NNReal), LipschitzWith K g ∧ g =ᵐ[volume] gammaO :=
  fun ⟨g, _, hK, hae⟩ => not_exists_continuous_ae_eq_gammaO ⟨g, hK.continuous, hae⟩

theorem not_exists_C1_ae_eq_gammaO :
    ¬ ∃ g : R3 → ℝ, ContDiff ℝ 1 g ∧ g =ᵐ[volume] gammaO :=
  fun ⟨g, hg, hae⟩ => not_exists_continuous_ae_eq_gammaO ⟨g, hg.continuous, hae⟩

/-! ## Section 5: the `W^{1,2}` Calderón theorem applied to the oscillating conductivity -/

/-- A cutoff, `= 1` on `B̄(0, 2)`. -/
def etaB : ContDiffBump (0 : R3) := ⟨2, 3, by norm_num, by norm_num⟩

/-- The complex cutoff `η = etaB`. -/
def etaO (x : R3) : ℂ := (etaB x : ℂ)

theorem continuous_etaO : Continuous etaO := Complex.continuous_ofReal.comp etaB.continuous

theorem hasCompactSupport_etaO : HasCompactSupport etaO :=
  etaB.hasCompactSupport.comp_left Complex.ofReal_zero

theorem etaO_one {x : R3} (hx : ‖x‖ ≤ 1 + 1) : conj (etaO x) * etaO x = 1 := by
  have h2 : ‖x‖ ≤ etaB.rIn := by simp only [etaB]; linarith
  have : etaB x = 1 := etaB.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h2)
  simp [etaO, this]

/-- The standard frame `(e₀, e₁)`, with `e₃ = e₂`. -/
def stdFrame : HabFrame where
  e1 := EuclideanSpace.single 0 1
  e2 := EuclideanSpace.single 1 1
  norm_e1 := by simp
  norm_e2 := by simp
  inner_e1_e2 := by simp [EuclideanSpace.inner_single_right]

/-- **The `W^{1,2}` Calderón theorem identifies the oscillating conductivity**: any `W^{1,2}`
conductivity `γ₂ = 1` off `B(0, 1)` whose averaged trace response against `gammaO` decays
(`W12TraceDecay`, Lemma 3.2's conclusion) equals `gammaO` a.e. -/
theorem calderon_w12_gammaO {γ₂ : R3 → ℝ} {dγ₂ : R3 → R3} {c₂ C₂ : ℝ}
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ 1)
    (hdecay : W12TraceDecay continuous_etaO hasCompactSupport_etaO (habF gammaO) (habF γ₂)
      stdFrame (EuclideanSpace.single 2 1)) :
    gammaO =ᵐ[volume] γ₂ :=
  calderon_w12_of_traceDecay gammaO_habConductivityW12 hγ₂ continuous_etaO
    hasCompactSupport_etaO (fun x hx => etaO_one hx) stdFrame (by simp)
    (by simp [stdFrame, EuclideanSpace.inner_single_right])
    (by simp [stdFrame, EuclideanSpace.inner_single_right]) hdecay

/-- **Non-vacuity**: every hypothesis of `calderon_w12_gammaO` is met by `γ₂ = gammaO`. -/
theorem calderon_w12_gammaO_nonvacuous : gammaO =ᵐ[volume] gammaO :=
  calderon_w12_gammaO gammaO_habConductivityW12
    (w12TraceDecay_self continuous_etaO hasCompactSupport_etaO _ _ _)

/-! ## Section 6: the unconditional `W^{1,2}` theorem from DtN data -/

open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.W12TraceDecayAssembly3D (calderon_w12)
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D (isoMat3)

theorem elliptic_gammaO {L : ℝ} : IsMeasurableAnisoElliptic L 1 (5 / 4) (isoMat3 gammaO) :=
  isMeasurableAnisoElliptic_isoMat3 gammaO_habConductivityW12.meas.aestronglyMeasurable
    (Eventually.of_forall fun x =>
      ⟨gammaO_habConductivityW12.lower x, gammaO_habConductivityW12.upper x⟩)

/-- **The `W^{1,2}` Calderón theorem recovers the oscillating conductivity from its DtN map**:
any `W^{1,2}` conductivity `γ₂ = 1` off `B(0, 1)` with the same weak `H¹` DtN map as `gammaO`
on a box of side `L ≥ 6` equals `gammaO` a.e. No named hypothesis. -/
theorem calderon_w12_dtn_gammaO {γ₂ : R3 → ℝ} {dγ₂ : R3 → R3} {c₂ C₂ : ℝ}
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ 1) {L c_min C_max : ℝ} (hL : 0 < L) (hL6 : 6 ≤ L)
    (hc_min : 0 < c_min) {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 gammaO)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    gammaO =ᵐ[volume] γ₂ :=
  calderon_w12 gammaO_habConductivityW12 hγ₂ hL (by linarith) hc_min hdtn

/-- **Non-vacuity**: every hypothesis of `calderon_w12_dtn_gammaO` is met by `γ₂ = gammaO`. -/
theorem calderon_w12_dtn_gammaO_nonvacuous : gammaO =ᵐ[volume] gammaO :=
  calderon_w12_dtn_gammaO gammaO_habConductivityW12 (L := 6) (by norm_num) le_rfl one_pos
    (hE₁ := elliptic_gammaO) (hE₂ := elliptic_gammaO) fun _ _ _ _ => rfl

end MathlibExt.Analysis.Scattering.W12RoughWitness3D
