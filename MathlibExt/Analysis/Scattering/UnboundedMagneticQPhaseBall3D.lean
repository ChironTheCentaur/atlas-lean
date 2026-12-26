/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

/-!
# The canonical phase remainder on the ball (Theorem A, row q3)

If `a₁a₂ = e^{-iΦ} jKer r U` on `B₁` with `Φ ∈ C¹`, then on `B₁`, for `k = rUe₃`,
`w = a₁a₂ e̅_k − 1 = e^{-iΦ} − 1` and `∂ⱼw = −i ∂ⱼΦ e^{-iΦ}` (`qW_eq_on_ball`, `qDW_eq_on_ball`),
so `‖w‖_{L^{3/2}(B)} ≤ e^K ‖Φ‖_{L^{3/2}(B)}` and `‖∂ⱼw‖_{L^{3/2}(B)} ≤ e^K ‖∂ⱼΦ‖_{L^{3/2}(B)}`
when `Im Φ ≤ K` (`eLpNorm_qW_le`, `eLpNorm_qDW_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D

open MeasureTheory Filter Metric
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPlane3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseExp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

theorem jKer_eq_planeW (r : ℝ) (U : Rot) (x : R3) : jKer r U x = planeW (r • rotU U (bv 2)) x := by
  simp only [jKer, planeW, Real.fourierChar_apply]
  congr 1
  push_cast; ring

theorem jLin_single (r : ℝ) (U : Rot) (j : Fin 3) :
    jLin r U (EuclideanSpace.single j 1) =
      -(2 * (Real.pi : ℂ) * Complex.I * (((r • rotU U (bv 2)) j : ℝ) : ℂ)) := by
  simp only [jLin, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, EuclideanSpace.inner_single_right]
  simp only [smul_eq_mul, Complex.real_smul, one_mul, conj_trivial]
  push_cast; ring

theorem qW_eq_on_ball {a₁ a₂ : 𝓢(R3, ℂ)} {Φ : R3 → ℂ} {r : ℝ} {U : Rot}
    (hamp : ∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x = Complex.exp (-Complex.I * Φ x) * jKer r U x) :
    ∀ x ∈ ball (0 : R3) 1, qW a₁ a₂ (r • rotU U (bv 2)) x = Complex.exp (-(Complex.I * Φ x)) - 1 := by
  intro x hx
  have h := planeW_mul_conj (r • rotU U (bv 2)) x
  simp only [qW, hamp x hx, jKer_eq_planeW, neg_mul]
  linear_combination Complex.exp (-(Complex.I * Φ x)) * h

theorem qDW_eq_on_ball {a₁ a₂ : 𝓢(R3, ℂ)} {Φ : R3 → ℂ} (hΦ : ContDiff ℝ 1 Φ) {r : ℝ} {U : Rot}
    (hamp : ∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x = Complex.exp (-Complex.I * Φ x) * jKer r U x)
    (j : Fin 3) :
    ∀ x ∈ ball (0 : R3) 1, qDW a₁ a₂ (r • rotU U (bv 2)) j x =
      -(Complex.I * pd j Φ x) * Complex.exp (-(Complex.I * Φ x)) := by
  intro x hx
  set k : R3 := r • rotU U (bv 2)
  set E : R3 → ℂ := fun y => Complex.exp (-(Complex.I * Φ y) + jLin r U y)
  have hE : ∀ y ∈ ball (0 : R3) 1, a₁ y * a₂ y = E y := fun y hy => by
    rw [hamp y hy, jKer_eq_exp_jLin, ← Complex.exp_add, neg_mul]
  have hev : (fun y => a₁ y * a₂ y) =ᶠ[nhds x] E :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hE
  have hΦd : DifferentiableAt ℝ Φ x := hΦ.differentiable one_ne_zero x
  have hEd : HasFDerivAt E (E x • (-(Complex.I • fderiv ℝ Φ x) + jLin r U)) x := by
    have h1 : HasFDerivAt (fun y => -(Complex.I * Φ y) + jLin r U y)
        (-(Complex.I • fderiv ℝ Φ x) + jLin r U) x :=
      ((hΦd.hasFDerivAt.const_mul Complex.I).neg).add (jLin r U).hasFDerivAt
    exact h1.cexp
  have hprod : HasFDerivAt (fun y => a₁ y * a₂ y)
      (a₁ x • fderiv ℝ (⇑a₂) x + a₂ x • fderiv ℝ (⇑a₁) x) x :=
    (a₁.differentiableAt.hasFDerivAt).mul (a₂.differentiableAt.hasFDerivAt)
  have heq := (hprod.congr_of_eventuallyEq hev.symm).unique hEd
  have hv := congrArg (fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single j 1)) heq
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.neg_apply] at hv
  have hs₁ : sGrad a₁ j x = fderiv ℝ (⇑a₁) x (EuclideanSpace.single j 1) := by
    simp only [sGrad, SchwartzMap.lineDerivOp_apply_eq_fderiv, unitE]
  have hs₂ : sGrad a₂ j x = fderiv ℝ (⇑a₂) x (EuclideanSpace.single j 1) := by
    simp only [sGrad, SchwartzMap.lineDerivOp_apply_eq_fderiv, unitE]
  have hw : qW a₁ a₂ k x = Complex.exp (-(Complex.I * Φ x)) - 1 := qW_eq_on_ball hamp x hx
  have hc := planeW_mul_conj k x
  have hEx : E x = Complex.exp (-(Complex.I * Φ x)) * planeW k x := by
    rw [show E x = Complex.exp (-(Complex.I * Φ x) + jLin r U x) from rfl, Complex.exp_add,
      ← jKer_eq_planeW, congrFun (jKer_eq_exp_jLin r U) x]
  simp only [qDW, hw, hs₁, hs₂, pd, jLin_single] at hv ⊢
  rw [hEx] at hv
  have : (fderiv ℝ (⇑a₁) x (EuclideanSpace.single j 1) * a₂ x +
      a₁ x * fderiv ℝ (⇑a₂) x (EuclideanSpace.single j 1)) =
      Complex.exp (-(Complex.I * Φ x)) * planeW k x *
        (-(Complex.I * fderiv ℝ Φ x (EuclideanSpace.single j 1)) +
          -(2 * (Real.pi : ℂ) * Complex.I * ((k j : ℝ) : ℂ))) := by
    rw [← hv]; ring
  rw [this]
  linear_combination (Complex.exp (-(Complex.I * Φ x)) *
    (-(Complex.I * fderiv ℝ Φ x (EuclideanSpace.single j 1)) +
      -(2 * (Real.pi : ℂ) * Complex.I * ((k j : ℝ) : ℂ)))) * hc

/-- **`‖w‖_{L^{3/2}(B)} ≤ e^K ‖Φ‖_{L^{3/2}(B)}`.** -/
theorem eLpNorm_qW_le {a₁ a₂ : 𝓢(R3, ℂ)} {Φ : R3 → ℂ} (hΦc : Continuous Φ) {r : ℝ} {U : Rot}
    (hamp : ∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x = Complex.exp (-Complex.I * Φ x) * jKer r U x)
    {K : ℝ} (hK : 0 ≤ K) (hΦ : ∀ x, (Φ x).im ≤ K) :
    eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB ≤
      ENNReal.ofReal (Real.exp K) * eLpNorm Φ (3 / 2) μB := by
  have e : qW a₁ a₂ (r • rotU U (bv 2)) =ᵐ[μB] phaseW (fun _ => 1) Φ := by
    filter_upwards [ae_mem_ball_μB] with x hx
    rw [qW_eq_on_ball hamp x hx, phaseW, one_mul]
  rw [eLpNorm_congr_ae e]
  have h := eLpNorm_phaseW_le μB (χ := fun _ => 1) (M := 1) hK measurable_const hΦc.measurable
    (fun _ => by simp) hΦ
  rwa [one_mul] at h

/-- **`‖∂ⱼw‖_{L^{3/2}(B)} ≤ e^K ‖∂ⱼΦ‖_{L^{3/2}(B)}`.** -/
theorem eLpNorm_qDW_le {a₁ a₂ : 𝓢(R3, ℂ)} {Φ : R3 → ℂ} (hΦ1 : ContDiff ℝ 1 Φ) {r : ℝ} {U : Rot}
    (hamp : ∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x = Complex.exp (-Complex.I * Φ x) * jKer r U x)
    {K : ℝ} (hK : 0 ≤ K) (hΦ : ∀ x, (Φ x).im ≤ K) (j : Fin 3) :
    eLpNorm (qDW a₁ a₂ (r • rotU U (bv 2)) j) (3 / 2) μB ≤
      ENNReal.ofReal (Real.exp K) * eLpNorm (pd j Φ) (3 / 2) μB := by
  have hDm : ∀ i, Measurable (fun x => pd i Φ x) := fun i =>
    ((hΦ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  have e : qDW a₁ a₂ (r • rotU U (bv 2)) j =ᵐ[μB]
      phaseDW (fun _ => 1) Φ (fun _ _ => 0) (fun i x => pd i Φ x) j := by
    filter_upwards [ae_mem_ball_μB] with x hx
    rw [qDW_eq_on_ball hΦ1 hamp j x hx, phaseDW]; ring
  rw [eLpNorm_congr_ae e]
  have h := eLpNorm_phaseDW_le μB (χ := fun _ => 1) (Dχ := fun _ _ => 0) (M := 1) (M' := 0) hK
    measurable_const hΦ1.continuous.measurable (fun _ => measurable_const) hDm (fun _ => by simp)
    (fun _ _ => by simp) hΦ j
  simpa using h

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseBall3D
