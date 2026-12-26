/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQFrameW3D

/-!
# The `q̂` bound on a good frame (Theorem A, row q3)

The `q` analogue of `exists_habJ_le_small`: on a frame where the Step 0 and bilinear smallness and
the localized source bounds hold, with amplitudes `a₁a₂ = e^{-iφ} e_{rUe₃}` on `B₁`, the CGO pair
exists and `|q̂(rUe₃)| ≤ Hölder(w) + δH² + 2τ(K‖g‖_{L¹(B)} + 2M‖g‖₃ C Ψ/√τ + C εⱼ Ψ²)
+ |∫_B magPart(a₁,a₂)| + C ε₀ (2√((1+4τ)M²)Ψ + Ψ²)`, `g = U(e₁+ie₂)·H`, `Ψ = 2CS`,
`H = e^τ((1+6τ)(M + CΨ/√τ) + 3(M + C√τΨ))` (`exists_qHat_le_small`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D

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

/-- **`|J(f)|` for the CGO amplitudes**: the amplitude part, the two amplitude–remainder parts and
the remainder–remainder part. -/
theorem norm_J_cgoF_le {P₁ P₂ : MagPot} {R₀ τ : ℝ} {U : Rot} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ} {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    {kk : R3 → ℂ} {K : ℝ} (hK : ∀ x, ‖kk x‖ ≤ K)
    (hamp : ∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x = kk x) :
    ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ ≤
      K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
      (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
        ((eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
          (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal) +
      ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ := by
  have hg3 : MemLp (jDot U (potDiff P₁ P₂)) 3 μB := (memLp_jDot hP₁ hP₂ U le_rfl).restrict _
  have hg1 : Integrable (jDot U (potDiff P₁ P₂)) μB := hg3.integrable (by norm_num)
  have ha₁6 : MemLp (⇑a₁) 6 μB := (a₁.memLp 6 volume).restrict _
  have ha₂6 : MemLp (⇑a₂) 6 μB := (a₂.memLp 6 volume).restrict _
  have hw₁ := memLp_Phi_μB hR₁ ψ₁
  have hw₂ := memLp_Phi_μB hR₂ ψ₂
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hkm : AEStronglyMeasurable kk μB := by
    have e : (fun x => a₁ x * a₂ x) =ᵐ[μB] kk := by
      filter_upwards [ae_mem_ball_μB] with x hx; exact hamp x hx
    exact ((a₁.continuous.mul a₂.continuous).aestronglyMeasurable).congr e
  have hgk : Integrable (fun x => jDot U (potDiff P₁ P₂) x * kk x) μB :=
    hg1.mul_bdd hkm (Eventually.of_forall hK)
  have hrest := integral_jDot_rem_split hg3 ha₁6 ha₂6 hw₁ hw₂.1 hamp
  have I1 := integrable_mul3 hg3 ha₁6 hw₂.1
  have I2 := integrable_mul3 hg3 ha₂6 hw₁.1
  have I3 := integrable_mul3 hg3 hw₁.2 hw₂.1
  have hsum : Integrable (fun x => jDot U (potDiff P₁ P₂) x *
      ((a₁ x + Φ₁ ψ₁ x) * (a₂ x + Φ₂ ψ₂ x) - kk x)) μB :=
    ((I1.add I2).add I3).congr (by
      filter_upwards [ae_mem_ball_μB] with x hx
      simp only [Pi.add_apply]; rw [← hamp x hx]; ring)
  have e : (∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB) =
      (∫ x, jDot U (potDiff P₁ P₂) x * kk x ∂μB) +
        ∫ x, jDot U (potDiff P₁ P₂) x * ((a₁ x + Φ₁ ψ₁ x) * (a₂ x + Φ₂ ψ₂ x) - kk x) ∂μB := by
    rw [← integral_add hgk hsum]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cgoF]; ring
  rw [e, hrest]
  have hk1 : ‖∫ x, jDot U (potDiff P₁ P₂) x * kk x ∂μB‖ ≤
      K * ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hg1.norm.const_mul K) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  have h1 := norm_integral_mul3_le hg3 ha₁6 hw₂.1
  have h2 := norm_integral_mul3_le hg3 ha₂6 hw₁.1
  have t1 := norm_add_le ((∫ x, jDot U (potDiff P₁ P₂) x * a₁ x * Φ₂ ψ₂ x ∂μB) +
    ∫ x, jDot U (potDiff P₁ P₂) x * a₂ x * Φ₁ ψ₁ x ∂μB)
    (∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB)
  have t2 := norm_add_le (∫ x, jDot U (potDiff P₁ P₂) x * a₁ x * Φ₂ ψ₂ x ∂μB)
    (∫ x, jDot U (potDiff P₁ P₂) x * a₂ x * Φ₁ ψ₁ x ∂μB)
  have t3 := norm_add_le (∫ x, jDot U (potDiff P₁ P₂) x * kk x ∂μB)
    ((∫ x, jDot U (potDiff P₁ P₂) x * a₁ x * Φ₂ ψ₂ x ∂μB) +
      (∫ x, jDot U (potDiff P₁ P₂) x * a₂ x * Φ₁ ψ₁ x ∂μB) +
        ∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB)
  nlinarith [h1, h2, t1, t2, t3, hk1]

theorem eLpNorm_ball_ne_top_of_bound {f : R3 → ℂ} (hf : Continuous f) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C)
    (p : ℝ≥0∞) : eLpNorm f p μB ≠ ⊤ :=
  (MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)).eLpNorm_ne_top

theorem norm_qW_le (a₁ a₂ : 𝓢(R3, ℂ)) (k x : R3) :
    ‖qW a₁ a₂ k x‖ ≤ SchwartzMap.seminorm ℝ 0 0 a₁ * SchwartzMap.seminorm ℝ 0 0 a₂ + 1 := by
  unfold qW
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_planeW, norm_one, mul_one]
  gcongr
  · exact SchwartzMap.norm_le_seminorm ℝ a₁ x
  · exact SchwartzMap.norm_le_seminorm ℝ a₂ x

theorem norm_qDW_le (a₁ a₂ : 𝓢(R3, ℂ)) (k : R3) (j : Fin 3) (x : R3) :
    ‖qDW a₁ a₂ k j x‖ ≤
      (SchwartzMap.seminorm ℝ 0 0 (∂_{unitE j} a₁ : 𝓢(R3, ℂ)) * SchwartzMap.seminorm ℝ 0 0 a₂ +
        SchwartzMap.seminorm ℝ 0 0 a₁ * SchwartzMap.seminorm ℝ 0 0 (∂_{unitE j} a₂ : 𝓢(R3, ℂ))) +
      ‖2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)‖ *
        (1 + (SchwartzMap.seminorm ℝ 0 0 a₁ * SchwartzMap.seminorm ℝ 0 0 a₂ + 1)) := by
  unfold qDW
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_conj, norm_planeW, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    · exact SchwartzMap.norm_le_seminorm ℝ _ x
    · exact SchwartzMap.norm_le_seminorm ℝ a₂ x
    · exact SchwartzMap.norm_le_seminorm ℝ a₁ x
    · exact SchwartzMap.norm_le_seminorm ℝ _ x
  · rw [norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    gcongr
    exact norm_qW_le a₁ a₂ k x

theorem continuous_qDW (a₁ a₂ : 𝓢(R3, ℂ)) (k : R3) (j : Fin 3) : Continuous (qDW a₁ a₂ k j) :=
  show Continuous (fun x => ((∂_{unitE j} a₁ : 𝓢(R3, ℂ)) x * a₂ x +
      a₁ x * (∂_{unitE j} a₂ : 𝓢(R3, ℂ)) x) * conj (planeW k x) +
      2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (1 + qW a₁ a₂ k x)) from
  (((SchwartzMap.continuous _).mul a₂.continuous).add (a₁.continuous.mul
    (SchwartzMap.continuous _))).mul (Complex.continuous_conj.comp (continuous_planeW k)) |>.add
    (continuous_const.mul (continuous_const.add (continuous_qW a₁ a₂ k)))

/-- **The `q̂` bound on a good frame.** -/
theorem exists_qHat_le_small {ε₀' s t M' : ℝ} {P₁ P₂ : MagPot} {R₀ : ℝ}
    (hc₁ : HabMagClass ε₀' s t M' P₁) (hc₂ : HabMagClass ε₀' s t M' P₂) (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (U : Rot) (r δ ε₀ εj ε₁ ε₂ S M : ℝ), 0 ≤ δ → 0 ≤ ε₀ →
      0 ≤ εj → 0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ S → 0 ≤ M → MagDataErrLe P₁ P₂ δ →
      C * ε₁ ≤ 1 / 2 → C * ε₂ ≤ 1 / 2 →
      HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)) →
      HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε₁ ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε₂ ^ 2)) →
      ∀ a₁ a₂ : 𝓢(R3, ℂ),
      HabMagSrcSmallLoc τ (rotHabFrame U) hP₁.magIntCoeff a₁ θ (ENNReal.ofReal (S ^ 2)) →
      HabMagSrcSmallLoc τ (rotHabFrame U).neg (magCoeff_negA hP₂).magIntCoeff a₂ θ
        (ENNReal.ofReal (S ^ 2)) →
      (eLpNorm a₁ 2 μB).toReal ≤ M → (eLpNorm a₂ 2 μB).toReal ≤ M →
      (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) →
      (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) →
      (ampM a₁).toReal ≤ M ^ 2 → (ampM a₂).toReal ≤ M ^ 2 →
      (eLpNorm (⇑a₁) 6 μB).toReal ≤ M → (eLpNorm (⇑a₂) 6 μB).toReal ≤ M →
      ∀ {gs : R3 → ℂ} {K : ℝ},
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K) →
      (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
        Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) →
      ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) (r • rotU U (bv 2))‖ₑ ≤
        (eLpNorm (g0Diff P₁ P₂) 3 μB * eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB +
          ∑ j, (eLpNorm (gDiff P₁ P₂ j) 3 μB *
              eLpNorm (qDW a₁ a₂ (r • rotU U (bv 2)) j) (3 / 2) μB +
            ENNReal.ofReal (2 * Real.pi * ‖(r • rotU U (bv 2)) j‖) *
              (eLpNorm (gDiff P₁ P₂ j) 3 μB *
                eLpNorm (qW a₁ a₂ (r • rotU U (bv 2))) (3 / 2) μB))) +
        ENNReal.ofReal (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
              3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
          2 * τ * (K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
            (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
              (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) + C * εj * (2 * (C * S)) ^ 2) +
          ‖∫ x, magPart P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x ∂μB‖ +
          C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) + (2 * (C * S)) ^ 2)) := by
  have hθ1 : ∀ x ∈ ball (0 : R3) 1, θ x = 1 := fun x hx =>
    hθ x (ball_subset_ball (by norm_num) hx)
  have hθc : HasCompactSupport ⇑θ := HasCompactSupport.intro (isCompact_closedBall 0 Rθ)
    fun x hx => hθs x (by simpa [mem_closedBall_zero_iff, not_le] using hx)
  obtain ⟨C1, hC1, hcgo1⟩ := exists_magCGO_sol_src_loc_unif hP₁ hθ hθs
  obtain ⟨C2, hC2, hcgo2⟩ := exists_magCGO_sol_src_loc_unif (magCoeff_negA hP₂) hθ hθs
  obtain ⟨CB, hCB, hBil⟩ := exists_stepZeroBilin_dot_unif R₀
  obtain ⟨Cj, hCj, hjww⟩ := norm_integral_jDot_ww_le hP₁ hP₂ hR
  obtain ⟨Ch, hCh, hh1⟩ := exists_h1NormB_cgo_le
  obtain ⟨CΦ, hCΦ, hcut⟩ := eLpNorm_cut_Phi_le θ hθc
  set C := C1 + C2 + CB + Cj + Ch + CΦ with hCdef
  have l1 : C1 ≤ C := by linarith
  have l2 : C2 ≤ C := by linarith
  have lB : CB ≤ C := by linarith
  have lj : Cj ≤ C := by linarith
  have lh : Ch ≤ C := by linarith
  have lΦ : CΦ ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, fun τ hτ U r δ ε₀ εj ε₁ ε₂ S M hδ hε₀ hεj hε₁ hε₂ hS hM hdat h1c h2c
    hsz hszj hbil1 hbil2 a₁ a₂ hsrc1 hsrc2 hm1 hm2 hp1 hp2 ham1 ham2 h61 h62 gs K hK
    hamp => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  set Ψ := 2 * (C * S) with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  obtain ⟨Φ₁, DΦ₁, hR₁, hsol1⟩ := hcgo1 τ hτ (rotHabFrame U) ε₁ hε₁
    ((mul_le_mul_of_nonneg_right l1 hε₁).trans h1c) hbil1
  obtain ⟨ψ₁, hψ₁, hu₁⟩ := hsol1 a₁ S hS hsrc1
  obtain ⟨Φ₂, DΦ₂, hR₂, hsol2⟩ := hcgo2 τ hτ (rotHabFrame U).neg ε₂ hε₂
    ((mul_le_mul_of_nonneg_right l2 hε₂).trans h2c) hbil2
  obtain ⟨ψ₂, hψ₂, hu₂⟩ := hsol2 a₂ S hS hsrc2
  have hψ₁' : ‖ψ₁‖ ≤ Ψ := hψ₁.trans (by rw [hΨ]; gcongr)
  have hψ₂' : ‖ψ₂‖ ≤ Ψ := hψ₂.trans (by rw [hΨ]; gcongr)
  obtain ⟨B, hBn, hB⟩ := hBil hP₁.magIntCoeff hP₂.magIntCoeff hP₁.A0 hP₁.g00 hP₁.gj0 hP₂.A0
    hP₂.g00 hP₂.gj0 τ hτ (rotHabFrame U) ε₀ hε₀ hsz
  have hBn' : ‖B‖ ≤ C * ε₀ := hBn.trans (mul_le_mul_of_nonneg_right lB hε₀)
  set k : R3 := r • rotU U (bv 2)
  have hq := enorm_qHat_le_frame_w hc₁ hc₂ hP₁ hP₂ hR (fun j => (hP₁.A3 j).restrict _)
    (fun j => (hP₂.A3 j).restrict _) hg0₁ hg₁ hg0₂ hg₂ hdat hτ U hR₁ hR₂ hB a₁ a₂ ψ₁ ψ₂ hu₁ hu₂ k
    (fun j => (continuous_qDW a₁ a₂ k j).aestronglyMeasurable)
    (eLpNorm_ball_ne_top_of_bound (continuous_qW a₁ a₂ k) (norm_qW_le a₁ a₂ k) _)
    (fun j => eLpNorm_ball_ne_top_of_bound (continuous_qDW a₁ a₂ k j) (norm_qDW_le a₁ a₂ k j) _)
  refine hq.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  -- the real part, as in `exists_habJ_le_small`
  set H := Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * Ψ) + 3 * (M + C * Real.sqrt τ * Ψ))
    with hHdef
  have hH0 : 0 ≤ H := by positivity
  have hh : ∀ (G : HabFrame) (Φ : HabXDotSp τ G → R3 → ℂ) (DΦ : R3 → HabXDotSp τ G → R3 → ℂ),
      HabRealise6 τ G Φ DΦ → ∀ (a : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ G), ‖ψ‖ ≤ Ψ →
      (eLpNorm a 2 μB).toReal ≤ M → (∀ j, (eLpNorm (fun x => pd j a x) 2 μB).toReal ≤ M) →
      h1NormB (cgoU τ G (cgoF Φ a ψ)) (cgoG τ G (cgoF Φ a ψ) (cgoDF DΦ a ψ)) ≤ H := by
    intro G Φ DΦ hRG a ψ hψ ha hpa
    refine (hh1 τ hτ G Φ DΦ hRG a ψ).trans ?_
    have hc1 : Ch / Real.sqrt τ * ‖ψ‖ ≤ C / Real.sqrt τ * Ψ := by gcongr
    have hc2 : Ch * Real.sqrt τ * ‖ψ‖ ≤ C * Real.sqrt τ * Ψ := by gcongr
    rw [hHdef]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hc1)
      (by positivity)) ?_) (Real.exp_pos τ).le
    calc ∑ j, ((eLpNorm (fun x => pd j a x) 2 μB).toReal + Ch * Real.sqrt τ * ‖ψ‖)
          ≤ ∑ _j : Fin 3, (M + C * Real.sqrt τ * Ψ) :=
            Finset.sum_le_sum fun j _ => add_le_add (hpa j) hc2
        _ = 3 * (M + C * Real.sqrt τ * Ψ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hΦ : ∀ (G : HabFrame) (Φ : HabXDotSp τ G → R3 → ℂ) (DΦ : R3 → HabXDotSp τ G → R3 → ℂ),
      HabRealise6 τ G Φ DΦ → ∀ ψ : HabXDotSp τ G, ‖ψ‖ ≤ Ψ →
      (eLpNorm (Φ ψ) 2 μB).toReal ≤ C / Real.sqrt τ * Ψ := by
    intro G Φ DΦ hRG ψ hψ
    have h := toReal_eLpNorm_μB_le_cut hθ1 (hcut τ hτ G Φ DΦ hRG ψ) (by positivity)
    exact h.trans (by gcongr)
  have hT := hjww U τ hτ (rotHabFrame U) εj hεj hszj Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂
  have hsq1 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have hsq2 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have e1 : δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
        (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
      h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
        (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) ≤ δ * H ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh _ Φ₁ DΦ₁ hR₁ a₁ ψ₁ hψ₁' hm1 hp1) hδ)
      (hh _ Φ₂ DΦ₂ hR₂ a₂ ψ₂ hψ₂' hm2 hp2) (h1NormB_nonneg _ _) (by positivity)
  have e2 : ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖) ≤
      C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2) := by
    have h3 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
        ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖ ≤
        2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2 := by
      have := mul_le_mul hsq1 hψ₂' (norm_nonneg _) (Real.sqrt_nonneg _)
      have := mul_le_mul hψ₁' hsq2 (Real.sqrt_nonneg _) hΨ0
      have := mul_le_mul hψ₁' hψ₂' (norm_nonneg _) hΨ0
      rw [show 2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ ^ 2 =
        Real.sqrt ((1 + 4 * τ) * M ^ 2) * Ψ + Ψ * Real.sqrt ((1 + 4 * τ) * M ^ 2) + Ψ * Ψ by ring]
      linarith
    exact mul_le_mul hBn' h3 (by positivity) (by positivity)
  have e3 : (eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
      (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal ≤
      2 * M * (C / Real.sqrt τ * Ψ) := by
    have := mul_le_mul h61 (hΦ _ Φ₂ DΦ₂ hR₂ ψ₂ hψ₂') ENNReal.toReal_nonneg hM
    have := mul_le_mul h62 (hΦ _ Φ₁ DΦ₁ hR₁ ψ₁ hψ₁') ENNReal.toReal_nonneg hM
    linarith
  have e4 : ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * εj * Ψ ^ 2 := by
    refine hT.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
  have hK' : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x‖ ≤ K :=
    fun x => by rw [norm_mul, norm_jKer, mul_one]; exact hK x
  have eJ := norm_J_cgoF_le hP₁ hP₂ hR₁ hR₂ a₁ a₂ ψ₁ ψ₂ hK' hamp
  have hg3n : 0 ≤ (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal := ENNReal.toReal_nonneg
  have eJ' : ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x) ∂μB‖ ≤
      K * (∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB) +
        (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal * (2 * M * (C / Real.sqrt τ * Ψ)) +
        C * εj * Ψ ^ 2 := by
    have := mul_le_mul_of_nonneg_left e3 hg3n
    linarith
  have h2τ : 0 ≤ 2 * τ := by linarith
  have := mul_le_mul_of_nonneg_left eJ' h2τ
  linarith

end MathlibExt.Analysis.Scattering.UnboundedMagneticQGood3D
