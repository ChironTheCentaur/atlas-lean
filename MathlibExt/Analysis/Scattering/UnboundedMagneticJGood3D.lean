/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D

/-!
# The per-frame `J` bound from the smallness conditions (Theorem A, A1c)

On one frame `F = rotHabFrame U`, given the four smallness conditions of the frame (Step 0 for
`(P₁, P₂)` and for `(jPot U P₁ P₂, 0)`, the magnetic bilinear forms of `P₁` at `F` and of `−A₂` at
`F.neg`) and the localized source bound of both amplitudes, the CGO pair exists
(`exists_magCGO_sol_src_loc_unif`) and `norm_habJ_le_frame` gives an explicit bound for `J(r, U)` in
terms of `δ, τ`, the smallness sizes, one bound `M` for the amplitude norms, `K` and the smoothing
error. Every constant is uniform in `τ ≥ 1` and the frame.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D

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

/-- `‖Φψ‖_{L²(B)} ≤ ‖θΦψ‖₂` when `θ = 1` on `B`. -/
theorem toReal_eLpNorm_μB_le_cut {θ : R3 → ℂ} (hθ : ∀ x ∈ ball (0 : R3) 1, θ x = 1)
    {f : R3 → ℂ} {c : ℝ} (hc : eLpNorm (fun x => θ x * f x) 2 volume ≤ ENNReal.ofReal c)
    (hc0 : 0 ≤ c) : (eLpNorm f 2 μB).toReal ≤ c := by
  have he : eLpNorm f 2 μB = eLpNorm (fun x => θ x * f x) 2 μB :=
    eLpNorm_congr_ae (ae_mem_ball_μB.mono fun x hx => by simp [hθ x hx])
  have hle : eLpNorm f 2 μB ≤ ENNReal.ofReal c :=
    he ▸ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hc
  exact ENNReal.toReal_le_of_le_ofReal hc0 hle

/-- **The per-frame `J` bound.** Constants depend only on the coefficients' support radius class,
on `θ` and the potentials; `Ψ = 2CS` bounds both remainders. -/
theorem exists_habJ_le_small {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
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
      ∀ {gs : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) gs → HasCompactSupport gs → ∀ {K : ℝ},
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K) →
      (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
        Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) →
      ‖habJ (fun j => 𝓕 (potDiff P₁ P₂ j)) r U‖ ≤
        (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
              3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
          (‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ +
            C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) +
              (2 * (C * S)) ^ 2))) / (2 * τ) +
        (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
          (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) +
        C * εj * (2 * (C * S)) ^ 2 +
        (K + 1) * ∫ x, ‖jDot U (potDiff P₁ P₂) x - gs x‖ := by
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
    hsz hszj hbil1 hbil2 a₁ a₂ hsrc1 hsrc2 hm1 hm2 hp1 hp2 ham1 ham2 h61 h62 gs hs hsc K hK
    hamp => ?_⟩
  set F := rotHabFrame U
  have hτ0 : 0 < τ := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  set Ψ := 2 * (C * S) with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  -- the two CGO solutions
  obtain ⟨Φ₁, DΦ₁, hR₁, hsol1⟩ := hcgo1 τ hτ F ε₁ hε₁
    ((mul_le_mul_of_nonneg_right l1 hε₁).trans h1c) hbil1
  obtain ⟨ψ₁, hψ₁, hu₁⟩ := hsol1 a₁ S hS hsrc1
  obtain ⟨Φ₂, DΦ₂, hR₂, hsol2⟩ := hcgo2 τ hτ F.neg ε₂ hε₂
    ((mul_le_mul_of_nonneg_right l2 hε₂).trans h2c) hbil2
  obtain ⟨ψ₂, hψ₂, hu₂⟩ := hsol2 a₂ S hS hsrc2
  have hψ₁' : ‖ψ₁‖ ≤ Ψ := hψ₁.trans (by rw [hΨ]; gcongr)
  have hψ₂' : ‖ψ₂‖ ≤ Ψ := hψ₂.trans (by rw [hΨ]; gcongr)
  -- the Step 0 form
  obtain ⟨B, hBn, hB⟩ := hBil hP₁.magIntCoeff hP₂.magIntCoeff hP₁.A0 hP₁.g00 hP₁.gj0 hP₂.A0
    hP₂.g00 hP₂.gj0 τ hτ F ε₀ hε₀ hsz
  have hBn' : ‖B‖ ≤ C * ε₀ := hBn.trans (mul_le_mul_of_nonneg_right lB hε₀)
  -- the frame bound
  have hJ := norm_habJ_le_frame hP₁ hP₂ hR (fun j => (hP₁.A3 j).restrict _)
    (fun j => (hP₂.A3 j).restrict _) hg0₁ hg₁ hg0₂ hg₂ hdat hτ U r hR₁ hR₂ hB a₁ a₂ ψ₁ ψ₂
    hu₁ hu₂ hs hsc hK hamp
  refine hJ.trans ?_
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
  have hT := hjww U τ hτ F εj hεj hszj Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂
  have hsq1 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have hsq2 : Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) ≤ Real.sqrt ((1 + 4 * τ) * M ^ 2) := by
    rw [abs_of_pos hτ0]; gcongr
  have e1 : δ * h1NormB (cgoU τ F (cgoF Φ₁ a₁ ψ₁)) (cgoG τ F (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
      h1NormB (cgoU τ F.neg (cgoF Φ₂ a₂ ψ₂)) (cgoG τ F.neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) ≤
      δ * H ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh F Φ₁ DΦ₁ hR₁ a₁ ψ₁ hψ₁' hm1 hp1) hδ)
      (hh F.neg Φ₂ DΦ₂ hR₂ a₂ ψ₂ hψ₂' hm2 hp2) (h1NormB_nonneg _ _) (by positivity)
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
    have := mul_le_mul h61 (hΦ F.neg Φ₂ DΦ₂ hR₂ ψ₂ hψ₂') ENNReal.toReal_nonneg hM
    have := mul_le_mul h62 (hΦ F Φ₁ DΦ₁ hR₁ ψ₁ hψ₁') ENNReal.toReal_nonneg hM
    linarith
  have e4 : ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * εj * Ψ ^ 2 := by
    refine hT.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
  gcongr (?_ + (_ + ?_)) / _ + _ * ?_ + ?_ + _

end MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
