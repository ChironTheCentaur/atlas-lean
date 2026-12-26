/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D

/-!
# Uniform constants for the per-frame `J` bound (Theorem A, A1)

`exists_magBilin_dot`, `exists_magCGO_sol_loc`, `exists_magCGO_sol_src_loc_unif`,
`norm_integral_jDot_ww_le` and `exists_habJ_le_small` choose their constants after the potentials,
although the constants only depend on the support radius `R₀` and on `θ`. Theorem A needs them
chosen before the pair, so here are the same statements with the constant first (`…_unif`,
`…_unif'`). The proofs are the originals with the quantifiers moved.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open scoped ComplexConjugate

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `exists_magBilin_dot` with the constant chosen before the potential. -/
theorem exists_magBilin_dot_unif (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : MagPot} (_hP : MagIntCoeff P),
      (∀ j, ∀ x, R < ‖x‖ → P.A j x = 0) → (∀ x, R < ‖x‖ → P.g0 x = 0) →
      (∀ j, ∀ x, R < ‖x‖ → P.g j x = 0) → ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball R
  set U : Set R3 := Metric.ball (0 : R3) (max R 0 + 1)
  have hout : ∀ x ∉ U, R < ‖x‖ := fun x hx => by
    simp only [U, Metric.mem_ball, dist_zero_right, not_lt] at hx
    linarith [le_max_left R 0]
  obtain ⟨C, hC0, hC⟩ := exists_habBilin_dot_of_local φ
  refine ⟨C, hC0, fun {P} hP hA hg0 hg τ hτ F ε hε hs => ?_⟩
  exact hC τ hτ F (magBilin τ F hP)
    (magBilin_local τ F hP Metric.isOpen_ball hφ (fun j x hx => hA j x (hout x hx))
      (fun x hx => hg0 x (hout x hx)) (fun j x hx => hg j x (hout x hx))) ε hε hs

/-- `exists_magCGO_sol_loc` with the constant chosen before the potential. -/
theorem exists_magCGO_sol_loc_unif (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : MagPot} (_hP : MagCoeff P R₀), ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame)
      (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F)),
          (∀ (χ : R3 → ℂ) (hχ : IsTest χ), tsupport χ ⊆ ball (0 : R3) 2 →
            conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
              (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
                ∫ x, habDeltaZeta τ F a x * χ x) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * ‖ℓ‖ ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C, hC, hBex⟩ := exists_magBilin_dot_unif R₀
  refine ⟨C, hC, fun {P} hP τ hτ F ε hε hCε hsmall => ?_⟩
  obtain ⟨B, hBn, hB⟩ := hBex hP.magIntCoeff hP.A0 hP.g00 hP.gj0 τ hτ F ε hε hsmall
  obtain ⟨Φ, DΦ, hR6⟩ := exists_habRealise6 hτ F
  refine ⟨Φ, DΦ, hR6, fun a ℓ hℓ => ?_⟩
  obtain ⟨ψ, hψ, hψn⟩ := exists_habCGO_fixed_dot τ F
    ((norm_habSesqOfBilinP_le τ F B).trans (hBn.trans hCε)) ℓ
  exact ⟨ψ, hψn, isMagSolB_cgo_loc hR6 hP hB a ℓ hℓ ψ hψ⟩

/-- `exists_magCGO_sol_src_loc_unif` with the constant chosen before the potential. -/
theorem exists_magCGO_sol_src_loc_unif' (R₀ : ℝ) {θ : 𝓢(R3, ℂ)} {Rθ : ℝ}
    (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1) (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : MagPot} (hP : MagCoeff P R₀), ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame)
      (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ a : 𝓢(R3, ℂ), ∀ S : ℝ, 0 ≤ S →
          HabMagSrcSmallLoc τ F hP.magIntCoeff a θ (ENNReal.ofReal (S ^ 2)) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * (C * S) ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C1, hC1, hsol⟩ := exists_magCGO_sol_loc_unif R₀
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball Rθ
  obtain ⟨C2, hC2, hC⟩ := exists_habDual_dot_of_local φ
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun {P} hP τ hτ F ε hε hCε hB => ?_⟩
  obtain ⟨Φ, DΦ, hR6, hall⟩ := hsol hP τ hτ F ε hε
    ((mul_le_mul_of_nonneg_right (le_max_left C1 C2) hε).trans hCε) hB
  refine ⟨Φ, DΦ, hR6, fun a S hS hs => ?_⟩
  obtain ⟨ℓ, hℓn, hℓ⟩ := hC τ hτ F (magSrcLoc τ F hP.magIntCoeff a θ)
    (magSrcLoc_local τ F hP.magIntCoeff a hθs hφ) S hS hs
  obtain ⟨ψ, hψn, hψ⟩ := hall a ℓ fun χ hχ hts => by
    rw [hℓ, magSrcLoc_apply, schwartzMul_conjTest_eq hθ hχ hts, conj_magSrc_conjTest τ F _ a hχ]
  refine ⟨ψ, hψn.trans ?_, hψ⟩
  gcongr
  exact hℓn.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hS)

/-- `norm_integral_jDot_ww_le` with the constant chosen before the potentials. -/
theorem norm_integral_jDot_ww_le_unif {R₀ : ℝ} (hR : R₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P₁ P₂ : MagPot} (_hP₁ : MagCoeff P₁ R₀) (_hP₂ : MagCoeff P₂ R₀)
      (U : Rot) (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (ε ^ 2)) →
      ∀ (Φ₁ : HabXDotSp τ F → R3 → ℂ) (DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ)
        (Φ₂ : HabXDotSp τ F.neg → R3 → ℂ) (DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ),
        HabRealise6 τ F Φ₁ DΦ₁ → HabRealise6 τ F.neg Φ₂ DΦ₂ →
        ∀ (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg),
          ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * ε * ‖ψ₁‖ * ‖ψ₂‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_stepZeroBilin_dot_unif R₀
  refine ⟨C, hC0, fun {P₁ P₂} hP₁ hP₂ U τ hτ F ε hε hs Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂ => ?_⟩
  have hJ := magCoeff_jPot hP₁ hP₂ U
  have hZ : MagCoeff zeroPot R₀ := magCoeff_zeroPot
  obtain ⟨B, hBn, hB⟩ := hC hJ.magIntCoeff hZ.magIntCoeff hJ.A0 hJ.g00 hJ.gj0 hZ.A0 hZ.g00 hZ.gj0
    τ hτ F ε hε hs
  have hid := stepZero_identity_both hR₁ hR₂ hJ hZ hB ψ₁ ψ₂
  have e : (∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB) = B ψ₁ ψ₂ := by
    rw [hid, ← integral_μB_stepZero hJ hZ hR]
    simp only [stepZeroIntegrand_jPot]
  rw [e]
  refine (B.le_opNorm₂ ψ₁ ψ₂).trans ?_
  gcongr

/-- **`exists_habJ_le_small` with the constant chosen before the pair** (it depends on `R₀`, `θ`
only). -/
theorem exists_habJ_le_small_unif {R₀ : ℝ} (hR : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀),
    MemLp P₁.g0 3 μB → (∀ j, MemLp (P₁.g j) 3 μB) →
    MemLp P₂.g0 3 μB → (∀ j, MemLp (P₂.g j) 3 μB) → ∀ τ : ℝ, 1 ≤ τ →
      ∀ (U : Rot) (r δ ε₀ εj ε₁ ε₂ S M : ℝ), 0 ≤ δ → 0 ≤ ε₀ →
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
  obtain ⟨C1, hC1, hcgo⟩ := exists_magCGO_sol_src_loc_unif' R₀ hθ hθs
  set C2 := C1 with hC2def
  have hC2 : 0 ≤ C2 := hC1
  obtain ⟨CB, hCB, hBil⟩ := exists_stepZeroBilin_dot_unif R₀
  obtain ⟨Cj, hCj, hjww⟩ := norm_integral_jDot_ww_le_unif hR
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
  refine ⟨C, hC0, fun {P₁ P₂} hP₁ hP₂ hg0₁ hg₁ hg0₂ hg₂ τ hτ U r δ ε₀ εj ε₁ ε₂ S M hδ hε₀ hεj
    hε₁ hε₂
    hS hM hdat h1c h2c
    hsz hszj hbil1 hbil2 a₁ a₂ hsrc1 hsrc2 hm1 hm2 hp1 hp2 ham1 ham2 h61 h62 gs hs hsc K hK
    hamp => ?_⟩
  set F := rotHabFrame U
  have hτ0 : 0 < τ := by linarith
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  set Ψ := 2 * (C * S) with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  -- the two CGO solutions
  obtain ⟨Φ₁, DΦ₁, hR₁, hsol1⟩ := hcgo hP₁ τ hτ F ε₁ hε₁
    ((mul_le_mul_of_nonneg_right l1 hε₁).trans h1c) hbil1
  obtain ⟨ψ₁, hψ₁, hu₁⟩ := hsol1 a₁ S hS hsrc1
  obtain ⟨Φ₂, DΦ₂, hR₂, hsol2⟩ := hcgo (magCoeff_negA hP₂) τ hτ F.neg ε₂ hε₂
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
  have hT := hjww hP₁ hP₂ U τ hτ F εj hεj hszj Φ₁ DΦ₁ Φ₂ DΦ₂ hR₁ hR₂ ψ₁ ψ₂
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

end MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D
