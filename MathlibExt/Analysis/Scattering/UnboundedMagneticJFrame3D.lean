/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D

/-!
# The per-frame bound for `J` (Theorem A, MS6d)

For the CGO pair `uᵢ = e^{±x·ζ}(aᵢ + Φᵢψᵢ)` at the frame `ζ = τU(e₁+ie₂)` and amplitudes with
`a₁a₂ = e^{−iφ}E` on `B` (`E = e^{−2πi⟨x, rUe₃⟩}`, `φ = cauchyPhase ζ̂ gₛ`), every term of the
`J` identity is bounded (`norm_habJ_le_frame`):
`|J(r,U)| ≤ (δ‖u₁‖_{H¹(B)}‖u₂‖_{H¹(B)} + |∫s(a₁,a₂)| + ‖B‖(√((1+4τ)M(a₁))‖ψ₂‖ + ‖ψ₁‖√((1+4τ)M(a₂))
  + ‖ψ₁‖‖ψ₂‖))/(2τ) + ‖g‖₃(‖a₁‖₆‖Φ₂ψ₂‖₂ + ‖a₂‖₆‖Φ₁ψ₁‖₂) + |∫_B g Φ₁ψ₁ Φ₂ψ₂| + (K+1)∫|g − gₛ|`,
all norms on `B`, `g = U(e₁+ie₂)·(A₁ − A₂)`, `K ≥ |e^{−iφ}|`. The last but one term is bounded by
`norm_integral_jDot_ww_le` (route (i) of SETTLE_SRC.md), the others by MS6c.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D

open MeasureTheory Filter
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
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D

instance isFiniteMeasure_μB : IsFiniteMeasure μB :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {τ : ℝ} {F : HabFrame}

/-- A realised remainder is in `L²(B)` and `L⁶(B)`. -/
theorem memLp_Phi_μB {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) :
    MemLp (Φ ψ) 2 μB ∧ MemLp (Φ ψ) 6 μB := by
  obtain ⟨χ, hχc, hχ1⟩ := exists_schwartz_test_one 0
  have hχB : ∀ᵐ x ∂μB, χ x = 1 := by
    filter_upwards [ae_mem_ball_μB] with x hx
    exact hχ1 x (by simpa using hx)
  obtain ⟨h2, h6, -⟩ := memLp_cut_Phi hR ψ χ χ.continuous hχc
  have he : (fun x => χ x * Φ ψ x) =ᵐ[μB] Φ ψ := by
    filter_upwards [hχB] with x hx; rw [hx, one_mul]
  exact ⟨(h2.restrict _).ae_eq he, (h6.restrict _).ae_eq he⟩

/-- `g·a·w` is integrable on `B` for `g ∈ L³`, `a ∈ L⁶`, `w ∈ L²`. -/
theorem integrable_mul3 {μ : Measure R3} {g h k : R3 → ℂ} (hg : MemLp g 3 μ) (hh : MemLp h 6 μ)
    (hk : MemLp k 2 μ) : Integrable (fun x => g x * h x * k x) μ :=
  memLp_one_iff_integrable.mp (((hg.mul hh : MemLp (g * h) 2 μ).mul hk : MemLp (g * h * k) 1 μ))

/-- The amplitude–remainder and remainder–remainder parts of `∫_B g (f₁f₂ − e^{−iφ}E)`. -/
theorem integral_jDot_rem_split {g a₁ a₂ w₁ w₂ k : R3 → ℂ} (hg : MemLp g 3 μB)
    (ha₁ : MemLp a₁ 6 μB) (ha₂ : MemLp a₂ 6 μB) (hw₁ : MemLp w₁ 2 μB ∧ MemLp w₁ 6 μB)
    (hw₂ : MemLp w₂ 2 μB) (hamp : ∀ x ∈ Metric.ball (0 : R3) 1, a₁ x * a₂ x = k x) :
    ∫ x, g x * ((a₁ x + w₁ x) * (a₂ x + w₂ x) - k x) ∂μB =
      (∫ x, g x * a₁ x * w₂ x ∂μB) + (∫ x, g x * a₂ x * w₁ x ∂μB) +
        ∫ x, g x * w₁ x * w₂ x ∂μB := by
  have I1 := integrable_mul3 hg ha₁ hw₂
  have I2 := integrable_mul3 hg ha₂ hw₁.1
  have I3 := integrable_mul3 hg hw₁.2 hw₂
  have e : (fun x => g x * ((a₁ x + w₁ x) * (a₂ x + w₂ x) - k x)) =ᵐ[μB]
      fun x => g x * a₁ x * w₂ x + g x * a₂ x * w₁ x + g x * w₁ x * w₂ x := by
    filter_upwards [ae_mem_ball_μB] with x hx
    rw [← hamp x hx]; ring
  have e1 := integral_add (I1.add I2) I3
  have e2 := integral_add I1 I2
  simp only [Pi.add_apply] at e1 e2
  rw [integral_congr_ae e, e1, e2]

/-- **MS6d: the per-frame `J` bound.** All terms of `habJ_identity` for the CGO pair. -/
theorem norm_habJ_le_frame {P₁ P₂ : MagPot} {R₀ δ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    (hδ : MagDataErrLe P₁ P₂ δ) (hτ : 1 ≤ τ) (U : Rot) (r : ℝ)
    {Φ₁ : HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {DΦ₁ : R3 → HabXDotSp τ (rotHabFrame U) → R3 → ℂ}
    {Φ₂ : HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    {DΦ₂ : R3 → HabXDotSp τ (rotHabFrame U).neg → R3 → ℂ}
    (hR₁ : HabRealise6 τ (rotHabFrame U) Φ₁ DΦ₁) (hR₂ : HabRealise6 τ (rotHabFrame U).neg Φ₂ DΦ₂)
    {B : HabXDotSp τ (rotHabFrame U) →L[ℂ] HabXDotSp τ (rotHabFrame U).neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ (rotHabFrame U) u) (habEmbedDot τ (rotHabFrame U).neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (a₁ a₂ : 𝓢(R3, ℂ)) (ψ₁ : HabXDotSp τ (rotHabFrame U)) (ψ₂ : HabXDotSp τ (rotHabFrame U).neg)
    (hu₁ : IsMagSolB P₁ (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
      (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)))
    (hu₂ : IsMagSolB P₂.negA (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
      (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)))
    {gs : R3 → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) gs) (hsc : HasCompactSupport gs) {K : ℝ}
    (hK : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K)
    (hamp : ∀ x ∈ Metric.ball (0 : R3) 1, a₁ x * a₂ x =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) :
    ‖habJ (fun j => 𝓕 (potDiff P₁ P₂ j)) r U‖ ≤
      (δ * h1NormB (cgoU τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁))
            (cgoG τ (rotHabFrame U) (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)) *
          h1NormB (cgoU τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂))
            (cgoG τ (rotHabFrame U).neg (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) +
        (‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ +
          ‖B‖ * (Real.sqrt ((1 + 4 * |τ|) * (ampM a₁).toReal) * ‖ψ₂‖ +
            ‖ψ₁‖ * Real.sqrt ((1 + 4 * |τ|) * (ampM a₂).toReal) + ‖ψ₁‖ * ‖ψ₂‖))) / (2 * τ) +
      (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
        ((eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
          (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal) +
      ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ +
      (K + 1) * ∫ x, ‖jDot U (potDiff P₁ P₂) x - gs x‖ := by
  have hτ0 : 0 < τ := by linarith
  have hH : ∀ j, Integrable (potDiff P₁ P₂ j) := fun j =>
    memLp_one_iff_integrable.mp ((hP₁.memLp_A (by norm_num) j).sub (hP₂.memLp_A (by norm_num) j))
  have hHB : ∀ j x, x ∉ Metric.ball (0 : R3) 1 → potDiff P₁ P₂ j x = 0 := fun j x hx => by
    have : R₀ < ‖x‖ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx; linarith
    simp [potDiff, hP₁.A0 j x this, hP₂.A0 j x this]
  have hg3 : MemLp (jDot U (potDiff P₁ P₂)) 3 μB := (memLp_jDot hP₁ hP₂ U le_rfl).restrict _
  have ha₁6 : MemLp (⇑a₁) 6 μB := (a₁.memLp 6 volume).restrict _
  have ha₂6 : MemLp (⇑a₂) 6 μB := (a₂.memLp 6 volume).restrict _
  have hw₁ := memLp_Phi_μB hR₁ ψ₁
  have hw₂ := memLp_Phi_μB hR₂ ψ₂
  have hf₁6 : MemLp (cgoF Φ₁ a₁ ψ₁) 6 μB := ha₁6.add hw₁.2
  have hf₂2 : MemLp (cgoF Φ₂ a₂ ψ₂) 2 μB := (((a₂.memLp 2 volume).restrict _).add hw₂.1)
  have hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x)) μB :=
    (integrable_mul3 hg3 hf₁6 hf₂2).congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hsplit := integral_stepZero_cgoF_split hR₁ hR₂ hP₁ hP₂ a₁ a₂ ψ₁ ψ₂
  have hf : Integrable (stepZeroIntegrand P₁ P₂ (cgoF Φ₁ a₁ ψ₁) (cgoDF DΦ₁ a₁ ψ₁)
      (cgoF Φ₂ a₂ ψ₂) (cgoDF DΦ₂ a₂ ψ₂)) μB := hsplit.1.integrableOn
  rw [habJ_identity P₁ P₂ hτ0.ne' U r hs hsc hH hHB hm hf]
  -- the three bounds
  have hX := norm_stepZero_le hA₁ hA₂ hg0₁ hg₁ hg0₂ hg₂ hδ hu₁ hu₂
  have hY := norm_integral_stepZero_cgoF_le hR₁ hR₂ hP₁ hP₂ hR hB a₁ a₂ ψ₁ ψ₂
  have hT2 : ‖∫ x, jDot U (potDiff P₁ P₂) x * (cgoF Φ₁ a₁ ψ₁ x * cgoF Φ₂ a₂ ψ₂ x - Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) ∂μB‖ ≤
      (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal * ((eLpNorm (⇑a₁) 6 μB).toReal * (eLpNorm (Φ₂ ψ₂) 2 μB).toReal +
        (eLpNorm (⇑a₂) 6 μB).toReal * (eLpNorm (Φ₁ ψ₁) 2 μB).toReal) +
      ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ := by
    have := integral_jDot_rem_split hg3 ha₁6 ha₂6 hw₁ hw₂.1 hamp
    simp only [cgoF]
    rw [this]
    refine (norm_add₃_le).trans ?_
    have h1 := norm_integral_mul3_le hg3 ha₁6 hw₂.1
    have h2 := norm_integral_mul3_le hg3 ha₂6 hw₁.1
    nlinarith [h1, h2]
  have hT3 : ‖∫ x, (jDot U (potDiff P₁ P₂) x - gs x) * (Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) - 1) * jKer r U x‖ ≤ (K + 1) * ∫ x, ‖jDot U (potDiff P₁ P₂) x - gs x‖ := by
    have hgi : Integrable (jDot U (potDiff P₁ P₂)) := memLp_one_iff_integrable.mp (memLp_jDot hP₁ hP₂ U (by norm_num))
    have hsi : Integrable gs := hs.continuous.integrable_of_hasCompactSupport hsc
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hgi.sub hsi).norm).const_mul _)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, norm_jKer, mul_one, mul_comm]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one]
    linarith [hK x]
  have hden : ‖(-2 * Complex.I * (τ : ℂ))‖ = 2 * τ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hτ0]; ring
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_div, hden]
  have hXY := (norm_sub_le _ _).trans (add_le_add hX hY)
  have h2τ : 0 < 2 * τ := by linarith
  have hd := div_le_div_of_nonneg_right hXY h2τ.le
  linarith [hT2, hT3, hd]

end MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
