/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D

/-!
# The size of the CGO solutions on `B` (Theorem A, MS6c-2c, first piece)

The data term of the `J` identity is `∫_B s(u₁, u₂)` for the two CGO solutions, bounded by
`δ ‖u₁‖_{H¹(B)} ‖u₂‖_{H¹(B)}` (`norm_stepZero_le`). Here: `|e^{x·ζ}| ≤ e^{|τ|‖x‖}`, `|ζⱼ| ≤ 2|τ|`, so
`‖e^{x·ζ} f‖_{H¹(B)} ≤ e^{|τ|}((1 + 6|τ|)‖f‖_{L²(B)} + Σⱼ‖Dⱼf‖_{L²(B)})` (`h1NormB_cgo_le`), and for
`f = a + Φψ` with a realisation `Φ` (`h1NormB_cgo_amp_le`)
`‖u‖_{H¹(B)} ≤ e^{τ}((1 + 6τ)(‖a‖_{L²(B)} + C τ^{-1/2}‖ψ‖) + Σⱼ(‖∂ⱼa‖_{L²(B)} + C τ^{1/2}‖ψ‖))`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

open MeasureTheory Filter
open scoped SchwartzMap ENNReal LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D

/-- `|e^{x·ζ}| = e^{τ ⟨e₁, x⟩} ≤ e^{|τ| ‖x‖}`. -/
theorem norm_habCGOExp_le (τ : ℝ) (F : HabFrame) (x : R3) :
    ‖habCGOExp τ F x‖ ≤ Real.exp (|τ| * ‖x‖) := by
  rw [habCGOExp, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (∑ j, habZeta τ F j * (x j : ℂ)).re = τ * inner ℝ F.e1 x := by
    rw [real_inner_eq_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [habZeta, Complex.mul_re]; ring
  rw [hre]
  calc τ * inner ℝ F.e1 x ≤ |τ * inner ℝ F.e1 x| := le_abs_self _
    _ = |τ| * |inner ℝ F.e1 x| := abs_mul _ _
    _ ≤ |τ| * (‖F.e1‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm _ _
    _ = |τ| * ‖x‖ := by rw [F.norm_e1, one_mul]

/-- `|ζⱼ| ≤ 2|τ|`. -/
theorem norm_habZeta_le (τ : ℝ) (F : HabFrame) (j : Fin 3) : ‖habZeta τ F j‖ ≤ 2 * |τ| := by
  have h1 : |F.e1 j| ≤ 1 := by
    have := PiLp.norm_apply_le F.e1 j; rw [F.norm_e1] at this; simpa using this
  have h2 : |F.e2 j| ≤ 1 := by
    have := PiLp.norm_apply_le F.e2 j; rw [F.norm_e2] at this; simpa using this
  rw [habZeta]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul]
  nlinarith [abs_nonneg τ]

/-- `L²(B)` norms: a pointwise bound by two `L²(B)` functions passes to the norms. -/
theorem toReal_eLpNorm_le_two {g h₁ h₂ : R3 → ℂ} (hg : AEStronglyMeasurable g μB)
    (h1 : MemLp h₁ 2 μB) (h2 : MemLp h₂ 2 μB)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : ∀ᵐ x ∂μB, ‖g x‖ ≤ a * ‖h₁ x‖ + b * ‖h₂ x‖) :
    (eLpNorm g 2 μB).toReal ≤ a * (eLpNorm h₁ 2 μB).toReal + b * (eLpNorm h₂ 2 μB).toReal := by
  have hm1 : AEStronglyMeasurable (fun x => a * ‖h₁ x‖) μB := h1.aestronglyMeasurable.norm.const_mul a
  have hm2 : AEStronglyMeasurable (fun x => b * ‖h₂ x‖) μB := h2.aestronglyMeasurable.norm.const_mul b
  have e1 : eLpNorm (fun x => a * ‖h₁ x‖) 2 μB = ENNReal.ofReal a * eLpNorm h₁ 2 μB := by
    have := eLpNorm_const_smul a (fun x => ‖h₁ x‖) 2 μB
    rw [show (fun x => a * ‖h₁ x‖) = a • (fun x => ‖h₁ x‖) from rfl, this, eLpNorm_norm h₁ h1.aestronglyMeasurable,
      Real.eNorm_eq_ofReal ha]
  have e2 : eLpNorm (fun x => b * ‖h₂ x‖) 2 μB = ENNReal.ofReal b * eLpNorm h₂ 2 μB := by
    have := eLpNorm_const_smul b (fun x => ‖h₂ x‖) 2 μB
    rw [show (fun x => b * ‖h₂ x‖) = b • (fun x => ‖h₂ x‖) from rfl, this, eLpNorm_norm h₂ h2.aestronglyMeasurable,
      Real.eNorm_eq_ofReal hb]
  have hmain : eLpNorm g 2 μB ≤ ENNReal.ofReal a * eLpNorm h₁ 2 μB +
      ENNReal.ofReal b * eLpNorm h₂ 2 μB := by
    calc eLpNorm g 2 μB ≤ eLpNorm (fun x => a * ‖h₁ x‖ + b * ‖h₂ x‖) 2 μB := by
          refine eLpNorm_mono_ae_real hg (hle.mono fun x hx => ?_)
          exact hx
      _ ≤ eLpNorm (fun x => a * ‖h₁ x‖) 2 μB + eLpNorm (fun x => b * ‖h₂ x‖) 2 μB :=
          eLpNorm_add_le (by norm_num)
      _ = _ := by rw [e1, e2]
  have hfin : ENNReal.ofReal a * eLpNorm h₁ 2 μB + ENNReal.ofReal b * eLpNorm h₂ 2 μB ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.eLpNorm_ne_top⟩
  refine (ENNReal.toReal_mono hfin hmain).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.eLpNorm_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.eLpNorm_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem ae_mem_ball_μB : ∀ᵐ x ∂μB, x ∈ Metric.ball (0 : R3) 1 :=
  ae_restrict_mem measurableSet_ball

/-- `‖v‖_{H¹(B)} ≤ ‖v‖_{L²(B)} + Σⱼ ‖Gⱼ‖_{L²(B)}`. -/
theorem h1NormB_le_sum (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) :
    h1NormB u G ≤ (eLpNorm u 2 μB).toReal + ∑ j, (eLpNorm (G j) 2 μB).toReal := by
  rw [h1NormB]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three]
  have := ENNReal.toReal_nonneg (a := eLpNorm u 2 μB)
  have := ENNReal.toReal_nonneg (a := eLpNorm (G 0) 2 μB)
  have := ENNReal.toReal_nonneg (a := eLpNorm (G 1) 2 μB)
  have := ENNReal.toReal_nonneg (a := eLpNorm (G 2) 2 μB)
  nlinarith [mul_nonneg ‹0 ≤ (eLpNorm u 2 μB).toReal› ‹0 ≤ (eLpNorm (G 0) 2 μB).toReal›]

/-- **`‖e^{x·ζ} f‖_{H¹(B)} ≤ e^{|τ|}((1 + 6|τ|)‖f‖_{L²(B)} + Σⱼ ‖Dⱼ f‖_{L²(B)})`.** -/
theorem h1NormB_cgo_le (τ : ℝ) (F : HabFrame) {f : R3 → ℂ} {Df : Fin 3 → R3 → ℂ}
    (hf : MemLp f 2 μB) (hDf : ∀ j, MemLp (Df j) 2 μB) :
    h1NormB (cgoU τ F f) (cgoG τ F f Df) ≤ Real.exp |τ| *
      ((1 + 6 * |τ|) * (eLpNorm f 2 μB).toReal + ∑ j, (eLpNorm (Df j) 2 μB).toReal) := by
  have hE : ∀ᵐ x ∂μB, ‖habCGOExp τ F x‖ ≤ Real.exp |τ| := by
    filter_upwards [ae_mem_ball_μB] with x hx
    refine (norm_habCGOExp_le τ F x).trans (Real.exp_le_exp.mpr ?_)
    have : ‖x‖ < 1 := by simpa using hx
    nlinarith [abs_nonneg τ, norm_nonneg x]
  have hcE : Continuous (habCGOExp τ F) := (contDiff_habCGOExp τ F).continuous
  have hz : MemLp (fun _ : R3 => (0 : ℂ)) 2 μB := MemLp.zero' (ε := ℂ)
  have hu : (eLpNorm (cgoU τ F f) 2 μB).toReal ≤ Real.exp |τ| * (eLpNorm f 2 μB).toReal := by
    have := toReal_eLpNorm_le_two (g := cgoU τ F f) (hcE.aestronglyMeasurable.mul hf.aestronglyMeasurable) hf hz (Real.exp_pos _).le le_rfl
      (hE.mono fun x hx => by
        simp only [cgoU, norm_mul, norm_zero, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    simpa using this
  have hG : ∀ j, (eLpNorm (cgoG τ F f Df j) 2 μB).toReal ≤
      Real.exp |τ| * (eLpNorm (Df j) 2 μB).toReal +
        Real.exp |τ| * (2 * |τ|) * (eLpNorm f 2 μB).toReal := fun j => by
    refine toReal_eLpNorm_le_two (g := cgoG τ F f Df j) (hcE.aestronglyMeasurable.mul ((hDf j).aestronglyMeasurable.add
      (hf.aestronglyMeasurable.const_mul (habZeta τ F j)))) (hDf j) hf (Real.exp_pos _).le (by positivity) ?_
    filter_upwards [hE] with x hx
    simp only [cgoG, norm_mul]
    calc ‖habCGOExp τ F x‖ * ‖Df j x + habZeta τ F j * f x‖
        ≤ Real.exp |τ| * (‖Df j x‖ + 2 * |τ| * ‖f x‖) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr; exact norm_habZeta_le τ F j
      _ = _ := by ring
  refine (h1NormB_le_sum _ _).trans ?_
  simp only [Fin.sum_univ_three] at hG ⊢
  nlinarith [hG 0, hG 1, hG 2, hu]

/-- A function on `ℝ³` with `‖k‖_{L²} ≤ r` has `‖k‖_{L²(B)} ≤ r`. -/
theorem toReal_eLpNorm_μB_le {k : R3 → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm k 2 volume ≤ ENNReal.ofReal r) : (eLpNorm k 2 μB).toReal ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr ((eLpNorm_mono_measure k Measure.restrict_le_self).trans h)

theorem memLp_μB_schwartz (a : 𝓢(R3, ℂ)) : MemLp (⇑a) 2 μB := (a.memLp 2 volume).restrict _

theorem pd_eq_schwartz (a : 𝓢(R3, ℂ)) (j : Fin 3) :
    (fun x => pd j a x) = ⇑(∂_{unitE j} a : 𝓢(R3, ℂ)) :=
  funext (UnboundedMagneticCGO3D.pd_schwartz a j)

/-- **The `H¹(B)` size of a CGO solution `e^{x·ζ}(a + Φψ)`**, uniformly in the frame, the
realisation and the amplitude: `‖u‖_{H¹(B)} ≤ e^{τ}((1 + 6τ)(‖a‖_{L²(B)} + C τ^{-1/2}‖ψ‖) +
Σⱼ(‖∂ⱼa‖_{L²(B)} + C τ^{1/2}‖ψ‖))`. -/
theorem exists_h1NormB_cgo_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ (a : 𝓢(R3, ℂ))
      (ψ : HabXDotSp τ F),
        h1NormB (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) ≤
          Real.exp τ * ((1 + 6 * τ) * ((eLpNorm a 2 μB).toReal + C / Real.sqrt τ * ‖ψ‖) +
            ∑ j, ((eLpNorm (fun x => pd j a x) 2 μB).toReal + C * Real.sqrt τ * ‖ψ‖)) := by
  obtain ⟨χ, hχc, hχ1⟩ := exists_schwartz_test_one 0
  have hχB : ∀ᵐ x ∂μB, χ x = 1 := by
    filter_upwards [ae_mem_ball_μB] with x hx
    exact hχ1 x (by simpa using hx)
  obtain ⟨C1, hC1, h1⟩ := eLpNorm_cut_Phi_le χ hχc
  choose C2 hC2 h2 using fun j : Fin 3 => eLpNorm_cut_DPhi_le χ hχc (unitE j)
  have hS : 0 ≤ ∑ j, C2 j := Finset.sum_nonneg fun j _ => hC2 j
  refine ⟨C1 + ∑ j, C2 j, by linarith, fun τ hτ F Φ DΦ hR a ψ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hψ := norm_nonneg ψ
  have hCj : ∀ j, C2 j ≤ C1 + ∑ j, C2 j := fun j => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hC2 j) (Finset.mem_univ j)
    linarith
  have hcf := memLp_cut_Phi hR ψ χ χ.continuous hχc
  have hA := memLp_μB_schwartz a
  have hf : MemLp (cgoF Φ a ψ) 2 μB := by
    refine (hA.add (hcf.1.restrict _)).ae_eq ?_
    filter_upwards [hχB] with x hx
    simp [cgoF, hx]
  have hpdj : ∀ j, MemLp (fun x => pd j a x) 2 μB := fun j => by
    rw [pd_eq_schwartz]; exact memLp_μB_schwartz _
  have hDf : ∀ j, MemLp (cgoDF DΦ a ψ j) 2 μB := fun j => by
    refine ((hpdj j).add ((hcf.2.2 j).restrict _)).ae_eq ?_
    filter_upwards [hχB] with x hx
    simp [cgoDF, hx]
  have hfb : (eLpNorm (cgoF Φ a ψ) 2 μB).toReal ≤
      (eLpNorm a 2 μB).toReal + (C1 + ∑ j, C2 j) / Real.sqrt τ * ‖ψ‖ := by
    have e := toReal_eLpNorm_le_two hf.aestronglyMeasurable hA (hcf.1.restrict _) zero_le_one
      zero_le_one (by filter_upwards [hχB] with x hx; simp [cgoF, hx, norm_add_le])
    have e2 := toReal_eLpNorm_μB_le (mul_nonneg (div_nonneg hC1 hsτ.le) hψ) (h1 τ hτ F Φ DΦ hR ψ)
    have e3 : C1 / Real.sqrt τ * ‖ψ‖ ≤ (C1 + ∑ j, C2 j) / Real.sqrt τ * ‖ψ‖ := by
      gcongr; linarith
    linarith
  have hDfb : ∀ j, (eLpNorm (cgoDF DΦ a ψ j) 2 μB).toReal ≤
      (eLpNorm (fun x => pd j a x) 2 μB).toReal + (C1 + ∑ j, C2 j) * Real.sqrt τ * ‖ψ‖ := by
    intro j
    have e := toReal_eLpNorm_le_two (hDf j).aestronglyMeasurable (hpdj j) ((hcf.2.2 j).restrict _)
      zero_le_one zero_le_one (by filter_upwards [hχB] with x hx; simp [cgoDF, hx, norm_add_le])
    have e2 := toReal_eLpNorm_μB_le (mul_nonneg (mul_nonneg (hC2 j) hsτ.le) hψ) (h2 j τ hτ F Φ DΦ hR ψ)
    have e3 : C2 j * Real.sqrt τ * ‖ψ‖ ≤ (C1 + ∑ j, C2 j) * Real.sqrt τ * ‖ψ‖ := by
      gcongr; exact hCj j
    linarith
  refine (h1NormB_cgo_le τ F hf hDf).trans ?_
  rw [abs_of_pos hτ0]
  gcongr with j _
  · exact hDfb j

end MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
