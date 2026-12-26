/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D

/-!
# A `τ`-uniform local `L⁶` bound for the realised remainder (Theorem A, MS6c-2c)

`eLpNorm_six_le_of_realise` gives `‖χΦψ‖_{L⁶} ≤ c‖ψ‖` with `c` depending on the realisation. Here
the Sobolev bound `‖ηu‖₆ ≤ C(Σᵢ‖η∂ᵢu‖₂ + Σᵢ‖∂ᵢη·u‖₂)`, extended from `𝓢` by density, is combined
with `‖ηDΦψ‖₂ ≤ Cτ^{1/2}‖ψ‖` and `‖∂ᵢη·Φψ‖₂ ≤ Cτ^{-1/2}‖ψ‖`, so
`‖ηΦψ‖_{L⁶} ≤ C τ^{1/2}‖ψ‖` with `C` depending on `η` only (`eLpNorm_cut_six_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D

open MeasureTheory Filter Topology
open scoped SchwartzMap ENNReal NNReal LineDeriv
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutDPhi3D

/-- `‖ |dη| u ‖₂ ≤ Σᵢ ‖∂ᵢη · u‖₂`. -/
theorem eLpNorm_fderiv_mul_le (η u : 𝓢(R3, ℂ)) :
    eLpNorm (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) 2 volume ≤
      ∑ i, eLpNorm (fun x => (∂_{unitE i} η : 𝓢(R3, ℂ)) x * u x) 2 volume := by
  have hc : ∀ i, Continuous fun x => (∂_{unitE i} η : 𝓢(R3, ℂ)) x * u x := fun i =>
    (∂_{unitE i} η : 𝓢(R3, ℂ)).continuous.mul u.continuous
  have hf : AEStronglyMeasurable (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) volume :=
    ((Complex.continuous_ofReal.comp ((η.smooth ⊤).continuous_fderiv (by simp)).norm).mul
      u.continuous).aestronglyMeasurable
  set G : Fin 3 → R3 → ℝ := fun i x => ‖(∂_{unitE i} η : 𝓢(R3, ℂ)) x * u x‖
  have hG : (fun x => ∑ i, G i x) = ∑ i ∈ Finset.univ, G i := by
    funext x; rw [Finset.sum_apply]
  calc eLpNorm (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) 2 volume
      ≤ eLpNorm (fun x => ∑ i, G i x) 2 volume := by
        refine eLpNorm_mono_real hf fun x => ?_
        simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          SchwartzMap.lineDerivOp_apply_eq_fderiv, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (opNorm_le_sum_unitE _) (norm_nonneg _)
    _ ≤ ∑ i, eLpNorm (G i) 2 volume := by rw [hG]; exact eLpNorm_sum_le (by norm_num)
    _ = _ := Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hc i).aestronglyMeasurable

/-- **`‖ηΦψ‖_{L⁶} ≤ C τ^{1/2} ‖ψ‖`**, `C` depending on the Schwartz cut-off `η` only. -/
theorem eLpNorm_cut_six_le (η : 𝓢(R3, ℂ)) (hηc : HasCompactSupport ⇑η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
      (DΦ : R3 → HabXDotSp τ F → R3 → ℂ), HabRealise6 τ F Φ DΦ → ∀ ψ : HabXDotSp τ F,
        eLpNorm (fun x => η x * Φ ψ x) 6 volume ≤ ENNReal.ofReal (C * Real.sqrt τ * ‖ψ‖) := by
  have hdc : ∀ i, HasCompactSupport ⇑(∂_{unitE i} η : 𝓢(R3, ℂ)) := fun i => by
    have e : ⇑(∂_{unitE i} η : 𝓢(R3, ℂ)) = fun x => fderiv ℝ η x (unitE i) :=
      funext (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _)
    rw [e]; exact hηc.fderiv_apply (𝕜 := ℝ) _
  choose C1 hC1 h1 using fun i => eLpNorm_cut_DPhi_le η hηc (unitE i)
  choose C2 hC2 h2 using fun i => eLpNorm_cut_Phi_le (∂_{unitE i} η : 𝓢(R3, ℂ)) (hdc i)
  set C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2
  have hS1 : 0 ≤ ∑ i, C1 i := Finset.sum_nonneg fun i _ => hC1 i
  have hS2 : 0 ≤ ∑ i, C2 i := Finset.sum_nonneg fun i _ => hC2 i
  refine ⟨C₀ * (∑ i, C1 i + ∑ i, C2 i), by positivity, fun τ hτ F Φ DΦ hR ψ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hsτ : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.mpr hτ
  obtain ⟨hΦu, hDΦu, hL, hDL, -, -⟩ := id hR
  obtain ⟨L₀, hL₀⟩ := hL η η.continuous hηc
  choose Li hLi using fun i : Fin 3 => hDL (unitE i) η η.continuous hηc
  choose Lg hLg using fun i : Fin 3 =>
    hL (∂_{unitE i} η : 𝓢(R3, ℂ)) (∂_{unitE i} η : 𝓢(R3, ℂ)).continuous (hdc i)
  let Bf : HabXDotSp τ F → ℝ := fun ψ => C₀ * (∑ i, ‖Li i ψ‖ + ∑ i, ‖Lg i ψ‖)
  have hBf : Continuous Bf := continuous_const.mul
    ((continuous_finsetSum _ fun i _ => (Li i).continuous.norm).add
      (continuous_finsetSum _ fun i _ => (Lg i).continuous.norm))
  have hsch : ∀ u : 𝓢(R3, ℂ), eLpNorm (L₀ (habEmbedDot τ F u)) 6 volume ≤
      ENNReal.ofReal (Bf (habEmbedDot τ F u)) := by
    intro u
    have e0 : (L₀ (habEmbedDot τ F u) : R3 → ℂ) =ᵐ[volume] fun x => η x * u x := by
      filter_upwards [hL₀ (habEmbedDot τ F u), hΦu u] with x h1 h2; rw [h1, h2]
    have ei : ∀ i, eLpNorm (fun x => η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x) 2 volume =
        ENNReal.ofReal ‖Li i (habEmbedDot τ F u)‖ := by
      intro i
      rw [← eLpNorm_Lp_two]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hLi i (habEmbedDot τ F u), hDΦu (unitE i) u] with x h1 h2
      rw [h1, h2]
    have eg : ∀ i, eLpNorm (fun x => (∂_{unitE i} η : 𝓢(R3, ℂ)) x * u x) 2 volume =
        ENNReal.ofReal ‖Lg i (habEmbedDot τ F u)‖ := by
      intro i
      rw [← eLpNorm_Lp_two]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hLg i (habEmbedDot τ F u), hΦu u] with x h1 h2
      rw [h1, h2]
    rw [eLpNorm_congr_ae e0]
    refine (eLpNorm_six_cutoff_le η (η.smooth ⊤) hηc u).trans ?_
    refine le_trans (b := (C₀ : ℝ≥0∞) * (∑ i, eLpNorm (fun x => η x *
      (∂_{unitE i} u : 𝓢(R3, ℂ)) x) 2 volume + ∑ i, eLpNorm (fun x =>
        (∂_{unitE i} η : 𝓢(R3, ℂ)) x * u x) 2 volume)) (by gcongr; exact eLpNorm_fderiv_mul_le η u)
      (le_of_eq ?_)
    simp only [ei, eg, Bf]
    rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _,
      ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  have hle : ∀ ψ, eLpNorm (L₀ ψ) 6 volume ≤ ENNReal.ofReal (Bf ψ) := by
    intro ψ
    obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.mp ((denseRange_habEmbedDot τ F) ψ)
    choose u hu using hw
    have hut : Tendsto (fun n => habEmbedDot τ F (u n)) atTop (𝓝 ψ) := by
      simpa only [hu] using hwt
    have hL₀t := (L₀.continuous.tendsto ψ).comp hut
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL₀t).exists_seq_tendsto_ae
    have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6)
      (f := fun k => (L₀ (habEmbedDot τ F (u (ns k))) : R3 → ℂ))
      (fun k => Lp.aestronglyMeasurable _) _ (Lp.aestronglyMeasurable (L₀ ψ)) hae
    have hBt : Tendsto (fun k => ENNReal.ofReal (Bf (habEmbedDot τ F (u (ns k))))) atTop
        (𝓝 (ENNReal.ofReal (Bf ψ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((hBf.tendsto ψ).comp (hut.comp hns.tendsto_atTop))
    refine hfat.trans ?_
    rw [← hBt.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun k => hsch (u (ns k)))
  have hLi' : ∀ i, ‖Li i ψ‖ ≤ C1 i * Real.sqrt τ * ‖ψ‖ := fun i => by
    rw [Lp.norm_def, eLpNorm_congr_ae (hLi i ψ)]
    exact ENNReal.toReal_le_of_le_ofReal (by have := hC1 i; positivity) (h1 i τ hτ F Φ DΦ hR ψ)
  have hLg' : ∀ i, ‖Lg i ψ‖ ≤ C2 i * Real.sqrt τ * ‖ψ‖ := fun i => by
    rw [Lp.norm_def, eLpNorm_congr_ae (hLg i ψ)]
    refine (ENNReal.toReal_le_of_le_ofReal (by have := hC2 i; positivity)
      (h2 i τ hτ F Φ DΦ hR ψ)).trans ?_
    have hψ := norm_nonneg ψ
    have : C2 i / Real.sqrt τ ≤ C2 i * Real.sqrt τ := by
      rw [div_le_iff₀ (by linarith), mul_assoc, Real.mul_self_sqrt hτ0.le]
      nlinarith [hC2 i]
    exact mul_le_mul_of_nonneg_right this hψ
  rw [← eLpNorm_congr_ae (hL₀ ψ)]
  refine (hle ψ).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Bf]
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg
  calc ∑ i, ‖Li i ψ‖ + ∑ i, ‖Lg i ψ‖ ≤ ∑ i, C1 i * Real.sqrt τ * ‖ψ‖ + ∑ i, C2 i * Real.sqrt τ * ‖ψ‖ :=
        add_le_add (Finset.sum_le_sum fun i _ => hLi' i) (Finset.sum_le_sum fun i _ => hLg' i)
    _ = (∑ i, C1 i + ∑ i, C2 i) * (Real.sqrt τ * ‖ψ‖) := by
        rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticCutSix3D
