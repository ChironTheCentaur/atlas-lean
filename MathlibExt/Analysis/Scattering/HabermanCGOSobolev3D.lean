/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGORealise3D
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# `L⁶_loc` for the realised CGO function (AH93, CGO rung C)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Section 2: the CGO correction `ψ` lies in
`H¹_loc ⊂ L⁶_loc`, which with `a ∈ L³` makes `ψ a ∈ L²_loc` (Hölder).

`exists_habH1Realise` (rung 3b) realises every `ψ ∈ Ẋ^{1/2}_ζ` as one function `Φψ` with weak
derivatives `DΦ m ψ`, both continuous into `L²` after a cut-off. Here: `χ Φψ ∈ L⁶` for every
continuous compactly supported `χ`. Mathlib's Gagliardo–Nirenberg–Sobolev inequality
(`eLpNorm_le_eLpNorm_fderiv_of_eq`, `p = 2`, `p' = 6`, `n = 3`) gives the bound for a smooth
cut-off `η` times a Schwartz `u`; a general `ψ` is a limit of `ι u_n`, the cut-off realisations
converge in `L²`, hence a.e. along a subsequence, and Fatou (`Lp.eLpNorm_lim_le_liminf_eLpNorm`)
keeps the `L⁶` bound.

## Main results

* `eLpNorm_six_cutoff_le`: `‖η u‖_{L⁶} ≤ C (∑ᵢ ‖η ∂ᵢ u‖_{L²} + ‖ |dη| u ‖_{L²})`.
* `memLp_six_of_realise`: `χ Φψ ∈ L⁶` from the realisation data.
* `exists_habH1Realise6`: `exists_habH1Realise` plus `χ Φψ ∈ L⁶`.
* `memLp_two_smul_of_six`: `L⁶ · L³ ⊂ L²` (for the cross facts of `HabBrownPairX`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

open MeasureTheory Real Set Metric SchwartzMap Filter Topology LineDeriv
open scoped ENNReal NNReal SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The unit vectors of `ℝ³`. -/
def unitE (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- `‖L‖ ≤ ∑ᵢ ‖L eᵢ‖` for a linear map on `ℝ³`. -/
theorem opNorm_le_sum_unitE (L : R3 →L[ℝ] ℂ) : ‖L‖ ≤ ∑ i, ‖L (unitE i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    fun v => ?_
  have hv : v = ∑ i, v i • unitE i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [unitE]
  calc ‖L v‖ = ‖∑ i, v i • L (unitE i)‖ := by
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • L (unitE i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖L (unitE i)‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i, ‖L (unitE i)‖) * ‖v‖ := by rw [Finset.sum_mul]

theorem norm_smul_clm_le (c : ℂ) (L : R3 →L[ℝ] ℂ) : ‖c • L‖ ≤ ‖c‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)

theorem finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

/-- **Gagliardo–Nirenberg–Sobolev for a cut-off Schwartz function**: for smooth compactly
supported `η` and Schwartz `u`,
`‖η u‖_{L⁶} ≤ C (∑ᵢ ‖η ∂ᵢ u‖_{L²} + ‖ |dη| u ‖_{L²})`. -/
theorem eLpNorm_six_cutoff_le (η : R3 → ℂ) (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η)
    (hηc : HasCompactSupport η) (u : 𝓢(R3, ℂ)) :
    eLpNorm (fun x => η x * u x) 6 volume ≤
      (SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2 : ℝ≥0∞) *
        (∑ i, eLpNorm (fun x => η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x) 2 volume +
          eLpNorm (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) 2 volume) := by
  have hw : ContDiff ℝ 1 (fun x => η x * u x) :=
    (hη.of_le (by exact_mod_cast le_top)).mul ((u.smooth ⊤).of_le (by exact_mod_cast le_top))
  have hwc : HasCompactSupport (fun x => η x * u x) := hηc.mul_right
  have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure R3)) (F := ℂ) hw hwc
    (p := 2) (p' := 6) (by norm_num) (by rw [finrank_R3]; norm_num)
    (by rw [finrank_R3]; norm_num)
  refine hgns.trans (mul_le_mul_right ?_ _)
  have hηd : Differentiable ℝ η := hη.differentiable (by simp)
  have hud : Differentiable ℝ (u : R3 → ℂ) := u.differentiable
  have hpt : ∀ x, ‖fderiv ℝ (fun x => η x * u x) x‖ ≤
      ∑ i, ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖ + ‖(‖fderiv ℝ η x‖ : ℂ) * u x‖ := by
    intro x
    have h1 : fderiv ℝ (fun x => η x * u x) x = η x • fderiv ℝ u x + u x • fderiv ℝ η x :=
      fderiv_mul (hηd x) (hud x)
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_smul_clm_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (opNorm_le_sum_unitE _) (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [norm_mul, lineDerivOp_apply_eq_fderiv]
    · refine (norm_smul_clm_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_comm]
  have hm : ∀ i, AEStronglyMeasurable (fun x => η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x) volume :=
    fun i => (hη.continuous.mul (∂_{unitE i} u : 𝓢(R3, ℂ)).continuous).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) volume :=
    ((Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).norm)).mul
      u.continuous).aestronglyMeasurable
  have hdw : AEStronglyMeasurable (fderiv ℝ (fun x => η x * u x)) volume :=
    (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hsum : eLpNorm (fun x => ∑ i, ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖) 2 volume ≤
      ∑ i, eLpNorm (fun x => ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖) 2 volume := by
    have := eLpNorm_sum_le (μ := (volume : Measure R3)) (p := 2) (s := Finset.univ)
      (f := fun i x => ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖) (by norm_num)
    simpa only [Finset.sum_fn] using this
  calc eLpNorm (fderiv ℝ (fun x => η x * u x)) 2 volume
      ≤ eLpNorm (fun x => ∑ i, ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖ +
          ‖(‖fderiv ℝ η x‖ : ℂ) * u x‖) 2 volume := eLpNorm_mono_real hdw hpt
    _ ≤ eLpNorm (fun x => ∑ i, ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖) 2 volume +
          eLpNorm (fun x => ‖(‖fderiv ℝ η x‖ : ℂ) * u x‖) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ (∑ i, eLpNorm (fun x => ‖η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x‖) 2 volume) +
          eLpNorm (fun x => ‖(‖fderiv ℝ η x‖ : ℂ) * u x‖) 2 volume := by
        gcongr
    _ = _ := by
        rw [eLpNorm_norm _ hg]
        congr 1
        exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hm i)

theorem eLpNorm_Lp_two (f : Lp ℂ 2 (volume : Measure R3)) :
    eLpNorm f 2 volume = ENNReal.ofReal ‖f‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

/-- A smooth compactly supported cut-off equal to `1` on the support of a compactly supported
`χ`. -/
theorem exists_cutoff_one {χ : R3 → ℂ} (hχc : HasCompactSupport χ) :
    ∃ η : R3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
      ∀ x, χ x * η x = χ x := by
  obtain ⟨R, hR⟩ := hχc.isBounded.subset_closedBall (0 : R3)
  let b : ContDiffBump (0 : R3) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, fun x => ?_⟩
  by_cases hx : χ x = 0
  · simp [hx]
  · have hxs : x ∈ closedBall (0 : R3) (max R 1) :=
      closedBall_subset_closedBall (le_max_left _ _) (hR (subset_tsupport _ hx))
    simp [b.one_of_mem_closedBall hxs]

/-- **`L⁶_loc` for the realised `Ẋ^{1/2}_ζ` function.** From the realisation data of
`exists_habH1Realise` (`Φ, DΦ` with `Φ (ι u) = u`, `DΦ m (ι u) = ∂_m u`, and `χ Φ`, `χ DΦ`
continuous into `L²` for every continuous compactly supported `χ`), `χ Φψ ∈ L⁶` for every
`ψ ∈ Ẋ^{1/2}_ζ`. On Schwartz `ψ` this is Gagliardo–Nirenberg–Sobolev applied to `η u`; a general
`ψ` is an `L²`-limit, a.e. along a subsequence, and Fatou keeps the `L⁶` bound. -/
theorem memLp_six_of_realise {τ : ℝ} {F : HabFrame} (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ)
    (hΦu : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦu : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    (hL : ∀ χ : R3 → ℂ, Continuous χ → HasCompactSupport χ →
      ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
        ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * Φ ψ x)
    (hDL : ∀ (m : R3) (χ : R3 → ℂ), Continuous χ → HasCompactSupport χ →
      ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
        ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * DΦ m ψ x)
    (ψ : HabXDotSp τ F) {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => χ x * Φ ψ x) 6 volume := by
  obtain ⟨η, hη, hηc, hχη⟩ := exists_cutoff_one hχc
  have hηg : Continuous fun x => (‖fderiv ℝ η x‖ : ℂ) :=
    Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).norm)
  have hηgc : HasCompactSupport fun x => (‖fderiv ℝ η x‖ : ℂ) :=
    (hηc.fderiv (𝕜 := ℝ)).norm.comp_left Complex.ofReal_zero
  obtain ⟨L₀, hL₀⟩ := hL η hη.continuous hηc
  obtain ⟨Lg, hLg⟩ := hL _ hηg hηgc
  choose Li hLi using fun i : Fin 3 => hDL (unitE i) η hη.continuous hηc
  set C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2
  let Bf : HabXDotSp τ F → ℝ := fun ψ => C * (∑ i, ‖Li i ψ‖ + ‖Lg ψ‖)
  have hBf : Continuous Bf := continuous_const.mul
    ((continuous_finsetSum _ fun i _ => (Li i).continuous.norm).add Lg.continuous.norm)
  -- the bound on Schwartz functions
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
    have eg : eLpNorm (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) 2 volume =
        ENNReal.ofReal ‖Lg (habEmbedDot τ F u)‖ := by
      rw [← eLpNorm_Lp_two]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hLg (habEmbedDot τ F u), hΦu u] with x h1 h2
      rw [h1, h2]
    rw [eLpNorm_congr_ae e0]
    refine (eLpNorm_six_cutoff_le η hη hηc u).trans (le_of_eq ?_)
    simp only [ei, eg, Bf]
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ => norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  -- density + Fatou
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
    (ENNReal.continuous_ofReal.tendsto _).comp ((hBf.tendsto ψ).comp (hut.comp hns.tendsto_atTop))
  have hle : eLpNorm (L₀ ψ) 6 volume ≤ ENNReal.ofReal (Bf ψ) := by
    refine hfat.trans ?_
    rw [← hBt.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun k => hsch (u (ns k)))
  have h6 : MemLp (L₀ ψ) 6 volume := hle.trans_lt ENNReal.ofReal_lt_top
  have hηΦ : MemLp (fun x => η x * Φ ψ x) 6 volume := h6.ae_eq (hL₀ ψ)
  obtain ⟨K, hK⟩ := hχ.bounded_above_of_compact_support hχc
  have heq : (fun x => χ x * Φ ψ x) = fun x => χ x * (η x * Φ ψ x) := by
    funext x; rw [← mul_assoc, hχη]
  rw [heq]
  refine hηΦ.of_le_mul (c := K) (hχ.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (L₀ ψ)).congr (hL₀ ψ)))
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

/-- Hölder `L⁶ · L³ ⊂ L²`: the product the cross facts of `HabBrownPairX` need. -/
theorem memLp_two_smul_of_six {f : R3 → ℝ} {a : R3 → R3} (hf : MemLp f 6 volume)
    (ha : MemLp a 3 volume) : MemLp (fun x => f x • a x) 2 volume := by
  have : ENNReal.HolderTriple 6 3 2 := ⟨by
    rw [show (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1
    rw [← NNReal.coe_inj]
    push_cast
    norm_num⟩
  exact hf.smul ha

/-- **`exists_habH1Realise` with `L⁶_loc`.** The realisation of `Ẋ^{1/2}_ζ` (one function `Φψ`
with weak derivatives `DΦ m ψ`, `χ Φ` and `χ DΦ` continuous into `L²`) has, in addition,
`χ Φψ ∈ L⁶` for every continuous compactly supported `χ` (Sobolev, `H¹ ⊂ L⁶` in `ℝ³`). -/
theorem exists_habH1Realise6 {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) :
    ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
      (∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u) ∧
      (∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ))) ∧
      (∀ χ : R3 → ℂ, Continuous χ → HasCompactSupport χ →
        ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
          ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * Φ ψ x) ∧
      (∀ (m : R3) (χ : R3 → ℂ), Continuous χ → HasCompactSupport χ →
        ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
          ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * DΦ m ψ x) ∧
      (∀ (ψ : HabXDotSp τ F) (m : R3) (θ : R3 → ℂ),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ → HasCompactSupport θ →
          ∫ x, Φ ψ x * fderiv ℝ θ x m = -∫ x, DΦ m ψ x * θ x) ∧
      (∀ (ψ : HabXDotSp τ F) (χ : R3 → ℂ), Continuous χ → HasCompactSupport χ →
        MemLp (fun x => χ x * Φ ψ x) 6 volume) := by
  obtain ⟨Φ, DΦ, hΦu, hDΦu, hL, hDL, hweak⟩ := exists_habH1Realise hτ F
  exact ⟨Φ, DΦ, hΦu, hDΦu, hL, hDL, hweak,
    fun ψ χ hχ hχc => memLp_six_of_realise Φ DΦ hΦu hDΦu hL hDL ψ hχ hχc⟩

end MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
