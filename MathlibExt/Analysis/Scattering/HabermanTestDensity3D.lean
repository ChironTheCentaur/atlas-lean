/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
public import MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Haberman `W^{1,3}` Calderón (AH93): density of Schwartz tests (the `HabermanTestDensity` piece)

`HabermanTestDensity a₁ a₂ G h` says that equality of the two weak forms `⟨q_{a_i}, φ⟩` on all
Schwartz tests extends to Alessandrini's test pair `(w, ∇w) = (G h, G((a₁+a₂)h + (a₁-a₂)))`.
Here it is proved under explicit hypotheses, by mollification.

## Main results (0 hypotheses)

* `lintegral_sq_conv_sub_le`: the `L²(ℝ³)` approximate identity: for `f ∈ L²`, a normed bump
  `ρ` with small enough outer radius has `∫ ‖ρ ⋆ f - f‖² ≤ η`.
* `fderiv_molT_apply`: `∂_v (ρ ⋆ w) = ⟪ρ ⋆ ∇w, v⟫` for a weak gradient `∇w`.
* `habPotFormR_eq_of_weakGrad`: for `a₁, a₂ ∈ L²` with equal Schwartz pairings, the real pairings
  agree on every bounded, integrable, compactly supported `w` with weak gradient `∇w ∈ L²`.
* `habermanTestDensity_of_weakGrad`: the #1024 piece `HabermanTestDensity` (definition unchanged)
  from those hypotheses on `w = G h`.

## Capstone (CONDITIONAL)

* `haberman_w13_calderon_3D_of_brown_weakGrad_conditional`: the #1060 capstone with
  `HabermanTestDensity` replaced by the explicit regularity of Alessandrini's test function.
  Remaining named hypotheses: `HabermanGoodFrames` (AH81 Thm 5.3), `HabermanCGOSolutions`,
  `EqualData → HabermanBrownIdentityR`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanTestDensity3D

open MeasureTheory Filter Topology Metric
open scoped ENNReal Convolution

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the `L²` approximate identity on `ℝ³` -/

section L2

/-- `L²` translation continuity: `s ↦ ∫ ‖L(x - s) - L x‖²` is small near `0`. -/
theorem exists_translate_sq_le (L : Lp R3 2 (volume : Measure R3)) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ s : R3, ‖s‖ < δ → ∫⁻ x, ‖L (x - s) - L x‖ₑ ^ (2 : ℝ) ≤ η := by
  let T : C(R3 × R3, R3) := ⟨fun z => z.2 - z.1, continuous_snd.sub continuous_fst⟩
  have hT : ∀ s : R3, MeasurePreserving (T.curry s) volume volume :=
    fun s => measurePreserving_sub_right volume s
  let S : R3 → Lp R3 2 (volume : Measure R3) :=
    fun s => Lp.compMeasurePreserving (T.curry s) (hT s) L
  have hS : Continuous S :=
    (continuous_const : Continuous fun _ : R3 => L).compMeasurePreservingLp
      T.curry.continuous hT ENNReal.ofNat_ne_top
  have hLm : Measurable (L : R3 → R3) := (Lp.stronglyMeasurable L).measurable
  have heq : ∀ s : R3, ∫⁻ x, ‖L (x - s) - L x‖ₑ ^ (2 : ℝ) = edist (S s) L ^ (2 : ℝ) := by
    intro s
    rw [Lp.edist_def]
    have hsub : ((S s : R3 → R3) - (L : R3 → R3)) =ᵐ[volume] fun x => L (x - s) - L x := by
      filter_upwards [Lp.coeFn_compMeasurePreserving L (hT s)] with x hx
      change S s x - L x = L (x - s) - L x
      rw [hx]
      rfl
    rw [eLpNorm_congr_ae hsub]
    have hmeas : AEStronglyMeasurable (fun x : R3 => L (x - s) - L x) volume :=
      ((hLm.comp (measurable_id.sub measurable_const)).sub hLm).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hc : Continuous fun s => edist (S s) L ^ (2 : ℝ) :=
    (ENNReal.continuous_rpow_const).comp (hS.edist continuous_const)
  have h0 : edist (S 0) L ^ (2 : ℝ) = 0 := by
    rw [← heq]; simp
  have hev : ∀ᶠ s in 𝓝 (0 : R3), edist (S s) L ^ (2 : ℝ) < η := by
    have := hc.tendsto 0
    rw [h0] at this
    exact this (gt_mem_nhds hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [heq]
  exact (hball (by simpa using hs)).le

/-- Jensen for the square, on a probability measure: `(∫ g)² ≤ ∫ g²`. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) :
    (∫⁻ a, g a ∂ν) ^ (2 : ℝ) ≤ ∫⁻ a, g a ^ (2 : ℝ) ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun _ => 1) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  calc (∫⁻ a, g a ∂ν) ^ (2 : ℝ) ≤ ((∫⁻ a, g a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (by simpa using h) (by norm_num)
    _ = ∫⁻ a, g a ^ (2 : ℝ) ∂ν := by
        rw [← ENNReal.rpow_mul]; norm_num

variable (φ : ContDiffBump (0 : R3))

/-- The normed bump as a density: `∫⁻ ρ = 1`. -/
theorem lintegral_ofReal_normed :
    ∫⁻ t, ENNReal.ofReal (φ.normed volume t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

/-- Jensen against the bump: `(∫ ρ g)² ≤ ∫ ρ g²`. -/
theorem sq_lintegral_normed_mul_le {g : R3 → ℝ≥0∞} (hg : AEMeasurable g volume) :
    (∫⁻ t, ENNReal.ofReal (φ.normed volume t) * g t) ^ (2 : ℝ) ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * g t ^ (2 : ℝ) := by
  have hm : Measurable fun t => ENNReal.ofReal (φ.normed volume t) :=
    ENNReal.measurable_ofReal.comp φ.continuous_normed.measurable
  have : IsProbabilityMeasure ((volume : Measure R3).withDensity
      fun t => ENNReal.ofReal (φ.normed volume t)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ofReal_normed]⟩
  have h := sq_lintegral_le (ν := (volume : Measure R3).withDensity
      fun t => ENNReal.ofReal (φ.normed volume t))
      (hg.mono_ac (withDensity_absolutelyContinuous _ _))
  rwa [lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable hg,
    lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable (hg.pow_const _)] at h

/-- **`L²(ℝ³)` approximate identity.** For `L ∈ L²` and `η > 0` there is `δ > 0` such that every
normed bump with outer radius `< δ` has `∫ ‖ρ ⋆ L - L‖² ≤ η`. -/
theorem lintegral_sq_conv_sub_le (L : Lp R3 2 (volume : Measure R3)) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : R3), φ.rOut < δ →
      ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : R3 → R3)) x -
        L x‖ₑ ^ (2 : ℝ) ≤ η := by
  obtain ⟨δ, hδ, htr⟩ := exists_translate_sq_le L hη
  refine ⟨δ, hδ, fun φ hφ => ?_⟩
  have hLm : Measurable (L : R3 → R3) := (Lp.stronglyMeasurable L).measurable
  have hLloc : LocallyIntegrable (L : R3 → R3) volume :=
    (Lp.memLp L).locallyIntegrable (by norm_num)
  have hm : Measurable fun t => ENNReal.ofReal (φ.normed volume t) :=
    ENNReal.measurable_ofReal.comp φ.continuous_normed.measurable
  -- pointwise bound
  have hpt : ∀ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : R3 → R3)) x -
      L x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖L (x - t) - L x‖ₑ ^ (2 : ℝ) := by
    intro x
    have hex := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hLloc x
    have hconst : Integrable (fun t => φ.normed volume t • L x) volume :=
      φ.integrable_normed.smul_const _
    have hdiff : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : R3 → R3)) x - L x =
        ∫ t, φ.normed volume t • (L (x - t) - L x) := by
      have hex' : Integrable (fun t => φ.normed volume t • L (x - t)) volume := by
        simpa [ConvolutionExistsAt] using hex
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_sub]
      rw [integral_sub hex' hconst, integral_smul_const, φ.integral_normed, one_smul]
    rw [hdiff]
    refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)).trans ?_
    have heq : (fun t => ‖φ.normed volume t • (L (x - t) - L x)‖ₑ) =
        fun t => ENNReal.ofReal (φ.normed volume t) * ‖L (x - t) - L x‖ₑ := by
      funext t
      rw [eNorm_smul, Real.eNorm_of_nonneg (φ.nonneg_normed t)]
    rw [heq]
    exact sq_lintegral_normed_mul_le φ
      ((hLm.comp (measurable_const.sub measurable_id)).sub measurable_const).eNorm.aemeasurable
  calc ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L : R3 → R3)) x -
        L x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ‖L (x - t) - L x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (φ.normed volume t) * ‖L (x - t) - L x‖ₑ ^ (2 : ℝ) := by
        refine lintegral_lintegral_swap ?_
        refine ((hm.comp measurable_snd).mul ?_).aemeasurable
        exact (((hLm.comp (measurable_fst.sub measurable_snd)).sub
          (hLm.comp measurable_fst)).eNorm.pow_const _)
    _ = ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ∫⁻ x, ‖L (x - t) - L x‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun t => ?_
        have hmx : Measurable fun x => ‖L (x - t) - L x‖ₑ ^ (2 : ℝ) := by fun_prop
        rw [lintegral_const_mul _ hmx]
    _ ≤ ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * η := by
        refine lintegral_mono fun t => ?_
        by_cases ht : ‖t‖ < φ.rOut
        · exact mul_le_mul' le_rfl (htr t (ht.trans hφ))
        · have h0 : φ.normed volume t = 0 := by
            rw [← Function.notMem_support, φ.support_normed_eq]
            simpa using ht
          simp [h0]
    _ = η := by
        rw [lintegral_mul_const _ hm, lintegral_ofReal_normed, one_mul]

end L2

/-! ## Section 2: the mollified test `ρ ⋆ w` and its gradient `ρ ⋆ ∇w` -/

section Mollified

open ContinuousLinearMap

variable (φ : ContDiffBump (0 : R3))

/-- The mollified test `ψ = ρ ⋆ w`. -/
def molT (w : R3 → ℝ) : R3 → ℝ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] w

/-- The mollified gradient `ρ ⋆ ∇w`. -/
def molG (dw : R3 → R3) : R3 → R3 := φ.normed volume ⋆[lsmul ℝ ℝ, volume] dw

theorem contDiff_molT {w : R3 → ℝ} (hw : LocallyIntegrable w volume) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molT φ w) :=
  (φ.hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hw

theorem hasCompactSupport_molT {w : R3 → ℝ} (hw : HasCompactSupport w) :
    HasCompactSupport (molT φ w) :=
  (φ.hasCompactSupport_normed).convolution (lsmul ℝ ℝ) hw

/-- `∂_v (ρ ⋆ w)(x) = ⟪(ρ ⋆ ∇w)(x), v⟫` when `∇w` is a weak gradient of `w`. -/
theorem fderiv_molT_apply {w : R3 → ℝ} {dw : R3 → R3} (hw : LocallyIntegrable w volume)
    (hdw : LocallyIntegrable dw volume) (hwg : WeakGradZeroR3.HasWeakGrad w dw) (x v : R3) :
    fderiv ℝ (molT φ w) x v = inner ℝ (molG φ dw x) v := by
  have hρ1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hD := (φ.hasCompactSupport_normed).hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ1 hw x
  rw [molT, hD.fderiv]
  have hex := ((φ.hasCompactSupport_normed (μ := volume)).fderiv ℝ).convolutionExists_left
    ((lsmul ℝ ℝ).precompL R3) (hρ1.continuous_fderiv one_ne_zero) hw x
  -- evaluate the CLM-valued integral at `v`
  rw [convolution_def, integral_apply hex v]
  simp only [precompL_apply, lsmul_apply, smul_eq_mul]
  -- substitute `t ↦ x - t`
  have hsub : ∫ t, fderiv ℝ (φ.normed volume) t v * w (x - t) =
      ∫ t, fderiv ℝ (φ.normed volume) (x - t) v * w t := by
    rw [← integral_sub_left_eq_self (fun t => fderiv ℝ (φ.normed volume) (x - t) v * w t) volume x]
    simp
  rw [hsub]
  -- the weak gradient against `g t = ρ (x - t)`
  set g : R3 → ℝ := fun t => φ.normed volume (x - t) with hg
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport g := by
    have := (φ.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)
    exact this
  have hfg : ∀ t, fderiv ℝ g t v = -fderiv ℝ (φ.normed volume) (x - t) v := by
    intro t
    have h1 : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (x - t)) (x - t) :=
      ((hρ1.differentiable one_ne_zero) (x - t)).hasFDerivAt
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) t).const_sub x
    have h3 : HasFDerivAt g ((fderiv ℝ (φ.normed volume) (x - t)).comp
        (-(ContinuousLinearMap.id ℝ R3))) t := h1.comp t h2
    rw [h3.fderiv]
    simp
  have hweak := hwg g hgs hgc v
  simp only [hfg, mul_neg, integral_neg] at hweak
  -- `hweak : -∫ w t * ρ'(x-t) v = -∫ ⟪dw t, v⟫ * ρ (x - t)`
  have hweak' : ∫ t, fderiv ℝ (φ.normed volume) (x - t) v * w t =
      ∫ t, inner ℝ (dw t) v * φ.normed volume (x - t) := by
    have := neg_injective hweak
    simpa [mul_comm] using this
  rw [hweak', molG, convolution_eq_swap]
  simp only [lsmul_apply]
  have hint : Integrable (fun t => φ.normed volume (x - t) • dw t) volume := by
    have hex2 := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (lsmul ℝ ℝ) φ.continuous_normed hdw x
    have := (hex2.integrable).comp_sub_left x
    simpa [lsmul_apply] using this
  rw [real_inner_comm, ← integral_inner hint]
  congr 1; funext t
  rw [real_inner_smul_right, real_inner_comm]; ring

end Mollified

/-! ## Section 3: passing to the limit -/

section Limit

open ContinuousLinearMap

/-- The mollifier sequence: radii `1/(n+2) < 2/(n+2)`. -/
def bumpSeq (n : ℕ) : ContDiffBump (0 : R3) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 2 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

theorem tendsto_bumpSeq_rOut : Tendsto (fun n => (bumpSeq n).rOut) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := h.inv_tendsto_atTop.const_mul 2
  simp only [mul_zero] at this
  simpa [bumpSeq, div_eq_mul_inv] using this

/-- `⟪f, g⟫ ∈ L¹` for `f, g ∈ L²`. -/
theorem integrable_inner_of_memLp {f g : R3 → R3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x => inner ℝ (f x) (g x)) volume := by
  have := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine this.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- **The real weak form on smooth compactly supported tests** follows from the Schwartz one. -/
theorem habPotFormR_eq_of_smooth {a₁ a₂ : R3 → R3}
    (hq : ∀ φ : SchwartzMap R3 ℂ, habPotForm a₁ φ = habPotForm a₂ φ) {ψ : R3 → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ) {D : R3 → R3}
    (hD : ∀ x v, fderiv ℝ ψ x v = inner ℝ (D x) v) :
    habPotFormR a₁ ψ D = habPotFormR a₂ ψ D := by
  set Ψ : R3 → ℂ := fun x => (ψ x : ℂ)
  have hcΨ : HasCompactSupport Ψ := hc.comp_left Complex.ofReal_zero
  have hsΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ := Complex.ofRealCLM.contDiff.comp hs
  have hform : ∀ a : R3 → R3, habPotForm a Ψ = (habPotFormR a ψ D : ℂ) := by
    intro a
    have hfd : ∀ x, fderiv ℝ Ψ x (a x) = ((fderiv ℝ ψ x (a x) : ℝ) : ℂ) := by
      intro x
      have h1 := (hs.differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
      rw [show Ψ = Complex.ofRealCLM ∘ ψ from rfl, h2.fderiv]
      simp
    simp only [habPotForm, habPotFormR, hfd, hD]
    rw [← integral_complex_ofReal]
    congr 1; funext x
    simp only [Ψ]; push_cast; ring
  have := hq (hcΨ.toSchwartzMap hsΨ)
  have e : ⇑(hcΨ.toSchwartzMap hsΨ) = Ψ := rfl
  rw [e, hform, hform] at this
  exact_mod_cast this

variable {w : R3 → ℝ} {dw : R3 → R3} {a : R3 → R3}

/-- The `|a|² ψ` half of the limit: dominated convergence, `|ρ ⋆ w| ≤ M`. -/
theorem tendsto_integral_sq_mul_molT (ha : MemLp a 2 volume) (hwi : Integrable w volume)
    {M : ℝ} (hM : ∀ x, |w x| ≤ M) :
    Tendsto (fun n => ∫ x, ‖a x‖ ^ 2 * molT (bumpSeq n) w x) atTop
      (𝓝 (∫ x, ‖a x‖ ^ 2 * w x)) := by
  have ha2 : Integrable (fun x => ‖a x‖ ^ 2) volume := ha.integrable_norm_pow (by norm_num)
  have hloc : LocallyIntegrable w volume := hwi.locallyIntegrable
  refine tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ ^ 2 * M) (fun n => ?_)
    (ha2.mul_const M) (fun n => Eventually.of_forall fun x => ?_) ?_
  · exact ha2.aestronglyMeasurable.mul (contDiff_molT _ hloc).continuous.aestronglyMeasurable
  · rw [norm_mul, norm_pow, norm_norm]
    gcongr
    -- `|ρ ⋆ w| ≤ M`
    rw [molT, convolution_def]
    refine (norm_integral_le_of_norm_le ((bumpSeq n).integrable_normed.mul_const M)
      (Eventually.of_forall fun t => ?_)).trans ?_
    · simp only [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg ((bumpSeq n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hM _) ((bumpSeq n).nonneg_normed t)
    · rw [integral_mul_const, (bumpSeq n).integral_normed, one_mul]
  · have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (φ := bumpSeq) (K := 2) tendsto_bumpSeq_rOut
      (Eventually.of_forall fun n => by simp [bumpSeq]; ring_nf; rfl) hloc
    filter_upwards [hae] with x hx
    exact hx.const_mul _

/-- A function with finite `∫ ‖f‖²` is in `L²`. -/
theorem memLp_two_of_lintegral {f : R3 → R3} (hm : AEStronglyMeasurable f volume)
    (h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ∞) : MemLp f 2 volume := by
  have hlt : eLpNorm f 2 volume < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h
  exact memLp_iff.2 hlt

theorem lintegral_sq_lt_top_of_memLp {f : R3 → R3} (hf : MemLp f 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≠ ∞ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_ofNat] at h
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact lt_irrefl _ h

/-- The `∇w` half: `∫ ‖ρₙ ⋆ ∇w - ∇w‖² → 0`. -/
theorem tendsto_lintegral_molG_sub (hdw : MemLp dw 2 volume) :
    Tendsto (fun n => ∫⁻ x, ‖molG (bumpSeq n) dw x - dw x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
  set L := hdw.toLp dw
  have hL : (L : R3 → R3) =ᵐ[volume] dw := hdw.coeFn_toLp
  have hconv : ∀ n, molG (bumpSeq n) dw =
      (bumpSeq n).normed volume ⋆[lsmul ℝ ℝ, volume] (L : R3 → R3) := fun n =>
    convolution_congr (lsmul ℝ ℝ) (EventuallyEq.refl _ _) hL.symm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := lintegral_sq_conv_sub_le L hε
  filter_upwards [tendsto_bumpSeq_rOut.eventually (gt_mem_nhds hδ)] with n hn
  rw [hconv n]
  calc ∫⁻ x, ‖((bumpSeq n).normed volume ⋆[lsmul ℝ ℝ, volume] (L : R3 → R3)) x - dw x‖ₑ ^ (2 : ℝ)
      = ∫⁻ x, ‖((bumpSeq n).normed volume ⋆[lsmul ℝ ℝ, volume] (L : R3 → R3)) x - L x‖ₑ ^
          (2 : ℝ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hL] with x hx
        rw [hx]
    _ ≤ ε := hle _ hn

/-- The `⟪∇w, a⟫` half of the limit, by Cauchy–Schwarz. -/
theorem tendsto_integral_inner_molG (ha : MemLp a 2 volume) (hdw : MemLp dw 2 volume) :
    Tendsto (fun n => ∫ x, inner ℝ (molG (bumpSeq n) dw x) (a x)) atTop
      (𝓝 (∫ x, inner ℝ (dw x) (a x))) := by
  have hX := tendsto_lintegral_molG_sub hdw
  set A := ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ)
  have hA : A ≠ ∞ := lintegral_sq_lt_top_of_memLp ha
  have hG : ∀ n, AEStronglyMeasurable (fun x => molG (bumpSeq n) dw x - dw x) volume := fun n =>
    ((bumpSeq n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (bumpSeq n).continuous_normed (hdw.locallyIntegrable (by norm_num))).aestronglyMeasurable.sub
      hdw.aestronglyMeasurable
  -- eventually `ρₙ ⋆ ∇w - ∇w ∈ L²`
  have hfin : ∀ᶠ n in atTop, ∫⁻ x, ‖molG (bumpSeq n) dw x - dw x‖ₑ ^ (2 : ℝ) ≠ ∞ :=
    hX.eventually (gt_mem_nhds zero_lt_one) |>.mono fun n hn => (hn.trans ENNReal.one_lt_top).ne
  rw [tendsto_iff_edist_tendsto_0]
  have hbound : ∀ᶠ n in atTop, edist (∫ x, inner ℝ (molG (bumpSeq n) dw x) (a x))
      (∫ x, inner ℝ (dw x) (a x)) ≤
        (∫⁻ x, ‖molG (bumpSeq n) dw x - dw x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ)) := by
    filter_upwards [hfin] with n hn
    have hmem := memLp_two_of_lintegral (hG n) hn
    have hi1 := integrable_inner_of_memLp hmem ha
    have hi2 := integrable_inner_of_memLp hdw ha
    rw [eDist_eq_eNorm_sub, ← integral_sub (by
      have := hi1.add hi2
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, inner_sub_left]; ring) hi2]
    have heq : (fun x => inner ℝ (molG (bumpSeq n) dw x) (a x) - inner ℝ (dw x) (a x)) =
        fun x => inner ℝ (molG (bumpSeq n) dw x - dw x) (a x) := by
      funext x; rw [inner_sub_left]
    rw [heq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (lintegral_mono fun x => ?_).trans
      (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        (hG n).aemeasurable.eNorm ha.aestronglyMeasurable.aemeasurable.eNorm)
    exact eNorm_inner_le_eNorm _ _
  have hlim : Tendsto (fun n => (∫⁻ x, ‖molG (bumpSeq n) dw x - dw x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
      A ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (∫⁻ x, ‖molG (bumpSeq n) dw x - dw x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))
        atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hX
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    have := ENNReal.Tendsto.mul_const h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) hA))
    rwa [zero_mul] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) hbound

/-- `‖a‖²` is integrable for `a ∈ L²`. -/
theorem integrable_sq_norm_of_memLp (ha : MemLp a 2 volume) :
    Integrable (fun x => ‖a x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha

/-- Eventually `ρₙ ⋆ ∇w ∈ L²`. -/
theorem eventually_memLp_molG (hdw : MemLp dw 2 volume) :
    ∀ᶠ n in atTop, MemLp (molG (bumpSeq n) dw) 2 volume := by
  have hX := tendsto_lintegral_molG_sub hdw
  filter_upwards [hX.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hG : AEStronglyMeasurable (fun x => molG (bumpSeq n) dw x - dw x) volume :=
    ((bumpSeq n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (bumpSeq n).continuous_normed (hdw.locallyIntegrable (by norm_num))).aestronglyMeasurable.sub
      hdw.aestronglyMeasurable
  have hmem := memLp_two_of_lintegral hG (hn.trans ENNReal.one_lt_top).ne
  have := hmem.add hdw
  refine this.ae_eq (Eventually.of_forall fun x => ?_)
  simp

/-- Both halves together: the real pairing of the mollified pair converges. -/
theorem tendsto_habPotFormR_mol (ha : MemLp a 2 volume) (hwi : Integrable w volume) {M : ℝ}
    (hM : ∀ x, |w x| ≤ M) (hdw : MemLp dw 2 volume) :
    Tendsto (fun n => habPotFormR a (molT (bumpSeq n) w) (molG (bumpSeq n) dw)) atTop
      (𝓝 (habPotFormR a w dw)) := by
  have ha2 := integrable_sq_norm_of_memLp ha
  have hlim := (tendsto_integral_sq_mul_molT ha hwi hM).sub (tendsto_integral_inner_molG ha hdw)
  have hI0 : Integrable (fun x => ‖a x‖ ^ 2 * w x) volume :=
    ha2.mul_bdd hwi.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hJ0 := integrable_inner_of_memLp hdw ha
  unfold habPotFormR
  rw [integral_sub hI0 hJ0]
  refine hlim.congr' ?_
  filter_upwards [eventually_memLp_molG hdw] with n hn
  have hcont : Continuous (molT (bumpSeq n) w) :=
    (contDiff_molT _ hwi.locallyIntegrable).continuous
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |molT (bumpSeq n) w x| ≤ C := by
    -- `|ρ ⋆ w| ≤ M` since `ρ` is a probability density
    refine ⟨M, fun x => ?_⟩
    have hle := hM
    unfold molT
    rw [convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    calc |∫ t, (bumpSeq n).normed volume t * w (x - t)|
        ≤ ∫ t, |(bumpSeq n).normed volume t * w (x - t)| := abs_integral_le_integral_abs
      _ ≤ ∫ t, (bumpSeq n).normed volume t * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((bumpSeq n).integrable_normed.mul_const M) (Eventually.of_forall fun t => ?_)
          show |(bumpSeq n).normed volume t * w (x - t)| ≤ (bumpSeq n).normed volume t * M
          rw [abs_mul, abs_of_nonneg ((bumpSeq n).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hle _) ((bumpSeq n).nonneg_normed t)
      _ = M := by rw [integral_mul_const, (bumpSeq n).integral_normed, one_mul]
  have hI : Integrable (fun x => ‖a x‖ ^ 2 * molT (bumpSeq n) w x) volume :=
    ha2.mul_bdd hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  exact (integral_sub hI (integrable_inner_of_memLp hn ha)).symm

/-- **The density step.** If `a₁, a₂ ∈ L²` and their Schwartz pairings agree, then their real
pairings agree on every bounded integrable compactly supported `w` with a weak gradient
`∇w ∈ L²`. -/
theorem habPotFormR_eq_of_weakGrad {a₁ a₂ : R3 → R3}
    (hq : ∀ φ : SchwartzMap R3 ℂ, habPotForm a₁ φ = habPotForm a₂ φ)
    (ha₁ : MemLp a₁ 2 volume) (ha₂ : MemLp a₂ 2 volume) (hwi : Integrable w volume) {M : ℝ}
    (hM : ∀ x, |w x| ≤ M) (hwc : HasCompactSupport w) (hdw : MemLp dw 2 volume)
    (hwg : WeakGradZeroR3.HasWeakGrad w dw) :
    habPotFormR a₁ w dw = habPotFormR a₂ w dw := by
  refine tendsto_nhds_unique (tendsto_habPotFormR_mol ha₁ hwi hM hdw)
    ((tendsto_habPotFormR_mol ha₂ hwi hM hdw).congr fun n => ?_)
  exact (habPotFormR_eq_of_smooth hq (contDiff_molT _ hwi.locallyIntegrable)
    (hasCompactSupport_molT _ hwc)
    (fderiv_molT_apply _ hwi.locallyIntegrable (hdw.locallyIntegrable (by norm_num)) hwg)).symm

/-- `HabermanTestDensity` (the #1024 piece, unchanged) holds under explicit hypotheses on the
Alessandrini test function `w = G h` and its gradient. -/
theorem habermanTestDensity_of_weakGrad {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (ha₁ : MemLp a₁ 2 volume) (ha₂ : MemLp a₂ 2 volume)
    (hwi : Integrable (fun x => G x * h x) volume) {M : ℝ} (hM : ∀ x, |G x * h x| ≤ M)
    (hwc : HasCompactSupport fun x => G x * h x)
    (hdw : MemLp (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) 2 volume)
    (hwg : WeakGradZeroR3.HasWeakGrad (fun x => G x * h x)
      (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x)))) :
    HabermanTestDensity a₁ a₂ G h := fun hq =>
  habPotFormR_eq_of_weakGrad hq ha₁ ha₂ hwi hM hwc hdw hwg

end Limit

section Capstone

/-- **CONDITIONAL** Haberman `W^{1,3}` Calderón in 3D, with the density step discharged. -/
theorem haberman_w13_calderon_3D_of_brown_weakGrad_conditional {EqualData : Prop}
    (hdata : EqualData)
    {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hwi : Integrable (fun x => G x * h x) volume) {M : ℝ} (hM : ∀ x, |G x * h x| ≤ M)
    (hwc : HasCompactSupport fun x => G x * h x)
    (hdw : MemLp (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) 2 volume)
    (hwg : WeakGradZeroR3.HasWeakGrad (fun x => G x * h x)
      (fun x => G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))))
    (hG : HabermanGoodFrames a₁ a₂) (hS : HabermanBrownCGO3D.HabermanCGOSolutions a₁ a₂)
    (hBrown : EqualData → HabermanBrownCGO3D.HabermanBrownIdentityR a₁ a₂) :
    γ₁ =ᵐ[volume] γ₂ :=
  HabermanBrownCGO3D.haberman_w13_calderon_3D_of_brown_conditional hdata hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂
    ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂ hG hS hBrown
    (habermanTestDensity_of_weakGrad
      ((memLp_two_iff_integrable_sq_norm ha₁.aestronglyMeasurable).2 ha₁')
      ((memLp_two_iff_integrable_sq_norm ha₂.aestronglyMeasurable).2 ha₂') hwi hM hwc hdw hwg)

end Capstone

end MathlibExt.Analysis.Scattering.HabermanTestDensity3D
