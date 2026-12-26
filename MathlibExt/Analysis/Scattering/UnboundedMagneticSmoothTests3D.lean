/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
public import MathlibExt.Analysis.Scattering.HabermanLittlewoodPaley3D
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Unbounded magnetic stability, Theorem A, rung MS5 kill test: testing on `H¹₀(B)` via mollifiers

MS0's `IsMagSolB` tests a solution on every `IsH10B` function (`w ∈ L² ∩ L⁶`, `∇w ∈ L²`, `w = 0`
a.e. off `B`), while CGO constructions give the equation only against smooth compactly supported
tests. This file closes that gap.

* `eLpNorm_moll_sub_le`: mollifiers `φ.normed ⋆ f` converge to `f` in `Lᵖ`, `1 ≤ p < ∞` (Mathlib has
  only pointwise / a.e. convergence). Route: Young (`‖φ ⋆ h‖_p ≤ ‖h‖_p`) + a continuous compactly
  supported approximant + uniform continuity.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D

open MeasureTheory Metric Filter Topology
open scoped ENNReal Convolution

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-- `ℝ³` (as in MS0). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The mollification `φ.normed ⋆ f`. -/
def moll (φ : ContDiffBump (0 : E3)) (f : E3 → ℂ) : E3 → ℂ :=
  (φ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ), volume] f

section Moll

variable (φ : ContDiffBump (0 : E3))

theorem moll_apply (f : E3 → ℂ) (x : E3) :
    moll φ f x = ∫ t, ((φ.normed volume t : ℝ) : ℂ) * f (x - t) := by
  simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

theorem convExists (f : E3 → ℂ) (hf : LocallyIntegrable f volume) :
    ConvolutionExists (φ.normed volume) f
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) volume :=
  φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hf

theorem moll_sub {f g : E3 → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) : moll φ (f - g) = moll φ f - moll φ g := by
  funext x
  have h1 := convExists φ f hf x
  have h2 := convExists φ g hg x
  simp only [moll, convolution_def, Pi.sub_apply, map_sub] at h1 h2 ⊢
  exact integral_sub h1 h2

theorem continuous_moll {f : E3 → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (moll φ f) :=
  φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed hf

theorem lintegral_normed : ∫⁻ t, ‖((φ.normed volume t : ℝ) : ℂ)‖ₑ = 1 := by
  have : (fun t => ‖((φ.normed volume t : ℝ) : ℂ)‖ₑ) =
      fun t => ENNReal.ofReal (φ.normed volume t) := by
    funext t; rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (φ.nonneg_normed t)]
  rw [this, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

/-- **Young** for a mollifier: `‖φ ⋆ f‖_p ≤ ‖f‖_p`. -/
theorem eLpNorm_moll_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E3 → ℂ}
    (hf : AEStronglyMeasurable f volume) : eLpNorm (moll φ f) p volume ≤ eLpNorm f p volume := by
  set g := hf.mk f
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  have hmoll : moll φ f = moll φ g := by
    funext x; rw [moll_apply, moll_apply]
    refine integral_congr_ae ?_
    have := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hfg
    filter_upwards [this] with t ht
    simp only [Function.comp_apply] at ht; rw [ht]
  have hK : Measurable fun t => ((φ.normed volume t : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp φ.continuous_normed.measurable
  have hY := HabermanAveragedBourgain3D.eLpNorm_convolution_le hp1 hp hK
    hf.stronglyMeasurable_mk.measurable
  rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable, lintegral_normed, one_mul] at hY
  rw [hmoll, eLpNorm_congr_ae hfg]
  calc eLpNorm (moll φ g) p volume
      = eLpNorm (fun x => ∫ t, ((φ.normed volume t : ℝ) : ℂ) * g (x - t)) p volume := by
        congr 1
    _ ≤ _ := hY

/-- `φ.normed t = 0` off `ball 0 φ.rOut`. -/
theorem normed_eq_zero {t : E3} (ht : t ∉ ball (0 : E3) φ.rOut) : φ.normed volume t = 0 := by
  rw [← φ.support_normed_eq (μ := volume)] at ht
  exact Function.notMem_support.mp ht

/-- Outside `closedBall 0 (R + φ.rOut)`, `φ ⋆ f` vanishes when `f = 0` a.e. off `closedBall 0 R`. -/
theorem moll_eq_zero_of_ae {f : E3 → ℂ} {R : ℝ}
    (hf : ∀ᵐ y ∂volume, y ∉ closedBall (0 : E3) R → f y = 0) {x : E3}
    (hx : R + φ.rOut < ‖x‖) : moll φ f x = 0 := by
  rw [moll_apply]
  have hq := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hq] with t ht
  by_cases hb : t ∈ ball (0 : E3) φ.rOut
  · have : x - t ∉ closedBall (0 : E3) R := by
      rw [mem_closedBall_zero_iff, not_le]
      rw [mem_ball_zero_iff] at hb
      have := norm_sub_norm_le x t
      linarith
    rw [ht this, mul_zero]; rfl
  · rw [normed_eq_zero φ hb]; simp

/-- **Continuous compactly supported `g`**: `‖φ ⋆ g − g‖_p ≤ ε` once `φ.rOut` is small. -/
theorem exists_eLpNorm_moll_sub_le_of_continuous {p : ℝ≥0∞} {g : E3 → ℂ}
    (hgc : Continuous g) (hgs : HasCompactSupport g) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : E3), φ.rOut < r →
      eLpNorm (moll φ g - g) p volume ≤ ε := by
  obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : E3)
  set K := closedBall (0 : E3) (R + 1)
  have hKf : volume K ≠ ⊤ := measure_closedBall_lt_top.ne
  set c : ℝ := ((volume K) ^ p.toReal⁻¹).toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hc : (volume K) ^ p.toReal⁻¹ = ENNReal.ofReal c := by
    rw [ENNReal.ofReal_toReal]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hKf
  obtain ⟨δ, hδ0, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hε)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδpos
  set ε' := δ / (c + 1)
  have hε' : 0 < ε' := div_pos hδ (by linarith)
  obtain ⟨ρ, hρ, hU⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) ε' hε'
  refine ⟨min ρ 1, lt_min hρ one_pos, fun φ hφ => ?_⟩
  have hr1 : φ.rOut < 1 := hφ.trans_le (min_le_right _ _)
  have hrρ : φ.rOut < ρ := hφ.trans_le (min_le_left _ _)
  have hloc : LocallyIntegrable g volume := hgc.locallyIntegrable
  have hpt : ∀ x, ‖(moll φ g - g) x‖ ≤ ε' := by
    intro x
    rw [Pi.sub_apply, ← dist_eq_norm]
    exact φ.dist_normed_convolution_le hgc.aestronglyMeasurable fun y hy =>
      (hU (lt_of_lt_of_le (mem_ball.mp hy) hrρ.le)).le
  have hsupp : Function.support (moll φ g - g) ⊆ K := by
    intro x hx
    by_contra hxK
    rw [mem_closedBall_zero_iff, not_le] at hxK
    apply hx
    have hg0 : g x = 0 := by
      by_contra h
      have := hR (subset_tsupport g (Function.mem_support.mpr h))
      rw [mem_closedBall_zero_iff] at this; linarith
    have hfae : ∀ᵐ y ∂volume, y ∉ closedBall (0 : E3) R → g y = 0 :=
      Eventually.of_forall fun y hy => by
        by_contra h; exact hy (hR (subset_tsupport g (Function.mem_support.mpr h)))
    rw [Pi.sub_apply, hg0, moll_eq_zero_of_ae φ hfae (by linarith), sub_zero]
  have hm : AEStronglyMeasurable (moll φ g - g) volume :=
    ((continuous_moll φ hloc).sub hgc).aestronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  calc eLpNorm (moll φ g - g) p (volume.restrict K)
      ≤ (volume.restrict K) Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal ε' :=
        eLpNorm_le_of_ae_bound hm.restrict (Eventually.of_forall hpt)
    _ = ENNReal.ofReal (c * ε') := by
        rw [Measure.restrict_apply_univ, hc, ← ENNReal.ofReal_mul hc0]
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
    _ ≤ ε := hδε.le

/-- **Mollifiers converge in `Lᵖ`**, `1 ≤ p < ∞`. -/
theorem exists_eLpNorm_moll_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : E3 → ℂ}
    (hf : MemLp f p volume) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : E3), φ.rOut < r →
      eLpNorm (moll φ f - f) p volume ≤ ε := by
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  obtain ⟨g, hgs, hfg, hgc, hgp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hε3
  obtain ⟨r, hr, hgr⟩ := exists_eLpNorm_moll_sub_le_of_continuous (p := p) hgc hgs hε3
  refine ⟨r, hr, fun φ hφ => ?_⟩
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable hp1
  have hgl : LocallyIntegrable g volume := hgc.locallyIntegrable
  have hsplit : moll φ f - f = moll φ (f - g) + (moll φ g - g) + (g - f) := by
    rw [moll_sub φ hfl hgl]; abel
  have hm1 : AEStronglyMeasurable (moll φ (f - g)) volume :=
    (continuous_moll φ (hfl.sub hgl)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (moll φ g - g) volume :=
    ((continuous_moll φ hgl).sub hgc).aestronglyMeasurable
  rw [hsplit]
  calc eLpNorm (moll φ (f - g) + (moll φ g - g) + (g - f)) p volume
      ≤ eLpNorm (moll φ (f - g) + (moll φ g - g)) p volume + eLpNorm (g - f) p volume :=
        eLpNorm_add_le hp1
    _ ≤ eLpNorm (moll φ (f - g)) p volume + eLpNorm (moll φ g - g) p volume +
          eLpNorm (g - f) p volume := by
        gcongr; exact eLpNorm_add_le hp1
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (eLpNorm_moll_le φ hp1 hp
            (hf.aestronglyMeasurable.sub hgc.aestronglyMeasurable)).trans hfg
        · exact hgr φ hφ
        · rw [eLpNorm_sub_comm]; exact hfg
    _ = ε := ENNReal.add_thirds ε

end Moll

section Deriv

variable (φ : ContDiffBump (0 : E3))

/-- The reflected bump `y ↦ φ.normed (x - y)` as a complex test function. -/
def bumpAt (x : E3) (y : E3) : ℂ := ((φ.normed volume (x - y) : ℝ) : ℂ)

theorem hasFDerivAt_bumpAt (x y : E3) :
    HasFDerivAt (bumpAt φ x)
      ((Complex.ofRealCLM).comp ((fderiv ℝ (φ.normed volume) (x - y)).comp
        (-(ContinuousLinearMap.id ℝ E3)))) y := by
  have hK : HasFDerivAt (φ.normed volume) (fderiv ℝ (φ.normed volume) (x - y)) (x - y) :=
    ((φ.contDiff_normed (μ := volume) (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have hs : HasFDerivAt (fun y : E3 => x - y) (-(ContinuousLinearMap.id ℝ E3)) y := by
    exact (hasFDerivAt_id y).const_sub x
  exact (Complex.ofRealCLM.hasFDerivAt).comp y (hK.comp y hs)

theorem pd_bumpAt (x y : E3) (j : Fin 3) :
    pd j (bumpAt φ x) y =
      -((fderiv ℝ (φ.normed volume) (x - y) (EuclideanSpace.single j 1) : ℝ) : ℂ) := by
  rw [pd, (hasFDerivAt_bumpAt φ x y).fderiv]
  simp

theorem isTest_bumpAt (x : E3) : IsTest (bumpAt φ x) := by
  refine ⟨?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp
      ((φ.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id))
  · have h1 : HasCompactSupport fun y : E3 => φ.normed volume (x - y) :=
      φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero

/-- `∂ⱼ(φ ⋆ w) = (∂ⱼφ) ⋆ w`, written as an integral. -/
theorem pd_moll {w : E3 → ℂ} (hw : LocallyIntegrable w volume) (x : E3) (j : Fin 3) :
    pd j (moll φ w) x =
      ∫ t, ((fderiv ℝ (φ.normed volume) t (EuclideanSpace.single j 1) : ℝ) : ℂ) * w (x - t) := by
  have hD := φ.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (φ.contDiff_normed (μ := volume) (n := 1)) hw x
  rw [pd, moll, hD.fderiv]
  have hex := (φ.hasCompactSupport_normed.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL E3)
    ((φ.contDiff_normed (μ := volume) (n := 1)).continuous_fderiv one_ne_zero) hw x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex]
  simp [Complex.real_smul]

/-- **Weak gradient of a mollification**: for `w` with weak gradient `Gw` (tested on `IsTest`),
`∂ⱼ(φ ⋆ w) = φ ⋆ Gwⱼ`. -/
theorem pd_moll_eq {w : E3 → ℂ} {Gw : Fin 3 → E3 → ℂ} (hw : LocallyIntegrable w volume)
    (hweak : ∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, Gw j x * θ x)
    (j : Fin 3) (x : E3) : pd j (moll φ w) x = moll φ (Gw j) x := by
  rw [pd_moll φ hw x j, moll_apply]
  have h := hweak (bumpAt φ x) (isTest_bumpAt φ x) j
  simp only [pd_bumpAt, mul_neg, integral_neg, neg_inj] at h
  have e1 : ∫ t, ((fderiv ℝ (φ.normed volume) t (EuclideanSpace.single j 1) : ℝ) : ℂ) * w (x - t) =
      ∫ y, w y * ((fderiv ℝ (φ.normed volume) (x - y) (EuclideanSpace.single j 1) : ℝ) : ℂ) := by
    rw [← integral_sub_left_eq_self _ volume x]; simp [mul_comm]
  have e2 : ∫ t, ((φ.normed volume t : ℝ) : ℂ) * Gw j (x - t) = ∫ y, Gw j y * bumpAt φ x y := by
    rw [← integral_sub_left_eq_self _ volume x]; simp [bumpAt, mul_comm]
  rw [e1, e2, h]

end Deriv

section Holder

theorem holderTriple_65_6 : ENNReal.HolderTriple (6 / 5) 6 1 := ⟨by
  rw [show (6 / 5 : ℝ≥0∞) = ((6 / 5 : NNReal) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num,
    show (6 : ℝ≥0∞) = ((6 : NNReal) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, inv_one]
  rw [show (6 / 5 : NNReal)⁻¹ + 6⁻¹ = 1 by rw [← NNReal.coe_inj]; push_cast; norm_num]
  simp⟩

theorem holderTriple_22_1 : ENNReal.HolderTriple 2 2 1 := ⟨by
  rw [show (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_add, inv_one]
  rw [show (2 : NNReal)⁻¹ + 2⁻¹ = 1 by rw [← NNReal.coe_inj]; push_cast; norm_num]
  simp⟩

/-- Hölder, `∫⁻ |f g| ≤ ‖f‖_p ‖g‖_q`. -/
theorem lintegral_enorm_mul_le {μ : Measure E3} {p q : ℝ≥0∞} (hpq : ENNReal.HolderTriple p q 1)
    {f g : E3 → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := 1) (fun a b : ℂ => a * b) 1
    continuous_mul hf hg (Eventually.of_forall fun x => by simp)
  rw [ENNReal.coe_one, one_mul, eLpNorm_one_eq_lintegral_eNorm (f := fun x => f x * g x)
    (hf.mul hg)] at h
  exact h

end Holder

section Kill

/-- **Kill test MS5-K.** A first-order form `ℓ(v) = ∫_{B_R} Σⱼ αⱼ ∂ⱼv + β v` with `αⱼ ∈ L²(B_R)`,
`β ∈ L^{6/5}(B_R)` that vanishes on every smooth test supported in `B_R`, `R > 1`, also vanishes on
every `IsH10B` function `w` (with its weak gradient `Gw`). -/
theorem form_eq_zero_of_isH10B {R : ℝ} (hR : 1 < R) {α : Fin 3 → E3 → ℂ} {β : E3 → ℂ}
    (hα : ∀ j, MemLp (α j) 2 (volume.restrict (ball (0 : E3) R)))
    (hβ : MemLp β (6 / 5) (volume.restrict (ball (0 : E3) R)))
    (hsol : ∀ θ, IsTest θ → tsupport θ ⊆ ball (0 : E3) R →
      ∫ x in ball (0 : E3) R, (∑ j, α j x * pd j θ x) + β x * θ x = 0)
    {w : E3 → ℂ} {Gw : Fin 3 → E3 → ℂ} (hw : IsH10B w Gw) :
    ∫ x in ball (0 : E3) R, (∑ j, α j x * Gw j x) + β x * w x = 0 := by
  set μR := volume.restrict (ball (0 : E3) R)
  obtain ⟨hw2, hw6, hG2, hweak, hw0⟩ := hw
  have hwl : LocallyIntegrable w volume := hw2.locallyIntegrable (by norm_num)
  have hGl : ∀ j, LocallyIntegrable (Gw j) volume := fun j =>
    (hG2 j).locallyIntegrable (by norm_num)
  set S := (∑ j, eLpNorm (α j) 2 μR) + eLpNorm β (6 / 5) μR
  have hS : S ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.mpr fun j _ => (hα j).eLpNorm_ne_top, hβ.eLpNorm_ne_top⟩
  -- the form, as a function of the pair `(v, Dv)`
  set ℓ : (E3 → ℂ) → (Fin 3 → E3 → ℂ) → ℂ :=
    fun v Dv => ∫ x in ball (0 : E3) R, (∑ j, α j x * Dv j x) + β x * v x
  have hint : ∀ v (Dv : Fin 3 → E3 → ℂ), MemLp v 6 μR → (∀ j, MemLp (Dv j) 2 μR) →
      Integrable (fun x => (∑ j, α j x * Dv j x) + β x * v x) μR := by
    intro v Dv hv hDv
    refine (integrable_finsetSum _ fun j _ => ?_).add ?_
    · have := holderTriple_22_1; exact (hDv j).integrable_mul (hα j) |>.congr
        (Eventually.of_forall fun x => by simp [mul_comm])
    · have := holderTriple_65_6; exact hv.integrable_mul hβ |>.congr
        (Eventually.of_forall fun x => by simp [mul_comm])
  suffices h : ∀ η : NNReal, 0 < η → ‖ℓ w Gw‖ₑ ≤ η by
    have : ‖ℓ w Gw‖ₑ = 0 := le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => by
      simpa using h η hη) bot_le
    simpa [ℓ] using this
  intro η hη
  set δ : ℝ≥0∞ := (η : ℝ≥0∞) / (S + 1)
  have hδ : δ ≠ 0 := (ENNReal.div_pos (by exact_mod_cast hη.ne') (ENNReal.add_ne_top.mpr ⟨hS,
    ENNReal.one_ne_top⟩)).ne'
  obtain ⟨r0, hr0, h0⟩ := exists_eLpNorm_moll_sub_le (p := 6) (by norm_num) (by norm_num) hw6 hδ
  obtain ⟨r1, hr1, h1⟩ := exists_eLpNorm_moll_sub_le (p := 2) (by norm_num) (by norm_num) (hG2 0) hδ
  obtain ⟨r2, hr2, h2⟩ := exists_eLpNorm_moll_sub_le (p := 2) (by norm_num) (by norm_num) (hG2 1) hδ
  obtain ⟨r3, hr3, h3⟩ := exists_eLpNorm_moll_sub_le (p := 2) (by norm_num) (by norm_num) (hG2 2) hδ
  set ρ := min (min r0 r1) (min (min r2 r3) (R - 1)) / 2
  have hρ : 0 < ρ := by
    have : 0 < R - 1 := by linarith
    positivity
  have hρle : 2 * ρ ≤ min (min r0 r1) (min (min r2 r3) (R - 1)) := by simp only [ρ]; linarith
  let φ : ContDiffBump (0 : E3) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hrO : φ.rOut = ρ := rfl
  have hφ : ∀ r, 0 < r → min (min r0 r1) (min (min r2 r3) (R - 1)) ≤ r → φ.rOut < r := by
    intro r hr hle; rw [hrO]; linarith
  have hlt0 : φ.rOut < r0 := hφ r0 hr0 (by simp [min_le_iff])
  have hlt1 : φ.rOut < r1 := hφ r1 hr1 (by simp [min_le_iff])
  have hlt2 : φ.rOut < r2 := hφ r2 hr2 (by simp [min_le_iff])
  have hlt3 : φ.rOut < r3 := hφ r3 hr3 (by simp [min_le_iff])
  have hltR : 1 + φ.rOut < R := by
    have : min (min r0 r1) (min (min r2 r3) (R - 1)) ≤ R - 1 := by simp [min_le_iff]
    rw [hrO]; linarith
  -- the smooth test
  set θ := moll φ w
  have hw0' : ∀ᵐ y ∂volume, y ∉ closedBall (0 : E3) 1 → w y = 0 :=
    hw0.mono fun y hy hyc => hy fun hb => hyc (ball_subset_closedBall hb)
  have hθ0 : ∀ x, x ∉ closedBall (0 : E3) (1 + φ.rOut) → θ x = 0 := fun x hx =>
    moll_eq_zero_of_ae φ hw0' (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  have hθsupp : tsupport θ ⊆ ball (0 : E3) R := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      ((closedBall_subset_ball hltR))
    by_contra hc; exact hx (hθ0 x hc)
  have hθtest : IsTest θ := ⟨φ.hasCompactSupport_normed.contDiff_convolution_left _
      (φ.contDiff_normed (μ := volume)) hwl,
    HasCompactSupport.intro (isCompact_closedBall _ _) hθ0⟩
  have hpd : ∀ j, pd j θ = moll φ (Gw j) := fun j => funext fun x =>
    pd_moll_eq φ hwl hweak j x
  have hθ6 : MemLp θ 6 μR :=
    (hθtest.1.continuous.memLp_of_hasCompactSupport hθtest.2).restrict _
  have hDθ : ∀ j, MemLp (pd j θ) 2 μR := fun j => by
    rw [hpd j]
    have hc := continuous_moll φ (hGl j)
    have hcs : HasCompactSupport (moll φ (Gw j)) := by
      rw [← hpd j]; exact hθtest.2.fderiv_apply (𝕜 := ℝ) _
    exact (hc.memLp_of_hasCompactSupport hcs).restrict _
  have hz : ℓ θ (fun j => pd j θ) = 0 := hsol θ hθtest hθsupp
  have hwR : MemLp w 6 μR := hw6.restrict _
  have hGR : ∀ j, MemLp (Gw j) 2 μR := fun j => (hG2 j).restrict _
  -- the difference
  have hdiff : ℓ w Gw = ∫ x in ball (0 : E3) R,
      (∑ j, α j x * (Gw j x - pd j θ x)) + β x * (w x - θ x) := by
    have := integral_sub (hint w Gw hwR hGR) (hint θ (fun j => pd j θ) hθ6 hDθ)
    simp only [ℓ] at hz ⊢
    rw [hz, sub_zero] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hbound : ∀ j, eLpNorm (fun x => Gw j x - pd j θ x) 2 μR ≤ δ := by
    intro j
    have hj : eLpNorm (moll φ (Gw j) - Gw j) 2 volume ≤ δ := by
      fin_cases j
      · exact h1 φ hlt1
      · exact h2 φ hlt2
      · exact h3 φ hlt3
    calc eLpNorm (fun x => Gw j x - pd j θ x) 2 μR
        ≤ eLpNorm (fun x => Gw j x - pd j θ x) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (moll φ (Gw j) - Gw j) 2 volume := by
          rw [← eLpNorm_neg]; congr 1; funext x; simp [hpd j]
      _ ≤ δ := hj
  have hbw : eLpNorm (fun x => w x - θ x) 6 μR ≤ δ :=
    calc eLpNorm (fun x => w x - θ x) 6 μR ≤ eLpNorm (fun x => w x - θ x) 6 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (moll φ w - w) 6 volume := by
          rw [← eLpNorm_neg]; congr 1; funext x; simp [θ]
      _ ≤ δ := h0 φ hlt0
  have hmα : ∀ j, AEStronglyMeasurable (α j) μR := fun j => (hα j).aestronglyMeasurable
  have hmD : ∀ j, AEStronglyMeasurable (fun x => Gw j x - pd j θ x) μR :=
    fun j => (hGR j).aestronglyMeasurable.sub (hDθ j).aestronglyMeasurable
  have hmw : AEStronglyMeasurable (fun x => w x - θ x) μR :=
    hwR.aestronglyMeasurable.sub hθ6.aestronglyMeasurable
  rw [hdiff]
  calc ‖∫ x in ball (0 : E3) R, (∑ j, α j x * (Gw j x - pd j θ x)) + β x * (w x - θ x)‖ₑ
      ≤ ∫⁻ x in ball (0 : E3) R, ‖(∑ j, α j x * (Gw j x - pd j θ x)) + β x * (w x - θ x)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in ball (0 : E3) R, ((∑ j, ‖α j x * (Gw j x - pd j θ x)‖ₑ) +
          ‖β x * (w x - θ x)‖ₑ) := by
        refine lintegral_mono fun x => (eNorm_add_le _ _).trans ?_
        gcongr; exact eNorm_sum_le _ _
    _ = (∑ j, ∫⁻ x in ball (0 : E3) R, ‖α j x * (Gw j x - pd j θ x)‖ₑ) +
          ∫⁻ x in ball (0 : E3) R, ‖β x * (w x - θ x)‖ₑ := by
        have hm : ∀ j, AEMeasurable (fun x => ‖α j x * (Gw j x - pd j θ x)‖ₑ) μR :=
          fun j => ((hmα j).mul (hmD j)).eNorm
        rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun j _ => hm j),
          lintegral_finsetSum' _ fun j _ => hm j]
    _ ≤ (∑ j, eLpNorm (α j) 2 μR * δ) + eLpNorm β (6 / 5) μR * δ := by
        gcongr with j
        · exact (lintegral_enorm_mul_le holderTriple_22_1 (hmα j) (hmD j)).trans
            (by gcongr; exact hbound j)
        · exact (lintegral_enorm_mul_le holderTriple_65_6 hβ.aestronglyMeasurable hmw).trans
            (by gcongr)
    _ = S * δ := by rw [← Finset.sum_mul, ← add_mul]
    _ ≤ (S + 1) * δ := by gcongr; exact le_self_add
    _ ≤ η := ENNReal.mul_div_le

end Kill

end MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
