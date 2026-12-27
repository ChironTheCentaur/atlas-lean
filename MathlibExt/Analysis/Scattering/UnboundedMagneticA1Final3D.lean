/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D

/-!
# A1 final wiring: the good-frame conditions (Theorem A, A1 wiring, layer 2b part 2)

Frame terms `zDer(F)` at the frames `rotHabFrame U` and `(rotHabFrame U).neg` depend on `U`
only through the direction `±U e₁`, so their rotation average is a sphere average
(`lintegral_rot_sphere`). This file collects the per-`τ` averages, the uniform `jDot` sizes and
the assembly of `HabGoodFrame` on good frames.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

/-- The extension of a function on the unit sphere by `0`. -/
def sphExt (f : sphere (0 : R3) 1 → ℝ≥0∞) : R3 → ℝ≥0∞ :=
  Function.extend Subtype.val f 0

theorem measurable_sphExt {f : sphere (0 : R3) 1 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (sphExt f) :=
  (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_extend hf
    measurable_const

theorem sphExt_apply (f : sphere (0 : R3) 1 → ℝ≥0∞) (ω : sphere (0 : R3) 1) :
    sphExt f ω = f ω :=
  Subtype.val_injective.extend_apply f 0 ω

/-- **Rotation average of a sphere function** at a unit vector `ξ`. -/
theorem lintegral_rot_sphere (f : sphere (0 : R3) 1 → ℝ≥0∞) (hf : Measurable f) {ξ : R3}
    (hξ : ‖ξ‖ = 1) :
    ∫⁻ U, f ⟨rotU U ξ, by simp [hξ]⟩ ∂rotRho = (sph univ)⁻¹ * ∫⁻ ω, f ω ∂sph := by
  have h := lintegral_rot_apply' (sphExt f) (measurable_sphExt hf) ξ
  have e1 : ∀ U : Rot, sphExt f (rotU U ξ) = f ⟨rotU U ξ, by simp [hξ]⟩ := fun U =>
    sphExt_apply f ⟨rotU U ξ, _⟩
  simp only [e1] at h
  rw [h, sphAvg, hξ]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [one_smul]; exact sphExt_apply f ω

theorem frameDir_rotHabFrame (U : Rot) :
    frameDir (rotHabFrame U) = ⟨rotU U (bv 0), by simp [norm_bv]⟩ := rfl

theorem frameDir_rotHabFrame_neg (U : Rot) :
    frameDir (rotHabFrame U).neg = ⟨rotU U (-bv 0), by simp [norm_bv]⟩ := by
  apply Subtype.ext
  simp [frameDir, HabFrame.neg, rotHabFrame]

/-- **Rotation average of a frame term** at `rotHabFrame U` (`σ = +`) or its negative: the average
of `f (frameDir F_U)` is the normalized sphere average of `f`. -/
theorem lintegral_rot_frameDir (f : sphere (0 : R3) 1 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U, f (frameDir (rotHabFrame U)) ∂rotRho = (sph univ)⁻¹ * ∫⁻ ω, f ω ∂sph) ∧
      ∫⁻ U, f (frameDir (rotHabFrame U).neg) ∂rotRho = (sph univ)⁻¹ * ∫⁻ ω, f ω ∂sph := by
  refine ⟨?_, ?_⟩
  · simp only [frameDir_rotHabFrame]
    exact lintegral_rot_sphere f hf (norm_bv 0)
  · simp only [frameDir_rotHabFrame_neg]
    exact lintegral_rot_sphere f hf (by rw [norm_neg, norm_bv])

theorem measurable_frameDir_rot : Measurable fun U : Rot => frameDir (rotHabFrame U) := by
  simp only [frameDir_rotHabFrame]
  exact ((continuous_rotU_apply (bv 0)).subtype_mk _).measurable

theorem measurable_frameDir_rot_neg : Measurable fun U : Rot => frameDir (rotHabFrame U).neg := by
  simp only [frameDir_rotHabFrame_neg]
  exact ((continuous_rotU_apply (-bv 0)).subtype_mk _).measurable

/-! ### Monotonicity and the source split -/

theorem habStepZeroSmall_mono {τ : ℝ} {F : HabFrame} {P₁ P₂ : MagPot} {ε ε' : ℝ≥0∞}
    (h : HabStepZeroSmall τ F P₁ P₂ ε) (hε : ε ≤ ε') : HabStepZeroSmall τ F P₁ P₂ ε' :=
  fun u v => (h u v).trans (by gcongr)

theorem habMagBilinSmall_mono {τ : ℝ} {F : HabFrame} {P : MagPot} {ε ε' : ℝ≥0∞}
    (h : HabMagBilinSmall τ F P ε) (hε : ε ≤ ε') : HabMagBilinSmall τ F P ε' :=
  fun u v => (h u v).trans (by gcongr)

theorem sq_le_ofReal_sq {X : ℝ≥0∞} {e : ℝ} (h : X ≤ ENNReal.ofReal e) :
    X ^ 2 ≤ ENNReal.ofReal (e ^ 2) := by
  rcases le_or_gt 0 e with he | he
  · rw [ENNReal.ofReal_pow he]; gcongr
  · rw [ENNReal.ofReal_of_nonpos he.le, nonpos_iff_eq_zero] at h
    simp [h]

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²` in `ℝ≥0∞`. -/
theorem enorm_add_sq_le (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖ₑ ‖y‖ₑ (p := 2) (by norm_num)
  have h2 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [h2] at h
  have e : ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ 2 := fun z => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [e] at h
  calc ‖x + y‖ₑ ^ 2 ≤ (‖x‖ₑ + ‖y‖ₑ) ^ 2 := by gcongr; exact eNorm_add_le x y
    _ ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := h
    _ = _ := by ring

/-- **The source split on a good frame.** An `A`-part bound `‖srcA‖² ≤ S_A X` and a `q`-part bound
`‖srcQ‖ ≤ S_q X^{1/2}` give `HabMagSrcSmallLoc` with `2 S_A + 2 S_q²`. -/
theorem habMagSrcSmallLoc_of_split {τ : ℝ} {F : HabFrame} {P : MagPot} (hP : MagIntCoeff P)
    {a θ : 𝓢(R3, ℂ)} {SA Sq : ℝ≥0∞}
    (hA : ∀ w : 𝓢(R3, ℂ), ‖srcA τ F P a (schwartzMul θ w)‖ₑ ^ 2 ≤ SA * habX τ F (1 / 2) w)
    (hQ : ∀ w : 𝓢(R3, ℂ), ‖srcQ P a (schwartzMul θ w)‖ₑ ≤ Sq * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) :
    HabMagSrcSmallLoc τ F hP a θ (2 * SA + 2 * Sq ^ 2) := by
  intro w
  rw [magSrc_eq_srcA_add_srcQ τ F hP a (schwartzMul θ w)]
  refine (enorm_add_sq_le _ _).trans ?_
  have hq : ‖srcQ P a (schwartzMul θ w)‖ₑ ^ 2 ≤ Sq ^ 2 * habX τ F (1 / 2) w := by
    calc ‖srcQ P a (schwartzMul θ w)‖ₑ ^ 2 ≤ (Sq * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr; exact hQ w
      _ = Sq ^ 2 * habX τ F (1 / 2) w := by
          rw [mul_pow, ← ENNReal.rpow_natCast (habX τ F (1 / 2) w ^ (1 / 2 : ℝ)),
            ← ENNReal.rpow_mul]
          norm_num
  calc 2 * ‖srcA τ F P a (schwartzMul θ w)‖ₑ ^ 2 + 2 * ‖srcQ P a (schwartzMul θ w)‖ₑ ^ 2
      ≤ 2 * (SA * habX τ F (1 / 2) w) + 2 * (Sq ^ 2 * habX τ F (1 / 2) w) := by
        gcongr
        · exact hA w
    _ = (2 * SA + 2 * Sq ^ 2) * habX τ F (1 / 2) w := by ring

/-! ### Uniform `jDot` sizes -/

/-- `‖jDot U H‖_{W^{t,3}} ≤ 2(1 + 9^{1/3}) Σⱼ ‖Hⱼ‖_{W^{t,3}}`, uniformly in `U`. -/
theorem slobNorm_jDot_le (U : Rot) {H : Fin 3 → R3 → ℂ} (hH : ∀ j, Measurable (H j)) (t : ℝ) :
    slobNorm t (jDot U H) ≤ (1 + 9 ^ (1 / 3 : ℝ)) * (2 * ∑ j, slobNorm t (H j)) := by
  have e : jDot U H = fun x => ∑ j, (fun j x => rotFrameZ U j * H j x) j x := rfl
  rw [e]
  refine (slobNorm_sum3_le (fun j => (hH j).const_mul _) t).trans ?_
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [slobNorm_const_mul]
  gcongr
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖rotFrameZ U j‖ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal
        (norm_rotFrameZ_le U j)
    _ = 2 := by norm_num

/-- `‖jDot U H‖_{L³(μB)} ≤ 2 Σⱼ ‖Hⱼ‖_{L³}`, uniformly in `U`. -/
theorem eLpNorm_jDot_le (U : Rot) (H : Fin 3 → R3 → ℂ) :
    eLpNorm (jDot U H) 3 μB ≤ 2 * ∑ j, eLpNorm (H j) 3 volume := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  have e : jDot U H = ∑ j, fun x => rotFrameZ U j * H j x := by
    funext x; simp [jDot, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show (fun x => rotFrameZ U j * H j x) = rotFrameZ U j • H j from rfl,
    eLpNorm_const_smul]
  gcongr
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖rotFrameZ U j‖ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal
        (norm_rotFrameZ_le U j)
    _ = 2 := by norm_num

/-- A Bochner integral of a norm is at most the real value of an `ℝ≥0∞` bound of the lower
integral. -/
theorem integral_norm_le_of_lintegral {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    {E : ℝ} (hE : 0 ≤ E) (h : ∫⁻ x, ‖f x‖ₑ ≤ ENNReal.ofReal E) : ∫ x, ‖f x‖ ≤ E := by
  rw [integral_norm_eq_lintegral_eNorm hf]
  exact ENNReal.toReal_le_of_le_ofReal hE h

/-! ### The Step 0 integral by Hölder (no sup norms) -/

instance holderTriple_2_2_1 : ENNReal.HolderTriple 2 2 1 := by
  have := holderTriple_of_inv (p := 2) (q := 2) (r := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  exact_mod_cast this

instance holderTriple_65_6_1 : ENNReal.HolderTriple (6 / 5) 6 1 := by
  have := holderTriple_of_inv (p := 6 / 5) (q := 6) (r := 1) (by norm_num) (by norm_num)
    (by norm_num) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  rw [show ((6 / 5 : ℝ≥0) : ℝ≥0∞) = 6 / 5 by rw [ENNReal.coe_div (by norm_num)]; norm_num] at this
  exact_mod_cast this

/-- Three-factor Hölder `3, 6, 2` for the lower integral. -/
theorem lintegral_mul3_le_362 {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤ eLpNorm f 3 μ * eLpNorm g 6 μ * eLpNorm h 2 μ := by
  have e : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ = eLpNorm (f * g * h) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf.mul hg).mul hh)]
    simp only [Pi.mul_apply, eNorm_mul]
  rw [e]
  have e1 : eLpNorm (f * g * h) 1 μ ≤ eLpNorm (f * g) 2 μ * eLpNorm h 2 μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f * g) (f := h) (p := 2) (q := 2) (r := 1)
      (by norm_num)
  have e2 : eLpNorm (f * g) 2 μ ≤ eLpNorm f 3 μ * eLpNorm g 6 μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 3) (q := 6) (r := 2) (by norm_num)
  exact e1.trans (mul_le_mul_left e2 _)

/-- Three-factor Hölder `3/2, 6, 6` for the lower integral. -/
theorem lintegral_mul3_le_3266 {μ : Measure R3} {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤
      eLpNorm f (3 / 2) μ * eLpNorm g 6 μ * eLpNorm h 6 μ := by
  have e : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ = eLpNorm (f * g * h) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf.mul hg).mul hh)]
    simp only [Pi.mul_apply, eNorm_mul]
  rw [e]
  have e1 : eLpNorm (f * g * h) 1 μ ≤ eLpNorm (f * g) (6 / 5) μ * eLpNorm h 6 μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f * g) (f := h) (p := 6 / 5) (q := 6) (r := 1)
      (by norm_num)
  have e2 : eLpNorm (f * g) (6 / 5) μ ≤ eLpNorm f (3 / 2) μ * eLpNorm g 6 μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 3 / 2) (q := 6) (r := 6 / 5)
      (by norm_num)
  exact e1.trans (mul_le_mul_left e2 _)

theorem eNorm_sub_le_add (a b : ℂ) : ‖a - b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
  rw [sub_eq_add_neg]
  exact (eNorm_add_le _ _).trans (by rw [eNorm_neg])

/-- Pointwise bound of the Step 0 integrand by products of three factors. -/
theorem eNorm_stepZeroIntegrand_le (P₁ P₂ : MagPot) (u₁ u₂ : R3 → ℂ) (G₁ G₂ : Fin 3 → R3 → ℂ)
    (x : R3) :
    ‖stepZeroIntegrand P₁ P₂ u₁ G₁ u₂ G₂ x‖ₑ ≤
      ((∑ j, ‖(P₁.A j x : ℂ) - P₂.A j x‖ₑ * ‖u₁ x‖ₑ * ‖G₂ j x‖ₑ) +
        (∑ j, ‖(P₁.A j x : ℂ) - P₂.A j x‖ₑ * ‖u₂ x‖ₑ * ‖G₁ j x‖ₑ)) +
      (∑ j, ‖(P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2‖ₑ * ‖u₁ x‖ₑ * ‖u₂ x‖ₑ) +
      ‖P₁.g0 x - P₂.g0 x‖ₑ * ‖u₁ x‖ₑ * ‖u₂ x‖ₑ +
      ((∑ j, ‖P₁.g j x - P₂.g j x‖ₑ * ‖u₂ x‖ₑ * ‖G₁ j x‖ₑ) +
        (∑ j, ‖P₁.g j x - P₂.g j x‖ₑ * ‖u₁ x‖ₑ * ‖G₂ j x‖ₑ)) := by
  unfold stepZeroIntegrand
  refine (eNorm_sub_le_add _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add
    ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · refine (eNorm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [eNorm_mul, eNorm_mul, show ‖Complex.I‖ₑ = 1 by simp [← ofReal_norm], one_mul,
      mul_assoc, mul_assoc, ← mul_add]
    gcongr
    refine (eNorm_sub_le_add _ _).trans ?_
    rw [eNorm_mul, eNorm_mul]
  · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [eNorm_mul, eNorm_mul]
  · rw [eNorm_mul, eNorm_mul]
  · refine (eNorm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [eNorm_mul, mul_assoc, mul_assoc, ← mul_add]
    gcongr
    refine (eNorm_add_le _ _).trans ?_
    rw [eNorm_mul, eNorm_mul, mul_comm ‖G₁ j x‖ₑ]

/-- The Hölder size of the Step 0 data (difference of the two potentials), weighted for
`stepZeroHolder_le`. -/
def stepZeroHDat (P₁ P₂ : MagPot) : ℝ≥0∞ :=
  2 * (∑ j, eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 μB) +
    (∑ j, eLpNorm (fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) (3 / 2) μB) +
    eLpNorm (fun x => P₁.g0 x - P₂.g0 x) (3 / 2) μB +
    2 * (∑ j, eLpNorm (fun x => P₁.g j x - P₂.g j x) 3 μB)

/-- **The Step 0 integral by Hölder**, with only `L⁶` norms of the amplitudes and `L²` norms of
their gradients on the unit ball: `|∫ s(a₁, a₂)| ≤ D · N₁ N₂`. -/
theorem eNorm_integral_stepZero_le_holder {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1) (a₁ a₂ : 𝓢(R3, ℂ)) {N₁ N₂ : ℝ≥0∞}
    (h₁ : eLpNorm (⇑a₁) 6 μB ≤ N₁) (h₁' : ∀ j, eLpNorm (sGrad a₁ j) 2 μB ≤ N₁)
    (h₂ : eLpNorm (⇑a₂) 6 μB ≤ N₂) (h₂' : ∀ j, eLpNorm (sGrad a₂ j) 2 μB ≤ N₂) :
    ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ₑ ≤
      stepZeroHDat P₁ P₂ * (N₁ * N₂) := by
  rw [← integral_μB_stepZero hP₁ hP₂ hR]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (lintegral_mono fun x => eNorm_stepZeroIntegrand_le P₁ P₂ _ _ _ _ x).trans ?_
  have mA : ∀ j, AEStronglyMeasurable (fun x => (P₁.A j x : ℂ) - P₂.A j x) μB := fun j =>
    ((hP₁.A3 j).aestronglyMeasurable.sub (hP₂.A3 j).aestronglyMeasurable).restrict
  have mA2 : ∀ j, AEStronglyMeasurable (fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) μB :=
    fun j => (((hP₁.A3 j).aestronglyMeasurable.pow 2).sub
      ((hP₂.A3 j).aestronglyMeasurable.pow 2)).restrict
  have m0 : AEStronglyMeasurable (fun x => P₁.g0 x - P₂.g0 x) μB :=
    (hP₁.g0.aestronglyMeasurable.sub hP₂.g0.aestronglyMeasurable).restrict
  have mg : ∀ j, AEStronglyMeasurable (fun x => P₁.g j x - P₂.g j x) μB := fun j =>
    ((hP₁.g3 j).aestronglyMeasurable.sub (hP₂.g3 j).aestronglyMeasurable).restrict
  have ma : ∀ a : 𝓢(R3, ℂ), AEStronglyMeasurable (⇑a) μB := fun a =>
    a.continuous.aestronglyMeasurable
  have mG : ∀ (a : 𝓢(R3, ℂ)) j, AEStronglyMeasurable (sGrad a j) μB := fun a j =>
    (SchwartzMap.continuous _).aestronglyMeasurable
  have m3 : ∀ {f g h : R3 → ℂ}, AEStronglyMeasurable f μB → AEStronglyMeasurable g μB →
      AEStronglyMeasurable h μB → AEMeasurable (fun x => ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) μB :=
    fun hf hg hh => (hf.eNorm.mul hg.eNorm).mul hh.eNorm
  have ms : ∀ {F : Fin 3 → R3 → ℝ≥0∞}, (∀ j, AEMeasurable (F j) μB) →
      AEMeasurable (fun x => ∑ j, F j x) μB := fun hF =>
    Finset.aemeasurable_fun_sum _ fun j _ => hF j
  have s1 := ms fun j => m3 (mA j) (ma a₁) (mG a₂ j)
  have s2 := ms fun j => m3 (mA j) (ma a₂) (mG a₁ j)
  have s3 := ms fun j => m3 (mA2 j) (ma a₁) (ma a₂)
  have s4 := m3 m0 (ma a₁) (ma a₂)
  have s5 := ms fun j => m3 (mg j) (ma a₂) (mG a₁ j)
  have pl : ∀ {f g : R3 → ℝ≥0∞}, AEMeasurable f μB → AEMeasurable g μB →
      AEMeasurable (fun x => f x + g x) μB := fun hf hg => hf.add hg
  have hadd : ∀ {f g : R3 → ℝ≥0∞}, AEMeasurable f μB →
      ∫⁻ x, f x + g x ∂μB = ∫⁻ x, f x ∂μB + ∫⁻ x, g x ∂μB := fun hf => lintegral_add_left' hf _
  rw [hadd (pl (pl (pl s1 s2) s3) s4), hadd (pl (pl s1 s2) s3), hadd (pl s1 s2), hadd s1,
    hadd s5,
    lintegral_finsetSum' _ fun j _ => m3 (mA j) (ma a₁) (mG a₂ j),
    lintegral_finsetSum' _ fun j _ => m3 (mA j) (ma a₂) (mG a₁ j),
    lintegral_finsetSum' _ fun j _ => m3 (mA2 j) (ma a₁) (ma a₂),
    lintegral_finsetSum' _ fun j _ => m3 (mg j) (ma a₂) (mG a₁ j),
    lintegral_finsetSum' _ fun j _ => m3 (mg j) (ma a₁) (mG a₂ j)]
  have hAt : ∀ j, ∫⁻ x, ‖(P₁.A j x : ℂ) - P₂.A j x‖ₑ * ‖a₁ x‖ₑ * ‖sGrad a₂ j x‖ₑ ∂μB +
      ∫⁻ x, ‖(P₁.A j x : ℂ) - P₂.A j x‖ₑ * ‖a₂ x‖ₑ * ‖sGrad a₁ j x‖ₑ ∂μB ≤
      2 * eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 μB * (N₁ * N₂) := fun j => by
    refine (add_le_add (lintegral_mul3_le_362 (mA j) (ma a₁) (mG a₂ j))
      (lintegral_mul3_le_362 (mA j) (ma a₂) (mG a₁ j))).trans ?_
    calc _ ≤ eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 μB * N₁ * N₂ +
          eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 μB * N₂ * N₁ := by
          gcongr
          exacts [h₂' j, h₁' j]
      _ = _ := by ring
  have hgt : ∀ j, ∫⁻ x, ‖P₁.g j x - P₂.g j x‖ₑ * ‖a₂ x‖ₑ * ‖sGrad a₁ j x‖ₑ ∂μB +
      ∫⁻ x, ‖P₁.g j x - P₂.g j x‖ₑ * ‖a₁ x‖ₑ * ‖sGrad a₂ j x‖ₑ ∂μB ≤
      2 * eLpNorm (fun x => P₁.g j x - P₂.g j x) 3 μB * (N₁ * N₂) := fun j => by
    refine (add_le_add (lintegral_mul3_le_362 (mg j) (ma a₂) (mG a₁ j))
      (lintegral_mul3_le_362 (mg j) (ma a₁) (mG a₂ j))).trans ?_
    calc _ ≤ eLpNorm (fun x => P₁.g j x - P₂.g j x) 3 μB * N₂ * N₁ +
          eLpNorm (fun x => P₁.g j x - P₂.g j x) 3 μB * N₁ * N₂ := by
          gcongr
          exacts [h₁' j, h₂' j]
      _ = _ := by ring
  have hA2t : ∀ j, ∫⁻ x, ‖(P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2‖ₑ * ‖a₁ x‖ₑ * ‖a₂ x‖ₑ ∂μB ≤
      eLpNorm (fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) (3 / 2) μB * (N₁ * N₂) :=
    fun j => (lintegral_mul3_le_3266 (mA2 j) (ma a₁) (ma a₂)).trans (by
      rw [mul_assoc]; gcongr)
  have h0t : ∫⁻ x, ‖P₁.g0 x - P₂.g0 x‖ₑ * ‖a₁ x‖ₑ * ‖a₂ x‖ₑ ∂μB ≤
      eLpNorm (fun x => P₁.g0 x - P₂.g0 x) (3 / 2) μB * (N₁ * N₂) :=
    (lintegral_mul3_le_3266 m0 (ma a₁) (ma a₂)).trans (by rw [mul_assoc]; gcongr)
  have eA := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hAt j
  have eg := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgt j
  have eA2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hA2t j
  rw [Finset.sum_add_distrib] at eA eg
  calc _ ≤ ∑ j, 2 * eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 μB * (N₁ * N₂) +
        ∑ j, eLpNorm (fun x => (P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) (3 / 2) μB *
          (N₁ * N₂) +
        eLpNorm (fun x => P₁.g0 x - P₂.g0 x) (3 / 2) μB * (N₁ * N₂) +
        ∑ j, 2 * eLpNorm (fun x => P₁.g j x - P₂.g j x) 3 μB * (N₁ * N₂) := by
        gcongr
    _ = _ := by
        simp only [stepZeroHDat, ← Finset.sum_mul, ← Finset.mul_sum, add_mul, mul_assoc]

/-! ### The named input from A2 on one frame (OPEN) -/

/-- **OPEN — named input, to be discharged by A2 (thread P8DStz) before Theorem A is called
proved.** What A2's frozen export (`a2/A2_EXPORT_STATEMENT.md`, `habSrcA_good` with its
"Additions") supplies on one good frame `(τ, U)` and twist `r`: CGO amplitudes `a₁` (frame
`rotHabFrame U`, potential `P₁`, twisted) and `a₂` (frame `(rotHabFrame U).neg`, potential
`P₂.negA`) with the `A`-part source bound `S_A`, cut-off Lemma aq amplitudes `bᵢ = aᵢ` on
`ball 0 Rb`, the amplitude norms on the unit ball (`L²`, gradient `L²`, `L⁶`, `ampM`; no sup
norms) `≤ M`, the phase bound `K`, and the amplitude product
`a₁ a₂ = e^{-iΦ(gs)} jKer` on the unit ball with `gs = ψ Σⱼ zⱼ (Re A₁ⱼ^low − Re A₂ⱼ^low)`,
`A^low = lpLow N A`. -/
def HabA2Frame (P₁ P₂ : MagPot) (θ : 𝓢(R3, ℂ)) (ψ : R3 → ℂ) (N τ : ℝ) (U : Rot) (r SA M K Rb : ℝ) :
    Prop :=
  ∃ (a₁ a₂ : 𝓢(R3, ℂ)) (b₁ b₂ : R3 → ℂ),
    (∀ w : 𝓢(R3, ℂ), ‖srcA τ (rotHabFrame U) P₁ a₁ (schwartzMul θ w)‖ₑ ^ 2 ≤
      ENNReal.ofReal SA * habX τ (rotHabFrame U) (1 / 2) w) ∧
    (∀ w : 𝓢(R3, ℂ), ‖srcA τ (rotHabFrame U).neg P₂.negA a₂ (schwartzMul θ w)‖ₑ ^ 2 ≤
      ENNReal.ofReal SA * habX τ (rotHabFrame U).neg (1 / 2) w) ∧
    HabAqAmp 1 b₁ ∧ HabAqAmp 1 b₂ ∧ (∀ x ∈ ball (0 : R3) Rb, a₁ x = b₁ x) ∧
    (∀ x ∈ ball (0 : R3) Rb, a₂ x = b₂ x) ∧
    ampNorm τ b₁ ≤ ENNReal.ofReal M ∧ ampNorm τ b₂ ≤ ENNReal.ofReal M ∧
    (eLpNorm a₁ 2 μB).toReal ≤ M ∧ (eLpNorm a₂ 2 μB).toReal ≤ M ∧
    (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) ∧
    (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) ∧
    (ampM a₁).toReal ≤ M ^ 2 ∧ (ampM a₂).toReal ≤ M ^ 2 ∧
    (eLpNorm (⇑a₁) 6 μB).toReal ≤ M ∧ (eLpNorm (⇑a₂) 6 μB).toReal ≤ M ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ x * ∑ j, rotFrameZ U j *
        ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) ∧
    HasCompactSupport (fun x => ψ x * ∑ j, rotFrameZ U j *
        ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) ∧
    (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun x => ψ x * ∑ j,
        rotFrameZ U j * ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) x)‖ ≤ K) ∧
    (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x = Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
        (fun x => ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
          ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ)) x) *
        jKer r U x)

/-- **Per-frame assembly.** On a frame where A2's named input `HabA2Frame` holds (OPEN), the
cut-off `q`-part bounds hold with rate `Sq` (from `habSrcQ_good` off its bad set), the four
smallness conditions hold, and the smoothing error is at most `E`, the frame is good with
`S = √(2 S_A + 2 (S_q M)²)` and the Hölder Step 0 bound `I = D M²` (`D = stepZeroHDat`). -/
theorem habGoodFrame_of_A2 {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) {θ : 𝓢(R3, ℂ)} {ψ : R3 → ℂ} {N τ : ℝ} {U : Rot}
    {r SA M K Rb Sq ε₀ εj ε E : ℝ} (hSA : 0 ≤ SA) (hSq : 0 ≤ Sq) (hM : 0 ≤ M)
    (hA2 : HabA2Frame P₁ P₂ θ ψ N τ U r SA M K Rb)
    (hQ₁ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₁ a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ))
    (hQ₂ : ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ), HabAqAmp 1 b → (∀ x ∈ ball (0 : R3) Rb, a x = b x) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P₂.negA a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ (rotHabFrame U).neg (1 / 2) w ^ (1 / 2 : ℝ))
    (h0 : HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)))
    (hj : HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)))
    (hb₁ : HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε ^ 2)))
    (hb₂ : HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε ^ 2)))
    (hR : R₀ < 1) (hD : stepZeroHDat P₁ P₂ ≠ ⊤)
    (hE : ∫ x, ‖jDot U (potDiff P₁ P₂) x - (ψ x * ∑ j, rotFrameZ U j *
        ((lpLow N (fun y => (P₁.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P₂.A j y : ℂ)) x).re : ℂ))‖ ≤ E) :
    HabGoodFrame hP₁ hP₂ θ τ U r ε₀ εj ε (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2)) M K
      (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal E := by
  obtain ⟨a₁, a₂, b₁, b₂, hA₁, hA₂, hb₁a, hb₂a, he₁, he₂, hn₁, hn₂, hL₁, hL₂, hD₁, hD₂, hm₁,
    hm₂, h6₁, h6₂, hgs, hgc, hK, hprod⟩ := hA2
  have hle : ∀ {f : R3 → ℂ} {p : ℝ≥0∞}, MemLp f p μB → (eLpNorm f p μB).toReal ≤ M →
      eLpNorm f p μB ≤ ENNReal.ofReal M := fun hf h =>
    (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top hM).2 h
  have hpd : ∀ (a : 𝓢(R3, ℂ)) j, (fun x => pd j a x) = sGrad a j := fun a j => by
    funext x; exact pd_schwartz a j x
  have hmem : ∀ (a : 𝓢(R3, ℂ)) (p : ℝ≥0∞), MemLp (⇑a) p μB := fun a p =>
    (a.memLp p volume).restrict _
  have hmemG : ∀ (a : 𝓢(R3, ℂ)) j, MemLp (sGrad a j) 2 μB := fun a j =>
    ((∂_{MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D.unitE j} a :
      𝓢(R3, ℂ)).memLp 2 volume).restrict _
  have hI : ‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ ≤
      (stepZeroHDat P₁ P₂ * (ENNReal.ofReal M * ENNReal.ofReal M)).toReal := by
    have h := eNorm_integral_stepZero_le_holder hP₁ hP₂ hR a₁ a₂ (hle (hmem a₁ 6) h6₁)
      (fun j => hle (hmemG a₁ j) (by rw [← hpd]; exact hD₁ j)) (hle (hmem a₂ 6) h6₂)
      (fun j => hle (hmemG a₂ j) (by rw [← hpd]; exact hD₂ j))
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 h
  have hS2 : ENNReal.ofReal (Real.sqrt (2 * SA + 2 * (Sq * M) ^ 2) ^ 2) =
      2 * ENNReal.ofReal SA + 2 * ENNReal.ofReal (Sq * M) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by positivity)]
    norm_num
  have hQ' : ∀ {F : HabFrame} {P : MagPot} {a : 𝓢(R3, ℂ)} {b : R3 → ℂ},
      ampNorm τ b ≤ ENNReal.ofReal M →
      (∀ w : 𝓢(R3, ℂ), ‖srcQ P a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal Sq * ampNorm τ b * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) →
      ∀ w : 𝓢(R3, ℂ), ‖srcQ P a (schwartzMul θ w)‖ₑ ≤
        ENNReal.ofReal (Sq * M) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ) := by
    intro F P a b hn h w
    refine (h w).trans ?_
    rw [ENNReal.ofReal_mul hSq]
    gcongr
  refine ⟨h0, hj, hb₁, hb₂, a₁, a₂, _, ?_, ?_, hL₁, hL₂, hD₁, hD₂, hm₁, hm₂, h6₁, h6₂, hgs, hgc,
    hK, hprod, hI, hE⟩
  · rw [hS2]
    exact habMagSrcSmallLoc_of_split _ hA₁ (hQ' hn₁ (hQ₁ a₁ b₁ hb₁a he₁))
  · rw [hS2]
    exact habMagSrcSmallLoc_of_split _ hA₂ (hQ' hn₂ (hQ₂ a₂ b₂ hb₂a he₂))

end MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
