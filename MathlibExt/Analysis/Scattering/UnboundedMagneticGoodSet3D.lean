/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-!
# Bridges from the averaged bad sets to the choice of `τ` (Theorem A, A1b)

* `rotHabFrame U` (the frame of `J(r, U)`) is the standard frame `stdHabFrame` moved by `U`, and
  so is its negative, so averaged statements made for `F.map (rotU U)` (Lemma aq, `habAqGood`)
  apply to both CGO frames.
* A measurable bad set `Bad ⊆ ℝ × O(3)` of `Leb|[T,2T] ⊗ Haar` mass `≤ T m`, as `habAqGood`
  gives, is one quantity `Z = 1_Bad` of `exists_tau_good` with average `m`, threshold `1/2`.
* `qPair` sees the amplitude only near the support of the data, so a cut-off amplitude (supported in
  `closedBall 0 1`, as `HabAqAmp` asks) gives the same pairing (`qPair_congr_amp_ball`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D

open MeasureTheory Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-- The standard frame of `rotHabFrame`: `e1 = e₁`, `e2 = −e₂`. -/
def stdHabFrame : HabFrame := rotHabFrame 1

theorem rotHabFrame_eq_map (U : Rot) : rotHabFrame U = stdHabFrame.map (rotU U) := by
  have h1 : ∀ x, rotU 1 x = x := fun _ => rfl
  simp only [stdHabFrame, rotHabFrame, HabFrame.map, h1, map_neg]

theorem rotHabFrame_neg_eq_map (U : Rot) :
    (rotHabFrame U).neg = stdHabFrame.neg.map (rotU U) := by
  rw [rotHabFrame_eq_map]
  simp only [HabFrame.neg, HabFrame.map, map_neg]

/-- The indicator of a bad set in `ℝ × O(3)`, as one quantity of `exists_tau_good`. -/
def badZ (Bad : Set (ℝ × Rot)) (τ : ℝ) (U : Rot) : ℝ≥0∞ := Bad.indicator 1 (τ, U)

theorem measurable_badZ {Bad : Set (ℝ × Rot)} (hB : MeasurableSet Bad) :
    Measurable (Function.uncurry (badZ Bad)) := by
  have : Function.uncurry (badZ Bad) = Bad.indicator 1 := by
    funext p; rfl
  rw [this]; exact measurable_one.indicator hB

/-- **The averaged mass of a bad set.** -/
theorem lintegral_badZ_le {T : ℝ} {Bad : Set (ℝ × Rot)} (hB : MeasurableSet Bad) {m : ℝ≥0∞}
    (h : ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤ ENNReal.ofReal T * m) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, badZ Bad τ U ∂rotRho ≤ ENNReal.ofReal T * m := by
  rw [← lintegral_indicator_one hB,
    lintegral_prod _ (measurable_one.indicator hB).aemeasurable] at h
  exact h

/-- Below the threshold `1/2` the pair is good. -/
theorem notMem_of_badZ_le {Bad : Set (ℝ × Rot)} {τ : ℝ} {U : Rot}
    (h : badZ Bad τ U ≤ 2⁻¹) : (τ, U) ∉ Bad := by
  intro hm
  simp only [badZ, indicator_of_mem hm, Pi.one_apply] at h
  norm_num at h

/-- A quantity of the frame alone (such as `Z0avg` of the block `[T, 2T]`) as a quantity of
`exists_tau_good`: its `τ`-and-`U` average is its `U` average. -/
theorem lintegral_frameZ_le {T : ℝ} {f : Rot → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∫⁻ U, f U ∂rotRho ≤ M) :
    ∫⁻ _τ in Icc T (2 * T), ∫⁻ U, f U ∂rotRho ≤ ENNReal.ofReal T * M := by
  rw [setLIntegral_const, Real.volume_Icc, show 2 * T - T = T by ring, mul_comm]
  exact mul_le_mul_right h _

theorem measurable_frameZ {f : Rot → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry fun (_τ : ℝ) (U : Rot) => f U) :=
  hf.comp measurable_snd

/-- **The amplitude only matters near the data.** If `b = b'` on `ball 0 R` and the data vanish off
`closedBall 0 r` with `r < R`, then `qPair g0 g b v = qPair g0 g b' v`. -/
theorem qPair_congr_amp_ball {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {b b' : R3 → ℂ} {r R : ℝ}
    (hrR : r < R) (hb : ∀ x ∈ Metric.ball (0 : R3) R, b x = b' x)
    (hg0 : ∀ x, r < ‖x‖ → g0 x = 0) (hg : ∀ j x, r < ‖x‖ → g j x = 0) (v : 𝓢(R3, ℂ)) :
    qPair g0 g b v = qPair g0 g b' v := by
  have hin : ∀ x : R3, ‖x‖ ≤ r → x ∈ Metric.ball (0 : R3) R := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  unfold qPair
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rcases le_or_gt ‖x‖ r with hx | hx
    · simp only [hb x (hin x hx)]
    · simp only [hg0 x hx, zero_mul]
  · refine Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rcases le_or_gt ‖x‖ r with hx | hx
    · have hev : (fun y => b y * conj (v y)) =ᶠ[nhds x] fun y => b' y * conj (v y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (hin x hx)] with y hy
        rw [hb y hy]
      simp only [pd, hev.fderiv_eq]
    · simp only [hg j x hx, zero_mul]

end MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
