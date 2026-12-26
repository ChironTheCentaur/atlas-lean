/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D

/-! Statement freeze and axiom audit for UnboundedMagneticGoodSet3D. -/

/-- `rotHabFrame_eq_map`, as stated. -/
example (U : Rot) : rotHabFrame U = stdHabFrame.map (rotU U) := by
  apply rotHabFrame_eq_map <;> assumption

/-- `rotHabFrame_neg_eq_map`, as stated. -/
example (U : Rot) :
    (rotHabFrame U).neg = stdHabFrame.neg.map (rotU U) := by
  apply rotHabFrame_neg_eq_map <;> assumption

/-- `measurable_badZ`, as stated. -/
example {Bad : Set (ℝ × Rot)} (hB : MeasurableSet Bad) :
    Measurable (Function.uncurry (badZ Bad)) := by
  apply measurable_badZ <;> assumption

/-- `lintegral_badZ_le`, as stated. -/
example {T : ℝ} {Bad : Set (ℝ × Rot)} (hB : MeasurableSet Bad) {m : ℝ≥0∞}
    (h : ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤ ENNReal.ofReal T * m) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, badZ Bad τ U ∂rotRho ≤ ENNReal.ofReal T * m := by
  apply lintegral_badZ_le <;> assumption

/-- `notMem_of_badZ_le`, as stated. -/
example {Bad : Set (ℝ × Rot)} {τ : ℝ} {U : Rot}
    (h : badZ Bad τ U ≤ 2⁻¹) : (τ, U) ∉ Bad := by
  apply notMem_of_badZ_le <;> assumption

/-- `lintegral_frameZ_le`, as stated. -/
example {T : ℝ} {f : Rot → ℝ≥0∞} {M : ℝ≥0∞}
    (h : ∫⁻ U, f U ∂rotRho ≤ M) :
    ∫⁻ _τ in Icc T (2 * T), ∫⁻ U, f U ∂rotRho ≤ ENNReal.ofReal T * M := by
  apply lintegral_frameZ_le <;> assumption

/-- `qPair_congr_amp_ball`, as stated. -/
example {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} {b b' : R3 → ℂ} {r R : ℝ}
    (hrR : r < R) (hb : ∀ x ∈ Metric.ball (0 : R3) R, b x = b' x)
    (hg0 : ∀ x, r < ‖x‖ → g0 x = 0) (hg : ∀ j x, r < ‖x‖ → g j x = 0) (v : 𝓢(R3, ℂ)) :
    qPair g0 g b v = qPair g0 g b' v := by
  exact qPair_congr_amp_ball hrR hb hg0 hg v

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.rotHabFrame_eq_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotHabFrame_eq_map

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.rotHabFrame_neg_eq_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotHabFrame_neg_eq_map

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.measurable_badZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_badZ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.lintegral_badZ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_badZ_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.notMem_of_badZ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms notMem_of_badZ_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.lintegral_frameZ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_frameZ_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D.qPair_congr_amp_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qPair_congr_amp_ball

