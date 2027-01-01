/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D

/-!
# Tests for `GeodesicFlowSmooth3D`

* Non-vacuity of the backward half: for a constant field `v` the two-sided flow at time `-1` is
  `x - v` (the backward half really flows backward).
* Negative controls: the smoothness theorem fails without the smoothness of the field, and the
  package's smoothness fails without the smoothness of `g₂`.
* The audit of axioms.
-/

open Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3)
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.MetricChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.GeodesicFlowSmooth3D

/-- The constant field `v` is Lipschitz with constant `0`. -/
lemma lip_const (v : E3) : LipschitzWith 0 (fun _ : E3 => v) := LipschitzWith.const v

/-- The backward half of `biFlow` of a constant field `v` gives `x - v` at time `-1`. -/
example (x v : E3) : biFlow (lip_const v) x (-1) = x - v := by
  rw [biFlow_of_neg _ x (by norm_num), neg_neg]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => x + t • (-v))
      ((fun y => -(fun _ : E3 => v) y) (x + t • (-v))) (Icc 0 1) t := by
    intro t _
    have h := ((hasDerivAt_id t).smul_const (-v)).const_add x
    simpa using h.hasDerivWithinAt
  rw [fwdFlow_eq_of_solution _ (α := fun t : ℝ => x + t • (-v)) (by simp) hd ⟨zero_le_one, le_rfl⟩]
  simp [sub_eq_add_neg]

/-- Negative control: the joint smoothness needs the smoothness of the field. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : E → E} {K : NNReal} (hX : LipschitzWith K X) (hXs : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun z : E × ℝ => biFlow hX z.1 z.2) := by
  fail_if_success
    (clear hXs
     exact contDiff_biFlow hX (n := ⊤) le_top (by assumption))
  exact contDiff_biFlow hX (n := ⊤) le_top hXs

/-- Negative control: the package's smoothness needs the smoothness of `g₂`. -/
example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' V : ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hE : MetricC2Extension g₁ g₂ c₀ c₀') (hV : chordV c₀ c₀' ≤ V) (hs : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ =>
      (metricChordFlowOfMetricSmooth hR hc₀ hc₀' hg₁ hg₂ hE V hV).DΦ₂ y.1 y.2) := by
  fail_if_success
    (clear hs
     exact contDiff_DΦ₂_smooth hR hc₀ hc₀' hg₁ hg₂ hE V hV (by assumption))
  exact contDiff_DΦ₂_smooth hR hc₀ hc₀' hg₁ hg₂ hE V hV hs

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.hasDerivAt_biFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_biFlow

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.contDiff_biFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_biFlow

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.contDiff_fderiv_biFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_fderiv_biFlow

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.metricChordFlowOfMetricSmooth_DΦ₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricChordFlowOfMetricSmooth_DΦ₂

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.contDiff_Φ₂_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_Φ₂_smooth

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.contDiff_DΦ₂_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_DΦ₂_smooth

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D.contDiff_legendreFlow_DΦ_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_legendreFlow_DΦ_smooth

end MathlibExtTest.Analysis.Scattering.GeodesicFlowSmooth3D

end
