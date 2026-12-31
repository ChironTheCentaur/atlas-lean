/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchChartRegion3D

/-!
# Tests for `LaunchChartRegion3D`

* Non-vacuity of the tube lemma on `Q = ℝ`: the stationary family `F (p, s) = p` from the
  single start `0` stays in the region `|x|, |λ| ≤ 1`.
* Axiom audits.
-/

open Set
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.LaunchChartRegion3D

namespace MathlibExtTest.Analysis.Scattering.LaunchChartRegion3D

/-- **Non-vacuity of `eventually_inRegion`.** -/
example : ∃ s₁ > (0 : ℝ), ∀ s : ℝ, |s| < s₁ →
    InRegion (univ : Set ℝ) 1 ((fun z : Coord ℝ × ℝ => z.1) ((0 : Coord ℝ), s)) := by
  obtain ⟨s₁, hs₁, h⟩ := eventually_inRegion (Q := ℝ) isOpen_univ (r₀ := 1)
    (F := fun z : Coord ℝ × ℝ => z.1) isOpen_univ continuous_fst.continuousOn
    (S := {(0 : Coord ℝ)}) isCompact_singleton (fun _ _ => mem_univ _)
    (fun p hp => by rw [mem_singleton_iff] at hp; subst hp; simp [regionCore])
  exact ⟨s₁, hs₁, fun s hs => h 0 rfl s hs⟩

/-- `regionCore` is strictly smaller than the region: `|x| = r₀` is in the region, not the core. -/
example : InRegion (univ : Set ℝ) 1 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
    ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ regionCore (univ : Set ℝ) 1 := by
  refine ⟨⟨by norm_num, mem_univ _, by norm_num⟩, fun h => ?_⟩
  have := h.1
  norm_num at this

/-- info: 'MathlibExt.Analysis.Scattering.LaunchChartRegion3D.exitTime_flow_of_chart_small' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exitTime_flow_of_chart_small

/-- info: 'MathlibExt.Analysis.Scattering.LaunchChartRegion3D.exitTime_le_t₁' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exitTime_le_t₁

/-- info: 'MathlibExt.Analysis.Scattering.LaunchChartRegion3D.eventually_inRegion' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_inRegion

/-- info: 'MathlibExt.Analysis.Scattering.LaunchChartRegion3D.continuousOn_chartCurve' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_chartCurve

end MathlibExtTest.Analysis.Scattering.LaunchChartRegion3D
