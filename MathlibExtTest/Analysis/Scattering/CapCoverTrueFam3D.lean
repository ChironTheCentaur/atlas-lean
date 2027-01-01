/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverTrueFam3D

/-!
# Tests for `CapCoverTrueFam3D`: axiom guards and non-vacuity checks

Confirms `CapCoverTrueFam3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` and directly discharges `CapSplit.ηfam`, `CapSplit.fam`,
and `CapSplit.fam_true` for both the flat Euclidean witness class `K₁'` and any curved smooth
`C⁴` convex shell metric `G`.
-/

namespace MathlibExtTest.Analysis.Scattering.CapCoverTrueFam3D

open MathlibExt.Analysis.Scattering.CapCoverTrueFam3D
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (K₁' chart₁)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (TrueFam)

/-- **Non-vacuity check on `K₁'`**: `metricTrueFamData_K₁'.exists_trueFam` produces an explicit
`TrueFam K₁'` family on small witness charts `chart₁ η`. -/
theorem trueFam_K₁'_nonvacuous :
    ∃ η₀ > 0, ∀ (η : ℝ) (hη : 0 < η) (hle : η ≤ min η₀ (1 / 10)),
      ∃ fam, TrueFam K₁' (ch := (chart₁ η ⟨hη, hle.trans (min_le_right _ _)⟩).ch) fam := by
  obtain ⟨ηfam, hηfam, fam, hfam⟩ := metricTrueFamData_K₁'.exists_trueFam
  refine ⟨ηfam, hηfam, fun η hη hle => ?_⟩
  let c := chart₁ η ⟨hη, hle.trans (min_le_right _ _)⟩
  exact ⟨fam c, hfam c (hle.trans (min_le_left _ _))⟩

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.riccati_escape' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riccati_escape

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.dip_lower_geo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dip_lower_geo

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.half_exit_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_exit_fwd

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.MetricTrueFamData.exists_hasClamp' depends
on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricTrueFamData.exists_hasClamp

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.MetricTrueFamData.exists_trueFam' depends
on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricTrueFamData.exists_trueFam

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.metricTrueFamData_K₁'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricTrueFamData_K₁'

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.capHasClamp_of_curved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capHasClamp_of_curved

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverTrueFam3D.capTrueFam_of_curved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capTrueFam_of_curved

/--
info: 'MathlibExtTest.Analysis.Scattering.CapCoverTrueFam3D.trueFam_K₁'_nonvacuous' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trueFam_K₁'_nonvacuous

end MathlibExtTest.Analysis.Scattering.CapCoverTrueFam3D
