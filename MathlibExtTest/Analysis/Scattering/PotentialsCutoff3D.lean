/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PotentialsCutoff3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PotentialsCutoff3D`
-/

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PotentialsCutoff3D

/-- The cutoff theorem with the constant cutoff `χₙ = 1` is part (i) again: its hypotheses reduce
to `v` having compact support in the region, and the commutators vanish. -/
example (ch : ScatChart) (F r : ℝ) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (hvr : tsupport v ⊆ ch.region)
    (hvL : MeasureTheory.MemLp (ch.dsF F v) 2 (ch.measureF r)) :
    hvL.toLp (ch.dsF F v) ∈ ch.potSpace F r :=
  dsF_mem_potSpace_of_cutoff ch F r hv.contDiffOn hvL (fun _ _ => 1)
    (fun _ => contDiffOn_const) (fun _ => by simpa using hvc) (fun _ => by simpa using hvr)
    (fun _ _ _ => by simp) (fun _ _ => tendsto_const_nhds) (D := 0) MeasureTheory.MemLp.zero
    (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsCutoff3D.dsF_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_smul

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsCutoff3D.norm_toSym6_symD_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_toSym6_symD_le

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsCutoff3D.norm_dsF_smul_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_dsF_smul_le

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsCutoff3D.mem_potSpace_of_cutoff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_potSpace_of_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsCutoff3D.dsF_mem_potSpace_of_cutoff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_mem_potSpace_of_cutoff
