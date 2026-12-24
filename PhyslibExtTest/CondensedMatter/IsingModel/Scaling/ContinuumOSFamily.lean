/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSFamily

/-! Tests for `GramStrip` and `ContinuumOSFamily` (rung M4c, part b): strip data from a smooth
Gram realization, smooth chart vectors of test towers, and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSFamily

open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.WideStrip
open scoped ContDiff

/-- Non-vacuity: a constant curve (Gram kernel constant) gives strip data. -/
example (c : ℂ) :
    StripData ‖c‖ (1 / 4) (1 / 2) (fun x k => iteratedDeriv k (fun _ : ℝ => c) x) := by
  have h := stripData_of_gram (v := fun _ : ℝ => c) contDiff_const one_pos
    (g := fun _ => @inner ℂ _ _ c c) (fun _ _ _ _ => rfl) (B := ‖c‖) (fun _ _ => le_rfl)
  simpa using h

/-- Non-vacuity of `TestTower`: the zero tower, on any reflection. -/
example {d B k : ℕ} {R : StatMech.Ising.Scaling.LatticeReflection.SiteReflection d}
    {ρ : StatMech.Ising.Scaling.Transfer.RealReflection R} : TestTower ρ B k :=
  ⟨fun _ _ _ => 0, fun _ _ _ => GoodT.zero, fun _ _ => continuous_const,
    fun _ _ _ s => hasDerivAt_const s 0⟩

/--
info: 'StatMech.Ising.Scaling.WideStrip.stripData_of_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripData_of_gram

/--
info: 'StatMech.Ising.Scaling.WideStrip.hasSum_taylor_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_taylor_of_bound

/--
info: 'StatMech.Ising.Scaling.WideStrip.taylorBound_of_gram_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms taylorBound_of_gram_le

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_hvec_of_moduli' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_hvec_of_moduli

/--
info: 'StatMech.Ising.Scaling.Transfer.hasDerivAt_towerVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_towerVec

/--
info: 'StatMech.Ising.Scaling.Transfer.contDiff_towerVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_towerVec

/--
info: 'StatMech.Ising.Scaling.Transfer.stripData_towerVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripData_towerVec

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSFamily
