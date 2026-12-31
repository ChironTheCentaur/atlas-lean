/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecChordTransfer3D

/-!
# Tests for `VecChordTransfer3D`
-/

open MathlibExt.Analysis.Scattering.VecChordTransfer3D

public section

namespace VecChordTransfer3DTest

/-- **Control**: the shift identity on a concrete instance. On `[0, 2]` with shift `1`, the times
with `t > 1` are the shifts of the times `u ∈ (0, 1]`, and the constant `1` integrates to `1` on
both sides. -/
theorem shift_cut_control :
    (∫ t in (0 : ℝ)..2, (if (1 : ℝ) < t then (1 : ℝ) else 0)) =
      ∫ u in (0 : ℝ)..1, (if (0 : ℝ) < u then (1 : ℝ) else 0) := by
  classical
  refine integral_shift_cut (a := 0) (b := 2) (a' := 0) (b' := 1) (ts := 1) (by norm_num)
    (by norm_num) (P := fun t => (1 : ℝ) < t) (Q := fun u => (0 : ℝ) < u) (fun _ => (1 : ℝ))
    (fun u => if (0 : ℝ) < u then (1 : ℝ) else 0) (fun t ht hP => ⟨⟨by linarith, by linarith [ht.2]⟩,
      show (0 : ℝ) < t - 1 by linarith⟩) (fun u hu hq => ⟨⟨by linarith, by linarith [hu.2]⟩,
      show (1 : ℝ) < u + 1 by linarith⟩) (Filter.Eventually.of_forall fun u _ => rfl)

/-- **Control**: the exit-time form of `∫ 1` over `[a', b']`. -/
theorem exit_time_control (a' b' : ℝ) :
    (∫ _u in a'..b', (1 : ℝ)) = ∫ _τ in (0 : ℝ)..(b' - a'), (1 : ℝ) :=
  integral_exit_time a' b' fun _ => (1 : ℝ)

end VecChordTransfer3DTest

/-- info: 'MathlibExt.Analysis.Scattering.VecChordTransfer3D.integral_shift_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_shift_cut

/-- info: 'MathlibExt.Analysis.Scattering.VecChordTransfer3D.chord_transfer_vel_cases' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_transfer_vel_cases

/-- info: 'MathlibExt.Analysis.Scattering.VecChordTransfer3D.chord_transfer_vel_exit' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_transfer_vel_exit

/-- info: 'MathlibExt.Analysis.Scattering.VecChordTransfer3D.integral_exit_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_exit_time

/-- info: 'VecChordTransfer3DTest.shift_cut_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VecChordTransfer3DTest.shift_cut_control

end
