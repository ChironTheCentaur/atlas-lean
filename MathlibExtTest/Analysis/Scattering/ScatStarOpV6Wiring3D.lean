/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D

/-!
# Tests for the 4f-A v6 wiring (`ScatStarOpV6Wiring3D`)
-/

open MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D

/-- The C1 factor is sharp at `F = 2`: `max (2²) 4 = max 2 2 ^ 2 = 4`. -/
example : max ((2 : ℝ) ^ 2) 4 = max (2 : ℝ) 2 ^ 2 := max_sq_eq 2 (by norm_num)

/-- NormalFreezeTau is non-vacuous: the zero error satisfies it for any `τ`. -/
example (R τ : ℝ) (hR : 0 < R) :
    NormalFreezeTau (Finset.univ : Finset (Fin 2)) 1 τ R (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
  intro j _
  have : (0 : ℝ) ≤ 1 / R := by positivity
  simpa using this

/-- With `τ ≤ 1` the converted constant is the original one. -/
example (C τ : ℝ) (h : τ ≤ 1) : C * max 1 τ = C := by rw [max_eq_left h, mul_one]

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.wF_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wF_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.wSq_wF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wSq_wF_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.wSq_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wSq_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.overlap_HGF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap_HGF

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.hgf_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hgf_add

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.normalFreeze_of_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalFreeze_of_tau

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpV6Wiring3D.star_op_assembly_v6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms star_op_assembly_v6
