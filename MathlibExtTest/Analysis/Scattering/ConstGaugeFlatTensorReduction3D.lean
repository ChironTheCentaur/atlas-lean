/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D

/-!
# Tests for `ConstGaugeFlatTensorReduction3D`
-/

open Set Metric
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatTensorCapGauge3D
open MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D

namespace MathlibExtTest.Analysis.Scattering.ConstGaugeFlatTensorReduction3D

/-! ## Smoke tests

The cap of `FlatTensorCapGauge3D`'s tests: `x₀ = e₂`, `d = 1`, `r = 1`, `η = 1/2`. It is thin:
`(1 + 1) * 1 ≤ (2 - 1/2)²`. -/

/-- The ray condition of the uniqueness theorem holds on the test cap, for the pole `e = x₀`. -/
example : ∀ z ∈ lensCap (EuclideanSpace.single 2 1) 1 1 (1 / 2),
    0 ≤ inner ℝ (z + (1 : ℝ) • EuclideanSpace.single 2 1)
      ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 (1 : ℝ)) :=
  inner_pole_nonneg (by norm_num) (by simp) (by norm_num) (by norm_num)

/-- The test cap is not empty. -/
example : (lensCap (EuclideanSpace.single 2 1) 1 1 (1 / 2)).Nonempty := ⟨capPt, capPt_mem⟩

/-- The split applies to a nonzero smooth field on the test cap. -/
example : bumpField ≠ 0 ∧
    ∃ w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 w ∧
    (∀ z ∈ lensCap (EuclideanSpace.single 2 1) 1 1 (1 / 2), ‖z‖ = 1 → w z = 0) ∧
    ∀ z ∈ lensCap (EuclideanSpace.single 2 1) 1 1 (1 / 2), ∀ i,
      ∑ j, (bumpField z i j - symGrad w z i j) *
        ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 (1 : ℝ)) j = 0 := by
  refine ⟨fun h => by simpa [h] using bumpField_zero, ?_⟩
  obtain ⟨w, hw, _, hout, hsplit⟩ := exists_constGauge_split_cap (n := 0) (r := 1)
    (x₀ := EuclideanSpace.single 2 1) (d := 1) (η := 1 / 2)
    (by exact_mod_cast contDiff_bumpField (m := 2)) one_pos (by simp) one_pos (by norm_num)
    (by norm_num) fun y hy => bumpField_eq_zero hy
  exact ⟨w, by exact_mod_cast hw, hout, hsplit⟩

/-- Control: the refuting field is not in the constant gauge of the test cap. -/
example : ¬ IsConstGauge ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 1)
    (capTwist (EuclideanSpace.single 2 1) 1 1 (1 / 2)) := not_isConstGauge_capTwist

/-- Control: on a shell cap the ray condition fails. -/
example : ¬ ∀ z ∈ lensCap (EuclideanSpace.single 2 1) 0 1 (1 / 2),
    0 ≤ inner ℝ (z + (0 : ℝ) • EuclideanSpace.single 2 1)
      ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 1) := not_hpos_shell

/-- Control: without the outer-face condition, a nonzero constant potential is in the gauge. -/
example : EuclideanSpace.single 2 (1 : ℝ) ≠ 0 ∧ ∀ z i,
    ∑ j, symGrad (fun _ => EuclideanSpace.single 2 (1 : ℝ)) z i j *
      ((1 : ℝ)⁻¹ • EuclideanSpace.single 2 (1 : ℝ)) j = 0 :=
  ⟨by simp, fun z i => const_symGrad_constGauge _ _ z i⟩

/-! ## Axiom guards -/

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.exists_exit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_exit

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.eq_zero_of_symGrad_constGauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_symGrad_constGauge

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.inner_pos_of_mem_lensCap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_pos_of_mem_lensCap

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.inner_pole_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_pole_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.fderiv_rayInt_dir' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_rayInt_dir

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.contDiff_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_pot

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.contDiff_symGrad_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_symGrad_pot

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.inner_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_pot

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.sum_symGrad_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_symGrad_pot

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.pot_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pot_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.exists_constGauge_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_constGauge_split

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.exists_constGauge_split_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_constGauge_split_cap

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.not_isConstGauge_capTwist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isConstGauge_capTwist

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.not_hpos_shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_hpos_shell

/-- info: 'MathlibExt.Analysis.Scattering.ConstGaugeFlatTensorReduction3D.const_symGrad_constGauge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms const_symGrad_constGauge

end MathlibExtTest.Analysis.Scattering.ConstGaugeFlatTensorReduction3D
