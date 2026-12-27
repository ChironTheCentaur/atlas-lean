/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellUnique3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellUnique3D`

Axiom guards for the series lemma and the uniqueness of small Kerr solutions (rung R2, Part C),
and `rfl` twins of the mixed extension, the scalar mixed coefficient and the uniqueness radius.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.eq_serF_pecCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_serF_pecCoeff

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.phiK_coefK_of_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phiK_coefK_of_sol

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.isSmallSolK_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolK_unique

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.existsUnique_smallSolK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_smallSolK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kDataClose_of_neumannClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kDataClose_of_neumannClose

example (j : Fin 3) (x : R3) :
    mixS j x = ∏ i, if i = j then 1 else Real.sign (Real.sin (x i)) := rfl

example (j : Fin 3) (f : R3 → ℂ) (x : R3) :
    mixP j f x = (mixS j x : ℂ) * f (fun i => Real.arccos (Real.cos (x i))) := rfl

example (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) : pecCoeff w j n = pecCo (fun x => w x j) j n := rfl

example (k M Cd cχ : ℝ) :
    uniqRadK k M Cd cχ = 1 / (5 * (Cd + cχ + 1) * (ck k * (16 * CW * |M|) * cχ + 1)) := rfl
