/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellPolar3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellPolar3D`

Axiom guards for Lemma E_K and Lemma P_K (rung R3b of the Kerr-Maxwell line), and `rfl` twins of
the phase datum and the face area.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.exists_sharp_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sharp_size

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.lemmaEK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaEK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.lemmaPK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPK

example (ε : ℝ) (Ea Eb Ec : VF) (θ : Fin 4 × Fin 4 × Fin 4) :
    dTh ε Ea Eb Ec θ =
      ((ε : ℂ) * phI θ.1) • Ea + ((ε : ℂ) * phI θ.2.1) • Eb + ((ε : ℂ) * phI θ.2.2) • Ec := rfl

example : faceA = volume.real (Icc (0 : Fin 2 → ℝ) (fun _ => π)) := rfl
