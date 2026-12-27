/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellPlane3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellPlane3D`

Axiom guards for (4.1) and Lemma S (rung R4 of the Kerr-Maxwell line), and `rfl` twins of the
four-linear form and its symbol.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.IK_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IK_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.IK_planeWave_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IK_planeWave_real

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.nsq_toStd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsq_toStd

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.lemmaS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaS

example (pa pb pc p0 : Fin 3 → ℂ) : symK pa pb pc p0 =
    (∑ i, pa i * star (pb i)) * (∑ i, pc i * p0 i) +
      (∑ i, pc i * star (pb i)) * (∑ i, pa i * p0 i) := rfl

example (q : R3 → ℝ) (Ea Eb Ec E0 : VF) : IK q Ea Eb Ec E0 =
    ∫ x in cubeQ, (q x : ℂ) * ((∑ i, Ea x i * star (Eb x i)) * (∑ i, Ec x i * E0 x i) +
      (∑ i, Ec x i * star (Eb x i)) * (∑ i, Ea x i * E0 x i)) := rfl
