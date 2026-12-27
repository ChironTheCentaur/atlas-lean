/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KerrMaxwellGreen3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KerrMaxwellGreen3D`

Axiom guards for Lemma G_K (rung R2, Part A of the Kerr-Maxwell line), and an `rfl` twin of the
boundary quantity `tanSqV`.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.div_gKG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div_gKG

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.greenK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenK

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.greenK_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenK_data

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.norm_greenK_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenK_data_le

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.norm_greenK_data_le_of_maxData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenK_data_le_of_maxData

/--
info: 'MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.greenK_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenK_mode

example (f : VF) : tanSqV f = ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖f (Fin.insertNth i π y) j‖ ^ 2) := rfl
