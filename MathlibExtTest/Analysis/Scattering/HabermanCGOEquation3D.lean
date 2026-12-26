/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanCGOEquation3D

open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habSym_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habWDot_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWDot_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.measurePreserving_neg_habWMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_neg_habWMeasure

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.measurePreserving_neg_habMuDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_neg_habMuDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.star_add_Lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_add_Lp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.star_smul_Lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_smul_Lp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.norm_star_Lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_star_Lp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habConjL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConjL

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habConjL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConjL_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.norm_habConjL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habConjL_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habConjDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConjDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.norm_habConjDot_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habConjDot_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.norm_habConjDot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habConjDot_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.coeFn_habConjDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_habConjDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.schwartzConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schwartzConj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.schwartzConj_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schwartzConj_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.conj_planeWave_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_planeWave_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.fourier_schwartzConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_schwartzConj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habConjDot_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConjDot_habEmbedDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habSesqOfBilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSesqOfBilin

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.habSesqOfBilin_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSesqOfBilin_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.norm_habSesqOfBilin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habSesqOfBilin_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOEquation3D.exists_habCGO_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habCGO_sol
