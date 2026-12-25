/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncShortChord3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BncMetricFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.depth_pos_of_concave' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms depth_pos_of_concave

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.exists_dNor_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_dNor_neg

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncVel_bncState' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncVel_bncState

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.isChord_metricFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isChord_metricFlow

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.sub_emb_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_emb_eq

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.norm_emb_sq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_emb_sq

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.tan_depth_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tan_depth_lt

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.segLen_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms segLen_le

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.exists_bdist_eq_chord' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bdist_eq_chord

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.chordMinimizes_of_inU' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chordMinimizes_of_inU

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.isGeodesicOn_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGeodesicOn_mono

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.eventually_lt_of_hasDerivAt_neg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_lt_of_hasDerivAt_neg

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.bncMom_timeScale' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMom_timeScale

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.short_of_setup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short_of_setup

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.reach_of_setup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reach_of_setup

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.localChordsMinimize_of_setup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localChordsMinimize_of_setup

/--
info: 'MathlibExt.Analysis.Scattering.BncMetricFlow3D.eventually_localChordsMinimize' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_localChordsMinimize
