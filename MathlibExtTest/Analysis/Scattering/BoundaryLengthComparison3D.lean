/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.exists_chord_times' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_chord_times

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.chord_le_riemDist' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chord_le_riemDist

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.riemDist_le_integral' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_le_integral

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.length_comparison_of_riemDist_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_comparison_of_riemDist_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.exists_gauge_rigidity_of_riemDist_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity_of_riemDist_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.isSimpleOn_tilt_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSimpleOn_tilt_ball

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D.exists_gauge_rigidity_of_riemDist_le_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_rigidity_of_riemDist_le_tilt
