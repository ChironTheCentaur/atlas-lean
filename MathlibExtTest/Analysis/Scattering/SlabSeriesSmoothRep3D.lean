/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D

open MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.contDiff_slabExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_slabExt

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.norm_iteratedFDeriv_slabExt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedFDeriv_slabExt_le

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.laplacian_slabExt_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_slabExt_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.slabExt_eq_slabSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slabExt_eq_slabSeries

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.slabExt_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slabExt_face

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.fderiv_slabExt_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_slabExt_face

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.contDiffOn_slabSeries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_slabSeries

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.laplacian_slabSeries_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_slabSeries_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.slab_harmonic_front_series_rep_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slab_harmonic_front_series_rep_explicit

/--
info: 'MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D.exists_smooth_harmonic_slab_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_harmonic_slab_rep
