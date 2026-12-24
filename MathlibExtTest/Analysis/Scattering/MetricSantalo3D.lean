/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSantalo3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santaloH_flowBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloH_flowBox

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santaloH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloH

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santaloMeasureH_ae_inflowChord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMeasureH_ae_inflowChord

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santaloH_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloH_volume

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.momGradNondeg_metricHam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms momGradNondeg_metricHam

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_metricShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_metricShell

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santalo_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_metric

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santalo_volume_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_volume_metric

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.santaloMeasureH_metricHam_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santaloMeasureH_metricHam_congr

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.volume_eq_of_travelTime_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_eq_of_travelTime_eq
