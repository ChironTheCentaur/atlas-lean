/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D
open MathlibExt.Analysis.Scattering.HabermanAvgMeas3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example (t : ℝ) (F : HabFrame) {K J : ℝ → ℕ} (hK : Measurable K)
    (hJ : Measurable J) (ε : ℝ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => YVt t q.1 (F.map (rotU q.2)) (K q.1) (J q.1) ε g0 g :=
  measurable_YVt_tau_rot (t := t) (F := F) (K := K) (J := J) (hK := hK) (hJ := hJ) (ε := ε) (g0 := g0) (g := g) (hg0 := hg0) (hg := hg)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.stronglyMeasurable_avgOp_of_meas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stronglyMeasurable_avgOp_of_meas

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_eLpNorm_avgOp_of_meas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_eLpNorm_avgOp_of_meas

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.slabTU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabTU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_slabTU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_slabTU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.slabQ_eq_slabTU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabQ_eq_slabTU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_slabQ_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_slabQ_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.nBand_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nBand_le_iff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurableSet_nBand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_nBand_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_nBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_nBand

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_of_nat1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_of_nat1

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_cutB_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_cutB_tau

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_Wv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Wv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_vKJ_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_vKJ_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_YVt_tau_rot_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_YVt_tau_rot_fixed

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D.measurable_YVt_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_YVt_tau_rot

end MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D
