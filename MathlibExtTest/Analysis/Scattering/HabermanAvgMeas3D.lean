/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgMeas3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgMeas3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example (F : HabFrame) {K J : ℝ → ℕ} (hK : Measurable K)
    (hJ : Measurable J) (ε : ℝ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => Yq q.1 (F.map (rotU q.2)) (K q.1) (J q.1) ε g0 g :=
  measurable_Yq_tau_rot (F := F) (K := K) (J := J) (hK := hK) (hJ := hJ) (ε := ε) (g0 := g0) (g := g) (hg0 := hg0) (hg := hg)

example (F : HabFrame) {K J : ℝ → ℕ} (hK : Measurable K)
    (hJ : Measurable J) (ε : ℝ) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot =>
      YIVq q.1 (F.map (rotU q.2)) (Finset.range (K q.1 + 1)) (J q.1) ε g0 g :=
  measurable_YIVq_tau_rot (F := F) (K := K) (J := J) (hK := hK) (hJ := hJ) (ε := ε) (g0 := g0) (g := g) (hg0 := hg0) (hg := hg)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_cutL2_tau_rot_nu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_cutL2_tau_rot_nu

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_qFac_tau_rot_nu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_qFac_tau_rot_nu

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_habLev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_habLev

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_cutA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_cutA

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurableSet_isI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_isI

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_shellR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_shellR

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_nuII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_nuII

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_nuIV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_nuIV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_term_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_term_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_Yq_tau_rot_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Yq_tau_rot_fixed

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_YIVq_tau_rot_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_YIVq_tau_rot_fixed

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_of_nat_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_of_nat_index

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_Yq_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Yq_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgMeas3D.measurable_YIVq_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_YIVq_tau_rot

end MathlibExt.Analysis.Scattering.HabermanAvgMeas3D
