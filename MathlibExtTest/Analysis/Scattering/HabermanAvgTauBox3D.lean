/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgTauBox3D

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example (F : HabFrame) {T ν a : ℝ} (hT : 0 < T) (ha : 1 ≤ a)
    (hν0 : 0 ≤ ν) {k : R3} (hkT : T ≤ a * ‖k‖) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k)
        ∂rotRho ≤ ENNReal.ofReal (T * (boxC a * (ν / ‖k‖) ^ 2)) :=
  lintegral_tau_rot_habMod_le (F := F) (T := T) (ν := ν) (a := a) (hT := hT) (ha := ha) (hν0 := hν0) (k := k) (hkT := hkT)

example (F : HabFrame) {T ν a lam : ℝ} (hT : 0 < T) (ha : 1 ≤ a)
    (hν0 : 0 ≤ ν) (hlam : 0 < lam) {g : R3 → ℂ} (hg : Measurable g)
    (hsupp : ∀ ξ, g ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ T ≤ a * ‖freq ξ‖) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, ∫⁻ ξ, {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν}.indicator
        (fun ξ => ‖g ξ‖ₑ ^ 2) ξ ∂volume ∂rotRho ≤
      ENNReal.ofReal (T * (boxC a * (2 * ν / lam) ^ 2)) * ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 :=
  lintegral_tau_rot_lowMod_le (F := F) (T := T) (ν := ν) (a := a) (lam := lam) (hT := hT) (ha := ha) (hν0 := hν0) (hlam := hlam) (g := g) (hg := hg) (hsupp := hsupp)

example (F : HabFrame) {T ν a : ℝ} (hT : 0 < T) (ha : 1 ≤ a) (hν0 : 0 ≤ ν)
    {k : R3} (hkT : T ≤ a * ‖k‖) (hνk : ν ≤ ‖k‖ / (20 * a)) :
    volume (Icc T (2 * T) ∩ {τ | habMod τ F k ≤ ν}) ≤
      ENNReal.ofReal (8 * T * (ν * (4 * T + ν)) / ‖k‖ ^ 2) :=
  volume_tau_habMod_le (F := F) (T := T) (ν := ν) (a := a) (hT := hT) (ha := ha) (hν0 := hν0) (k := k) (hkT := hkT) (hνk := hνk)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habMod_le_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habMod_le_lin

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.volume_lin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms volume_lin_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_habMod_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_habMod_tau

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.volume_tau_habMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms volume_tau_habMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_rot_band_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_band_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.boxC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_tau_rot_habMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_habMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.indTU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms indTU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_indTU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_indTU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurableSet_habMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_habMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_indTU_U' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_indTU_U

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_indTU_UX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_indTU_UX

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_indTU_TU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_indTU_TU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_lintegral_indTU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_lintegral_indTU

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_lintegral_indTU_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_lintegral_indTU_tau

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_tau_rot_lowMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_lowMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_indTU_TUX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_indTU_TUX

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
