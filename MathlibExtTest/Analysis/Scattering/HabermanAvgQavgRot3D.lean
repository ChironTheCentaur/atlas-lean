/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgQavgRot3D

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example (τ : ℝ) (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (k : R3) :
    habMod τ (F.map V) k = habMod τ F (V.symm k) :=
  habMod_map (τ := τ) (F := F) (V := V) (k := k)

example (F : HabFrame) {τ ν : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν) (hντ : ν ≤ τ)
    {k : R3} (hk : 0 < ‖k‖) (hkτ : ‖k‖ ≤ τ / 4) :
    ∫⁻ U, {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k) ∂rotRho ≤
      ENNReal.ofReal (8 * (ν / ‖k‖) ^ 2) :=
  lintegral_rot_habMod_le (F := F) (τ := τ) (ν := ν) (hτ := hτ) (hν0 := hν0) (hντ := hντ) (k := k) (hk := hk) (hkτ := hkτ)

example (F : HabFrame) {τ ν lam : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν)
    (hντ : ν ≤ τ) (hlam : 0 < lam) {g : R3 → ℂ} (hg : Measurable g)
    (hsupp : ∀ ξ, g ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ ‖freq ξ‖ ≤ τ / 4) :
    ∫⁻ U, ∫⁻ ξ, {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν}.indicator
        (fun ξ => ‖g ξ‖ₑ ^ 2) ξ ∂volume ∂rotRho ≤
      ENNReal.ofReal (32 * (ν / lam) ^ 2) * ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 :=
  lintegral_rot_lowMod_le (F := F) (τ := τ) (ν := ν) (lam := lam) (hτ := hτ) (hν0 := hν0) (hντ := hντ) (hlam := hlam) (g := g) (hg := hg) (hsupp := hsupp)

example (τ : ℝ) (F : HabFrame) (k k' : R3) :
    |habMod τ F k - habMod τ F k'| ≤ ‖k - k'‖ :=
  abs_habMod_sub_le (τ := τ) (F := F) (k := k) (k' := k')

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habMod_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habMod_map

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_habMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_habMod

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_rot_habMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_habMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_rotU_inv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_rotU_inv_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_rot_lowMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_lowMod_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.sqrt_perpSq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_perpSq_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.abs_habMod_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_habMod_sub_le

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
