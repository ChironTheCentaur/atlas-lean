/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgQavg3D

open MeasureTheory Set
open scoped ENNReal Pointwise
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) :
    volume (twoBandC a b κ) ≤ ENNReal.ofReal (16 * a * b) :=
  volume_twoBandC_le (a := a) (b := b) (κ := κ) (ha := ha) (hb := hb) (hκ0 := hκ0) (hκ := hκ)

example {u₁ u₂ : R3} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : inner ℝ u₁ u₂ = 0)
    {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) :
    sph {ω : Metric.sphere (0 : R3) 1 |
      |inner ℝ (ω : R3) u₁| ≤ a ∧ |inner ℝ (ω : R3) u₂ - κ| ≤ b} ≤ ENNReal.ofReal (48 * a * b) :=
  sph_twoBand_le (u₁ := u₁) (u₂ := u₂) (h1 := h1) (h2 := h2) (h12 := h12) (a := a) (b := b) (κ := κ) (ha := ha) (hb := hb) (hκ0 := hκ0) (hκ := hκ)

example (F : HabFrame) {τ ν r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hν0 : 0 ≤ ν)
    (hντ : ν ≤ τ) {ω : R3} (hω : ‖ω‖ = 1) (h : habMod τ F (r • ω) ≤ ν) :
    |inner ℝ ω F.e1| ≤ ν / r ∧ |inner ℝ ω F.e2 - r / (2 * τ)| ≤ 2 * ν / r :=
  habMod_twoBand (F := F) (τ := τ) (ν := ν) (r := r) (hτ := hτ) (hr := hr) (hν0 := hν0) (hντ := hντ) (ω := ω) (hω := hω) (h := h)

example (F : HabFrame) {τ ν r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hrτ : r ≤ τ / 4)
    (hν0 : 0 ≤ ν) (hντ : ν ≤ τ) :
    sph {ω : Metric.sphere (0 : R3) 1 | habMod τ F (r • (ω : R3)) ≤ ν} ≤
      ENNReal.ofReal (96 * (ν / r) ^ 2) :=
  sph_habMod_le (F := F) (τ := τ) (ν := ν) (r := r) (hτ := hτ) (hr := hr) (hrτ := hrτ) (hν0 := hν0) (hντ := hντ)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.eNorm3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eNorm3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.abs_eNorm3_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_eNorm3_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.twoBandC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoBandC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_eNorm3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_eNorm3

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurableSet_twoBandC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_twoBandC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fibre_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fibre_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.piFinSuccAbove_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms piFinSuccAbove_symm_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.volume_twoBandC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms volume_twoBandC_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.eNorm3_coordEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eNorm3_coordEquiv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.exists_basis_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_basis_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurableSet_twoBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_twoBand

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.sph_twoBand_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sph_twoBand_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habMod_twoBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habMod_twoBand

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.sph_habMod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sph_habMod_le

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
