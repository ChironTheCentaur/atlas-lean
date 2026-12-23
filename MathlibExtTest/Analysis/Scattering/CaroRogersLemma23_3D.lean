/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
open MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D.crSym_half_shift_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crSym_half_shift_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D.integrable_mulW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mulW

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D.crY_half_mulChi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_half_mulChi_le

/-- Lemma 2.3, restated by hand. -/
example {M τ : ℝ} (hM : 1 ≤ M) (hMτ : M ≤ τ) (f : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) :
    ‖(crMD M τ (1 / 2) (mulChi f u)).toLp 2‖ ≤
      (∫ η, ‖𝓕 f η‖ * (2 * (1 + 2 * π * |η|))) * ‖(crMD M τ (1 / 2) u).toLp 2‖ :=
  crY_half_mulChi_le hM hMτ f u
