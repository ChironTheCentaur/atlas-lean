/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D.fourier_mulChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_mulChi

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D.lintegral_schur_e2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_schur_e2

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D.fourier_cutComm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_cutComm

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D.crSymSq_shift_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crSymSq_shift_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D.crSym_diff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crSym_diff_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D.crY_one_cutComm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crY_one_cutComm_le

/-- The cutoff commutator bound, restated by hand. -/
example {M τ : ℝ} (hM : 1 ≤ M) (hMτ : M ≤ τ) (χ : 𝓢(ℝ, ℂ)) (u : 𝓢(R3, ℂ)) :
    crY M τ 1 (crMD M τ (-(1 / 2)) (mulChi χ u) - mulChi χ (crMD M τ (-(1 / 2)) u)) ≤
      (∫ η, ‖𝓕 χ η‖ * (8 * π * |η| * (1 + 2 * π * |η|) ^ 3)) / M * crY M τ (1 / 2) u :=
  crY_one_cutComm_le hM hMτ χ u
