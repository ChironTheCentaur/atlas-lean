/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D

open MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open scoped SchwartzMap

/-- Lemma 2.1 instantiated: the zero field gives the trivial bound with `A = 0`. -/
example (M τ : ℝ) (hM : 1 ≤ M) (hMτ : M ≤ τ) (u v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    ‖crQForm (fun _ _ ↦ 0) u v‖ ≤
      9 * (0 + 0 ^ 2) / Real.sqrt M * crY M τ (1 / 2) u * crY M τ (1 / 2) v :=
  norm_crQForm_le hM hMτ le_rfl _ continuous_const (fun _ _ ↦ by simp) u v

/-- The interface statement of `R5_INTERFACE.md`, verbatim. -/
example {M τ A : ℝ} (hM : 1 ≤ M) (hMτ : M ≤ τ) (hA : 0 ≤ A)
    (a : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (ha : Continuous a) (haA : ∀ x j, |a x j| ≤ A)
    (u v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    ‖crQForm a u v‖ ≤ 9 * (A + A ^ 2) / Real.sqrt M * crY M τ (1 / 2) u * crY M τ (1 / 2) v :=
  norm_crQForm_le hM hMτ hA a ha haA u v

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D.norm_crQForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crQForm_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D.norm_lineDeriv_toL2_le_crY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lineDeriv_toL2_le_crY

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D.norm_toL2_le_beta_crY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_toL2_le_beta_crY

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D.norm_freq_pow_four_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freq_pow_four_le
