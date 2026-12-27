/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradSize3D

/-!
# Tests for rung R6 (sizes of exponentials): axiom guards, statements, a concrete check
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open Set Real

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.norm_iteratedFDeriv_gE_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iteratedFDeriv_gE_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.c3Le_gE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms c3Le_gE

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.abs_gE_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_gE_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.sqrt_faceL2Sq_gE_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_faceL2Sq_gE_le

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.zN_Zt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zN_Zt_le


/-- Lemma X, restated: the `C³(Q̄)` size of `Re(c e^{ζ·x})`. -/
example (c : ℂ) (ζ : Fin 3 → ℂ) :
    C3Le (gE c ζ) (‖c‖ * Real.exp (π * ∑ i, ‖ζ i‖) * (1 + ∑ i, ‖ζ i‖) ^ 3) :=
  c3Le_gE c ζ

/-- The design triples have `Σ|ζᵢ| ≤ 6ρ + 12`. -/
example {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7) (t : Fin 3) :
    ∑ i, ‖Zt e ρ k t i‖ ≤ 6 * ρ + 12 :=
  zN_Zt_le he hρ k t

/-- Concrete: for `ζ = 0`, `gE 1 0 ≡ 1`, and the sup bound is attained (`|1| ≤ e⁰ = 1`). -/
example : gE 1 0 0 = 1 ∧ ‖(1 : ℂ)‖ * Real.exp (π * zN 0) = 1 := by
  constructor
  · simp [gE, eZ, Lz_apply]
  · simp [zN]
