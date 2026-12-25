/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D`

Axiom audits, frozen (`rfl`) copies of the CGO vectors `zeta1`, `zeta2`, and the frozen headline
limit statement, so that rung M4c sees any drift.
-/

open MeasureTheory Metric Filter Topology
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.zeta1_add_zeta2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zeta1_add_zeta2

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.isCRZeta_zeta1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCRZeta_zeta1

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.isCRZeta_zeta2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCRZeta_zeta2

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.norm_zeta1_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_zeta1_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.norm_zeta2_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_zeta2_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.ez_zeta1_mul_ez_zeta2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ez_zeta1_mul_ez_zeta2

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.cgo_hasWeakGradIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_hasWeakGradIn

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.magForm_of_isMagSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magForm_of_isMagSol

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.per_s_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms per_s_estimate

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.N2_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms N2_le_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.exists_cgoAmp_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cgoAmp_bounds

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.rhs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rhs_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.two_mul_limF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_limF

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.tendsto_kuScale_inv_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_kuScale_inv_div

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.tendsto_cgo_phase_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgo_phase_integral

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D.tendsto_phase_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_phase_integral

/-- Frozen: `ζ₁ = sγ₁ + i(-ξ/2 + tγ₂)`. -/
example (ζ0 : Fin 3 → ℂ) (ξ : R3) (s : ℝ) :
    zeta1 ζ0 ξ s = fun j ↦ (⟨s * (ζ0 j).re, -(ξ j) / 2 + Real.sqrt (s ^ 2 - (∑ k, ξ k ^ 2) / 4) *
      (ζ0 j).im⟩ : ℂ) := rfl

/-- Frozen: `ζ₂ = -sγ₁ + i(-ξ/2 - tγ₂)`. -/
example (ζ0 : Fin 3 → ℂ) (ξ : R3) (s : ℝ) :
    zeta2 ζ0 ξ s = fun j ↦ (⟨-(s * (ζ0 j).re), -(ξ j) / 2 - Real.sqrt (s ^ 2 - (∑ k, ξ k ^ 2) / 4) *
      (ζ0 j).im⟩ : ℂ) := rfl

/-- Frozen headline: the cutoff-free phase integral tends to `0`. -/
example {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂)
    {ζ0 : Fin 3 → ℂ} (hζ0 : IsCRZeta ζ0 1) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) :
    Tendsto (fun s ↦ ∫ x, (∑ j, ζ0 j * (A₁ j x - A₂ j x)) *
        Complex.exp (kuPhase ζ0 1 (s ^ (-(1 / 4) : ℝ)) A₁ x +
          kuPhase (-ζ0) 1 (s ^ (-(1 / 4) : ℝ)) (-A₂) x) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ))) atTop (𝓝 0) :=
  tendsto_phase_integral hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hA₁a hA₂a hq₁a hq₂a hdata hζ0 hr hi
