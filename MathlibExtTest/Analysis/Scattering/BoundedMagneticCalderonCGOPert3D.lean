/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D`

Axiom audits, a frozen (`rfl`) copy of `IsKUPhaseDataE`, and the frozen fixed-direction CGO
statement, so that rung M4b sees any drift.
-/

open MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.IsKUPhaseData.toE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsKUPhaseData.toE

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.ampG_cgoAmp_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampG_cgoAmp_err

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.norm_ampG_cgoAmp_leE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampG_cgoAmp_leE

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.norm_kuWeak_cgoAmp_leE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kuWeak_cgoAmp_leE

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.exists_cgo_kuE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cgo_kuE

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.norm_transport_pert_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_transport_pert_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.exists_isKUPhaseDataE_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isKUPhaseDataE_fixed

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D.exists_kuCGO_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kuCGO_fixed

/-- Frozen copy of the phase data with transport error. -/
example (ζ : Fin 3 → ℂ) (ε a Cp : ℝ) (As : Fin 3 → R3 → ℂ) (Φ : R3 → ℂ) :
    IsKUPhaseDataE ζ ε a Cp As Φ ↔
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) ∧ (∀ j x, ‖As j x‖ ≤ a) ∧
      (∀ j x, ‖pd j (As j) x‖ ≤ Cp * ε⁻¹ * a) ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      (∀ x, ‖∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x‖ ≤ Cp * ε⁻¹ * a) ∧
      (∀ x, ‖Φ x‖ ≤ Cp * a) ∧ (∀ x j, ‖pd j Φ x‖ ≤ Cp * ε⁻¹ * a) ∧
      (∀ x j k, ‖pd j (pd k Φ) x‖ ≤ Cp * ε⁻¹ ^ 2 * a) := Iff.rfl

/-- Frozen headline: CGOs whose phase is that of the FIXED direction `ζ₀` (what M4b consumes). -/
example (R₀ R a Q₀ B : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) (hB : 0 ≤ B) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ0 ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ0 1 → IsCRZeta ζ s →
      (∀ j, ‖ζ j - s * ζ0 j‖ ≤ B) → 0 < ε → ε ≤ 1 →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j, IsBddMagPot R₀ (A j)) → MemLp q ⊤ volume →
      (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ C * (K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal +
          K₂ * (ε⁻¹ ^ 2 / s)) ∧
        (∀ j, ‖G j‖ ≤ 4 * C * (s * K₁ *
          ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal + K₂ * ε⁻¹ ^ 2)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R →
          IsMagSol R' A q (fun x ↦ ez (-ζ) x *
            (cgoAmp hR (MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.kuPhase
              ζ0 1 ε A) x + r x)) :=
  exists_kuCGO_fixed R₀ R a Q₀ B hR ha hQ hB
