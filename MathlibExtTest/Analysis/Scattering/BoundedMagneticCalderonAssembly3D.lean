/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D`

Axiom audits of the main results, frozen (`rfl`) copies of the definitions they are stated with,
and the frozen CGO statement, so that rung M4 sees any drift.
-/

open MeasureTheory Metric SchwartzMap LineDeriv ComplexConjugate Filter Topology
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.kuWeak_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuWeak_add

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.exists_cgo_of_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cgo_of_amp

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.kuWeak_amp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuWeak_amp_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.norm_kuWeak_amp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kuWeak_amp_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.ampG_cgoAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampG_cgoAmp

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.norm_ampG_cgoAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ampG_cgoAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.norm_kuWeak_cgoAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kuWeak_cgoAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.exists_cgo_ku' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cgo_ku

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.tendsto_cgo_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgo_bounds

/-- Frozen residual pieces. -/
example (As : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (j : Fin 3) (x : R3) :
    ampC As b j x = pd j b x + Complex.I * (As j x * b x) := rfl

example (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q b : R3 → ℂ) (x : R3) :
    ampE ζ A q b x = (∑ j, (2 * ζ j + -Complex.I * A j x) * pd j b x) + kuZero A q ζ x * b x :=
  rfl

example (ζ : Fin 3 → ℂ) (A As : Fin 3 → R3 → ℂ) (q b : R3 → ℂ) (x : R3) :
    ampG ζ A q As b x = ampE ζ A q b x - ∑ j, pd j (ampC As b j) x := rfl

example (A As : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (j : Fin 3) (x : R3) :
    ampH A As b j x = Complex.I * (A j x - As j x) * b x := rfl

/-- Frozen phase hypothesis (must match the phase file's `kuPhase_spec` + `mollR` lemmas). -/
example (ζ : Fin 3 → ℂ) (ε a Cp : ℝ) (As : Fin 3 → R3 → ℂ) (Φ : R3 → ℂ) :
    IsKUPhaseData ζ ε a Cp As Φ ↔
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (As j)) ∧ (∀ j x, ‖As j x‖ ≤ a) ∧
      (∀ j x, ‖pd j (As j) x‖ ≤ Cp * ε⁻¹ * a) ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      (∀ x, ∑ j, ζ j * pd j Φ x + Complex.I * ∑ j, ζ j * As j x = 0) ∧
      (∀ x, ‖Φ x‖ ≤ Cp * a) ∧ (∀ x j, ‖pd j Φ x‖ ≤ Cp * ε⁻¹ * a) ∧
      (∀ x j k, ‖pd j (pd k Φ) x‖ ≤ Cp * ε⁻¹ ^ 2 * a) := Iff.rfl

example (s : ℝ) : kuScale s = s ^ (-(1 / 4) : ℝ) := rfl

/-- Frozen CGO statement (what rung M4 consumes). -/
example (R a Q₀ Cp : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) (hCp : 0 ≤ Cp) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ s → 0 < ε → ε ≤ 1 →
      ∀ (A As : Fin 3 → R3 → ℂ) (q Φ : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) →
      MemLp q ⊤ volume → (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      IsKUPhaseData ζ ε a Cp As Φ → (∀ j, MemLp (fun x ↦ A j x - As j x) 2 volume) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ C * (K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
          K₂ * (ε⁻¹ ^ 2 / s)) ∧
        (∀ j, ‖G j‖ ≤ 4 * C * (s * K₁ * ∑ j, (eLpNorm (fun x ↦ A j x - As j x) 2 volume).toReal +
          K₂ * ε⁻¹ ^ 2)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ R' : ℝ, R' ≤ R → IsMagSol R' A q (fun x ↦ ez (-ζ) x * (cgoAmp hR Φ x + r x)) :=
  exists_cgo_ku R a Q₀ Cp hR ha hQ hCp

/-- Frozen rate statement. -/
example {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (C K₁ K₂ : ℝ) :
    Tendsto (fun s ↦ C * (K₁ * f (kuScale s) + K₂ * ((kuScale s)⁻¹ ^ 2 / s))) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ 4 * C * (s * K₁ * f (kuScale s) + K₂ * (kuScale s)⁻¹ ^ 2) / s) atTop
      (𝓝 0) :=
  tendsto_cgo_bounds hf C K₁ K₂

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.exists_isKUPhaseData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isKUPhaseData

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.tendsto_kuMoll_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_kuMoll_defect

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D.exists_kuCGO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kuCGO

example (ε : ℝ) (A : Fin 3 → R3 → ℂ) (j : Fin 3) :
    kuMoll ε A j = MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D.mollR ε (A j) := rfl

/-- Frozen headline CGO statement (unconditional; what rung M4 consumes). -/
example (R₀ R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S K₁ K₂ : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : Fin 3 → ℂ) (s ε : ℝ), S ≤ s → IsCRZeta ζ s → 0 < ε → ε ≤ 1 →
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
              ζ s ε A) x + r x)) :=
  exists_kuCGO R₀ R a Q₀ hR ha hQ

/-- Frozen defect limit. -/
example {R₀ : ℝ} {A : Fin 3 → R3 → ℂ} (hA : ∀ j, IsBddMagPot R₀ (A j)) :
    Tendsto (fun ε ↦ ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll ε A j x) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_kuMoll_defect hA
