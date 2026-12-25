/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D`

Axiom audits of the main results, frozen (`rfl`) copies of the definitions they are stated with,
and the frozen solvability statement, so that the CGO assembly (M3 part 3) sees any drift.
-/

open MeasureTheory Metric SchwartzMap LineDeriv ComplexConjugate
open scoped SchwartzMap InnerProductSpace
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.xM_xM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xM_xM

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.norm_toL2_le_crX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_toL2_le_crX

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.norm_freq_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freq_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.norm_pd_toL2_le_crX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pd_toL2_le_crX

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.denseRange_xJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseRange_xJ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.realU_xJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realU_xJ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.realG_xJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realG_xJ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.norm_realU_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_realU_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.norm_realG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_realG_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.pairL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairL_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.realU_weakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realU_weakGrad

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.kuWeak_eq_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuWeak_eq_split

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.kuWeak_conj_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuWeak_conj_add

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.kuWeak_conj_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuWeak_conj_smul

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.kuL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuL_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.kuL_xJ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuL_xJ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.inner_kuRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_kuRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.exists_inner_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_inner_rep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.exists_kuWeak_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kuWeak_sol

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.hasWeakGradIn_of_global' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGradIn_of_global

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.conj_testConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_testConj

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonSolve3D.testConj_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms testConj_support

/-- Frozen weight symbol `X_ζ(ξ)^b`. -/
example (ζ : Fin 3 → ℂ) (s b : ℝ) (ξ : R3) : xSym ζ s b ξ = ((crXWeight ζ s ξ ^ b : ℝ) : ℂ) := rfl

/-- Frozen embedding `J u = X_ζ(D)^{1/2} u ∈ L²`. -/
example (ζ : Fin 3 → ℂ) (s : ℝ) (u : 𝓢(R3, ℂ)) :
    xJ ζ s u = (fourierMultiplierCLM ℂ (xSym ζ s (1 / 2)) u).toLp 2 := rfl

example (ζ : Fin 3 → ℂ) (s : ℝ) (u : 𝓢(R3, ℂ)) : ‖xJ ζ s u‖ = crX ζ s (1 / 2) u := rfl

/-- Frozen weak-form coefficients. -/
example (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ) (j : Fin 3) (x : R3) :
    kuα ζ A ψ j x = pd j ψ x + 2 * ζ j * ψ x + -Complex.I * A j x * ψ x := rfl

example (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q ψ : R3 → ℂ) (x : R3) :
    kuβ ζ A q ψ x = (∑ j, Complex.I * A j x * pd j ψ x) + kuZero A q ζ x * ψ x := rfl

/-- Frozen test class. -/
example (R : ℝ) (v : 𝓢(R3, ℂ)) : v ∈ suppSub R ↔ ∀ x : R3, R < ‖x‖ → v x = 0 := Iff.rfl

/-- Frozen solvability statement (what the CGO assembly consumes). -/
example (R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j, MemLp (A j) ⊤ volume) → MemLp q ⊤ volume →
      (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∀ (F : 𝓢(R3, ℂ) →ₗ⋆[ℂ] ℂ) (N : ℝ), 0 ≤ N →
      (∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) → ‖F v‖ ≤ N * crX ζ s (1 / 2) v) →
      ∃ (r : L2) (G : Fin 3 → L2),
        ‖r‖ ≤ s ^ (-(1 / 2) : ℝ) * (C * N) ∧ (∀ j, ‖G j‖ ≤ 4 * Real.sqrt s * (C * N)) ∧
        (∀ φ, IsTest φ → ∀ j, ∫ x, r x * pd j φ x = -∫ x, G j x * φ x) ∧
        ∀ v : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → v x = 0) →
          kuWeak ζ A q r (fun j x ↦ G j x) (fun x ↦ conj (v x)) = F v :=
  exists_kuWeak_sol R a Q₀ hR ha hQ

/-- Frozen frequency bound. -/
example {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) (hs1 : 1 ≤ s) (ξ : R3) :
    ‖(2 * Real.pi) • ξ‖ ^ 2 ≤ 16 * s * crXWeight ζ s ξ :=
  norm_freq_sq_le hζ hs1 ξ
