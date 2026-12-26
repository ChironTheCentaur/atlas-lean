/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D`

Axiom audits of the main results, frozen (`rfl`) copies of the definitions they are stated with,
and frozen statements, so that the CGO rungs consuming them see any drift.
-/

open MeasureTheory Metric SchwartzMap LineDeriv ComplexConjugate
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.pd_ez' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_ez

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.ez_neg_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ez_neg_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.hasWeakGradIn_ez_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGradIn_ez_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.magSolForm_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magSolForm_conj

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.isMagSol_of_kuWeak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMagSol_of_kuWeak

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.crPair_neg_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crPair_neg_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.kuWeak_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuWeak_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.isCRZeta_adjZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCRZeta_adjZ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.crX_adjZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crX_adjZ

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.crPair_crZetaOp_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crPair_crZetaOp_adj

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.magQ_adj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magQ_adj

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D.magCarleman_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magCarleman_adjoint

/-- Frozen exponential weight `e^{x·ζ}`. -/
example (ζ : Fin 3 → ℂ) (x : R3) : ez ζ x = Complex.exp (linZ ζ x) := rfl

example (ζ : Fin 3 → ℂ) (x : R3) : linZ ζ x = ∑ j, ζ j * (x j : ℂ) := linZ_apply ζ x

/-- Frozen conjugated weak form. -/
example (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ)
    (x : R3) :
    kuWeakDens ζ A q u G ψ x =
      (∑ j, (G j x * pd j ψ x + 2 * ζ j * G j x * ψ x + -Complex.I * A j x * G j x * ψ x +
        Complex.I * A j x * u x * pd j ψ x)) + kuZero A q ζ x * u x * ψ x := rfl

example (ζ : Fin 3 → ℂ) (A : Fin 3 → R3 → ℂ) (q u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ψ : R3 → ℂ) :
    kuWeak ζ A q u G ψ = ∫ x, kuWeakDens ζ A q u G ψ x := rfl

/-- Frozen `IsMagSol` form. -/
example (A : Fin 3 → R3 → ℂ) (q w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) (φ : R3 → ℂ) :
    magSolForm A q w Gw φ =
      (∑ j, ∫ x, (-Complex.I * Gw j x + A j x * w x) * (Complex.I * pd j φ x + A j x * φ x)) +
        ∫ x, q x * w x * φ x := rfl

/-- Frozen adjoint vector. -/
example (ζ : Fin 3 → ℂ) (j : Fin 3) : adjZ ζ j = -conj (ζ j) := rfl

/-- Frozen identification statement. -/
example {R' : ℝ} {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    {ψ : R3 → ℂ} (hζ : ∑ j, ζ j ^ 2 = 0) (h : HasWeakGradIn R' u G)
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume) (hψ : IsTestIn R' ψ) :
    magSolForm A q (fun x => ez (-ζ) x * u x) (fun j x => ez (-ζ) x * (G j x + (-ζ) j * u x))
        (fun x => ez ζ x * ψ x) = kuWeak ζ A q u G ψ :=
  magSolForm_conj hζ h hA hq hψ

/-- Frozen solution transfer. -/
example {R' : ℝ} {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q u : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hζ : ∑ j, ζ j ^ 2 = 0) (h : HasWeakGradIn R' u G)
    (hA : ∀ j, MemLp (A j) ⊤ volume) (hq : MemLp q ⊤ volume)
    (hsol : ∀ ψ, IsTestIn R' ψ → kuWeak ζ A q u G ψ = 0) :
    IsMagSol R' A q (fun x => ez (-ζ) x * u x) :=
  isMagSol_of_kuWeak hζ h hA hq hsol

/-- Frozen Schwartz link to M2's pairing. -/
example {ζ : Fin 3 → ℂ} {A : Fin 3 → R3 → ℂ} {q : R3 → ℂ} (hA : ∀ j, MemLp (A j) ⊤ volume)
    (hq : MemLp q ⊤ volume) (u v : 𝓢(R3, ℂ)) :
    kuWeak ζ A q u (fun j x => ∂_{ej j} u x) (fun x => conj (v x)) =
      crPair (crZetaOp ζ u) v + magQ (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v :=
  kuWeak_schwartz hA hq u v

/-- Frozen adjoint estimate. -/
example {R B C₀ C₁ C S : ℝ} (h : HasMagCarlemanEst R B C₀ C₁ C S)
    (ζ : Fin 3 → ℂ) (s : ℝ) (hs : S ≤ s) (hζ : IsCRZeta ζ s)
    (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (hd : ∀ j x, ‖d j x‖ ≤ B) (hd' : ∀ j x, ‖d' j x‖ ≤ B)
    (hc : ∀ x, ‖c x‖ ≤ C₀ + C₁ * s) (v : 𝓢(R3, ℂ)) (hv : ∀ x : R3, R < ‖x‖ → v x = 0)
    (N : ℝ) (hN : ∀ u : 𝓢(R3, ℂ),
      ‖crPair (crZetaOp ζ u) v + magQ d d' c u v‖ ≤ N * crX ζ s (1 / 2) u) :
    crX ζ s (1 / 2) v ≤ C * N :=
  magCarleman_adjoint h ζ s hs hζ d d' c hd hd' hc v hv N hN

/-- A non-trivial instance of the null condition `ζ·ζ = 0`: `ζ = (1, i, 0)`. -/
example : ∑ j, (![1, Complex.I, 0] : Fin 3 → ℂ) j ^ 2 = 0 := by
  simp [Fin.sum_univ_three]
