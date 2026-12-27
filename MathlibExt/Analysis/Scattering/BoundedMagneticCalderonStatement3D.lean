/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Krupchyk–Uhlmann uniqueness for bounded magnetic potentials in 3D: the statement (rung M0)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), Theorem 1.1 for `n = 3`:
for complex `A₁, A₂ ∈ L^∞(Ω; ℂ³)` and `q₁, q₂ ∈ L^∞(Ω; ℂ)` on a bounded open `Ω ⊂ ℝ³`, equal
Cauchy data of `L_{A,q} = ∑ⱼ (Dⱼ + Aⱼ)² + q` (`D = -i∇`) give `dA₁ = dA₂` and `q₁ = q₂`.

This file only **fixes the statement** (`KrupchykUhlmannUniqueness3D : Prop`); it proves nothing
about it. The proof is the subject of later rungs.

## Formulation

* Potentials (`IsBddMagPot R`): essentially bounded on `ℝ³`, zero a.e. off `closedBall 0 R`
  (the paper extends `A`, `q` by zero; Ω is any bounded open set between `closedBall 0 R` and
  `ball 0 R'`).
* Solutions (`IsMagSol R' A q u`): `u ∈ H¹(ball 0 R')`, given by an `L²` weak gradient `G`, with
  `L_{A,q} u = 0` in the distributional sense on `ball 0 R'`. Against a test `φ` this reads
  `∑ⱼ ∫ (Dⱼu + Aⱼu)(-Dⱼφ + Aⱼφ) + ∫ q u φ = 0`, which only needs `A, q ∈ L^∞`, `u ∈ H¹`.
* Data (`ExteriorMagDataSubset R R'`): every solution for `(A₁, q₁)` on `ball 0 R'` agrees on the
  shell `ball 0 R' \ closedBall 0 R` with a solution for `(A₂, q₂)`. This is the exterior form of
  the inclusion `C_{A₁,q₁} ⊆ C_{A₂,q₂}` of Cauchy data sets on any Ω with
  `closedBall 0 R ⊆ Ω ⊆ ball 0 R'` (glue a matching interior solution to the exterior one); it is
  one-way, which is all the paper's integral identity (its Prop. 3.2) uses.
* Conclusion: `curl A₁ = curl A₂` as distributions on `ℝ³` (`CurlEqDistr`) and `q₁ = q₂` a.e.

The conclusion cannot ask for `A₁ = A₂`: gauge potentials `A₂ = A₁ + ∇ψ`, `ψ ∈ W^{1,∞}` vanishing
off `closedBall 0 R`, have the same data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Partial derivative `∂ⱼ φ`. -/
def pd (j : Fin 3) (φ : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- Smooth test functions with compact support inside `ball 0 R'`. -/
def IsTestIn (R' : ℝ) (φ : R3 → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball (0 : R3) R'

/-- Smooth compactly supported test functions on `ℝ³`. -/
def IsTest (φ : R3 → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- Bounded potentials supported in `closedBall 0 R`: `f ∈ L^∞(ℝ³)`, `f = 0` a.e. off the ball. -/
def IsBddMagPot (R : ℝ) (f : R3 → ℂ) : Prop :=
  MemLp f ⊤ volume ∧ ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0

/-- `u ∈ H¹(ball 0 R')` with weak gradient `G`: `u, Gⱼ ∈ L²(ball 0 R')` and
`∫ u ∂ⱼφ = -∫ Gⱼ φ` for every test `φ` supported in the ball. -/
def HasWeakGradIn (R' : ℝ) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : Prop :=
  MemLp u 2 (volume.restrict (ball (0 : R3) R')) ∧
  (∀ j, MemLp (G j) 2 (volume.restrict (ball (0 : R3) R'))) ∧
  ∀ φ, IsTestIn R' φ → ∀ j, ∫ x, u x * pd j φ x = -∫ x, G j x * φ x

/-- Weak `H¹` solutions of `L_{A,q} u = ∑ⱼ (Dⱼ + Aⱼ)² u + q u = 0` in `ball 0 R'`, `D = -i∇`:
`∑ⱼ ∫ (Dⱼu + Aⱼu)(-Dⱼφ + Aⱼφ) + ∫ q u φ = 0` for every test `φ`, where `Dⱼu = -i Gⱼ` and
`-Dⱼφ = i ∂ⱼφ`. -/
def IsMagSol (R' : ℝ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (u : R3 → ℂ) : Prop :=
  ∃ G : Fin 3 → R3 → ℂ, HasWeakGradIn R' u G ∧ ∀ φ, IsTestIn R' φ →
    (∑ j, ∫ x, (-Complex.I * G j x + A j x * u x) * (Complex.I * pd j φ x + A j x * φ x)) +
      ∫ x, q x * u x * φ x = 0

/-- Exterior form of Cauchy-data inclusion: every solution for `(A₁, q₁)` on `ball 0 R'` agrees
a.e. on the shell `ball 0 R' \ closedBall 0 R` with a solution for `(A₂, q₂)`. -/
def ExteriorMagDataSubset (R R' : ℝ) (A₁ : Fin 3 → R3 → ℂ) (q₁ : R3 → ℂ)
    (A₂ : Fin 3 → R3 → ℂ) (q₂ : R3 → ℂ) : Prop :=
  ∀ u₁, IsMagSol R' A₁ q₁ u₁ → ∃ u₂, IsMagSol R' A₂ q₂ u₂ ∧
    ∀ᵐ x ∂volume, x ∈ ball (0 : R3) R' → x ∉ closedBall (0 : R3) R → u₂ x = u₁ x

/-- `curl A₁ = curl A₂` as distributions on `ℝ³`: `∂ⱼ Wₖ = ∂ₖ Wⱼ` for `W = A₁ - A₂`, i.e.
`∫ Wₖ ∂ⱼφ = ∫ Wⱼ ∂ₖφ` for every test `φ`. -/
def CurlEqDistr (A₁ A₂ : Fin 3 → R3 → ℂ) : Prop :=
  ∀ φ, IsTest φ → ∀ j k : Fin 3,
    ∫ x, (A₁ k x - A₂ k x) * pd j φ x = ∫ x, (A₁ j x - A₂ j x) * pd k φ x

/-- **Krupchyk–Uhlmann (2014), Theorem 1.1, `n = 3`, exterior Cauchy-data form.** For bounded
complex magnetic potentials `A₁, A₂` and bounded complex electric potentials `q₁, q₂`, all
supported in `closedBall 0 R`, and any `R' > R`: if the data of `(A₁, q₁)` are contained in those
of `(A₂, q₂)`, then `curl A₁ = curl A₂` and `q₁ = q₂` a.e. No smallness, no regularity of `A`
beyond `L^∞`, no Dirichlet-eigenvalue hypothesis. -/
def KrupchykUhlmannUniqueness3D : Prop :=
  ∀ R R' : ℝ, 0 < R → R < R' →
  ∀ (A₁ A₂ : Fin 3 → R3 → ℂ) (q₁ q₂ : R3 → ℂ),
    (∀ j, IsBddMagPot R (A₁ j)) → (∀ j, IsBddMagPot R (A₂ j)) →
    IsBddMagPot R q₁ → IsBddMagPot R q₂ →
    ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂ →
    CurlEqDistr A₁ A₂ ∧ q₁ =ᵐ[volume] q₂

/-- The data relation is reflexive (so the hypothesis of the theorem is satisfiable). -/
theorem exteriorMagDataSubset_refl (R R' : ℝ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) :
    ExteriorMagDataSubset R R' A q A q :=
  fun u hu => ⟨u, hu, Filter.Eventually.of_forall fun _ _ _ => rfl⟩

/-- The curl relation is reflexive. -/
theorem curlEqDistr_refl (A : Fin 3 → R3 → ℂ) : CurlEqDistr A A := by
  intro φ _ j k
  simp

/-- The zero function is a weak solution for every `(A, q)` (the solution sets are nonempty). -/
theorem isMagSol_zero (R' : ℝ) (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) :
    IsMagSol R' A q 0 := by
  refine ⟨0, ⟨MemLp.zero, fun _ => MemLp.zero, fun φ _ j => by simp⟩, fun φ _ => by simp⟩

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
