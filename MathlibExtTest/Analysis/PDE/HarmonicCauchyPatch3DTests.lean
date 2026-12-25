/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

import MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

open MeasureTheory InnerProductSpace Laplacian Metric
open scoped ContDiff
open MathlibExt.Analysis.PDE.SchrodingerCarleman3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

-- The two faces of the AH106a problem are face pieces: `F_N = {x₀ = L/2}`, `F_D = {x₁ = L/2}`
-- (open faces of the cube `(-L/2, L/2)³`).
example (L : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ facePiece 0 (L / 2) (L / 2) ↔
      x 0 = L / 2 ∧ x 1 ∈ Set.Ioo (-(L / 2)) (L / 2) ∧ x 2 ∈ Set.Ioo (-(L / 2)) (L / 2) := by
  simp only [facePiece, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, h 1 (by decide), h 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2

-- Theorem B core on the face `F_N`.
example (L : ℝ) {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {α₁ α₂ : ℝ} {l₁ l₂ : Fin 3 → ℝ}
    (hloc : ∀ p ∈ facePiece 0 (L / 2) (L / 2), ∃ r > 0, ∃ h₁ h₂ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ h₁ ∧ ContDiff ℝ ∞ h₂ ∧ (∀ x ∈ ball p r, Δ h₁ x = 0) ∧
      (∀ x ∈ ball p r, Δ h₂ x = 0) ∧ (∀ x ∈ ball p r, x 0 = L / 2 → h₁ x = 0) ∧
      (∀ x ∈ ball p r, x 0 = L / 2 → h₂ x = 0) ∧
      ∀ x ∈ ball p r, x ∈ facePiece 0 (L / 2) (L / 2) →
        φ x = aff α₁ l₁ x * pd h₁ 0 x - aff α₂ l₂ x * pd h₂ 0 x)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ facePiece 0 (L / 2) (L / 2)) {ε : ℝ} (hε : 0 < ε)
    (hzero : ∀ x ∈ facePiece 0 (L / 2) (L / 2), dist x q < ε → φ x = 0) :
    ∀ x ∈ facePiece 0 (L / 2) (L / 2), φ x = 0 :=
  face_continuation hloc hq hε hzero

-- The normal-derivative hypothesis of `eq_zero_of_cauchy_patch` cannot be dropped:
-- `V x = x₀` is harmonic and vanishes on the plane `{x₀ = 0}`, but is not zero.
example : ¬ ∀ V : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ V → (∀ x, Δ V x = 0) →
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, x 0 = 0 → V x = 0) →
    ∀ x : EuclideanSpace ℝ (Fin 3), V x = 0 := by
  intro h
  have hV : ContDiff ℝ ∞ (aff 0 (ek 0)) := contDiff_aff 0 (ek 0)
  have hΔ : ∀ x, Δ (aff 0 (ek 0)) x = 0 := fun x => by
    have := laplacian_aff_mul 0 (ek 0) (g := fun _ => (1 : ℝ)) contDiff_const x
    simp only [mul_one] at this
    rw [show (fun y => aff 0 (ek 0) y) = aff 0 (ek 0) from rfl] at this
    rw [this]
    simp [pd]
  have e : ∀ x : EuclideanSpace ℝ (Fin 3), aff 0 (ek 0) x = x 0 := fun x => by
    simpa using aff_ek 0 0 x
  have hx := h _ hV hΔ (fun x _ hx => by rw [e]; exact hx) (EuclideanSpace.single 0 1)
  rw [e] at hx
  simp at hx
