/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchRelCalc3D

/-!
# The launch density's determinant as a relative comparison (K2B-4c, step 3, part g)

`launchDens = (s*² |d₀d₁d₂| |det e′(ψ y)|)⁻¹` with `|det e′(ψ y)| = |det ∂_yψ|⁻¹`, so it carries
`|det ∂_yψ|` itself (review of #1793, 02:54Z). In box units the true Jacobian matrix is
compared entrywise with the shear model (determinant `1`, `LaunchDensCompare3D.det_modelMat`).
This module is the algebraic half: `det` of entry pairs, and its inverse.

* `det3`, `det3_eq`: the `3 × 3` cofactor expansion, `= Matrix.det`.
* `rel_det3`: if all nine entries are `Rel` pairs with common `G, η, η′, L`, the determinants are
  a `Rel` pair against `6G³` with `3η`, `η₃′ = 2ηL + η′ + 2ηL + (2ηL + 2η′)`, `3L`.
* `Rel.toCmp`: a `Rel` pair is an absolute `Cmp` pair with `ηG, η′G, G, LG`.

The inverse then follows by `Cmp.inv` with floor `1 − ηG`-type data supplied by the consumer
(the frozen determinant is `1`). The entry bounds (values AND derivatives in `Δ`) are the analytic
half, from the box-unit second-derivative comparison.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

namespace MathlibExt.Analysis.Scattering.LaunchDensRel3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Cofactor expansion of a `3 × 3` determinant. -/
def det3 (M : Fin 3 → Fin 3 → ℝ) : ℝ :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

theorem det3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : M.det = det3 M := by
  rw [Matrix.det_fin_three]; rfl

/-- A `Rel` pair is an absolute `Cmp` pair. -/
theorem Rel.toCmp {f g : X → ℝ} {f' g' : X →L[ℝ] ℝ} {p : X} {G η η' L : ℝ}
    (h : Rel f g f' g' p G η η' L) :
    Cmp f g f' g' p (η * G) (η' * G) G (L * G) :=
  ⟨h.hfd, h.hgd, h.hfg, h.hfg', h.hg, h.hg'⟩

/-- **The determinant of entry pairs.** -/
theorem rel_det3 {A B : Fin 3 → Fin 3 → X → ℝ} {A' B' : Fin 3 → Fin 3 → X →L[ℝ] ℝ} {p : X}
    {G η η' L : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hL : 0 ≤ L)
    (hR : ∀ i j, Rel (A i j) (B i j) (A' i j) (B' i j) p G η η' L) :
    ∃ D₁ D₀ : X →L[ℝ] ℝ,
      Rel (fun y => det3 fun i j => A i j y) (fun y => det3 fun i j => B i j y) D₁ D₀ p
        (6 * (G * G * G)) (η + η + η)
        ((η + η) * L + η' + η * (L + L) + (η * L + η' + η * L + η')) (L + L + L) := by
  have G0 := (hR 0 0).G_nonneg
  set η₃' := (η + η) * L + η' + η * (L + L) + (η * L + η' + η * L + η')
  have e1 : 0 ≤ η + η + η := by linarith
  have e2 : 0 ≤ η₃' := by positivity
  have e3 : 0 ≤ L + L + L := by linarith
  -- one signed triple product
  have tri : ∀ (c : ℝ), |c| = 1 → ∀ i j k l m n, ∃ D₁ D₀ : X →L[ℝ] ℝ,
      Rel (fun y => c * (A i j y * A k l y * A m n y))
        (fun y => c * (B i j y * B k l y * B m n y)) D₁ D₀ p
        (G * G * G) (η + η + η) η₃' (L + L + L) := fun c hc i j k l m n => by
    have r := (((hR i j).mul (hR k l)).mul (hR m n)).const_mul c
    rw [hc, one_mul] at r
    exact ⟨_, _, r⟩
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hm : |(-1 : ℝ)| = 1 := by simp
  obtain ⟨_, _, r1⟩ := tri 1 h1 0 0 1 1 2 2
  obtain ⟨_, _, r2⟩ := tri (-1) hm 0 0 1 2 2 1
  obtain ⟨_, _, r3⟩ := tri (-1) hm 0 1 1 0 2 2
  obtain ⟨_, _, r4⟩ := tri 1 h1 0 1 1 2 2 0
  obtain ⟨_, _, r5⟩ := tri 1 h1 0 2 1 0 2 1
  obtain ⟨_, _, r6⟩ := tri (-1) hm 0 2 1 1 2 0
  have r := (((((r1.add r2).add r3).add r4).add r5).add r6).mono (G₁ := 6 * (G * G * G))
    (le_of_eq (by ring)) le_rfl le_rfl le_rfl e1 e2 e3
  have e : ∀ M : Fin 3 → Fin 3 → X → ℝ, (fun y => det3 fun i j => M i j y) = fun y =>
      1 * (M 0 0 y * M 1 1 y * M 2 2 y) + -1 * (M 0 0 y * M 1 2 y * M 2 1 y) +
        -1 * (M 0 1 y * M 1 0 y * M 2 2 y) + 1 * (M 0 1 y * M 1 2 y * M 2 0 y) +
        1 * (M 0 2 y * M 1 0 y * M 2 1 y) + -1 * (M 0 2 y * M 1 1 y * M 2 0 y) := fun M => by
    funext y; unfold det3; ring
  rw [e A, e B]
  exact ⟨_, _, r⟩

end MathlibExt.Analysis.Scattering.LaunchDensRel3D
