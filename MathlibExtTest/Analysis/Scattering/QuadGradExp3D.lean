/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuadGradDesign3D

/-!
# Tests for rung R5 (exponentials, exact identity, design): axiom guards, statements, checks
-/

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open Set Real Complex

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.isEntireHarmonic_gE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isEntireHarmonic_gE

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.trilinC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trilinC_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.integral_kerZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kerZ

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.lemmaPC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPC

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.isNull_z0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isNull_z0

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.design_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms design_bound

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.design_std' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms design_std

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.Zt_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Zt_sum

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.isNull_Zt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isNull_Zt

/--
info: 'MathlibExt.Analysis.Scattering.QuadGradForward3D.exists_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_frame


/-- The exact identity, restated. -/
example {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    trilinC P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x :=
  trilinC_eq hP ζ₀ ζ₁ ζ₂

/-- The design, restated. -/
example {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ)
    {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a) (c : ℂ) {μ : ℝ}
    (hμ : ∀ k, ‖bil S (Zt e ρ k 1) (Zt e ρ k 2) + c‖ ≤ μ) :
    ‖c‖ ≤ μ ∧ ∀ i j, ‖S i j‖ ≤ 72 * μ / ρ :=
  design_std he hρ hs c hμ

/-- A concrete null vector gives a harmonic exponential: `e^{x₀ + i x₁}`. -/
example : IsEntireHarmonic (gE 1 ![1, I, 0]) :=
  isEntireHarmonic_gE 1 (by simp [IsNull, Fin.sum_univ_three])

/-- A non-null vector is rejected by `IsNull` (so the check can fail). -/
example : ¬ IsNull ![1, 0, 0] := by simp [IsNull, Fin.sum_univ_three]

/-- The standard frame is a frame, and the design applies to it (non-vacuity). -/
example : IsFrame (fun a i => if a = i then 1 else 0) := by
  intro a b; fin_cases a <;> fin_cases b <;> simp

/-- The design detects a nonzero `S`: if `S = E₀₀` (frame = standard) then some `m_k ≠ 0`. -/
example : ∃ k, bil (fun i j => if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
    (Zt (fun a i => if a = i then 1 else 0) 1 k 1)
      (Zt (fun a i => if a = i then 1 else 0) 1 k 2) ≠ 0 := by
  by_contra h
  push Not at h
  have hf : IsFrame (fun a i => if a = i then (1 : ℝ) else 0) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  have := (design_std hf one_pos (S := fun i j => if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
    (fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]) 0
    (μ := 0) (fun k => by simp [h k])).2 0 0
  norm_num at this
