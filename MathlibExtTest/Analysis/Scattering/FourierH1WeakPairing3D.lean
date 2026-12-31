/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D`
-/

open MeasureTheory Metric Real MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D
  MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The bridge feeds `freezing_assembly` (4d1a): its `hK` from Fourier bounds on `K`. -/
example {L s Lc κ : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hLc : 0 ≤ Lc) (hκ : 0 ≤ κ)
    {c : E3 → ℝ} (hc : ContDiff ℝ 1 c) (b : E3)
    (hdc : ∀ x ∈ ball (0 : E3) L, ‖fderiv ℝ c (b + s • x)‖ ≤ Lc) {K : (E3 → ℝ) → E3 → ℝ}
    (hK0 : ∀ u : E3 → ℝ, MemLp u 2 → √(∫ x, K u x ^ 2) ≤ κ * √(∫ x, u x ^ 2))
    (hKF : ∀ u : E3 → ℝ, MemLp u 2 → FourierH1Le (K u) (κ * √(∫ x, u x ^ 2) / (2 * π)))
    {u : E3 → ℝ} (hu : MemLp u 2) :
    H1Ball L (Lc * s * L * (κ * √(∫ x, u x ^ 2))) (Lc * s * (L + 1) * (κ * √(∫ x, u x ^ 2)))
      (fun x => (c (b + s • x) - c b) * K u x) :=
  freezing_assembly hL hs hLc hκ hc b hdc (hK_of_fourier hκ hK0 hKF) hu

/-- The headline applies to a nonzero function: the bump `bump0`, `= 1` at the origin. -/
example : ∃ f : E3 → ℝ, f 0 = 1 ∧ ∃ B, 0 ≤ B ∧ ∀ L A : ℝ,
    √(∫ x in ball (0 : E3) L, f x ^ 2) ≤ A → H1Ball L A (2 * π * B) f := by
  obtain ⟨f, h1, B, hB0, hf, hI, hB⟩ := exists_fourierH1Le_ne_zero
  exact ⟨f, h1, B, hB0, fun L A hA => h1Ball_of_fourier hf hB0 hA hI hB⟩

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.norm_inner_lineDeriv_le_of_fourier'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_inner_lineDeriv_le_of_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.inner_lineDeriv_toL2C'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_lineDeriv_toL2C

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.abs_integral_le_of_smooth'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_integral_le_of_smooth

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.abs_integral_le_of_C1'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_integral_le_of_C1

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.h1Ball_of_weak'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1Ball_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.h1Ball_of_fourier'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1Ball_of_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.h1Ball_of_fourier_weighted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h1Ball_of_fourier_weighted

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.weakH1Le_of_fourierH1Le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weakH1Le_of_fourierH1Le

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.hK_of_weak'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hK_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.hK_of_fourier'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hK_of_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.fourierH1Le_of_smooth'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierH1Le_of_smooth

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.exists_fourierH1Le_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fourierH1Le_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.abs_integral_le_of_C1_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D.abs_integral_le_of_C1_of_smooth
