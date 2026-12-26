/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D

open MeasureTheory LineDeriv
open scoped SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D

/-! Statement freeze, non-vacuity and axiom audit for MS6c-2a step 1b. -/

/-- The conjugation moves `X^{1/2}` from `ζ` to `−ζ`. -/
example (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    habX τ F.neg (1 / 2) (schwartzConj u) = habX τ F (1 / 2) u :=
  habX_neg_schwartzConj τ F (1 / 2) u

/-- The reduction, as stated. -/
example {P₁ P₂ : MagPot} (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {τ : ℝ} {F : HabFrame}
    (CA : Fin 3 → ENNReal) (CQ : ENNReal)
    (hA : ∀ G ∈ ({F, F.neg} : Set HabFrame), ∀ (j : Fin 3) (u w : 𝓢(R3, ℂ)),
      ‖∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} u) x * conj (w x)‖ₑ ≤
        CA j * (habX τ G (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) w ^ (1 / 2 : ℝ)))
    (hQ : ∀ u v : 𝓢(R3, ℂ), ‖∫ x, stepZeroQIntegrand P₁ P₂ u v x‖ₑ ≤
      CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F.neg (1 / 2) v ^ (1 / 2 : ℝ))) :
    HabStepZeroSmall τ F P₁ P₂ ((2 * ∑ j, CA j + CQ) ^ 2) :=
  habStepZeroSmall_of_pieces hP₁ hP₂ CA CQ hA hQ

/-- The `q`-part is the Step 0 integrand's density part, `d₀ = ∑ⱼ (A₁ⱼ² − A₂ⱼ²) + g₀₁ − g₀₂`. -/
example (P₁ P₂ : MagPot) (u v : 𝓢(R3, ℂ)) (x : R3) :
    stepZeroQIntegrand P₁ P₂ u v x =
      ((∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2)) + (P₁.g0 x - P₂.g0 x)) * (u x * v x) -
        ∑ j, (P₁.g j x - P₂.g j x) * ((∂_{unitE j} u) x * v x + u x * (∂_{unitE j} v) x) := rfl

/-- Non-vacuity: equal potentials meet both hypotheses with zero constants. -/
example {P : MagPot} (hP : MagIntCoeff P) (τ : ℝ) (F : HabFrame) :
    HabStepZeroSmall τ F P P ((2 * ∑ _j : Fin 3, (0 : ENNReal) + 0) ^ 2) :=
  habStepZeroSmall_of_pieces hP hP (fun _ => 0) 0 (fun _ _ _ _ _ => by simp)
    (fun _ _ => by simp [stepZeroQIntegrand, stepZeroD0])

/-- The `q` pairing is Lemma U2's `qPair` body verbatim. -/
example (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (v : 𝓢(R3, ℂ)) :
    u2Pair g0 g b v = (∫ x, g0 x * b x * conj (v x)) -
      ∑ j, ∫ x, g j x * pd j (fun y => b y * conj (v y)) x := rfl

/-- The U1/U2 form, as stated. -/
example {P₁ P₂ : MagPot} (hP₁ : MagIntCoeff P₁) (hP₂ : MagIntCoeff P₂) {τ : ℝ} {F : HabFrame}
    (CA : Fin 3 → ENNReal) (CQ : ENNReal)
    (hA : ∀ G ∈ ({F, F.neg} : Set HabFrame), ∀ (j : Fin 3) (u w : 𝓢(R3, ℂ)),
      ‖∫ x, ((P₁.A j x : ℂ) - P₂.A j x) * (∂_{unitE j} u) x * conj (w x)‖ₑ ≤
        CA j * (habX τ G (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) w ^ (1 / 2 : ℝ)))
    (hQ : ∀ u v : 𝓢(R3, ℂ),
      ‖u2Pair (stepZeroD0 P₁ P₂) (fun j x => P₁.g j x - P₂.g j x) u v‖ₑ ≤
        CQ * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))) :
    HabStepZeroSmall τ F P₁ P₂ ((2 * ∑ j, CA j + CQ) ^ 2) :=
  habStepZeroSmall_of_U1_U2 hP₁ hP₂ CA CQ hA hQ

/-- Non-vacuity of the U1/U2 form: equal potentials, zero constants. -/
example {P : MagPot} (hP : MagIntCoeff P) (τ : ℝ) (F : HabFrame) :
    HabStepZeroSmall τ F P P ((2 * ∑ _j : Fin 3, (0 : ENNReal) + 0) ^ 2) :=
  habStepZeroSmall_of_U1_U2 hP hP (fun _ => 0) 0 (fun _ _ _ _ _ => by simp)
    (fun _ _ => by simp [u2Pair, stepZeroD0])

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D.habStepZeroSmall_of_U1_U2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStepZeroSmall_of_U1_U2

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D.habStepZeroSmall_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStepZeroSmall_of_pieces

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D.habX_neg_schwartzConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habX_neg_schwartzConj
