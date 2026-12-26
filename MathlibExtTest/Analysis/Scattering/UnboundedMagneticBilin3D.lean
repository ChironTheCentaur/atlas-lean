/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

open MeasureTheory
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D

/-! Statement freeze and axiom audit for MS5a (the magnetic form on `Ẋ^{1/2}`). -/

/-- The integrand `b(u, v)`, written out. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) (u : R3 → ℂ) (Du : Fin 3 → R3 → ℂ) (v : R3 → ℂ)
    (Dv : Fin 3 → R3 → ℂ) (x : R3) :
    magBilinIntegrand τ F P u Du v Dv x =
      (∑ j, (Complex.I * (P.A j x : ℂ) * (u x * Dv j x) -
        Complex.I * (P.A j x : ℂ) * (Du j x * v x) +
        2 * Complex.I * conj (habZeta τ F j) * (P.A j x : ℂ) * (u x * v x) +
        (P.A j x : ℂ) ^ 2 * (u x * v x) - conj (P.g j x) * (u x * Dv j x) -
        conj (P.g j x) * (Du j x * v x))) +
      conj (P.g0 x) * (u x * v x) := rfl

/-- The conjugation bridge to the conjugated form. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ)
    (Dχ : Fin 3 → R3 → ℂ) (x : R3) :
    conj (magConjIntegrand τ F P f Df χ Dχ x) =
      magBilinIntegrand τ F P (fun y => conj (χ y)) (fun j y => conj (Dχ j y))
        (fun y => conj (f y)) (fun j y => conj (Df j y)) x :=
  conj_magConjIntegrand τ F P f Df χ Dχ x

/-- Lemma 6.2 for any localized bilinear form. -/
example (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (b : 𝓢(R3, ℂ) →ₗ[ℂ] 𝓢(R3, ℂ) →ₗ[ℂ] ℂ),
      (∀ u v, b u v = b (schwartzMul φ u) (schwartzMul φ v)) → ∀ ε : ℝ, 0 ≤ ε →
      (∀ u v, ‖b u v‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2) * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = b u v :=
  exists_habBilin_dot_of_local φ

/-- The per-frame input. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) (ε : ℝ≥0∞) :
    HabMagBilinSmall τ F P ε ↔ ∀ u v : 𝓢(R3, ℂ),
      ‖∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x‖ₑ ^ 2 ≤
        ε * habX τ F (1 / 2) u * habX τ F.neg (1 / 2) v := Iff.rfl

/-- **MS5a**: the extension to `Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ}`. -/
example {P : MagPot} (hP : MagIntCoeff P) {R : ℝ}
    (hA : ∀ j, ∀ x, R < ‖x‖ → P.A j x = 0) (hg0 : ∀ x, R < ‖x‖ → P.g0 x = 0)
    (hg : ∀ j, ∀ x, R < ‖x‖ → P.g j x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x :=
  exists_magBilin_dot hP hA hg0 hg

/-- Non-vacuity: the zero potential meets every hypothesis, with `ε = 0`. -/
example (τ : ℝ) (F : HabFrame) :
    MagIntCoeff ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩ ∧
      HabMagBilinSmall τ F ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩ (ENNReal.ofReal (0 ^ 2)) := by
  refine ⟨⟨fun j => by simp, fun j => by simp, integrable_zero _ _ _, fun j => integrable_zero _ _ _⟩,
    fun u v => ?_⟩
  simp [magBilinIntegrand]

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.exists_habBilin_dot_of_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habBilin_dot_of_local

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.conj_magConjIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_magConjIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.magBilin_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magBilin_local

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.exists_magBilin_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magBilin_dot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.integrable_magBilinIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_magBilinIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D.exists_schwartz_one_on_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_schwartz_one_on_ball
