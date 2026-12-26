/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D

open MeasureTheory
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D

/-! Statement freeze and axiom audit for the MS5a kill sub-test (signs of the conjugated operator). -/

/-- The conjugated operator `-2iζ·A + D·A + 2A·D + A² + q`, written out. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ)
    (Dχ : Fin 3 → R3 → ℂ) (x : R3) :
    magConjIntegrand τ F P f Df χ Dχ x =
      (∑ j, (Complex.I * (P.A j x : ℂ) * (f x * Dχ j x - Df j x * χ x) -
        2 * Complex.I * habZeta τ F j * (P.A j x : ℂ) * (f x * χ x) +
        (P.A j x : ℂ) ^ 2 * (f x * χ x) - P.g j x * (Df j x * χ x + f x * Dχ j x))) +
      P.g0 x * (f x * χ x) := rfl

example (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ)
    (Dχ : Fin 3 → R3 → ℂ) (x : R3) :
    magLeadIntegrand τ F f Df χ Dχ x =
      ∑ j, (Df j x + habZeta τ F j * f x) * (Dχ j x - habZeta τ F j * χ x) := rfl

/-- MS0's integrand of `e^{x·ζ} f` against `e^{-x·ζ} χ` is `lead + conj`. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) (f : R3 → ℂ) (Df : Fin 3 → R3 → ℂ) (χ : R3 → ℂ)
    (Dχ : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P (fun y => habCGOExp τ F y * f y)
        (fun j y => habCGOExp τ F y * (Df j y + habZeta τ F j * f y))
        (fun y => habCGOExp τ F.neg y * χ y)
        (fun j y => habCGOExp τ F.neg y * (Dχ j y - habZeta τ F j * χ y)) x =
      magLeadIntegrand τ F f Df χ Dχ x + magConjIntegrand τ F P f Df χ Dχ x :=
  magIntegrand_conj τ F P f Df χ Dχ x

example (τ : ℝ) (F : HabFrame) {χ : R3 → ℂ} (hχ : Differentiable ℝ χ) (j : Fin 3) (x : R3) :
    pd j (fun y => habCGOExp τ F.neg y * χ y) x =
      habCGOExp τ F.neg x * (pd j χ x - habZeta τ F j * χ x) :=
  pd_expNeg_mul τ F hχ j x

example (τ : ℝ) (F : HabFrame) {f : R3 → ℂ} (hf : Differentiable ℝ f) (j : Fin 3) (x : R3) :
    pd j (fun y => habCGOExp τ F y * f y) x =
      habCGOExp τ F x * (pd j f x + habZeta τ F j * f x) :=
  pd_exp_mul τ F hf j x

/-- The leading part is `-Δ_ζ`. -/
example (τ : ℝ) (F : HabFrame) (f : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : IsTest χ) :
    ∫ x, magLeadIntegrand τ F f (fun j => pd j f) χ (fun j => pd j χ) x =
      -∫ x, habDeltaZeta τ F f x * χ x :=
  integral_magLead τ F f hχ

/-- Non-vacuity: `e^{x·ζ} e^{-x·ζ} = 1`, so `w = e^{-x·ζ} χ` is a genuine smooth test. -/
example (τ : ℝ) (F : HabFrame) (x : R3) : habCGOExp τ F x * habCGOExp τ F.neg x = 1 :=
  habCGOExp_mul_neg τ F x

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D.magIntegrand_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magIntegrand_conj

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D.pd_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D.pd_expNeg_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_expNeg_mul

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D.integral_magLead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_magLead

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D.habCGOExp_mul_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGOExp_mul_neg
