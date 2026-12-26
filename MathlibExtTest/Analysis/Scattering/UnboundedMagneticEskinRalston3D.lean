/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

open MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

/-! Statement freeze and axiom audit for MS6-K (Eskin–Ralston in Haberman's form). -/

/-- **Eskin–Ralston**, general frame, restated. -/
example {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp (-Complex.I * cauchyPhase ζ0 g x) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) =
      ∫ x, g x * Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) :=
  integral_mul_exp_neg_I_cauchyPhase hζ hr hi hg hgc

/-- In Haberman's frame `ζ₀ = U(e₁ + i e₂)`, `k = c U e₃`. -/
example (U : Rot) (c : ℝ) {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x) *
        Complex.exp (Complex.I * ∑ j, ((c • rotU U (bv 2)) j : ℂ) * (x j : ℂ)) =
      ∫ x, g x * Complex.exp (Complex.I * ∑ j, ((c • rotU U (bv 2)) j : ℂ) * (x j : ℂ)) :=
  integral_mul_exp_neg_I_cauchyPhase_rot U c hg hgc

/-- The phase solves `ζ₀·∇φ = g` (KU's `dbar_cauchyPhase`): the lemma is about the right `φ`. -/
example {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (x : R3) :
    ∑ j, ζ0 j * pd j (cauchyPhase ζ0 g) x = g x :=
  dbar_cauchyPhase hζ hg hgc x

example (U : Rot) : IsUnitCR (rotFrameZ U) := isUnitCR_rotFrameZ U

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D.integral_mul_exp_neg_I_cauchyPhase_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_exp_neg_I_cauchyPhase_rot

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D.integral_mul_exp_neg_I_cauchyPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_exp_neg_I_cauchyPhase
