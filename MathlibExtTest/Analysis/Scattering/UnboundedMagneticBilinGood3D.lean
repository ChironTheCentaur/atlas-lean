/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D

/-! Statement freeze and axiom audit for UnboundedMagneticBilinGood3D. -/

/-- `tendsto_integral_lpLow`, as stated. -/
example {A : R3 → ℂ} (hA : Integrable A) (u v : 𝓢(R3, ℂ)) :
    Tendsto (fun K : ℕ => ∫ x, lpLow ((2 : ℝ) ^ K) A x * u x * conj (v x)) atTop
      (𝓝 (∫ x, A x * u x * conj (v x))) := by
  apply tendsto_integral_lpLow <;> assumption

/-- `habU1_full_tau`, as stated. -/
example {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      slobNorm s A ≠ ⊤ → ∀ u v : 𝓢(R3, ℂ),
      ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
        C * slobNorm s A *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  apply habU1_full_tau <;> assumption

/-- `magBilinIntegrand_eq`, as stated. -/
example (τ : ℝ) (F : HabFrame) (P : MagPot) (u : R3 → ℂ)
    (Du : Fin 3 → R3 → ℂ) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (x : R3) :
    magBilinIntegrand τ F P u Du v Dv x = stepZeroIntegrand (conjPot P) zeroPot u Du v Dv x +
      ∑ j, 2 * Complex.I * conj (habZeta τ F j) * ((P.A j x : ℂ) * (u x * v x)) := by
  apply magBilinIntegrand_eq <;> assumption

/-- `integral_magBilin_split`, as stated. -/
example (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    (u v : 𝓢(R3, ℂ)) :
    ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x =
      (∫ x, stepZeroIntegrand (conjPot P) zeroPot u (sGrad u) v (sGrad v) x) +
        ∑ j, 2 * Complex.I * conj (habZeta τ F j) * ∫ x, (P.A j x : ℂ) * (u x * v x) := by
  apply integral_magBilin_split <;> assumption

/-- `habMagBilinSmall_of_lemmas`, as stated. -/
example {a s t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ CA : ℝ≥0∞, CA ≠ ⊤ ∧ ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∃ CZ : ℝ≥0∞, CZ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ →
      ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P : MagPot}, MagIntCoeff P →
      (∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≠ ⊤) →
      slobNorm t (stepZeroD0 (conjPot P) zeroPot) ≠ ⊤ →
      (∀ j, slobNorm t (fun x => conj (P.g j x)) ≠ ⊤) → ∀ F : HabFrame,
      HabMagBilinSmall τ F P
        ((2 * ∑ j, CA * slobNorm s (fun x => (P.A j x : ℂ)) +
          (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) *
            (slobNorm t (stepZeroD0 (conjPot P) zeroPot) +
              ∑ j, slobNorm t (fun x => conj (P.g j x))) +
          ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (fun x => conj (P.g j x)) F) +
          CZ * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) ^ 2) := by
  apply habMagBilinSmall_of_lemmas <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D.tendsto_integral_lpLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_lpLow

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D.habU1_full_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habU1_full_tau

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D.magBilinIntegrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magBilinIntegrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D.integral_magBilin_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_magBilin_split

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D.habMagBilinSmall_of_lemmas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habMagBilinSmall_of_lemmas

