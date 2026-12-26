/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real LineDeriv
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open HabermanCGOEquation3D UnboundedMagneticBilin3D UnboundedMagneticA2AmpNorms3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)
open UnboundedMagneticBilin3D HabermanCGOEquation3D UnboundedMagneticA2AmpNorms3D UnboundedMagneticJIdentity3D UnboundedMagneticExpand3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24SrcA3D`: the statements, re-applied, and their axioms. -/

example (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    {Alow : Fin 3 → E3 → ℝ} (hA : ∀ m, Integrable fun x => (Alow m x : ℂ)) {R' : ℝ}
    (hD : ∀ j (x : E3), R' ≤ ‖x‖ → P.A j x - Alow j x = 0) {a b w : 𝓢(E3, ℂ)}
    (hab : ∀ x ∈ ball (0 : E3) R', b x = a x)
    (htr : ∫ x, conj (transDefect τ F Alow a x) * w x = 0) :
    ‖srcA τ F P a w‖ₑ ≤ ‖∫ x, srcA2I P w (schwartzConj a) x‖ₑ +
      ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x‖ₑ +
      ‖srcQ (gradDatum P) a w‖ₑ + ‖∫ x, srcHighI τ F P Alow b w x‖ₑ +
      ‖∫ x, conj (lapS a x) * w x‖ₑ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D.enorm_srcA_le_parts τ F hP hA hD hab htr

example (θ : 𝓢(E3, ℂ)) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ {χ ψ ψ' : 𝓢(E3, ℂ)}, HasCompactSupport (χ : E3 → ℂ) →
      HasCompactSupport (ψ : E3 → ℂ) → (∀ x, conj (ψ x) = ψ x) → (∀ x, ‖ψ x‖ ≤ 1) →
      ∀ {Rθ R' : ℝ}, (∀ x, Rθ ≤ ‖x‖ → θ x = 0) → (∀ x ∈ ball (0 : E3) Rθ, χ x = 1) →
      (∀ x : E3, R' ≤ ‖x‖ → ψ x = 0) → (∀ x ∈ ball (0 : E3) R', ψ' x = 1) →
      ∀ {P : MagPot}, MagIntCoeff P → (∀ j (x : E3), R' ≤ ‖x‖ → P.A j x = 0) →
      ∀ {τ T : ℝ}, 1 ≤ τ → 0 < T → ∀ (U : Rot) (r : ℝ) (w : 𝓢(E3, ℂ)),
        ‖srcA τ (rotHabFrame U) P (habAmp χ ψ (100 * T) U P r)
            (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ ≤
          ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
              (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
            2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume) *
            ampNorm τ (fun x => ψ' x * habAmp χ ψ (100 * T) U P r x) *
            (ENNReal.ofReal Cθ * habX τ (rotHabFrame U) (1 / 2) w) ^ (1 / 2 : ℝ) +
          ‖srcQ (gradDatum P) (habAmp χ ψ (100 * T) U P r)
            (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ +
          ‖∫ x, srcHighI τ (rotHabFrame U) P (habAlow ψ T P)
            (HabermanLocalizedSmall3D.schwartzMul ψ' (habAmp χ ψ (100 * T) U P r))
            (HabermanLocalizedSmall3D.schwartzMul θ w) x‖ₑ +
          ‖∫ x, conj (lapS (habAmp χ ψ (100 * T) U P r) x) *
            HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D.enorm_srcA_habAmp_le θ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D.enorm_srcA_le_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D.enorm_srcA_le_parts

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D.enorm_srcA_habAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24SrcA3D.enorm_srcA_habAmp_le
