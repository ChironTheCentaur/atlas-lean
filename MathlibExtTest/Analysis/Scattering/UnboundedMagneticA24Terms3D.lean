/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real LineDeriv
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)
open UnboundedMagneticCGO3D HabermanCGOEquation3D HabermanCGOSobolev3D UnboundedMagneticBilin3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Terms3D`: the statements, re-applied, and their axioms. -/

example (τ : ℝ) (F : HabFrame) (m : Fin 3) :
    habZeta τ F m = (τ : ℂ) * conj (dbarC F m) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.habZeta_eq τ F m

example (U : Rot) (m : Fin 3) :
    conj (dbarC (rotHabFrame U) m) = rotFrameZ U m :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.conj_dbarC_rotHabFrame U m

example {χ u : R3 → ℂ} {R : ℝ} (hχ1 : ∀ x ∈ ball (0 : R3) R, χ x = 1)
    {x : R3} (hx : x ∈ ball (0 : R3) R) (j : Fin 3) :
    BoundedMagneticCalderonStatement3D.pd j (fun y => χ y * u y) x =
      BoundedMagneticCalderonStatement3D.pd j u x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.pd_mul_eq_of_one hχ1 hx j

example {χ ψ : 𝓢(R3, ℂ)} (hχc : HasCompactSupport (χ : R3 → ℂ))
    (hψc : HasCompactSupport (ψ : R3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) {R : ℝ}
    (hχ1 : ∀ x ∈ ball (0 : R3) R, χ x = 1) (τ : ℝ) {T : ℝ} (hT : 0 < T) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) {x : R3} (hx : x ∈ ball (0 : R3) R) :
    transDefect τ (rotHabFrame U) (habAlow ψ T P) (habAmp χ ψ (100 * T) U P r) x = 0 :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.transDefect_habAmp_eq_zero hχc hψc hψr hχ1 τ hT U hA r hx

example {χ ψ : 𝓢(R3, ℂ)} (hχc : HasCompactSupport (χ : R3 → ℂ))
    (hψc : HasCompactSupport (ψ : R3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) {R : ℝ}
    (hχ1 : ∀ x ∈ ball (0 : R3) R, χ x = 1) {θ : 𝓢(R3, ℂ)} (hθ : ∀ x, R ≤ ‖x‖ → θ x = 0)
    (τ : ℝ) {T : ℝ} (hT : 0 < T) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) (w : 𝓢(R3, ℂ)) :
    ∫ x, conj (transDefect τ (rotHabFrame U) (habAlow ψ T P) (habAmp χ ψ (100 * T) U P r) x) *
      HabermanLocalizedSmall3D.schwartzMul θ w x = 0 :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.integral_transDefect_habAmp_eq_zero hχc hψc hψr hχ1 hθ τ hT U hA r w

example {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ≤ (eLpNorm f ⊤ volume * eLpNorm f 2 volume) ^ (1 / 2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.eLpNorm_four_le_sqrt hf

example {τ : ℝ} (hτ : 0 < τ) (b : 𝓢(R3, ℂ)) (j : Fin 3) :
    eLpNorm (sGrad (schwartzConj b) j) 4 volume ≤
      ENNReal.ofReal (Real.sqrt τ) * ampNorm τ b :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.eLpNorm_sGrad_conj_le hτ b j

example {w w' : 𝓢(R3, ℂ)} {R' : ℝ} (hww : ∀ x ∈ ball (0 : R3) R', w' x = w x)
    (j : Fin 3) {x : R3} (hx : x ∈ ball (0 : R3) R') : sGrad w' j x = sGrad w j x :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.sGrad_eq_of_eqOn' hww j hx

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {P : MagPot}
    (hP : MagIntCoeff P) {R' : ℝ} (hA0 : ∀ j x, R' ≤ ‖x‖ → P.A j x = 0) {a b : 𝓢(R3, ℂ)}
    (hab : ∀ x ∈ ball (0 : R3) R', b x = a x) (w : 𝓢(R3, ℂ)) :
    ‖∫ x, srcA2I P w (schwartzConj a) x‖ₑ +
        ‖∫ x, ∑ j, 2 * Complex.I * (P.A j x : ℂ) * sGrad (schwartzConj a) j x * w x‖ₑ ≤
      ((ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) *
          (∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume ^ 2) +
        2 * ∑ j, eLpNorm (fun x => (P.A j x : ℂ)) 4 volume) *
        ampNorm τ b * habX τ F (1 / 2) w ^ (1 / 2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.enorm_A2_gradRest_le hτ F hP hA0 hab w

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.habZeta_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.habZeta_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.conj_dbarC_rotHabFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.conj_dbarC_rotHabFrame

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.pd_mul_eq_of_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.pd_mul_eq_of_one

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.transDefect_habAmp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.transDefect_habAmp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.integral_transDefect_habAmp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.integral_transDefect_habAmp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.eLpNorm_four_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.eLpNorm_four_le_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.eLpNorm_sGrad_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.eLpNorm_sGrad_conj_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.sGrad_eq_of_eqOn'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.sGrad_eq_of_eqOn'

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.enorm_A2_gradRest_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Terms3D.enorm_A2_gradRest_le
