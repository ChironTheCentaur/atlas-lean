/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D

set_option autoImplicit false

open MeasureTheory Real
open scoped ENNReal FourierTransform ComplexConjugate InnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Dual3D`: the statements, re-applied, and their axioms. -/

example {τ : ℝ} (F : HabFrame) {b : ℝ} (hb : 0 ≤ b) (u : 𝓢(R3, ℂ)) :
    habXdot τ F b u ≤ habX τ F b u :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.habXdot_le_habX F hb u

example (θ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (w : 𝓢(R3, ℂ)),
      habX τ F (1 / 2) (HabermanLocalizedSmall3D.schwartzMul θ w) ≤
        ENNReal.ofReal C * habX τ F (1 / 2) w :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.habX_schwartzMul_le θ

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (f w : 𝓢(R3, ℂ)) :
    ‖∫ x, conj (f x) * w x‖ₑ ≤
      habXHat τ F (-(1 / 2)) ⇑(𝓕 f : 𝓢(R3, ℂ)) ^ (1 / 2 : ℝ) *
        habX τ F (1 / 2) w ^ (1 / 2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.enorm_integral_conj_mul_le hτ F f w

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.habXdot_le_habX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.habXdot_le_habX

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.habX_schwartzMul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.habX_schwartzMul_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.enorm_integral_conj_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D.enorm_integral_conj_mul_le
