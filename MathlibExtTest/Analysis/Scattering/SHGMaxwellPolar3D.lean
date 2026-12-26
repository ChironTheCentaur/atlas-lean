/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SHGMaxwellPolar3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SHGMaxwellPolar3D`

Axiom guards for Lemma G_S, Lemma E_S and Lemma P_S (rung R3 of the SHG line), `rfl` twins of the
named input `SSharpSize` and of `JS`, and twins restating the statements R5 consumes.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.greenS_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenS_data

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.norm_greenS_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenS_data_le

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.norm_greenS_data_le_of_maxData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenS_data_le_of_maxData

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.norm_tAct_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tAct_le

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.tAct_sq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tAct_sq_sub

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.tAct_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tAct_comm

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.tAct_polar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tAct_polar

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.tAct_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tAct_smul

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.dotC_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotC_smul_left

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.abs_le_of_sClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_le_of_sClass

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.continuousOn_tAct_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_tAct_dot

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.integrableOn_tAct_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_tAct_dot

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.lemmaES' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaES

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.lemmaPS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPS

/-! ### Frozen definitions -/

example (a M k r₁ C₃ : ℝ) : SSharpSize a M k r₁ C₃ =
    ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u₁ u₂ : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ → ∀ x ∈ cubeQ,
          ‖u₁ x - v x‖ ≤ C₃ * ρ ^ 3 := rfl

example (χ : Tens) (E E' v₀ : VF) :
    JS χ E E' v₀ = ∫ x in cubeQ, dotC (tAct χ x (E x) (E' x)) (v₀ x) := rfl

/-! ### Frozen statements -/

example {χ χo χ' χo' : Tens} {k r₀ r₀' : ℝ} {v u₁ u₂ u₁' u₂' v₀ : VF}
    (h : IsSmallSolS χ χo k r₀ v u₁ u₂) (h' : IsSmallSolS χ' χo' k r₀' v u₁' u₂')
    (hv₀ : IsMaxData (2 * k) v₀) :
    ‖∫ x in cubeQ, dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ' x (u₁' x) (u₁' x)) (v₀ x)‖ ≤
      √(tanCurlSq (fun x => u₂ x - u₂' x)) * √(tanSqV v₀) :=
  norm_greenS_data_le_of_maxData h h' hv₀

example {χ : Tens} {x : R3} (hs : ∀ i j l, χ i j l x = χ i l j x) (a b : Fin 3 → ℂ) :
    tAct χ x (a + b) (a + b) - tAct χ x (a - b) (a - b) = (4 : ℂ) • tAct χ x a b :=
  tAct_polar hs a b

example {a M k r₁ C₃ : ℝ} (ha : 0 < a) (hr₁ : r₁ ≤ 1) (hC₃ : 0 ≤ C₃)
    (hS : SSharpSize a M k r₁ C₃) :
    ∃ E₂ : ℝ, 0 ≤ E₂ ∧ ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u₁ u₂ : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ →
          ∀ (v₀ : VF) (S₀ : ℝ), (∀ x ∈ cubeQ, ‖v₀ x‖ ≤ S₀) →
            ‖∫ x in cubeQ, dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ x (v x) (v x)) (v₀ x)‖ ≤
              E₂ * ρ ^ 4 * S₀ :=
  lemmaES ha hr₁ hC₃ hS

example {a M k r₁ C₃ : ℝ} (ha : 0 < a) (hr₁ : r₁ ≤ 1) (hC₃ : 0 ≤ C₃)
    (hS : SSharpSize a M k r₁ C₃) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ρ₀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
      ∀ χ χo χ' χo' : Tens, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
      ∀ δ : ℝ, 0 < δ → SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
      ∀ ε : ℝ, 0 < ε → ε ^ 4 = δ →
      ∀ E₁ E₂ v₀ : VF, IsMaxData k E₁ → IsMaxData k E₂ → IsMaxData (2 * k) v₀ →
      ∀ m B : ℝ, C4LeV E₁ m → C4LeV E₂ m → C4LeV v₀ B →
      2 * ε * m ≤ ρ₀ → 2 * ε * m ≤ r₁ →
      ‖JS χ E₁ E₂ v₀ - JS χ' E₁ E₂ v₀‖ ≤ ε ^ 2 * E * (1 + (2 * m) ^ 4) * B :=
  lemmaPS ha hr₁ hC₃ hS
