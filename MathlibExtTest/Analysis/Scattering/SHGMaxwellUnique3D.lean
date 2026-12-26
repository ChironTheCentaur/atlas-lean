/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SHGMaxwellUnique3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SHGMaxwellUnique3D`

Axiom guards for the first half of rung R2 of the SHG line, `rfl` twins of the named
properties `SUniq` and `SExistSize`, and twins restating the statements R3 and R5 consume.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.nonneg_of_w2PNormLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonneg_of_w2PNormLe

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.isSmallSolS_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSmallSolS_mono

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.norm_sub_le_of_w2P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_w2P

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sSharpSize_of_uniq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sSharpSize_of_uniq

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sUniq_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sUniq_mono

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sExistSize_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sExistSize_mono

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sSharpSize_of_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sSharpSize_of_exists

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.sDataClose_all_of_uniq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sDataClose_all_of_uniq

/--
info: 'MathlibExt.Analysis.Scattering.SHGMaxwellStability3D.existsUnique_of_uniq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_of_uniq

/-! ### Frozen definitions -/

example (a M k r₁ : ℝ) : SUniq a M k r₁ =
    ∀ ρ₀ r₀ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ →
        ∀ u₁ u₂ u₁' u₂' : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ →
          IsSmallSolS χ χo k r₀ v u₁' u₂' → EqOn u₁ u₁' cubeQc ∧ EqOn u₂ u₂' cubeQc := rfl

example (a M k r₁ C : ℝ) : SExistSize a M k r₁ C =
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r₁ →
      ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∃ u₁ u₂ : VF, IsSmallSolS χ χo k (C * ρ ^ 2) v u₁ u₂ ∧
          W2PNormLe (fun x => u₁ x - v x) (C * ρ ^ 3) := rfl

/-! ### Frozen statements -/

example {a M k : ℝ} (hU : ∃ r, 0 < r ∧ SUniq a M k r)
    (hE : ∃ r C, 0 < r ∧ 0 ≤ C ∧ SExistSize a M k r C) :
    ∃ r₂ C₃ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ 0 ≤ C₃ ∧ SSharpSize a M k r₂ C₃ :=
  sSharpSize_of_exists hU hE

example {a M k r₁ : ℝ} (hU : SUniq a M k r₁) :
    ∀ ρ₀ r₀ δ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χo χ' χo' : Tens, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
      SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
      ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ → ∀ u₁ u₂ u₁' u₂' : VF,
        IsSmallSolS χ χo k r₀ v u₁ u₂ → IsSmallSolS χ' χo' k r₀ v u₁' u₂' →
          tanCurlSq (fun x => u₂ x - u₂' x) ≤ δ ^ 2 :=
  sDataClose_all_of_uniq hU
