/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SHGMaxwellContract3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SHGMaxwellContract3D`

Axiom guards for the second half of rung R2 of the SHG line (uniqueness of small solutions on
R1's frozen interface), `rfl` twins of the radius, and twins restating `exists_sUniq` and
`exists_sSharpSize`, with R1's four statements as hypotheses of their frozen names.
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGForward3D

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.gapG_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gapG_ne

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.Lsym_mul_Linv_CG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Lsym_mul_Linv_CG

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.Linv_mul_Lsym_CG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Linv_mul_Lsym_CG

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.linvG_RV_eq_coefK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linvG_RV_eq_coefK

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.tAct_eq_zero_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tAct_eq_zero_of_zero

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.phiS_coef_of_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phiS_coef_of_sol

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.norm_U1_le_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_U1_le_c

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.norm_U2_le_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_U2_le_c

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.eqOn_of_isSmallSolS_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_of_isSmallSolS_rep

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.cS_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cS_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.uniqRadS_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms uniqRadS_pos

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.small_of_le_uniqRadS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms small_of_le_uniqRadS

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_sUniq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_sUniq

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_sSharpSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sSharpSize

/-! ### Frozen definitions -/

example (k : ℝ) : cS k = 96 * (ckG (1 / 8) k + ckG (1 / 2) (2 * k)) := rfl

example (k M Cd cχ : ℝ) : uniqRadS k M Cd cχ =
    1 / (2 * (Cd + cχ + 1) * (cS k * (16 * CW * |M|) * cχ + 1)) := rfl

/-! ### Frozen statements -/

example (h1 : Fn2F1EqStmt) (h2 : Fn2F2EqStmt) (hN : NormPhiSSubLeStmt)
    (hEx : ExistsSFwdDataStmt) {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ SUniq a M k r₁ :=
  exists_sUniq h1 h2 hN hEx ha ha2 M hk hk8

example (h1 : Fn2F1EqStmt) (h2 : Fn2F2EqStmt) (hN : NormPhiSSubLeStmt)
    (hEx : ExistsSFwdDataStmt) {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk8 : ∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1)
    (hE : ∃ r C, 0 < r ∧ 0 ≤ C ∧ SExistSize a M k r C) :
    ∃ r₂ C₃ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ 0 ≤ C₃ ∧ SSharpSize a M k r₂ C₃ :=
  exists_sSharpSize h1 h2 hN hEx ha ha2 M hk hk8 hE

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_sUniq_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sUniq_uncond

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_sSharpSize_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sSharpSize_uncond
