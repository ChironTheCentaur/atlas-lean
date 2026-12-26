/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SHGForward3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SHGForward3D`

Axiom guards for rung R1 (forward problem), and `rfl` twins freezing the interface that rungs R2
and R3 build against: the four statements `NormPhiSSubLeStmt`, `Fn2F1EqStmt`, `Fn2F2EqStmt`,
`ExistsSFwdDataStmt`, and the maps `U1`, `U2`, `F1`, `F2`, `PhiS`, `ckG`, `cPhiS`.
-/

open Set Real
open scoped ComplexConjugate BigOperators
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGForward3D

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.ckG_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ckG_half

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.eighth_le_abs_sqn_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eighth_le_abs_sqn_sub

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.norm_LinvG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_LinvG_le

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.norm_PhiS_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_PhiS_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.fn2_F1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fn2_F1_eq

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.fn2_F2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fn2_F2_eq

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_sFwdData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_sFwdData

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_fixedPoint_PhiS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fixedPoint_PhiS

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_isSmallSolS_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolS_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_isSmallSolS_wiener' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolS_wiener

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.isPEC_LinvG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPEC_LinvG

/--
info: 'MathlibExt.Analysis.Scattering.SHGForward3D.exists_sExistSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_sExistSize

/-! ### Frozen interface -/

example : NormPhiSSubLeStmt =
  ∀ (d : SFwdData) {Λ cχ s : ℝ}, (∀ i j l, ‖d.a i j l‖ ≤ Λ) → (∀ i j l, ‖d.ao i j l‖ ≤ Λ) →
    ‖d.chi‖ ≤ cχ → ∀ p q : VC × VC,
    ‖U1 d p.1‖ ≤ s → ‖U2 d p.2‖ ≤ s → ‖U1 d q.1‖ ≤ s → ‖U2 d q.2‖ ≤ s →
      ‖PhiS d p - PhiS d q‖ ≤ cPhiS d * Λ * cχ * s * ‖p - q‖ := rfl

example : Fn2F1EqStmt =
  ∀ {aK : ℝ} {χ χo : Tens} {v : VF} {d : SFwdData}, SRep aK χ χo v d → ∀ (a₁ a₂ : VC) (i : Fin 3),
    ∀ z ∈ boxB, fn2 (F1 d a₁ a₂ i) z =
      (2 : ℂ) * tAct χo z (fun j => conj (v z j + wfunK a₁ z j)) (wfunK a₂ z) i := rfl

example : Fn2F2EqStmt =
  ∀ {aK : ℝ} {χ χo : Tens} {v : VF} {d : SFwdData}, SRep aK χ χo v d → ∀ (a₁ : VC) (i : Fin 3),
    ∀ z ∈ boxB, fn2 (F2 d a₁ i) z = tAct χ z (v z + wfunK a₁ z) (v z + wfunK a₁ z) i := rfl

example : ExistsSFwdDataStmt =
  ∀ {a M : ℝ}, 0 < a → a < π / 2 → ∀ {χ χo : Tens}, SClass a M χ → SClass a M χo →
    ∀ {k : ℝ}, 0 < k → (∃ m : ℤ, 8 * k ^ 2 = 2 * m + 1) → ∀ {v : VF}, ContDiff ℝ 4 v →
    ∃ d : SFwdData, d.k = k ∧ SRep a χ χo v d ∧ ‖d.chi‖ ≤ chiSizeK a ∧ ‖d.V‖ ≤ dataSizeK a v ∧
      (∀ i j l, ‖d.a i j l‖ ≤ 16 * CW * |M|) ∧ (∀ i j l, ‖d.ao i j l‖ ≤ 16 * CW * |M|) := rfl

example : ckG = fun g k => 4 / g + 3 / k ^ 2 := rfl

example (d : SFwdData) : cPhiS d = 96 * (ckG (1 / 8) d.k + ckG (1 / 2) (2 * d.k)) := rfl

example (d : SFwdData) (a₁ : VC) :
    U1 d a₁ = WithLp.toLp 1 fun j => d.V j + cvw2 d.chi (a₁ j) := rfl

example (d : SFwdData) (a₂ : VC) : U2 d a₂ = WithLp.toLp 1 fun j => cvw2 d.chi (a₂ j) := rfl

example (d : SFwdData) (a₁ a₂ : VC) :
    F1 d a₁ a₂ = WithLp.toLp 1 fun i => (2 : ℂ) • ∑ j, ∑ l,
      cvw2 (d.ao i j l) (cvw2 (conjL (U1 d a₁ j)) (U2 d a₂ l)) := rfl

example (d : SFwdData) (a₁ : VC) :
    F2 d a₁ = WithLp.toLp 1 fun i => ∑ j, ∑ l, cvw2 (d.a i j l) (cvw2 (U1 d a₁ j) (U1 d a₁ l)) :=
  rfl

example (d : SFwdData) (p : VC × VC) :
    PhiS d p = (LinvG (G1 d) (RV (F1 d p.1 p.2)), LinvG (G2 d) (RV (F2 d p.1))) := rfl

example (d : SFwdData) : (G1 d).g = 1 / 8 ∧ (G2 d).k = 2 * d.k ∧ (G2 d).g = 1 / 2 :=
  ⟨rfl, rfl, rfl⟩

example : NormPhiSSubLeStmt := norm_PhiS_sub_le
example : Fn2F1EqStmt := fn2_F1_eq
example : Fn2F2EqStmt := fn2_F2_eq
example : ExistsSFwdDataStmt := exists_sFwdData
