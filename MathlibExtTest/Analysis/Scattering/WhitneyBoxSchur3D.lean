/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D`
-/

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D
open MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D

/-- The counting bound is uniform: the same constant for every `L ≥ 4/3` (`R ≥ 1`). -/
example {c : ℝ} (hc : 0 < c) : ∀ L : ℝ, 4 / 3 ≤ L → ∀ i : Idx,
    ∑' j : Idx, Real.exp (-c * dscB (baseOf L i) (baseOf L j)) ≤ countConst c :=
  fun _ hL i => (counting_bound hc hL i).2

/-- Control: at `c = 0` a row of the kernel is not summable. -/
example (L : ℝ) (i : Idx) :
    ¬ Summable (fun j : Idx => Real.exp (-0 * dscB (baseOf L i) (baseOf L j))) :=
  not_summable_counting_zero L i

/-- The discrete Schur test: kernel `1` on one point, `C = 1`. -/
example : Summable (fun _ : Unit => (2 : ℝ) ^ 2) ∧
    ∑' _ : Unit, (2 : ℝ) ^ 2 ≤ 1 ^ 2 * ∑' _ : Unit, (2 : ℝ) ^ 2 :=
  schur_sq (K := fun _ _ => (1 : ℝ)) (a := fun _ => 2) (b := fun _ => 2) one_pos
    (fun _ _ => zero_le_one) (fun _ => by norm_num)
    (fun _ => ⟨(hasSum_fintype _).summable, by simp⟩)
    (fun _ => ⟨(hasSum_fintype _).summable, by simp⟩)
    (hasSum_fintype _).summable (fun _ => (hasSum_fintype _).summable) (fun _ => by simp)

/--
info: 'MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D.whitney_box_schur'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms whitney_box_schur

/--
info: 'MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D.scatBoxPartition_explicit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scatBoxPartition_explicit

/--
info: 'MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D.not_summable_counting_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_summable_counting_zero
