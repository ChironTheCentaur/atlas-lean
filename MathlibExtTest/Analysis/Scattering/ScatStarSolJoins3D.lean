/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatStarSolJoins3D

/-!
# Tests for `ScatStarSolJoins3D` (NormalFreeze split; `N` bounded on `L2F`)
-/

open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
open MathlibExt.Analysis.Scattering.ScatStarSolBound3D
open MathlibExt.Analysis.Scattering.ScatStarSolJoins3D

/-! ## The split, used -/

example {ι : Type*} (x N n nown nfr : ι → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hs : ∀ j, n j ≤ nown j + nfr j) (ho : NormalFreezeOwn 2 x N nown) (hf : EFrame 3 5 x N nfr) :
    NormalFreezeAll 5 5 x N n := by
  have := normalFreezeAll_of_split (by norm_num) (by norm_num) hx hs ho hf
  norm_num at this ⊢; exact this

/-! ## The inclusion on one box: it holds with `c = 1`, and the cover hypothesis is not free -/

/-- One box, identity cut-off, absolute values as norms. -/
noncomputable def oneBox : BoxNorms Unit ℝ ℝ where
  cut _ := id
  cutW _ := id
  h1 _ v := |v|
  hm1 _ w := |w|
  h1_nonneg _ _ := abs_nonneg _
  hm1_nonneg _ _ := abs_nonneg _

example (v : ℝ) :
    ENNReal.ofReal |v| ≤ ENNReal.ofReal (1 / Real.sqrt 1) * oneBox.h1Box v :=
  norm_le_h1Box oneBox (fun v => |v|) (fun _ v => |v|) one_pos
    (fun v => by simp [tsum_fintype]) (fun _ _ => le_rfl) v

/-- Control: a cut-off that kills everything (`l2 = 0`) violates the cover hypothesis, so
`norm_le_h1Box` cannot be fed a cover that misses part of the region. -/
example : ¬ ∀ v : ℝ, ENNReal.ofReal 1 * ENNReal.ofReal |v| ^ 2 ≤
    ∑' _ : Unit, ENNReal.ofReal ((fun (_ : Unit) (_ : ℝ) => (0 : ℝ)) () v) ^ 2 := by
  intro h
  have := h 1
  simp [tsum_fintype] at this

/-! ## Axioms -/

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolJoins3D.normalFreezeAll_of_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalFreezeAll_of_split

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolJoins3D.norm_le_h1Box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_h1Box

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarSolJoins3D.norm_le_of_normalUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_of_normalUpperBound
