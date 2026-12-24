/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuBlocks
public import Mathlib

/-!
# Tests for `Scaling.LawQiuBlocks`

Necessity controls (each backs a FALSE plant of the gate):
* a planar density reaching `|t/h| < 3` pushes the shifted test below the mirror (`2 - 2.5 < 0`);
* a shift by `4h` instead of `2h` pushes it past the slab top (`4 + 0.5 > 4`);
* `cos` and `sin` differ (`cos 0 = 1 ≠ 0 = sin 0`), so the real part is the cosine.

Non-vacuity: a concrete `QiuProfile` and `QiuNormal` for every coordinate mirror, whose shifted
real-part test is nonzero at `½ e_i`.

Axiom audit of thirteen declarations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawQiuBlocks

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Transfer

/-- Control: density support `|a| < 3` reaches below the mirror. -/
example : ∃ t : ℝ, |t| < 3 ∧ ¬ (0 < 2 + t) := ⟨-5 / 2, by norm_num [abs_of_neg], by norm_num⟩

/-- Control: a shift by `4h` leaves the slab `(0, 4)` (`h = 1`). -/
example : ∃ t : ℝ, |t| < 1 ∧ ¬ (4 + t < 4) := ⟨1 / 2, by norm_num [abs_of_pos], by norm_num⟩

/-- Control: cosine and sine differ. -/
example : Real.cos 0 ≠ Real.sin 0 := by simp

/-- A concrete profile: `h = 1/4`, `Y = 0`, tent density in the first planar slot, tent `f`. -/
noncomputable def exProfile (d : ℕ) : QiuProfile d where
  h := 1 / 4
  Y := fun _ => 0
  ρ := fun p => max 0 (1 / 2 - |p.1|)
  f := fun z => max 0 (1 - ‖z‖)
  A := 1
  Bρ := 1 / 2
  Bf := 1
  h_pos := by norm_num
  h_le := le_rfl
  one_le := le_rfl
  Y_cont := continuous_const
  ρ_cont := continuous_const.max (continuous_const.sub continuous_fst.abs)
  f_cont := continuous_const.max (continuous_const.sub continuous_norm)
  ρ_bdd := fun p => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [abs_nonneg p.1])
  f_bdd := fun z => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [norm_nonneg z])
  ρ_supp := fun p hp => by
    by_contra h
    push Not at h
    exact hp (max_eq_left (by linarith))
  f_supp := fun z hz k => by
    have h : ‖z‖ < 1 := by
      by_contra h; push Not at h; exact hz (max_eq_left (by linarith))
    have := (norm_le_pi_norm z k).trans_lt h
    rw [Real.norm_eq_abs] at this
    push_cast; linarith

/-- The unit normal `e_i` of a coordinate mirror. -/
noncomputable def exNormal {d : ℕ} (i : Fin d) : QiuNormal (ChartMirror.coord i) where
  e := Pi.single i 1
  L_e := by simp [ChartMirror.real, StatMech.Ising.Scaling.Transfer.coordReal]
  norm_e := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

/-- Non-vacuity: the shifted real-part block test is nonzero at `½ e_i`. -/
example {d : ℕ} (i : Fin d) :
    qiuShifted (exProfile d) (exNormal i) true (0, 0)
      ((2 * (exProfile d).h) • (exNormal i).e) ≠ 0 := by
  simp only [qiuShifted, ite_true, sub_self, qiuRe, qiuAmp, qiuPhase]
  simp [exProfile, ChartMirror.real, StatMech.Ising.Scaling.Transfer.coordReal]

/--
info: 'StatMech.Ising.Scaling.Transfer.ChartMirror.L_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.ChartMirror.L_smul

/--
info: 'StatMech.Ising.Scaling.Law.qiuRe_add_I_qiuIm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuRe_add_I_qiuIm

/--
info: 'StatMech.Ising.Scaling.Law.continuous_qiuAmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.continuous_qiuAmp

/--
info: 'StatMech.Ising.Scaling.Law.abs_qiuAmp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.abs_qiuAmp_le

/--
info: 'StatMech.Ising.Scaling.Law.abs_L_lt_of_qiuAmp_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.abs_L_lt_of_qiuAmp_ne

/--
info: 'StatMech.Ising.Scaling.Law.qiuSupp_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuSupp_slab

/--
info: 'StatMech.Ising.Scaling.Law.qiuSupp_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuSupp_box

/--
info: 'StatMech.Ising.Scaling.Law.continuous_qiuShifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.continuous_qiuShifted

/--
info: 'StatMech.Ising.Scaling.Law.abs_qiuShifted_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.abs_qiuShifted_le

/--
info: 'StatMech.Ising.Scaling.Law.qiuSuppBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuSuppBase

/--
info: 'StatMech.Ising.Scaling.Law.qiuBlockData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.qiuBlockData

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.eLpNorm_β_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.eLpNorm_β_le

/--
info: 'StatMech.Ising.Scaling.Law.hreal_of_sepBlockIdentity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.hreal_of_sepBlockIdentity

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawQiuBlocks
