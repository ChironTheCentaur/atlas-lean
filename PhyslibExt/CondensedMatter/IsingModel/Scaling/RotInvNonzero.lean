/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvJoin
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedMoment

/-!
# Rotation Invariance of the 3D Ising Limit Moments is not Vacuous

`momentRotInv_ising3_holds` concerns tests with separated supports. If the limit moments vanished on
all such tests it would hold trivially. `momentRotInv_ising3_nonzero` rules this out at order two:
two explicit continuous tests satisfy every premise of `MomentRotInv`, for every orthogonal matrix,
and both sides of the identity are positive.

Which scales this covers. Rotation invariance holds along every sequence of scales with convergent
moments. The positive two-point moment is proved for sequences infinitely many of whose scales are
spread, `2 χ_n ≤ χ_{4n}` (`momentRotInv_ising3_nonzero_of_spread`); `spreadScales` is one, and
`momentRotInv_ising3_nonzero` states the result for it with no hypotheses. For a sequence of scales
that are eventually not spread, positivity on separated tests is **not proved here**. It is order
two only.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.TwoSep

open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.AngularInduction
open Filter

/-- A test supported in the box of radius `6` has its rotation supported in the box of radius
`18`. -/
lemma supportedIn_rot {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) {f : (Fin 3 → ℝ) → ℝ}
    (hf : SupportedIn 6 f) : SupportedIn 18 fun z => f (O.transpose.mulVec z) := by
  intro z hz i
  have hw := hf _ hz
  set w := O.transpose.mulVec z with hwdef
  have hzw : z i = ∑ j, O i j * w j := by
    have h := congrFun (hO.mulVec_mulVec_transpose z) i
    rw [← hwdef] at h
    exact h.symm
  rw [hzw]
  calc |∑ j, O i j * w j| ≤ ∑ j, |O i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (6 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        nlinarith [hO.abs_le_one i j, hw j, abs_nonneg (O i j), abs_nonneg (w j)]
    _ = 18 := by norm_num

/-- **Rotation invariance of the 3D Ising limit moments, with a nonzero instance.** The moments are
rotation invariant at every order, and there are two continuous tests, box-supported and with
supports at positive distance, whose limit two-point moment is positive and equals that of the
rotated tests for every orthogonal matrix. The scales are any moment scales infinitely many of which
are spread. -/
theorem momentRotInv_ising3_nonzero_of_spread [MomentScales 3]
    (hs : ∃ᶠ n in atTop, SpreadScale 3 (isingSubseq two_lt_three n)) :
    (∀ k, MomentRotInv two_lt_three k) ∧
    ∃ t : Fin 2 → (Fin 3 → ℝ) → ℝ, (∀ i, Continuous (t i)) ∧
      (∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') ∧
      (∀ i, SupportedIn 6 (t i)) ∧
      0 < isingMoment two_lt_three 2 (fun _ => 6) t ∧
      ∀ O : Matrix (Fin 3) (Fin 3) ℝ, IsOrth O →
        (∀ i, SupportedIn 18 fun z => t i (O.transpose.mulVec z)) ∧
        isingMoment two_lt_three 2 (fun _ => 18) (fun i z => t i (O.transpose.mulVec z)) =
          isingMoment two_lt_three 2 (fun _ => 6) t := by
  have hc : ∀ i, Continuous (![innerTest 3, annulusTest 3] i) :=
    Fin.forall_fin_two.mpr ⟨continuous_innerTest, continuous_annulusTest⟩
  have hsep : ∃ δ > 0, ∀ i i' : Fin 2, i ≠ i' → ∀ y y',
      ![innerTest 3, annulusTest 3] i y ≠ 0 → ![innerTest 3, annulusTest 3] i' y' ≠ 0 →
        δ ≤ dist y y' := by
    refine ⟨1 / 4, by norm_num, Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
    · exact fun h => absurd rfl h
    · exact fun _ y y' hy hy' => dist_of_innerTest_annulusTest hy hy'
    · exact fun _ y y' hy hy' => dist_comm y' y ▸ dist_of_innerTest_annulusTest hy' hy
    · exact fun h => absurd rfl h
  have hsupp : ∀ i, SupportedIn 6 (![innerTest 3, annulusTest 3] i) := by
    refine Fin.forall_fin_two.mpr ⟨fun y hy i => ?_, fun y hy i => ?_⟩
    · exact (norm_le_pi_norm y i).trans (by linarith [norm_lt_of_innerTest_ne hy])
    · exact (norm_le_pi_norm y i).trans (norm_mem_of_annulusTest_ne hy).2.le
  refine ⟨momentRotInv_ising3_holds, ![innerTest 3, annulusTest 3], hc, hsep, hsupp, ?_,
    fun O hO => ⟨fun i => supportedIn_rot hO (hsupp i), ?_⟩⟩
  · exact isingMoment_separated_pos two_lt_three hs (A := fun _ => 6) (by norm_num) (by norm_num)
  · exact momentRotInv_ising3_holds 2 O hO (fun _ => 6) (fun _ => 18) (fun _ => by norm_num)
      (fun _ => by norm_num) _ hc hsep (fun i => by exact_mod_cast hsupp i)
      (fun i => by exact_mod_cast supportedIn_rot hO (hsupp i))

/-- **Rotation invariance with a nonzero instance, along the chosen scales `spreadScales`.** No
hypotheses. -/
theorem momentRotInv_ising3_nonzero :
    letI : MomentScales 3 := spreadScales two_lt_three
    (∀ k, MomentRotInv two_lt_three k) ∧
    ∃ t : Fin 2 → (Fin 3 → ℝ) → ℝ, (∀ i, Continuous (t i)) ∧
      (∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') ∧
      (∀ i, SupportedIn 6 (t i)) ∧
      0 < isingMoment two_lt_three 2 (fun _ => 6) t ∧
      ∀ O : Matrix (Fin 3) (Fin 3) ℝ, IsOrth O →
        (∀ i, SupportedIn 18 fun z => t i (O.transpose.mulVec z)) ∧
        isingMoment two_lt_three 2 (fun _ => 18) (fun i z => t i (O.transpose.mulVec z)) =
          isingMoment two_lt_three 2 (fun _ => 6) t :=
  letI : MomentScales 3 := spreadScales two_lt_three
  momentRotInv_ising3_nonzero_of_spread
    (Frequently.of_forall fun n => spreadScale_spreadScales two_lt_three n)

end StatMech.Ising.Scaling.Law.TwoSep
