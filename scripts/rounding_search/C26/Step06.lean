/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step06_0

/-! The step to level 6: every parent of level 5 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK06_t1 :
    ∀ P ∈ ((aliveB UB05).drop 4).take 8,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 4 8 4 (by norm_num)
    parK06_s4 parK06_s8

theorem parK06_t2 :
    ∀ P ∈ ((aliveB UB05).drop 0).take 12,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 0 12 4 (by norm_num)
    parK06_s0 parK06_t1

theorem parK06_t3 :
    ∀ P ∈ ((aliveB UB05).drop 12).take 8,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 12 8 4 (by norm_num)
    parK06_s12 parK06_s16

theorem parK06_t4 :
    ∀ P ∈ ((aliveB UB05).drop 20).take 8,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 20 8 4 (by norm_num)
    parK06_s20 parK06_s24

theorem parK06_t5 :
    ∀ P ∈ ((aliveB UB05).drop 12).take 16,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 12 16 8 (by norm_num)
    parK06_t3 parK06_t4

theorem parK06_t6 :
    ∀ P ∈ ((aliveB UB05).drop 0).take 28,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 0 28 12 (by norm_num)
    parK06_t2 parK06_t5

theorem parK06_t7 :
    ∀ P ∈ ((aliveB UB05).drop 28).take 8,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 28 8 4 (by norm_num)
    parK06_s28 parK06_s32

theorem parK06_t8 :
    ∀ P ∈ ((aliveB UB05).drop 36).take 8,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 36 8 4 (by norm_num)
    parK06_s36 parK06_s40

theorem parK06_t9 :
    ∀ P ∈ ((aliveB UB05).drop 28).take 16,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 28 16 8 (by norm_num)
    parK06_t7 parK06_t8

theorem parK06_t10 :
    ∀ P ∈ ((aliveB UB05).drop 44).take 8,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 44 8 4 (by norm_num)
    parK06_s44 parK06_s48

theorem parK06_t11 :
    ∀ P ∈ ((aliveB UB05).drop 52).take 7,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 52 7 4 (by norm_num)
    parK06_s52 parK06_s56

theorem parK06_t12 :
    ∀ P ∈ ((aliveB UB05).drop 44).take 15,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 44 15 8 (by norm_num)
    parK06_t10 parK06_t11

theorem parK06_t13 :
    ∀ P ∈ ((aliveB UB05).drop 28).take 31,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 28 31 16 (by norm_num)
    parK06_t9 parK06_t12

theorem parK06_t14 :
    ∀ P ∈ ((aliveB UB05).drop 0).take 59,
      ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 0 59 28 (by norm_num)
    parK06_t6 parK06_t13

theorem parK06 :
    ∀ P ∈ aliveB UB05, ParentGood (13 / 50 : ℚ) 5 (by norm_num) UB06 P :=
  forall_of_slice _ 59 (by decide +kernel) parK06_t14

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
