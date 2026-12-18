/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step06_0

/-! The step to level 6: every parent of level 5 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK06_t1 :
    ∀ P ∈ ((aliveB UB05).drop 5).take 8,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 5 8 4 (by norm_num)
    parK06_s5 parK06_s9

theorem parK06_t2 :
    ∀ P ∈ ((aliveB UB05).drop 0).take 13,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 0 13 5 (by norm_num)
    parK06_s0 parK06_t1

theorem parK06_t3 :
    ∀ P ∈ ((aliveB UB05).drop 17).take 8,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 17 8 4 (by norm_num)
    parK06_s17 parK06_s21

theorem parK06_t4 :
    ∀ P ∈ ((aliveB UB05).drop 13).take 12,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 13 12 4 (by norm_num)
    parK06_s13 parK06_t3

theorem parK06_t5 :
    ∀ P ∈ ((aliveB UB05).drop 0).take 25,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 0 25 13 (by norm_num)
    parK06_t2 parK06_t4

theorem parK06_t6 :
    ∀ P ∈ ((aliveB UB05).drop 29).take 8,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 29 8 4 (by norm_num)
    parK06_s29 parK06_s33

theorem parK06_t7 :
    ∀ P ∈ ((aliveB UB05).drop 25).take 12,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 25 12 4 (by norm_num)
    parK06_s25 parK06_t6

theorem parK06_t8 :
    ∀ P ∈ ((aliveB UB05).drop 37).take 8,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 37 8 4 (by norm_num)
    parK06_s37 parK06_s41

theorem parK06_t9 :
    ∀ P ∈ ((aliveB UB05).drop 45).take 8,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 45 8 4 (by norm_num)
    parK06_s45 parK06_s49

theorem parK06_t10 :
    ∀ P ∈ ((aliveB UB05).drop 37).take 16,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 37 16 8 (by norm_num)
    parK06_t8 parK06_t9

theorem parK06_t11 :
    ∀ P ∈ ((aliveB UB05).drop 25).take 28,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 25 28 12 (by norm_num)
    parK06_t7 parK06_t10

theorem parK06_t12 :
    ∀ P ∈ ((aliveB UB05).drop 0).take 53,
      ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_slice_split _ 0 53 25 (by norm_num)
    parK06_t5 parK06_t11

theorem parK06 :
    ∀ P ∈ aliveB UB05, ParentGood (18 / 100 : ℚ) 5 (by norm_num) UB06 P :=
  forall_of_slice _ 53 (by decide +kernel) parK06_t12

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
