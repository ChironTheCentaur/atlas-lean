/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step12_0

/-! The step to level 12: every parent of level 11 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK12_t1 :
    ∀ P ∈ ((aliveB UB11).drop 1).take 2,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 1 2 1 (by norm_num)
    parK12_s1 parK12_s2

theorem parK12_t2 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 3,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 3 1 (by norm_num)
    parK12_s0 parK12_t1

theorem parK12_t3 :
    ∀ P ∈ ((aliveB UB11).drop 4).take 2,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 4 2 1 (by norm_num)
    parK12_s4 parK12_s5

theorem parK12_t4 :
    ∀ P ∈ ((aliveB UB11).drop 3).take 3,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 3 3 1 (by norm_num)
    parK12_s3 parK12_t3

theorem parK12_t5 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 6,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 6 3 (by norm_num)
    parK12_t2 parK12_t4

theorem parK12_t6 :
    ∀ P ∈ ((aliveB UB11).drop 7).take 2,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 7 2 1 (by norm_num)
    parK12_s7 parK12_s8

theorem parK12_t7 :
    ∀ P ∈ ((aliveB UB11).drop 6).take 3,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 6 3 1 (by norm_num)
    parK12_s6 parK12_t6

theorem parK12_t8 :
    ∀ P ∈ ((aliveB UB11).drop 9).take 2,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 9 2 1 (by norm_num)
    parK12_s9 parK12_s10

theorem parK12_t9 :
    ∀ P ∈ ((aliveB UB11).drop 11).take 2,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 11 2 1 (by norm_num)
    parK12_s11 parK12_s12

theorem parK12_t10 :
    ∀ P ∈ ((aliveB UB11).drop 9).take 4,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 9 4 2 (by norm_num)
    parK12_t8 parK12_t9

theorem parK12_t11 :
    ∀ P ∈ ((aliveB UB11).drop 6).take 7,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 6 7 3 (by norm_num)
    parK12_t7 parK12_t10

theorem parK12_t12 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 13,
      ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 13 6 (by norm_num)
    parK12_t5 parK12_t11

theorem parK12 :
    ∀ P ∈ aliveB UB11, ParentGood (18 / 100 : ℚ) 11 (by norm_num) UB12 P :=
  forall_of_slice _ 13 (by decide +kernel) parK12_t12

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
