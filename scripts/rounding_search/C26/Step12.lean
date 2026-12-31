/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_9
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_10
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_11
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_12
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_13
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_14
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_15
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_16
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_17
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step12_18

/-! The step to level 12: every parent of level 11 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK12_t1 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 2 1 (by norm_num)
    parK12_s0 parK12_s1

theorem parK12_t2 :
    ∀ P ∈ ((aliveB UB11).drop 2).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 2 2 1 (by norm_num)
    parK12_s2 parK12_s3

theorem parK12_t3 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 4 2 (by norm_num)
    parK12_t1 parK12_t2

theorem parK12_t4 :
    ∀ P ∈ ((aliveB UB11).drop 4).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 4 2 1 (by norm_num)
    parK12_s4 parK12_s5

theorem parK12_t5 :
    ∀ P ∈ ((aliveB UB11).drop 7).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 7 2 1 (by norm_num)
    parK12_s7 parK12_s8

theorem parK12_t6 :
    ∀ P ∈ ((aliveB UB11).drop 6).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 6 3 1 (by norm_num)
    parK12_s6 parK12_t5

theorem parK12_t7 :
    ∀ P ∈ ((aliveB UB11).drop 4).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 4 5 2 (by norm_num)
    parK12_t4 parK12_t6

theorem parK12_t8 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 9 4 (by norm_num)
    parK12_t3 parK12_t7

theorem parK12_t9 :
    ∀ P ∈ ((aliveB UB11).drop 9).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 9 2 1 (by norm_num)
    parK12_s9 parK12_s10

theorem parK12_t10 :
    ∀ P ∈ ((aliveB UB11).drop 11).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 11 2 1 (by norm_num)
    parK12_s11 parK12_s12

theorem parK12_t11 :
    ∀ P ∈ ((aliveB UB11).drop 9).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 9 4 2 (by norm_num)
    parK12_t9 parK12_t10

theorem parK12_t12 :
    ∀ P ∈ ((aliveB UB11).drop 13).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 13 2 1 (by norm_num)
    parK12_s13 parK12_s14

theorem parK12_t13 :
    ∀ P ∈ ((aliveB UB11).drop 16).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 16 2 1 (by norm_num)
    parK12_s16 parK12_s17

theorem parK12_t14 :
    ∀ P ∈ ((aliveB UB11).drop 15).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 15 3 1 (by norm_num)
    parK12_s15 parK12_t13

theorem parK12_t15 :
    ∀ P ∈ ((aliveB UB11).drop 13).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 13 5 2 (by norm_num)
    parK12_t12 parK12_t14

theorem parK12_t16 :
    ∀ P ∈ ((aliveB UB11).drop 9).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 9 9 4 (by norm_num)
    parK12_t11 parK12_t15

theorem parK12_t17 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 18 9 (by norm_num)
    parK12_t8 parK12_t16

theorem parK12_t18 :
    ∀ P ∈ ((aliveB UB11).drop 18).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 18 2 1 (by norm_num)
    parK12_s18 parK12_s19

theorem parK12_t19 :
    ∀ P ∈ ((aliveB UB11).drop 20).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 20 2 1 (by norm_num)
    parK12_s20 parK12_s21

theorem parK12_t20 :
    ∀ P ∈ ((aliveB UB11).drop 18).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 18 4 2 (by norm_num)
    parK12_t18 parK12_t19

theorem parK12_t21 :
    ∀ P ∈ ((aliveB UB11).drop 22).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 22 2 1 (by norm_num)
    parK12_s22 parK12_s23

theorem parK12_t22 :
    ∀ P ∈ ((aliveB UB11).drop 25).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 25 2 1 (by norm_num)
    parK12_s25 parK12_s26

theorem parK12_t23 :
    ∀ P ∈ ((aliveB UB11).drop 24).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 24 3 1 (by norm_num)
    parK12_s24 parK12_t22

theorem parK12_t24 :
    ∀ P ∈ ((aliveB UB11).drop 22).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 22 5 2 (by norm_num)
    parK12_t21 parK12_t23

theorem parK12_t25 :
    ∀ P ∈ ((aliveB UB11).drop 18).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 18 9 4 (by norm_num)
    parK12_t20 parK12_t24

theorem parK12_t26 :
    ∀ P ∈ ((aliveB UB11).drop 27).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 27 2 1 (by norm_num)
    parK12_s27 parK12_s28

theorem parK12_t27 :
    ∀ P ∈ ((aliveB UB11).drop 29).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 29 2 1 (by norm_num)
    parK12_s29 parK12_s30

theorem parK12_t28 :
    ∀ P ∈ ((aliveB UB11).drop 27).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 27 4 2 (by norm_num)
    parK12_t26 parK12_t27

theorem parK12_t29 :
    ∀ P ∈ ((aliveB UB11).drop 31).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 31 2 1 (by norm_num)
    parK12_s31 parK12_s32

theorem parK12_t30 :
    ∀ P ∈ ((aliveB UB11).drop 34).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 34 2 1 (by norm_num)
    parK12_s34 parK12_s35

theorem parK12_t31 :
    ∀ P ∈ ((aliveB UB11).drop 33).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 33 3 1 (by norm_num)
    parK12_s33 parK12_t30

theorem parK12_t32 :
    ∀ P ∈ ((aliveB UB11).drop 31).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 31 5 2 (by norm_num)
    parK12_t29 parK12_t31

theorem parK12_t33 :
    ∀ P ∈ ((aliveB UB11).drop 27).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 27 9 4 (by norm_num)
    parK12_t28 parK12_t32

theorem parK12_t34 :
    ∀ P ∈ ((aliveB UB11).drop 18).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 18 18 9 (by norm_num)
    parK12_t25 parK12_t33

theorem parK12_t35 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 36,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 36 18 (by norm_num)
    parK12_t17 parK12_t34

theorem parK12_t36 :
    ∀ P ∈ ((aliveB UB11).drop 36).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 36 2 1 (by norm_num)
    parK12_s36 parK12_s37

theorem parK12_t37 :
    ∀ P ∈ ((aliveB UB11).drop 38).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 38 2 1 (by norm_num)
    parK12_s38 parK12_s39

theorem parK12_t38 :
    ∀ P ∈ ((aliveB UB11).drop 36).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 36 4 2 (by norm_num)
    parK12_t36 parK12_t37

theorem parK12_t39 :
    ∀ P ∈ ((aliveB UB11).drop 40).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 40 2 1 (by norm_num)
    parK12_s40 parK12_s41

theorem parK12_t40 :
    ∀ P ∈ ((aliveB UB11).drop 43).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 43 2 1 (by norm_num)
    parK12_s43 parK12_s44

theorem parK12_t41 :
    ∀ P ∈ ((aliveB UB11).drop 42).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 42 3 1 (by norm_num)
    parK12_s42 parK12_t40

theorem parK12_t42 :
    ∀ P ∈ ((aliveB UB11).drop 40).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 40 5 2 (by norm_num)
    parK12_t39 parK12_t41

theorem parK12_t43 :
    ∀ P ∈ ((aliveB UB11).drop 36).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 36 9 4 (by norm_num)
    parK12_t38 parK12_t42

theorem parK12_t44 :
    ∀ P ∈ ((aliveB UB11).drop 45).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 45 2 1 (by norm_num)
    parK12_s45 parK12_s46

theorem parK12_t45 :
    ∀ P ∈ ((aliveB UB11).drop 47).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 47 2 1 (by norm_num)
    parK12_s47 parK12_s48

theorem parK12_t46 :
    ∀ P ∈ ((aliveB UB11).drop 45).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 45 4 2 (by norm_num)
    parK12_t44 parK12_t45

theorem parK12_t47 :
    ∀ P ∈ ((aliveB UB11).drop 49).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 49 2 1 (by norm_num)
    parK12_s49 parK12_s50

theorem parK12_t48 :
    ∀ P ∈ ((aliveB UB11).drop 52).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 52 2 1 (by norm_num)
    parK12_s52 parK12_s53

theorem parK12_t49 :
    ∀ P ∈ ((aliveB UB11).drop 51).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 51 3 1 (by norm_num)
    parK12_s51 parK12_t48

theorem parK12_t50 :
    ∀ P ∈ ((aliveB UB11).drop 49).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 49 5 2 (by norm_num)
    parK12_t47 parK12_t49

theorem parK12_t51 :
    ∀ P ∈ ((aliveB UB11).drop 45).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 45 9 4 (by norm_num)
    parK12_t46 parK12_t50

theorem parK12_t52 :
    ∀ P ∈ ((aliveB UB11).drop 36).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 36 18 9 (by norm_num)
    parK12_t43 parK12_t51

theorem parK12_t53 :
    ∀ P ∈ ((aliveB UB11).drop 54).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 54 2 1 (by norm_num)
    parK12_s54 parK12_s55

theorem parK12_t54 :
    ∀ P ∈ ((aliveB UB11).drop 56).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 56 2 1 (by norm_num)
    parK12_s56 parK12_s57

theorem parK12_t55 :
    ∀ P ∈ ((aliveB UB11).drop 54).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 54 4 2 (by norm_num)
    parK12_t53 parK12_t54

theorem parK12_t56 :
    ∀ P ∈ ((aliveB UB11).drop 58).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 58 2 1 (by norm_num)
    parK12_s58 parK12_s59

theorem parK12_t57 :
    ∀ P ∈ ((aliveB UB11).drop 61).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 61 2 1 (by norm_num)
    parK12_s61 parK12_s62

theorem parK12_t58 :
    ∀ P ∈ ((aliveB UB11).drop 60).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 60 3 1 (by norm_num)
    parK12_s60 parK12_t57

theorem parK12_t59 :
    ∀ P ∈ ((aliveB UB11).drop 58).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 58 5 2 (by norm_num)
    parK12_t56 parK12_t58

theorem parK12_t60 :
    ∀ P ∈ ((aliveB UB11).drop 54).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 54 9 4 (by norm_num)
    parK12_t55 parK12_t59

theorem parK12_t61 :
    ∀ P ∈ ((aliveB UB11).drop 63).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 63 2 1 (by norm_num)
    parK12_s63 parK12_s64

theorem parK12_t62 :
    ∀ P ∈ ((aliveB UB11).drop 65).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 65 2 1 (by norm_num)
    parK12_s65 parK12_s66

theorem parK12_t63 :
    ∀ P ∈ ((aliveB UB11).drop 63).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 63 4 2 (by norm_num)
    parK12_t61 parK12_t62

theorem parK12_t64 :
    ∀ P ∈ ((aliveB UB11).drop 67).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 67 2 1 (by norm_num)
    parK12_s67 parK12_s68

theorem parK12_t65 :
    ∀ P ∈ ((aliveB UB11).drop 70).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 70 2 1 (by norm_num)
    parK12_s70 parK12_s71

theorem parK12_t66 :
    ∀ P ∈ ((aliveB UB11).drop 69).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 69 3 1 (by norm_num)
    parK12_s69 parK12_t65

theorem parK12_t67 :
    ∀ P ∈ ((aliveB UB11).drop 67).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 67 5 2 (by norm_num)
    parK12_t64 parK12_t66

theorem parK12_t68 :
    ∀ P ∈ ((aliveB UB11).drop 63).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 63 9 4 (by norm_num)
    parK12_t63 parK12_t67

theorem parK12_t69 :
    ∀ P ∈ ((aliveB UB11).drop 54).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 54 18 9 (by norm_num)
    parK12_t60 parK12_t68

theorem parK12_t70 :
    ∀ P ∈ ((aliveB UB11).drop 36).take 36,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 36 36 18 (by norm_num)
    parK12_t52 parK12_t69

theorem parK12_t71 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 72,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 72 36 (by norm_num)
    parK12_t35 parK12_t70

theorem parK12_t72 :
    ∀ P ∈ ((aliveB UB11).drop 72).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 72 2 1 (by norm_num)
    parK12_s72 parK12_s73

theorem parK12_t73 :
    ∀ P ∈ ((aliveB UB11).drop 74).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 74 2 1 (by norm_num)
    parK12_s74 parK12_s75

theorem parK12_t74 :
    ∀ P ∈ ((aliveB UB11).drop 72).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 72 4 2 (by norm_num)
    parK12_t72 parK12_t73

theorem parK12_t75 :
    ∀ P ∈ ((aliveB UB11).drop 76).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 76 2 1 (by norm_num)
    parK12_s76 parK12_s77

theorem parK12_t76 :
    ∀ P ∈ ((aliveB UB11).drop 79).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 79 2 1 (by norm_num)
    parK12_s79 parK12_s80

theorem parK12_t77 :
    ∀ P ∈ ((aliveB UB11).drop 78).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 78 3 1 (by norm_num)
    parK12_s78 parK12_t76

theorem parK12_t78 :
    ∀ P ∈ ((aliveB UB11).drop 76).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 76 5 2 (by norm_num)
    parK12_t75 parK12_t77

theorem parK12_t79 :
    ∀ P ∈ ((aliveB UB11).drop 72).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 72 9 4 (by norm_num)
    parK12_t74 parK12_t78

theorem parK12_t80 :
    ∀ P ∈ ((aliveB UB11).drop 81).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 81 2 1 (by norm_num)
    parK12_s81 parK12_s82

theorem parK12_t81 :
    ∀ P ∈ ((aliveB UB11).drop 83).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 83 2 1 (by norm_num)
    parK12_s83 parK12_s84

theorem parK12_t82 :
    ∀ P ∈ ((aliveB UB11).drop 81).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 81 4 2 (by norm_num)
    parK12_t80 parK12_t81

theorem parK12_t83 :
    ∀ P ∈ ((aliveB UB11).drop 85).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 85 2 1 (by norm_num)
    parK12_s85 parK12_s86

theorem parK12_t84 :
    ∀ P ∈ ((aliveB UB11).drop 88).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 88 2 1 (by norm_num)
    parK12_s88 parK12_s89

theorem parK12_t85 :
    ∀ P ∈ ((aliveB UB11).drop 87).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 87 3 1 (by norm_num)
    parK12_s87 parK12_t84

theorem parK12_t86 :
    ∀ P ∈ ((aliveB UB11).drop 85).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 85 5 2 (by norm_num)
    parK12_t83 parK12_t85

theorem parK12_t87 :
    ∀ P ∈ ((aliveB UB11).drop 81).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 81 9 4 (by norm_num)
    parK12_t82 parK12_t86

theorem parK12_t88 :
    ∀ P ∈ ((aliveB UB11).drop 72).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 72 18 9 (by norm_num)
    parK12_t79 parK12_t87

theorem parK12_t89 :
    ∀ P ∈ ((aliveB UB11).drop 90).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 90 2 1 (by norm_num)
    parK12_s90 parK12_s91

theorem parK12_t90 :
    ∀ P ∈ ((aliveB UB11).drop 92).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 92 2 1 (by norm_num)
    parK12_s92 parK12_s93

theorem parK12_t91 :
    ∀ P ∈ ((aliveB UB11).drop 90).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 90 4 2 (by norm_num)
    parK12_t89 parK12_t90

theorem parK12_t92 :
    ∀ P ∈ ((aliveB UB11).drop 94).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 94 2 1 (by norm_num)
    parK12_s94 parK12_s95

theorem parK12_t93 :
    ∀ P ∈ ((aliveB UB11).drop 97).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 97 2 1 (by norm_num)
    parK12_s97 parK12_s98

theorem parK12_t94 :
    ∀ P ∈ ((aliveB UB11).drop 96).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 96 3 1 (by norm_num)
    parK12_s96 parK12_t93

theorem parK12_t95 :
    ∀ P ∈ ((aliveB UB11).drop 94).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 94 5 2 (by norm_num)
    parK12_t92 parK12_t94

theorem parK12_t96 :
    ∀ P ∈ ((aliveB UB11).drop 90).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 90 9 4 (by norm_num)
    parK12_t91 parK12_t95

theorem parK12_t97 :
    ∀ P ∈ ((aliveB UB11).drop 99).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 99 2 1 (by norm_num)
    parK12_s99 parK12_s100

theorem parK12_t98 :
    ∀ P ∈ ((aliveB UB11).drop 101).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 101 2 1 (by norm_num)
    parK12_s101 parK12_s102

theorem parK12_t99 :
    ∀ P ∈ ((aliveB UB11).drop 99).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 99 4 2 (by norm_num)
    parK12_t97 parK12_t98

theorem parK12_t100 :
    ∀ P ∈ ((aliveB UB11).drop 103).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 103 2 1 (by norm_num)
    parK12_s103 parK12_s104

theorem parK12_t101 :
    ∀ P ∈ ((aliveB UB11).drop 106).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 106 2 1 (by norm_num)
    parK12_s106 parK12_s107

theorem parK12_t102 :
    ∀ P ∈ ((aliveB UB11).drop 105).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 105 3 1 (by norm_num)
    parK12_s105 parK12_t101

theorem parK12_t103 :
    ∀ P ∈ ((aliveB UB11).drop 103).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 103 5 2 (by norm_num)
    parK12_t100 parK12_t102

theorem parK12_t104 :
    ∀ P ∈ ((aliveB UB11).drop 99).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 99 9 4 (by norm_num)
    parK12_t99 parK12_t103

theorem parK12_t105 :
    ∀ P ∈ ((aliveB UB11).drop 90).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 90 18 9 (by norm_num)
    parK12_t96 parK12_t104

theorem parK12_t106 :
    ∀ P ∈ ((aliveB UB11).drop 72).take 36,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 72 36 18 (by norm_num)
    parK12_t88 parK12_t105

theorem parK12_t107 :
    ∀ P ∈ ((aliveB UB11).drop 108).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 108 2 1 (by norm_num)
    parK12_s108 parK12_s109

theorem parK12_t108 :
    ∀ P ∈ ((aliveB UB11).drop 110).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 110 2 1 (by norm_num)
    parK12_s110 parK12_s111

theorem parK12_t109 :
    ∀ P ∈ ((aliveB UB11).drop 108).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 108 4 2 (by norm_num)
    parK12_t107 parK12_t108

theorem parK12_t110 :
    ∀ P ∈ ((aliveB UB11).drop 112).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 112 2 1 (by norm_num)
    parK12_s112 parK12_s113

theorem parK12_t111 :
    ∀ P ∈ ((aliveB UB11).drop 115).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 115 2 1 (by norm_num)
    parK12_s115 parK12_s116

theorem parK12_t112 :
    ∀ P ∈ ((aliveB UB11).drop 114).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 114 3 1 (by norm_num)
    parK12_s114 parK12_t111

theorem parK12_t113 :
    ∀ P ∈ ((aliveB UB11).drop 112).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 112 5 2 (by norm_num)
    parK12_t110 parK12_t112

theorem parK12_t114 :
    ∀ P ∈ ((aliveB UB11).drop 108).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 108 9 4 (by norm_num)
    parK12_t109 parK12_t113

theorem parK12_t115 :
    ∀ P ∈ ((aliveB UB11).drop 117).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 117 2 1 (by norm_num)
    parK12_s117 parK12_s118

theorem parK12_t116 :
    ∀ P ∈ ((aliveB UB11).drop 119).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 119 2 1 (by norm_num)
    parK12_s119 parK12_s120

theorem parK12_t117 :
    ∀ P ∈ ((aliveB UB11).drop 117).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 117 4 2 (by norm_num)
    parK12_t115 parK12_t116

theorem parK12_t118 :
    ∀ P ∈ ((aliveB UB11).drop 121).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 121 2 1 (by norm_num)
    parK12_s121 parK12_s122

theorem parK12_t119 :
    ∀ P ∈ ((aliveB UB11).drop 124).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 124 2 1 (by norm_num)
    parK12_s124 parK12_s125

theorem parK12_t120 :
    ∀ P ∈ ((aliveB UB11).drop 123).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 123 3 1 (by norm_num)
    parK12_s123 parK12_t119

theorem parK12_t121 :
    ∀ P ∈ ((aliveB UB11).drop 121).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 121 5 2 (by norm_num)
    parK12_t118 parK12_t120

theorem parK12_t122 :
    ∀ P ∈ ((aliveB UB11).drop 117).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 117 9 4 (by norm_num)
    parK12_t117 parK12_t121

theorem parK12_t123 :
    ∀ P ∈ ((aliveB UB11).drop 108).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 108 18 9 (by norm_num)
    parK12_t114 parK12_t122

theorem parK12_t124 :
    ∀ P ∈ ((aliveB UB11).drop 126).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 126 2 1 (by norm_num)
    parK12_s126 parK12_s127

theorem parK12_t125 :
    ∀ P ∈ ((aliveB UB11).drop 128).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 128 2 1 (by norm_num)
    parK12_s128 parK12_s129

theorem parK12_t126 :
    ∀ P ∈ ((aliveB UB11).drop 126).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 126 4 2 (by norm_num)
    parK12_t124 parK12_t125

theorem parK12_t127 :
    ∀ P ∈ ((aliveB UB11).drop 130).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 130 2 1 (by norm_num)
    parK12_s130 parK12_s131

theorem parK12_t128 :
    ∀ P ∈ ((aliveB UB11).drop 133).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 133 2 1 (by norm_num)
    parK12_s133 parK12_s134

theorem parK12_t129 :
    ∀ P ∈ ((aliveB UB11).drop 132).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 132 3 1 (by norm_num)
    parK12_s132 parK12_t128

theorem parK12_t130 :
    ∀ P ∈ ((aliveB UB11).drop 130).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 130 5 2 (by norm_num)
    parK12_t127 parK12_t129

theorem parK12_t131 :
    ∀ P ∈ ((aliveB UB11).drop 126).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 126 9 4 (by norm_num)
    parK12_t126 parK12_t130

theorem parK12_t132 :
    ∀ P ∈ ((aliveB UB11).drop 135).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 135 2 1 (by norm_num)
    parK12_s135 parK12_s136

theorem parK12_t133 :
    ∀ P ∈ ((aliveB UB11).drop 137).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 137 2 1 (by norm_num)
    parK12_s137 parK12_s138

theorem parK12_t134 :
    ∀ P ∈ ((aliveB UB11).drop 135).take 4,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 135 4 2 (by norm_num)
    parK12_t132 parK12_t133

theorem parK12_t135 :
    ∀ P ∈ ((aliveB UB11).drop 139).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 139 2 1 (by norm_num)
    parK12_s139 parK12_s140

theorem parK12_t136 :
    ∀ P ∈ ((aliveB UB11).drop 142).take 2,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 142 2 1 (by norm_num)
    parK12_s142 parK12_s143

theorem parK12_t137 :
    ∀ P ∈ ((aliveB UB11).drop 141).take 3,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 141 3 1 (by norm_num)
    parK12_s141 parK12_t136

theorem parK12_t138 :
    ∀ P ∈ ((aliveB UB11).drop 139).take 5,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 139 5 2 (by norm_num)
    parK12_t135 parK12_t137

theorem parK12_t139 :
    ∀ P ∈ ((aliveB UB11).drop 135).take 9,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 135 9 4 (by norm_num)
    parK12_t134 parK12_t138

theorem parK12_t140 :
    ∀ P ∈ ((aliveB UB11).drop 126).take 18,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 126 18 9 (by norm_num)
    parK12_t131 parK12_t139

theorem parK12_t141 :
    ∀ P ∈ ((aliveB UB11).drop 108).take 36,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 108 36 18 (by norm_num)
    parK12_t123 parK12_t140

theorem parK12_t142 :
    ∀ P ∈ ((aliveB UB11).drop 72).take 72,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 72 72 36 (by norm_num)
    parK12_t106 parK12_t141

theorem parK12_t143 :
    ∀ P ∈ ((aliveB UB11).drop 0).take 144,
      ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_slice_split _ 0 144 72 (by norm_num)
    parK12_t71 parK12_t142

theorem parK12 :
    ∀ P ∈ aliveB UB11, ParentGood (13 / 50 : ℚ) 11 (by norm_num) UB12 P :=
  forall_of_slice _ 144 (by decide +kernel) parK12_t143

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
