/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_9
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_10
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_11
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_12
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_13
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_14
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_15
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_16
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_17
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_18
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step08_19

/-! The step to level 8: every parent of level 7 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK08_t1 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 2 1 (by norm_num)
    parK08_s0 parK08_s1

theorem parK08_t2 :
    ∀ P ∈ ((aliveB UB07).drop 2).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 2 2 1 (by norm_num)
    parK08_s2 parK08_s3

theorem parK08_t3 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 4 2 (by norm_num)
    parK08_t1 parK08_t2

theorem parK08_t4 :
    ∀ P ∈ ((aliveB UB07).drop 4).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 4 2 1 (by norm_num)
    parK08_s4 parK08_s5

theorem parK08_t5 :
    ∀ P ∈ ((aliveB UB07).drop 6).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 6 2 1 (by norm_num)
    parK08_s6 parK08_s7

theorem parK08_t6 :
    ∀ P ∈ ((aliveB UB07).drop 4).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 4 4 2 (by norm_num)
    parK08_t4 parK08_t5

theorem parK08_t7 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 8 4 (by norm_num)
    parK08_t3 parK08_t6

theorem parK08_t8 :
    ∀ P ∈ ((aliveB UB07).drop 8).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 8 2 1 (by norm_num)
    parK08_s8 parK08_s9

theorem parK08_t9 :
    ∀ P ∈ ((aliveB UB07).drop 10).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 10 2 1 (by norm_num)
    parK08_s10 parK08_s11

theorem parK08_t10 :
    ∀ P ∈ ((aliveB UB07).drop 8).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 8 4 2 (by norm_num)
    parK08_t8 parK08_t9

theorem parK08_t11 :
    ∀ P ∈ ((aliveB UB07).drop 12).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 12 2 1 (by norm_num)
    parK08_s12 parK08_s13

theorem parK08_t12 :
    ∀ P ∈ ((aliveB UB07).drop 14).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 14 2 1 (by norm_num)
    parK08_s14 parK08_s15

theorem parK08_t13 :
    ∀ P ∈ ((aliveB UB07).drop 12).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 12 4 2 (by norm_num)
    parK08_t11 parK08_t12

theorem parK08_t14 :
    ∀ P ∈ ((aliveB UB07).drop 8).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 8 8 4 (by norm_num)
    parK08_t10 parK08_t13

theorem parK08_t15 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 16 8 (by norm_num)
    parK08_t7 parK08_t14

theorem parK08_t16 :
    ∀ P ∈ ((aliveB UB07).drop 16).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 16 2 1 (by norm_num)
    parK08_s16 parK08_s17

theorem parK08_t17 :
    ∀ P ∈ ((aliveB UB07).drop 18).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 18 2 1 (by norm_num)
    parK08_s18 parK08_s19

theorem parK08_t18 :
    ∀ P ∈ ((aliveB UB07).drop 16).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 16 4 2 (by norm_num)
    parK08_t16 parK08_t17

theorem parK08_t19 :
    ∀ P ∈ ((aliveB UB07).drop 20).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 20 2 1 (by norm_num)
    parK08_s20 parK08_s21

theorem parK08_t20 :
    ∀ P ∈ ((aliveB UB07).drop 22).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 22 2 1 (by norm_num)
    parK08_s22 parK08_s23

theorem parK08_t21 :
    ∀ P ∈ ((aliveB UB07).drop 20).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 20 4 2 (by norm_num)
    parK08_t19 parK08_t20

theorem parK08_t22 :
    ∀ P ∈ ((aliveB UB07).drop 16).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 16 8 4 (by norm_num)
    parK08_t18 parK08_t21

theorem parK08_t23 :
    ∀ P ∈ ((aliveB UB07).drop 24).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 24 2 1 (by norm_num)
    parK08_s24 parK08_s25

theorem parK08_t24 :
    ∀ P ∈ ((aliveB UB07).drop 26).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 26 2 1 (by norm_num)
    parK08_s26 parK08_s27

theorem parK08_t25 :
    ∀ P ∈ ((aliveB UB07).drop 24).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 24 4 2 (by norm_num)
    parK08_t23 parK08_t24

theorem parK08_t26 :
    ∀ P ∈ ((aliveB UB07).drop 28).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 28 2 1 (by norm_num)
    parK08_s28 parK08_s29

theorem parK08_t27 :
    ∀ P ∈ ((aliveB UB07).drop 31).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 31 2 1 (by norm_num)
    parK08_s31 parK08_s32

theorem parK08_t28 :
    ∀ P ∈ ((aliveB UB07).drop 30).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 30 3 1 (by norm_num)
    parK08_s30 parK08_t27

theorem parK08_t29 :
    ∀ P ∈ ((aliveB UB07).drop 28).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 28 5 2 (by norm_num)
    parK08_t26 parK08_t28

theorem parK08_t30 :
    ∀ P ∈ ((aliveB UB07).drop 24).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 24 9 4 (by norm_num)
    parK08_t25 parK08_t29

theorem parK08_t31 :
    ∀ P ∈ ((aliveB UB07).drop 16).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 16 17 8 (by norm_num)
    parK08_t22 parK08_t30

theorem parK08_t32 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 33 16 (by norm_num)
    parK08_t15 parK08_t31

theorem parK08_t33 :
    ∀ P ∈ ((aliveB UB07).drop 33).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 33 2 1 (by norm_num)
    parK08_s33 parK08_s34

theorem parK08_t34 :
    ∀ P ∈ ((aliveB UB07).drop 35).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 35 2 1 (by norm_num)
    parK08_s35 parK08_s36

theorem parK08_t35 :
    ∀ P ∈ ((aliveB UB07).drop 33).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 33 4 2 (by norm_num)
    parK08_t33 parK08_t34

theorem parK08_t36 :
    ∀ P ∈ ((aliveB UB07).drop 37).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 37 2 1 (by norm_num)
    parK08_s37 parK08_s38

theorem parK08_t37 :
    ∀ P ∈ ((aliveB UB07).drop 39).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 39 2 1 (by norm_num)
    parK08_s39 parK08_s40

theorem parK08_t38 :
    ∀ P ∈ ((aliveB UB07).drop 37).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 37 4 2 (by norm_num)
    parK08_t36 parK08_t37

theorem parK08_t39 :
    ∀ P ∈ ((aliveB UB07).drop 33).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 33 8 4 (by norm_num)
    parK08_t35 parK08_t38

theorem parK08_t40 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 2 1 (by norm_num)
    parK08_s41 parK08_s42

theorem parK08_t41 :
    ∀ P ∈ ((aliveB UB07).drop 43).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 43 2 1 (by norm_num)
    parK08_s43 parK08_s44

theorem parK08_t42 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 4 2 (by norm_num)
    parK08_t40 parK08_t41

theorem parK08_t43 :
    ∀ P ∈ ((aliveB UB07).drop 45).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 45 2 1 (by norm_num)
    parK08_s45 parK08_s46

theorem parK08_t44 :
    ∀ P ∈ ((aliveB UB07).drop 47).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 47 2 1 (by norm_num)
    parK08_s47 parK08_s48

theorem parK08_t45 :
    ∀ P ∈ ((aliveB UB07).drop 45).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 45 4 2 (by norm_num)
    parK08_t43 parK08_t44

theorem parK08_t46 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 8 4 (by norm_num)
    parK08_t42 parK08_t45

theorem parK08_t47 :
    ∀ P ∈ ((aliveB UB07).drop 33).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 33 16 8 (by norm_num)
    parK08_t39 parK08_t46

theorem parK08_t48 :
    ∀ P ∈ ((aliveB UB07).drop 49).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 49 2 1 (by norm_num)
    parK08_s49 parK08_s50

theorem parK08_t49 :
    ∀ P ∈ ((aliveB UB07).drop 51).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 51 2 1 (by norm_num)
    parK08_s51 parK08_s52

theorem parK08_t50 :
    ∀ P ∈ ((aliveB UB07).drop 49).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 49 4 2 (by norm_num)
    parK08_t48 parK08_t49

theorem parK08_t51 :
    ∀ P ∈ ((aliveB UB07).drop 53).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 53 2 1 (by norm_num)
    parK08_s53 parK08_s54

theorem parK08_t52 :
    ∀ P ∈ ((aliveB UB07).drop 55).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 55 2 1 (by norm_num)
    parK08_s55 parK08_s56

theorem parK08_t53 :
    ∀ P ∈ ((aliveB UB07).drop 53).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 53 4 2 (by norm_num)
    parK08_t51 parK08_t52

theorem parK08_t54 :
    ∀ P ∈ ((aliveB UB07).drop 49).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 49 8 4 (by norm_num)
    parK08_t50 parK08_t53

theorem parK08_t55 :
    ∀ P ∈ ((aliveB UB07).drop 57).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 57 2 1 (by norm_num)
    parK08_s57 parK08_s58

theorem parK08_t56 :
    ∀ P ∈ ((aliveB UB07).drop 59).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 59 2 1 (by norm_num)
    parK08_s59 parK08_s60

theorem parK08_t57 :
    ∀ P ∈ ((aliveB UB07).drop 57).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 57 4 2 (by norm_num)
    parK08_t55 parK08_t56

theorem parK08_t58 :
    ∀ P ∈ ((aliveB UB07).drop 61).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 61 2 1 (by norm_num)
    parK08_s61 parK08_s62

theorem parK08_t59 :
    ∀ P ∈ ((aliveB UB07).drop 64).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 64 2 1 (by norm_num)
    parK08_s64 parK08_s65

theorem parK08_t60 :
    ∀ P ∈ ((aliveB UB07).drop 63).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 63 3 1 (by norm_num)
    parK08_s63 parK08_t59

theorem parK08_t61 :
    ∀ P ∈ ((aliveB UB07).drop 61).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 61 5 2 (by norm_num)
    parK08_t58 parK08_t60

theorem parK08_t62 :
    ∀ P ∈ ((aliveB UB07).drop 57).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 57 9 4 (by norm_num)
    parK08_t57 parK08_t61

theorem parK08_t63 :
    ∀ P ∈ ((aliveB UB07).drop 49).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 49 17 8 (by norm_num)
    parK08_t54 parK08_t62

theorem parK08_t64 :
    ∀ P ∈ ((aliveB UB07).drop 33).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 33 33 16 (by norm_num)
    parK08_t47 parK08_t63

theorem parK08_t65 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 66,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 66 33 (by norm_num)
    parK08_t32 parK08_t64

theorem parK08_t66 :
    ∀ P ∈ ((aliveB UB07).drop 66).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 66 2 1 (by norm_num)
    parK08_s66 parK08_s67

theorem parK08_t67 :
    ∀ P ∈ ((aliveB UB07).drop 68).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 68 2 1 (by norm_num)
    parK08_s68 parK08_s69

theorem parK08_t68 :
    ∀ P ∈ ((aliveB UB07).drop 66).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 66 4 2 (by norm_num)
    parK08_t66 parK08_t67

theorem parK08_t69 :
    ∀ P ∈ ((aliveB UB07).drop 70).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 70 2 1 (by norm_num)
    parK08_s70 parK08_s71

theorem parK08_t70 :
    ∀ P ∈ ((aliveB UB07).drop 72).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 72 2 1 (by norm_num)
    parK08_s72 parK08_s73

theorem parK08_t71 :
    ∀ P ∈ ((aliveB UB07).drop 70).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 70 4 2 (by norm_num)
    parK08_t69 parK08_t70

theorem parK08_t72 :
    ∀ P ∈ ((aliveB UB07).drop 66).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 66 8 4 (by norm_num)
    parK08_t68 parK08_t71

theorem parK08_t73 :
    ∀ P ∈ ((aliveB UB07).drop 74).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 74 2 1 (by norm_num)
    parK08_s74 parK08_s75

theorem parK08_t74 :
    ∀ P ∈ ((aliveB UB07).drop 76).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 76 2 1 (by norm_num)
    parK08_s76 parK08_s77

theorem parK08_t75 :
    ∀ P ∈ ((aliveB UB07).drop 74).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 74 4 2 (by norm_num)
    parK08_t73 parK08_t74

theorem parK08_t76 :
    ∀ P ∈ ((aliveB UB07).drop 78).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 78 2 1 (by norm_num)
    parK08_s78 parK08_s79

theorem parK08_t77 :
    ∀ P ∈ ((aliveB UB07).drop 80).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 80 2 1 (by norm_num)
    parK08_s80 parK08_s81

theorem parK08_t78 :
    ∀ P ∈ ((aliveB UB07).drop 78).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 78 4 2 (by norm_num)
    parK08_t76 parK08_t77

theorem parK08_t79 :
    ∀ P ∈ ((aliveB UB07).drop 74).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 74 8 4 (by norm_num)
    parK08_t75 parK08_t78

theorem parK08_t80 :
    ∀ P ∈ ((aliveB UB07).drop 66).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 66 16 8 (by norm_num)
    parK08_t72 parK08_t79

theorem parK08_t81 :
    ∀ P ∈ ((aliveB UB07).drop 82).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 82 2 1 (by norm_num)
    parK08_s82 parK08_s83

theorem parK08_t82 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 2 1 (by norm_num)
    parK08_s84 parK08_s85

theorem parK08_t83 :
    ∀ P ∈ ((aliveB UB07).drop 82).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 82 4 2 (by norm_num)
    parK08_t81 parK08_t82

theorem parK08_t84 :
    ∀ P ∈ ((aliveB UB07).drop 86).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 86 2 1 (by norm_num)
    parK08_s86 parK08_s87

theorem parK08_t85 :
    ∀ P ∈ ((aliveB UB07).drop 88).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 88 2 1 (by norm_num)
    parK08_s88 parK08_s89

theorem parK08_t86 :
    ∀ P ∈ ((aliveB UB07).drop 86).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 86 4 2 (by norm_num)
    parK08_t84 parK08_t85

theorem parK08_t87 :
    ∀ P ∈ ((aliveB UB07).drop 82).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 82 8 4 (by norm_num)
    parK08_t83 parK08_t86

theorem parK08_t88 :
    ∀ P ∈ ((aliveB UB07).drop 90).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 90 2 1 (by norm_num)
    parK08_s90 parK08_s91

theorem parK08_t89 :
    ∀ P ∈ ((aliveB UB07).drop 92).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 92 2 1 (by norm_num)
    parK08_s92 parK08_s93

theorem parK08_t90 :
    ∀ P ∈ ((aliveB UB07).drop 90).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 90 4 2 (by norm_num)
    parK08_t88 parK08_t89

theorem parK08_t91 :
    ∀ P ∈ ((aliveB UB07).drop 94).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 94 2 1 (by norm_num)
    parK08_s94 parK08_s95

theorem parK08_t92 :
    ∀ P ∈ ((aliveB UB07).drop 97).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 97 2 1 (by norm_num)
    parK08_s97 parK08_s98

theorem parK08_t93 :
    ∀ P ∈ ((aliveB UB07).drop 96).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 96 3 1 (by norm_num)
    parK08_s96 parK08_t92

theorem parK08_t94 :
    ∀ P ∈ ((aliveB UB07).drop 94).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 94 5 2 (by norm_num)
    parK08_t91 parK08_t93

theorem parK08_t95 :
    ∀ P ∈ ((aliveB UB07).drop 90).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 90 9 4 (by norm_num)
    parK08_t90 parK08_t94

theorem parK08_t96 :
    ∀ P ∈ ((aliveB UB07).drop 82).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 82 17 8 (by norm_num)
    parK08_t87 parK08_t95

theorem parK08_t97 :
    ∀ P ∈ ((aliveB UB07).drop 66).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 66 33 16 (by norm_num)
    parK08_t80 parK08_t96

theorem parK08_t98 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 2 1 (by norm_num)
    parK08_s99 parK08_s100

theorem parK08_t99 :
    ∀ P ∈ ((aliveB UB07).drop 101).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 101 2 1 (by norm_num)
    parK08_s101 parK08_s102

theorem parK08_t100 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 4 2 (by norm_num)
    parK08_t98 parK08_t99

theorem parK08_t101 :
    ∀ P ∈ ((aliveB UB07).drop 103).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 103 2 1 (by norm_num)
    parK08_s103 parK08_s104

theorem parK08_t102 :
    ∀ P ∈ ((aliveB UB07).drop 105).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 105 2 1 (by norm_num)
    parK08_s105 parK08_s106

theorem parK08_t103 :
    ∀ P ∈ ((aliveB UB07).drop 103).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 103 4 2 (by norm_num)
    parK08_t101 parK08_t102

theorem parK08_t104 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 8 4 (by norm_num)
    parK08_t100 parK08_t103

theorem parK08_t105 :
    ∀ P ∈ ((aliveB UB07).drop 107).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 107 2 1 (by norm_num)
    parK08_s107 parK08_s108

theorem parK08_t106 :
    ∀ P ∈ ((aliveB UB07).drop 109).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 109 2 1 (by norm_num)
    parK08_s109 parK08_s110

theorem parK08_t107 :
    ∀ P ∈ ((aliveB UB07).drop 107).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 107 4 2 (by norm_num)
    parK08_t105 parK08_t106

theorem parK08_t108 :
    ∀ P ∈ ((aliveB UB07).drop 111).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 111 2 1 (by norm_num)
    parK08_s111 parK08_s112

theorem parK08_t109 :
    ∀ P ∈ ((aliveB UB07).drop 114).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 114 2 1 (by norm_num)
    parK08_s114 parK08_s115

theorem parK08_t110 :
    ∀ P ∈ ((aliveB UB07).drop 113).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 113 3 1 (by norm_num)
    parK08_s113 parK08_t109

theorem parK08_t111 :
    ∀ P ∈ ((aliveB UB07).drop 111).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 111 5 2 (by norm_num)
    parK08_t108 parK08_t110

theorem parK08_t112 :
    ∀ P ∈ ((aliveB UB07).drop 107).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 107 9 4 (by norm_num)
    parK08_t107 parK08_t111

theorem parK08_t113 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 17 8 (by norm_num)
    parK08_t104 parK08_t112

theorem parK08_t114 :
    ∀ P ∈ ((aliveB UB07).drop 116).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 116 2 1 (by norm_num)
    parK08_s116 parK08_s117

theorem parK08_t115 :
    ∀ P ∈ ((aliveB UB07).drop 118).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 118 2 1 (by norm_num)
    parK08_s118 parK08_s119

theorem parK08_t116 :
    ∀ P ∈ ((aliveB UB07).drop 116).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 116 4 2 (by norm_num)
    parK08_t114 parK08_t115

theorem parK08_t117 :
    ∀ P ∈ ((aliveB UB07).drop 120).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 120 2 1 (by norm_num)
    parK08_s120 parK08_s121

theorem parK08_t118 :
    ∀ P ∈ ((aliveB UB07).drop 122).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 122 2 1 (by norm_num)
    parK08_s122 parK08_s123

theorem parK08_t119 :
    ∀ P ∈ ((aliveB UB07).drop 120).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 120 4 2 (by norm_num)
    parK08_t117 parK08_t118

theorem parK08_t120 :
    ∀ P ∈ ((aliveB UB07).drop 116).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 116 8 4 (by norm_num)
    parK08_t116 parK08_t119

theorem parK08_t121 :
    ∀ P ∈ ((aliveB UB07).drop 124).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 124 2 1 (by norm_num)
    parK08_s124 parK08_s125

theorem parK08_t122 :
    ∀ P ∈ ((aliveB UB07).drop 126).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 126 2 1 (by norm_num)
    parK08_s126 parK08_s127

theorem parK08_t123 :
    ∀ P ∈ ((aliveB UB07).drop 124).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 124 4 2 (by norm_num)
    parK08_t121 parK08_t122

theorem parK08_t124 :
    ∀ P ∈ ((aliveB UB07).drop 128).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 128 2 1 (by norm_num)
    parK08_s128 parK08_s129

theorem parK08_t125 :
    ∀ P ∈ ((aliveB UB07).drop 131).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 131 2 1 (by norm_num)
    parK08_s131 parK08_s132

theorem parK08_t126 :
    ∀ P ∈ ((aliveB UB07).drop 130).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 130 3 1 (by norm_num)
    parK08_s130 parK08_t125

theorem parK08_t127 :
    ∀ P ∈ ((aliveB UB07).drop 128).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 128 5 2 (by norm_num)
    parK08_t124 parK08_t126

theorem parK08_t128 :
    ∀ P ∈ ((aliveB UB07).drop 124).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 124 9 4 (by norm_num)
    parK08_t123 parK08_t127

theorem parK08_t129 :
    ∀ P ∈ ((aliveB UB07).drop 116).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 116 17 8 (by norm_num)
    parK08_t120 parK08_t128

theorem parK08_t130 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 34 17 (by norm_num)
    parK08_t113 parK08_t129

theorem parK08_t131 :
    ∀ P ∈ ((aliveB UB07).drop 66).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 66 67 33 (by norm_num)
    parK08_t97 parK08_t130

theorem parK08_t132 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 133,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 133 66 (by norm_num)
    parK08_t65 parK08_t131

theorem parK08_t133 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 2 1 (by norm_num)
    parK08_s133 parK08_s134

theorem parK08_t134 :
    ∀ P ∈ ((aliveB UB07).drop 135).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 135 2 1 (by norm_num)
    parK08_s135 parK08_s136

theorem parK08_t135 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 4 2 (by norm_num)
    parK08_t133 parK08_t134

theorem parK08_t136 :
    ∀ P ∈ ((aliveB UB07).drop 137).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 137 2 1 (by norm_num)
    parK08_s137 parK08_s138

theorem parK08_t137 :
    ∀ P ∈ ((aliveB UB07).drop 139).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 139 2 1 (by norm_num)
    parK08_s139 parK08_s140

theorem parK08_t138 :
    ∀ P ∈ ((aliveB UB07).drop 137).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 137 4 2 (by norm_num)
    parK08_t136 parK08_t137

theorem parK08_t139 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 8 4 (by norm_num)
    parK08_t135 parK08_t138

theorem parK08_t140 :
    ∀ P ∈ ((aliveB UB07).drop 141).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 141 2 1 (by norm_num)
    parK08_s141 parK08_s142

theorem parK08_t141 :
    ∀ P ∈ ((aliveB UB07).drop 143).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 143 2 1 (by norm_num)
    parK08_s143 parK08_s144

theorem parK08_t142 :
    ∀ P ∈ ((aliveB UB07).drop 141).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 141 4 2 (by norm_num)
    parK08_t140 parK08_t141

theorem parK08_t143 :
    ∀ P ∈ ((aliveB UB07).drop 145).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 145 2 1 (by norm_num)
    parK08_s145 parK08_s146

theorem parK08_t144 :
    ∀ P ∈ ((aliveB UB07).drop 147).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 147 2 1 (by norm_num)
    parK08_s147 parK08_s148

theorem parK08_t145 :
    ∀ P ∈ ((aliveB UB07).drop 145).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 145 4 2 (by norm_num)
    parK08_t143 parK08_t144

theorem parK08_t146 :
    ∀ P ∈ ((aliveB UB07).drop 141).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 141 8 4 (by norm_num)
    parK08_t142 parK08_t145

theorem parK08_t147 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 16 8 (by norm_num)
    parK08_t139 parK08_t146

theorem parK08_t148 :
    ∀ P ∈ ((aliveB UB07).drop 149).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 149 2 1 (by norm_num)
    parK08_s149 parK08_s150

theorem parK08_t149 :
    ∀ P ∈ ((aliveB UB07).drop 151).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 151 2 1 (by norm_num)
    parK08_s151 parK08_s152

theorem parK08_t150 :
    ∀ P ∈ ((aliveB UB07).drop 149).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 149 4 2 (by norm_num)
    parK08_t148 parK08_t149

theorem parK08_t151 :
    ∀ P ∈ ((aliveB UB07).drop 153).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 153 2 1 (by norm_num)
    parK08_s153 parK08_s154

theorem parK08_t152 :
    ∀ P ∈ ((aliveB UB07).drop 155).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 155 2 1 (by norm_num)
    parK08_s155 parK08_s156

theorem parK08_t153 :
    ∀ P ∈ ((aliveB UB07).drop 153).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 153 4 2 (by norm_num)
    parK08_t151 parK08_t152

theorem parK08_t154 :
    ∀ P ∈ ((aliveB UB07).drop 149).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 149 8 4 (by norm_num)
    parK08_t150 parK08_t153

theorem parK08_t155 :
    ∀ P ∈ ((aliveB UB07).drop 157).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 157 2 1 (by norm_num)
    parK08_s157 parK08_s158

theorem parK08_t156 :
    ∀ P ∈ ((aliveB UB07).drop 159).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 159 2 1 (by norm_num)
    parK08_s159 parK08_s160

theorem parK08_t157 :
    ∀ P ∈ ((aliveB UB07).drop 157).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 157 4 2 (by norm_num)
    parK08_t155 parK08_t156

theorem parK08_t158 :
    ∀ P ∈ ((aliveB UB07).drop 161).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 161 2 1 (by norm_num)
    parK08_s161 parK08_s162

theorem parK08_t159 :
    ∀ P ∈ ((aliveB UB07).drop 164).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 164 2 1 (by norm_num)
    parK08_s164 parK08_s165

theorem parK08_t160 :
    ∀ P ∈ ((aliveB UB07).drop 163).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 163 3 1 (by norm_num)
    parK08_s163 parK08_t159

theorem parK08_t161 :
    ∀ P ∈ ((aliveB UB07).drop 161).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 161 5 2 (by norm_num)
    parK08_t158 parK08_t160

theorem parK08_t162 :
    ∀ P ∈ ((aliveB UB07).drop 157).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 157 9 4 (by norm_num)
    parK08_t157 parK08_t161

theorem parK08_t163 :
    ∀ P ∈ ((aliveB UB07).drop 149).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 149 17 8 (by norm_num)
    parK08_t154 parK08_t162

theorem parK08_t164 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 33 16 (by norm_num)
    parK08_t147 parK08_t163

theorem parK08_t165 :
    ∀ P ∈ ((aliveB UB07).drop 166).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 166 2 1 (by norm_num)
    parK08_s166 parK08_s167

theorem parK08_t166 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 2 1 (by norm_num)
    parK08_s168 parK08_s169

theorem parK08_t167 :
    ∀ P ∈ ((aliveB UB07).drop 166).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 166 4 2 (by norm_num)
    parK08_t165 parK08_t166

theorem parK08_t168 :
    ∀ P ∈ ((aliveB UB07).drop 170).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 170 2 1 (by norm_num)
    parK08_s170 parK08_s171

theorem parK08_t169 :
    ∀ P ∈ ((aliveB UB07).drop 172).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 172 2 1 (by norm_num)
    parK08_s172 parK08_s173

theorem parK08_t170 :
    ∀ P ∈ ((aliveB UB07).drop 170).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 170 4 2 (by norm_num)
    parK08_t168 parK08_t169

theorem parK08_t171 :
    ∀ P ∈ ((aliveB UB07).drop 166).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 166 8 4 (by norm_num)
    parK08_t167 parK08_t170

theorem parK08_t172 :
    ∀ P ∈ ((aliveB UB07).drop 174).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 174 2 1 (by norm_num)
    parK08_s174 parK08_s175

theorem parK08_t173 :
    ∀ P ∈ ((aliveB UB07).drop 176).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 176 2 1 (by norm_num)
    parK08_s176 parK08_s177

theorem parK08_t174 :
    ∀ P ∈ ((aliveB UB07).drop 174).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 174 4 2 (by norm_num)
    parK08_t172 parK08_t173

theorem parK08_t175 :
    ∀ P ∈ ((aliveB UB07).drop 178).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 178 2 1 (by norm_num)
    parK08_s178 parK08_s179

theorem parK08_t176 :
    ∀ P ∈ ((aliveB UB07).drop 181).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 181 2 1 (by norm_num)
    parK08_s181 parK08_s182

theorem parK08_t177 :
    ∀ P ∈ ((aliveB UB07).drop 180).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 180 3 1 (by norm_num)
    parK08_s180 parK08_t176

theorem parK08_t178 :
    ∀ P ∈ ((aliveB UB07).drop 178).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 178 5 2 (by norm_num)
    parK08_t175 parK08_t177

theorem parK08_t179 :
    ∀ P ∈ ((aliveB UB07).drop 174).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 174 9 4 (by norm_num)
    parK08_t174 parK08_t178

theorem parK08_t180 :
    ∀ P ∈ ((aliveB UB07).drop 166).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 166 17 8 (by norm_num)
    parK08_t171 parK08_t179

theorem parK08_t181 :
    ∀ P ∈ ((aliveB UB07).drop 183).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 183 2 1 (by norm_num)
    parK08_s183 parK08_s184

theorem parK08_t182 :
    ∀ P ∈ ((aliveB UB07).drop 185).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 185 2 1 (by norm_num)
    parK08_s185 parK08_s186

theorem parK08_t183 :
    ∀ P ∈ ((aliveB UB07).drop 183).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 183 4 2 (by norm_num)
    parK08_t181 parK08_t182

theorem parK08_t184 :
    ∀ P ∈ ((aliveB UB07).drop 187).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 187 2 1 (by norm_num)
    parK08_s187 parK08_s188

theorem parK08_t185 :
    ∀ P ∈ ((aliveB UB07).drop 189).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 189 2 1 (by norm_num)
    parK08_s189 parK08_s190

theorem parK08_t186 :
    ∀ P ∈ ((aliveB UB07).drop 187).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 187 4 2 (by norm_num)
    parK08_t184 parK08_t185

theorem parK08_t187 :
    ∀ P ∈ ((aliveB UB07).drop 183).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 183 8 4 (by norm_num)
    parK08_t183 parK08_t186

theorem parK08_t188 :
    ∀ P ∈ ((aliveB UB07).drop 191).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 191 2 1 (by norm_num)
    parK08_s191 parK08_s192

theorem parK08_t189 :
    ∀ P ∈ ((aliveB UB07).drop 193).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 193 2 1 (by norm_num)
    parK08_s193 parK08_s194

theorem parK08_t190 :
    ∀ P ∈ ((aliveB UB07).drop 191).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 191 4 2 (by norm_num)
    parK08_t188 parK08_t189

theorem parK08_t191 :
    ∀ P ∈ ((aliveB UB07).drop 195).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 195 2 1 (by norm_num)
    parK08_s195 parK08_s196

theorem parK08_t192 :
    ∀ P ∈ ((aliveB UB07).drop 198).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 198 2 1 (by norm_num)
    parK08_s198 parK08_s199

theorem parK08_t193 :
    ∀ P ∈ ((aliveB UB07).drop 197).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 197 3 1 (by norm_num)
    parK08_s197 parK08_t192

theorem parK08_t194 :
    ∀ P ∈ ((aliveB UB07).drop 195).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 195 5 2 (by norm_num)
    parK08_t191 parK08_t193

theorem parK08_t195 :
    ∀ P ∈ ((aliveB UB07).drop 191).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 191 9 4 (by norm_num)
    parK08_t190 parK08_t194

theorem parK08_t196 :
    ∀ P ∈ ((aliveB UB07).drop 183).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 183 17 8 (by norm_num)
    parK08_t187 parK08_t195

theorem parK08_t197 :
    ∀ P ∈ ((aliveB UB07).drop 166).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 166 34 17 (by norm_num)
    parK08_t180 parK08_t196

theorem parK08_t198 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 67 33 (by norm_num)
    parK08_t164 parK08_t197

theorem parK08_t199 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 2 1 (by norm_num)
    parK08_s200 parK08_s201

theorem parK08_t200 :
    ∀ P ∈ ((aliveB UB07).drop 202).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 202 2 1 (by norm_num)
    parK08_s202 parK08_s203

theorem parK08_t201 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 4 2 (by norm_num)
    parK08_t199 parK08_t200

theorem parK08_t202 :
    ∀ P ∈ ((aliveB UB07).drop 204).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 204 2 1 (by norm_num)
    parK08_s204 parK08_s205

theorem parK08_t203 :
    ∀ P ∈ ((aliveB UB07).drop 206).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 206 2 1 (by norm_num)
    parK08_s206 parK08_s207

theorem parK08_t204 :
    ∀ P ∈ ((aliveB UB07).drop 204).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 204 4 2 (by norm_num)
    parK08_t202 parK08_t203

theorem parK08_t205 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 8 4 (by norm_num)
    parK08_t201 parK08_t204

theorem parK08_t206 :
    ∀ P ∈ ((aliveB UB07).drop 208).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 208 2 1 (by norm_num)
    parK08_s208 parK08_s209

theorem parK08_t207 :
    ∀ P ∈ ((aliveB UB07).drop 210).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 210 2 1 (by norm_num)
    parK08_s210 parK08_s211

theorem parK08_t208 :
    ∀ P ∈ ((aliveB UB07).drop 208).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 208 4 2 (by norm_num)
    parK08_t206 parK08_t207

theorem parK08_t209 :
    ∀ P ∈ ((aliveB UB07).drop 212).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 212 2 1 (by norm_num)
    parK08_s212 parK08_s213

theorem parK08_t210 :
    ∀ P ∈ ((aliveB UB07).drop 214).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 214 2 1 (by norm_num)
    parK08_s214 parK08_s215

theorem parK08_t211 :
    ∀ P ∈ ((aliveB UB07).drop 212).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 212 4 2 (by norm_num)
    parK08_t209 parK08_t210

theorem parK08_t212 :
    ∀ P ∈ ((aliveB UB07).drop 208).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 208 8 4 (by norm_num)
    parK08_t208 parK08_t211

theorem parK08_t213 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 16 8 (by norm_num)
    parK08_t205 parK08_t212

theorem parK08_t214 :
    ∀ P ∈ ((aliveB UB07).drop 216).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 216 2 1 (by norm_num)
    parK08_s216 parK08_s217

theorem parK08_t215 :
    ∀ P ∈ ((aliveB UB07).drop 218).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 218 2 1 (by norm_num)
    parK08_s218 parK08_s219

theorem parK08_t216 :
    ∀ P ∈ ((aliveB UB07).drop 216).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 216 4 2 (by norm_num)
    parK08_t214 parK08_t215

theorem parK08_t217 :
    ∀ P ∈ ((aliveB UB07).drop 220).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 220 2 1 (by norm_num)
    parK08_s220 parK08_s221

theorem parK08_t218 :
    ∀ P ∈ ((aliveB UB07).drop 222).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 222 2 1 (by norm_num)
    parK08_s222 parK08_s223

theorem parK08_t219 :
    ∀ P ∈ ((aliveB UB07).drop 220).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 220 4 2 (by norm_num)
    parK08_t217 parK08_t218

theorem parK08_t220 :
    ∀ P ∈ ((aliveB UB07).drop 216).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 216 8 4 (by norm_num)
    parK08_t216 parK08_t219

theorem parK08_t221 :
    ∀ P ∈ ((aliveB UB07).drop 224).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 224 2 1 (by norm_num)
    parK08_s224 parK08_s225

theorem parK08_t222 :
    ∀ P ∈ ((aliveB UB07).drop 226).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 226 2 1 (by norm_num)
    parK08_s226 parK08_s227

theorem parK08_t223 :
    ∀ P ∈ ((aliveB UB07).drop 224).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 224 4 2 (by norm_num)
    parK08_t221 parK08_t222

theorem parK08_t224 :
    ∀ P ∈ ((aliveB UB07).drop 228).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 228 2 1 (by norm_num)
    parK08_s228 parK08_s229

theorem parK08_t225 :
    ∀ P ∈ ((aliveB UB07).drop 231).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 231 2 1 (by norm_num)
    parK08_s231 parK08_s232

theorem parK08_t226 :
    ∀ P ∈ ((aliveB UB07).drop 230).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 230 3 1 (by norm_num)
    parK08_s230 parK08_t225

theorem parK08_t227 :
    ∀ P ∈ ((aliveB UB07).drop 228).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 228 5 2 (by norm_num)
    parK08_t224 parK08_t226

theorem parK08_t228 :
    ∀ P ∈ ((aliveB UB07).drop 224).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 224 9 4 (by norm_num)
    parK08_t223 parK08_t227

theorem parK08_t229 :
    ∀ P ∈ ((aliveB UB07).drop 216).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 216 17 8 (by norm_num)
    parK08_t220 parK08_t228

theorem parK08_t230 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 33 16 (by norm_num)
    parK08_t213 parK08_t229

theorem parK08_t231 :
    ∀ P ∈ ((aliveB UB07).drop 233).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 233 2 1 (by norm_num)
    parK08_s233 parK08_s234

theorem parK08_t232 :
    ∀ P ∈ ((aliveB UB07).drop 235).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 235 2 1 (by norm_num)
    parK08_s235 parK08_s236

theorem parK08_t233 :
    ∀ P ∈ ((aliveB UB07).drop 233).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 233 4 2 (by norm_num)
    parK08_t231 parK08_t232

theorem parK08_t234 :
    ∀ P ∈ ((aliveB UB07).drop 237).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 237 2 1 (by norm_num)
    parK08_s237 parK08_s238

theorem parK08_t235 :
    ∀ P ∈ ((aliveB UB07).drop 239).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 239 2 1 (by norm_num)
    parK08_s239 parK08_s240

theorem parK08_t236 :
    ∀ P ∈ ((aliveB UB07).drop 237).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 237 4 2 (by norm_num)
    parK08_t234 parK08_t235

theorem parK08_t237 :
    ∀ P ∈ ((aliveB UB07).drop 233).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 233 8 4 (by norm_num)
    parK08_t233 parK08_t236

theorem parK08_t238 :
    ∀ P ∈ ((aliveB UB07).drop 241).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 241 2 1 (by norm_num)
    parK08_s241 parK08_s242

theorem parK08_t239 :
    ∀ P ∈ ((aliveB UB07).drop 243).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 243 2 1 (by norm_num)
    parK08_s243 parK08_s244

theorem parK08_t240 :
    ∀ P ∈ ((aliveB UB07).drop 241).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 241 4 2 (by norm_num)
    parK08_t238 parK08_t239

theorem parK08_t241 :
    ∀ P ∈ ((aliveB UB07).drop 245).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 245 2 1 (by norm_num)
    parK08_s245 parK08_s246

theorem parK08_t242 :
    ∀ P ∈ ((aliveB UB07).drop 248).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 248 2 1 (by norm_num)
    parK08_s248 parK08_s249

theorem parK08_t243 :
    ∀ P ∈ ((aliveB UB07).drop 247).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 247 3 1 (by norm_num)
    parK08_s247 parK08_t242

theorem parK08_t244 :
    ∀ P ∈ ((aliveB UB07).drop 245).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 245 5 2 (by norm_num)
    parK08_t241 parK08_t243

theorem parK08_t245 :
    ∀ P ∈ ((aliveB UB07).drop 241).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 241 9 4 (by norm_num)
    parK08_t240 parK08_t244

theorem parK08_t246 :
    ∀ P ∈ ((aliveB UB07).drop 233).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 233 17 8 (by norm_num)
    parK08_t237 parK08_t245

theorem parK08_t247 :
    ∀ P ∈ ((aliveB UB07).drop 250).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 250 2 1 (by norm_num)
    parK08_s250 parK08_s251

theorem parK08_t248 :
    ∀ P ∈ ((aliveB UB07).drop 252).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 252 2 1 (by norm_num)
    parK08_s252 parK08_s253

theorem parK08_t249 :
    ∀ P ∈ ((aliveB UB07).drop 250).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 250 4 2 (by norm_num)
    parK08_t247 parK08_t248

theorem parK08_t250 :
    ∀ P ∈ ((aliveB UB07).drop 254).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 254 2 1 (by norm_num)
    parK08_s254 parK08_s255

theorem parK08_t251 :
    ∀ P ∈ ((aliveB UB07).drop 256).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 256 2 1 (by norm_num)
    parK08_s256 parK08_s257

theorem parK08_t252 :
    ∀ P ∈ ((aliveB UB07).drop 254).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 254 4 2 (by norm_num)
    parK08_t250 parK08_t251

theorem parK08_t253 :
    ∀ P ∈ ((aliveB UB07).drop 250).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 250 8 4 (by norm_num)
    parK08_t249 parK08_t252

theorem parK08_t254 :
    ∀ P ∈ ((aliveB UB07).drop 258).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 258 2 1 (by norm_num)
    parK08_s258 parK08_s259

theorem parK08_t255 :
    ∀ P ∈ ((aliveB UB07).drop 260).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 260 2 1 (by norm_num)
    parK08_s260 parK08_s261

theorem parK08_t256 :
    ∀ P ∈ ((aliveB UB07).drop 258).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 258 4 2 (by norm_num)
    parK08_t254 parK08_t255

theorem parK08_t257 :
    ∀ P ∈ ((aliveB UB07).drop 262).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 262 2 1 (by norm_num)
    parK08_s262 parK08_s263

theorem parK08_t258 :
    ∀ P ∈ ((aliveB UB07).drop 265).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 265 2 1 (by norm_num)
    parK08_s265 parK08_s266

theorem parK08_t259 :
    ∀ P ∈ ((aliveB UB07).drop 264).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 264 3 1 (by norm_num)
    parK08_s264 parK08_t258

theorem parK08_t260 :
    ∀ P ∈ ((aliveB UB07).drop 262).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 262 5 2 (by norm_num)
    parK08_t257 parK08_t259

theorem parK08_t261 :
    ∀ P ∈ ((aliveB UB07).drop 258).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 258 9 4 (by norm_num)
    parK08_t256 parK08_t260

theorem parK08_t262 :
    ∀ P ∈ ((aliveB UB07).drop 250).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 250 17 8 (by norm_num)
    parK08_t253 parK08_t261

theorem parK08_t263 :
    ∀ P ∈ ((aliveB UB07).drop 233).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 233 34 17 (by norm_num)
    parK08_t246 parK08_t262

theorem parK08_t264 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 67 33 (by norm_num)
    parK08_t230 parK08_t263

theorem parK08_t265 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 134,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 134 67 (by norm_num)
    parK08_t198 parK08_t264

theorem parK08_t266 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 267,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 267 133 (by norm_num)
    parK08_t132 parK08_t265

theorem parK08_t267 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 2 1 (by norm_num)
    parK08_s267 parK08_s268

theorem parK08_t268 :
    ∀ P ∈ ((aliveB UB07).drop 269).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 269 2 1 (by norm_num)
    parK08_s269 parK08_s270

theorem parK08_t269 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 4 2 (by norm_num)
    parK08_t267 parK08_t268

theorem parK08_t270 :
    ∀ P ∈ ((aliveB UB07).drop 271).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 271 2 1 (by norm_num)
    parK08_s271 parK08_s272

theorem parK08_t271 :
    ∀ P ∈ ((aliveB UB07).drop 273).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 273 2 1 (by norm_num)
    parK08_s273 parK08_s274

theorem parK08_t272 :
    ∀ P ∈ ((aliveB UB07).drop 271).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 271 4 2 (by norm_num)
    parK08_t270 parK08_t271

theorem parK08_t273 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 8 4 (by norm_num)
    parK08_t269 parK08_t272

theorem parK08_t274 :
    ∀ P ∈ ((aliveB UB07).drop 275).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 275 2 1 (by norm_num)
    parK08_s275 parK08_s276

theorem parK08_t275 :
    ∀ P ∈ ((aliveB UB07).drop 277).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 277 2 1 (by norm_num)
    parK08_s277 parK08_s278

theorem parK08_t276 :
    ∀ P ∈ ((aliveB UB07).drop 275).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 275 4 2 (by norm_num)
    parK08_t274 parK08_t275

theorem parK08_t277 :
    ∀ P ∈ ((aliveB UB07).drop 279).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 279 2 1 (by norm_num)
    parK08_s279 parK08_s280

theorem parK08_t278 :
    ∀ P ∈ ((aliveB UB07).drop 281).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 281 2 1 (by norm_num)
    parK08_s281 parK08_s282

theorem parK08_t279 :
    ∀ P ∈ ((aliveB UB07).drop 279).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 279 4 2 (by norm_num)
    parK08_t277 parK08_t278

theorem parK08_t280 :
    ∀ P ∈ ((aliveB UB07).drop 275).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 275 8 4 (by norm_num)
    parK08_t276 parK08_t279

theorem parK08_t281 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 16 8 (by norm_num)
    parK08_t273 parK08_t280

theorem parK08_t282 :
    ∀ P ∈ ((aliveB UB07).drop 283).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 283 2 1 (by norm_num)
    parK08_s283 parK08_s284

theorem parK08_t283 :
    ∀ P ∈ ((aliveB UB07).drop 285).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 285 2 1 (by norm_num)
    parK08_s285 parK08_s286

theorem parK08_t284 :
    ∀ P ∈ ((aliveB UB07).drop 283).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 283 4 2 (by norm_num)
    parK08_t282 parK08_t283

theorem parK08_t285 :
    ∀ P ∈ ((aliveB UB07).drop 287).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 287 2 1 (by norm_num)
    parK08_s287 parK08_s288

theorem parK08_t286 :
    ∀ P ∈ ((aliveB UB07).drop 289).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 289 2 1 (by norm_num)
    parK08_s289 parK08_s290

theorem parK08_t287 :
    ∀ P ∈ ((aliveB UB07).drop 287).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 287 4 2 (by norm_num)
    parK08_t285 parK08_t286

theorem parK08_t288 :
    ∀ P ∈ ((aliveB UB07).drop 283).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 283 8 4 (by norm_num)
    parK08_t284 parK08_t287

theorem parK08_t289 :
    ∀ P ∈ ((aliveB UB07).drop 291).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 291 2 1 (by norm_num)
    parK08_s291 parK08_s292

theorem parK08_t290 :
    ∀ P ∈ ((aliveB UB07).drop 293).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 293 2 1 (by norm_num)
    parK08_s293 parK08_s294

theorem parK08_t291 :
    ∀ P ∈ ((aliveB UB07).drop 291).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 291 4 2 (by norm_num)
    parK08_t289 parK08_t290

theorem parK08_t292 :
    ∀ P ∈ ((aliveB UB07).drop 295).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 295 2 1 (by norm_num)
    parK08_s295 parK08_s296

theorem parK08_t293 :
    ∀ P ∈ ((aliveB UB07).drop 298).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 298 2 1 (by norm_num)
    parK08_s298 parK08_s299

theorem parK08_t294 :
    ∀ P ∈ ((aliveB UB07).drop 297).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 297 3 1 (by norm_num)
    parK08_s297 parK08_t293

theorem parK08_t295 :
    ∀ P ∈ ((aliveB UB07).drop 295).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 295 5 2 (by norm_num)
    parK08_t292 parK08_t294

theorem parK08_t296 :
    ∀ P ∈ ((aliveB UB07).drop 291).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 291 9 4 (by norm_num)
    parK08_t291 parK08_t295

theorem parK08_t297 :
    ∀ P ∈ ((aliveB UB07).drop 283).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 283 17 8 (by norm_num)
    parK08_t288 parK08_t296

theorem parK08_t298 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 33 16 (by norm_num)
    parK08_t281 parK08_t297

theorem parK08_t299 :
    ∀ P ∈ ((aliveB UB07).drop 300).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 300 2 1 (by norm_num)
    parK08_s300 parK08_s301

theorem parK08_t300 :
    ∀ P ∈ ((aliveB UB07).drop 302).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 302 2 1 (by norm_num)
    parK08_s302 parK08_s303

theorem parK08_t301 :
    ∀ P ∈ ((aliveB UB07).drop 300).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 300 4 2 (by norm_num)
    parK08_t299 parK08_t300

theorem parK08_t302 :
    ∀ P ∈ ((aliveB UB07).drop 304).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 304 2 1 (by norm_num)
    parK08_s304 parK08_s305

theorem parK08_t303 :
    ∀ P ∈ ((aliveB UB07).drop 306).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 306 2 1 (by norm_num)
    parK08_s306 parK08_s307

theorem parK08_t304 :
    ∀ P ∈ ((aliveB UB07).drop 304).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 304 4 2 (by norm_num)
    parK08_t302 parK08_t303

theorem parK08_t305 :
    ∀ P ∈ ((aliveB UB07).drop 300).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 300 8 4 (by norm_num)
    parK08_t301 parK08_t304

theorem parK08_t306 :
    ∀ P ∈ ((aliveB UB07).drop 308).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 308 2 1 (by norm_num)
    parK08_s308 parK08_s309

theorem parK08_t307 :
    ∀ P ∈ ((aliveB UB07).drop 310).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 310 2 1 (by norm_num)
    parK08_s310 parK08_s311

theorem parK08_t308 :
    ∀ P ∈ ((aliveB UB07).drop 308).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 308 4 2 (by norm_num)
    parK08_t306 parK08_t307

theorem parK08_t309 :
    ∀ P ∈ ((aliveB UB07).drop 312).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 312 2 1 (by norm_num)
    parK08_s312 parK08_s313

theorem parK08_t310 :
    ∀ P ∈ ((aliveB UB07).drop 314).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 314 2 1 (by norm_num)
    parK08_s314 parK08_s315

theorem parK08_t311 :
    ∀ P ∈ ((aliveB UB07).drop 312).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 312 4 2 (by norm_num)
    parK08_t309 parK08_t310

theorem parK08_t312 :
    ∀ P ∈ ((aliveB UB07).drop 308).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 308 8 4 (by norm_num)
    parK08_t308 parK08_t311

theorem parK08_t313 :
    ∀ P ∈ ((aliveB UB07).drop 300).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 300 16 8 (by norm_num)
    parK08_t305 parK08_t312

theorem parK08_t314 :
    ∀ P ∈ ((aliveB UB07).drop 316).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 316 2 1 (by norm_num)
    parK08_s316 parK08_s317

theorem parK08_t315 :
    ∀ P ∈ ((aliveB UB07).drop 318).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 318 2 1 (by norm_num)
    parK08_s318 parK08_s319

theorem parK08_t316 :
    ∀ P ∈ ((aliveB UB07).drop 316).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 316 4 2 (by norm_num)
    parK08_t314 parK08_t315

theorem parK08_t317 :
    ∀ P ∈ ((aliveB UB07).drop 320).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 320 2 1 (by norm_num)
    parK08_s320 parK08_s321

theorem parK08_t318 :
    ∀ P ∈ ((aliveB UB07).drop 322).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 322 2 1 (by norm_num)
    parK08_s322 parK08_s323

theorem parK08_t319 :
    ∀ P ∈ ((aliveB UB07).drop 320).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 320 4 2 (by norm_num)
    parK08_t317 parK08_t318

theorem parK08_t320 :
    ∀ P ∈ ((aliveB UB07).drop 316).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 316 8 4 (by norm_num)
    parK08_t316 parK08_t319

theorem parK08_t321 :
    ∀ P ∈ ((aliveB UB07).drop 324).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 324 2 1 (by norm_num)
    parK08_s324 parK08_s325

theorem parK08_t322 :
    ∀ P ∈ ((aliveB UB07).drop 326).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 326 2 1 (by norm_num)
    parK08_s326 parK08_s327

theorem parK08_t323 :
    ∀ P ∈ ((aliveB UB07).drop 324).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 324 4 2 (by norm_num)
    parK08_t321 parK08_t322

theorem parK08_t324 :
    ∀ P ∈ ((aliveB UB07).drop 328).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 328 2 1 (by norm_num)
    parK08_s328 parK08_s329

theorem parK08_t325 :
    ∀ P ∈ ((aliveB UB07).drop 331).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 331 2 1 (by norm_num)
    parK08_s331 parK08_s332

theorem parK08_t326 :
    ∀ P ∈ ((aliveB UB07).drop 330).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 330 3 1 (by norm_num)
    parK08_s330 parK08_t325

theorem parK08_t327 :
    ∀ P ∈ ((aliveB UB07).drop 328).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 328 5 2 (by norm_num)
    parK08_t324 parK08_t326

theorem parK08_t328 :
    ∀ P ∈ ((aliveB UB07).drop 324).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 324 9 4 (by norm_num)
    parK08_t323 parK08_t327

theorem parK08_t329 :
    ∀ P ∈ ((aliveB UB07).drop 316).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 316 17 8 (by norm_num)
    parK08_t320 parK08_t328

theorem parK08_t330 :
    ∀ P ∈ ((aliveB UB07).drop 300).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 300 33 16 (by norm_num)
    parK08_t313 parK08_t329

theorem parK08_t331 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 66,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 66 33 (by norm_num)
    parK08_t298 parK08_t330

theorem parK08_t332 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 2 1 (by norm_num)
    parK08_s333 parK08_s334

theorem parK08_t333 :
    ∀ P ∈ ((aliveB UB07).drop 335).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 335 2 1 (by norm_num)
    parK08_s335 parK08_s336

theorem parK08_t334 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 4 2 (by norm_num)
    parK08_t332 parK08_t333

theorem parK08_t335 :
    ∀ P ∈ ((aliveB UB07).drop 337).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 337 2 1 (by norm_num)
    parK08_s337 parK08_s338

theorem parK08_t336 :
    ∀ P ∈ ((aliveB UB07).drop 339).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 339 2 1 (by norm_num)
    parK08_s339 parK08_s340

theorem parK08_t337 :
    ∀ P ∈ ((aliveB UB07).drop 337).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 337 4 2 (by norm_num)
    parK08_t335 parK08_t336

theorem parK08_t338 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 8 4 (by norm_num)
    parK08_t334 parK08_t337

theorem parK08_t339 :
    ∀ P ∈ ((aliveB UB07).drop 341).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 341 2 1 (by norm_num)
    parK08_s341 parK08_s342

theorem parK08_t340 :
    ∀ P ∈ ((aliveB UB07).drop 343).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 343 2 1 (by norm_num)
    parK08_s343 parK08_s344

theorem parK08_t341 :
    ∀ P ∈ ((aliveB UB07).drop 341).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 341 4 2 (by norm_num)
    parK08_t339 parK08_t340

theorem parK08_t342 :
    ∀ P ∈ ((aliveB UB07).drop 345).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 345 2 1 (by norm_num)
    parK08_s345 parK08_s346

theorem parK08_t343 :
    ∀ P ∈ ((aliveB UB07).drop 347).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 347 2 1 (by norm_num)
    parK08_s347 parK08_s348

theorem parK08_t344 :
    ∀ P ∈ ((aliveB UB07).drop 345).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 345 4 2 (by norm_num)
    parK08_t342 parK08_t343

theorem parK08_t345 :
    ∀ P ∈ ((aliveB UB07).drop 341).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 341 8 4 (by norm_num)
    parK08_t341 parK08_t344

theorem parK08_t346 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 16 8 (by norm_num)
    parK08_t338 parK08_t345

theorem parK08_t347 :
    ∀ P ∈ ((aliveB UB07).drop 349).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 349 2 1 (by norm_num)
    parK08_s349 parK08_s350

theorem parK08_t348 :
    ∀ P ∈ ((aliveB UB07).drop 351).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 351 2 1 (by norm_num)
    parK08_s351 parK08_s352

theorem parK08_t349 :
    ∀ P ∈ ((aliveB UB07).drop 349).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 349 4 2 (by norm_num)
    parK08_t347 parK08_t348

theorem parK08_t350 :
    ∀ P ∈ ((aliveB UB07).drop 353).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 353 2 1 (by norm_num)
    parK08_s353 parK08_s354

theorem parK08_t351 :
    ∀ P ∈ ((aliveB UB07).drop 355).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 355 2 1 (by norm_num)
    parK08_s355 parK08_s356

theorem parK08_t352 :
    ∀ P ∈ ((aliveB UB07).drop 353).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 353 4 2 (by norm_num)
    parK08_t350 parK08_t351

theorem parK08_t353 :
    ∀ P ∈ ((aliveB UB07).drop 349).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 349 8 4 (by norm_num)
    parK08_t349 parK08_t352

theorem parK08_t354 :
    ∀ P ∈ ((aliveB UB07).drop 357).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 357 2 1 (by norm_num)
    parK08_s357 parK08_s358

theorem parK08_t355 :
    ∀ P ∈ ((aliveB UB07).drop 359).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 359 2 1 (by norm_num)
    parK08_s359 parK08_s360

theorem parK08_t356 :
    ∀ P ∈ ((aliveB UB07).drop 357).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 357 4 2 (by norm_num)
    parK08_t354 parK08_t355

theorem parK08_t357 :
    ∀ P ∈ ((aliveB UB07).drop 361).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 361 2 1 (by norm_num)
    parK08_s361 parK08_s362

theorem parK08_t358 :
    ∀ P ∈ ((aliveB UB07).drop 364).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 364 2 1 (by norm_num)
    parK08_s364 parK08_s365

theorem parK08_t359 :
    ∀ P ∈ ((aliveB UB07).drop 363).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 363 3 1 (by norm_num)
    parK08_s363 parK08_t358

theorem parK08_t360 :
    ∀ P ∈ ((aliveB UB07).drop 361).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 361 5 2 (by norm_num)
    parK08_t357 parK08_t359

theorem parK08_t361 :
    ∀ P ∈ ((aliveB UB07).drop 357).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 357 9 4 (by norm_num)
    parK08_t356 parK08_t360

theorem parK08_t362 :
    ∀ P ∈ ((aliveB UB07).drop 349).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 349 17 8 (by norm_num)
    parK08_t353 parK08_t361

theorem parK08_t363 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 33 16 (by norm_num)
    parK08_t346 parK08_t362

theorem parK08_t364 :
    ∀ P ∈ ((aliveB UB07).drop 366).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 366 2 1 (by norm_num)
    parK08_s366 parK08_s367

theorem parK08_t365 :
    ∀ P ∈ ((aliveB UB07).drop 368).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 368 2 1 (by norm_num)
    parK08_s368 parK08_s369

theorem parK08_t366 :
    ∀ P ∈ ((aliveB UB07).drop 366).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 366 4 2 (by norm_num)
    parK08_t364 parK08_t365

theorem parK08_t367 :
    ∀ P ∈ ((aliveB UB07).drop 370).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 370 2 1 (by norm_num)
    parK08_s370 parK08_s371

theorem parK08_t368 :
    ∀ P ∈ ((aliveB UB07).drop 372).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 372 2 1 (by norm_num)
    parK08_s372 parK08_s373

theorem parK08_t369 :
    ∀ P ∈ ((aliveB UB07).drop 370).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 370 4 2 (by norm_num)
    parK08_t367 parK08_t368

theorem parK08_t370 :
    ∀ P ∈ ((aliveB UB07).drop 366).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 366 8 4 (by norm_num)
    parK08_t366 parK08_t369

theorem parK08_t371 :
    ∀ P ∈ ((aliveB UB07).drop 374).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 374 2 1 (by norm_num)
    parK08_s374 parK08_s375

theorem parK08_t372 :
    ∀ P ∈ ((aliveB UB07).drop 376).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 376 2 1 (by norm_num)
    parK08_s376 parK08_s377

theorem parK08_t373 :
    ∀ P ∈ ((aliveB UB07).drop 374).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 374 4 2 (by norm_num)
    parK08_t371 parK08_t372

theorem parK08_t374 :
    ∀ P ∈ ((aliveB UB07).drop 378).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 378 2 1 (by norm_num)
    parK08_s378 parK08_s379

theorem parK08_t375 :
    ∀ P ∈ ((aliveB UB07).drop 381).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 381 2 1 (by norm_num)
    parK08_s381 parK08_s382

theorem parK08_t376 :
    ∀ P ∈ ((aliveB UB07).drop 380).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 380 3 1 (by norm_num)
    parK08_s380 parK08_t375

theorem parK08_t377 :
    ∀ P ∈ ((aliveB UB07).drop 378).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 378 5 2 (by norm_num)
    parK08_t374 parK08_t376

theorem parK08_t378 :
    ∀ P ∈ ((aliveB UB07).drop 374).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 374 9 4 (by norm_num)
    parK08_t373 parK08_t377

theorem parK08_t379 :
    ∀ P ∈ ((aliveB UB07).drop 366).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 366 17 8 (by norm_num)
    parK08_t370 parK08_t378

theorem parK08_t380 :
    ∀ P ∈ ((aliveB UB07).drop 383).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 383 2 1 (by norm_num)
    parK08_s383 parK08_s384

theorem parK08_t381 :
    ∀ P ∈ ((aliveB UB07).drop 385).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 385 2 1 (by norm_num)
    parK08_s385 parK08_s386

theorem parK08_t382 :
    ∀ P ∈ ((aliveB UB07).drop 383).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 383 4 2 (by norm_num)
    parK08_t380 parK08_t381

theorem parK08_t383 :
    ∀ P ∈ ((aliveB UB07).drop 387).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 387 2 1 (by norm_num)
    parK08_s387 parK08_s388

theorem parK08_t384 :
    ∀ P ∈ ((aliveB UB07).drop 389).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 389 2 1 (by norm_num)
    parK08_s389 parK08_s390

theorem parK08_t385 :
    ∀ P ∈ ((aliveB UB07).drop 387).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 387 4 2 (by norm_num)
    parK08_t383 parK08_t384

theorem parK08_t386 :
    ∀ P ∈ ((aliveB UB07).drop 383).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 383 8 4 (by norm_num)
    parK08_t382 parK08_t385

theorem parK08_t387 :
    ∀ P ∈ ((aliveB UB07).drop 391).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 391 2 1 (by norm_num)
    parK08_s391 parK08_s392

theorem parK08_t388 :
    ∀ P ∈ ((aliveB UB07).drop 393).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 393 2 1 (by norm_num)
    parK08_s393 parK08_s394

theorem parK08_t389 :
    ∀ P ∈ ((aliveB UB07).drop 391).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 391 4 2 (by norm_num)
    parK08_t387 parK08_t388

theorem parK08_t390 :
    ∀ P ∈ ((aliveB UB07).drop 395).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 395 2 1 (by norm_num)
    parK08_s395 parK08_s396

theorem parK08_t391 :
    ∀ P ∈ ((aliveB UB07).drop 398).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 398 2 1 (by norm_num)
    parK08_s398 parK08_s399

theorem parK08_t392 :
    ∀ P ∈ ((aliveB UB07).drop 397).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 397 3 1 (by norm_num)
    parK08_s397 parK08_t391

theorem parK08_t393 :
    ∀ P ∈ ((aliveB UB07).drop 395).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 395 5 2 (by norm_num)
    parK08_t390 parK08_t392

theorem parK08_t394 :
    ∀ P ∈ ((aliveB UB07).drop 391).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 391 9 4 (by norm_num)
    parK08_t389 parK08_t393

theorem parK08_t395 :
    ∀ P ∈ ((aliveB UB07).drop 383).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 383 17 8 (by norm_num)
    parK08_t386 parK08_t394

theorem parK08_t396 :
    ∀ P ∈ ((aliveB UB07).drop 366).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 366 34 17 (by norm_num)
    parK08_t379 parK08_t395

theorem parK08_t397 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 67 33 (by norm_num)
    parK08_t363 parK08_t396

theorem parK08_t398 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 133,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 133 66 (by norm_num)
    parK08_t331 parK08_t397

theorem parK08_t399 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 2 1 (by norm_num)
    parK08_s400 parK08_s401

theorem parK08_t400 :
    ∀ P ∈ ((aliveB UB07).drop 402).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 402 2 1 (by norm_num)
    parK08_s402 parK08_s403

theorem parK08_t401 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 4 2 (by norm_num)
    parK08_t399 parK08_t400

theorem parK08_t402 :
    ∀ P ∈ ((aliveB UB07).drop 404).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 404 2 1 (by norm_num)
    parK08_s404 parK08_s405

theorem parK08_t403 :
    ∀ P ∈ ((aliveB UB07).drop 406).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 406 2 1 (by norm_num)
    parK08_s406 parK08_s407

theorem parK08_t404 :
    ∀ P ∈ ((aliveB UB07).drop 404).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 404 4 2 (by norm_num)
    parK08_t402 parK08_t403

theorem parK08_t405 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 8 4 (by norm_num)
    parK08_t401 parK08_t404

theorem parK08_t406 :
    ∀ P ∈ ((aliveB UB07).drop 408).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 408 2 1 (by norm_num)
    parK08_s408 parK08_s409

theorem parK08_t407 :
    ∀ P ∈ ((aliveB UB07).drop 410).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 410 2 1 (by norm_num)
    parK08_s410 parK08_s411

theorem parK08_t408 :
    ∀ P ∈ ((aliveB UB07).drop 408).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 408 4 2 (by norm_num)
    parK08_t406 parK08_t407

theorem parK08_t409 :
    ∀ P ∈ ((aliveB UB07).drop 412).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 412 2 1 (by norm_num)
    parK08_s412 parK08_s413

theorem parK08_t410 :
    ∀ P ∈ ((aliveB UB07).drop 414).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 414 2 1 (by norm_num)
    parK08_s414 parK08_s415

theorem parK08_t411 :
    ∀ P ∈ ((aliveB UB07).drop 412).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 412 4 2 (by norm_num)
    parK08_t409 parK08_t410

theorem parK08_t412 :
    ∀ P ∈ ((aliveB UB07).drop 408).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 408 8 4 (by norm_num)
    parK08_t408 parK08_t411

theorem parK08_t413 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 16 8 (by norm_num)
    parK08_t405 parK08_t412

theorem parK08_t414 :
    ∀ P ∈ ((aliveB UB07).drop 416).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 416 2 1 (by norm_num)
    parK08_s416 parK08_s417

theorem parK08_t415 :
    ∀ P ∈ ((aliveB UB07).drop 418).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 418 2 1 (by norm_num)
    parK08_s418 parK08_s419

theorem parK08_t416 :
    ∀ P ∈ ((aliveB UB07).drop 416).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 416 4 2 (by norm_num)
    parK08_t414 parK08_t415

theorem parK08_t417 :
    ∀ P ∈ ((aliveB UB07).drop 420).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 420 2 1 (by norm_num)
    parK08_s420 parK08_s421

theorem parK08_t418 :
    ∀ P ∈ ((aliveB UB07).drop 422).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 422 2 1 (by norm_num)
    parK08_s422 parK08_s423

theorem parK08_t419 :
    ∀ P ∈ ((aliveB UB07).drop 420).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 420 4 2 (by norm_num)
    parK08_t417 parK08_t418

theorem parK08_t420 :
    ∀ P ∈ ((aliveB UB07).drop 416).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 416 8 4 (by norm_num)
    parK08_t416 parK08_t419

theorem parK08_t421 :
    ∀ P ∈ ((aliveB UB07).drop 424).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 424 2 1 (by norm_num)
    parK08_s424 parK08_s425

theorem parK08_t422 :
    ∀ P ∈ ((aliveB UB07).drop 426).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 426 2 1 (by norm_num)
    parK08_s426 parK08_s427

theorem parK08_t423 :
    ∀ P ∈ ((aliveB UB07).drop 424).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 424 4 2 (by norm_num)
    parK08_t421 parK08_t422

theorem parK08_t424 :
    ∀ P ∈ ((aliveB UB07).drop 428).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 428 2 1 (by norm_num)
    parK08_s428 parK08_s429

theorem parK08_t425 :
    ∀ P ∈ ((aliveB UB07).drop 431).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 431 2 1 (by norm_num)
    parK08_s431 parK08_s432

theorem parK08_t426 :
    ∀ P ∈ ((aliveB UB07).drop 430).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 430 3 1 (by norm_num)
    parK08_s430 parK08_t425

theorem parK08_t427 :
    ∀ P ∈ ((aliveB UB07).drop 428).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 428 5 2 (by norm_num)
    parK08_t424 parK08_t426

theorem parK08_t428 :
    ∀ P ∈ ((aliveB UB07).drop 424).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 424 9 4 (by norm_num)
    parK08_t423 parK08_t427

theorem parK08_t429 :
    ∀ P ∈ ((aliveB UB07).drop 416).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 416 17 8 (by norm_num)
    parK08_t420 parK08_t428

theorem parK08_t430 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 33 16 (by norm_num)
    parK08_t413 parK08_t429

theorem parK08_t431 :
    ∀ P ∈ ((aliveB UB07).drop 433).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 433 2 1 (by norm_num)
    parK08_s433 parK08_s434

theorem parK08_t432 :
    ∀ P ∈ ((aliveB UB07).drop 435).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 435 2 1 (by norm_num)
    parK08_s435 parK08_s436

theorem parK08_t433 :
    ∀ P ∈ ((aliveB UB07).drop 433).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 433 4 2 (by norm_num)
    parK08_t431 parK08_t432

theorem parK08_t434 :
    ∀ P ∈ ((aliveB UB07).drop 437).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 437 2 1 (by norm_num)
    parK08_s437 parK08_s438

theorem parK08_t435 :
    ∀ P ∈ ((aliveB UB07).drop 439).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 439 2 1 (by norm_num)
    parK08_s439 parK08_s440

theorem parK08_t436 :
    ∀ P ∈ ((aliveB UB07).drop 437).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 437 4 2 (by norm_num)
    parK08_t434 parK08_t435

theorem parK08_t437 :
    ∀ P ∈ ((aliveB UB07).drop 433).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 433 8 4 (by norm_num)
    parK08_t433 parK08_t436

theorem parK08_t438 :
    ∀ P ∈ ((aliveB UB07).drop 441).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 441 2 1 (by norm_num)
    parK08_s441 parK08_s442

theorem parK08_t439 :
    ∀ P ∈ ((aliveB UB07).drop 443).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 443 2 1 (by norm_num)
    parK08_s443 parK08_s444

theorem parK08_t440 :
    ∀ P ∈ ((aliveB UB07).drop 441).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 441 4 2 (by norm_num)
    parK08_t438 parK08_t439

theorem parK08_t441 :
    ∀ P ∈ ((aliveB UB07).drop 445).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 445 2 1 (by norm_num)
    parK08_s445 parK08_s446

theorem parK08_t442 :
    ∀ P ∈ ((aliveB UB07).drop 448).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 448 2 1 (by norm_num)
    parK08_s448 parK08_s449

theorem parK08_t443 :
    ∀ P ∈ ((aliveB UB07).drop 447).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 447 3 1 (by norm_num)
    parK08_s447 parK08_t442

theorem parK08_t444 :
    ∀ P ∈ ((aliveB UB07).drop 445).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 445 5 2 (by norm_num)
    parK08_t441 parK08_t443

theorem parK08_t445 :
    ∀ P ∈ ((aliveB UB07).drop 441).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 441 9 4 (by norm_num)
    parK08_t440 parK08_t444

theorem parK08_t446 :
    ∀ P ∈ ((aliveB UB07).drop 433).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 433 17 8 (by norm_num)
    parK08_t437 parK08_t445

theorem parK08_t447 :
    ∀ P ∈ ((aliveB UB07).drop 450).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 450 2 1 (by norm_num)
    parK08_s450 parK08_s451

theorem parK08_t448 :
    ∀ P ∈ ((aliveB UB07).drop 452).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 452 2 1 (by norm_num)
    parK08_s452 parK08_s453

theorem parK08_t449 :
    ∀ P ∈ ((aliveB UB07).drop 450).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 450 4 2 (by norm_num)
    parK08_t447 parK08_t448

theorem parK08_t450 :
    ∀ P ∈ ((aliveB UB07).drop 454).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 454 2 1 (by norm_num)
    parK08_s454 parK08_s455

theorem parK08_t451 :
    ∀ P ∈ ((aliveB UB07).drop 456).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 456 2 1 (by norm_num)
    parK08_s456 parK08_s457

theorem parK08_t452 :
    ∀ P ∈ ((aliveB UB07).drop 454).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 454 4 2 (by norm_num)
    parK08_t450 parK08_t451

theorem parK08_t453 :
    ∀ P ∈ ((aliveB UB07).drop 450).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 450 8 4 (by norm_num)
    parK08_t449 parK08_t452

theorem parK08_t454 :
    ∀ P ∈ ((aliveB UB07).drop 458).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 458 2 1 (by norm_num)
    parK08_s458 parK08_s459

theorem parK08_t455 :
    ∀ P ∈ ((aliveB UB07).drop 460).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 460 2 1 (by norm_num)
    parK08_s460 parK08_s461

theorem parK08_t456 :
    ∀ P ∈ ((aliveB UB07).drop 458).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 458 4 2 (by norm_num)
    parK08_t454 parK08_t455

theorem parK08_t457 :
    ∀ P ∈ ((aliveB UB07).drop 462).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 462 2 1 (by norm_num)
    parK08_s462 parK08_s463

theorem parK08_t458 :
    ∀ P ∈ ((aliveB UB07).drop 465).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 465 2 1 (by norm_num)
    parK08_s465 parK08_s466

theorem parK08_t459 :
    ∀ P ∈ ((aliveB UB07).drop 464).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 464 3 1 (by norm_num)
    parK08_s464 parK08_t458

theorem parK08_t460 :
    ∀ P ∈ ((aliveB UB07).drop 462).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 462 5 2 (by norm_num)
    parK08_t457 parK08_t459

theorem parK08_t461 :
    ∀ P ∈ ((aliveB UB07).drop 458).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 458 9 4 (by norm_num)
    parK08_t456 parK08_t460

theorem parK08_t462 :
    ∀ P ∈ ((aliveB UB07).drop 450).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 450 17 8 (by norm_num)
    parK08_t453 parK08_t461

theorem parK08_t463 :
    ∀ P ∈ ((aliveB UB07).drop 433).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 433 34 17 (by norm_num)
    parK08_t446 parK08_t462

theorem parK08_t464 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 67 33 (by norm_num)
    parK08_t430 parK08_t463

theorem parK08_t465 :
    ∀ P ∈ ((aliveB UB07).drop 467).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 467 2 1 (by norm_num)
    parK08_s467 parK08_s468

theorem parK08_t466 :
    ∀ P ∈ ((aliveB UB07).drop 469).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 469 2 1 (by norm_num)
    parK08_s469 parK08_s470

theorem parK08_t467 :
    ∀ P ∈ ((aliveB UB07).drop 467).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 467 4 2 (by norm_num)
    parK08_t465 parK08_t466

theorem parK08_t468 :
    ∀ P ∈ ((aliveB UB07).drop 471).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 471 2 1 (by norm_num)
    parK08_s471 parK08_s472

theorem parK08_t469 :
    ∀ P ∈ ((aliveB UB07).drop 473).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 473 2 1 (by norm_num)
    parK08_s473 parK08_s474

theorem parK08_t470 :
    ∀ P ∈ ((aliveB UB07).drop 471).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 471 4 2 (by norm_num)
    parK08_t468 parK08_t469

theorem parK08_t471 :
    ∀ P ∈ ((aliveB UB07).drop 467).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 467 8 4 (by norm_num)
    parK08_t467 parK08_t470

theorem parK08_t472 :
    ∀ P ∈ ((aliveB UB07).drop 475).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 475 2 1 (by norm_num)
    parK08_s475 parK08_s476

theorem parK08_t473 :
    ∀ P ∈ ((aliveB UB07).drop 477).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 477 2 1 (by norm_num)
    parK08_s477 parK08_s478

theorem parK08_t474 :
    ∀ P ∈ ((aliveB UB07).drop 475).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 475 4 2 (by norm_num)
    parK08_t472 parK08_t473

theorem parK08_t475 :
    ∀ P ∈ ((aliveB UB07).drop 479).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 479 2 1 (by norm_num)
    parK08_s479 parK08_s480

theorem parK08_t476 :
    ∀ P ∈ ((aliveB UB07).drop 481).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 481 2 1 (by norm_num)
    parK08_s481 parK08_s482

theorem parK08_t477 :
    ∀ P ∈ ((aliveB UB07).drop 479).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 479 4 2 (by norm_num)
    parK08_t475 parK08_t476

theorem parK08_t478 :
    ∀ P ∈ ((aliveB UB07).drop 475).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 475 8 4 (by norm_num)
    parK08_t474 parK08_t477

theorem parK08_t479 :
    ∀ P ∈ ((aliveB UB07).drop 467).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 467 16 8 (by norm_num)
    parK08_t471 parK08_t478

theorem parK08_t480 :
    ∀ P ∈ ((aliveB UB07).drop 483).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 483 2 1 (by norm_num)
    parK08_s483 parK08_s484

theorem parK08_t481 :
    ∀ P ∈ ((aliveB UB07).drop 485).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 485 2 1 (by norm_num)
    parK08_s485 parK08_s486

theorem parK08_t482 :
    ∀ P ∈ ((aliveB UB07).drop 483).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 483 4 2 (by norm_num)
    parK08_t480 parK08_t481

theorem parK08_t483 :
    ∀ P ∈ ((aliveB UB07).drop 487).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 487 2 1 (by norm_num)
    parK08_s487 parK08_s488

theorem parK08_t484 :
    ∀ P ∈ ((aliveB UB07).drop 489).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 489 2 1 (by norm_num)
    parK08_s489 parK08_s490

theorem parK08_t485 :
    ∀ P ∈ ((aliveB UB07).drop 487).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 487 4 2 (by norm_num)
    parK08_t483 parK08_t484

theorem parK08_t486 :
    ∀ P ∈ ((aliveB UB07).drop 483).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 483 8 4 (by norm_num)
    parK08_t482 parK08_t485

theorem parK08_t487 :
    ∀ P ∈ ((aliveB UB07).drop 491).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 491 2 1 (by norm_num)
    parK08_s491 parK08_s492

theorem parK08_t488 :
    ∀ P ∈ ((aliveB UB07).drop 493).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 493 2 1 (by norm_num)
    parK08_s493 parK08_s494

theorem parK08_t489 :
    ∀ P ∈ ((aliveB UB07).drop 491).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 491 4 2 (by norm_num)
    parK08_t487 parK08_t488

theorem parK08_t490 :
    ∀ P ∈ ((aliveB UB07).drop 495).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 495 2 1 (by norm_num)
    parK08_s495 parK08_s496

theorem parK08_t491 :
    ∀ P ∈ ((aliveB UB07).drop 498).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 498 2 1 (by norm_num)
    parK08_s498 parK08_s499

theorem parK08_t492 :
    ∀ P ∈ ((aliveB UB07).drop 497).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 497 3 1 (by norm_num)
    parK08_s497 parK08_t491

theorem parK08_t493 :
    ∀ P ∈ ((aliveB UB07).drop 495).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 495 5 2 (by norm_num)
    parK08_t490 parK08_t492

theorem parK08_t494 :
    ∀ P ∈ ((aliveB UB07).drop 491).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 491 9 4 (by norm_num)
    parK08_t489 parK08_t493

theorem parK08_t495 :
    ∀ P ∈ ((aliveB UB07).drop 483).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 483 17 8 (by norm_num)
    parK08_t486 parK08_t494

theorem parK08_t496 :
    ∀ P ∈ ((aliveB UB07).drop 467).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 467 33 16 (by norm_num)
    parK08_t479 parK08_t495

theorem parK08_t497 :
    ∀ P ∈ ((aliveB UB07).drop 500).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 500 2 1 (by norm_num)
    parK08_s500 parK08_s501

theorem parK08_t498 :
    ∀ P ∈ ((aliveB UB07).drop 502).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 502 2 1 (by norm_num)
    parK08_s502 parK08_s503

theorem parK08_t499 :
    ∀ P ∈ ((aliveB UB07).drop 500).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 500 4 2 (by norm_num)
    parK08_t497 parK08_t498

theorem parK08_t500 :
    ∀ P ∈ ((aliveB UB07).drop 504).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 504 2 1 (by norm_num)
    parK08_s504 parK08_s505

theorem parK08_t501 :
    ∀ P ∈ ((aliveB UB07).drop 506).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 506 2 1 (by norm_num)
    parK08_s506 parK08_s507

theorem parK08_t502 :
    ∀ P ∈ ((aliveB UB07).drop 504).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 504 4 2 (by norm_num)
    parK08_t500 parK08_t501

theorem parK08_t503 :
    ∀ P ∈ ((aliveB UB07).drop 500).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 500 8 4 (by norm_num)
    parK08_t499 parK08_t502

theorem parK08_t504 :
    ∀ P ∈ ((aliveB UB07).drop 508).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 508 2 1 (by norm_num)
    parK08_s508 parK08_s509

theorem parK08_t505 :
    ∀ P ∈ ((aliveB UB07).drop 510).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 510 2 1 (by norm_num)
    parK08_s510 parK08_s511

theorem parK08_t506 :
    ∀ P ∈ ((aliveB UB07).drop 508).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 508 4 2 (by norm_num)
    parK08_t504 parK08_t505

theorem parK08_t507 :
    ∀ P ∈ ((aliveB UB07).drop 512).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 512 2 1 (by norm_num)
    parK08_s512 parK08_s513

theorem parK08_t508 :
    ∀ P ∈ ((aliveB UB07).drop 515).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 515 2 1 (by norm_num)
    parK08_s515 parK08_s516

theorem parK08_t509 :
    ∀ P ∈ ((aliveB UB07).drop 514).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 514 3 1 (by norm_num)
    parK08_s514 parK08_t508

theorem parK08_t510 :
    ∀ P ∈ ((aliveB UB07).drop 512).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 512 5 2 (by norm_num)
    parK08_t507 parK08_t509

theorem parK08_t511 :
    ∀ P ∈ ((aliveB UB07).drop 508).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 508 9 4 (by norm_num)
    parK08_t506 parK08_t510

theorem parK08_t512 :
    ∀ P ∈ ((aliveB UB07).drop 500).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 500 17 8 (by norm_num)
    parK08_t503 parK08_t511

theorem parK08_t513 :
    ∀ P ∈ ((aliveB UB07).drop 517).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 517 2 1 (by norm_num)
    parK08_s517 parK08_s518

theorem parK08_t514 :
    ∀ P ∈ ((aliveB UB07).drop 519).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 519 2 1 (by norm_num)
    parK08_s519 parK08_s520

theorem parK08_t515 :
    ∀ P ∈ ((aliveB UB07).drop 517).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 517 4 2 (by norm_num)
    parK08_t513 parK08_t514

theorem parK08_t516 :
    ∀ P ∈ ((aliveB UB07).drop 521).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 521 2 1 (by norm_num)
    parK08_s521 parK08_s522

theorem parK08_t517 :
    ∀ P ∈ ((aliveB UB07).drop 523).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 523 2 1 (by norm_num)
    parK08_s523 parK08_s524

theorem parK08_t518 :
    ∀ P ∈ ((aliveB UB07).drop 521).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 521 4 2 (by norm_num)
    parK08_t516 parK08_t517

theorem parK08_t519 :
    ∀ P ∈ ((aliveB UB07).drop 517).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 517 8 4 (by norm_num)
    parK08_t515 parK08_t518

theorem parK08_t520 :
    ∀ P ∈ ((aliveB UB07).drop 525).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 525 2 1 (by norm_num)
    parK08_s525 parK08_s526

theorem parK08_t521 :
    ∀ P ∈ ((aliveB UB07).drop 527).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 527 2 1 (by norm_num)
    parK08_s527 parK08_s528

theorem parK08_t522 :
    ∀ P ∈ ((aliveB UB07).drop 525).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 525 4 2 (by norm_num)
    parK08_t520 parK08_t521

theorem parK08_t523 :
    ∀ P ∈ ((aliveB UB07).drop 529).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 529 2 1 (by norm_num)
    parK08_s529 parK08_s530

theorem parK08_t524 :
    ∀ P ∈ ((aliveB UB07).drop 532).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 532 2 1 (by norm_num)
    parK08_s532 parK08_s533

theorem parK08_t525 :
    ∀ P ∈ ((aliveB UB07).drop 531).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 531 3 1 (by norm_num)
    parK08_s531 parK08_t524

theorem parK08_t526 :
    ∀ P ∈ ((aliveB UB07).drop 529).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 529 5 2 (by norm_num)
    parK08_t523 parK08_t525

theorem parK08_t527 :
    ∀ P ∈ ((aliveB UB07).drop 525).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 525 9 4 (by norm_num)
    parK08_t522 parK08_t526

theorem parK08_t528 :
    ∀ P ∈ ((aliveB UB07).drop 517).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 517 17 8 (by norm_num)
    parK08_t519 parK08_t527

theorem parK08_t529 :
    ∀ P ∈ ((aliveB UB07).drop 500).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 500 34 17 (by norm_num)
    parK08_t512 parK08_t528

theorem parK08_t530 :
    ∀ P ∈ ((aliveB UB07).drop 467).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 467 67 33 (by norm_num)
    parK08_t496 parK08_t529

theorem parK08_t531 :
    ∀ P ∈ ((aliveB UB07).drop 400).take 134,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 400 134 67 (by norm_num)
    parK08_t464 parK08_t530

theorem parK08_t532 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 267,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 267 133 (by norm_num)
    parK08_t398 parK08_t531

theorem parK08_t533 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 534,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 534 267 (by norm_num)
    parK08_t266 parK08_t532

theorem parK08_t534 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 2 1 (by norm_num)
    parK08_s534 parK08_s535

theorem parK08_t535 :
    ∀ P ∈ ((aliveB UB07).drop 536).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 536 2 1 (by norm_num)
    parK08_s536 parK08_s537

theorem parK08_t536 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 4 2 (by norm_num)
    parK08_t534 parK08_t535

theorem parK08_t537 :
    ∀ P ∈ ((aliveB UB07).drop 538).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 538 2 1 (by norm_num)
    parK08_s538 parK08_s539

theorem parK08_t538 :
    ∀ P ∈ ((aliveB UB07).drop 540).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 540 2 1 (by norm_num)
    parK08_s540 parK08_s541

theorem parK08_t539 :
    ∀ P ∈ ((aliveB UB07).drop 538).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 538 4 2 (by norm_num)
    parK08_t537 parK08_t538

theorem parK08_t540 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 8 4 (by norm_num)
    parK08_t536 parK08_t539

theorem parK08_t541 :
    ∀ P ∈ ((aliveB UB07).drop 542).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 542 2 1 (by norm_num)
    parK08_s542 parK08_s543

theorem parK08_t542 :
    ∀ P ∈ ((aliveB UB07).drop 544).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 544 2 1 (by norm_num)
    parK08_s544 parK08_s545

theorem parK08_t543 :
    ∀ P ∈ ((aliveB UB07).drop 542).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 542 4 2 (by norm_num)
    parK08_t541 parK08_t542

theorem parK08_t544 :
    ∀ P ∈ ((aliveB UB07).drop 546).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 546 2 1 (by norm_num)
    parK08_s546 parK08_s547

theorem parK08_t545 :
    ∀ P ∈ ((aliveB UB07).drop 548).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 548 2 1 (by norm_num)
    parK08_s548 parK08_s549

theorem parK08_t546 :
    ∀ P ∈ ((aliveB UB07).drop 546).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 546 4 2 (by norm_num)
    parK08_t544 parK08_t545

theorem parK08_t547 :
    ∀ P ∈ ((aliveB UB07).drop 542).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 542 8 4 (by norm_num)
    parK08_t543 parK08_t546

theorem parK08_t548 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 16 8 (by norm_num)
    parK08_t540 parK08_t547

theorem parK08_t549 :
    ∀ P ∈ ((aliveB UB07).drop 550).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 550 2 1 (by norm_num)
    parK08_s550 parK08_s551

theorem parK08_t550 :
    ∀ P ∈ ((aliveB UB07).drop 552).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 552 2 1 (by norm_num)
    parK08_s552 parK08_s553

theorem parK08_t551 :
    ∀ P ∈ ((aliveB UB07).drop 550).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 550 4 2 (by norm_num)
    parK08_t549 parK08_t550

theorem parK08_t552 :
    ∀ P ∈ ((aliveB UB07).drop 554).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 554 2 1 (by norm_num)
    parK08_s554 parK08_s555

theorem parK08_t553 :
    ∀ P ∈ ((aliveB UB07).drop 556).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 556 2 1 (by norm_num)
    parK08_s556 parK08_s557

theorem parK08_t554 :
    ∀ P ∈ ((aliveB UB07).drop 554).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 554 4 2 (by norm_num)
    parK08_t552 parK08_t553

theorem parK08_t555 :
    ∀ P ∈ ((aliveB UB07).drop 550).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 550 8 4 (by norm_num)
    parK08_t551 parK08_t554

theorem parK08_t556 :
    ∀ P ∈ ((aliveB UB07).drop 558).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 558 2 1 (by norm_num)
    parK08_s558 parK08_s559

theorem parK08_t557 :
    ∀ P ∈ ((aliveB UB07).drop 560).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 560 2 1 (by norm_num)
    parK08_s560 parK08_s561

theorem parK08_t558 :
    ∀ P ∈ ((aliveB UB07).drop 558).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 558 4 2 (by norm_num)
    parK08_t556 parK08_t557

theorem parK08_t559 :
    ∀ P ∈ ((aliveB UB07).drop 562).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 562 2 1 (by norm_num)
    parK08_s562 parK08_s563

theorem parK08_t560 :
    ∀ P ∈ ((aliveB UB07).drop 565).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 565 2 1 (by norm_num)
    parK08_s565 parK08_s566

theorem parK08_t561 :
    ∀ P ∈ ((aliveB UB07).drop 564).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 564 3 1 (by norm_num)
    parK08_s564 parK08_t560

theorem parK08_t562 :
    ∀ P ∈ ((aliveB UB07).drop 562).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 562 5 2 (by norm_num)
    parK08_t559 parK08_t561

theorem parK08_t563 :
    ∀ P ∈ ((aliveB UB07).drop 558).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 558 9 4 (by norm_num)
    parK08_t558 parK08_t562

theorem parK08_t564 :
    ∀ P ∈ ((aliveB UB07).drop 550).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 550 17 8 (by norm_num)
    parK08_t555 parK08_t563

theorem parK08_t565 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 33 16 (by norm_num)
    parK08_t548 parK08_t564

theorem parK08_t566 :
    ∀ P ∈ ((aliveB UB07).drop 567).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 567 2 1 (by norm_num)
    parK08_s567 parK08_s568

theorem parK08_t567 :
    ∀ P ∈ ((aliveB UB07).drop 569).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 569 2 1 (by norm_num)
    parK08_s569 parK08_s570

theorem parK08_t568 :
    ∀ P ∈ ((aliveB UB07).drop 567).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 567 4 2 (by norm_num)
    parK08_t566 parK08_t567

theorem parK08_t569 :
    ∀ P ∈ ((aliveB UB07).drop 571).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 571 2 1 (by norm_num)
    parK08_s571 parK08_s572

theorem parK08_t570 :
    ∀ P ∈ ((aliveB UB07).drop 573).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 573 2 1 (by norm_num)
    parK08_s573 parK08_s574

theorem parK08_t571 :
    ∀ P ∈ ((aliveB UB07).drop 571).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 571 4 2 (by norm_num)
    parK08_t569 parK08_t570

theorem parK08_t572 :
    ∀ P ∈ ((aliveB UB07).drop 567).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 567 8 4 (by norm_num)
    parK08_t568 parK08_t571

theorem parK08_t573 :
    ∀ P ∈ ((aliveB UB07).drop 575).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 575 2 1 (by norm_num)
    parK08_s575 parK08_s576

theorem parK08_t574 :
    ∀ P ∈ ((aliveB UB07).drop 577).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 577 2 1 (by norm_num)
    parK08_s577 parK08_s578

theorem parK08_t575 :
    ∀ P ∈ ((aliveB UB07).drop 575).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 575 4 2 (by norm_num)
    parK08_t573 parK08_t574

theorem parK08_t576 :
    ∀ P ∈ ((aliveB UB07).drop 579).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 579 2 1 (by norm_num)
    parK08_s579 parK08_s580

theorem parK08_t577 :
    ∀ P ∈ ((aliveB UB07).drop 581).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 581 2 1 (by norm_num)
    parK08_s581 parK08_s582

theorem parK08_t578 :
    ∀ P ∈ ((aliveB UB07).drop 579).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 579 4 2 (by norm_num)
    parK08_t576 parK08_t577

theorem parK08_t579 :
    ∀ P ∈ ((aliveB UB07).drop 575).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 575 8 4 (by norm_num)
    parK08_t575 parK08_t578

theorem parK08_t580 :
    ∀ P ∈ ((aliveB UB07).drop 567).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 567 16 8 (by norm_num)
    parK08_t572 parK08_t579

theorem parK08_t581 :
    ∀ P ∈ ((aliveB UB07).drop 583).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 583 2 1 (by norm_num)
    parK08_s583 parK08_s584

theorem parK08_t582 :
    ∀ P ∈ ((aliveB UB07).drop 585).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 585 2 1 (by norm_num)
    parK08_s585 parK08_s586

theorem parK08_t583 :
    ∀ P ∈ ((aliveB UB07).drop 583).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 583 4 2 (by norm_num)
    parK08_t581 parK08_t582

theorem parK08_t584 :
    ∀ P ∈ ((aliveB UB07).drop 587).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 587 2 1 (by norm_num)
    parK08_s587 parK08_s588

theorem parK08_t585 :
    ∀ P ∈ ((aliveB UB07).drop 589).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 589 2 1 (by norm_num)
    parK08_s589 parK08_s590

theorem parK08_t586 :
    ∀ P ∈ ((aliveB UB07).drop 587).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 587 4 2 (by norm_num)
    parK08_t584 parK08_t585

theorem parK08_t587 :
    ∀ P ∈ ((aliveB UB07).drop 583).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 583 8 4 (by norm_num)
    parK08_t583 parK08_t586

theorem parK08_t588 :
    ∀ P ∈ ((aliveB UB07).drop 591).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 591 2 1 (by norm_num)
    parK08_s591 parK08_s592

theorem parK08_t589 :
    ∀ P ∈ ((aliveB UB07).drop 593).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 593 2 1 (by norm_num)
    parK08_s593 parK08_s594

theorem parK08_t590 :
    ∀ P ∈ ((aliveB UB07).drop 591).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 591 4 2 (by norm_num)
    parK08_t588 parK08_t589

theorem parK08_t591 :
    ∀ P ∈ ((aliveB UB07).drop 595).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 595 2 1 (by norm_num)
    parK08_s595 parK08_s596

theorem parK08_t592 :
    ∀ P ∈ ((aliveB UB07).drop 598).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 598 2 1 (by norm_num)
    parK08_s598 parK08_s599

theorem parK08_t593 :
    ∀ P ∈ ((aliveB UB07).drop 597).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 597 3 1 (by norm_num)
    parK08_s597 parK08_t592

theorem parK08_t594 :
    ∀ P ∈ ((aliveB UB07).drop 595).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 595 5 2 (by norm_num)
    parK08_t591 parK08_t593

theorem parK08_t595 :
    ∀ P ∈ ((aliveB UB07).drop 591).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 591 9 4 (by norm_num)
    parK08_t590 parK08_t594

theorem parK08_t596 :
    ∀ P ∈ ((aliveB UB07).drop 583).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 583 17 8 (by norm_num)
    parK08_t587 parK08_t595

theorem parK08_t597 :
    ∀ P ∈ ((aliveB UB07).drop 567).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 567 33 16 (by norm_num)
    parK08_t580 parK08_t596

theorem parK08_t598 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 66,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 66 33 (by norm_num)
    parK08_t565 parK08_t597

theorem parK08_t599 :
    ∀ P ∈ ((aliveB UB07).drop 600).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 600 2 1 (by norm_num)
    parK08_s600 parK08_s601

theorem parK08_t600 :
    ∀ P ∈ ((aliveB UB07).drop 602).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 602 2 1 (by norm_num)
    parK08_s602 parK08_s603

theorem parK08_t601 :
    ∀ P ∈ ((aliveB UB07).drop 600).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 600 4 2 (by norm_num)
    parK08_t599 parK08_t600

theorem parK08_t602 :
    ∀ P ∈ ((aliveB UB07).drop 604).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 604 2 1 (by norm_num)
    parK08_s604 parK08_s605

theorem parK08_t603 :
    ∀ P ∈ ((aliveB UB07).drop 606).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 606 2 1 (by norm_num)
    parK08_s606 parK08_s607

theorem parK08_t604 :
    ∀ P ∈ ((aliveB UB07).drop 604).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 604 4 2 (by norm_num)
    parK08_t602 parK08_t603

theorem parK08_t605 :
    ∀ P ∈ ((aliveB UB07).drop 600).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 600 8 4 (by norm_num)
    parK08_t601 parK08_t604

theorem parK08_t606 :
    ∀ P ∈ ((aliveB UB07).drop 608).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 608 2 1 (by norm_num)
    parK08_s608 parK08_s609

theorem parK08_t607 :
    ∀ P ∈ ((aliveB UB07).drop 610).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 610 2 1 (by norm_num)
    parK08_s610 parK08_s611

theorem parK08_t608 :
    ∀ P ∈ ((aliveB UB07).drop 608).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 608 4 2 (by norm_num)
    parK08_t606 parK08_t607

theorem parK08_t609 :
    ∀ P ∈ ((aliveB UB07).drop 612).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 612 2 1 (by norm_num)
    parK08_s612 parK08_s613

theorem parK08_t610 :
    ∀ P ∈ ((aliveB UB07).drop 614).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 614 2 1 (by norm_num)
    parK08_s614 parK08_s615

theorem parK08_t611 :
    ∀ P ∈ ((aliveB UB07).drop 612).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 612 4 2 (by norm_num)
    parK08_t609 parK08_t610

theorem parK08_t612 :
    ∀ P ∈ ((aliveB UB07).drop 608).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 608 8 4 (by norm_num)
    parK08_t608 parK08_t611

theorem parK08_t613 :
    ∀ P ∈ ((aliveB UB07).drop 600).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 600 16 8 (by norm_num)
    parK08_t605 parK08_t612

theorem parK08_t614 :
    ∀ P ∈ ((aliveB UB07).drop 616).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 616 2 1 (by norm_num)
    parK08_s616 parK08_s617

theorem parK08_t615 :
    ∀ P ∈ ((aliveB UB07).drop 618).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 618 2 1 (by norm_num)
    parK08_s618 parK08_s619

theorem parK08_t616 :
    ∀ P ∈ ((aliveB UB07).drop 616).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 616 4 2 (by norm_num)
    parK08_t614 parK08_t615

theorem parK08_t617 :
    ∀ P ∈ ((aliveB UB07).drop 620).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 620 2 1 (by norm_num)
    parK08_s620 parK08_s621

theorem parK08_t618 :
    ∀ P ∈ ((aliveB UB07).drop 622).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 622 2 1 (by norm_num)
    parK08_s622 parK08_s623

theorem parK08_t619 :
    ∀ P ∈ ((aliveB UB07).drop 620).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 620 4 2 (by norm_num)
    parK08_t617 parK08_t618

theorem parK08_t620 :
    ∀ P ∈ ((aliveB UB07).drop 616).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 616 8 4 (by norm_num)
    parK08_t616 parK08_t619

theorem parK08_t621 :
    ∀ P ∈ ((aliveB UB07).drop 624).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 624 2 1 (by norm_num)
    parK08_s624 parK08_s625

theorem parK08_t622 :
    ∀ P ∈ ((aliveB UB07).drop 626).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 626 2 1 (by norm_num)
    parK08_s626 parK08_s627

theorem parK08_t623 :
    ∀ P ∈ ((aliveB UB07).drop 624).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 624 4 2 (by norm_num)
    parK08_t621 parK08_t622

theorem parK08_t624 :
    ∀ P ∈ ((aliveB UB07).drop 628).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 628 2 1 (by norm_num)
    parK08_s628 parK08_s629

theorem parK08_t625 :
    ∀ P ∈ ((aliveB UB07).drop 631).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 631 2 1 (by norm_num)
    parK08_s631 parK08_s632

theorem parK08_t626 :
    ∀ P ∈ ((aliveB UB07).drop 630).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 630 3 1 (by norm_num)
    parK08_s630 parK08_t625

theorem parK08_t627 :
    ∀ P ∈ ((aliveB UB07).drop 628).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 628 5 2 (by norm_num)
    parK08_t624 parK08_t626

theorem parK08_t628 :
    ∀ P ∈ ((aliveB UB07).drop 624).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 624 9 4 (by norm_num)
    parK08_t623 parK08_t627

theorem parK08_t629 :
    ∀ P ∈ ((aliveB UB07).drop 616).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 616 17 8 (by norm_num)
    parK08_t620 parK08_t628

theorem parK08_t630 :
    ∀ P ∈ ((aliveB UB07).drop 600).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 600 33 16 (by norm_num)
    parK08_t613 parK08_t629

theorem parK08_t631 :
    ∀ P ∈ ((aliveB UB07).drop 633).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 633 2 1 (by norm_num)
    parK08_s633 parK08_s634

theorem parK08_t632 :
    ∀ P ∈ ((aliveB UB07).drop 635).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 635 2 1 (by norm_num)
    parK08_s635 parK08_s636

theorem parK08_t633 :
    ∀ P ∈ ((aliveB UB07).drop 633).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 633 4 2 (by norm_num)
    parK08_t631 parK08_t632

theorem parK08_t634 :
    ∀ P ∈ ((aliveB UB07).drop 637).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 637 2 1 (by norm_num)
    parK08_s637 parK08_s638

theorem parK08_t635 :
    ∀ P ∈ ((aliveB UB07).drop 639).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 639 2 1 (by norm_num)
    parK08_s639 parK08_s640

theorem parK08_t636 :
    ∀ P ∈ ((aliveB UB07).drop 637).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 637 4 2 (by norm_num)
    parK08_t634 parK08_t635

theorem parK08_t637 :
    ∀ P ∈ ((aliveB UB07).drop 633).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 633 8 4 (by norm_num)
    parK08_t633 parK08_t636

theorem parK08_t638 :
    ∀ P ∈ ((aliveB UB07).drop 641).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 641 2 1 (by norm_num)
    parK08_s641 parK08_s642

theorem parK08_t639 :
    ∀ P ∈ ((aliveB UB07).drop 643).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 643 2 1 (by norm_num)
    parK08_s643 parK08_s644

theorem parK08_t640 :
    ∀ P ∈ ((aliveB UB07).drop 641).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 641 4 2 (by norm_num)
    parK08_t638 parK08_t639

theorem parK08_t641 :
    ∀ P ∈ ((aliveB UB07).drop 645).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 645 2 1 (by norm_num)
    parK08_s645 parK08_s646

theorem parK08_t642 :
    ∀ P ∈ ((aliveB UB07).drop 648).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 648 2 1 (by norm_num)
    parK08_s648 parK08_s649

theorem parK08_t643 :
    ∀ P ∈ ((aliveB UB07).drop 647).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 647 3 1 (by norm_num)
    parK08_s647 parK08_t642

theorem parK08_t644 :
    ∀ P ∈ ((aliveB UB07).drop 645).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 645 5 2 (by norm_num)
    parK08_t641 parK08_t643

theorem parK08_t645 :
    ∀ P ∈ ((aliveB UB07).drop 641).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 641 9 4 (by norm_num)
    parK08_t640 parK08_t644

theorem parK08_t646 :
    ∀ P ∈ ((aliveB UB07).drop 633).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 633 17 8 (by norm_num)
    parK08_t637 parK08_t645

theorem parK08_t647 :
    ∀ P ∈ ((aliveB UB07).drop 650).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 650 2 1 (by norm_num)
    parK08_s650 parK08_s651

theorem parK08_t648 :
    ∀ P ∈ ((aliveB UB07).drop 652).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 652 2 1 (by norm_num)
    parK08_s652 parK08_s653

theorem parK08_t649 :
    ∀ P ∈ ((aliveB UB07).drop 650).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 650 4 2 (by norm_num)
    parK08_t647 parK08_t648

theorem parK08_t650 :
    ∀ P ∈ ((aliveB UB07).drop 654).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 654 2 1 (by norm_num)
    parK08_s654 parK08_s655

theorem parK08_t651 :
    ∀ P ∈ ((aliveB UB07).drop 656).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 656 2 1 (by norm_num)
    parK08_s656 parK08_s657

theorem parK08_t652 :
    ∀ P ∈ ((aliveB UB07).drop 654).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 654 4 2 (by norm_num)
    parK08_t650 parK08_t651

theorem parK08_t653 :
    ∀ P ∈ ((aliveB UB07).drop 650).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 650 8 4 (by norm_num)
    parK08_t649 parK08_t652

theorem parK08_t654 :
    ∀ P ∈ ((aliveB UB07).drop 658).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 658 2 1 (by norm_num)
    parK08_s658 parK08_s659

theorem parK08_t655 :
    ∀ P ∈ ((aliveB UB07).drop 660).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 660 2 1 (by norm_num)
    parK08_s660 parK08_s661

theorem parK08_t656 :
    ∀ P ∈ ((aliveB UB07).drop 658).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 658 4 2 (by norm_num)
    parK08_t654 parK08_t655

theorem parK08_t657 :
    ∀ P ∈ ((aliveB UB07).drop 662).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 662 2 1 (by norm_num)
    parK08_s662 parK08_s663

theorem parK08_t658 :
    ∀ P ∈ ((aliveB UB07).drop 665).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 665 2 1 (by norm_num)
    parK08_s665 parK08_s666

theorem parK08_t659 :
    ∀ P ∈ ((aliveB UB07).drop 664).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 664 3 1 (by norm_num)
    parK08_s664 parK08_t658

theorem parK08_t660 :
    ∀ P ∈ ((aliveB UB07).drop 662).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 662 5 2 (by norm_num)
    parK08_t657 parK08_t659

theorem parK08_t661 :
    ∀ P ∈ ((aliveB UB07).drop 658).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 658 9 4 (by norm_num)
    parK08_t656 parK08_t660

theorem parK08_t662 :
    ∀ P ∈ ((aliveB UB07).drop 650).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 650 17 8 (by norm_num)
    parK08_t653 parK08_t661

theorem parK08_t663 :
    ∀ P ∈ ((aliveB UB07).drop 633).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 633 34 17 (by norm_num)
    parK08_t646 parK08_t662

theorem parK08_t664 :
    ∀ P ∈ ((aliveB UB07).drop 600).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 600 67 33 (by norm_num)
    parK08_t630 parK08_t663

theorem parK08_t665 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 133,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 133 66 (by norm_num)
    parK08_t598 parK08_t664

theorem parK08_t666 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 2 1 (by norm_num)
    parK08_s667 parK08_s668

theorem parK08_t667 :
    ∀ P ∈ ((aliveB UB07).drop 669).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 669 2 1 (by norm_num)
    parK08_s669 parK08_s670

theorem parK08_t668 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 4 2 (by norm_num)
    parK08_t666 parK08_t667

theorem parK08_t669 :
    ∀ P ∈ ((aliveB UB07).drop 671).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 671 2 1 (by norm_num)
    parK08_s671 parK08_s672

theorem parK08_t670 :
    ∀ P ∈ ((aliveB UB07).drop 673).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 673 2 1 (by norm_num)
    parK08_s673 parK08_s674

theorem parK08_t671 :
    ∀ P ∈ ((aliveB UB07).drop 671).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 671 4 2 (by norm_num)
    parK08_t669 parK08_t670

theorem parK08_t672 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 8 4 (by norm_num)
    parK08_t668 parK08_t671

theorem parK08_t673 :
    ∀ P ∈ ((aliveB UB07).drop 675).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 675 2 1 (by norm_num)
    parK08_s675 parK08_s676

theorem parK08_t674 :
    ∀ P ∈ ((aliveB UB07).drop 677).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 677 2 1 (by norm_num)
    parK08_s677 parK08_s678

theorem parK08_t675 :
    ∀ P ∈ ((aliveB UB07).drop 675).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 675 4 2 (by norm_num)
    parK08_t673 parK08_t674

theorem parK08_t676 :
    ∀ P ∈ ((aliveB UB07).drop 679).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 679 2 1 (by norm_num)
    parK08_s679 parK08_s680

theorem parK08_t677 :
    ∀ P ∈ ((aliveB UB07).drop 681).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 681 2 1 (by norm_num)
    parK08_s681 parK08_s682

theorem parK08_t678 :
    ∀ P ∈ ((aliveB UB07).drop 679).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 679 4 2 (by norm_num)
    parK08_t676 parK08_t677

theorem parK08_t679 :
    ∀ P ∈ ((aliveB UB07).drop 675).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 675 8 4 (by norm_num)
    parK08_t675 parK08_t678

theorem parK08_t680 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 16 8 (by norm_num)
    parK08_t672 parK08_t679

theorem parK08_t681 :
    ∀ P ∈ ((aliveB UB07).drop 683).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 683 2 1 (by norm_num)
    parK08_s683 parK08_s684

theorem parK08_t682 :
    ∀ P ∈ ((aliveB UB07).drop 685).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 685 2 1 (by norm_num)
    parK08_s685 parK08_s686

theorem parK08_t683 :
    ∀ P ∈ ((aliveB UB07).drop 683).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 683 4 2 (by norm_num)
    parK08_t681 parK08_t682

theorem parK08_t684 :
    ∀ P ∈ ((aliveB UB07).drop 687).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 687 2 1 (by norm_num)
    parK08_s687 parK08_s688

theorem parK08_t685 :
    ∀ P ∈ ((aliveB UB07).drop 689).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 689 2 1 (by norm_num)
    parK08_s689 parK08_s690

theorem parK08_t686 :
    ∀ P ∈ ((aliveB UB07).drop 687).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 687 4 2 (by norm_num)
    parK08_t684 parK08_t685

theorem parK08_t687 :
    ∀ P ∈ ((aliveB UB07).drop 683).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 683 8 4 (by norm_num)
    parK08_t683 parK08_t686

theorem parK08_t688 :
    ∀ P ∈ ((aliveB UB07).drop 691).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 691 2 1 (by norm_num)
    parK08_s691 parK08_s692

theorem parK08_t689 :
    ∀ P ∈ ((aliveB UB07).drop 693).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 693 2 1 (by norm_num)
    parK08_s693 parK08_s694

theorem parK08_t690 :
    ∀ P ∈ ((aliveB UB07).drop 691).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 691 4 2 (by norm_num)
    parK08_t688 parK08_t689

theorem parK08_t691 :
    ∀ P ∈ ((aliveB UB07).drop 695).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 695 2 1 (by norm_num)
    parK08_s695 parK08_s696

theorem parK08_t692 :
    ∀ P ∈ ((aliveB UB07).drop 698).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 698 2 1 (by norm_num)
    parK08_s698 parK08_s699

theorem parK08_t693 :
    ∀ P ∈ ((aliveB UB07).drop 697).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 697 3 1 (by norm_num)
    parK08_s697 parK08_t692

theorem parK08_t694 :
    ∀ P ∈ ((aliveB UB07).drop 695).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 695 5 2 (by norm_num)
    parK08_t691 parK08_t693

theorem parK08_t695 :
    ∀ P ∈ ((aliveB UB07).drop 691).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 691 9 4 (by norm_num)
    parK08_t690 parK08_t694

theorem parK08_t696 :
    ∀ P ∈ ((aliveB UB07).drop 683).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 683 17 8 (by norm_num)
    parK08_t687 parK08_t695

theorem parK08_t697 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 33 16 (by norm_num)
    parK08_t680 parK08_t696

theorem parK08_t698 :
    ∀ P ∈ ((aliveB UB07).drop 700).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 700 2 1 (by norm_num)
    parK08_s700 parK08_s701

theorem parK08_t699 :
    ∀ P ∈ ((aliveB UB07).drop 702).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 702 2 1 (by norm_num)
    parK08_s702 parK08_s703

theorem parK08_t700 :
    ∀ P ∈ ((aliveB UB07).drop 700).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 700 4 2 (by norm_num)
    parK08_t698 parK08_t699

theorem parK08_t701 :
    ∀ P ∈ ((aliveB UB07).drop 704).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 704 2 1 (by norm_num)
    parK08_s704 parK08_s705

theorem parK08_t702 :
    ∀ P ∈ ((aliveB UB07).drop 706).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 706 2 1 (by norm_num)
    parK08_s706 parK08_s707

theorem parK08_t703 :
    ∀ P ∈ ((aliveB UB07).drop 704).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 704 4 2 (by norm_num)
    parK08_t701 parK08_t702

theorem parK08_t704 :
    ∀ P ∈ ((aliveB UB07).drop 700).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 700 8 4 (by norm_num)
    parK08_t700 parK08_t703

theorem parK08_t705 :
    ∀ P ∈ ((aliveB UB07).drop 708).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 708 2 1 (by norm_num)
    parK08_s708 parK08_s709

theorem parK08_t706 :
    ∀ P ∈ ((aliveB UB07).drop 710).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 710 2 1 (by norm_num)
    parK08_s710 parK08_s711

theorem parK08_t707 :
    ∀ P ∈ ((aliveB UB07).drop 708).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 708 4 2 (by norm_num)
    parK08_t705 parK08_t706

theorem parK08_t708 :
    ∀ P ∈ ((aliveB UB07).drop 712).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 712 2 1 (by norm_num)
    parK08_s712 parK08_s713

theorem parK08_t709 :
    ∀ P ∈ ((aliveB UB07).drop 715).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 715 2 1 (by norm_num)
    parK08_s715 parK08_s716

theorem parK08_t710 :
    ∀ P ∈ ((aliveB UB07).drop 714).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 714 3 1 (by norm_num)
    parK08_s714 parK08_t709

theorem parK08_t711 :
    ∀ P ∈ ((aliveB UB07).drop 712).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 712 5 2 (by norm_num)
    parK08_t708 parK08_t710

theorem parK08_t712 :
    ∀ P ∈ ((aliveB UB07).drop 708).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 708 9 4 (by norm_num)
    parK08_t707 parK08_t711

theorem parK08_t713 :
    ∀ P ∈ ((aliveB UB07).drop 700).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 700 17 8 (by norm_num)
    parK08_t704 parK08_t712

theorem parK08_t714 :
    ∀ P ∈ ((aliveB UB07).drop 717).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 717 2 1 (by norm_num)
    parK08_s717 parK08_s718

theorem parK08_t715 :
    ∀ P ∈ ((aliveB UB07).drop 719).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 719 2 1 (by norm_num)
    parK08_s719 parK08_s720

theorem parK08_t716 :
    ∀ P ∈ ((aliveB UB07).drop 717).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 717 4 2 (by norm_num)
    parK08_t714 parK08_t715

theorem parK08_t717 :
    ∀ P ∈ ((aliveB UB07).drop 721).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 721 2 1 (by norm_num)
    parK08_s721 parK08_s722

theorem parK08_t718 :
    ∀ P ∈ ((aliveB UB07).drop 723).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 723 2 1 (by norm_num)
    parK08_s723 parK08_s724

theorem parK08_t719 :
    ∀ P ∈ ((aliveB UB07).drop 721).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 721 4 2 (by norm_num)
    parK08_t717 parK08_t718

theorem parK08_t720 :
    ∀ P ∈ ((aliveB UB07).drop 717).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 717 8 4 (by norm_num)
    parK08_t716 parK08_t719

theorem parK08_t721 :
    ∀ P ∈ ((aliveB UB07).drop 725).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 725 2 1 (by norm_num)
    parK08_s725 parK08_s726

theorem parK08_t722 :
    ∀ P ∈ ((aliveB UB07).drop 727).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 727 2 1 (by norm_num)
    parK08_s727 parK08_s728

theorem parK08_t723 :
    ∀ P ∈ ((aliveB UB07).drop 725).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 725 4 2 (by norm_num)
    parK08_t721 parK08_t722

theorem parK08_t724 :
    ∀ P ∈ ((aliveB UB07).drop 729).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 729 2 1 (by norm_num)
    parK08_s729 parK08_s730

theorem parK08_t725 :
    ∀ P ∈ ((aliveB UB07).drop 732).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 732 2 1 (by norm_num)
    parK08_s732 parK08_s733

theorem parK08_t726 :
    ∀ P ∈ ((aliveB UB07).drop 731).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 731 3 1 (by norm_num)
    parK08_s731 parK08_t725

theorem parK08_t727 :
    ∀ P ∈ ((aliveB UB07).drop 729).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 729 5 2 (by norm_num)
    parK08_t724 parK08_t726

theorem parK08_t728 :
    ∀ P ∈ ((aliveB UB07).drop 725).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 725 9 4 (by norm_num)
    parK08_t723 parK08_t727

theorem parK08_t729 :
    ∀ P ∈ ((aliveB UB07).drop 717).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 717 17 8 (by norm_num)
    parK08_t720 parK08_t728

theorem parK08_t730 :
    ∀ P ∈ ((aliveB UB07).drop 700).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 700 34 17 (by norm_num)
    parK08_t713 parK08_t729

theorem parK08_t731 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 67 33 (by norm_num)
    parK08_t697 parK08_t730

theorem parK08_t732 :
    ∀ P ∈ ((aliveB UB07).drop 734).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 734 2 1 (by norm_num)
    parK08_s734 parK08_s735

theorem parK08_t733 :
    ∀ P ∈ ((aliveB UB07).drop 736).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 736 2 1 (by norm_num)
    parK08_s736 parK08_s737

theorem parK08_t734 :
    ∀ P ∈ ((aliveB UB07).drop 734).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 734 4 2 (by norm_num)
    parK08_t732 parK08_t733

theorem parK08_t735 :
    ∀ P ∈ ((aliveB UB07).drop 738).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 738 2 1 (by norm_num)
    parK08_s738 parK08_s739

theorem parK08_t736 :
    ∀ P ∈ ((aliveB UB07).drop 740).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 740 2 1 (by norm_num)
    parK08_s740 parK08_s741

theorem parK08_t737 :
    ∀ P ∈ ((aliveB UB07).drop 738).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 738 4 2 (by norm_num)
    parK08_t735 parK08_t736

theorem parK08_t738 :
    ∀ P ∈ ((aliveB UB07).drop 734).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 734 8 4 (by norm_num)
    parK08_t734 parK08_t737

theorem parK08_t739 :
    ∀ P ∈ ((aliveB UB07).drop 742).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 742 2 1 (by norm_num)
    parK08_s742 parK08_s743

theorem parK08_t740 :
    ∀ P ∈ ((aliveB UB07).drop 744).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 744 2 1 (by norm_num)
    parK08_s744 parK08_s745

theorem parK08_t741 :
    ∀ P ∈ ((aliveB UB07).drop 742).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 742 4 2 (by norm_num)
    parK08_t739 parK08_t740

theorem parK08_t742 :
    ∀ P ∈ ((aliveB UB07).drop 746).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 746 2 1 (by norm_num)
    parK08_s746 parK08_s747

theorem parK08_t743 :
    ∀ P ∈ ((aliveB UB07).drop 748).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 748 2 1 (by norm_num)
    parK08_s748 parK08_s749

theorem parK08_t744 :
    ∀ P ∈ ((aliveB UB07).drop 746).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 746 4 2 (by norm_num)
    parK08_t742 parK08_t743

theorem parK08_t745 :
    ∀ P ∈ ((aliveB UB07).drop 742).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 742 8 4 (by norm_num)
    parK08_t741 parK08_t744

theorem parK08_t746 :
    ∀ P ∈ ((aliveB UB07).drop 734).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 734 16 8 (by norm_num)
    parK08_t738 parK08_t745

theorem parK08_t747 :
    ∀ P ∈ ((aliveB UB07).drop 750).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 750 2 1 (by norm_num)
    parK08_s750 parK08_s751

theorem parK08_t748 :
    ∀ P ∈ ((aliveB UB07).drop 752).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 752 2 1 (by norm_num)
    parK08_s752 parK08_s753

theorem parK08_t749 :
    ∀ P ∈ ((aliveB UB07).drop 750).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 750 4 2 (by norm_num)
    parK08_t747 parK08_t748

theorem parK08_t750 :
    ∀ P ∈ ((aliveB UB07).drop 754).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 754 2 1 (by norm_num)
    parK08_s754 parK08_s755

theorem parK08_t751 :
    ∀ P ∈ ((aliveB UB07).drop 756).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 756 2 1 (by norm_num)
    parK08_s756 parK08_s757

theorem parK08_t752 :
    ∀ P ∈ ((aliveB UB07).drop 754).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 754 4 2 (by norm_num)
    parK08_t750 parK08_t751

theorem parK08_t753 :
    ∀ P ∈ ((aliveB UB07).drop 750).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 750 8 4 (by norm_num)
    parK08_t749 parK08_t752

theorem parK08_t754 :
    ∀ P ∈ ((aliveB UB07).drop 758).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 758 2 1 (by norm_num)
    parK08_s758 parK08_s759

theorem parK08_t755 :
    ∀ P ∈ ((aliveB UB07).drop 760).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 760 2 1 (by norm_num)
    parK08_s760 parK08_s761

theorem parK08_t756 :
    ∀ P ∈ ((aliveB UB07).drop 758).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 758 4 2 (by norm_num)
    parK08_t754 parK08_t755

theorem parK08_t757 :
    ∀ P ∈ ((aliveB UB07).drop 762).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 762 2 1 (by norm_num)
    parK08_s762 parK08_s763

theorem parK08_t758 :
    ∀ P ∈ ((aliveB UB07).drop 765).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 765 2 1 (by norm_num)
    parK08_s765 parK08_s766

theorem parK08_t759 :
    ∀ P ∈ ((aliveB UB07).drop 764).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 764 3 1 (by norm_num)
    parK08_s764 parK08_t758

theorem parK08_t760 :
    ∀ P ∈ ((aliveB UB07).drop 762).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 762 5 2 (by norm_num)
    parK08_t757 parK08_t759

theorem parK08_t761 :
    ∀ P ∈ ((aliveB UB07).drop 758).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 758 9 4 (by norm_num)
    parK08_t756 parK08_t760

theorem parK08_t762 :
    ∀ P ∈ ((aliveB UB07).drop 750).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 750 17 8 (by norm_num)
    parK08_t753 parK08_t761

theorem parK08_t763 :
    ∀ P ∈ ((aliveB UB07).drop 734).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 734 33 16 (by norm_num)
    parK08_t746 parK08_t762

theorem parK08_t764 :
    ∀ P ∈ ((aliveB UB07).drop 767).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 767 2 1 (by norm_num)
    parK08_s767 parK08_s768

theorem parK08_t765 :
    ∀ P ∈ ((aliveB UB07).drop 769).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 769 2 1 (by norm_num)
    parK08_s769 parK08_s770

theorem parK08_t766 :
    ∀ P ∈ ((aliveB UB07).drop 767).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 767 4 2 (by norm_num)
    parK08_t764 parK08_t765

theorem parK08_t767 :
    ∀ P ∈ ((aliveB UB07).drop 771).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 771 2 1 (by norm_num)
    parK08_s771 parK08_s772

theorem parK08_t768 :
    ∀ P ∈ ((aliveB UB07).drop 773).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 773 2 1 (by norm_num)
    parK08_s773 parK08_s774

theorem parK08_t769 :
    ∀ P ∈ ((aliveB UB07).drop 771).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 771 4 2 (by norm_num)
    parK08_t767 parK08_t768

theorem parK08_t770 :
    ∀ P ∈ ((aliveB UB07).drop 767).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 767 8 4 (by norm_num)
    parK08_t766 parK08_t769

theorem parK08_t771 :
    ∀ P ∈ ((aliveB UB07).drop 775).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 775 2 1 (by norm_num)
    parK08_s775 parK08_s776

theorem parK08_t772 :
    ∀ P ∈ ((aliveB UB07).drop 777).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 777 2 1 (by norm_num)
    parK08_s777 parK08_s778

theorem parK08_t773 :
    ∀ P ∈ ((aliveB UB07).drop 775).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 775 4 2 (by norm_num)
    parK08_t771 parK08_t772

theorem parK08_t774 :
    ∀ P ∈ ((aliveB UB07).drop 779).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 779 2 1 (by norm_num)
    parK08_s779 parK08_s780

theorem parK08_t775 :
    ∀ P ∈ ((aliveB UB07).drop 782).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 782 2 1 (by norm_num)
    parK08_s782 parK08_s783

theorem parK08_t776 :
    ∀ P ∈ ((aliveB UB07).drop 781).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 781 3 1 (by norm_num)
    parK08_s781 parK08_t775

theorem parK08_t777 :
    ∀ P ∈ ((aliveB UB07).drop 779).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 779 5 2 (by norm_num)
    parK08_t774 parK08_t776

theorem parK08_t778 :
    ∀ P ∈ ((aliveB UB07).drop 775).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 775 9 4 (by norm_num)
    parK08_t773 parK08_t777

theorem parK08_t779 :
    ∀ P ∈ ((aliveB UB07).drop 767).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 767 17 8 (by norm_num)
    parK08_t770 parK08_t778

theorem parK08_t780 :
    ∀ P ∈ ((aliveB UB07).drop 784).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 784 2 1 (by norm_num)
    parK08_s784 parK08_s785

theorem parK08_t781 :
    ∀ P ∈ ((aliveB UB07).drop 786).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 786 2 1 (by norm_num)
    parK08_s786 parK08_s787

theorem parK08_t782 :
    ∀ P ∈ ((aliveB UB07).drop 784).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 784 4 2 (by norm_num)
    parK08_t780 parK08_t781

theorem parK08_t783 :
    ∀ P ∈ ((aliveB UB07).drop 788).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 788 2 1 (by norm_num)
    parK08_s788 parK08_s789

theorem parK08_t784 :
    ∀ P ∈ ((aliveB UB07).drop 790).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 790 2 1 (by norm_num)
    parK08_s790 parK08_s791

theorem parK08_t785 :
    ∀ P ∈ ((aliveB UB07).drop 788).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 788 4 2 (by norm_num)
    parK08_t783 parK08_t784

theorem parK08_t786 :
    ∀ P ∈ ((aliveB UB07).drop 784).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 784 8 4 (by norm_num)
    parK08_t782 parK08_t785

theorem parK08_t787 :
    ∀ P ∈ ((aliveB UB07).drop 792).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 792 2 1 (by norm_num)
    parK08_s792 parK08_s793

theorem parK08_t788 :
    ∀ P ∈ ((aliveB UB07).drop 794).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 794 2 1 (by norm_num)
    parK08_s794 parK08_s795

theorem parK08_t789 :
    ∀ P ∈ ((aliveB UB07).drop 792).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 792 4 2 (by norm_num)
    parK08_t787 parK08_t788

theorem parK08_t790 :
    ∀ P ∈ ((aliveB UB07).drop 796).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 796 2 1 (by norm_num)
    parK08_s796 parK08_s797

theorem parK08_t791 :
    ∀ P ∈ ((aliveB UB07).drop 799).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 799 2 1 (by norm_num)
    parK08_s799 parK08_s800

theorem parK08_t792 :
    ∀ P ∈ ((aliveB UB07).drop 798).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 798 3 1 (by norm_num)
    parK08_s798 parK08_t791

theorem parK08_t793 :
    ∀ P ∈ ((aliveB UB07).drop 796).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 796 5 2 (by norm_num)
    parK08_t790 parK08_t792

theorem parK08_t794 :
    ∀ P ∈ ((aliveB UB07).drop 792).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 792 9 4 (by norm_num)
    parK08_t789 parK08_t793

theorem parK08_t795 :
    ∀ P ∈ ((aliveB UB07).drop 784).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 784 17 8 (by norm_num)
    parK08_t786 parK08_t794

theorem parK08_t796 :
    ∀ P ∈ ((aliveB UB07).drop 767).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 767 34 17 (by norm_num)
    parK08_t779 parK08_t795

theorem parK08_t797 :
    ∀ P ∈ ((aliveB UB07).drop 734).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 734 67 33 (by norm_num)
    parK08_t763 parK08_t796

theorem parK08_t798 :
    ∀ P ∈ ((aliveB UB07).drop 667).take 134,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 667 134 67 (by norm_num)
    parK08_t731 parK08_t797

theorem parK08_t799 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 267,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 267 133 (by norm_num)
    parK08_t665 parK08_t798

theorem parK08_t800 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 2 1 (by norm_num)
    parK08_s801 parK08_s802

theorem parK08_t801 :
    ∀ P ∈ ((aliveB UB07).drop 803).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 803 2 1 (by norm_num)
    parK08_s803 parK08_s804

theorem parK08_t802 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 4 2 (by norm_num)
    parK08_t800 parK08_t801

theorem parK08_t803 :
    ∀ P ∈ ((aliveB UB07).drop 805).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 805 2 1 (by norm_num)
    parK08_s805 parK08_s806

theorem parK08_t804 :
    ∀ P ∈ ((aliveB UB07).drop 807).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 807 2 1 (by norm_num)
    parK08_s807 parK08_s808

theorem parK08_t805 :
    ∀ P ∈ ((aliveB UB07).drop 805).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 805 4 2 (by norm_num)
    parK08_t803 parK08_t804

theorem parK08_t806 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 8 4 (by norm_num)
    parK08_t802 parK08_t805

theorem parK08_t807 :
    ∀ P ∈ ((aliveB UB07).drop 809).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 809 2 1 (by norm_num)
    parK08_s809 parK08_s810

theorem parK08_t808 :
    ∀ P ∈ ((aliveB UB07).drop 811).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 811 2 1 (by norm_num)
    parK08_s811 parK08_s812

theorem parK08_t809 :
    ∀ P ∈ ((aliveB UB07).drop 809).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 809 4 2 (by norm_num)
    parK08_t807 parK08_t808

theorem parK08_t810 :
    ∀ P ∈ ((aliveB UB07).drop 813).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 813 2 1 (by norm_num)
    parK08_s813 parK08_s814

theorem parK08_t811 :
    ∀ P ∈ ((aliveB UB07).drop 815).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 815 2 1 (by norm_num)
    parK08_s815 parK08_s816

theorem parK08_t812 :
    ∀ P ∈ ((aliveB UB07).drop 813).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 813 4 2 (by norm_num)
    parK08_t810 parK08_t811

theorem parK08_t813 :
    ∀ P ∈ ((aliveB UB07).drop 809).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 809 8 4 (by norm_num)
    parK08_t809 parK08_t812

theorem parK08_t814 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 16 8 (by norm_num)
    parK08_t806 parK08_t813

theorem parK08_t815 :
    ∀ P ∈ ((aliveB UB07).drop 817).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 817 2 1 (by norm_num)
    parK08_s817 parK08_s818

theorem parK08_t816 :
    ∀ P ∈ ((aliveB UB07).drop 819).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 819 2 1 (by norm_num)
    parK08_s819 parK08_s820

theorem parK08_t817 :
    ∀ P ∈ ((aliveB UB07).drop 817).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 817 4 2 (by norm_num)
    parK08_t815 parK08_t816

theorem parK08_t818 :
    ∀ P ∈ ((aliveB UB07).drop 821).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 821 2 1 (by norm_num)
    parK08_s821 parK08_s822

theorem parK08_t819 :
    ∀ P ∈ ((aliveB UB07).drop 823).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 823 2 1 (by norm_num)
    parK08_s823 parK08_s824

theorem parK08_t820 :
    ∀ P ∈ ((aliveB UB07).drop 821).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 821 4 2 (by norm_num)
    parK08_t818 parK08_t819

theorem parK08_t821 :
    ∀ P ∈ ((aliveB UB07).drop 817).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 817 8 4 (by norm_num)
    parK08_t817 parK08_t820

theorem parK08_t822 :
    ∀ P ∈ ((aliveB UB07).drop 825).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 825 2 1 (by norm_num)
    parK08_s825 parK08_s826

theorem parK08_t823 :
    ∀ P ∈ ((aliveB UB07).drop 827).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 827 2 1 (by norm_num)
    parK08_s827 parK08_s828

theorem parK08_t824 :
    ∀ P ∈ ((aliveB UB07).drop 825).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 825 4 2 (by norm_num)
    parK08_t822 parK08_t823

theorem parK08_t825 :
    ∀ P ∈ ((aliveB UB07).drop 829).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 829 2 1 (by norm_num)
    parK08_s829 parK08_s830

theorem parK08_t826 :
    ∀ P ∈ ((aliveB UB07).drop 832).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 832 2 1 (by norm_num)
    parK08_s832 parK08_s833

theorem parK08_t827 :
    ∀ P ∈ ((aliveB UB07).drop 831).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 831 3 1 (by norm_num)
    parK08_s831 parK08_t826

theorem parK08_t828 :
    ∀ P ∈ ((aliveB UB07).drop 829).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 829 5 2 (by norm_num)
    parK08_t825 parK08_t827

theorem parK08_t829 :
    ∀ P ∈ ((aliveB UB07).drop 825).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 825 9 4 (by norm_num)
    parK08_t824 parK08_t828

theorem parK08_t830 :
    ∀ P ∈ ((aliveB UB07).drop 817).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 817 17 8 (by norm_num)
    parK08_t821 parK08_t829

theorem parK08_t831 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 33 16 (by norm_num)
    parK08_t814 parK08_t830

theorem parK08_t832 :
    ∀ P ∈ ((aliveB UB07).drop 834).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 834 2 1 (by norm_num)
    parK08_s834 parK08_s835

theorem parK08_t833 :
    ∀ P ∈ ((aliveB UB07).drop 836).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 836 2 1 (by norm_num)
    parK08_s836 parK08_s837

theorem parK08_t834 :
    ∀ P ∈ ((aliveB UB07).drop 834).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 834 4 2 (by norm_num)
    parK08_t832 parK08_t833

theorem parK08_t835 :
    ∀ P ∈ ((aliveB UB07).drop 838).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 838 2 1 (by norm_num)
    parK08_s838 parK08_s839

theorem parK08_t836 :
    ∀ P ∈ ((aliveB UB07).drop 840).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 840 2 1 (by norm_num)
    parK08_s840 parK08_s841

theorem parK08_t837 :
    ∀ P ∈ ((aliveB UB07).drop 838).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 838 4 2 (by norm_num)
    parK08_t835 parK08_t836

theorem parK08_t838 :
    ∀ P ∈ ((aliveB UB07).drop 834).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 834 8 4 (by norm_num)
    parK08_t834 parK08_t837

theorem parK08_t839 :
    ∀ P ∈ ((aliveB UB07).drop 842).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 842 2 1 (by norm_num)
    parK08_s842 parK08_s843

theorem parK08_t840 :
    ∀ P ∈ ((aliveB UB07).drop 844).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 844 2 1 (by norm_num)
    parK08_s844 parK08_s845

theorem parK08_t841 :
    ∀ P ∈ ((aliveB UB07).drop 842).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 842 4 2 (by norm_num)
    parK08_t839 parK08_t840

theorem parK08_t842 :
    ∀ P ∈ ((aliveB UB07).drop 846).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 846 2 1 (by norm_num)
    parK08_s846 parK08_s847

theorem parK08_t843 :
    ∀ P ∈ ((aliveB UB07).drop 849).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 849 2 1 (by norm_num)
    parK08_s849 parK08_s850

theorem parK08_t844 :
    ∀ P ∈ ((aliveB UB07).drop 848).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 848 3 1 (by norm_num)
    parK08_s848 parK08_t843

theorem parK08_t845 :
    ∀ P ∈ ((aliveB UB07).drop 846).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 846 5 2 (by norm_num)
    parK08_t842 parK08_t844

theorem parK08_t846 :
    ∀ P ∈ ((aliveB UB07).drop 842).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 842 9 4 (by norm_num)
    parK08_t841 parK08_t845

theorem parK08_t847 :
    ∀ P ∈ ((aliveB UB07).drop 834).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 834 17 8 (by norm_num)
    parK08_t838 parK08_t846

theorem parK08_t848 :
    ∀ P ∈ ((aliveB UB07).drop 851).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 851 2 1 (by norm_num)
    parK08_s851 parK08_s852

theorem parK08_t849 :
    ∀ P ∈ ((aliveB UB07).drop 853).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 853 2 1 (by norm_num)
    parK08_s853 parK08_s854

theorem parK08_t850 :
    ∀ P ∈ ((aliveB UB07).drop 851).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 851 4 2 (by norm_num)
    parK08_t848 parK08_t849

theorem parK08_t851 :
    ∀ P ∈ ((aliveB UB07).drop 855).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 855 2 1 (by norm_num)
    parK08_s855 parK08_s856

theorem parK08_t852 :
    ∀ P ∈ ((aliveB UB07).drop 857).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 857 2 1 (by norm_num)
    parK08_s857 parK08_s858

theorem parK08_t853 :
    ∀ P ∈ ((aliveB UB07).drop 855).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 855 4 2 (by norm_num)
    parK08_t851 parK08_t852

theorem parK08_t854 :
    ∀ P ∈ ((aliveB UB07).drop 851).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 851 8 4 (by norm_num)
    parK08_t850 parK08_t853

theorem parK08_t855 :
    ∀ P ∈ ((aliveB UB07).drop 859).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 859 2 1 (by norm_num)
    parK08_s859 parK08_s860

theorem parK08_t856 :
    ∀ P ∈ ((aliveB UB07).drop 861).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 861 2 1 (by norm_num)
    parK08_s861 parK08_s862

theorem parK08_t857 :
    ∀ P ∈ ((aliveB UB07).drop 859).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 859 4 2 (by norm_num)
    parK08_t855 parK08_t856

theorem parK08_t858 :
    ∀ P ∈ ((aliveB UB07).drop 863).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 863 2 1 (by norm_num)
    parK08_s863 parK08_s864

theorem parK08_t859 :
    ∀ P ∈ ((aliveB UB07).drop 866).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 866 2 1 (by norm_num)
    parK08_s866 parK08_s867

theorem parK08_t860 :
    ∀ P ∈ ((aliveB UB07).drop 865).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 865 3 1 (by norm_num)
    parK08_s865 parK08_t859

theorem parK08_t861 :
    ∀ P ∈ ((aliveB UB07).drop 863).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 863 5 2 (by norm_num)
    parK08_t858 parK08_t860

theorem parK08_t862 :
    ∀ P ∈ ((aliveB UB07).drop 859).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 859 9 4 (by norm_num)
    parK08_t857 parK08_t861

theorem parK08_t863 :
    ∀ P ∈ ((aliveB UB07).drop 851).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 851 17 8 (by norm_num)
    parK08_t854 parK08_t862

theorem parK08_t864 :
    ∀ P ∈ ((aliveB UB07).drop 834).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 834 34 17 (by norm_num)
    parK08_t847 parK08_t863

theorem parK08_t865 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 67 33 (by norm_num)
    parK08_t831 parK08_t864

theorem parK08_t866 :
    ∀ P ∈ ((aliveB UB07).drop 868).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 868 2 1 (by norm_num)
    parK08_s868 parK08_s869

theorem parK08_t867 :
    ∀ P ∈ ((aliveB UB07).drop 870).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 870 2 1 (by norm_num)
    parK08_s870 parK08_s871

theorem parK08_t868 :
    ∀ P ∈ ((aliveB UB07).drop 868).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 868 4 2 (by norm_num)
    parK08_t866 parK08_t867

theorem parK08_t869 :
    ∀ P ∈ ((aliveB UB07).drop 872).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 872 2 1 (by norm_num)
    parK08_s872 parK08_s873

theorem parK08_t870 :
    ∀ P ∈ ((aliveB UB07).drop 874).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 874 2 1 (by norm_num)
    parK08_s874 parK08_s875

theorem parK08_t871 :
    ∀ P ∈ ((aliveB UB07).drop 872).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 872 4 2 (by norm_num)
    parK08_t869 parK08_t870

theorem parK08_t872 :
    ∀ P ∈ ((aliveB UB07).drop 868).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 868 8 4 (by norm_num)
    parK08_t868 parK08_t871

theorem parK08_t873 :
    ∀ P ∈ ((aliveB UB07).drop 876).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 876 2 1 (by norm_num)
    parK08_s876 parK08_s877

theorem parK08_t874 :
    ∀ P ∈ ((aliveB UB07).drop 878).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 878 2 1 (by norm_num)
    parK08_s878 parK08_s879

theorem parK08_t875 :
    ∀ P ∈ ((aliveB UB07).drop 876).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 876 4 2 (by norm_num)
    parK08_t873 parK08_t874

theorem parK08_t876 :
    ∀ P ∈ ((aliveB UB07).drop 880).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 880 2 1 (by norm_num)
    parK08_s880 parK08_s881

theorem parK08_t877 :
    ∀ P ∈ ((aliveB UB07).drop 882).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 882 2 1 (by norm_num)
    parK08_s882 parK08_s883

theorem parK08_t878 :
    ∀ P ∈ ((aliveB UB07).drop 880).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 880 4 2 (by norm_num)
    parK08_t876 parK08_t877

theorem parK08_t879 :
    ∀ P ∈ ((aliveB UB07).drop 876).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 876 8 4 (by norm_num)
    parK08_t875 parK08_t878

theorem parK08_t880 :
    ∀ P ∈ ((aliveB UB07).drop 868).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 868 16 8 (by norm_num)
    parK08_t872 parK08_t879

theorem parK08_t881 :
    ∀ P ∈ ((aliveB UB07).drop 884).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 884 2 1 (by norm_num)
    parK08_s884 parK08_s885

theorem parK08_t882 :
    ∀ P ∈ ((aliveB UB07).drop 886).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 886 2 1 (by norm_num)
    parK08_s886 parK08_s887

theorem parK08_t883 :
    ∀ P ∈ ((aliveB UB07).drop 884).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 884 4 2 (by norm_num)
    parK08_t881 parK08_t882

theorem parK08_t884 :
    ∀ P ∈ ((aliveB UB07).drop 888).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 888 2 1 (by norm_num)
    parK08_s888 parK08_s889

theorem parK08_t885 :
    ∀ P ∈ ((aliveB UB07).drop 890).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 890 2 1 (by norm_num)
    parK08_s890 parK08_s891

theorem parK08_t886 :
    ∀ P ∈ ((aliveB UB07).drop 888).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 888 4 2 (by norm_num)
    parK08_t884 parK08_t885

theorem parK08_t887 :
    ∀ P ∈ ((aliveB UB07).drop 884).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 884 8 4 (by norm_num)
    parK08_t883 parK08_t886

theorem parK08_t888 :
    ∀ P ∈ ((aliveB UB07).drop 892).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 892 2 1 (by norm_num)
    parK08_s892 parK08_s893

theorem parK08_t889 :
    ∀ P ∈ ((aliveB UB07).drop 894).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 894 2 1 (by norm_num)
    parK08_s894 parK08_s895

theorem parK08_t890 :
    ∀ P ∈ ((aliveB UB07).drop 892).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 892 4 2 (by norm_num)
    parK08_t888 parK08_t889

theorem parK08_t891 :
    ∀ P ∈ ((aliveB UB07).drop 896).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 896 2 1 (by norm_num)
    parK08_s896 parK08_s897

theorem parK08_t892 :
    ∀ P ∈ ((aliveB UB07).drop 899).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 899 2 1 (by norm_num)
    parK08_s899 parK08_s900

theorem parK08_t893 :
    ∀ P ∈ ((aliveB UB07).drop 898).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 898 3 1 (by norm_num)
    parK08_s898 parK08_t892

theorem parK08_t894 :
    ∀ P ∈ ((aliveB UB07).drop 896).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 896 5 2 (by norm_num)
    parK08_t891 parK08_t893

theorem parK08_t895 :
    ∀ P ∈ ((aliveB UB07).drop 892).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 892 9 4 (by norm_num)
    parK08_t890 parK08_t894

theorem parK08_t896 :
    ∀ P ∈ ((aliveB UB07).drop 884).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 884 17 8 (by norm_num)
    parK08_t887 parK08_t895

theorem parK08_t897 :
    ∀ P ∈ ((aliveB UB07).drop 868).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 868 33 16 (by norm_num)
    parK08_t880 parK08_t896

theorem parK08_t898 :
    ∀ P ∈ ((aliveB UB07).drop 901).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 901 2 1 (by norm_num)
    parK08_s901 parK08_s902

theorem parK08_t899 :
    ∀ P ∈ ((aliveB UB07).drop 903).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 903 2 1 (by norm_num)
    parK08_s903 parK08_s904

theorem parK08_t900 :
    ∀ P ∈ ((aliveB UB07).drop 901).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 901 4 2 (by norm_num)
    parK08_t898 parK08_t899

theorem parK08_t901 :
    ∀ P ∈ ((aliveB UB07).drop 905).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 905 2 1 (by norm_num)
    parK08_s905 parK08_s906

theorem parK08_t902 :
    ∀ P ∈ ((aliveB UB07).drop 907).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 907 2 1 (by norm_num)
    parK08_s907 parK08_s908

theorem parK08_t903 :
    ∀ P ∈ ((aliveB UB07).drop 905).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 905 4 2 (by norm_num)
    parK08_t901 parK08_t902

theorem parK08_t904 :
    ∀ P ∈ ((aliveB UB07).drop 901).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 901 8 4 (by norm_num)
    parK08_t900 parK08_t903

theorem parK08_t905 :
    ∀ P ∈ ((aliveB UB07).drop 909).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 909 2 1 (by norm_num)
    parK08_s909 parK08_s910

theorem parK08_t906 :
    ∀ P ∈ ((aliveB UB07).drop 911).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 911 2 1 (by norm_num)
    parK08_s911 parK08_s912

theorem parK08_t907 :
    ∀ P ∈ ((aliveB UB07).drop 909).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 909 4 2 (by norm_num)
    parK08_t905 parK08_t906

theorem parK08_t908 :
    ∀ P ∈ ((aliveB UB07).drop 913).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 913 2 1 (by norm_num)
    parK08_s913 parK08_s914

theorem parK08_t909 :
    ∀ P ∈ ((aliveB UB07).drop 916).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 916 2 1 (by norm_num)
    parK08_s916 parK08_s917

theorem parK08_t910 :
    ∀ P ∈ ((aliveB UB07).drop 915).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 915 3 1 (by norm_num)
    parK08_s915 parK08_t909

theorem parK08_t911 :
    ∀ P ∈ ((aliveB UB07).drop 913).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 913 5 2 (by norm_num)
    parK08_t908 parK08_t910

theorem parK08_t912 :
    ∀ P ∈ ((aliveB UB07).drop 909).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 909 9 4 (by norm_num)
    parK08_t907 parK08_t911

theorem parK08_t913 :
    ∀ P ∈ ((aliveB UB07).drop 901).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 901 17 8 (by norm_num)
    parK08_t904 parK08_t912

theorem parK08_t914 :
    ∀ P ∈ ((aliveB UB07).drop 918).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 918 2 1 (by norm_num)
    parK08_s918 parK08_s919

theorem parK08_t915 :
    ∀ P ∈ ((aliveB UB07).drop 920).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 920 2 1 (by norm_num)
    parK08_s920 parK08_s921

theorem parK08_t916 :
    ∀ P ∈ ((aliveB UB07).drop 918).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 918 4 2 (by norm_num)
    parK08_t914 parK08_t915

theorem parK08_t917 :
    ∀ P ∈ ((aliveB UB07).drop 922).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 922 2 1 (by norm_num)
    parK08_s922 parK08_s923

theorem parK08_t918 :
    ∀ P ∈ ((aliveB UB07).drop 924).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 924 2 1 (by norm_num)
    parK08_s924 parK08_s925

theorem parK08_t919 :
    ∀ P ∈ ((aliveB UB07).drop 922).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 922 4 2 (by norm_num)
    parK08_t917 parK08_t918

theorem parK08_t920 :
    ∀ P ∈ ((aliveB UB07).drop 918).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 918 8 4 (by norm_num)
    parK08_t916 parK08_t919

theorem parK08_t921 :
    ∀ P ∈ ((aliveB UB07).drop 926).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 926 2 1 (by norm_num)
    parK08_s926 parK08_s927

theorem parK08_t922 :
    ∀ P ∈ ((aliveB UB07).drop 928).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 928 2 1 (by norm_num)
    parK08_s928 parK08_s929

theorem parK08_t923 :
    ∀ P ∈ ((aliveB UB07).drop 926).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 926 4 2 (by norm_num)
    parK08_t921 parK08_t922

theorem parK08_t924 :
    ∀ P ∈ ((aliveB UB07).drop 930).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 930 2 1 (by norm_num)
    parK08_s930 parK08_s931

theorem parK08_t925 :
    ∀ P ∈ ((aliveB UB07).drop 933).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 933 2 1 (by norm_num)
    parK08_s933 parK08_s934

theorem parK08_t926 :
    ∀ P ∈ ((aliveB UB07).drop 932).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 932 3 1 (by norm_num)
    parK08_s932 parK08_t925

theorem parK08_t927 :
    ∀ P ∈ ((aliveB UB07).drop 930).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 930 5 2 (by norm_num)
    parK08_t924 parK08_t926

theorem parK08_t928 :
    ∀ P ∈ ((aliveB UB07).drop 926).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 926 9 4 (by norm_num)
    parK08_t923 parK08_t927

theorem parK08_t929 :
    ∀ P ∈ ((aliveB UB07).drop 918).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 918 17 8 (by norm_num)
    parK08_t920 parK08_t928

theorem parK08_t930 :
    ∀ P ∈ ((aliveB UB07).drop 901).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 901 34 17 (by norm_num)
    parK08_t913 parK08_t929

theorem parK08_t931 :
    ∀ P ∈ ((aliveB UB07).drop 868).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 868 67 33 (by norm_num)
    parK08_t897 parK08_t930

theorem parK08_t932 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 134,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 134 67 (by norm_num)
    parK08_t865 parK08_t931

theorem parK08_t933 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 2 1 (by norm_num)
    parK08_s935 parK08_s936

theorem parK08_t934 :
    ∀ P ∈ ((aliveB UB07).drop 937).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 937 2 1 (by norm_num)
    parK08_s937 parK08_s938

theorem parK08_t935 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 4 2 (by norm_num)
    parK08_t933 parK08_t934

theorem parK08_t936 :
    ∀ P ∈ ((aliveB UB07).drop 939).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 939 2 1 (by norm_num)
    parK08_s939 parK08_s940

theorem parK08_t937 :
    ∀ P ∈ ((aliveB UB07).drop 941).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 941 2 1 (by norm_num)
    parK08_s941 parK08_s942

theorem parK08_t938 :
    ∀ P ∈ ((aliveB UB07).drop 939).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 939 4 2 (by norm_num)
    parK08_t936 parK08_t937

theorem parK08_t939 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 8 4 (by norm_num)
    parK08_t935 parK08_t938

theorem parK08_t940 :
    ∀ P ∈ ((aliveB UB07).drop 943).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 943 2 1 (by norm_num)
    parK08_s943 parK08_s944

theorem parK08_t941 :
    ∀ P ∈ ((aliveB UB07).drop 945).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 945 2 1 (by norm_num)
    parK08_s945 parK08_s946

theorem parK08_t942 :
    ∀ P ∈ ((aliveB UB07).drop 943).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 943 4 2 (by norm_num)
    parK08_t940 parK08_t941

theorem parK08_t943 :
    ∀ P ∈ ((aliveB UB07).drop 947).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 947 2 1 (by norm_num)
    parK08_s947 parK08_s948

theorem parK08_t944 :
    ∀ P ∈ ((aliveB UB07).drop 949).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 949 2 1 (by norm_num)
    parK08_s949 parK08_s950

theorem parK08_t945 :
    ∀ P ∈ ((aliveB UB07).drop 947).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 947 4 2 (by norm_num)
    parK08_t943 parK08_t944

theorem parK08_t946 :
    ∀ P ∈ ((aliveB UB07).drop 943).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 943 8 4 (by norm_num)
    parK08_t942 parK08_t945

theorem parK08_t947 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 16 8 (by norm_num)
    parK08_t939 parK08_t946

theorem parK08_t948 :
    ∀ P ∈ ((aliveB UB07).drop 951).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 951 2 1 (by norm_num)
    parK08_s951 parK08_s952

theorem parK08_t949 :
    ∀ P ∈ ((aliveB UB07).drop 953).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 953 2 1 (by norm_num)
    parK08_s953 parK08_s954

theorem parK08_t950 :
    ∀ P ∈ ((aliveB UB07).drop 951).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 951 4 2 (by norm_num)
    parK08_t948 parK08_t949

theorem parK08_t951 :
    ∀ P ∈ ((aliveB UB07).drop 955).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 955 2 1 (by norm_num)
    parK08_s955 parK08_s956

theorem parK08_t952 :
    ∀ P ∈ ((aliveB UB07).drop 957).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 957 2 1 (by norm_num)
    parK08_s957 parK08_s958

theorem parK08_t953 :
    ∀ P ∈ ((aliveB UB07).drop 955).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 955 4 2 (by norm_num)
    parK08_t951 parK08_t952

theorem parK08_t954 :
    ∀ P ∈ ((aliveB UB07).drop 951).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 951 8 4 (by norm_num)
    parK08_t950 parK08_t953

theorem parK08_t955 :
    ∀ P ∈ ((aliveB UB07).drop 959).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 959 2 1 (by norm_num)
    parK08_s959 parK08_s960

theorem parK08_t956 :
    ∀ P ∈ ((aliveB UB07).drop 961).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 961 2 1 (by norm_num)
    parK08_s961 parK08_s962

theorem parK08_t957 :
    ∀ P ∈ ((aliveB UB07).drop 959).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 959 4 2 (by norm_num)
    parK08_t955 parK08_t956

theorem parK08_t958 :
    ∀ P ∈ ((aliveB UB07).drop 963).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 963 2 1 (by norm_num)
    parK08_s963 parK08_s964

theorem parK08_t959 :
    ∀ P ∈ ((aliveB UB07).drop 966).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 966 2 1 (by norm_num)
    parK08_s966 parK08_s967

theorem parK08_t960 :
    ∀ P ∈ ((aliveB UB07).drop 965).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 965 3 1 (by norm_num)
    parK08_s965 parK08_t959

theorem parK08_t961 :
    ∀ P ∈ ((aliveB UB07).drop 963).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 963 5 2 (by norm_num)
    parK08_t958 parK08_t960

theorem parK08_t962 :
    ∀ P ∈ ((aliveB UB07).drop 959).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 959 9 4 (by norm_num)
    parK08_t957 parK08_t961

theorem parK08_t963 :
    ∀ P ∈ ((aliveB UB07).drop 951).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 951 17 8 (by norm_num)
    parK08_t954 parK08_t962

theorem parK08_t964 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 33 16 (by norm_num)
    parK08_t947 parK08_t963

theorem parK08_t965 :
    ∀ P ∈ ((aliveB UB07).drop 968).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 968 2 1 (by norm_num)
    parK08_s968 parK08_s969

theorem parK08_t966 :
    ∀ P ∈ ((aliveB UB07).drop 970).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 970 2 1 (by norm_num)
    parK08_s970 parK08_s971

theorem parK08_t967 :
    ∀ P ∈ ((aliveB UB07).drop 968).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 968 4 2 (by norm_num)
    parK08_t965 parK08_t966

theorem parK08_t968 :
    ∀ P ∈ ((aliveB UB07).drop 972).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 972 2 1 (by norm_num)
    parK08_s972 parK08_s973

theorem parK08_t969 :
    ∀ P ∈ ((aliveB UB07).drop 974).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 974 2 1 (by norm_num)
    parK08_s974 parK08_s975

theorem parK08_t970 :
    ∀ P ∈ ((aliveB UB07).drop 972).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 972 4 2 (by norm_num)
    parK08_t968 parK08_t969

theorem parK08_t971 :
    ∀ P ∈ ((aliveB UB07).drop 968).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 968 8 4 (by norm_num)
    parK08_t967 parK08_t970

theorem parK08_t972 :
    ∀ P ∈ ((aliveB UB07).drop 976).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 976 2 1 (by norm_num)
    parK08_s976 parK08_s977

theorem parK08_t973 :
    ∀ P ∈ ((aliveB UB07).drop 978).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 978 2 1 (by norm_num)
    parK08_s978 parK08_s979

theorem parK08_t974 :
    ∀ P ∈ ((aliveB UB07).drop 976).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 976 4 2 (by norm_num)
    parK08_t972 parK08_t973

theorem parK08_t975 :
    ∀ P ∈ ((aliveB UB07).drop 980).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 980 2 1 (by norm_num)
    parK08_s980 parK08_s981

theorem parK08_t976 :
    ∀ P ∈ ((aliveB UB07).drop 983).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 983 2 1 (by norm_num)
    parK08_s983 parK08_s984

theorem parK08_t977 :
    ∀ P ∈ ((aliveB UB07).drop 982).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 982 3 1 (by norm_num)
    parK08_s982 parK08_t976

theorem parK08_t978 :
    ∀ P ∈ ((aliveB UB07).drop 980).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 980 5 2 (by norm_num)
    parK08_t975 parK08_t977

theorem parK08_t979 :
    ∀ P ∈ ((aliveB UB07).drop 976).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 976 9 4 (by norm_num)
    parK08_t974 parK08_t978

theorem parK08_t980 :
    ∀ P ∈ ((aliveB UB07).drop 968).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 968 17 8 (by norm_num)
    parK08_t971 parK08_t979

theorem parK08_t981 :
    ∀ P ∈ ((aliveB UB07).drop 985).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 985 2 1 (by norm_num)
    parK08_s985 parK08_s986

theorem parK08_t982 :
    ∀ P ∈ ((aliveB UB07).drop 987).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 987 2 1 (by norm_num)
    parK08_s987 parK08_s988

theorem parK08_t983 :
    ∀ P ∈ ((aliveB UB07).drop 985).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 985 4 2 (by norm_num)
    parK08_t981 parK08_t982

theorem parK08_t984 :
    ∀ P ∈ ((aliveB UB07).drop 989).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 989 2 1 (by norm_num)
    parK08_s989 parK08_s990

theorem parK08_t985 :
    ∀ P ∈ ((aliveB UB07).drop 991).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 991 2 1 (by norm_num)
    parK08_s991 parK08_s992

theorem parK08_t986 :
    ∀ P ∈ ((aliveB UB07).drop 989).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 989 4 2 (by norm_num)
    parK08_t984 parK08_t985

theorem parK08_t987 :
    ∀ P ∈ ((aliveB UB07).drop 985).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 985 8 4 (by norm_num)
    parK08_t983 parK08_t986

theorem parK08_t988 :
    ∀ P ∈ ((aliveB UB07).drop 993).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 993 2 1 (by norm_num)
    parK08_s993 parK08_s994

theorem parK08_t989 :
    ∀ P ∈ ((aliveB UB07).drop 995).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 995 2 1 (by norm_num)
    parK08_s995 parK08_s996

theorem parK08_t990 :
    ∀ P ∈ ((aliveB UB07).drop 993).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 993 4 2 (by norm_num)
    parK08_t988 parK08_t989

theorem parK08_t991 :
    ∀ P ∈ ((aliveB UB07).drop 997).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 997 2 1 (by norm_num)
    parK08_s997 parK08_s998

theorem parK08_t992 :
    ∀ P ∈ ((aliveB UB07).drop 1000).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1000 2 1 (by norm_num)
    parK08_s1000 parK08_s1001

theorem parK08_t993 :
    ∀ P ∈ ((aliveB UB07).drop 999).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 999 3 1 (by norm_num)
    parK08_s999 parK08_t992

theorem parK08_t994 :
    ∀ P ∈ ((aliveB UB07).drop 997).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 997 5 2 (by norm_num)
    parK08_t991 parK08_t993

theorem parK08_t995 :
    ∀ P ∈ ((aliveB UB07).drop 993).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 993 9 4 (by norm_num)
    parK08_t990 parK08_t994

theorem parK08_t996 :
    ∀ P ∈ ((aliveB UB07).drop 985).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 985 17 8 (by norm_num)
    parK08_t987 parK08_t995

theorem parK08_t997 :
    ∀ P ∈ ((aliveB UB07).drop 968).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 968 34 17 (by norm_num)
    parK08_t980 parK08_t996

theorem parK08_t998 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 67 33 (by norm_num)
    parK08_t964 parK08_t997

theorem parK08_t999 :
    ∀ P ∈ ((aliveB UB07).drop 1002).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1002 2 1 (by norm_num)
    parK08_s1002 parK08_s1003

theorem parK08_t1000 :
    ∀ P ∈ ((aliveB UB07).drop 1004).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1004 2 1 (by norm_num)
    parK08_s1004 parK08_s1005

theorem parK08_t1001 :
    ∀ P ∈ ((aliveB UB07).drop 1002).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1002 4 2 (by norm_num)
    parK08_t999 parK08_t1000

theorem parK08_t1002 :
    ∀ P ∈ ((aliveB UB07).drop 1006).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1006 2 1 (by norm_num)
    parK08_s1006 parK08_s1007

theorem parK08_t1003 :
    ∀ P ∈ ((aliveB UB07).drop 1008).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1008 2 1 (by norm_num)
    parK08_s1008 parK08_s1009

theorem parK08_t1004 :
    ∀ P ∈ ((aliveB UB07).drop 1006).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1006 4 2 (by norm_num)
    parK08_t1002 parK08_t1003

theorem parK08_t1005 :
    ∀ P ∈ ((aliveB UB07).drop 1002).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1002 8 4 (by norm_num)
    parK08_t1001 parK08_t1004

theorem parK08_t1006 :
    ∀ P ∈ ((aliveB UB07).drop 1010).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1010 2 1 (by norm_num)
    parK08_s1010 parK08_s1011

theorem parK08_t1007 :
    ∀ P ∈ ((aliveB UB07).drop 1012).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1012 2 1 (by norm_num)
    parK08_s1012 parK08_s1013

theorem parK08_t1008 :
    ∀ P ∈ ((aliveB UB07).drop 1010).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1010 4 2 (by norm_num)
    parK08_t1006 parK08_t1007

theorem parK08_t1009 :
    ∀ P ∈ ((aliveB UB07).drop 1014).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1014 2 1 (by norm_num)
    parK08_s1014 parK08_s1015

theorem parK08_t1010 :
    ∀ P ∈ ((aliveB UB07).drop 1016).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1016 2 1 (by norm_num)
    parK08_s1016 parK08_s1017

theorem parK08_t1011 :
    ∀ P ∈ ((aliveB UB07).drop 1014).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1014 4 2 (by norm_num)
    parK08_t1009 parK08_t1010

theorem parK08_t1012 :
    ∀ P ∈ ((aliveB UB07).drop 1010).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1010 8 4 (by norm_num)
    parK08_t1008 parK08_t1011

theorem parK08_t1013 :
    ∀ P ∈ ((aliveB UB07).drop 1002).take 16,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1002 16 8 (by norm_num)
    parK08_t1005 parK08_t1012

theorem parK08_t1014 :
    ∀ P ∈ ((aliveB UB07).drop 1018).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1018 2 1 (by norm_num)
    parK08_s1018 parK08_s1019

theorem parK08_t1015 :
    ∀ P ∈ ((aliveB UB07).drop 1020).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1020 2 1 (by norm_num)
    parK08_s1020 parK08_s1021

theorem parK08_t1016 :
    ∀ P ∈ ((aliveB UB07).drop 1018).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1018 4 2 (by norm_num)
    parK08_t1014 parK08_t1015

theorem parK08_t1017 :
    ∀ P ∈ ((aliveB UB07).drop 1022).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1022 2 1 (by norm_num)
    parK08_s1022 parK08_s1023

theorem parK08_t1018 :
    ∀ P ∈ ((aliveB UB07).drop 1024).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1024 2 1 (by norm_num)
    parK08_s1024 parK08_s1025

theorem parK08_t1019 :
    ∀ P ∈ ((aliveB UB07).drop 1022).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1022 4 2 (by norm_num)
    parK08_t1017 parK08_t1018

theorem parK08_t1020 :
    ∀ P ∈ ((aliveB UB07).drop 1018).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1018 8 4 (by norm_num)
    parK08_t1016 parK08_t1019

theorem parK08_t1021 :
    ∀ P ∈ ((aliveB UB07).drop 1026).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1026 2 1 (by norm_num)
    parK08_s1026 parK08_s1027

theorem parK08_t1022 :
    ∀ P ∈ ((aliveB UB07).drop 1028).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1028 2 1 (by norm_num)
    parK08_s1028 parK08_s1029

theorem parK08_t1023 :
    ∀ P ∈ ((aliveB UB07).drop 1026).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1026 4 2 (by norm_num)
    parK08_t1021 parK08_t1022

theorem parK08_t1024 :
    ∀ P ∈ ((aliveB UB07).drop 1030).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1030 2 1 (by norm_num)
    parK08_s1030 parK08_s1031

theorem parK08_t1025 :
    ∀ P ∈ ((aliveB UB07).drop 1033).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1033 2 1 (by norm_num)
    parK08_s1033 parK08_s1034

theorem parK08_t1026 :
    ∀ P ∈ ((aliveB UB07).drop 1032).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1032 3 1 (by norm_num)
    parK08_s1032 parK08_t1025

theorem parK08_t1027 :
    ∀ P ∈ ((aliveB UB07).drop 1030).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1030 5 2 (by norm_num)
    parK08_t1024 parK08_t1026

theorem parK08_t1028 :
    ∀ P ∈ ((aliveB UB07).drop 1026).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1026 9 4 (by norm_num)
    parK08_t1023 parK08_t1027

theorem parK08_t1029 :
    ∀ P ∈ ((aliveB UB07).drop 1018).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1018 17 8 (by norm_num)
    parK08_t1020 parK08_t1028

theorem parK08_t1030 :
    ∀ P ∈ ((aliveB UB07).drop 1002).take 33,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1002 33 16 (by norm_num)
    parK08_t1013 parK08_t1029

theorem parK08_t1031 :
    ∀ P ∈ ((aliveB UB07).drop 1035).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1035 2 1 (by norm_num)
    parK08_s1035 parK08_s1036

theorem parK08_t1032 :
    ∀ P ∈ ((aliveB UB07).drop 1037).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1037 2 1 (by norm_num)
    parK08_s1037 parK08_s1038

theorem parK08_t1033 :
    ∀ P ∈ ((aliveB UB07).drop 1035).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1035 4 2 (by norm_num)
    parK08_t1031 parK08_t1032

theorem parK08_t1034 :
    ∀ P ∈ ((aliveB UB07).drop 1039).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1039 2 1 (by norm_num)
    parK08_s1039 parK08_s1040

theorem parK08_t1035 :
    ∀ P ∈ ((aliveB UB07).drop 1041).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1041 2 1 (by norm_num)
    parK08_s1041 parK08_s1042

theorem parK08_t1036 :
    ∀ P ∈ ((aliveB UB07).drop 1039).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1039 4 2 (by norm_num)
    parK08_t1034 parK08_t1035

theorem parK08_t1037 :
    ∀ P ∈ ((aliveB UB07).drop 1035).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1035 8 4 (by norm_num)
    parK08_t1033 parK08_t1036

theorem parK08_t1038 :
    ∀ P ∈ ((aliveB UB07).drop 1043).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1043 2 1 (by norm_num)
    parK08_s1043 parK08_s1044

theorem parK08_t1039 :
    ∀ P ∈ ((aliveB UB07).drop 1045).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1045 2 1 (by norm_num)
    parK08_s1045 parK08_s1046

theorem parK08_t1040 :
    ∀ P ∈ ((aliveB UB07).drop 1043).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1043 4 2 (by norm_num)
    parK08_t1038 parK08_t1039

theorem parK08_t1041 :
    ∀ P ∈ ((aliveB UB07).drop 1047).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1047 2 1 (by norm_num)
    parK08_s1047 parK08_s1048

theorem parK08_t1042 :
    ∀ P ∈ ((aliveB UB07).drop 1050).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1050 2 1 (by norm_num)
    parK08_s1050 parK08_s1051

theorem parK08_t1043 :
    ∀ P ∈ ((aliveB UB07).drop 1049).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1049 3 1 (by norm_num)
    parK08_s1049 parK08_t1042

theorem parK08_t1044 :
    ∀ P ∈ ((aliveB UB07).drop 1047).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1047 5 2 (by norm_num)
    parK08_t1041 parK08_t1043

theorem parK08_t1045 :
    ∀ P ∈ ((aliveB UB07).drop 1043).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1043 9 4 (by norm_num)
    parK08_t1040 parK08_t1044

theorem parK08_t1046 :
    ∀ P ∈ ((aliveB UB07).drop 1035).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1035 17 8 (by norm_num)
    parK08_t1037 parK08_t1045

theorem parK08_t1047 :
    ∀ P ∈ ((aliveB UB07).drop 1052).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1052 2 1 (by norm_num)
    parK08_s1052 parK08_s1053

theorem parK08_t1048 :
    ∀ P ∈ ((aliveB UB07).drop 1054).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1054 2 1 (by norm_num)
    parK08_s1054 parK08_s1055

theorem parK08_t1049 :
    ∀ P ∈ ((aliveB UB07).drop 1052).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1052 4 2 (by norm_num)
    parK08_t1047 parK08_t1048

theorem parK08_t1050 :
    ∀ P ∈ ((aliveB UB07).drop 1056).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1056 2 1 (by norm_num)
    parK08_s1056 parK08_s1057

theorem parK08_t1051 :
    ∀ P ∈ ((aliveB UB07).drop 1058).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1058 2 1 (by norm_num)
    parK08_s1058 parK08_s1059

theorem parK08_t1052 :
    ∀ P ∈ ((aliveB UB07).drop 1056).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1056 4 2 (by norm_num)
    parK08_t1050 parK08_t1051

theorem parK08_t1053 :
    ∀ P ∈ ((aliveB UB07).drop 1052).take 8,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1052 8 4 (by norm_num)
    parK08_t1049 parK08_t1052

theorem parK08_t1054 :
    ∀ P ∈ ((aliveB UB07).drop 1060).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1060 2 1 (by norm_num)
    parK08_s1060 parK08_s1061

theorem parK08_t1055 :
    ∀ P ∈ ((aliveB UB07).drop 1062).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1062 2 1 (by norm_num)
    parK08_s1062 parK08_s1063

theorem parK08_t1056 :
    ∀ P ∈ ((aliveB UB07).drop 1060).take 4,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1060 4 2 (by norm_num)
    parK08_t1054 parK08_t1055

theorem parK08_t1057 :
    ∀ P ∈ ((aliveB UB07).drop 1064).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1064 2 1 (by norm_num)
    parK08_s1064 parK08_s1065

theorem parK08_t1058 :
    ∀ P ∈ ((aliveB UB07).drop 1067).take 2,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1067 2 1 (by norm_num)
    parK08_s1067 parK08_s1068

theorem parK08_t1059 :
    ∀ P ∈ ((aliveB UB07).drop 1066).take 3,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1066 3 1 (by norm_num)
    parK08_s1066 parK08_t1058

theorem parK08_t1060 :
    ∀ P ∈ ((aliveB UB07).drop 1064).take 5,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1064 5 2 (by norm_num)
    parK08_t1057 parK08_t1059

theorem parK08_t1061 :
    ∀ P ∈ ((aliveB UB07).drop 1060).take 9,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1060 9 4 (by norm_num)
    parK08_t1056 parK08_t1060

theorem parK08_t1062 :
    ∀ P ∈ ((aliveB UB07).drop 1052).take 17,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1052 17 8 (by norm_num)
    parK08_t1053 parK08_t1061

theorem parK08_t1063 :
    ∀ P ∈ ((aliveB UB07).drop 1035).take 34,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1035 34 17 (by norm_num)
    parK08_t1046 parK08_t1062

theorem parK08_t1064 :
    ∀ P ∈ ((aliveB UB07).drop 1002).take 67,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 1002 67 33 (by norm_num)
    parK08_t1030 parK08_t1063

theorem parK08_t1065 :
    ∀ P ∈ ((aliveB UB07).drop 935).take 134,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 935 134 67 (by norm_num)
    parK08_t998 parK08_t1064

theorem parK08_t1066 :
    ∀ P ∈ ((aliveB UB07).drop 801).take 268,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 801 268 134 (by norm_num)
    parK08_t932 parK08_t1065

theorem parK08_t1067 :
    ∀ P ∈ ((aliveB UB07).drop 534).take 535,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 534 535 267 (by norm_num)
    parK08_t799 parK08_t1066

theorem parK08_t1068 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 1069,
      ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 1069 534 (by norm_num)
    parK08_t533 parK08_t1067

theorem parK08 :
    ∀ P ∈ aliveB UB07, ParentGood (13 / 50 : ℚ) 7 (by norm_num) UB08 P :=
  forall_of_slice _ 1069 (by decide +kernel) parK08_t1068

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
