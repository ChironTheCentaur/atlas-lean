/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step10_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step10_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step10_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step10_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step10_4

/-! The step to level 10: every parent of level 9 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK10_t1 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 2 1 (by norm_num)
    parK10_s0 parK10_s1

theorem parK10_t2 :
    ∀ P ∈ ((aliveB UB09).drop 2).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 2 2 1 (by norm_num)
    parK10_s2 parK10_s3

theorem parK10_t3 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 4 2 (by norm_num)
    parK10_t1 parK10_t2

theorem parK10_t4 :
    ∀ P ∈ ((aliveB UB09).drop 4).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 4 2 1 (by norm_num)
    parK10_s4 parK10_s5

theorem parK10_t5 :
    ∀ P ∈ ((aliveB UB09).drop 7).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 7 2 1 (by norm_num)
    parK10_s7 parK10_s8

theorem parK10_t6 :
    ∀ P ∈ ((aliveB UB09).drop 6).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 6 3 1 (by norm_num)
    parK10_s6 parK10_t5

theorem parK10_t7 :
    ∀ P ∈ ((aliveB UB09).drop 4).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 4 5 2 (by norm_num)
    parK10_t4 parK10_t6

theorem parK10_t8 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 9 4 (by norm_num)
    parK10_t3 parK10_t7

theorem parK10_t9 :
    ∀ P ∈ ((aliveB UB09).drop 9).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 9 2 1 (by norm_num)
    parK10_s9 parK10_s10

theorem parK10_t10 :
    ∀ P ∈ ((aliveB UB09).drop 11).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 11 2 1 (by norm_num)
    parK10_s11 parK10_s12

theorem parK10_t11 :
    ∀ P ∈ ((aliveB UB09).drop 9).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 9 4 2 (by norm_num)
    parK10_t9 parK10_t10

theorem parK10_t12 :
    ∀ P ∈ ((aliveB UB09).drop 13).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 13 2 1 (by norm_num)
    parK10_s13 parK10_s14

theorem parK10_t13 :
    ∀ P ∈ ((aliveB UB09).drop 16).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 16 2 1 (by norm_num)
    parK10_s16 parK10_s17

theorem parK10_t14 :
    ∀ P ∈ ((aliveB UB09).drop 15).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 15 3 1 (by norm_num)
    parK10_s15 parK10_t13

theorem parK10_t15 :
    ∀ P ∈ ((aliveB UB09).drop 13).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 13 5 2 (by norm_num)
    parK10_t12 parK10_t14

theorem parK10_t16 :
    ∀ P ∈ ((aliveB UB09).drop 9).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 9 9 4 (by norm_num)
    parK10_t11 parK10_t15

theorem parK10_t17 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 18,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 18 9 (by norm_num)
    parK10_t8 parK10_t16

theorem parK10_t18 :
    ∀ P ∈ ((aliveB UB09).drop 18).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 18 2 1 (by norm_num)
    parK10_s18 parK10_s19

theorem parK10_t19 :
    ∀ P ∈ ((aliveB UB09).drop 20).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 20 2 1 (by norm_num)
    parK10_s20 parK10_s21

theorem parK10_t20 :
    ∀ P ∈ ((aliveB UB09).drop 18).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 18 4 2 (by norm_num)
    parK10_t18 parK10_t19

theorem parK10_t21 :
    ∀ P ∈ ((aliveB UB09).drop 22).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 22 2 1 (by norm_num)
    parK10_s22 parK10_s23

theorem parK10_t22 :
    ∀ P ∈ ((aliveB UB09).drop 25).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 25 2 1 (by norm_num)
    parK10_s25 parK10_s26

theorem parK10_t23 :
    ∀ P ∈ ((aliveB UB09).drop 24).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 24 3 1 (by norm_num)
    parK10_s24 parK10_t22

theorem parK10_t24 :
    ∀ P ∈ ((aliveB UB09).drop 22).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 22 5 2 (by norm_num)
    parK10_t21 parK10_t23

theorem parK10_t25 :
    ∀ P ∈ ((aliveB UB09).drop 18).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 18 9 4 (by norm_num)
    parK10_t20 parK10_t24

theorem parK10_t26 :
    ∀ P ∈ ((aliveB UB09).drop 27).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 27 2 1 (by norm_num)
    parK10_s27 parK10_s28

theorem parK10_t27 :
    ∀ P ∈ ((aliveB UB09).drop 30).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 30 2 1 (by norm_num)
    parK10_s30 parK10_s31

theorem parK10_t28 :
    ∀ P ∈ ((aliveB UB09).drop 29).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 29 3 1 (by norm_num)
    parK10_s29 parK10_t27

theorem parK10_t29 :
    ∀ P ∈ ((aliveB UB09).drop 27).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 27 5 2 (by norm_num)
    parK10_t26 parK10_t28

theorem parK10_t30 :
    ∀ P ∈ ((aliveB UB09).drop 32).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 32 2 1 (by norm_num)
    parK10_s32 parK10_s33

theorem parK10_t31 :
    ∀ P ∈ ((aliveB UB09).drop 35).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 35 2 1 (by norm_num)
    parK10_s35 parK10_s36

theorem parK10_t32 :
    ∀ P ∈ ((aliveB UB09).drop 34).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 34 3 1 (by norm_num)
    parK10_s34 parK10_t31

theorem parK10_t33 :
    ∀ P ∈ ((aliveB UB09).drop 32).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 32 5 2 (by norm_num)
    parK10_t30 parK10_t32

theorem parK10_t34 :
    ∀ P ∈ ((aliveB UB09).drop 27).take 10,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 27 10 5 (by norm_num)
    parK10_t29 parK10_t33

theorem parK10_t35 :
    ∀ P ∈ ((aliveB UB09).drop 18).take 19,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 18 19 9 (by norm_num)
    parK10_t25 parK10_t34

theorem parK10_t36 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 37,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 37 18 (by norm_num)
    parK10_t17 parK10_t35

theorem parK10_t37 :
    ∀ P ∈ ((aliveB UB09).drop 37).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 37 2 1 (by norm_num)
    parK10_s37 parK10_s38

theorem parK10_t38 :
    ∀ P ∈ ((aliveB UB09).drop 39).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 39 2 1 (by norm_num)
    parK10_s39 parK10_s40

theorem parK10_t39 :
    ∀ P ∈ ((aliveB UB09).drop 37).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 37 4 2 (by norm_num)
    parK10_t37 parK10_t38

theorem parK10_t40 :
    ∀ P ∈ ((aliveB UB09).drop 41).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 41 2 1 (by norm_num)
    parK10_s41 parK10_s42

theorem parK10_t41 :
    ∀ P ∈ ((aliveB UB09).drop 44).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 44 2 1 (by norm_num)
    parK10_s44 parK10_s45

theorem parK10_t42 :
    ∀ P ∈ ((aliveB UB09).drop 43).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 43 3 1 (by norm_num)
    parK10_s43 parK10_t41

theorem parK10_t43 :
    ∀ P ∈ ((aliveB UB09).drop 41).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 41 5 2 (by norm_num)
    parK10_t40 parK10_t42

theorem parK10_t44 :
    ∀ P ∈ ((aliveB UB09).drop 37).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 37 9 4 (by norm_num)
    parK10_t39 parK10_t43

theorem parK10_t45 :
    ∀ P ∈ ((aliveB UB09).drop 46).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 46 2 1 (by norm_num)
    parK10_s46 parK10_s47

theorem parK10_t46 :
    ∀ P ∈ ((aliveB UB09).drop 48).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 48 2 1 (by norm_num)
    parK10_s48 parK10_s49

theorem parK10_t47 :
    ∀ P ∈ ((aliveB UB09).drop 46).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 46 4 2 (by norm_num)
    parK10_t45 parK10_t46

theorem parK10_t48 :
    ∀ P ∈ ((aliveB UB09).drop 50).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 50 2 1 (by norm_num)
    parK10_s50 parK10_s51

theorem parK10_t49 :
    ∀ P ∈ ((aliveB UB09).drop 53).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 53 2 1 (by norm_num)
    parK10_s53 parK10_s54

theorem parK10_t50 :
    ∀ P ∈ ((aliveB UB09).drop 52).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 52 3 1 (by norm_num)
    parK10_s52 parK10_t49

theorem parK10_t51 :
    ∀ P ∈ ((aliveB UB09).drop 50).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 50 5 2 (by norm_num)
    parK10_t48 parK10_t50

theorem parK10_t52 :
    ∀ P ∈ ((aliveB UB09).drop 46).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 46 9 4 (by norm_num)
    parK10_t47 parK10_t51

theorem parK10_t53 :
    ∀ P ∈ ((aliveB UB09).drop 37).take 18,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 37 18 9 (by norm_num)
    parK10_t44 parK10_t52

theorem parK10_t54 :
    ∀ P ∈ ((aliveB UB09).drop 55).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 55 2 1 (by norm_num)
    parK10_s55 parK10_s56

theorem parK10_t55 :
    ∀ P ∈ ((aliveB UB09).drop 57).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 57 2 1 (by norm_num)
    parK10_s57 parK10_s58

theorem parK10_t56 :
    ∀ P ∈ ((aliveB UB09).drop 55).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 55 4 2 (by norm_num)
    parK10_t54 parK10_t55

theorem parK10_t57 :
    ∀ P ∈ ((aliveB UB09).drop 59).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 59 2 1 (by norm_num)
    parK10_s59 parK10_s60

theorem parK10_t58 :
    ∀ P ∈ ((aliveB UB09).drop 62).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 62 2 1 (by norm_num)
    parK10_s62 parK10_s63

theorem parK10_t59 :
    ∀ P ∈ ((aliveB UB09).drop 61).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 61 3 1 (by norm_num)
    parK10_s61 parK10_t58

theorem parK10_t60 :
    ∀ P ∈ ((aliveB UB09).drop 59).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 59 5 2 (by norm_num)
    parK10_t57 parK10_t59

theorem parK10_t61 :
    ∀ P ∈ ((aliveB UB09).drop 55).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 55 9 4 (by norm_num)
    parK10_t56 parK10_t60

theorem parK10_t62 :
    ∀ P ∈ ((aliveB UB09).drop 64).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 64 2 1 (by norm_num)
    parK10_s64 parK10_s65

theorem parK10_t63 :
    ∀ P ∈ ((aliveB UB09).drop 67).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 67 2 1 (by norm_num)
    parK10_s67 parK10_s68

theorem parK10_t64 :
    ∀ P ∈ ((aliveB UB09).drop 66).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 66 3 1 (by norm_num)
    parK10_s66 parK10_t63

theorem parK10_t65 :
    ∀ P ∈ ((aliveB UB09).drop 64).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 64 5 2 (by norm_num)
    parK10_t62 parK10_t64

theorem parK10_t66 :
    ∀ P ∈ ((aliveB UB09).drop 69).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 69 2 1 (by norm_num)
    parK10_s69 parK10_s70

theorem parK10_t67 :
    ∀ P ∈ ((aliveB UB09).drop 72).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 72 2 1 (by norm_num)
    parK10_s72 parK10_s73

theorem parK10_t68 :
    ∀ P ∈ ((aliveB UB09).drop 71).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 71 3 1 (by norm_num)
    parK10_s71 parK10_t67

theorem parK10_t69 :
    ∀ P ∈ ((aliveB UB09).drop 69).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 69 5 2 (by norm_num)
    parK10_t66 parK10_t68

theorem parK10_t70 :
    ∀ P ∈ ((aliveB UB09).drop 64).take 10,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 64 10 5 (by norm_num)
    parK10_t65 parK10_t69

theorem parK10_t71 :
    ∀ P ∈ ((aliveB UB09).drop 55).take 19,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 55 19 9 (by norm_num)
    parK10_t61 parK10_t70

theorem parK10_t72 :
    ∀ P ∈ ((aliveB UB09).drop 37).take 37,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 37 37 18 (by norm_num)
    parK10_t53 parK10_t71

theorem parK10_t73 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 74,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 74 37 (by norm_num)
    parK10_t36 parK10_t72

theorem parK10_t74 :
    ∀ P ∈ ((aliveB UB09).drop 74).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 74 2 1 (by norm_num)
    parK10_s74 parK10_s75

theorem parK10_t75 :
    ∀ P ∈ ((aliveB UB09).drop 76).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 76 2 1 (by norm_num)
    parK10_s76 parK10_s77

theorem parK10_t76 :
    ∀ P ∈ ((aliveB UB09).drop 74).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 74 4 2 (by norm_num)
    parK10_t74 parK10_t75

theorem parK10_t77 :
    ∀ P ∈ ((aliveB UB09).drop 78).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 78 2 1 (by norm_num)
    parK10_s78 parK10_s79

theorem parK10_t78 :
    ∀ P ∈ ((aliveB UB09).drop 81).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 81 2 1 (by norm_num)
    parK10_s81 parK10_s82

theorem parK10_t79 :
    ∀ P ∈ ((aliveB UB09).drop 80).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 80 3 1 (by norm_num)
    parK10_s80 parK10_t78

theorem parK10_t80 :
    ∀ P ∈ ((aliveB UB09).drop 78).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 78 5 2 (by norm_num)
    parK10_t77 parK10_t79

theorem parK10_t81 :
    ∀ P ∈ ((aliveB UB09).drop 74).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 74 9 4 (by norm_num)
    parK10_t76 parK10_t80

theorem parK10_t82 :
    ∀ P ∈ ((aliveB UB09).drop 83).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 83 2 1 (by norm_num)
    parK10_s83 parK10_s84

theorem parK10_t83 :
    ∀ P ∈ ((aliveB UB09).drop 85).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 85 2 1 (by norm_num)
    parK10_s85 parK10_s86

theorem parK10_t84 :
    ∀ P ∈ ((aliveB UB09).drop 83).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 83 4 2 (by norm_num)
    parK10_t82 parK10_t83

theorem parK10_t85 :
    ∀ P ∈ ((aliveB UB09).drop 87).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 87 2 1 (by norm_num)
    parK10_s87 parK10_s88

theorem parK10_t86 :
    ∀ P ∈ ((aliveB UB09).drop 90).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 90 2 1 (by norm_num)
    parK10_s90 parK10_s91

theorem parK10_t87 :
    ∀ P ∈ ((aliveB UB09).drop 89).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 89 3 1 (by norm_num)
    parK10_s89 parK10_t86

theorem parK10_t88 :
    ∀ P ∈ ((aliveB UB09).drop 87).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 87 5 2 (by norm_num)
    parK10_t85 parK10_t87

theorem parK10_t89 :
    ∀ P ∈ ((aliveB UB09).drop 83).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 83 9 4 (by norm_num)
    parK10_t84 parK10_t88

theorem parK10_t90 :
    ∀ P ∈ ((aliveB UB09).drop 74).take 18,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 74 18 9 (by norm_num)
    parK10_t81 parK10_t89

theorem parK10_t91 :
    ∀ P ∈ ((aliveB UB09).drop 92).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 92 2 1 (by norm_num)
    parK10_s92 parK10_s93

theorem parK10_t92 :
    ∀ P ∈ ((aliveB UB09).drop 94).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 94 2 1 (by norm_num)
    parK10_s94 parK10_s95

theorem parK10_t93 :
    ∀ P ∈ ((aliveB UB09).drop 92).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 92 4 2 (by norm_num)
    parK10_t91 parK10_t92

theorem parK10_t94 :
    ∀ P ∈ ((aliveB UB09).drop 96).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 96 2 1 (by norm_num)
    parK10_s96 parK10_s97

theorem parK10_t95 :
    ∀ P ∈ ((aliveB UB09).drop 99).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 99 2 1 (by norm_num)
    parK10_s99 parK10_s100

theorem parK10_t96 :
    ∀ P ∈ ((aliveB UB09).drop 98).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 98 3 1 (by norm_num)
    parK10_s98 parK10_t95

theorem parK10_t97 :
    ∀ P ∈ ((aliveB UB09).drop 96).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 96 5 2 (by norm_num)
    parK10_t94 parK10_t96

theorem parK10_t98 :
    ∀ P ∈ ((aliveB UB09).drop 92).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 92 9 4 (by norm_num)
    parK10_t93 parK10_t97

theorem parK10_t99 :
    ∀ P ∈ ((aliveB UB09).drop 101).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 101 2 1 (by norm_num)
    parK10_s101 parK10_s102

theorem parK10_t100 :
    ∀ P ∈ ((aliveB UB09).drop 104).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 104 2 1 (by norm_num)
    parK10_s104 parK10_s105

theorem parK10_t101 :
    ∀ P ∈ ((aliveB UB09).drop 103).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 103 3 1 (by norm_num)
    parK10_s103 parK10_t100

theorem parK10_t102 :
    ∀ P ∈ ((aliveB UB09).drop 101).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 101 5 2 (by norm_num)
    parK10_t99 parK10_t101

theorem parK10_t103 :
    ∀ P ∈ ((aliveB UB09).drop 106).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 106 2 1 (by norm_num)
    parK10_s106 parK10_s107

theorem parK10_t104 :
    ∀ P ∈ ((aliveB UB09).drop 109).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 109 2 1 (by norm_num)
    parK10_s109 parK10_s110

theorem parK10_t105 :
    ∀ P ∈ ((aliveB UB09).drop 108).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 108 3 1 (by norm_num)
    parK10_s108 parK10_t104

theorem parK10_t106 :
    ∀ P ∈ ((aliveB UB09).drop 106).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 106 5 2 (by norm_num)
    parK10_t103 parK10_t105

theorem parK10_t107 :
    ∀ P ∈ ((aliveB UB09).drop 101).take 10,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 101 10 5 (by norm_num)
    parK10_t102 parK10_t106

theorem parK10_t108 :
    ∀ P ∈ ((aliveB UB09).drop 92).take 19,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 92 19 9 (by norm_num)
    parK10_t98 parK10_t107

theorem parK10_t109 :
    ∀ P ∈ ((aliveB UB09).drop 74).take 37,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 74 37 18 (by norm_num)
    parK10_t90 parK10_t108

theorem parK10_t110 :
    ∀ P ∈ ((aliveB UB09).drop 111).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 111 2 1 (by norm_num)
    parK10_s111 parK10_s112

theorem parK10_t111 :
    ∀ P ∈ ((aliveB UB09).drop 113).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 113 2 1 (by norm_num)
    parK10_s113 parK10_s114

theorem parK10_t112 :
    ∀ P ∈ ((aliveB UB09).drop 111).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 111 4 2 (by norm_num)
    parK10_t110 parK10_t111

theorem parK10_t113 :
    ∀ P ∈ ((aliveB UB09).drop 115).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 115 2 1 (by norm_num)
    parK10_s115 parK10_s116

theorem parK10_t114 :
    ∀ P ∈ ((aliveB UB09).drop 118).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 118 2 1 (by norm_num)
    parK10_s118 parK10_s119

theorem parK10_t115 :
    ∀ P ∈ ((aliveB UB09).drop 117).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 117 3 1 (by norm_num)
    parK10_s117 parK10_t114

theorem parK10_t116 :
    ∀ P ∈ ((aliveB UB09).drop 115).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 115 5 2 (by norm_num)
    parK10_t113 parK10_t115

theorem parK10_t117 :
    ∀ P ∈ ((aliveB UB09).drop 111).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 111 9 4 (by norm_num)
    parK10_t112 parK10_t116

theorem parK10_t118 :
    ∀ P ∈ ((aliveB UB09).drop 120).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 120 2 1 (by norm_num)
    parK10_s120 parK10_s121

theorem parK10_t119 :
    ∀ P ∈ ((aliveB UB09).drop 122).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 122 2 1 (by norm_num)
    parK10_s122 parK10_s123

theorem parK10_t120 :
    ∀ P ∈ ((aliveB UB09).drop 120).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 120 4 2 (by norm_num)
    parK10_t118 parK10_t119

theorem parK10_t121 :
    ∀ P ∈ ((aliveB UB09).drop 124).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 124 2 1 (by norm_num)
    parK10_s124 parK10_s125

theorem parK10_t122 :
    ∀ P ∈ ((aliveB UB09).drop 127).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 127 2 1 (by norm_num)
    parK10_s127 parK10_s128

theorem parK10_t123 :
    ∀ P ∈ ((aliveB UB09).drop 126).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 126 3 1 (by norm_num)
    parK10_s126 parK10_t122

theorem parK10_t124 :
    ∀ P ∈ ((aliveB UB09).drop 124).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 124 5 2 (by norm_num)
    parK10_t121 parK10_t123

theorem parK10_t125 :
    ∀ P ∈ ((aliveB UB09).drop 120).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 120 9 4 (by norm_num)
    parK10_t120 parK10_t124

theorem parK10_t126 :
    ∀ P ∈ ((aliveB UB09).drop 111).take 18,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 111 18 9 (by norm_num)
    parK10_t117 parK10_t125

theorem parK10_t127 :
    ∀ P ∈ ((aliveB UB09).drop 129).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 129 2 1 (by norm_num)
    parK10_s129 parK10_s130

theorem parK10_t128 :
    ∀ P ∈ ((aliveB UB09).drop 131).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 131 2 1 (by norm_num)
    parK10_s131 parK10_s132

theorem parK10_t129 :
    ∀ P ∈ ((aliveB UB09).drop 129).take 4,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 129 4 2 (by norm_num)
    parK10_t127 parK10_t128

theorem parK10_t130 :
    ∀ P ∈ ((aliveB UB09).drop 133).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 133 2 1 (by norm_num)
    parK10_s133 parK10_s134

theorem parK10_t131 :
    ∀ P ∈ ((aliveB UB09).drop 136).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 136 2 1 (by norm_num)
    parK10_s136 parK10_s137

theorem parK10_t132 :
    ∀ P ∈ ((aliveB UB09).drop 135).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 135 3 1 (by norm_num)
    parK10_s135 parK10_t131

theorem parK10_t133 :
    ∀ P ∈ ((aliveB UB09).drop 133).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 133 5 2 (by norm_num)
    parK10_t130 parK10_t132

theorem parK10_t134 :
    ∀ P ∈ ((aliveB UB09).drop 129).take 9,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 129 9 4 (by norm_num)
    parK10_t129 parK10_t133

theorem parK10_t135 :
    ∀ P ∈ ((aliveB UB09).drop 138).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 138 2 1 (by norm_num)
    parK10_s138 parK10_s139

theorem parK10_t136 :
    ∀ P ∈ ((aliveB UB09).drop 141).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 141 2 1 (by norm_num)
    parK10_s141 parK10_s142

theorem parK10_t137 :
    ∀ P ∈ ((aliveB UB09).drop 140).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 140 3 1 (by norm_num)
    parK10_s140 parK10_t136

theorem parK10_t138 :
    ∀ P ∈ ((aliveB UB09).drop 138).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 138 5 2 (by norm_num)
    parK10_t135 parK10_t137

theorem parK10_t139 :
    ∀ P ∈ ((aliveB UB09).drop 143).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 143 2 1 (by norm_num)
    parK10_s143 parK10_s144

theorem parK10_t140 :
    ∀ P ∈ ((aliveB UB09).drop 146).take 2,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 146 2 1 (by norm_num)
    parK10_s146 parK10_s147

theorem parK10_t141 :
    ∀ P ∈ ((aliveB UB09).drop 145).take 3,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 145 3 1 (by norm_num)
    parK10_s145 parK10_t140

theorem parK10_t142 :
    ∀ P ∈ ((aliveB UB09).drop 143).take 5,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 143 5 2 (by norm_num)
    parK10_t139 parK10_t141

theorem parK10_t143 :
    ∀ P ∈ ((aliveB UB09).drop 138).take 10,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 138 10 5 (by norm_num)
    parK10_t138 parK10_t142

theorem parK10_t144 :
    ∀ P ∈ ((aliveB UB09).drop 129).take 19,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 129 19 9 (by norm_num)
    parK10_t134 parK10_t143

theorem parK10_t145 :
    ∀ P ∈ ((aliveB UB09).drop 111).take 37,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 111 37 18 (by norm_num)
    parK10_t126 parK10_t144

theorem parK10_t146 :
    ∀ P ∈ ((aliveB UB09).drop 74).take 74,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 74 74 37 (by norm_num)
    parK10_t109 parK10_t145

theorem parK10_t147 :
    ∀ P ∈ ((aliveB UB09).drop 0).take 148,
      ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_slice_split _ 0 148 74 (by norm_num)
    parK10_t73 parK10_t146

theorem parK10 :
    ∀ P ∈ aliveB UB09, ParentGood (18 / 100 : ℚ) 9 (by norm_num) UB10 P :=
  forall_of_slice _ 148 (by decide +kernel) parK10_t147

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
