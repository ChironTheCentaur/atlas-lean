/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step09_6

/-! The step to level 9: every parent of level 8 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK09_t1 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 2 1 (by norm_num)
    parK09_s0 parK09_s1

theorem parK09_t2 :
    ∀ P ∈ ((aliveB UB08).drop 2).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 2 2 1 (by norm_num)
    parK09_s2 parK09_s3

theorem parK09_t3 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 4 2 (by norm_num)
    parK09_t1 parK09_t2

theorem parK09_t4 :
    ∀ P ∈ ((aliveB UB08).drop 4).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 4 2 1 (by norm_num)
    parK09_s4 parK09_s5

theorem parK09_t5 :
    ∀ P ∈ ((aliveB UB08).drop 6).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 6 2 1 (by norm_num)
    parK09_s6 parK09_s7

theorem parK09_t6 :
    ∀ P ∈ ((aliveB UB08).drop 4).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 4 4 2 (by norm_num)
    parK09_t4 parK09_t5

theorem parK09_t7 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 8,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 8 4 (by norm_num)
    parK09_t3 parK09_t6

theorem parK09_t8 :
    ∀ P ∈ ((aliveB UB08).drop 8).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 8 2 1 (by norm_num)
    parK09_s8 parK09_s9

theorem parK09_t9 :
    ∀ P ∈ ((aliveB UB08).drop 10).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 10 2 1 (by norm_num)
    parK09_s10 parK09_s11

theorem parK09_t10 :
    ∀ P ∈ ((aliveB UB08).drop 8).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 8 4 2 (by norm_num)
    parK09_t8 parK09_t9

theorem parK09_t11 :
    ∀ P ∈ ((aliveB UB08).drop 12).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 12 2 1 (by norm_num)
    parK09_s12 parK09_s13

theorem parK09_t12 :
    ∀ P ∈ ((aliveB UB08).drop 15).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 15 2 1 (by norm_num)
    parK09_s15 parK09_s16

theorem parK09_t13 :
    ∀ P ∈ ((aliveB UB08).drop 14).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 14 3 1 (by norm_num)
    parK09_s14 parK09_t12

theorem parK09_t14 :
    ∀ P ∈ ((aliveB UB08).drop 12).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 12 5 2 (by norm_num)
    parK09_t11 parK09_t13

theorem parK09_t15 :
    ∀ P ∈ ((aliveB UB08).drop 8).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 8 9 4 (by norm_num)
    parK09_t10 parK09_t14

theorem parK09_t16 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 17,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 17 8 (by norm_num)
    parK09_t7 parK09_t15

theorem parK09_t17 :
    ∀ P ∈ ((aliveB UB08).drop 17).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 17 2 1 (by norm_num)
    parK09_s17 parK09_s18

theorem parK09_t18 :
    ∀ P ∈ ((aliveB UB08).drop 19).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 19 2 1 (by norm_num)
    parK09_s19 parK09_s20

theorem parK09_t19 :
    ∀ P ∈ ((aliveB UB08).drop 17).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 17 4 2 (by norm_num)
    parK09_t17 parK09_t18

theorem parK09_t20 :
    ∀ P ∈ ((aliveB UB08).drop 21).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 21 2 1 (by norm_num)
    parK09_s21 parK09_s22

theorem parK09_t21 :
    ∀ P ∈ ((aliveB UB08).drop 24).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 24 2 1 (by norm_num)
    parK09_s24 parK09_s25

theorem parK09_t22 :
    ∀ P ∈ ((aliveB UB08).drop 23).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 23 3 1 (by norm_num)
    parK09_s23 parK09_t21

theorem parK09_t23 :
    ∀ P ∈ ((aliveB UB08).drop 21).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 21 5 2 (by norm_num)
    parK09_t20 parK09_t22

theorem parK09_t24 :
    ∀ P ∈ ((aliveB UB08).drop 17).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 17 9 4 (by norm_num)
    parK09_t19 parK09_t23

theorem parK09_t25 :
    ∀ P ∈ ((aliveB UB08).drop 26).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 26 2 1 (by norm_num)
    parK09_s26 parK09_s27

theorem parK09_t26 :
    ∀ P ∈ ((aliveB UB08).drop 28).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 28 2 1 (by norm_num)
    parK09_s28 parK09_s29

theorem parK09_t27 :
    ∀ P ∈ ((aliveB UB08).drop 26).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 26 4 2 (by norm_num)
    parK09_t25 parK09_t26

theorem parK09_t28 :
    ∀ P ∈ ((aliveB UB08).drop 30).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 30 2 1 (by norm_num)
    parK09_s30 parK09_s31

theorem parK09_t29 :
    ∀ P ∈ ((aliveB UB08).drop 33).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 33 2 1 (by norm_num)
    parK09_s33 parK09_s34

theorem parK09_t30 :
    ∀ P ∈ ((aliveB UB08).drop 32).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 32 3 1 (by norm_num)
    parK09_s32 parK09_t29

theorem parK09_t31 :
    ∀ P ∈ ((aliveB UB08).drop 30).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 30 5 2 (by norm_num)
    parK09_t28 parK09_t30

theorem parK09_t32 :
    ∀ P ∈ ((aliveB UB08).drop 26).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 26 9 4 (by norm_num)
    parK09_t27 parK09_t31

theorem parK09_t33 :
    ∀ P ∈ ((aliveB UB08).drop 17).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 17 18 9 (by norm_num)
    parK09_t24 parK09_t32

theorem parK09_t34 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 35,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 35 17 (by norm_num)
    parK09_t16 parK09_t33

theorem parK09_t35 :
    ∀ P ∈ ((aliveB UB08).drop 35).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 35 2 1 (by norm_num)
    parK09_s35 parK09_s36

theorem parK09_t36 :
    ∀ P ∈ ((aliveB UB08).drop 37).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 37 2 1 (by norm_num)
    parK09_s37 parK09_s38

theorem parK09_t37 :
    ∀ P ∈ ((aliveB UB08).drop 35).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 35 4 2 (by norm_num)
    parK09_t35 parK09_t36

theorem parK09_t38 :
    ∀ P ∈ ((aliveB UB08).drop 39).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 39 2 1 (by norm_num)
    parK09_s39 parK09_s40

theorem parK09_t39 :
    ∀ P ∈ ((aliveB UB08).drop 42).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 42 2 1 (by norm_num)
    parK09_s42 parK09_s43

theorem parK09_t40 :
    ∀ P ∈ ((aliveB UB08).drop 41).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 41 3 1 (by norm_num)
    parK09_s41 parK09_t39

theorem parK09_t41 :
    ∀ P ∈ ((aliveB UB08).drop 39).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 39 5 2 (by norm_num)
    parK09_t38 parK09_t40

theorem parK09_t42 :
    ∀ P ∈ ((aliveB UB08).drop 35).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 35 9 4 (by norm_num)
    parK09_t37 parK09_t41

theorem parK09_t43 :
    ∀ P ∈ ((aliveB UB08).drop 44).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 44 2 1 (by norm_num)
    parK09_s44 parK09_s45

theorem parK09_t44 :
    ∀ P ∈ ((aliveB UB08).drop 46).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 46 2 1 (by norm_num)
    parK09_s46 parK09_s47

theorem parK09_t45 :
    ∀ P ∈ ((aliveB UB08).drop 44).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 44 4 2 (by norm_num)
    parK09_t43 parK09_t44

theorem parK09_t46 :
    ∀ P ∈ ((aliveB UB08).drop 48).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 48 2 1 (by norm_num)
    parK09_s48 parK09_s49

theorem parK09_t47 :
    ∀ P ∈ ((aliveB UB08).drop 51).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 51 2 1 (by norm_num)
    parK09_s51 parK09_s52

theorem parK09_t48 :
    ∀ P ∈ ((aliveB UB08).drop 50).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 50 3 1 (by norm_num)
    parK09_s50 parK09_t47

theorem parK09_t49 :
    ∀ P ∈ ((aliveB UB08).drop 48).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 48 5 2 (by norm_num)
    parK09_t46 parK09_t48

theorem parK09_t50 :
    ∀ P ∈ ((aliveB UB08).drop 44).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 44 9 4 (by norm_num)
    parK09_t45 parK09_t49

theorem parK09_t51 :
    ∀ P ∈ ((aliveB UB08).drop 35).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 35 18 9 (by norm_num)
    parK09_t42 parK09_t50

theorem parK09_t52 :
    ∀ P ∈ ((aliveB UB08).drop 53).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 53 2 1 (by norm_num)
    parK09_s53 parK09_s54

theorem parK09_t53 :
    ∀ P ∈ ((aliveB UB08).drop 55).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 55 2 1 (by norm_num)
    parK09_s55 parK09_s56

theorem parK09_t54 :
    ∀ P ∈ ((aliveB UB08).drop 53).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 53 4 2 (by norm_num)
    parK09_t52 parK09_t53

theorem parK09_t55 :
    ∀ P ∈ ((aliveB UB08).drop 57).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 57 2 1 (by norm_num)
    parK09_s57 parK09_s58

theorem parK09_t56 :
    ∀ P ∈ ((aliveB UB08).drop 60).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 60 2 1 (by norm_num)
    parK09_s60 parK09_s61

theorem parK09_t57 :
    ∀ P ∈ ((aliveB UB08).drop 59).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 59 3 1 (by norm_num)
    parK09_s59 parK09_t56

theorem parK09_t58 :
    ∀ P ∈ ((aliveB UB08).drop 57).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 57 5 2 (by norm_num)
    parK09_t55 parK09_t57

theorem parK09_t59 :
    ∀ P ∈ ((aliveB UB08).drop 53).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 53 9 4 (by norm_num)
    parK09_t54 parK09_t58

theorem parK09_t60 :
    ∀ P ∈ ((aliveB UB08).drop 62).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 62 2 1 (by norm_num)
    parK09_s62 parK09_s63

theorem parK09_t61 :
    ∀ P ∈ ((aliveB UB08).drop 64).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 64 2 1 (by norm_num)
    parK09_s64 parK09_s65

theorem parK09_t62 :
    ∀ P ∈ ((aliveB UB08).drop 62).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 62 4 2 (by norm_num)
    parK09_t60 parK09_t61

theorem parK09_t63 :
    ∀ P ∈ ((aliveB UB08).drop 66).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 66 2 1 (by norm_num)
    parK09_s66 parK09_s67

theorem parK09_t64 :
    ∀ P ∈ ((aliveB UB08).drop 69).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 69 2 1 (by norm_num)
    parK09_s69 parK09_s70

theorem parK09_t65 :
    ∀ P ∈ ((aliveB UB08).drop 68).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 68 3 1 (by norm_num)
    parK09_s68 parK09_t64

theorem parK09_t66 :
    ∀ P ∈ ((aliveB UB08).drop 66).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 66 5 2 (by norm_num)
    parK09_t63 parK09_t65

theorem parK09_t67 :
    ∀ P ∈ ((aliveB UB08).drop 62).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 62 9 4 (by norm_num)
    parK09_t62 parK09_t66

theorem parK09_t68 :
    ∀ P ∈ ((aliveB UB08).drop 53).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 53 18 9 (by norm_num)
    parK09_t59 parK09_t67

theorem parK09_t69 :
    ∀ P ∈ ((aliveB UB08).drop 35).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 35 36 18 (by norm_num)
    parK09_t51 parK09_t68

theorem parK09_t70 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 71,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 71 35 (by norm_num)
    parK09_t34 parK09_t69

theorem parK09_t71 :
    ∀ P ∈ ((aliveB UB08).drop 71).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 71 2 1 (by norm_num)
    parK09_s71 parK09_s72

theorem parK09_t72 :
    ∀ P ∈ ((aliveB UB08).drop 73).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 73 2 1 (by norm_num)
    parK09_s73 parK09_s74

theorem parK09_t73 :
    ∀ P ∈ ((aliveB UB08).drop 71).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 71 4 2 (by norm_num)
    parK09_t71 parK09_t72

theorem parK09_t74 :
    ∀ P ∈ ((aliveB UB08).drop 75).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 75 2 1 (by norm_num)
    parK09_s75 parK09_s76

theorem parK09_t75 :
    ∀ P ∈ ((aliveB UB08).drop 78).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 78 2 1 (by norm_num)
    parK09_s78 parK09_s79

theorem parK09_t76 :
    ∀ P ∈ ((aliveB UB08).drop 77).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 77 3 1 (by norm_num)
    parK09_s77 parK09_t75

theorem parK09_t77 :
    ∀ P ∈ ((aliveB UB08).drop 75).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 75 5 2 (by norm_num)
    parK09_t74 parK09_t76

theorem parK09_t78 :
    ∀ P ∈ ((aliveB UB08).drop 71).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 71 9 4 (by norm_num)
    parK09_t73 parK09_t77

theorem parK09_t79 :
    ∀ P ∈ ((aliveB UB08).drop 80).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 80 2 1 (by norm_num)
    parK09_s80 parK09_s81

theorem parK09_t80 :
    ∀ P ∈ ((aliveB UB08).drop 82).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 82 2 1 (by norm_num)
    parK09_s82 parK09_s83

theorem parK09_t81 :
    ∀ P ∈ ((aliveB UB08).drop 80).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 80 4 2 (by norm_num)
    parK09_t79 parK09_t80

theorem parK09_t82 :
    ∀ P ∈ ((aliveB UB08).drop 84).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 84 2 1 (by norm_num)
    parK09_s84 parK09_s85

theorem parK09_t83 :
    ∀ P ∈ ((aliveB UB08).drop 87).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 87 2 1 (by norm_num)
    parK09_s87 parK09_s88

theorem parK09_t84 :
    ∀ P ∈ ((aliveB UB08).drop 86).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 86 3 1 (by norm_num)
    parK09_s86 parK09_t83

theorem parK09_t85 :
    ∀ P ∈ ((aliveB UB08).drop 84).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 84 5 2 (by norm_num)
    parK09_t82 parK09_t84

theorem parK09_t86 :
    ∀ P ∈ ((aliveB UB08).drop 80).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 80 9 4 (by norm_num)
    parK09_t81 parK09_t85

theorem parK09_t87 :
    ∀ P ∈ ((aliveB UB08).drop 71).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 71 18 9 (by norm_num)
    parK09_t78 parK09_t86

theorem parK09_t88 :
    ∀ P ∈ ((aliveB UB08).drop 89).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 89 2 1 (by norm_num)
    parK09_s89 parK09_s90

theorem parK09_t89 :
    ∀ P ∈ ((aliveB UB08).drop 91).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 91 2 1 (by norm_num)
    parK09_s91 parK09_s92

theorem parK09_t90 :
    ∀ P ∈ ((aliveB UB08).drop 89).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 89 4 2 (by norm_num)
    parK09_t88 parK09_t89

theorem parK09_t91 :
    ∀ P ∈ ((aliveB UB08).drop 93).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 93 2 1 (by norm_num)
    parK09_s93 parK09_s94

theorem parK09_t92 :
    ∀ P ∈ ((aliveB UB08).drop 96).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 96 2 1 (by norm_num)
    parK09_s96 parK09_s97

theorem parK09_t93 :
    ∀ P ∈ ((aliveB UB08).drop 95).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 95 3 1 (by norm_num)
    parK09_s95 parK09_t92

theorem parK09_t94 :
    ∀ P ∈ ((aliveB UB08).drop 93).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 93 5 2 (by norm_num)
    parK09_t91 parK09_t93

theorem parK09_t95 :
    ∀ P ∈ ((aliveB UB08).drop 89).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 89 9 4 (by norm_num)
    parK09_t90 parK09_t94

theorem parK09_t96 :
    ∀ P ∈ ((aliveB UB08).drop 98).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 98 2 1 (by norm_num)
    parK09_s98 parK09_s99

theorem parK09_t97 :
    ∀ P ∈ ((aliveB UB08).drop 100).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 100 2 1 (by norm_num)
    parK09_s100 parK09_s101

theorem parK09_t98 :
    ∀ P ∈ ((aliveB UB08).drop 98).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 98 4 2 (by norm_num)
    parK09_t96 parK09_t97

theorem parK09_t99 :
    ∀ P ∈ ((aliveB UB08).drop 102).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 102 2 1 (by norm_num)
    parK09_s102 parK09_s103

theorem parK09_t100 :
    ∀ P ∈ ((aliveB UB08).drop 105).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 105 2 1 (by norm_num)
    parK09_s105 parK09_s106

theorem parK09_t101 :
    ∀ P ∈ ((aliveB UB08).drop 104).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 104 3 1 (by norm_num)
    parK09_s104 parK09_t100

theorem parK09_t102 :
    ∀ P ∈ ((aliveB UB08).drop 102).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 102 5 2 (by norm_num)
    parK09_t99 parK09_t101

theorem parK09_t103 :
    ∀ P ∈ ((aliveB UB08).drop 98).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 98 9 4 (by norm_num)
    parK09_t98 parK09_t102

theorem parK09_t104 :
    ∀ P ∈ ((aliveB UB08).drop 89).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 89 18 9 (by norm_num)
    parK09_t95 parK09_t103

theorem parK09_t105 :
    ∀ P ∈ ((aliveB UB08).drop 71).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 71 36 18 (by norm_num)
    parK09_t87 parK09_t104

theorem parK09_t106 :
    ∀ P ∈ ((aliveB UB08).drop 107).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 107 2 1 (by norm_num)
    parK09_s107 parK09_s108

theorem parK09_t107 :
    ∀ P ∈ ((aliveB UB08).drop 109).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 109 2 1 (by norm_num)
    parK09_s109 parK09_s110

theorem parK09_t108 :
    ∀ P ∈ ((aliveB UB08).drop 107).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 107 4 2 (by norm_num)
    parK09_t106 parK09_t107

theorem parK09_t109 :
    ∀ P ∈ ((aliveB UB08).drop 111).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 111 2 1 (by norm_num)
    parK09_s111 parK09_s112

theorem parK09_t110 :
    ∀ P ∈ ((aliveB UB08).drop 114).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 114 2 1 (by norm_num)
    parK09_s114 parK09_s115

theorem parK09_t111 :
    ∀ P ∈ ((aliveB UB08).drop 113).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 113 3 1 (by norm_num)
    parK09_s113 parK09_t110

theorem parK09_t112 :
    ∀ P ∈ ((aliveB UB08).drop 111).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 111 5 2 (by norm_num)
    parK09_t109 parK09_t111

theorem parK09_t113 :
    ∀ P ∈ ((aliveB UB08).drop 107).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 107 9 4 (by norm_num)
    parK09_t108 parK09_t112

theorem parK09_t114 :
    ∀ P ∈ ((aliveB UB08).drop 116).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 116 2 1 (by norm_num)
    parK09_s116 parK09_s117

theorem parK09_t115 :
    ∀ P ∈ ((aliveB UB08).drop 118).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 118 2 1 (by norm_num)
    parK09_s118 parK09_s119

theorem parK09_t116 :
    ∀ P ∈ ((aliveB UB08).drop 116).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 116 4 2 (by norm_num)
    parK09_t114 parK09_t115

theorem parK09_t117 :
    ∀ P ∈ ((aliveB UB08).drop 120).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 120 2 1 (by norm_num)
    parK09_s120 parK09_s121

theorem parK09_t118 :
    ∀ P ∈ ((aliveB UB08).drop 123).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 123 2 1 (by norm_num)
    parK09_s123 parK09_s124

theorem parK09_t119 :
    ∀ P ∈ ((aliveB UB08).drop 122).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 122 3 1 (by norm_num)
    parK09_s122 parK09_t118

theorem parK09_t120 :
    ∀ P ∈ ((aliveB UB08).drop 120).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 120 5 2 (by norm_num)
    parK09_t117 parK09_t119

theorem parK09_t121 :
    ∀ P ∈ ((aliveB UB08).drop 116).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 116 9 4 (by norm_num)
    parK09_t116 parK09_t120

theorem parK09_t122 :
    ∀ P ∈ ((aliveB UB08).drop 107).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 107 18 9 (by norm_num)
    parK09_t113 parK09_t121

theorem parK09_t123 :
    ∀ P ∈ ((aliveB UB08).drop 125).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 125 2 1 (by norm_num)
    parK09_s125 parK09_s126

theorem parK09_t124 :
    ∀ P ∈ ((aliveB UB08).drop 127).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 127 2 1 (by norm_num)
    parK09_s127 parK09_s128

theorem parK09_t125 :
    ∀ P ∈ ((aliveB UB08).drop 125).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 125 4 2 (by norm_num)
    parK09_t123 parK09_t124

theorem parK09_t126 :
    ∀ P ∈ ((aliveB UB08).drop 129).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 129 2 1 (by norm_num)
    parK09_s129 parK09_s130

theorem parK09_t127 :
    ∀ P ∈ ((aliveB UB08).drop 132).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 132 2 1 (by norm_num)
    parK09_s132 parK09_s133

theorem parK09_t128 :
    ∀ P ∈ ((aliveB UB08).drop 131).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 131 3 1 (by norm_num)
    parK09_s131 parK09_t127

theorem parK09_t129 :
    ∀ P ∈ ((aliveB UB08).drop 129).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 129 5 2 (by norm_num)
    parK09_t126 parK09_t128

theorem parK09_t130 :
    ∀ P ∈ ((aliveB UB08).drop 125).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 125 9 4 (by norm_num)
    parK09_t125 parK09_t129

theorem parK09_t131 :
    ∀ P ∈ ((aliveB UB08).drop 134).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 134 2 1 (by norm_num)
    parK09_s134 parK09_s135

theorem parK09_t132 :
    ∀ P ∈ ((aliveB UB08).drop 136).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 136 2 1 (by norm_num)
    parK09_s136 parK09_s137

theorem parK09_t133 :
    ∀ P ∈ ((aliveB UB08).drop 134).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 134 4 2 (by norm_num)
    parK09_t131 parK09_t132

theorem parK09_t134 :
    ∀ P ∈ ((aliveB UB08).drop 138).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 138 2 1 (by norm_num)
    parK09_s138 parK09_s139

theorem parK09_t135 :
    ∀ P ∈ ((aliveB UB08).drop 141).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 141 2 1 (by norm_num)
    parK09_s141 parK09_s142

theorem parK09_t136 :
    ∀ P ∈ ((aliveB UB08).drop 140).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 140 3 1 (by norm_num)
    parK09_s140 parK09_t135

theorem parK09_t137 :
    ∀ P ∈ ((aliveB UB08).drop 138).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 138 5 2 (by norm_num)
    parK09_t134 parK09_t136

theorem parK09_t138 :
    ∀ P ∈ ((aliveB UB08).drop 134).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 134 9 4 (by norm_num)
    parK09_t133 parK09_t137

theorem parK09_t139 :
    ∀ P ∈ ((aliveB UB08).drop 125).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 125 18 9 (by norm_num)
    parK09_t130 parK09_t138

theorem parK09_t140 :
    ∀ P ∈ ((aliveB UB08).drop 107).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 107 36 18 (by norm_num)
    parK09_t122 parK09_t139

theorem parK09_t141 :
    ∀ P ∈ ((aliveB UB08).drop 71).take 72,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 71 72 36 (by norm_num)
    parK09_t105 parK09_t140

theorem parK09_t142 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 143,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 143 71 (by norm_num)
    parK09_t70 parK09_t141

theorem parK09_t143 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 2 1 (by norm_num)
    parK09_s143 parK09_s144

theorem parK09_t144 :
    ∀ P ∈ ((aliveB UB08).drop 145).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 145 2 1 (by norm_num)
    parK09_s145 parK09_s146

theorem parK09_t145 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 4 2 (by norm_num)
    parK09_t143 parK09_t144

theorem parK09_t146 :
    ∀ P ∈ ((aliveB UB08).drop 147).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 147 2 1 (by norm_num)
    parK09_s147 parK09_s148

theorem parK09_t147 :
    ∀ P ∈ ((aliveB UB08).drop 150).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 150 2 1 (by norm_num)
    parK09_s150 parK09_s151

theorem parK09_t148 :
    ∀ P ∈ ((aliveB UB08).drop 149).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 149 3 1 (by norm_num)
    parK09_s149 parK09_t147

theorem parK09_t149 :
    ∀ P ∈ ((aliveB UB08).drop 147).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 147 5 2 (by norm_num)
    parK09_t146 parK09_t148

theorem parK09_t150 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 9 4 (by norm_num)
    parK09_t145 parK09_t149

theorem parK09_t151 :
    ∀ P ∈ ((aliveB UB08).drop 152).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 152 2 1 (by norm_num)
    parK09_s152 parK09_s153

theorem parK09_t152 :
    ∀ P ∈ ((aliveB UB08).drop 154).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 154 2 1 (by norm_num)
    parK09_s154 parK09_s155

theorem parK09_t153 :
    ∀ P ∈ ((aliveB UB08).drop 152).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 152 4 2 (by norm_num)
    parK09_t151 parK09_t152

theorem parK09_t154 :
    ∀ P ∈ ((aliveB UB08).drop 156).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 156 2 1 (by norm_num)
    parK09_s156 parK09_s157

theorem parK09_t155 :
    ∀ P ∈ ((aliveB UB08).drop 159).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 159 2 1 (by norm_num)
    parK09_s159 parK09_s160

theorem parK09_t156 :
    ∀ P ∈ ((aliveB UB08).drop 158).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 158 3 1 (by norm_num)
    parK09_s158 parK09_t155

theorem parK09_t157 :
    ∀ P ∈ ((aliveB UB08).drop 156).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 156 5 2 (by norm_num)
    parK09_t154 parK09_t156

theorem parK09_t158 :
    ∀ P ∈ ((aliveB UB08).drop 152).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 152 9 4 (by norm_num)
    parK09_t153 parK09_t157

theorem parK09_t159 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 18 9 (by norm_num)
    parK09_t150 parK09_t158

theorem parK09_t160 :
    ∀ P ∈ ((aliveB UB08).drop 161).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 161 2 1 (by norm_num)
    parK09_s161 parK09_s162

theorem parK09_t161 :
    ∀ P ∈ ((aliveB UB08).drop 163).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 163 2 1 (by norm_num)
    parK09_s163 parK09_s164

theorem parK09_t162 :
    ∀ P ∈ ((aliveB UB08).drop 161).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 161 4 2 (by norm_num)
    parK09_t160 parK09_t161

theorem parK09_t163 :
    ∀ P ∈ ((aliveB UB08).drop 165).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 165 2 1 (by norm_num)
    parK09_s165 parK09_s166

theorem parK09_t164 :
    ∀ P ∈ ((aliveB UB08).drop 168).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 168 2 1 (by norm_num)
    parK09_s168 parK09_s169

theorem parK09_t165 :
    ∀ P ∈ ((aliveB UB08).drop 167).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 167 3 1 (by norm_num)
    parK09_s167 parK09_t164

theorem parK09_t166 :
    ∀ P ∈ ((aliveB UB08).drop 165).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 165 5 2 (by norm_num)
    parK09_t163 parK09_t165

theorem parK09_t167 :
    ∀ P ∈ ((aliveB UB08).drop 161).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 161 9 4 (by norm_num)
    parK09_t162 parK09_t166

theorem parK09_t168 :
    ∀ P ∈ ((aliveB UB08).drop 170).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 170 2 1 (by norm_num)
    parK09_s170 parK09_s171

theorem parK09_t169 :
    ∀ P ∈ ((aliveB UB08).drop 172).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 172 2 1 (by norm_num)
    parK09_s172 parK09_s173

theorem parK09_t170 :
    ∀ P ∈ ((aliveB UB08).drop 170).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 170 4 2 (by norm_num)
    parK09_t168 parK09_t169

theorem parK09_t171 :
    ∀ P ∈ ((aliveB UB08).drop 174).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 174 2 1 (by norm_num)
    parK09_s174 parK09_s175

theorem parK09_t172 :
    ∀ P ∈ ((aliveB UB08).drop 177).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 177 2 1 (by norm_num)
    parK09_s177 parK09_s178

theorem parK09_t173 :
    ∀ P ∈ ((aliveB UB08).drop 176).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 176 3 1 (by norm_num)
    parK09_s176 parK09_t172

theorem parK09_t174 :
    ∀ P ∈ ((aliveB UB08).drop 174).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 174 5 2 (by norm_num)
    parK09_t171 parK09_t173

theorem parK09_t175 :
    ∀ P ∈ ((aliveB UB08).drop 170).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 170 9 4 (by norm_num)
    parK09_t170 parK09_t174

theorem parK09_t176 :
    ∀ P ∈ ((aliveB UB08).drop 161).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 161 18 9 (by norm_num)
    parK09_t167 parK09_t175

theorem parK09_t177 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 36 18 (by norm_num)
    parK09_t159 parK09_t176

theorem parK09_t178 :
    ∀ P ∈ ((aliveB UB08).drop 179).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 179 2 1 (by norm_num)
    parK09_s179 parK09_s180

theorem parK09_t179 :
    ∀ P ∈ ((aliveB UB08).drop 181).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 181 2 1 (by norm_num)
    parK09_s181 parK09_s182

theorem parK09_t180 :
    ∀ P ∈ ((aliveB UB08).drop 179).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 179 4 2 (by norm_num)
    parK09_t178 parK09_t179

theorem parK09_t181 :
    ∀ P ∈ ((aliveB UB08).drop 183).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 183 2 1 (by norm_num)
    parK09_s183 parK09_s184

theorem parK09_t182 :
    ∀ P ∈ ((aliveB UB08).drop 186).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 186 2 1 (by norm_num)
    parK09_s186 parK09_s187

theorem parK09_t183 :
    ∀ P ∈ ((aliveB UB08).drop 185).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 185 3 1 (by norm_num)
    parK09_s185 parK09_t182

theorem parK09_t184 :
    ∀ P ∈ ((aliveB UB08).drop 183).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 183 5 2 (by norm_num)
    parK09_t181 parK09_t183

theorem parK09_t185 :
    ∀ P ∈ ((aliveB UB08).drop 179).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 179 9 4 (by norm_num)
    parK09_t180 parK09_t184

theorem parK09_t186 :
    ∀ P ∈ ((aliveB UB08).drop 188).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 188 2 1 (by norm_num)
    parK09_s188 parK09_s189

theorem parK09_t187 :
    ∀ P ∈ ((aliveB UB08).drop 190).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 190 2 1 (by norm_num)
    parK09_s190 parK09_s191

theorem parK09_t188 :
    ∀ P ∈ ((aliveB UB08).drop 188).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 188 4 2 (by norm_num)
    parK09_t186 parK09_t187

theorem parK09_t189 :
    ∀ P ∈ ((aliveB UB08).drop 192).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 192 2 1 (by norm_num)
    parK09_s192 parK09_s193

theorem parK09_t190 :
    ∀ P ∈ ((aliveB UB08).drop 195).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 195 2 1 (by norm_num)
    parK09_s195 parK09_s196

theorem parK09_t191 :
    ∀ P ∈ ((aliveB UB08).drop 194).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 194 3 1 (by norm_num)
    parK09_s194 parK09_t190

theorem parK09_t192 :
    ∀ P ∈ ((aliveB UB08).drop 192).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 192 5 2 (by norm_num)
    parK09_t189 parK09_t191

theorem parK09_t193 :
    ∀ P ∈ ((aliveB UB08).drop 188).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 188 9 4 (by norm_num)
    parK09_t188 parK09_t192

theorem parK09_t194 :
    ∀ P ∈ ((aliveB UB08).drop 179).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 179 18 9 (by norm_num)
    parK09_t185 parK09_t193

theorem parK09_t195 :
    ∀ P ∈ ((aliveB UB08).drop 197).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 197 2 1 (by norm_num)
    parK09_s197 parK09_s198

theorem parK09_t196 :
    ∀ P ∈ ((aliveB UB08).drop 199).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 199 2 1 (by norm_num)
    parK09_s199 parK09_s200

theorem parK09_t197 :
    ∀ P ∈ ((aliveB UB08).drop 197).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 197 4 2 (by norm_num)
    parK09_t195 parK09_t196

theorem parK09_t198 :
    ∀ P ∈ ((aliveB UB08).drop 201).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 201 2 1 (by norm_num)
    parK09_s201 parK09_s202

theorem parK09_t199 :
    ∀ P ∈ ((aliveB UB08).drop 204).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 204 2 1 (by norm_num)
    parK09_s204 parK09_s205

theorem parK09_t200 :
    ∀ P ∈ ((aliveB UB08).drop 203).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 203 3 1 (by norm_num)
    parK09_s203 parK09_t199

theorem parK09_t201 :
    ∀ P ∈ ((aliveB UB08).drop 201).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 201 5 2 (by norm_num)
    parK09_t198 parK09_t200

theorem parK09_t202 :
    ∀ P ∈ ((aliveB UB08).drop 197).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 197 9 4 (by norm_num)
    parK09_t197 parK09_t201

theorem parK09_t203 :
    ∀ P ∈ ((aliveB UB08).drop 206).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 206 2 1 (by norm_num)
    parK09_s206 parK09_s207

theorem parK09_t204 :
    ∀ P ∈ ((aliveB UB08).drop 208).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 208 2 1 (by norm_num)
    parK09_s208 parK09_s209

theorem parK09_t205 :
    ∀ P ∈ ((aliveB UB08).drop 206).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 206 4 2 (by norm_num)
    parK09_t203 parK09_t204

theorem parK09_t206 :
    ∀ P ∈ ((aliveB UB08).drop 210).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 210 2 1 (by norm_num)
    parK09_s210 parK09_s211

theorem parK09_t207 :
    ∀ P ∈ ((aliveB UB08).drop 213).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 213 2 1 (by norm_num)
    parK09_s213 parK09_s214

theorem parK09_t208 :
    ∀ P ∈ ((aliveB UB08).drop 212).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 212 3 1 (by norm_num)
    parK09_s212 parK09_t207

theorem parK09_t209 :
    ∀ P ∈ ((aliveB UB08).drop 210).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 210 5 2 (by norm_num)
    parK09_t206 parK09_t208

theorem parK09_t210 :
    ∀ P ∈ ((aliveB UB08).drop 206).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 206 9 4 (by norm_num)
    parK09_t205 parK09_t209

theorem parK09_t211 :
    ∀ P ∈ ((aliveB UB08).drop 197).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 197 18 9 (by norm_num)
    parK09_t202 parK09_t210

theorem parK09_t212 :
    ∀ P ∈ ((aliveB UB08).drop 179).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 179 36 18 (by norm_num)
    parK09_t194 parK09_t211

theorem parK09_t213 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 72,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 72 36 (by norm_num)
    parK09_t177 parK09_t212

theorem parK09_t214 :
    ∀ P ∈ ((aliveB UB08).drop 215).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 215 2 1 (by norm_num)
    parK09_s215 parK09_s216

theorem parK09_t215 :
    ∀ P ∈ ((aliveB UB08).drop 217).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 217 2 1 (by norm_num)
    parK09_s217 parK09_s218

theorem parK09_t216 :
    ∀ P ∈ ((aliveB UB08).drop 215).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 215 4 2 (by norm_num)
    parK09_t214 parK09_t215

theorem parK09_t217 :
    ∀ P ∈ ((aliveB UB08).drop 219).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 219 2 1 (by norm_num)
    parK09_s219 parK09_s220

theorem parK09_t218 :
    ∀ P ∈ ((aliveB UB08).drop 222).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 222 2 1 (by norm_num)
    parK09_s222 parK09_s223

theorem parK09_t219 :
    ∀ P ∈ ((aliveB UB08).drop 221).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 221 3 1 (by norm_num)
    parK09_s221 parK09_t218

theorem parK09_t220 :
    ∀ P ∈ ((aliveB UB08).drop 219).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 219 5 2 (by norm_num)
    parK09_t217 parK09_t219

theorem parK09_t221 :
    ∀ P ∈ ((aliveB UB08).drop 215).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 215 9 4 (by norm_num)
    parK09_t216 parK09_t220

theorem parK09_t222 :
    ∀ P ∈ ((aliveB UB08).drop 224).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 224 2 1 (by norm_num)
    parK09_s224 parK09_s225

theorem parK09_t223 :
    ∀ P ∈ ((aliveB UB08).drop 226).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 226 2 1 (by norm_num)
    parK09_s226 parK09_s227

theorem parK09_t224 :
    ∀ P ∈ ((aliveB UB08).drop 224).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 224 4 2 (by norm_num)
    parK09_t222 parK09_t223

theorem parK09_t225 :
    ∀ P ∈ ((aliveB UB08).drop 228).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 228 2 1 (by norm_num)
    parK09_s228 parK09_s229

theorem parK09_t226 :
    ∀ P ∈ ((aliveB UB08).drop 231).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 231 2 1 (by norm_num)
    parK09_s231 parK09_s232

theorem parK09_t227 :
    ∀ P ∈ ((aliveB UB08).drop 230).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 230 3 1 (by norm_num)
    parK09_s230 parK09_t226

theorem parK09_t228 :
    ∀ P ∈ ((aliveB UB08).drop 228).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 228 5 2 (by norm_num)
    parK09_t225 parK09_t227

theorem parK09_t229 :
    ∀ P ∈ ((aliveB UB08).drop 224).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 224 9 4 (by norm_num)
    parK09_t224 parK09_t228

theorem parK09_t230 :
    ∀ P ∈ ((aliveB UB08).drop 215).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 215 18 9 (by norm_num)
    parK09_t221 parK09_t229

theorem parK09_t231 :
    ∀ P ∈ ((aliveB UB08).drop 233).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 233 2 1 (by norm_num)
    parK09_s233 parK09_s234

theorem parK09_t232 :
    ∀ P ∈ ((aliveB UB08).drop 235).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 235 2 1 (by norm_num)
    parK09_s235 parK09_s236

theorem parK09_t233 :
    ∀ P ∈ ((aliveB UB08).drop 233).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 233 4 2 (by norm_num)
    parK09_t231 parK09_t232

theorem parK09_t234 :
    ∀ P ∈ ((aliveB UB08).drop 237).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 237 2 1 (by norm_num)
    parK09_s237 parK09_s238

theorem parK09_t235 :
    ∀ P ∈ ((aliveB UB08).drop 240).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 240 2 1 (by norm_num)
    parK09_s240 parK09_s241

theorem parK09_t236 :
    ∀ P ∈ ((aliveB UB08).drop 239).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 239 3 1 (by norm_num)
    parK09_s239 parK09_t235

theorem parK09_t237 :
    ∀ P ∈ ((aliveB UB08).drop 237).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 237 5 2 (by norm_num)
    parK09_t234 parK09_t236

theorem parK09_t238 :
    ∀ P ∈ ((aliveB UB08).drop 233).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 233 9 4 (by norm_num)
    parK09_t233 parK09_t237

theorem parK09_t239 :
    ∀ P ∈ ((aliveB UB08).drop 242).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 242 2 1 (by norm_num)
    parK09_s242 parK09_s243

theorem parK09_t240 :
    ∀ P ∈ ((aliveB UB08).drop 244).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 244 2 1 (by norm_num)
    parK09_s244 parK09_s245

theorem parK09_t241 :
    ∀ P ∈ ((aliveB UB08).drop 242).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 242 4 2 (by norm_num)
    parK09_t239 parK09_t240

theorem parK09_t242 :
    ∀ P ∈ ((aliveB UB08).drop 246).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 246 2 1 (by norm_num)
    parK09_s246 parK09_s247

theorem parK09_t243 :
    ∀ P ∈ ((aliveB UB08).drop 249).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 249 2 1 (by norm_num)
    parK09_s249 parK09_s250

theorem parK09_t244 :
    ∀ P ∈ ((aliveB UB08).drop 248).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 248 3 1 (by norm_num)
    parK09_s248 parK09_t243

theorem parK09_t245 :
    ∀ P ∈ ((aliveB UB08).drop 246).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 246 5 2 (by norm_num)
    parK09_t242 parK09_t244

theorem parK09_t246 :
    ∀ P ∈ ((aliveB UB08).drop 242).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 242 9 4 (by norm_num)
    parK09_t241 parK09_t245

theorem parK09_t247 :
    ∀ P ∈ ((aliveB UB08).drop 233).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 233 18 9 (by norm_num)
    parK09_t238 parK09_t246

theorem parK09_t248 :
    ∀ P ∈ ((aliveB UB08).drop 215).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 215 36 18 (by norm_num)
    parK09_t230 parK09_t247

theorem parK09_t249 :
    ∀ P ∈ ((aliveB UB08).drop 251).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 251 2 1 (by norm_num)
    parK09_s251 parK09_s252

theorem parK09_t250 :
    ∀ P ∈ ((aliveB UB08).drop 253).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 253 2 1 (by norm_num)
    parK09_s253 parK09_s254

theorem parK09_t251 :
    ∀ P ∈ ((aliveB UB08).drop 251).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 251 4 2 (by norm_num)
    parK09_t249 parK09_t250

theorem parK09_t252 :
    ∀ P ∈ ((aliveB UB08).drop 255).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 255 2 1 (by norm_num)
    parK09_s255 parK09_s256

theorem parK09_t253 :
    ∀ P ∈ ((aliveB UB08).drop 258).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 258 2 1 (by norm_num)
    parK09_s258 parK09_s259

theorem parK09_t254 :
    ∀ P ∈ ((aliveB UB08).drop 257).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 257 3 1 (by norm_num)
    parK09_s257 parK09_t253

theorem parK09_t255 :
    ∀ P ∈ ((aliveB UB08).drop 255).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 255 5 2 (by norm_num)
    parK09_t252 parK09_t254

theorem parK09_t256 :
    ∀ P ∈ ((aliveB UB08).drop 251).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 251 9 4 (by norm_num)
    parK09_t251 parK09_t255

theorem parK09_t257 :
    ∀ P ∈ ((aliveB UB08).drop 260).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 260 2 1 (by norm_num)
    parK09_s260 parK09_s261

theorem parK09_t258 :
    ∀ P ∈ ((aliveB UB08).drop 262).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 262 2 1 (by norm_num)
    parK09_s262 parK09_s263

theorem parK09_t259 :
    ∀ P ∈ ((aliveB UB08).drop 260).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 260 4 2 (by norm_num)
    parK09_t257 parK09_t258

theorem parK09_t260 :
    ∀ P ∈ ((aliveB UB08).drop 264).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 264 2 1 (by norm_num)
    parK09_s264 parK09_s265

theorem parK09_t261 :
    ∀ P ∈ ((aliveB UB08).drop 267).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 267 2 1 (by norm_num)
    parK09_s267 parK09_s268

theorem parK09_t262 :
    ∀ P ∈ ((aliveB UB08).drop 266).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 266 3 1 (by norm_num)
    parK09_s266 parK09_t261

theorem parK09_t263 :
    ∀ P ∈ ((aliveB UB08).drop 264).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 264 5 2 (by norm_num)
    parK09_t260 parK09_t262

theorem parK09_t264 :
    ∀ P ∈ ((aliveB UB08).drop 260).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 260 9 4 (by norm_num)
    parK09_t259 parK09_t263

theorem parK09_t265 :
    ∀ P ∈ ((aliveB UB08).drop 251).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 251 18 9 (by norm_num)
    parK09_t256 parK09_t264

theorem parK09_t266 :
    ∀ P ∈ ((aliveB UB08).drop 269).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 269 2 1 (by norm_num)
    parK09_s269 parK09_s270

theorem parK09_t267 :
    ∀ P ∈ ((aliveB UB08).drop 271).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 271 2 1 (by norm_num)
    parK09_s271 parK09_s272

theorem parK09_t268 :
    ∀ P ∈ ((aliveB UB08).drop 269).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 269 4 2 (by norm_num)
    parK09_t266 parK09_t267

theorem parK09_t269 :
    ∀ P ∈ ((aliveB UB08).drop 273).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 273 2 1 (by norm_num)
    parK09_s273 parK09_s274

theorem parK09_t270 :
    ∀ P ∈ ((aliveB UB08).drop 276).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 276 2 1 (by norm_num)
    parK09_s276 parK09_s277

theorem parK09_t271 :
    ∀ P ∈ ((aliveB UB08).drop 275).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 275 3 1 (by norm_num)
    parK09_s275 parK09_t270

theorem parK09_t272 :
    ∀ P ∈ ((aliveB UB08).drop 273).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 273 5 2 (by norm_num)
    parK09_t269 parK09_t271

theorem parK09_t273 :
    ∀ P ∈ ((aliveB UB08).drop 269).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 269 9 4 (by norm_num)
    parK09_t268 parK09_t272

theorem parK09_t274 :
    ∀ P ∈ ((aliveB UB08).drop 278).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 278 2 1 (by norm_num)
    parK09_s278 parK09_s279

theorem parK09_t275 :
    ∀ P ∈ ((aliveB UB08).drop 280).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 280 2 1 (by norm_num)
    parK09_s280 parK09_s281

theorem parK09_t276 :
    ∀ P ∈ ((aliveB UB08).drop 278).take 4,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 278 4 2 (by norm_num)
    parK09_t274 parK09_t275

theorem parK09_t277 :
    ∀ P ∈ ((aliveB UB08).drop 282).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 282 2 1 (by norm_num)
    parK09_s282 parK09_s283

theorem parK09_t278 :
    ∀ P ∈ ((aliveB UB08).drop 285).take 2,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 285 2 1 (by norm_num)
    parK09_s285 parK09_s286

theorem parK09_t279 :
    ∀ P ∈ ((aliveB UB08).drop 284).take 3,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 284 3 1 (by norm_num)
    parK09_s284 parK09_t278

theorem parK09_t280 :
    ∀ P ∈ ((aliveB UB08).drop 282).take 5,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 282 5 2 (by norm_num)
    parK09_t277 parK09_t279

theorem parK09_t281 :
    ∀ P ∈ ((aliveB UB08).drop 278).take 9,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 278 9 4 (by norm_num)
    parK09_t276 parK09_t280

theorem parK09_t282 :
    ∀ P ∈ ((aliveB UB08).drop 269).take 18,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 269 18 9 (by norm_num)
    parK09_t273 parK09_t281

theorem parK09_t283 :
    ∀ P ∈ ((aliveB UB08).drop 251).take 36,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 251 36 18 (by norm_num)
    parK09_t265 parK09_t282

theorem parK09_t284 :
    ∀ P ∈ ((aliveB UB08).drop 215).take 72,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 215 72 36 (by norm_num)
    parK09_t248 parK09_t283

theorem parK09_t285 :
    ∀ P ∈ ((aliveB UB08).drop 143).take 144,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 143 144 72 (by norm_num)
    parK09_t213 parK09_t284

theorem parK09_t286 :
    ∀ P ∈ ((aliveB UB08).drop 0).take 287,
      ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_slice_split _ 0 287 143 (by norm_num)
    parK09_t142 parK09_t285

theorem parK09 :
    ∀ P ∈ aliveB UB08, ParentGood (18 / 100 : ℚ) 8 (by norm_num) UB09 P :=
  forall_of_slice _ 287 (by decide +kernel) parK09_t286

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
