/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step07_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step07_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step07_2

/-! The step to level 7: every parent of level 6 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK07_t1 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 4 2 (by norm_num)
    parK07_s0 parK07_s2

theorem parK07_t2 :
    ∀ P ∈ ((aliveB UB06).drop 6).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 6 4 2 (by norm_num)
    parK07_s6 parK07_s8

theorem parK07_t3 :
    ∀ P ∈ ((aliveB UB06).drop 4).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 4 6 2 (by norm_num)
    parK07_s4 parK07_t2

theorem parK07_t4 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 10 4 (by norm_num)
    parK07_t1 parK07_t3

theorem parK07_t5 :
    ∀ P ∈ ((aliveB UB06).drop 12).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 12 4 2 (by norm_num)
    parK07_s12 parK07_s14

theorem parK07_t6 :
    ∀ P ∈ ((aliveB UB06).drop 10).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 10 6 2 (by norm_num)
    parK07_s10 parK07_t5

theorem parK07_t7 :
    ∀ P ∈ ((aliveB UB06).drop 18).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 18 4 2 (by norm_num)
    parK07_s18 parK07_s20

theorem parK07_t8 :
    ∀ P ∈ ((aliveB UB06).drop 16).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 16 6 2 (by norm_num)
    parK07_s16 parK07_t7

theorem parK07_t9 :
    ∀ P ∈ ((aliveB UB06).drop 10).take 12,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 10 12 6 (by norm_num)
    parK07_t6 parK07_t8

theorem parK07_t10 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 22,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 22 10 (by norm_num)
    parK07_t4 parK07_t9

theorem parK07_t11 :
    ∀ P ∈ ((aliveB UB06).drop 24).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 24 4 2 (by norm_num)
    parK07_s24 parK07_s26

theorem parK07_t12 :
    ∀ P ∈ ((aliveB UB06).drop 22).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 22 6 2 (by norm_num)
    parK07_s22 parK07_t11

theorem parK07_t13 :
    ∀ P ∈ ((aliveB UB06).drop 30).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 30 4 2 (by norm_num)
    parK07_s30 parK07_s32

theorem parK07_t14 :
    ∀ P ∈ ((aliveB UB06).drop 28).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 28 6 2 (by norm_num)
    parK07_s28 parK07_t13

theorem parK07_t15 :
    ∀ P ∈ ((aliveB UB06).drop 22).take 12,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 22 12 6 (by norm_num)
    parK07_t12 parK07_t14

theorem parK07_t16 :
    ∀ P ∈ ((aliveB UB06).drop 36).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 36 3 2 (by norm_num)
    parK07_s36 parK07_s38

theorem parK07_t17 :
    ∀ P ∈ ((aliveB UB06).drop 34).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 34 5 2 (by norm_num)
    parK07_s34 parK07_t16

theorem parK07_t18 :
    ∀ P ∈ ((aliveB UB06).drop 40).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 40 4 2 (by norm_num)
    parK07_s40 parK07_s42

theorem parK07_t19 :
    ∀ P ∈ ((aliveB UB06).drop 39).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 39 5 1 (by norm_num)
    parK07_s39 parK07_t18

theorem parK07_t20 :
    ∀ P ∈ ((aliveB UB06).drop 34).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 34 10 5 (by norm_num)
    parK07_t17 parK07_t19

theorem parK07_t21 :
    ∀ P ∈ ((aliveB UB06).drop 22).take 22,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 22 22 12 (by norm_num)
    parK07_t15 parK07_t20

theorem parK07_t22 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 44,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 44 22 (by norm_num)
    parK07_t10 parK07_t21

theorem parK07_t23 :
    ∀ P ∈ ((aliveB UB06).drop 45).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 45 2 1 (by norm_num)
    parK07_s45 parK07_s46

theorem parK07_t24 :
    ∀ P ∈ ((aliveB UB06).drop 44).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 44 3 1 (by norm_num)
    parK07_s44 parK07_t23

theorem parK07_t25 :
    ∀ P ∈ ((aliveB UB06).drop 49).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 49 4 2 (by norm_num)
    parK07_s49 parK07_s51

theorem parK07_t26 :
    ∀ P ∈ ((aliveB UB06).drop 47).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 47 6 2 (by norm_num)
    parK07_s47 parK07_t25

theorem parK07_t27 :
    ∀ P ∈ ((aliveB UB06).drop 44).take 9,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 44 9 3 (by norm_num)
    parK07_t24 parK07_t26

theorem parK07_t28 :
    ∀ P ∈ ((aliveB UB06).drop 54).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 54 4 2 (by norm_num)
    parK07_s54 parK07_s56

theorem parK07_t29 :
    ∀ P ∈ ((aliveB UB06).drop 53).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 53 5 1 (by norm_num)
    parK07_s53 parK07_t28

theorem parK07_t30 :
    ∀ P ∈ ((aliveB UB06).drop 60).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 60 4 2 (by norm_num)
    parK07_s60 parK07_s62

theorem parK07_t31 :
    ∀ P ∈ ((aliveB UB06).drop 58).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 58 6 2 (by norm_num)
    parK07_s58 parK07_t30

theorem parK07_t32 :
    ∀ P ∈ ((aliveB UB06).drop 53).take 11,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 53 11 5 (by norm_num)
    parK07_t29 parK07_t31

theorem parK07_t33 :
    ∀ P ∈ ((aliveB UB06).drop 44).take 20,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 44 20 9 (by norm_num)
    parK07_t27 parK07_t32

theorem parK07_t34 :
    ∀ P ∈ ((aliveB UB06).drop 66).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 66 3 1 (by norm_num)
    parK07_s66 parK07_s67

theorem parK07_t35 :
    ∀ P ∈ ((aliveB UB06).drop 64).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 64 5 2 (by norm_num)
    parK07_s64 parK07_t34

theorem parK07_t36 :
    ∀ P ∈ ((aliveB UB06).drop 71).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 71 3 2 (by norm_num)
    parK07_s71 parK07_s73

theorem parK07_t37 :
    ∀ P ∈ ((aliveB UB06).drop 69).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 69 5 2 (by norm_num)
    parK07_s69 parK07_t36

theorem parK07_t38 :
    ∀ P ∈ ((aliveB UB06).drop 64).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 64 10 5 (by norm_num)
    parK07_t35 parK07_t37

theorem parK07_t39 :
    ∀ P ∈ ((aliveB UB06).drop 75).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 75 3 1 (by norm_num)
    parK07_s75 parK07_s76

theorem parK07_t40 :
    ∀ P ∈ ((aliveB UB06).drop 74).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 74 4 1 (by norm_num)
    parK07_s74 parK07_t39

theorem parK07_t41 :
    ∀ P ∈ ((aliveB UB06).drop 79).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 79 2 1 (by norm_num)
    parK07_s79 parK07_s80

theorem parK07_t42 :
    ∀ P ∈ ((aliveB UB06).drop 78).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 78 3 1 (by norm_num)
    parK07_s78 parK07_t41

theorem parK07_t43 :
    ∀ P ∈ ((aliveB UB06).drop 74).take 7,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 74 7 4 (by norm_num)
    parK07_t40 parK07_t42

theorem parK07_t44 :
    ∀ P ∈ ((aliveB UB06).drop 64).take 17,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 64 17 10 (by norm_num)
    parK07_t38 parK07_t43

theorem parK07_t45 :
    ∀ P ∈ ((aliveB UB06).drop 44).take 37,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 44 37 20 (by norm_num)
    parK07_t33 parK07_t44

theorem parK07_t46 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 81,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 81 44 (by norm_num)
    parK07_t22 parK07_t45

theorem parK07_t47 :
    ∀ P ∈ ((aliveB UB06).drop 82).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 82 4 2 (by norm_num)
    parK07_s82 parK07_s84

theorem parK07_t48 :
    ∀ P ∈ ((aliveB UB06).drop 81).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 81 5 1 (by norm_num)
    parK07_s81 parK07_t47

theorem parK07_t49 :
    ∀ P ∈ ((aliveB UB06).drop 88).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 88 3 2 (by norm_num)
    parK07_s88 parK07_s90

theorem parK07_t50 :
    ∀ P ∈ ((aliveB UB06).drop 86).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 86 5 2 (by norm_num)
    parK07_s86 parK07_t49

theorem parK07_t51 :
    ∀ P ∈ ((aliveB UB06).drop 81).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 81 10 5 (by norm_num)
    parK07_t48 parK07_t50

theorem parK07_t52 :
    ∀ P ∈ ((aliveB UB06).drop 92).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 92 2 1 (by norm_num)
    parK07_s92 parK07_s93

theorem parK07_t53 :
    ∀ P ∈ ((aliveB UB06).drop 91).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 91 3 1 (by norm_num)
    parK07_s91 parK07_t52

theorem parK07_t54 :
    ∀ P ∈ ((aliveB UB06).drop 96).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 96 3 2 (by norm_num)
    parK07_s96 parK07_s98

theorem parK07_t55 :
    ∀ P ∈ ((aliveB UB06).drop 94).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 94 5 2 (by norm_num)
    parK07_s94 parK07_t54

theorem parK07_t56 :
    ∀ P ∈ ((aliveB UB06).drop 91).take 8,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 91 8 3 (by norm_num)
    parK07_t53 parK07_t55

theorem parK07_t57 :
    ∀ P ∈ ((aliveB UB06).drop 81).take 18,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 81 18 10 (by norm_num)
    parK07_t51 parK07_t56

theorem parK07_t58 :
    ∀ P ∈ ((aliveB UB06).drop 100).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 100 2 1 (by norm_num)
    parK07_s100 parK07_s101

theorem parK07_t59 :
    ∀ P ∈ ((aliveB UB06).drop 99).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 99 3 1 (by norm_num)
    parK07_s99 parK07_t58

theorem parK07_t60 :
    ∀ P ∈ ((aliveB UB06).drop 104).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 104 4 2 (by norm_num)
    parK07_s104 parK07_s106

theorem parK07_t61 :
    ∀ P ∈ ((aliveB UB06).drop 102).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 102 6 2 (by norm_num)
    parK07_s102 parK07_t60

theorem parK07_t62 :
    ∀ P ∈ ((aliveB UB06).drop 99).take 9,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 99 9 3 (by norm_num)
    parK07_t59 parK07_t61

theorem parK07_t63 :
    ∀ P ∈ ((aliveB UB06).drop 110).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 110 4 2 (by norm_num)
    parK07_s110 parK07_s112

theorem parK07_t64 :
    ∀ P ∈ ((aliveB UB06).drop 108).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 108 6 2 (by norm_num)
    parK07_s108 parK07_t63

theorem parK07_t65 :
    ∀ P ∈ ((aliveB UB06).drop 115).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 115 2 1 (by norm_num)
    parK07_s115 parK07_s116

theorem parK07_t66 :
    ∀ P ∈ ((aliveB UB06).drop 114).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 114 3 1 (by norm_num)
    parK07_s114 parK07_t65

theorem parK07_t67 :
    ∀ P ∈ ((aliveB UB06).drop 108).take 9,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 108 9 6 (by norm_num)
    parK07_t64 parK07_t66

theorem parK07_t68 :
    ∀ P ∈ ((aliveB UB06).drop 99).take 18,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 99 18 9 (by norm_num)
    parK07_t62 parK07_t67

theorem parK07_t69 :
    ∀ P ∈ ((aliveB UB06).drop 81).take 36,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 81 36 18 (by norm_num)
    parK07_t57 parK07_t68

theorem parK07_t70 :
    ∀ P ∈ ((aliveB UB06).drop 118).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 118 3 1 (by norm_num)
    parK07_s118 parK07_s119

theorem parK07_t71 :
    ∀ P ∈ ((aliveB UB06).drop 117).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 117 4 1 (by norm_num)
    parK07_s117 parK07_t70

theorem parK07_t72 :
    ∀ P ∈ ((aliveB UB06).drop 123).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 123 4 2 (by norm_num)
    parK07_s123 parK07_s125

theorem parK07_t73 :
    ∀ P ∈ ((aliveB UB06).drop 121).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 121 6 2 (by norm_num)
    parK07_s121 parK07_t72

theorem parK07_t74 :
    ∀ P ∈ ((aliveB UB06).drop 117).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 117 10 4 (by norm_num)
    parK07_t71 parK07_t73

theorem parK07_t75 :
    ∀ P ∈ ((aliveB UB06).drop 129).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 129 4 2 (by norm_num)
    parK07_s129 parK07_s131

theorem parK07_t76 :
    ∀ P ∈ ((aliveB UB06).drop 127).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 127 6 2 (by norm_num)
    parK07_s127 parK07_t75

theorem parK07_t77 :
    ∀ P ∈ ((aliveB UB06).drop 135).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 135 2 1 (by norm_num)
    parK07_s135 parK07_s136

theorem parK07_t78 :
    ∀ P ∈ ((aliveB UB06).drop 133).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 133 4 2 (by norm_num)
    parK07_s133 parK07_t77

theorem parK07_t79 :
    ∀ P ∈ ((aliveB UB06).drop 127).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 127 10 6 (by norm_num)
    parK07_t76 parK07_t78

theorem parK07_t80 :
    ∀ P ∈ ((aliveB UB06).drop 117).take 20,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 117 20 10 (by norm_num)
    parK07_t74 parK07_t79

theorem parK07_t81 :
    ∀ P ∈ ((aliveB UB06).drop 139).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 139 2 1 (by norm_num)
    parK07_s139 parK07_s140

theorem parK07_t82 :
    ∀ P ∈ ((aliveB UB06).drop 137).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 137 4 2 (by norm_num)
    parK07_s137 parK07_t81

theorem parK07_t83 :
    ∀ P ∈ ((aliveB UB06).drop 142).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 142 2 1 (by norm_num)
    parK07_s142 parK07_s143

theorem parK07_t84 :
    ∀ P ∈ ((aliveB UB06).drop 141).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 141 3 1 (by norm_num)
    parK07_s141 parK07_t83

theorem parK07_t85 :
    ∀ P ∈ ((aliveB UB06).drop 137).take 7,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 137 7 4 (by norm_num)
    parK07_t82 parK07_t84

theorem parK07_t86 :
    ∀ P ∈ ((aliveB UB06).drop 145).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 145 2 1 (by norm_num)
    parK07_s145 parK07_s146

theorem parK07_t87 :
    ∀ P ∈ ((aliveB UB06).drop 144).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 144 3 1 (by norm_num)
    parK07_s144 parK07_t86

theorem parK07_t88 :
    ∀ P ∈ ((aliveB UB06).drop 148).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 148 2 1 (by norm_num)
    parK07_s148 parK07_s149

theorem parK07_t89 :
    ∀ P ∈ ((aliveB UB06).drop 147).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 147 3 1 (by norm_num)
    parK07_s147 parK07_t88

theorem parK07_t90 :
    ∀ P ∈ ((aliveB UB06).drop 144).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 144 6 3 (by norm_num)
    parK07_t87 parK07_t89

theorem parK07_t91 :
    ∀ P ∈ ((aliveB UB06).drop 137).take 13,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 137 13 7 (by norm_num)
    parK07_t85 parK07_t90

theorem parK07_t92 :
    ∀ P ∈ ((aliveB UB06).drop 117).take 33,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 117 33 20 (by norm_num)
    parK07_t80 parK07_t91

theorem parK07_t93 :
    ∀ P ∈ ((aliveB UB06).drop 81).take 69,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 81 69 36 (by norm_num)
    parK07_t69 parK07_t92

theorem parK07_t94 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 150,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 150 81 (by norm_num)
    parK07_t46 parK07_t93

theorem parK07_t95 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 3 1 (by norm_num)
    parK07_s150 parK07_s151

theorem parK07_t96 :
    ∀ P ∈ ((aliveB UB06).drop 154).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 154 4 2 (by norm_num)
    parK07_s154 parK07_s156

theorem parK07_t97 :
    ∀ P ∈ ((aliveB UB06).drop 153).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 153 5 1 (by norm_num)
    parK07_s153 parK07_t96

theorem parK07_t98 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 8,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 8 3 (by norm_num)
    parK07_t95 parK07_t97

theorem parK07_t99 :
    ∀ P ∈ ((aliveB UB06).drop 160).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 160 2 1 (by norm_num)
    parK07_s160 parK07_s161

theorem parK07_t100 :
    ∀ P ∈ ((aliveB UB06).drop 158).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 158 4 2 (by norm_num)
    parK07_s158 parK07_t99

theorem parK07_t101 :
    ∀ P ∈ ((aliveB UB06).drop 163).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 163 2 1 (by norm_num)
    parK07_s163 parK07_s164

theorem parK07_t102 :
    ∀ P ∈ ((aliveB UB06).drop 162).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 162 3 1 (by norm_num)
    parK07_s162 parK07_t101

theorem parK07_t103 :
    ∀ P ∈ ((aliveB UB06).drop 158).take 7,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 158 7 4 (by norm_num)
    parK07_t100 parK07_t102

theorem parK07_t104 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 15,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 15 8 (by norm_num)
    parK07_t98 parK07_t103

theorem parK07_t105 :
    ∀ P ∈ ((aliveB UB06).drop 166).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 166 3 1 (by norm_num)
    parK07_s166 parK07_s167

theorem parK07_t106 :
    ∀ P ∈ ((aliveB UB06).drop 165).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 165 4 1 (by norm_num)
    parK07_s165 parK07_t105

theorem parK07_t107 :
    ∀ P ∈ ((aliveB UB06).drop 170).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 170 3 1 (by norm_num)
    parK07_s170 parK07_s171

theorem parK07_t108 :
    ∀ P ∈ ((aliveB UB06).drop 169).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 169 4 1 (by norm_num)
    parK07_s169 parK07_t107

theorem parK07_t109 :
    ∀ P ∈ ((aliveB UB06).drop 165).take 8,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 165 8 4 (by norm_num)
    parK07_t106 parK07_t108

theorem parK07_t110 :
    ∀ P ∈ ((aliveB UB06).drop 175).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 175 3 2 (by norm_num)
    parK07_s175 parK07_s177

theorem parK07_t111 :
    ∀ P ∈ ((aliveB UB06).drop 173).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 173 5 2 (by norm_num)
    parK07_s173 parK07_t110

theorem parK07_t112 :
    ∀ P ∈ ((aliveB UB06).drop 180).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 180 4 2 (by norm_num)
    parK07_s180 parK07_s182

theorem parK07_t113 :
    ∀ P ∈ ((aliveB UB06).drop 178).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 178 6 2 (by norm_num)
    parK07_s178 parK07_t112

theorem parK07_t114 :
    ∀ P ∈ ((aliveB UB06).drop 173).take 11,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 173 11 5 (by norm_num)
    parK07_t111 parK07_t113

theorem parK07_t115 :
    ∀ P ∈ ((aliveB UB06).drop 165).take 19,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 165 19 8 (by norm_num)
    parK07_t109 parK07_t114

theorem parK07_t116 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 34,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 34 15 (by norm_num)
    parK07_t104 parK07_t115

theorem parK07_t117 :
    ∀ P ∈ ((aliveB UB06).drop 186).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 186 3 2 (by norm_num)
    parK07_s186 parK07_s188

theorem parK07_t118 :
    ∀ P ∈ ((aliveB UB06).drop 184).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 184 5 2 (by norm_num)
    parK07_s184 parK07_t117

theorem parK07_t119 :
    ∀ P ∈ ((aliveB UB06).drop 190).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 190 3 1 (by norm_num)
    parK07_s190 parK07_s191

theorem parK07_t120 :
    ∀ P ∈ ((aliveB UB06).drop 189).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 189 4 1 (by norm_num)
    parK07_s189 parK07_t119

theorem parK07_t121 :
    ∀ P ∈ ((aliveB UB06).drop 184).take 9,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 184 9 5 (by norm_num)
    parK07_t118 parK07_t120

theorem parK07_t122 :
    ∀ P ∈ ((aliveB UB06).drop 194).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 194 2 1 (by norm_num)
    parK07_s194 parK07_s195

theorem parK07_t123 :
    ∀ P ∈ ((aliveB UB06).drop 193).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 193 3 1 (by norm_num)
    parK07_s193 parK07_t122

theorem parK07_t124 :
    ∀ P ∈ ((aliveB UB06).drop 197).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 197 2 1 (by norm_num)
    parK07_s197 parK07_s198

theorem parK07_t125 :
    ∀ P ∈ ((aliveB UB06).drop 196).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 196 3 1 (by norm_num)
    parK07_s196 parK07_t124

theorem parK07_t126 :
    ∀ P ∈ ((aliveB UB06).drop 193).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 193 6 3 (by norm_num)
    parK07_t123 parK07_t125

theorem parK07_t127 :
    ∀ P ∈ ((aliveB UB06).drop 184).take 15,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 184 15 9 (by norm_num)
    parK07_t121 parK07_t126

theorem parK07_t128 :
    ∀ P ∈ ((aliveB UB06).drop 200).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 200 2 1 (by norm_num)
    parK07_s200 parK07_s201

theorem parK07_t129 :
    ∀ P ∈ ((aliveB UB06).drop 199).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 199 3 1 (by norm_num)
    parK07_s199 parK07_t128

theorem parK07_t130 :
    ∀ P ∈ ((aliveB UB06).drop 203).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 203 2 1 (by norm_num)
    parK07_s203 parK07_s204

theorem parK07_t131 :
    ∀ P ∈ ((aliveB UB06).drop 202).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 202 3 1 (by norm_num)
    parK07_s202 parK07_t130

theorem parK07_t132 :
    ∀ P ∈ ((aliveB UB06).drop 199).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 199 6 3 (by norm_num)
    parK07_t129 parK07_t131

theorem parK07_t133 :
    ∀ P ∈ ((aliveB UB06).drop 207).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 207 2 1 (by norm_num)
    parK07_s207 parK07_s208

theorem parK07_t134 :
    ∀ P ∈ ((aliveB UB06).drop 205).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 205 4 2 (by norm_num)
    parK07_s205 parK07_t133

theorem parK07_t135 :
    ∀ P ∈ ((aliveB UB06).drop 210).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 210 2 1 (by norm_num)
    parK07_s210 parK07_s211

theorem parK07_t136 :
    ∀ P ∈ ((aliveB UB06).drop 209).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 209 3 1 (by norm_num)
    parK07_s209 parK07_t135

theorem parK07_t137 :
    ∀ P ∈ ((aliveB UB06).drop 205).take 7,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 205 7 4 (by norm_num)
    parK07_t134 parK07_t136

theorem parK07_t138 :
    ∀ P ∈ ((aliveB UB06).drop 199).take 13,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 199 13 6 (by norm_num)
    parK07_t132 parK07_t137

theorem parK07_t139 :
    ∀ P ∈ ((aliveB UB06).drop 184).take 28,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 184 28 15 (by norm_num)
    parK07_t127 parK07_t138

theorem parK07_t140 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 62,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 62 34 (by norm_num)
    parK07_t116 parK07_t139

theorem parK07_t141 :
    ∀ P ∈ ((aliveB UB06).drop 213).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 213 3 1 (by norm_num)
    parK07_s213 parK07_s214

theorem parK07_t142 :
    ∀ P ∈ ((aliveB UB06).drop 212).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 212 4 1 (by norm_num)
    parK07_s212 parK07_t141

theorem parK07_t143 :
    ∀ P ∈ ((aliveB UB06).drop 218).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 218 4 2 (by norm_num)
    parK07_s218 parK07_s220

theorem parK07_t144 :
    ∀ P ∈ ((aliveB UB06).drop 216).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 216 6 2 (by norm_num)
    parK07_s216 parK07_t143

theorem parK07_t145 :
    ∀ P ∈ ((aliveB UB06).drop 212).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 212 10 4 (by norm_num)
    parK07_t142 parK07_t144

theorem parK07_t146 :
    ∀ P ∈ ((aliveB UB06).drop 224).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 224 3 2 (by norm_num)
    parK07_s224 parK07_s226

theorem parK07_t147 :
    ∀ P ∈ ((aliveB UB06).drop 222).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 222 5 2 (by norm_num)
    parK07_s222 parK07_t146

theorem parK07_t148 :
    ∀ P ∈ ((aliveB UB06).drop 228).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 228 4 2 (by norm_num)
    parK07_s228 parK07_s230

theorem parK07_t149 :
    ∀ P ∈ ((aliveB UB06).drop 227).take 5,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 227 5 1 (by norm_num)
    parK07_s227 parK07_t148

theorem parK07_t150 :
    ∀ P ∈ ((aliveB UB06).drop 222).take 10,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 222 10 5 (by norm_num)
    parK07_t147 parK07_t149

theorem parK07_t151 :
    ∀ P ∈ ((aliveB UB06).drop 212).take 20,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 212 20 10 (by norm_num)
    parK07_t145 parK07_t150

theorem parK07_t152 :
    ∀ P ∈ ((aliveB UB06).drop 233).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 233 2 1 (by norm_num)
    parK07_s233 parK07_s234

theorem parK07_t153 :
    ∀ P ∈ ((aliveB UB06).drop 232).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 232 3 1 (by norm_num)
    parK07_s232 parK07_t152

theorem parK07_t154 :
    ∀ P ∈ ((aliveB UB06).drop 236).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 236 2 1 (by norm_num)
    parK07_s236 parK07_s237

theorem parK07_t155 :
    ∀ P ∈ ((aliveB UB06).drop 235).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 235 3 1 (by norm_num)
    parK07_s235 parK07_t154

theorem parK07_t156 :
    ∀ P ∈ ((aliveB UB06).drop 232).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 232 6 3 (by norm_num)
    parK07_t153 parK07_t155

theorem parK07_t157 :
    ∀ P ∈ ((aliveB UB06).drop 239).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 239 2 1 (by norm_num)
    parK07_s239 parK07_s240

theorem parK07_t158 :
    ∀ P ∈ ((aliveB UB06).drop 238).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 238 3 1 (by norm_num)
    parK07_s238 parK07_t157

theorem parK07_t159 :
    ∀ P ∈ ((aliveB UB06).drop 242).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 242 2 1 (by norm_num)
    parK07_s242 parK07_s243

theorem parK07_t160 :
    ∀ P ∈ ((aliveB UB06).drop 241).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 241 3 1 (by norm_num)
    parK07_s241 parK07_t159

theorem parK07_t161 :
    ∀ P ∈ ((aliveB UB06).drop 238).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 238 6 3 (by norm_num)
    parK07_t158 parK07_t160

theorem parK07_t162 :
    ∀ P ∈ ((aliveB UB06).drop 232).take 12,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 232 12 6 (by norm_num)
    parK07_t156 parK07_t161

theorem parK07_t163 :
    ∀ P ∈ ((aliveB UB06).drop 212).take 32,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 212 32 20 (by norm_num)
    parK07_t151 parK07_t162

theorem parK07_t164 :
    ∀ P ∈ ((aliveB UB06).drop 245).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 245 2 1 (by norm_num)
    parK07_s245 parK07_s246

theorem parK07_t165 :
    ∀ P ∈ ((aliveB UB06).drop 244).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 244 3 1 (by norm_num)
    parK07_s244 parK07_t164

theorem parK07_t166 :
    ∀ P ∈ ((aliveB UB06).drop 248).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 248 2 1 (by norm_num)
    parK07_s248 parK07_s249

theorem parK07_t167 :
    ∀ P ∈ ((aliveB UB06).drop 247).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 247 3 1 (by norm_num)
    parK07_s247 parK07_t166

theorem parK07_t168 :
    ∀ P ∈ ((aliveB UB06).drop 244).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 244 6 3 (by norm_num)
    parK07_t165 parK07_t167

theorem parK07_t169 :
    ∀ P ∈ ((aliveB UB06).drop 251).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 251 3 2 (by norm_num)
    parK07_s251 parK07_s253

theorem parK07_t170 :
    ∀ P ∈ ((aliveB UB06).drop 250).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 250 4 1 (by norm_num)
    parK07_s250 parK07_t169

theorem parK07_t171 :
    ∀ P ∈ ((aliveB UB06).drop 255).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 255 2 1 (by norm_num)
    parK07_s255 parK07_s256

theorem parK07_t172 :
    ∀ P ∈ ((aliveB UB06).drop 254).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 254 3 1 (by norm_num)
    parK07_s254 parK07_t171

theorem parK07_t173 :
    ∀ P ∈ ((aliveB UB06).drop 250).take 7,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 250 7 4 (by norm_num)
    parK07_t170 parK07_t172

theorem parK07_t174 :
    ∀ P ∈ ((aliveB UB06).drop 244).take 13,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 244 13 6 (by norm_num)
    parK07_t168 parK07_t173

theorem parK07_t175 :
    ∀ P ∈ ((aliveB UB06).drop 258).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 258 3 2 (by norm_num)
    parK07_s258 parK07_s260

theorem parK07_t176 :
    ∀ P ∈ ((aliveB UB06).drop 257).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 257 4 1 (by norm_num)
    parK07_s257 parK07_t175

theorem parK07_t177 :
    ∀ P ∈ ((aliveB UB06).drop 263).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 263 2 1 (by norm_num)
    parK07_s263 parK07_s264

theorem parK07_t178 :
    ∀ P ∈ ((aliveB UB06).drop 261).take 4,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 261 4 2 (by norm_num)
    parK07_s261 parK07_t177

theorem parK07_t179 :
    ∀ P ∈ ((aliveB UB06).drop 257).take 8,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 257 8 4 (by norm_num)
    parK07_t176 parK07_t178

theorem parK07_t180 :
    ∀ P ∈ ((aliveB UB06).drop 266).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 266 2 1 (by norm_num)
    parK07_s266 parK07_s267

theorem parK07_t181 :
    ∀ P ∈ ((aliveB UB06).drop 265).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 265 3 1 (by norm_num)
    parK07_s265 parK07_t180

theorem parK07_t182 :
    ∀ P ∈ ((aliveB UB06).drop 269).take 2,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 269 2 1 (by norm_num)
    parK07_s269 parK07_s270

theorem parK07_t183 :
    ∀ P ∈ ((aliveB UB06).drop 268).take 3,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 268 3 1 (by norm_num)
    parK07_s268 parK07_t182

theorem parK07_t184 :
    ∀ P ∈ ((aliveB UB06).drop 265).take 6,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 265 6 3 (by norm_num)
    parK07_t181 parK07_t183

theorem parK07_t185 :
    ∀ P ∈ ((aliveB UB06).drop 257).take 14,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 257 14 8 (by norm_num)
    parK07_t179 parK07_t184

theorem parK07_t186 :
    ∀ P ∈ ((aliveB UB06).drop 244).take 27,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 244 27 13 (by norm_num)
    parK07_t174 parK07_t185

theorem parK07_t187 :
    ∀ P ∈ ((aliveB UB06).drop 212).take 59,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 212 59 32 (by norm_num)
    parK07_t163 parK07_t186

theorem parK07_t188 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 121,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 121 62 (by norm_num)
    parK07_t140 parK07_t187

theorem parK07_t189 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 271,
      ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 271 150 (by norm_num)
    parK07_t94 parK07_t188

theorem parK07 :
    ∀ P ∈ aliveB UB06, ParentGood (13 / 50 : ℚ) 6 (by norm_num) UB07 P :=
  forall_of_slice _ 271 (by decide +kernel) parK07_t189

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
