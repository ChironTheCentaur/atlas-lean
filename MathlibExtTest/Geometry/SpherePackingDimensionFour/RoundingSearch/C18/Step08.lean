/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step08_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step08_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step08_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step08_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step08_4

/-! The step to level 8: every parent of level 7 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK08_t1 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 2 1 (by norm_num)
    parK08_s0 parK08_s1

theorem parK08_t2 :
    ∀ P ∈ ((aliveB UB07).drop 3).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 3 2 1 (by norm_num)
    parK08_s3 parK08_s4

theorem parK08_t3 :
    ∀ P ∈ ((aliveB UB07).drop 2).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 2 3 1 (by norm_num)
    parK08_s2 parK08_t2

theorem parK08_t4 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 5 2 (by norm_num)
    parK08_t1 parK08_t3

theorem parK08_t5 :
    ∀ P ∈ ((aliveB UB07).drop 5).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 5 2 1 (by norm_num)
    parK08_s5 parK08_s6

theorem parK08_t6 :
    ∀ P ∈ ((aliveB UB07).drop 8).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 8 2 1 (by norm_num)
    parK08_s8 parK08_s9

theorem parK08_t7 :
    ∀ P ∈ ((aliveB UB07).drop 7).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 7 3 1 (by norm_num)
    parK08_s7 parK08_t6

theorem parK08_t8 :
    ∀ P ∈ ((aliveB UB07).drop 5).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 5 5 2 (by norm_num)
    parK08_t5 parK08_t7

theorem parK08_t9 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 10 5 (by norm_num)
    parK08_t4 parK08_t8

theorem parK08_t10 :
    ∀ P ∈ ((aliveB UB07).drop 10).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 10 2 1 (by norm_num)
    parK08_s10 parK08_s11

theorem parK08_t11 :
    ∀ P ∈ ((aliveB UB07).drop 13).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 13 2 1 (by norm_num)
    parK08_s13 parK08_s14

theorem parK08_t12 :
    ∀ P ∈ ((aliveB UB07).drop 12).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 12 3 1 (by norm_num)
    parK08_s12 parK08_t11

theorem parK08_t13 :
    ∀ P ∈ ((aliveB UB07).drop 10).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 10 5 2 (by norm_num)
    parK08_t10 parK08_t12

theorem parK08_t14 :
    ∀ P ∈ ((aliveB UB07).drop 15).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 15 2 1 (by norm_num)
    parK08_s15 parK08_s16

theorem parK08_t15 :
    ∀ P ∈ ((aliveB UB07).drop 18).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 18 2 1 (by norm_num)
    parK08_s18 parK08_s19

theorem parK08_t16 :
    ∀ P ∈ ((aliveB UB07).drop 17).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 17 3 1 (by norm_num)
    parK08_s17 parK08_t15

theorem parK08_t17 :
    ∀ P ∈ ((aliveB UB07).drop 15).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 15 5 2 (by norm_num)
    parK08_t14 parK08_t16

theorem parK08_t18 :
    ∀ P ∈ ((aliveB UB07).drop 10).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 10 10 5 (by norm_num)
    parK08_t13 parK08_t17

theorem parK08_t19 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 20,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 20 10 (by norm_num)
    parK08_t9 parK08_t18

theorem parK08_t20 :
    ∀ P ∈ ((aliveB UB07).drop 20).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 20 2 1 (by norm_num)
    parK08_s20 parK08_s21

theorem parK08_t21 :
    ∀ P ∈ ((aliveB UB07).drop 23).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 23 2 1 (by norm_num)
    parK08_s23 parK08_s24

theorem parK08_t22 :
    ∀ P ∈ ((aliveB UB07).drop 22).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 22 3 1 (by norm_num)
    parK08_s22 parK08_t21

theorem parK08_t23 :
    ∀ P ∈ ((aliveB UB07).drop 20).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 20 5 2 (by norm_num)
    parK08_t20 parK08_t22

theorem parK08_t24 :
    ∀ P ∈ ((aliveB UB07).drop 25).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 25 2 1 (by norm_num)
    parK08_s25 parK08_s26

theorem parK08_t25 :
    ∀ P ∈ ((aliveB UB07).drop 28).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 28 2 1 (by norm_num)
    parK08_s28 parK08_s29

theorem parK08_t26 :
    ∀ P ∈ ((aliveB UB07).drop 27).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 27 3 1 (by norm_num)
    parK08_s27 parK08_t25

theorem parK08_t27 :
    ∀ P ∈ ((aliveB UB07).drop 25).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 25 5 2 (by norm_num)
    parK08_t24 parK08_t26

theorem parK08_t28 :
    ∀ P ∈ ((aliveB UB07).drop 20).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 20 10 5 (by norm_num)
    parK08_t23 parK08_t27

theorem parK08_t29 :
    ∀ P ∈ ((aliveB UB07).drop 30).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 30 2 1 (by norm_num)
    parK08_s30 parK08_s31

theorem parK08_t30 :
    ∀ P ∈ ((aliveB UB07).drop 33).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 33 2 1 (by norm_num)
    parK08_s33 parK08_s34

theorem parK08_t31 :
    ∀ P ∈ ((aliveB UB07).drop 32).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 32 3 1 (by norm_num)
    parK08_s32 parK08_t30

theorem parK08_t32 :
    ∀ P ∈ ((aliveB UB07).drop 30).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 30 5 2 (by norm_num)
    parK08_t29 parK08_t31

theorem parK08_t33 :
    ∀ P ∈ ((aliveB UB07).drop 36).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 36 2 1 (by norm_num)
    parK08_s36 parK08_s37

theorem parK08_t34 :
    ∀ P ∈ ((aliveB UB07).drop 35).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 35 3 1 (by norm_num)
    parK08_s35 parK08_t33

theorem parK08_t35 :
    ∀ P ∈ ((aliveB UB07).drop 39).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 39 2 1 (by norm_num)
    parK08_s39 parK08_s40

theorem parK08_t36 :
    ∀ P ∈ ((aliveB UB07).drop 38).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 38 3 1 (by norm_num)
    parK08_s38 parK08_t35

theorem parK08_t37 :
    ∀ P ∈ ((aliveB UB07).drop 35).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 35 6 3 (by norm_num)
    parK08_t34 parK08_t36

theorem parK08_t38 :
    ∀ P ∈ ((aliveB UB07).drop 30).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 30 11 5 (by norm_num)
    parK08_t32 parK08_t37

theorem parK08_t39 :
    ∀ P ∈ ((aliveB UB07).drop 20).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 20 21 10 (by norm_num)
    parK08_t28 parK08_t38

theorem parK08_t40 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 41,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 41 20 (by norm_num)
    parK08_t19 parK08_t39

theorem parK08_t41 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 2 1 (by norm_num)
    parK08_s41 parK08_s42

theorem parK08_t42 :
    ∀ P ∈ ((aliveB UB07).drop 44).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 44 2 1 (by norm_num)
    parK08_s44 parK08_s45

theorem parK08_t43 :
    ∀ P ∈ ((aliveB UB07).drop 43).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 43 3 1 (by norm_num)
    parK08_s43 parK08_t42

theorem parK08_t44 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 5 2 (by norm_num)
    parK08_t41 parK08_t43

theorem parK08_t45 :
    ∀ P ∈ ((aliveB UB07).drop 46).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 46 2 1 (by norm_num)
    parK08_s46 parK08_s47

theorem parK08_t46 :
    ∀ P ∈ ((aliveB UB07).drop 49).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 49 2 1 (by norm_num)
    parK08_s49 parK08_s50

theorem parK08_t47 :
    ∀ P ∈ ((aliveB UB07).drop 48).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 48 3 1 (by norm_num)
    parK08_s48 parK08_t46

theorem parK08_t48 :
    ∀ P ∈ ((aliveB UB07).drop 46).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 46 5 2 (by norm_num)
    parK08_t45 parK08_t47

theorem parK08_t49 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 10 5 (by norm_num)
    parK08_t44 parK08_t48

theorem parK08_t50 :
    ∀ P ∈ ((aliveB UB07).drop 51).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 51 2 1 (by norm_num)
    parK08_s51 parK08_s52

theorem parK08_t51 :
    ∀ P ∈ ((aliveB UB07).drop 54).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 54 2 1 (by norm_num)
    parK08_s54 parK08_s55

theorem parK08_t52 :
    ∀ P ∈ ((aliveB UB07).drop 53).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 53 3 1 (by norm_num)
    parK08_s53 parK08_t51

theorem parK08_t53 :
    ∀ P ∈ ((aliveB UB07).drop 51).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 51 5 2 (by norm_num)
    parK08_t50 parK08_t52

theorem parK08_t54 :
    ∀ P ∈ ((aliveB UB07).drop 57).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 57 2 1 (by norm_num)
    parK08_s57 parK08_s58

theorem parK08_t55 :
    ∀ P ∈ ((aliveB UB07).drop 56).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 56 3 1 (by norm_num)
    parK08_s56 parK08_t54

theorem parK08_t56 :
    ∀ P ∈ ((aliveB UB07).drop 60).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 60 2 1 (by norm_num)
    parK08_s60 parK08_s61

theorem parK08_t57 :
    ∀ P ∈ ((aliveB UB07).drop 59).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 59 3 1 (by norm_num)
    parK08_s59 parK08_t56

theorem parK08_t58 :
    ∀ P ∈ ((aliveB UB07).drop 56).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 56 6 3 (by norm_num)
    parK08_t55 parK08_t57

theorem parK08_t59 :
    ∀ P ∈ ((aliveB UB07).drop 51).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 51 11 5 (by norm_num)
    parK08_t53 parK08_t58

theorem parK08_t60 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 21 10 (by norm_num)
    parK08_t49 parK08_t59

theorem parK08_t61 :
    ∀ P ∈ ((aliveB UB07).drop 62).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 62 2 1 (by norm_num)
    parK08_s62 parK08_s63

theorem parK08_t62 :
    ∀ P ∈ ((aliveB UB07).drop 65).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 65 2 1 (by norm_num)
    parK08_s65 parK08_s66

theorem parK08_t63 :
    ∀ P ∈ ((aliveB UB07).drop 64).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 64 3 1 (by norm_num)
    parK08_s64 parK08_t62

theorem parK08_t64 :
    ∀ P ∈ ((aliveB UB07).drop 62).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 62 5 2 (by norm_num)
    parK08_t61 parK08_t63

theorem parK08_t65 :
    ∀ P ∈ ((aliveB UB07).drop 67).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 67 2 1 (by norm_num)
    parK08_s67 parK08_s68

theorem parK08_t66 :
    ∀ P ∈ ((aliveB UB07).drop 70).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 70 2 1 (by norm_num)
    parK08_s70 parK08_s71

theorem parK08_t67 :
    ∀ P ∈ ((aliveB UB07).drop 69).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 69 3 1 (by norm_num)
    parK08_s69 parK08_t66

theorem parK08_t68 :
    ∀ P ∈ ((aliveB UB07).drop 67).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 67 5 2 (by norm_num)
    parK08_t65 parK08_t67

theorem parK08_t69 :
    ∀ P ∈ ((aliveB UB07).drop 62).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 62 10 5 (by norm_num)
    parK08_t64 parK08_t68

theorem parK08_t70 :
    ∀ P ∈ ((aliveB UB07).drop 72).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 72 2 1 (by norm_num)
    parK08_s72 parK08_s73

theorem parK08_t71 :
    ∀ P ∈ ((aliveB UB07).drop 75).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 75 2 1 (by norm_num)
    parK08_s75 parK08_s76

theorem parK08_t72 :
    ∀ P ∈ ((aliveB UB07).drop 74).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 74 3 1 (by norm_num)
    parK08_s74 parK08_t71

theorem parK08_t73 :
    ∀ P ∈ ((aliveB UB07).drop 72).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 72 5 2 (by norm_num)
    parK08_t70 parK08_t72

theorem parK08_t74 :
    ∀ P ∈ ((aliveB UB07).drop 78).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 78 2 1 (by norm_num)
    parK08_s78 parK08_s79

theorem parK08_t75 :
    ∀ P ∈ ((aliveB UB07).drop 77).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 77 3 1 (by norm_num)
    parK08_s77 parK08_t74

theorem parK08_t76 :
    ∀ P ∈ ((aliveB UB07).drop 82).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 82 2 1 (by norm_num)
    parK08_s82 parK08_s83

theorem parK08_t77 :
    ∀ P ∈ ((aliveB UB07).drop 80).take 4,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 80 4 2 (by norm_num)
    parK08_s80 parK08_t76

theorem parK08_t78 :
    ∀ P ∈ ((aliveB UB07).drop 77).take 7,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 77 7 3 (by norm_num)
    parK08_t75 parK08_t77

theorem parK08_t79 :
    ∀ P ∈ ((aliveB UB07).drop 72).take 12,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 72 12 5 (by norm_num)
    parK08_t73 parK08_t78

theorem parK08_t80 :
    ∀ P ∈ ((aliveB UB07).drop 62).take 22,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 62 22 10 (by norm_num)
    parK08_t69 parK08_t79

theorem parK08_t81 :
    ∀ P ∈ ((aliveB UB07).drop 41).take 43,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 41 43 21 (by norm_num)
    parK08_t60 parK08_t80

theorem parK08_t82 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 84,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 84 41 (by norm_num)
    parK08_t40 parK08_t81

theorem parK08_t83 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 2 1 (by norm_num)
    parK08_s84 parK08_s85

theorem parK08_t84 :
    ∀ P ∈ ((aliveB UB07).drop 87).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 87 2 1 (by norm_num)
    parK08_s87 parK08_s88

theorem parK08_t85 :
    ∀ P ∈ ((aliveB UB07).drop 86).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 86 3 1 (by norm_num)
    parK08_s86 parK08_t84

theorem parK08_t86 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 5 2 (by norm_num)
    parK08_t83 parK08_t85

theorem parK08_t87 :
    ∀ P ∈ ((aliveB UB07).drop 89).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 89 2 1 (by norm_num)
    parK08_s89 parK08_s90

theorem parK08_t88 :
    ∀ P ∈ ((aliveB UB07).drop 92).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 92 2 1 (by norm_num)
    parK08_s92 parK08_s93

theorem parK08_t89 :
    ∀ P ∈ ((aliveB UB07).drop 91).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 91 3 1 (by norm_num)
    parK08_s91 parK08_t88

theorem parK08_t90 :
    ∀ P ∈ ((aliveB UB07).drop 89).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 89 5 2 (by norm_num)
    parK08_t87 parK08_t89

theorem parK08_t91 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 10 5 (by norm_num)
    parK08_t86 parK08_t90

theorem parK08_t92 :
    ∀ P ∈ ((aliveB UB07).drop 94).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 94 2 1 (by norm_num)
    parK08_s94 parK08_s95

theorem parK08_t93 :
    ∀ P ∈ ((aliveB UB07).drop 97).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 97 2 1 (by norm_num)
    parK08_s97 parK08_s98

theorem parK08_t94 :
    ∀ P ∈ ((aliveB UB07).drop 96).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 96 3 1 (by norm_num)
    parK08_s96 parK08_t93

theorem parK08_t95 :
    ∀ P ∈ ((aliveB UB07).drop 94).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 94 5 2 (by norm_num)
    parK08_t92 parK08_t94

theorem parK08_t96 :
    ∀ P ∈ ((aliveB UB07).drop 100).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 100 2 1 (by norm_num)
    parK08_s100 parK08_s101

theorem parK08_t97 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 3 1 (by norm_num)
    parK08_s99 parK08_t96

theorem parK08_t98 :
    ∀ P ∈ ((aliveB UB07).drop 103).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 103 2 1 (by norm_num)
    parK08_s103 parK08_s104

theorem parK08_t99 :
    ∀ P ∈ ((aliveB UB07).drop 102).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 102 3 1 (by norm_num)
    parK08_s102 parK08_t98

theorem parK08_t100 :
    ∀ P ∈ ((aliveB UB07).drop 99).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 99 6 3 (by norm_num)
    parK08_t97 parK08_t99

theorem parK08_t101 :
    ∀ P ∈ ((aliveB UB07).drop 94).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 94 11 5 (by norm_num)
    parK08_t95 parK08_t100

theorem parK08_t102 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 21 10 (by norm_num)
    parK08_t91 parK08_t101

theorem parK08_t103 :
    ∀ P ∈ ((aliveB UB07).drop 105).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 105 2 1 (by norm_num)
    parK08_s105 parK08_s106

theorem parK08_t104 :
    ∀ P ∈ ((aliveB UB07).drop 108).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 108 2 1 (by norm_num)
    parK08_s108 parK08_s109

theorem parK08_t105 :
    ∀ P ∈ ((aliveB UB07).drop 107).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 107 3 1 (by norm_num)
    parK08_s107 parK08_t104

theorem parK08_t106 :
    ∀ P ∈ ((aliveB UB07).drop 105).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 105 5 2 (by norm_num)
    parK08_t103 parK08_t105

theorem parK08_t107 :
    ∀ P ∈ ((aliveB UB07).drop 110).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 110 2 1 (by norm_num)
    parK08_s110 parK08_s111

theorem parK08_t108 :
    ∀ P ∈ ((aliveB UB07).drop 113).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 113 2 1 (by norm_num)
    parK08_s113 parK08_s114

theorem parK08_t109 :
    ∀ P ∈ ((aliveB UB07).drop 112).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 112 3 1 (by norm_num)
    parK08_s112 parK08_t108

theorem parK08_t110 :
    ∀ P ∈ ((aliveB UB07).drop 110).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 110 5 2 (by norm_num)
    parK08_t107 parK08_t109

theorem parK08_t111 :
    ∀ P ∈ ((aliveB UB07).drop 105).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 105 10 5 (by norm_num)
    parK08_t106 parK08_t110

theorem parK08_t112 :
    ∀ P ∈ ((aliveB UB07).drop 115).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 115 2 1 (by norm_num)
    parK08_s115 parK08_s116

theorem parK08_t113 :
    ∀ P ∈ ((aliveB UB07).drop 118).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 118 2 1 (by norm_num)
    parK08_s118 parK08_s119

theorem parK08_t114 :
    ∀ P ∈ ((aliveB UB07).drop 117).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 117 3 1 (by norm_num)
    parK08_s117 parK08_t113

theorem parK08_t115 :
    ∀ P ∈ ((aliveB UB07).drop 115).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 115 5 2 (by norm_num)
    parK08_t112 parK08_t114

theorem parK08_t116 :
    ∀ P ∈ ((aliveB UB07).drop 121).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 121 2 1 (by norm_num)
    parK08_s121 parK08_s122

theorem parK08_t117 :
    ∀ P ∈ ((aliveB UB07).drop 120).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 120 3 1 (by norm_num)
    parK08_s120 parK08_t116

theorem parK08_t118 :
    ∀ P ∈ ((aliveB UB07).drop 124).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 124 2 1 (by norm_num)
    parK08_s124 parK08_s125

theorem parK08_t119 :
    ∀ P ∈ ((aliveB UB07).drop 123).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 123 3 1 (by norm_num)
    parK08_s123 parK08_t118

theorem parK08_t120 :
    ∀ P ∈ ((aliveB UB07).drop 120).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 120 6 3 (by norm_num)
    parK08_t117 parK08_t119

theorem parK08_t121 :
    ∀ P ∈ ((aliveB UB07).drop 115).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 115 11 5 (by norm_num)
    parK08_t115 parK08_t120

theorem parK08_t122 :
    ∀ P ∈ ((aliveB UB07).drop 105).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 105 21 10 (by norm_num)
    parK08_t111 parK08_t121

theorem parK08_t123 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 42,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 42 21 (by norm_num)
    parK08_t102 parK08_t122

theorem parK08_t124 :
    ∀ P ∈ ((aliveB UB07).drop 126).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 126 2 1 (by norm_num)
    parK08_s126 parK08_s127

theorem parK08_t125 :
    ∀ P ∈ ((aliveB UB07).drop 129).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 129 2 1 (by norm_num)
    parK08_s129 parK08_s130

theorem parK08_t126 :
    ∀ P ∈ ((aliveB UB07).drop 128).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 128 3 1 (by norm_num)
    parK08_s128 parK08_t125

theorem parK08_t127 :
    ∀ P ∈ ((aliveB UB07).drop 126).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 126 5 2 (by norm_num)
    parK08_t124 parK08_t126

theorem parK08_t128 :
    ∀ P ∈ ((aliveB UB07).drop 131).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 131 2 1 (by norm_num)
    parK08_s131 parK08_s132

theorem parK08_t129 :
    ∀ P ∈ ((aliveB UB07).drop 134).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 134 2 1 (by norm_num)
    parK08_s134 parK08_s135

theorem parK08_t130 :
    ∀ P ∈ ((aliveB UB07).drop 133).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 133 3 1 (by norm_num)
    parK08_s133 parK08_t129

theorem parK08_t131 :
    ∀ P ∈ ((aliveB UB07).drop 131).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 131 5 2 (by norm_num)
    parK08_t128 parK08_t130

theorem parK08_t132 :
    ∀ P ∈ ((aliveB UB07).drop 126).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 126 10 5 (by norm_num)
    parK08_t127 parK08_t131

theorem parK08_t133 :
    ∀ P ∈ ((aliveB UB07).drop 136).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 136 2 1 (by norm_num)
    parK08_s136 parK08_s137

theorem parK08_t134 :
    ∀ P ∈ ((aliveB UB07).drop 139).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 139 2 1 (by norm_num)
    parK08_s139 parK08_s140

theorem parK08_t135 :
    ∀ P ∈ ((aliveB UB07).drop 138).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 138 3 1 (by norm_num)
    parK08_s138 parK08_t134

theorem parK08_t136 :
    ∀ P ∈ ((aliveB UB07).drop 136).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 136 5 2 (by norm_num)
    parK08_t133 parK08_t135

theorem parK08_t137 :
    ∀ P ∈ ((aliveB UB07).drop 142).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 142 2 1 (by norm_num)
    parK08_s142 parK08_s143

theorem parK08_t138 :
    ∀ P ∈ ((aliveB UB07).drop 141).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 141 3 1 (by norm_num)
    parK08_s141 parK08_t137

theorem parK08_t139 :
    ∀ P ∈ ((aliveB UB07).drop 145).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 145 2 1 (by norm_num)
    parK08_s145 parK08_s146

theorem parK08_t140 :
    ∀ P ∈ ((aliveB UB07).drop 144).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 144 3 1 (by norm_num)
    parK08_s144 parK08_t139

theorem parK08_t141 :
    ∀ P ∈ ((aliveB UB07).drop 141).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 141 6 3 (by norm_num)
    parK08_t138 parK08_t140

theorem parK08_t142 :
    ∀ P ∈ ((aliveB UB07).drop 136).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 136 11 5 (by norm_num)
    parK08_t136 parK08_t141

theorem parK08_t143 :
    ∀ P ∈ ((aliveB UB07).drop 126).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 126 21 10 (by norm_num)
    parK08_t132 parK08_t142

theorem parK08_t144 :
    ∀ P ∈ ((aliveB UB07).drop 147).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 147 2 1 (by norm_num)
    parK08_s147 parK08_s148

theorem parK08_t145 :
    ∀ P ∈ ((aliveB UB07).drop 150).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 150 2 1 (by norm_num)
    parK08_s150 parK08_s151

theorem parK08_t146 :
    ∀ P ∈ ((aliveB UB07).drop 149).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 149 3 1 (by norm_num)
    parK08_s149 parK08_t145

theorem parK08_t147 :
    ∀ P ∈ ((aliveB UB07).drop 147).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 147 5 2 (by norm_num)
    parK08_t144 parK08_t146

theorem parK08_t148 :
    ∀ P ∈ ((aliveB UB07).drop 152).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 152 2 1 (by norm_num)
    parK08_s152 parK08_s153

theorem parK08_t149 :
    ∀ P ∈ ((aliveB UB07).drop 155).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 155 2 1 (by norm_num)
    parK08_s155 parK08_s156

theorem parK08_t150 :
    ∀ P ∈ ((aliveB UB07).drop 154).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 154 3 1 (by norm_num)
    parK08_s154 parK08_t149

theorem parK08_t151 :
    ∀ P ∈ ((aliveB UB07).drop 152).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 152 5 2 (by norm_num)
    parK08_t148 parK08_t150

theorem parK08_t152 :
    ∀ P ∈ ((aliveB UB07).drop 147).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 147 10 5 (by norm_num)
    parK08_t147 parK08_t151

theorem parK08_t153 :
    ∀ P ∈ ((aliveB UB07).drop 157).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 157 2 1 (by norm_num)
    parK08_s157 parK08_s158

theorem parK08_t154 :
    ∀ P ∈ ((aliveB UB07).drop 160).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 160 2 1 (by norm_num)
    parK08_s160 parK08_s161

theorem parK08_t155 :
    ∀ P ∈ ((aliveB UB07).drop 159).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 159 3 1 (by norm_num)
    parK08_s159 parK08_t154

theorem parK08_t156 :
    ∀ P ∈ ((aliveB UB07).drop 157).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 157 5 2 (by norm_num)
    parK08_t153 parK08_t155

theorem parK08_t157 :
    ∀ P ∈ ((aliveB UB07).drop 163).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 163 2 1 (by norm_num)
    parK08_s163 parK08_s164

theorem parK08_t158 :
    ∀ P ∈ ((aliveB UB07).drop 162).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 162 3 1 (by norm_num)
    parK08_s162 parK08_t157

theorem parK08_t159 :
    ∀ P ∈ ((aliveB UB07).drop 166).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 166 2 1 (by norm_num)
    parK08_s166 parK08_s167

theorem parK08_t160 :
    ∀ P ∈ ((aliveB UB07).drop 165).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 165 3 1 (by norm_num)
    parK08_s165 parK08_t159

theorem parK08_t161 :
    ∀ P ∈ ((aliveB UB07).drop 162).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 162 6 3 (by norm_num)
    parK08_t158 parK08_t160

theorem parK08_t162 :
    ∀ P ∈ ((aliveB UB07).drop 157).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 157 11 5 (by norm_num)
    parK08_t156 parK08_t161

theorem parK08_t163 :
    ∀ P ∈ ((aliveB UB07).drop 147).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 147 21 10 (by norm_num)
    parK08_t152 parK08_t162

theorem parK08_t164 :
    ∀ P ∈ ((aliveB UB07).drop 126).take 42,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 126 42 21 (by norm_num)
    parK08_t143 parK08_t163

theorem parK08_t165 :
    ∀ P ∈ ((aliveB UB07).drop 84).take 84,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 84 84 42 (by norm_num)
    parK08_t123 parK08_t164

theorem parK08_t166 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 168,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 168 84 (by norm_num)
    parK08_t82 parK08_t165

theorem parK08_t167 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 2 1 (by norm_num)
    parK08_s168 parK08_s169

theorem parK08_t168 :
    ∀ P ∈ ((aliveB UB07).drop 171).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 171 2 1 (by norm_num)
    parK08_s171 parK08_s172

theorem parK08_t169 :
    ∀ P ∈ ((aliveB UB07).drop 170).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 170 3 1 (by norm_num)
    parK08_s170 parK08_t168

theorem parK08_t170 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 5 2 (by norm_num)
    parK08_t167 parK08_t169

theorem parK08_t171 :
    ∀ P ∈ ((aliveB UB07).drop 173).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 173 2 1 (by norm_num)
    parK08_s173 parK08_s174

theorem parK08_t172 :
    ∀ P ∈ ((aliveB UB07).drop 176).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 176 2 1 (by norm_num)
    parK08_s176 parK08_s177

theorem parK08_t173 :
    ∀ P ∈ ((aliveB UB07).drop 175).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 175 3 1 (by norm_num)
    parK08_s175 parK08_t172

theorem parK08_t174 :
    ∀ P ∈ ((aliveB UB07).drop 173).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 173 5 2 (by norm_num)
    parK08_t171 parK08_t173

theorem parK08_t175 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 10 5 (by norm_num)
    parK08_t170 parK08_t174

theorem parK08_t176 :
    ∀ P ∈ ((aliveB UB07).drop 178).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 178 2 1 (by norm_num)
    parK08_s178 parK08_s179

theorem parK08_t177 :
    ∀ P ∈ ((aliveB UB07).drop 181).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 181 2 1 (by norm_num)
    parK08_s181 parK08_s182

theorem parK08_t178 :
    ∀ P ∈ ((aliveB UB07).drop 180).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 180 3 1 (by norm_num)
    parK08_s180 parK08_t177

theorem parK08_t179 :
    ∀ P ∈ ((aliveB UB07).drop 178).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 178 5 2 (by norm_num)
    parK08_t176 parK08_t178

theorem parK08_t180 :
    ∀ P ∈ ((aliveB UB07).drop 183).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 183 2 1 (by norm_num)
    parK08_s183 parK08_s184

theorem parK08_t181 :
    ∀ P ∈ ((aliveB UB07).drop 186).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 186 2 1 (by norm_num)
    parK08_s186 parK08_s187

theorem parK08_t182 :
    ∀ P ∈ ((aliveB UB07).drop 185).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 185 3 1 (by norm_num)
    parK08_s185 parK08_t181

theorem parK08_t183 :
    ∀ P ∈ ((aliveB UB07).drop 183).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 183 5 2 (by norm_num)
    parK08_t180 parK08_t182

theorem parK08_t184 :
    ∀ P ∈ ((aliveB UB07).drop 178).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 178 10 5 (by norm_num)
    parK08_t179 parK08_t183

theorem parK08_t185 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 20,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 20 10 (by norm_num)
    parK08_t175 parK08_t184

theorem parK08_t186 :
    ∀ P ∈ ((aliveB UB07).drop 188).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 188 2 1 (by norm_num)
    parK08_s188 parK08_s189

theorem parK08_t187 :
    ∀ P ∈ ((aliveB UB07).drop 191).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 191 2 1 (by norm_num)
    parK08_s191 parK08_s192

theorem parK08_t188 :
    ∀ P ∈ ((aliveB UB07).drop 190).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 190 3 1 (by norm_num)
    parK08_s190 parK08_t187

theorem parK08_t189 :
    ∀ P ∈ ((aliveB UB07).drop 188).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 188 5 2 (by norm_num)
    parK08_t186 parK08_t188

theorem parK08_t190 :
    ∀ P ∈ ((aliveB UB07).drop 193).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 193 2 1 (by norm_num)
    parK08_s193 parK08_s194

theorem parK08_t191 :
    ∀ P ∈ ((aliveB UB07).drop 196).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 196 2 1 (by norm_num)
    parK08_s196 parK08_s197

theorem parK08_t192 :
    ∀ P ∈ ((aliveB UB07).drop 195).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 195 3 1 (by norm_num)
    parK08_s195 parK08_t191

theorem parK08_t193 :
    ∀ P ∈ ((aliveB UB07).drop 193).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 193 5 2 (by norm_num)
    parK08_t190 parK08_t192

theorem parK08_t194 :
    ∀ P ∈ ((aliveB UB07).drop 188).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 188 10 5 (by norm_num)
    parK08_t189 parK08_t193

theorem parK08_t195 :
    ∀ P ∈ ((aliveB UB07).drop 198).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 198 2 1 (by norm_num)
    parK08_s198 parK08_s199

theorem parK08_t196 :
    ∀ P ∈ ((aliveB UB07).drop 201).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 201 2 1 (by norm_num)
    parK08_s201 parK08_s202

theorem parK08_t197 :
    ∀ P ∈ ((aliveB UB07).drop 200).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 200 3 1 (by norm_num)
    parK08_s200 parK08_t196

theorem parK08_t198 :
    ∀ P ∈ ((aliveB UB07).drop 198).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 198 5 2 (by norm_num)
    parK08_t195 parK08_t197

theorem parK08_t199 :
    ∀ P ∈ ((aliveB UB07).drop 204).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 204 2 1 (by norm_num)
    parK08_s204 parK08_s205

theorem parK08_t200 :
    ∀ P ∈ ((aliveB UB07).drop 203).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 203 3 1 (by norm_num)
    parK08_s203 parK08_t199

theorem parK08_t201 :
    ∀ P ∈ ((aliveB UB07).drop 207).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 207 2 1 (by norm_num)
    parK08_s207 parK08_s208

theorem parK08_t202 :
    ∀ P ∈ ((aliveB UB07).drop 206).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 206 3 1 (by norm_num)
    parK08_s206 parK08_t201

theorem parK08_t203 :
    ∀ P ∈ ((aliveB UB07).drop 203).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 203 6 3 (by norm_num)
    parK08_t200 parK08_t202

theorem parK08_t204 :
    ∀ P ∈ ((aliveB UB07).drop 198).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 198 11 5 (by norm_num)
    parK08_t198 parK08_t203

theorem parK08_t205 :
    ∀ P ∈ ((aliveB UB07).drop 188).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 188 21 10 (by norm_num)
    parK08_t194 parK08_t204

theorem parK08_t206 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 41,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 41 20 (by norm_num)
    parK08_t185 parK08_t205

theorem parK08_t207 :
    ∀ P ∈ ((aliveB UB07).drop 209).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 209 2 1 (by norm_num)
    parK08_s209 parK08_s210

theorem parK08_t208 :
    ∀ P ∈ ((aliveB UB07).drop 212).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 212 2 1 (by norm_num)
    parK08_s212 parK08_s213

theorem parK08_t209 :
    ∀ P ∈ ((aliveB UB07).drop 211).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 211 3 1 (by norm_num)
    parK08_s211 parK08_t208

theorem parK08_t210 :
    ∀ P ∈ ((aliveB UB07).drop 209).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 209 5 2 (by norm_num)
    parK08_t207 parK08_t209

theorem parK08_t211 :
    ∀ P ∈ ((aliveB UB07).drop 214).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 214 2 1 (by norm_num)
    parK08_s214 parK08_s215

theorem parK08_t212 :
    ∀ P ∈ ((aliveB UB07).drop 217).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 217 2 1 (by norm_num)
    parK08_s217 parK08_s218

theorem parK08_t213 :
    ∀ P ∈ ((aliveB UB07).drop 216).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 216 3 1 (by norm_num)
    parK08_s216 parK08_t212

theorem parK08_t214 :
    ∀ P ∈ ((aliveB UB07).drop 214).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 214 5 2 (by norm_num)
    parK08_t211 parK08_t213

theorem parK08_t215 :
    ∀ P ∈ ((aliveB UB07).drop 209).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 209 10 5 (by norm_num)
    parK08_t210 parK08_t214

theorem parK08_t216 :
    ∀ P ∈ ((aliveB UB07).drop 219).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 219 2 1 (by norm_num)
    parK08_s219 parK08_s220

theorem parK08_t217 :
    ∀ P ∈ ((aliveB UB07).drop 222).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 222 2 1 (by norm_num)
    parK08_s222 parK08_s223

theorem parK08_t218 :
    ∀ P ∈ ((aliveB UB07).drop 221).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 221 3 1 (by norm_num)
    parK08_s221 parK08_t217

theorem parK08_t219 :
    ∀ P ∈ ((aliveB UB07).drop 219).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 219 5 2 (by norm_num)
    parK08_t216 parK08_t218

theorem parK08_t220 :
    ∀ P ∈ ((aliveB UB07).drop 225).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 225 2 1 (by norm_num)
    parK08_s225 parK08_s226

theorem parK08_t221 :
    ∀ P ∈ ((aliveB UB07).drop 224).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 224 3 1 (by norm_num)
    parK08_s224 parK08_t220

theorem parK08_t222 :
    ∀ P ∈ ((aliveB UB07).drop 228).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 228 2 1 (by norm_num)
    parK08_s228 parK08_s229

theorem parK08_t223 :
    ∀ P ∈ ((aliveB UB07).drop 227).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 227 3 1 (by norm_num)
    parK08_s227 parK08_t222

theorem parK08_t224 :
    ∀ P ∈ ((aliveB UB07).drop 224).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 224 6 3 (by norm_num)
    parK08_t221 parK08_t223

theorem parK08_t225 :
    ∀ P ∈ ((aliveB UB07).drop 219).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 219 11 5 (by norm_num)
    parK08_t219 parK08_t224

theorem parK08_t226 :
    ∀ P ∈ ((aliveB UB07).drop 209).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 209 21 10 (by norm_num)
    parK08_t215 parK08_t225

theorem parK08_t227 :
    ∀ P ∈ ((aliveB UB07).drop 230).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 230 2 1 (by norm_num)
    parK08_s230 parK08_s231

theorem parK08_t228 :
    ∀ P ∈ ((aliveB UB07).drop 233).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 233 2 1 (by norm_num)
    parK08_s233 parK08_s234

theorem parK08_t229 :
    ∀ P ∈ ((aliveB UB07).drop 232).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 232 3 1 (by norm_num)
    parK08_s232 parK08_t228

theorem parK08_t230 :
    ∀ P ∈ ((aliveB UB07).drop 230).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 230 5 2 (by norm_num)
    parK08_t227 parK08_t229

theorem parK08_t231 :
    ∀ P ∈ ((aliveB UB07).drop 235).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 235 2 1 (by norm_num)
    parK08_s235 parK08_s236

theorem parK08_t232 :
    ∀ P ∈ ((aliveB UB07).drop 238).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 238 2 1 (by norm_num)
    parK08_s238 parK08_s239

theorem parK08_t233 :
    ∀ P ∈ ((aliveB UB07).drop 237).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 237 3 1 (by norm_num)
    parK08_s237 parK08_t232

theorem parK08_t234 :
    ∀ P ∈ ((aliveB UB07).drop 235).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 235 5 2 (by norm_num)
    parK08_t231 parK08_t233

theorem parK08_t235 :
    ∀ P ∈ ((aliveB UB07).drop 230).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 230 10 5 (by norm_num)
    parK08_t230 parK08_t234

theorem parK08_t236 :
    ∀ P ∈ ((aliveB UB07).drop 240).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 240 2 1 (by norm_num)
    parK08_s240 parK08_s241

theorem parK08_t237 :
    ∀ P ∈ ((aliveB UB07).drop 243).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 243 2 1 (by norm_num)
    parK08_s243 parK08_s244

theorem parK08_t238 :
    ∀ P ∈ ((aliveB UB07).drop 242).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 242 3 1 (by norm_num)
    parK08_s242 parK08_t237

theorem parK08_t239 :
    ∀ P ∈ ((aliveB UB07).drop 240).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 240 5 2 (by norm_num)
    parK08_t236 parK08_t238

theorem parK08_t240 :
    ∀ P ∈ ((aliveB UB07).drop 246).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 246 2 1 (by norm_num)
    parK08_s246 parK08_s247

theorem parK08_t241 :
    ∀ P ∈ ((aliveB UB07).drop 245).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 245 3 1 (by norm_num)
    parK08_s245 parK08_t240

theorem parK08_t242 :
    ∀ P ∈ ((aliveB UB07).drop 249).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 249 2 1 (by norm_num)
    parK08_s249 parK08_s250

theorem parK08_t243 :
    ∀ P ∈ ((aliveB UB07).drop 248).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 248 3 1 (by norm_num)
    parK08_s248 parK08_t242

theorem parK08_t244 :
    ∀ P ∈ ((aliveB UB07).drop 245).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 245 6 3 (by norm_num)
    parK08_t241 parK08_t243

theorem parK08_t245 :
    ∀ P ∈ ((aliveB UB07).drop 240).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 240 11 5 (by norm_num)
    parK08_t239 parK08_t244

theorem parK08_t246 :
    ∀ P ∈ ((aliveB UB07).drop 230).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 230 21 10 (by norm_num)
    parK08_t235 parK08_t245

theorem parK08_t247 :
    ∀ P ∈ ((aliveB UB07).drop 209).take 42,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 209 42 21 (by norm_num)
    parK08_t226 parK08_t246

theorem parK08_t248 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 83,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 83 41 (by norm_num)
    parK08_t206 parK08_t247

theorem parK08_t249 :
    ∀ P ∈ ((aliveB UB07).drop 251).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 251 2 1 (by norm_num)
    parK08_s251 parK08_s252

theorem parK08_t250 :
    ∀ P ∈ ((aliveB UB07).drop 254).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 254 2 1 (by norm_num)
    parK08_s254 parK08_s255

theorem parK08_t251 :
    ∀ P ∈ ((aliveB UB07).drop 253).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 253 3 1 (by norm_num)
    parK08_s253 parK08_t250

theorem parK08_t252 :
    ∀ P ∈ ((aliveB UB07).drop 251).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 251 5 2 (by norm_num)
    parK08_t249 parK08_t251

theorem parK08_t253 :
    ∀ P ∈ ((aliveB UB07).drop 256).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 256 2 1 (by norm_num)
    parK08_s256 parK08_s257

theorem parK08_t254 :
    ∀ P ∈ ((aliveB UB07).drop 259).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 259 2 1 (by norm_num)
    parK08_s259 parK08_s260

theorem parK08_t255 :
    ∀ P ∈ ((aliveB UB07).drop 258).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 258 3 1 (by norm_num)
    parK08_s258 parK08_t254

theorem parK08_t256 :
    ∀ P ∈ ((aliveB UB07).drop 256).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 256 5 2 (by norm_num)
    parK08_t253 parK08_t255

theorem parK08_t257 :
    ∀ P ∈ ((aliveB UB07).drop 251).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 251 10 5 (by norm_num)
    parK08_t252 parK08_t256

theorem parK08_t258 :
    ∀ P ∈ ((aliveB UB07).drop 261).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 261 2 1 (by norm_num)
    parK08_s261 parK08_s262

theorem parK08_t259 :
    ∀ P ∈ ((aliveB UB07).drop 264).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 264 2 1 (by norm_num)
    parK08_s264 parK08_s265

theorem parK08_t260 :
    ∀ P ∈ ((aliveB UB07).drop 263).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 263 3 1 (by norm_num)
    parK08_s263 parK08_t259

theorem parK08_t261 :
    ∀ P ∈ ((aliveB UB07).drop 261).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 261 5 2 (by norm_num)
    parK08_t258 parK08_t260

theorem parK08_t262 :
    ∀ P ∈ ((aliveB UB07).drop 267).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 267 2 1 (by norm_num)
    parK08_s267 parK08_s268

theorem parK08_t263 :
    ∀ P ∈ ((aliveB UB07).drop 266).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 266 3 1 (by norm_num)
    parK08_s266 parK08_t262

theorem parK08_t264 :
    ∀ P ∈ ((aliveB UB07).drop 270).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 270 2 1 (by norm_num)
    parK08_s270 parK08_s271

theorem parK08_t265 :
    ∀ P ∈ ((aliveB UB07).drop 269).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 269 3 1 (by norm_num)
    parK08_s269 parK08_t264

theorem parK08_t266 :
    ∀ P ∈ ((aliveB UB07).drop 266).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 266 6 3 (by norm_num)
    parK08_t263 parK08_t265

theorem parK08_t267 :
    ∀ P ∈ ((aliveB UB07).drop 261).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 261 11 5 (by norm_num)
    parK08_t261 parK08_t266

theorem parK08_t268 :
    ∀ P ∈ ((aliveB UB07).drop 251).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 251 21 10 (by norm_num)
    parK08_t257 parK08_t267

theorem parK08_t269 :
    ∀ P ∈ ((aliveB UB07).drop 272).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 272 2 1 (by norm_num)
    parK08_s272 parK08_s273

theorem parK08_t270 :
    ∀ P ∈ ((aliveB UB07).drop 275).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 275 2 1 (by norm_num)
    parK08_s275 parK08_s276

theorem parK08_t271 :
    ∀ P ∈ ((aliveB UB07).drop 274).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 274 3 1 (by norm_num)
    parK08_s274 parK08_t270

theorem parK08_t272 :
    ∀ P ∈ ((aliveB UB07).drop 272).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 272 5 2 (by norm_num)
    parK08_t269 parK08_t271

theorem parK08_t273 :
    ∀ P ∈ ((aliveB UB07).drop 277).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 277 2 1 (by norm_num)
    parK08_s277 parK08_s278

theorem parK08_t274 :
    ∀ P ∈ ((aliveB UB07).drop 280).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 280 2 1 (by norm_num)
    parK08_s280 parK08_s281

theorem parK08_t275 :
    ∀ P ∈ ((aliveB UB07).drop 279).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 279 3 1 (by norm_num)
    parK08_s279 parK08_t274

theorem parK08_t276 :
    ∀ P ∈ ((aliveB UB07).drop 277).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 277 5 2 (by norm_num)
    parK08_t273 parK08_t275

theorem parK08_t277 :
    ∀ P ∈ ((aliveB UB07).drop 272).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 272 10 5 (by norm_num)
    parK08_t272 parK08_t276

theorem parK08_t278 :
    ∀ P ∈ ((aliveB UB07).drop 282).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 282 2 1 (by norm_num)
    parK08_s282 parK08_s283

theorem parK08_t279 :
    ∀ P ∈ ((aliveB UB07).drop 285).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 285 2 1 (by norm_num)
    parK08_s285 parK08_s286

theorem parK08_t280 :
    ∀ P ∈ ((aliveB UB07).drop 284).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 284 3 1 (by norm_num)
    parK08_s284 parK08_t279

theorem parK08_t281 :
    ∀ P ∈ ((aliveB UB07).drop 282).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 282 5 2 (by norm_num)
    parK08_t278 parK08_t280

theorem parK08_t282 :
    ∀ P ∈ ((aliveB UB07).drop 288).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 288 2 1 (by norm_num)
    parK08_s288 parK08_s289

theorem parK08_t283 :
    ∀ P ∈ ((aliveB UB07).drop 287).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 287 3 1 (by norm_num)
    parK08_s287 parK08_t282

theorem parK08_t284 :
    ∀ P ∈ ((aliveB UB07).drop 291).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 291 2 1 (by norm_num)
    parK08_s291 parK08_s292

theorem parK08_t285 :
    ∀ P ∈ ((aliveB UB07).drop 290).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 290 3 1 (by norm_num)
    parK08_s290 parK08_t284

theorem parK08_t286 :
    ∀ P ∈ ((aliveB UB07).drop 287).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 287 6 3 (by norm_num)
    parK08_t283 parK08_t285

theorem parK08_t287 :
    ∀ P ∈ ((aliveB UB07).drop 282).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 282 11 5 (by norm_num)
    parK08_t281 parK08_t286

theorem parK08_t288 :
    ∀ P ∈ ((aliveB UB07).drop 272).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 272 21 10 (by norm_num)
    parK08_t277 parK08_t287

theorem parK08_t289 :
    ∀ P ∈ ((aliveB UB07).drop 251).take 42,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 251 42 21 (by norm_num)
    parK08_t268 parK08_t288

theorem parK08_t290 :
    ∀ P ∈ ((aliveB UB07).drop 293).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 293 2 1 (by norm_num)
    parK08_s293 parK08_s294

theorem parK08_t291 :
    ∀ P ∈ ((aliveB UB07).drop 296).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 296 2 1 (by norm_num)
    parK08_s296 parK08_s297

theorem parK08_t292 :
    ∀ P ∈ ((aliveB UB07).drop 295).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 295 3 1 (by norm_num)
    parK08_s295 parK08_t291

theorem parK08_t293 :
    ∀ P ∈ ((aliveB UB07).drop 293).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 293 5 2 (by norm_num)
    parK08_t290 parK08_t292

theorem parK08_t294 :
    ∀ P ∈ ((aliveB UB07).drop 298).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 298 2 1 (by norm_num)
    parK08_s298 parK08_s299

theorem parK08_t295 :
    ∀ P ∈ ((aliveB UB07).drop 301).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 301 2 1 (by norm_num)
    parK08_s301 parK08_s302

theorem parK08_t296 :
    ∀ P ∈ ((aliveB UB07).drop 300).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 300 3 1 (by norm_num)
    parK08_s300 parK08_t295

theorem parK08_t297 :
    ∀ P ∈ ((aliveB UB07).drop 298).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 298 5 2 (by norm_num)
    parK08_t294 parK08_t296

theorem parK08_t298 :
    ∀ P ∈ ((aliveB UB07).drop 293).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 293 10 5 (by norm_num)
    parK08_t293 parK08_t297

theorem parK08_t299 :
    ∀ P ∈ ((aliveB UB07).drop 303).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 303 2 1 (by norm_num)
    parK08_s303 parK08_s304

theorem parK08_t300 :
    ∀ P ∈ ((aliveB UB07).drop 306).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 306 2 1 (by norm_num)
    parK08_s306 parK08_s307

theorem parK08_t301 :
    ∀ P ∈ ((aliveB UB07).drop 305).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 305 3 1 (by norm_num)
    parK08_s305 parK08_t300

theorem parK08_t302 :
    ∀ P ∈ ((aliveB UB07).drop 303).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 303 5 2 (by norm_num)
    parK08_t299 parK08_t301

theorem parK08_t303 :
    ∀ P ∈ ((aliveB UB07).drop 309).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 309 2 1 (by norm_num)
    parK08_s309 parK08_s310

theorem parK08_t304 :
    ∀ P ∈ ((aliveB UB07).drop 308).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 308 3 1 (by norm_num)
    parK08_s308 parK08_t303

theorem parK08_t305 :
    ∀ P ∈ ((aliveB UB07).drop 312).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 312 2 1 (by norm_num)
    parK08_s312 parK08_s313

theorem parK08_t306 :
    ∀ P ∈ ((aliveB UB07).drop 311).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 311 3 1 (by norm_num)
    parK08_s311 parK08_t305

theorem parK08_t307 :
    ∀ P ∈ ((aliveB UB07).drop 308).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 308 6 3 (by norm_num)
    parK08_t304 parK08_t306

theorem parK08_t308 :
    ∀ P ∈ ((aliveB UB07).drop 303).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 303 11 5 (by norm_num)
    parK08_t302 parK08_t307

theorem parK08_t309 :
    ∀ P ∈ ((aliveB UB07).drop 293).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 293 21 10 (by norm_num)
    parK08_t298 parK08_t308

theorem parK08_t310 :
    ∀ P ∈ ((aliveB UB07).drop 314).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 314 2 1 (by norm_num)
    parK08_s314 parK08_s315

theorem parK08_t311 :
    ∀ P ∈ ((aliveB UB07).drop 317).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 317 2 1 (by norm_num)
    parK08_s317 parK08_s318

theorem parK08_t312 :
    ∀ P ∈ ((aliveB UB07).drop 316).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 316 3 1 (by norm_num)
    parK08_s316 parK08_t311

theorem parK08_t313 :
    ∀ P ∈ ((aliveB UB07).drop 314).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 314 5 2 (by norm_num)
    parK08_t310 parK08_t312

theorem parK08_t314 :
    ∀ P ∈ ((aliveB UB07).drop 319).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 319 2 1 (by norm_num)
    parK08_s319 parK08_s320

theorem parK08_t315 :
    ∀ P ∈ ((aliveB UB07).drop 322).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 322 2 1 (by norm_num)
    parK08_s322 parK08_s323

theorem parK08_t316 :
    ∀ P ∈ ((aliveB UB07).drop 321).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 321 3 1 (by norm_num)
    parK08_s321 parK08_t315

theorem parK08_t317 :
    ∀ P ∈ ((aliveB UB07).drop 319).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 319 5 2 (by norm_num)
    parK08_t314 parK08_t316

theorem parK08_t318 :
    ∀ P ∈ ((aliveB UB07).drop 314).take 10,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 314 10 5 (by norm_num)
    parK08_t313 parK08_t317

theorem parK08_t319 :
    ∀ P ∈ ((aliveB UB07).drop 324).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 324 2 1 (by norm_num)
    parK08_s324 parK08_s325

theorem parK08_t320 :
    ∀ P ∈ ((aliveB UB07).drop 327).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 327 2 1 (by norm_num)
    parK08_s327 parK08_s328

theorem parK08_t321 :
    ∀ P ∈ ((aliveB UB07).drop 326).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 326 3 1 (by norm_num)
    parK08_s326 parK08_t320

theorem parK08_t322 :
    ∀ P ∈ ((aliveB UB07).drop 324).take 5,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 324 5 2 (by norm_num)
    parK08_t319 parK08_t321

theorem parK08_t323 :
    ∀ P ∈ ((aliveB UB07).drop 330).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 330 2 1 (by norm_num)
    parK08_s330 parK08_s331

theorem parK08_t324 :
    ∀ P ∈ ((aliveB UB07).drop 329).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 329 3 1 (by norm_num)
    parK08_s329 parK08_t323

theorem parK08_t325 :
    ∀ P ∈ ((aliveB UB07).drop 333).take 2,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 333 2 1 (by norm_num)
    parK08_s333 parK08_s334

theorem parK08_t326 :
    ∀ P ∈ ((aliveB UB07).drop 332).take 3,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 332 3 1 (by norm_num)
    parK08_s332 parK08_t325

theorem parK08_t327 :
    ∀ P ∈ ((aliveB UB07).drop 329).take 6,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 329 6 3 (by norm_num)
    parK08_t324 parK08_t326

theorem parK08_t328 :
    ∀ P ∈ ((aliveB UB07).drop 324).take 11,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 324 11 5 (by norm_num)
    parK08_t322 parK08_t327

theorem parK08_t329 :
    ∀ P ∈ ((aliveB UB07).drop 314).take 21,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 314 21 10 (by norm_num)
    parK08_t318 parK08_t328

theorem parK08_t330 :
    ∀ P ∈ ((aliveB UB07).drop 293).take 42,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 293 42 21 (by norm_num)
    parK08_t309 parK08_t329

theorem parK08_t331 :
    ∀ P ∈ ((aliveB UB07).drop 251).take 84,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 251 84 42 (by norm_num)
    parK08_t289 parK08_t330

theorem parK08_t332 :
    ∀ P ∈ ((aliveB UB07).drop 168).take 167,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 168 167 83 (by norm_num)
    parK08_t248 parK08_t331

theorem parK08_t333 :
    ∀ P ∈ ((aliveB UB07).drop 0).take 335,
      ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_slice_split _ 0 335 168 (by norm_num)
    parK08_t166 parK08_t332

theorem parK08 :
    ∀ P ∈ aliveB UB07, ParentGood (18 / 100 : ℚ) 7 (by norm_num) UB08 P :=
  forall_of_slice _ 335 (by decide +kernel) parK08_t333

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
