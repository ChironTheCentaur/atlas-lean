/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step07_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step07_1

/-! The step to level 7: every parent of level 6 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK07_t1 :
    ∀ P ∈ ((aliveB UB06).drop 2).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 2 4 2 (by norm_num)
    parK07_s2 parK07_s4

theorem parK07_t2 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 6 2 (by norm_num)
    parK07_s0 parK07_t1

theorem parK07_t3 :
    ∀ P ∈ ((aliveB UB06).drop 8).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 8 4 2 (by norm_num)
    parK07_s8 parK07_s10

theorem parK07_t4 :
    ∀ P ∈ ((aliveB UB06).drop 6).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 6 6 2 (by norm_num)
    parK07_s6 parK07_t3

theorem parK07_t5 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 12,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 12 6 (by norm_num)
    parK07_t2 parK07_t4

theorem parK07_t6 :
    ∀ P ∈ ((aliveB UB06).drop 14).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 14 4 2 (by norm_num)
    parK07_s14 parK07_s16

theorem parK07_t7 :
    ∀ P ∈ ((aliveB UB06).drop 12).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 12 6 2 (by norm_num)
    parK07_s12 parK07_t6

theorem parK07_t8 :
    ∀ P ∈ ((aliveB UB06).drop 21).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 21 4 2 (by norm_num)
    parK07_s21 parK07_s23

theorem parK07_t9 :
    ∀ P ∈ ((aliveB UB06).drop 18).take 7,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 18 7 3 (by norm_num)
    parK07_s18 parK07_t8

theorem parK07_t10 :
    ∀ P ∈ ((aliveB UB06).drop 12).take 13,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 12 13 6 (by norm_num)
    parK07_t7 parK07_t9

theorem parK07_t11 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 25,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 25 12 (by norm_num)
    parK07_t5 parK07_t10

theorem parK07_t12 :
    ∀ P ∈ ((aliveB UB06).drop 27).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 27 4 2 (by norm_num)
    parK07_s27 parK07_s29

theorem parK07_t13 :
    ∀ P ∈ ((aliveB UB06).drop 25).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 25 6 2 (by norm_num)
    parK07_s25 parK07_t12

theorem parK07_t14 :
    ∀ P ∈ ((aliveB UB06).drop 33).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 33 4 2 (by norm_num)
    parK07_s33 parK07_s35

theorem parK07_t15 :
    ∀ P ∈ ((aliveB UB06).drop 31).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 31 6 2 (by norm_num)
    parK07_s31 parK07_t14

theorem parK07_t16 :
    ∀ P ∈ ((aliveB UB06).drop 25).take 12,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 25 12 6 (by norm_num)
    parK07_t13 parK07_t15

theorem parK07_t17 :
    ∀ P ∈ ((aliveB UB06).drop 39).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 39 4 2 (by norm_num)
    parK07_s39 parK07_s41

theorem parK07_t18 :
    ∀ P ∈ ((aliveB UB06).drop 37).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 37 6 2 (by norm_num)
    parK07_s37 parK07_t17

theorem parK07_t19 :
    ∀ P ∈ ((aliveB UB06).drop 45).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 45 4 2 (by norm_num)
    parK07_s45 parK07_s47

theorem parK07_t20 :
    ∀ P ∈ ((aliveB UB06).drop 43).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 43 6 2 (by norm_num)
    parK07_s43 parK07_t19

theorem parK07_t21 :
    ∀ P ∈ ((aliveB UB06).drop 37).take 12,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 37 12 6 (by norm_num)
    parK07_t18 parK07_t20

theorem parK07_t22 :
    ∀ P ∈ ((aliveB UB06).drop 25).take 24,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 25 24 12 (by norm_num)
    parK07_t16 parK07_t21

theorem parK07_t23 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 49,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 49 25 (by norm_num)
    parK07_t11 parK07_t22

theorem parK07_t24 :
    ∀ P ∈ ((aliveB UB06).drop 51).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 51 4 2 (by norm_num)
    parK07_s51 parK07_s53

theorem parK07_t25 :
    ∀ P ∈ ((aliveB UB06).drop 49).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 49 6 2 (by norm_num)
    parK07_s49 parK07_t24

theorem parK07_t26 :
    ∀ P ∈ ((aliveB UB06).drop 57).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 57 4 2 (by norm_num)
    parK07_s57 parK07_s59

theorem parK07_t27 :
    ∀ P ∈ ((aliveB UB06).drop 55).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 55 6 2 (by norm_num)
    parK07_s55 parK07_t26

theorem parK07_t28 :
    ∀ P ∈ ((aliveB UB06).drop 49).take 12,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 49 12 6 (by norm_num)
    parK07_t25 parK07_t27

theorem parK07_t29 :
    ∀ P ∈ ((aliveB UB06).drop 63).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 63 4 2 (by norm_num)
    parK07_s63 parK07_s65

theorem parK07_t30 :
    ∀ P ∈ ((aliveB UB06).drop 61).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 61 6 2 (by norm_num)
    parK07_s61 parK07_t29

theorem parK07_t31 :
    ∀ P ∈ ((aliveB UB06).drop 69).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 69 3 2 (by norm_num)
    parK07_s69 parK07_s71

theorem parK07_t32 :
    ∀ P ∈ ((aliveB UB06).drop 67).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 67 5 2 (by norm_num)
    parK07_s67 parK07_t31

theorem parK07_t33 :
    ∀ P ∈ ((aliveB UB06).drop 61).take 11,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 61 11 6 (by norm_num)
    parK07_t30 parK07_t32

theorem parK07_t34 :
    ∀ P ∈ ((aliveB UB06).drop 49).take 23,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 49 23 12 (by norm_num)
    parK07_t28 parK07_t33

theorem parK07_t35 :
    ∀ P ∈ ((aliveB UB06).drop 73).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 73 4 2 (by norm_num)
    parK07_s73 parK07_s75

theorem parK07_t36 :
    ∀ P ∈ ((aliveB UB06).drop 72).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 72 5 1 (by norm_num)
    parK07_s72 parK07_t35

theorem parK07_t37 :
    ∀ P ∈ ((aliveB UB06).drop 79).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 79 3 2 (by norm_num)
    parK07_s79 parK07_s81

theorem parK07_t38 :
    ∀ P ∈ ((aliveB UB06).drop 77).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 77 5 2 (by norm_num)
    parK07_s77 parK07_t37

theorem parK07_t39 :
    ∀ P ∈ ((aliveB UB06).drop 72).take 10,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 72 10 5 (by norm_num)
    parK07_t36 parK07_t38

theorem parK07_t40 :
    ∀ P ∈ ((aliveB UB06).drop 83).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 83 4 2 (by norm_num)
    parK07_s83 parK07_s85

theorem parK07_t41 :
    ∀ P ∈ ((aliveB UB06).drop 82).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 82 5 1 (by norm_num)
    parK07_s82 parK07_t40

theorem parK07_t42 :
    ∀ P ∈ ((aliveB UB06).drop 87).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 87 4 2 (by norm_num)
    parK07_s87 parK07_s89

theorem parK07_t43 :
    ∀ P ∈ ((aliveB UB06).drop 91).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 91 4 2 (by norm_num)
    parK07_s91 parK07_s93

theorem parK07_t44 :
    ∀ P ∈ ((aliveB UB06).drop 87).take 8,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 87 8 4 (by norm_num)
    parK07_t42 parK07_t43

theorem parK07_t45 :
    ∀ P ∈ ((aliveB UB06).drop 82).take 13,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 82 13 5 (by norm_num)
    parK07_t41 parK07_t44

theorem parK07_t46 :
    ∀ P ∈ ((aliveB UB06).drop 72).take 23,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 72 23 10 (by norm_num)
    parK07_t39 parK07_t45

theorem parK07_t47 :
    ∀ P ∈ ((aliveB UB06).drop 49).take 46,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 49 46 23 (by norm_num)
    parK07_t34 parK07_t46

theorem parK07_t48 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 95,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 95 49 (by norm_num)
    parK07_t23 parK07_t47

theorem parK07_t49 :
    ∀ P ∈ ((aliveB UB06).drop 97).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 97 4 2 (by norm_num)
    parK07_s97 parK07_s99

theorem parK07_t50 :
    ∀ P ∈ ((aliveB UB06).drop 95).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 95 6 2 (by norm_num)
    parK07_s95 parK07_t49

theorem parK07_t51 :
    ∀ P ∈ ((aliveB UB06).drop 102).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 102 3 1 (by norm_num)
    parK07_s102 parK07_s103

theorem parK07_t52 :
    ∀ P ∈ ((aliveB UB06).drop 101).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 101 4 1 (by norm_num)
    parK07_s101 parK07_t51

theorem parK07_t53 :
    ∀ P ∈ ((aliveB UB06).drop 95).take 10,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 95 10 6 (by norm_num)
    parK07_t50 parK07_t52

theorem parK07_t54 :
    ∀ P ∈ ((aliveB UB06).drop 107).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 107 3 2 (by norm_num)
    parK07_s107 parK07_s109

theorem parK07_t55 :
    ∀ P ∈ ((aliveB UB06).drop 105).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 105 5 2 (by norm_num)
    parK07_s105 parK07_t54

theorem parK07_t56 :
    ∀ P ∈ ((aliveB UB06).drop 112).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 112 4 2 (by norm_num)
    parK07_s112 parK07_s114

theorem parK07_t57 :
    ∀ P ∈ ((aliveB UB06).drop 110).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 110 6 2 (by norm_num)
    parK07_s110 parK07_t56

theorem parK07_t58 :
    ∀ P ∈ ((aliveB UB06).drop 105).take 11,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 105 11 5 (by norm_num)
    parK07_t55 parK07_t57

theorem parK07_t59 :
    ∀ P ∈ ((aliveB UB06).drop 95).take 21,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 95 21 10 (by norm_num)
    parK07_t53 parK07_t58

theorem parK07_t60 :
    ∀ P ∈ ((aliveB UB06).drop 118).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 118 4 2 (by norm_num)
    parK07_s118 parK07_s120

theorem parK07_t61 :
    ∀ P ∈ ((aliveB UB06).drop 116).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 116 6 2 (by norm_num)
    parK07_s116 parK07_t60

theorem parK07_t62 :
    ∀ P ∈ ((aliveB UB06).drop 124).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 124 3 2 (by norm_num)
    parK07_s124 parK07_s126

theorem parK07_t63 :
    ∀ P ∈ ((aliveB UB06).drop 122).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 122 5 2 (by norm_num)
    parK07_s122 parK07_t62

theorem parK07_t64 :
    ∀ P ∈ ((aliveB UB06).drop 116).take 11,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 116 11 6 (by norm_num)
    parK07_t61 parK07_t63

theorem parK07_t65 :
    ∀ P ∈ ((aliveB UB06).drop 128).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 128 4 2 (by norm_num)
    parK07_s128 parK07_s130

theorem parK07_t66 :
    ∀ P ∈ ((aliveB UB06).drop 127).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 127 5 1 (by norm_num)
    parK07_s127 parK07_t65

theorem parK07_t67 :
    ∀ P ∈ ((aliveB UB06).drop 132).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 132 3 1 (by norm_num)
    parK07_s132 parK07_s133

theorem parK07_t68 :
    ∀ P ∈ ((aliveB UB06).drop 135).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 135 4 2 (by norm_num)
    parK07_s135 parK07_s137

theorem parK07_t69 :
    ∀ P ∈ ((aliveB UB06).drop 132).take 7,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 132 7 3 (by norm_num)
    parK07_t67 parK07_t68

theorem parK07_t70 :
    ∀ P ∈ ((aliveB UB06).drop 127).take 12,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 127 12 5 (by norm_num)
    parK07_t66 parK07_t69

theorem parK07_t71 :
    ∀ P ∈ ((aliveB UB06).drop 116).take 23,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 116 23 11 (by norm_num)
    parK07_t64 parK07_t70

theorem parK07_t72 :
    ∀ P ∈ ((aliveB UB06).drop 95).take 44,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 95 44 21 (by norm_num)
    parK07_t59 parK07_t71

theorem parK07_t73 :
    ∀ P ∈ ((aliveB UB06).drop 141).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 141 3 1 (by norm_num)
    parK07_s141 parK07_s142

theorem parK07_t74 :
    ∀ P ∈ ((aliveB UB06).drop 139).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 139 5 2 (by norm_num)
    parK07_s139 parK07_t73

theorem parK07_t75 :
    ∀ P ∈ ((aliveB UB06).drop 146).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 146 4 2 (by norm_num)
    parK07_s146 parK07_s148

theorem parK07_t76 :
    ∀ P ∈ ((aliveB UB06).drop 144).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 144 6 2 (by norm_num)
    parK07_s144 parK07_t75

theorem parK07_t77 :
    ∀ P ∈ ((aliveB UB06).drop 139).take 11,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 139 11 5 (by norm_num)
    parK07_t74 parK07_t76

theorem parK07_t78 :
    ∀ P ∈ ((aliveB UB06).drop 152).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 152 4 2 (by norm_num)
    parK07_s152 parK07_s154

theorem parK07_t79 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 6 2 (by norm_num)
    parK07_s150 parK07_t78

theorem parK07_t80 :
    ∀ P ∈ ((aliveB UB06).drop 157).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 157 4 2 (by norm_num)
    parK07_s157 parK07_s159

theorem parK07_t81 :
    ∀ P ∈ ((aliveB UB06).drop 156).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 156 5 1 (by norm_num)
    parK07_s156 parK07_t80

theorem parK07_t82 :
    ∀ P ∈ ((aliveB UB06).drop 150).take 11,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 150 11 6 (by norm_num)
    parK07_t79 parK07_t81

theorem parK07_t83 :
    ∀ P ∈ ((aliveB UB06).drop 139).take 22,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 139 22 11 (by norm_num)
    parK07_t77 parK07_t82

theorem parK07_t84 :
    ∀ P ∈ ((aliveB UB06).drop 163).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 163 3 2 (by norm_num)
    parK07_s163 parK07_s165

theorem parK07_t85 :
    ∀ P ∈ ((aliveB UB06).drop 161).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 161 5 2 (by norm_num)
    parK07_s161 parK07_t84

theorem parK07_t86 :
    ∀ P ∈ ((aliveB UB06).drop 167).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 167 3 1 (by norm_num)
    parK07_s167 parK07_s168

theorem parK07_t87 :
    ∀ P ∈ ((aliveB UB06).drop 166).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 166 4 1 (by norm_num)
    parK07_s166 parK07_t86

theorem parK07_t88 :
    ∀ P ∈ ((aliveB UB06).drop 161).take 9,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 161 9 5 (by norm_num)
    parK07_t85 parK07_t87

theorem parK07_t89 :
    ∀ P ∈ ((aliveB UB06).drop 172).take 4,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 172 4 2 (by norm_num)
    parK07_s172 parK07_s174

theorem parK07_t90 :
    ∀ P ∈ ((aliveB UB06).drop 170).take 6,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 170 6 2 (by norm_num)
    parK07_s170 parK07_t89

theorem parK07_t91 :
    ∀ P ∈ ((aliveB UB06).drop 176).take 3,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 176 3 2 (by norm_num)
    parK07_s176 parK07_s178

theorem parK07_t92 :
    ∀ P ∈ ((aliveB UB06).drop 179).take 2,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 179 2 1 (by norm_num)
    parK07_s179 parK07_s180

theorem parK07_t93 :
    ∀ P ∈ ((aliveB UB06).drop 176).take 5,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 176 5 3 (by norm_num)
    parK07_t91 parK07_t92

theorem parK07_t94 :
    ∀ P ∈ ((aliveB UB06).drop 170).take 11,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 170 11 6 (by norm_num)
    parK07_t90 parK07_t93

theorem parK07_t95 :
    ∀ P ∈ ((aliveB UB06).drop 161).take 20,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 161 20 9 (by norm_num)
    parK07_t88 parK07_t94

theorem parK07_t96 :
    ∀ P ∈ ((aliveB UB06).drop 139).take 42,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 139 42 22 (by norm_num)
    parK07_t83 parK07_t95

theorem parK07_t97 :
    ∀ P ∈ ((aliveB UB06).drop 95).take 86,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 95 86 44 (by norm_num)
    parK07_t72 parK07_t96

theorem parK07_t98 :
    ∀ P ∈ ((aliveB UB06).drop 0).take 181,
      ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_slice_split _ 0 181 95 (by norm_num)
    parK07_t48 parK07_t97

theorem parK07 :
    ∀ P ∈ aliveB UB06, ParentGood (18 / 100 : ℚ) 6 (by norm_num) UB07 P :=
  forall_of_slice _ 181 (by decide +kernel) parK07_t98

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
