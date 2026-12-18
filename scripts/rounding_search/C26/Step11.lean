/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_9
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_10
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_11
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_12
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_13
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_14
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_15
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_16
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_17
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_18
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_19
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_20
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_21
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_22
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_23
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_24
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_25
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_26
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_27
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_28
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_29
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_30
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_31
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_32
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_33
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_34
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_35
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_36
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_37
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_38
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_39
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_40
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_41
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_42
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_43
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_44
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_45
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_46
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_47
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Step11_48

/-! The step to level 11: every parent of level 10 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK11_t1 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 2 1 (by norm_num)
    parK11_s0 parK11_s1

theorem parK11_t2 :
    ∀ P ∈ ((aliveB UB10).drop 3).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 3 2 1 (by norm_num)
    parK11_s3 parK11_s4

theorem parK11_t3 :
    ∀ P ∈ ((aliveB UB10).drop 2).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 2 3 1 (by norm_num)
    parK11_s2 parK11_t2

theorem parK11_t4 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 5 2 (by norm_num)
    parK11_t1 parK11_t3

theorem parK11_t5 :
    ∀ P ∈ ((aliveB UB10).drop 5).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 5 2 1 (by norm_num)
    parK11_s5 parK11_s6

theorem parK11_t6 :
    ∀ P ∈ ((aliveB UB10).drop 8).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 8 2 1 (by norm_num)
    parK11_s8 parK11_s9

theorem parK11_t7 :
    ∀ P ∈ ((aliveB UB10).drop 7).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 7 3 1 (by norm_num)
    parK11_s7 parK11_t6

theorem parK11_t8 :
    ∀ P ∈ ((aliveB UB10).drop 5).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 5 5 2 (by norm_num)
    parK11_t5 parK11_t7

theorem parK11_t9 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 10 5 (by norm_num)
    parK11_t4 parK11_t8

theorem parK11_t10 :
    ∀ P ∈ ((aliveB UB10).drop 10).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 10 2 1 (by norm_num)
    parK11_s10 parK11_s11

theorem parK11_t11 :
    ∀ P ∈ ((aliveB UB10).drop 13).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 13 2 1 (by norm_num)
    parK11_s13 parK11_s14

theorem parK11_t12 :
    ∀ P ∈ ((aliveB UB10).drop 12).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 12 3 1 (by norm_num)
    parK11_s12 parK11_t11

theorem parK11_t13 :
    ∀ P ∈ ((aliveB UB10).drop 10).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 10 5 2 (by norm_num)
    parK11_t10 parK11_t12

theorem parK11_t14 :
    ∀ P ∈ ((aliveB UB10).drop 15).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 15 2 1 (by norm_num)
    parK11_s15 parK11_s16

theorem parK11_t15 :
    ∀ P ∈ ((aliveB UB10).drop 18).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 18 2 1 (by norm_num)
    parK11_s18 parK11_s19

theorem parK11_t16 :
    ∀ P ∈ ((aliveB UB10).drop 17).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 17 3 1 (by norm_num)
    parK11_s17 parK11_t15

theorem parK11_t17 :
    ∀ P ∈ ((aliveB UB10).drop 15).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 15 5 2 (by norm_num)
    parK11_t14 parK11_t16

theorem parK11_t18 :
    ∀ P ∈ ((aliveB UB10).drop 10).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 10 10 5 (by norm_num)
    parK11_t13 parK11_t17

theorem parK11_t19 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 20 10 (by norm_num)
    parK11_t9 parK11_t18

theorem parK11_t20 :
    ∀ P ∈ ((aliveB UB10).drop 20).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 20 2 1 (by norm_num)
    parK11_s20 parK11_s21

theorem parK11_t21 :
    ∀ P ∈ ((aliveB UB10).drop 23).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 23 2 1 (by norm_num)
    parK11_s23 parK11_s24

theorem parK11_t22 :
    ∀ P ∈ ((aliveB UB10).drop 22).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 22 3 1 (by norm_num)
    parK11_s22 parK11_t21

theorem parK11_t23 :
    ∀ P ∈ ((aliveB UB10).drop 20).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 20 5 2 (by norm_num)
    parK11_t20 parK11_t22

theorem parK11_t24 :
    ∀ P ∈ ((aliveB UB10).drop 25).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 25 2 1 (by norm_num)
    parK11_s25 parK11_s26

theorem parK11_t25 :
    ∀ P ∈ ((aliveB UB10).drop 28).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 28 2 1 (by norm_num)
    parK11_s28 parK11_s29

theorem parK11_t26 :
    ∀ P ∈ ((aliveB UB10).drop 27).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 27 3 1 (by norm_num)
    parK11_s27 parK11_t25

theorem parK11_t27 :
    ∀ P ∈ ((aliveB UB10).drop 25).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 25 5 2 (by norm_num)
    parK11_t24 parK11_t26

theorem parK11_t28 :
    ∀ P ∈ ((aliveB UB10).drop 20).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 20 10 5 (by norm_num)
    parK11_t23 parK11_t27

theorem parK11_t29 :
    ∀ P ∈ ((aliveB UB10).drop 30).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 30 2 1 (by norm_num)
    parK11_s30 parK11_s31

theorem parK11_t30 :
    ∀ P ∈ ((aliveB UB10).drop 33).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 33 2 1 (by norm_num)
    parK11_s33 parK11_s34

theorem parK11_t31 :
    ∀ P ∈ ((aliveB UB10).drop 32).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 32 3 1 (by norm_num)
    parK11_s32 parK11_t30

theorem parK11_t32 :
    ∀ P ∈ ((aliveB UB10).drop 30).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 30 5 2 (by norm_num)
    parK11_t29 parK11_t31

theorem parK11_t33 :
    ∀ P ∈ ((aliveB UB10).drop 35).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 35 2 1 (by norm_num)
    parK11_s35 parK11_s36

theorem parK11_t34 :
    ∀ P ∈ ((aliveB UB10).drop 38).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 38 2 1 (by norm_num)
    parK11_s38 parK11_s39

theorem parK11_t35 :
    ∀ P ∈ ((aliveB UB10).drop 37).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 37 3 1 (by norm_num)
    parK11_s37 parK11_t34

theorem parK11_t36 :
    ∀ P ∈ ((aliveB UB10).drop 35).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 35 5 2 (by norm_num)
    parK11_t33 parK11_t35

theorem parK11_t37 :
    ∀ P ∈ ((aliveB UB10).drop 30).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 30 10 5 (by norm_num)
    parK11_t32 parK11_t36

theorem parK11_t38 :
    ∀ P ∈ ((aliveB UB10).drop 20).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 20 20 10 (by norm_num)
    parK11_t28 parK11_t37

theorem parK11_t39 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 40 20 (by norm_num)
    parK11_t19 parK11_t38

theorem parK11_t40 :
    ∀ P ∈ ((aliveB UB10).drop 40).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 40 2 1 (by norm_num)
    parK11_s40 parK11_s41

theorem parK11_t41 :
    ∀ P ∈ ((aliveB UB10).drop 43).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 43 2 1 (by norm_num)
    parK11_s43 parK11_s44

theorem parK11_t42 :
    ∀ P ∈ ((aliveB UB10).drop 42).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 42 3 1 (by norm_num)
    parK11_s42 parK11_t41

theorem parK11_t43 :
    ∀ P ∈ ((aliveB UB10).drop 40).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 40 5 2 (by norm_num)
    parK11_t40 parK11_t42

theorem parK11_t44 :
    ∀ P ∈ ((aliveB UB10).drop 45).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 45 2 1 (by norm_num)
    parK11_s45 parK11_s46

theorem parK11_t45 :
    ∀ P ∈ ((aliveB UB10).drop 48).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 48 2 1 (by norm_num)
    parK11_s48 parK11_s49

theorem parK11_t46 :
    ∀ P ∈ ((aliveB UB10).drop 47).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 47 3 1 (by norm_num)
    parK11_s47 parK11_t45

theorem parK11_t47 :
    ∀ P ∈ ((aliveB UB10).drop 45).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 45 5 2 (by norm_num)
    parK11_t44 parK11_t46

theorem parK11_t48 :
    ∀ P ∈ ((aliveB UB10).drop 40).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 40 10 5 (by norm_num)
    parK11_t43 parK11_t47

theorem parK11_t49 :
    ∀ P ∈ ((aliveB UB10).drop 50).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 50 2 1 (by norm_num)
    parK11_s50 parK11_s51

theorem parK11_t50 :
    ∀ P ∈ ((aliveB UB10).drop 53).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 53 2 1 (by norm_num)
    parK11_s53 parK11_s54

theorem parK11_t51 :
    ∀ P ∈ ((aliveB UB10).drop 52).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 52 3 1 (by norm_num)
    parK11_s52 parK11_t50

theorem parK11_t52 :
    ∀ P ∈ ((aliveB UB10).drop 50).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 50 5 2 (by norm_num)
    parK11_t49 parK11_t51

theorem parK11_t53 :
    ∀ P ∈ ((aliveB UB10).drop 55).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 55 2 1 (by norm_num)
    parK11_s55 parK11_s56

theorem parK11_t54 :
    ∀ P ∈ ((aliveB UB10).drop 58).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 58 2 1 (by norm_num)
    parK11_s58 parK11_s59

theorem parK11_t55 :
    ∀ P ∈ ((aliveB UB10).drop 57).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 57 3 1 (by norm_num)
    parK11_s57 parK11_t54

theorem parK11_t56 :
    ∀ P ∈ ((aliveB UB10).drop 55).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 55 5 2 (by norm_num)
    parK11_t53 parK11_t55

theorem parK11_t57 :
    ∀ P ∈ ((aliveB UB10).drop 50).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 50 10 5 (by norm_num)
    parK11_t52 parK11_t56

theorem parK11_t58 :
    ∀ P ∈ ((aliveB UB10).drop 40).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 40 20 10 (by norm_num)
    parK11_t48 parK11_t57

theorem parK11_t59 :
    ∀ P ∈ ((aliveB UB10).drop 60).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 60 2 1 (by norm_num)
    parK11_s60 parK11_s61

theorem parK11_t60 :
    ∀ P ∈ ((aliveB UB10).drop 63).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 63 2 1 (by norm_num)
    parK11_s63 parK11_s64

theorem parK11_t61 :
    ∀ P ∈ ((aliveB UB10).drop 62).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 62 3 1 (by norm_num)
    parK11_s62 parK11_t60

theorem parK11_t62 :
    ∀ P ∈ ((aliveB UB10).drop 60).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 60 5 2 (by norm_num)
    parK11_t59 parK11_t61

theorem parK11_t63 :
    ∀ P ∈ ((aliveB UB10).drop 65).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 65 2 1 (by norm_num)
    parK11_s65 parK11_s66

theorem parK11_t64 :
    ∀ P ∈ ((aliveB UB10).drop 68).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 68 2 1 (by norm_num)
    parK11_s68 parK11_s69

theorem parK11_t65 :
    ∀ P ∈ ((aliveB UB10).drop 67).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 67 3 1 (by norm_num)
    parK11_s67 parK11_t64

theorem parK11_t66 :
    ∀ P ∈ ((aliveB UB10).drop 65).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 65 5 2 (by norm_num)
    parK11_t63 parK11_t65

theorem parK11_t67 :
    ∀ P ∈ ((aliveB UB10).drop 60).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 60 10 5 (by norm_num)
    parK11_t62 parK11_t66

theorem parK11_t68 :
    ∀ P ∈ ((aliveB UB10).drop 70).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 70 2 1 (by norm_num)
    parK11_s70 parK11_s71

theorem parK11_t69 :
    ∀ P ∈ ((aliveB UB10).drop 73).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 73 2 1 (by norm_num)
    parK11_s73 parK11_s74

theorem parK11_t70 :
    ∀ P ∈ ((aliveB UB10).drop 72).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 72 3 1 (by norm_num)
    parK11_s72 parK11_t69

theorem parK11_t71 :
    ∀ P ∈ ((aliveB UB10).drop 70).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 70 5 2 (by norm_num)
    parK11_t68 parK11_t70

theorem parK11_t72 :
    ∀ P ∈ ((aliveB UB10).drop 75).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 75 2 1 (by norm_num)
    parK11_s75 parK11_s76

theorem parK11_t73 :
    ∀ P ∈ ((aliveB UB10).drop 78).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 78 2 1 (by norm_num)
    parK11_s78 parK11_s79

theorem parK11_t74 :
    ∀ P ∈ ((aliveB UB10).drop 77).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 77 3 1 (by norm_num)
    parK11_s77 parK11_t73

theorem parK11_t75 :
    ∀ P ∈ ((aliveB UB10).drop 75).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 75 5 2 (by norm_num)
    parK11_t72 parK11_t74

theorem parK11_t76 :
    ∀ P ∈ ((aliveB UB10).drop 70).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 70 10 5 (by norm_num)
    parK11_t71 parK11_t75

theorem parK11_t77 :
    ∀ P ∈ ((aliveB UB10).drop 60).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 60 20 10 (by norm_num)
    parK11_t67 parK11_t76

theorem parK11_t78 :
    ∀ P ∈ ((aliveB UB10).drop 40).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 40 40 20 (by norm_num)
    parK11_t58 parK11_t77

theorem parK11_t79 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 80 40 (by norm_num)
    parK11_t39 parK11_t78

theorem parK11_t80 :
    ∀ P ∈ ((aliveB UB10).drop 80).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 80 2 1 (by norm_num)
    parK11_s80 parK11_s81

theorem parK11_t81 :
    ∀ P ∈ ((aliveB UB10).drop 83).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 83 2 1 (by norm_num)
    parK11_s83 parK11_s84

theorem parK11_t82 :
    ∀ P ∈ ((aliveB UB10).drop 82).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 82 3 1 (by norm_num)
    parK11_s82 parK11_t81

theorem parK11_t83 :
    ∀ P ∈ ((aliveB UB10).drop 80).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 80 5 2 (by norm_num)
    parK11_t80 parK11_t82

theorem parK11_t84 :
    ∀ P ∈ ((aliveB UB10).drop 85).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 85 2 1 (by norm_num)
    parK11_s85 parK11_s86

theorem parK11_t85 :
    ∀ P ∈ ((aliveB UB10).drop 88).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 88 2 1 (by norm_num)
    parK11_s88 parK11_s89

theorem parK11_t86 :
    ∀ P ∈ ((aliveB UB10).drop 87).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 87 3 1 (by norm_num)
    parK11_s87 parK11_t85

theorem parK11_t87 :
    ∀ P ∈ ((aliveB UB10).drop 85).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 85 5 2 (by norm_num)
    parK11_t84 parK11_t86

theorem parK11_t88 :
    ∀ P ∈ ((aliveB UB10).drop 80).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 80 10 5 (by norm_num)
    parK11_t83 parK11_t87

theorem parK11_t89 :
    ∀ P ∈ ((aliveB UB10).drop 90).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 90 2 1 (by norm_num)
    parK11_s90 parK11_s91

theorem parK11_t90 :
    ∀ P ∈ ((aliveB UB10).drop 93).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 93 2 1 (by norm_num)
    parK11_s93 parK11_s94

theorem parK11_t91 :
    ∀ P ∈ ((aliveB UB10).drop 92).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 92 3 1 (by norm_num)
    parK11_s92 parK11_t90

theorem parK11_t92 :
    ∀ P ∈ ((aliveB UB10).drop 90).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 90 5 2 (by norm_num)
    parK11_t89 parK11_t91

theorem parK11_t93 :
    ∀ P ∈ ((aliveB UB10).drop 95).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 95 2 1 (by norm_num)
    parK11_s95 parK11_s96

theorem parK11_t94 :
    ∀ P ∈ ((aliveB UB10).drop 98).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 98 2 1 (by norm_num)
    parK11_s98 parK11_s99

theorem parK11_t95 :
    ∀ P ∈ ((aliveB UB10).drop 97).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 97 3 1 (by norm_num)
    parK11_s97 parK11_t94

theorem parK11_t96 :
    ∀ P ∈ ((aliveB UB10).drop 95).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 95 5 2 (by norm_num)
    parK11_t93 parK11_t95

theorem parK11_t97 :
    ∀ P ∈ ((aliveB UB10).drop 90).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 90 10 5 (by norm_num)
    parK11_t92 parK11_t96

theorem parK11_t98 :
    ∀ P ∈ ((aliveB UB10).drop 80).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 80 20 10 (by norm_num)
    parK11_t88 parK11_t97

theorem parK11_t99 :
    ∀ P ∈ ((aliveB UB10).drop 100).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 100 2 1 (by norm_num)
    parK11_s100 parK11_s101

theorem parK11_t100 :
    ∀ P ∈ ((aliveB UB10).drop 103).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 103 2 1 (by norm_num)
    parK11_s103 parK11_s104

theorem parK11_t101 :
    ∀ P ∈ ((aliveB UB10).drop 102).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 102 3 1 (by norm_num)
    parK11_s102 parK11_t100

theorem parK11_t102 :
    ∀ P ∈ ((aliveB UB10).drop 100).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 100 5 2 (by norm_num)
    parK11_t99 parK11_t101

theorem parK11_t103 :
    ∀ P ∈ ((aliveB UB10).drop 105).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 105 2 1 (by norm_num)
    parK11_s105 parK11_s106

theorem parK11_t104 :
    ∀ P ∈ ((aliveB UB10).drop 108).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 108 2 1 (by norm_num)
    parK11_s108 parK11_s109

theorem parK11_t105 :
    ∀ P ∈ ((aliveB UB10).drop 107).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 107 3 1 (by norm_num)
    parK11_s107 parK11_t104

theorem parK11_t106 :
    ∀ P ∈ ((aliveB UB10).drop 105).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 105 5 2 (by norm_num)
    parK11_t103 parK11_t105

theorem parK11_t107 :
    ∀ P ∈ ((aliveB UB10).drop 100).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 100 10 5 (by norm_num)
    parK11_t102 parK11_t106

theorem parK11_t108 :
    ∀ P ∈ ((aliveB UB10).drop 110).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 110 2 1 (by norm_num)
    parK11_s110 parK11_s111

theorem parK11_t109 :
    ∀ P ∈ ((aliveB UB10).drop 113).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 113 2 1 (by norm_num)
    parK11_s113 parK11_s114

theorem parK11_t110 :
    ∀ P ∈ ((aliveB UB10).drop 112).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 112 3 1 (by norm_num)
    parK11_s112 parK11_t109

theorem parK11_t111 :
    ∀ P ∈ ((aliveB UB10).drop 110).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 110 5 2 (by norm_num)
    parK11_t108 parK11_t110

theorem parK11_t112 :
    ∀ P ∈ ((aliveB UB10).drop 115).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 115 2 1 (by norm_num)
    parK11_s115 parK11_s116

theorem parK11_t113 :
    ∀ P ∈ ((aliveB UB10).drop 118).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 118 2 1 (by norm_num)
    parK11_s118 parK11_s119

theorem parK11_t114 :
    ∀ P ∈ ((aliveB UB10).drop 117).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 117 3 1 (by norm_num)
    parK11_s117 parK11_t113

theorem parK11_t115 :
    ∀ P ∈ ((aliveB UB10).drop 115).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 115 5 2 (by norm_num)
    parK11_t112 parK11_t114

theorem parK11_t116 :
    ∀ P ∈ ((aliveB UB10).drop 110).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 110 10 5 (by norm_num)
    parK11_t111 parK11_t115

theorem parK11_t117 :
    ∀ P ∈ ((aliveB UB10).drop 100).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 100 20 10 (by norm_num)
    parK11_t107 parK11_t116

theorem parK11_t118 :
    ∀ P ∈ ((aliveB UB10).drop 80).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 80 40 20 (by norm_num)
    parK11_t98 parK11_t117

theorem parK11_t119 :
    ∀ P ∈ ((aliveB UB10).drop 120).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 120 2 1 (by norm_num)
    parK11_s120 parK11_s121

theorem parK11_t120 :
    ∀ P ∈ ((aliveB UB10).drop 123).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 123 2 1 (by norm_num)
    parK11_s123 parK11_s124

theorem parK11_t121 :
    ∀ P ∈ ((aliveB UB10).drop 122).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 122 3 1 (by norm_num)
    parK11_s122 parK11_t120

theorem parK11_t122 :
    ∀ P ∈ ((aliveB UB10).drop 120).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 120 5 2 (by norm_num)
    parK11_t119 parK11_t121

theorem parK11_t123 :
    ∀ P ∈ ((aliveB UB10).drop 125).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 125 2 1 (by norm_num)
    parK11_s125 parK11_s126

theorem parK11_t124 :
    ∀ P ∈ ((aliveB UB10).drop 128).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 128 2 1 (by norm_num)
    parK11_s128 parK11_s129

theorem parK11_t125 :
    ∀ P ∈ ((aliveB UB10).drop 127).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 127 3 1 (by norm_num)
    parK11_s127 parK11_t124

theorem parK11_t126 :
    ∀ P ∈ ((aliveB UB10).drop 125).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 125 5 2 (by norm_num)
    parK11_t123 parK11_t125

theorem parK11_t127 :
    ∀ P ∈ ((aliveB UB10).drop 120).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 120 10 5 (by norm_num)
    parK11_t122 parK11_t126

theorem parK11_t128 :
    ∀ P ∈ ((aliveB UB10).drop 130).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 130 2 1 (by norm_num)
    parK11_s130 parK11_s131

theorem parK11_t129 :
    ∀ P ∈ ((aliveB UB10).drop 133).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 133 2 1 (by norm_num)
    parK11_s133 parK11_s134

theorem parK11_t130 :
    ∀ P ∈ ((aliveB UB10).drop 132).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 132 3 1 (by norm_num)
    parK11_s132 parK11_t129

theorem parK11_t131 :
    ∀ P ∈ ((aliveB UB10).drop 130).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 130 5 2 (by norm_num)
    parK11_t128 parK11_t130

theorem parK11_t132 :
    ∀ P ∈ ((aliveB UB10).drop 135).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 135 2 1 (by norm_num)
    parK11_s135 parK11_s136

theorem parK11_t133 :
    ∀ P ∈ ((aliveB UB10).drop 138).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 138 2 1 (by norm_num)
    parK11_s138 parK11_s139

theorem parK11_t134 :
    ∀ P ∈ ((aliveB UB10).drop 137).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 137 3 1 (by norm_num)
    parK11_s137 parK11_t133

theorem parK11_t135 :
    ∀ P ∈ ((aliveB UB10).drop 135).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 135 5 2 (by norm_num)
    parK11_t132 parK11_t134

theorem parK11_t136 :
    ∀ P ∈ ((aliveB UB10).drop 130).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 130 10 5 (by norm_num)
    parK11_t131 parK11_t135

theorem parK11_t137 :
    ∀ P ∈ ((aliveB UB10).drop 120).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 120 20 10 (by norm_num)
    parK11_t127 parK11_t136

theorem parK11_t138 :
    ∀ P ∈ ((aliveB UB10).drop 140).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 140 2 1 (by norm_num)
    parK11_s140 parK11_s141

theorem parK11_t139 :
    ∀ P ∈ ((aliveB UB10).drop 143).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 143 2 1 (by norm_num)
    parK11_s143 parK11_s144

theorem parK11_t140 :
    ∀ P ∈ ((aliveB UB10).drop 142).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 142 3 1 (by norm_num)
    parK11_s142 parK11_t139

theorem parK11_t141 :
    ∀ P ∈ ((aliveB UB10).drop 140).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 140 5 2 (by norm_num)
    parK11_t138 parK11_t140

theorem parK11_t142 :
    ∀ P ∈ ((aliveB UB10).drop 145).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 145 2 1 (by norm_num)
    parK11_s145 parK11_s146

theorem parK11_t143 :
    ∀ P ∈ ((aliveB UB10).drop 148).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 148 2 1 (by norm_num)
    parK11_s148 parK11_s149

theorem parK11_t144 :
    ∀ P ∈ ((aliveB UB10).drop 147).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 147 3 1 (by norm_num)
    parK11_s147 parK11_t143

theorem parK11_t145 :
    ∀ P ∈ ((aliveB UB10).drop 145).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 145 5 2 (by norm_num)
    parK11_t142 parK11_t144

theorem parK11_t146 :
    ∀ P ∈ ((aliveB UB10).drop 140).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 140 10 5 (by norm_num)
    parK11_t141 parK11_t145

theorem parK11_t147 :
    ∀ P ∈ ((aliveB UB10).drop 150).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 150 2 1 (by norm_num)
    parK11_s150 parK11_s151

theorem parK11_t148 :
    ∀ P ∈ ((aliveB UB10).drop 153).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 153 2 1 (by norm_num)
    parK11_s153 parK11_s154

theorem parK11_t149 :
    ∀ P ∈ ((aliveB UB10).drop 152).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 152 3 1 (by norm_num)
    parK11_s152 parK11_t148

theorem parK11_t150 :
    ∀ P ∈ ((aliveB UB10).drop 150).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 150 5 2 (by norm_num)
    parK11_t147 parK11_t149

theorem parK11_t151 :
    ∀ P ∈ ((aliveB UB10).drop 155).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 155 2 1 (by norm_num)
    parK11_s155 parK11_s156

theorem parK11_t152 :
    ∀ P ∈ ((aliveB UB10).drop 158).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 158 2 1 (by norm_num)
    parK11_s158 parK11_s159

theorem parK11_t153 :
    ∀ P ∈ ((aliveB UB10).drop 157).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 157 3 1 (by norm_num)
    parK11_s157 parK11_t152

theorem parK11_t154 :
    ∀ P ∈ ((aliveB UB10).drop 155).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 155 5 2 (by norm_num)
    parK11_t151 parK11_t153

theorem parK11_t155 :
    ∀ P ∈ ((aliveB UB10).drop 150).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 150 10 5 (by norm_num)
    parK11_t150 parK11_t154

theorem parK11_t156 :
    ∀ P ∈ ((aliveB UB10).drop 140).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 140 20 10 (by norm_num)
    parK11_t146 parK11_t155

theorem parK11_t157 :
    ∀ P ∈ ((aliveB UB10).drop 120).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 120 40 20 (by norm_num)
    parK11_t137 parK11_t156

theorem parK11_t158 :
    ∀ P ∈ ((aliveB UB10).drop 80).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 80 80 40 (by norm_num)
    parK11_t118 parK11_t157

theorem parK11_t159 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 160,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 160 80 (by norm_num)
    parK11_t79 parK11_t158

theorem parK11_t160 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 2 1 (by norm_num)
    parK11_s160 parK11_s161

theorem parK11_t161 :
    ∀ P ∈ ((aliveB UB10).drop 163).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 163 2 1 (by norm_num)
    parK11_s163 parK11_s164

theorem parK11_t162 :
    ∀ P ∈ ((aliveB UB10).drop 162).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 162 3 1 (by norm_num)
    parK11_s162 parK11_t161

theorem parK11_t163 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 5 2 (by norm_num)
    parK11_t160 parK11_t162

theorem parK11_t164 :
    ∀ P ∈ ((aliveB UB10).drop 165).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 165 2 1 (by norm_num)
    parK11_s165 parK11_s166

theorem parK11_t165 :
    ∀ P ∈ ((aliveB UB10).drop 168).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 168 2 1 (by norm_num)
    parK11_s168 parK11_s169

theorem parK11_t166 :
    ∀ P ∈ ((aliveB UB10).drop 167).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 167 3 1 (by norm_num)
    parK11_s167 parK11_t165

theorem parK11_t167 :
    ∀ P ∈ ((aliveB UB10).drop 165).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 165 5 2 (by norm_num)
    parK11_t164 parK11_t166

theorem parK11_t168 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 10 5 (by norm_num)
    parK11_t163 parK11_t167

theorem parK11_t169 :
    ∀ P ∈ ((aliveB UB10).drop 170).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 170 2 1 (by norm_num)
    parK11_s170 parK11_s171

theorem parK11_t170 :
    ∀ P ∈ ((aliveB UB10).drop 173).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 173 2 1 (by norm_num)
    parK11_s173 parK11_s174

theorem parK11_t171 :
    ∀ P ∈ ((aliveB UB10).drop 172).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 172 3 1 (by norm_num)
    parK11_s172 parK11_t170

theorem parK11_t172 :
    ∀ P ∈ ((aliveB UB10).drop 170).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 170 5 2 (by norm_num)
    parK11_t169 parK11_t171

theorem parK11_t173 :
    ∀ P ∈ ((aliveB UB10).drop 175).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 175 2 1 (by norm_num)
    parK11_s175 parK11_s176

theorem parK11_t174 :
    ∀ P ∈ ((aliveB UB10).drop 178).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 178 2 1 (by norm_num)
    parK11_s178 parK11_s179

theorem parK11_t175 :
    ∀ P ∈ ((aliveB UB10).drop 177).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 177 3 1 (by norm_num)
    parK11_s177 parK11_t174

theorem parK11_t176 :
    ∀ P ∈ ((aliveB UB10).drop 175).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 175 5 2 (by norm_num)
    parK11_t173 parK11_t175

theorem parK11_t177 :
    ∀ P ∈ ((aliveB UB10).drop 170).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 170 10 5 (by norm_num)
    parK11_t172 parK11_t176

theorem parK11_t178 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 20 10 (by norm_num)
    parK11_t168 parK11_t177

theorem parK11_t179 :
    ∀ P ∈ ((aliveB UB10).drop 180).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 180 2 1 (by norm_num)
    parK11_s180 parK11_s181

theorem parK11_t180 :
    ∀ P ∈ ((aliveB UB10).drop 183).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 183 2 1 (by norm_num)
    parK11_s183 parK11_s184

theorem parK11_t181 :
    ∀ P ∈ ((aliveB UB10).drop 182).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 182 3 1 (by norm_num)
    parK11_s182 parK11_t180

theorem parK11_t182 :
    ∀ P ∈ ((aliveB UB10).drop 180).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 180 5 2 (by norm_num)
    parK11_t179 parK11_t181

theorem parK11_t183 :
    ∀ P ∈ ((aliveB UB10).drop 185).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 185 2 1 (by norm_num)
    parK11_s185 parK11_s186

theorem parK11_t184 :
    ∀ P ∈ ((aliveB UB10).drop 188).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 188 2 1 (by norm_num)
    parK11_s188 parK11_s189

theorem parK11_t185 :
    ∀ P ∈ ((aliveB UB10).drop 187).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 187 3 1 (by norm_num)
    parK11_s187 parK11_t184

theorem parK11_t186 :
    ∀ P ∈ ((aliveB UB10).drop 185).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 185 5 2 (by norm_num)
    parK11_t183 parK11_t185

theorem parK11_t187 :
    ∀ P ∈ ((aliveB UB10).drop 180).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 180 10 5 (by norm_num)
    parK11_t182 parK11_t186

theorem parK11_t188 :
    ∀ P ∈ ((aliveB UB10).drop 190).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 190 2 1 (by norm_num)
    parK11_s190 parK11_s191

theorem parK11_t189 :
    ∀ P ∈ ((aliveB UB10).drop 193).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 193 2 1 (by norm_num)
    parK11_s193 parK11_s194

theorem parK11_t190 :
    ∀ P ∈ ((aliveB UB10).drop 192).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 192 3 1 (by norm_num)
    parK11_s192 parK11_t189

theorem parK11_t191 :
    ∀ P ∈ ((aliveB UB10).drop 190).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 190 5 2 (by norm_num)
    parK11_t188 parK11_t190

theorem parK11_t192 :
    ∀ P ∈ ((aliveB UB10).drop 195).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 195 2 1 (by norm_num)
    parK11_s195 parK11_s196

theorem parK11_t193 :
    ∀ P ∈ ((aliveB UB10).drop 198).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 198 2 1 (by norm_num)
    parK11_s198 parK11_s199

theorem parK11_t194 :
    ∀ P ∈ ((aliveB UB10).drop 197).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 197 3 1 (by norm_num)
    parK11_s197 parK11_t193

theorem parK11_t195 :
    ∀ P ∈ ((aliveB UB10).drop 195).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 195 5 2 (by norm_num)
    parK11_t192 parK11_t194

theorem parK11_t196 :
    ∀ P ∈ ((aliveB UB10).drop 190).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 190 10 5 (by norm_num)
    parK11_t191 parK11_t195

theorem parK11_t197 :
    ∀ P ∈ ((aliveB UB10).drop 180).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 180 20 10 (by norm_num)
    parK11_t187 parK11_t196

theorem parK11_t198 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 40 20 (by norm_num)
    parK11_t178 parK11_t197

theorem parK11_t199 :
    ∀ P ∈ ((aliveB UB10).drop 200).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 200 2 1 (by norm_num)
    parK11_s200 parK11_s201

theorem parK11_t200 :
    ∀ P ∈ ((aliveB UB10).drop 203).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 203 2 1 (by norm_num)
    parK11_s203 parK11_s204

theorem parK11_t201 :
    ∀ P ∈ ((aliveB UB10).drop 202).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 202 3 1 (by norm_num)
    parK11_s202 parK11_t200

theorem parK11_t202 :
    ∀ P ∈ ((aliveB UB10).drop 200).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 200 5 2 (by norm_num)
    parK11_t199 parK11_t201

theorem parK11_t203 :
    ∀ P ∈ ((aliveB UB10).drop 205).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 205 2 1 (by norm_num)
    parK11_s205 parK11_s206

theorem parK11_t204 :
    ∀ P ∈ ((aliveB UB10).drop 208).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 208 2 1 (by norm_num)
    parK11_s208 parK11_s209

theorem parK11_t205 :
    ∀ P ∈ ((aliveB UB10).drop 207).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 207 3 1 (by norm_num)
    parK11_s207 parK11_t204

theorem parK11_t206 :
    ∀ P ∈ ((aliveB UB10).drop 205).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 205 5 2 (by norm_num)
    parK11_t203 parK11_t205

theorem parK11_t207 :
    ∀ P ∈ ((aliveB UB10).drop 200).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 200 10 5 (by norm_num)
    parK11_t202 parK11_t206

theorem parK11_t208 :
    ∀ P ∈ ((aliveB UB10).drop 210).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 210 2 1 (by norm_num)
    parK11_s210 parK11_s211

theorem parK11_t209 :
    ∀ P ∈ ((aliveB UB10).drop 213).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 213 2 1 (by norm_num)
    parK11_s213 parK11_s214

theorem parK11_t210 :
    ∀ P ∈ ((aliveB UB10).drop 212).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 212 3 1 (by norm_num)
    parK11_s212 parK11_t209

theorem parK11_t211 :
    ∀ P ∈ ((aliveB UB10).drop 210).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 210 5 2 (by norm_num)
    parK11_t208 parK11_t210

theorem parK11_t212 :
    ∀ P ∈ ((aliveB UB10).drop 215).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 215 2 1 (by norm_num)
    parK11_s215 parK11_s216

theorem parK11_t213 :
    ∀ P ∈ ((aliveB UB10).drop 218).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 218 2 1 (by norm_num)
    parK11_s218 parK11_s219

theorem parK11_t214 :
    ∀ P ∈ ((aliveB UB10).drop 217).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 217 3 1 (by norm_num)
    parK11_s217 parK11_t213

theorem parK11_t215 :
    ∀ P ∈ ((aliveB UB10).drop 215).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 215 5 2 (by norm_num)
    parK11_t212 parK11_t214

theorem parK11_t216 :
    ∀ P ∈ ((aliveB UB10).drop 210).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 210 10 5 (by norm_num)
    parK11_t211 parK11_t215

theorem parK11_t217 :
    ∀ P ∈ ((aliveB UB10).drop 200).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 200 20 10 (by norm_num)
    parK11_t207 parK11_t216

theorem parK11_t218 :
    ∀ P ∈ ((aliveB UB10).drop 220).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 220 2 1 (by norm_num)
    parK11_s220 parK11_s221

theorem parK11_t219 :
    ∀ P ∈ ((aliveB UB10).drop 223).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 223 2 1 (by norm_num)
    parK11_s223 parK11_s224

theorem parK11_t220 :
    ∀ P ∈ ((aliveB UB10).drop 222).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 222 3 1 (by norm_num)
    parK11_s222 parK11_t219

theorem parK11_t221 :
    ∀ P ∈ ((aliveB UB10).drop 220).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 220 5 2 (by norm_num)
    parK11_t218 parK11_t220

theorem parK11_t222 :
    ∀ P ∈ ((aliveB UB10).drop 225).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 225 2 1 (by norm_num)
    parK11_s225 parK11_s226

theorem parK11_t223 :
    ∀ P ∈ ((aliveB UB10).drop 228).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 228 2 1 (by norm_num)
    parK11_s228 parK11_s229

theorem parK11_t224 :
    ∀ P ∈ ((aliveB UB10).drop 227).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 227 3 1 (by norm_num)
    parK11_s227 parK11_t223

theorem parK11_t225 :
    ∀ P ∈ ((aliveB UB10).drop 225).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 225 5 2 (by norm_num)
    parK11_t222 parK11_t224

theorem parK11_t226 :
    ∀ P ∈ ((aliveB UB10).drop 220).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 220 10 5 (by norm_num)
    parK11_t221 parK11_t225

theorem parK11_t227 :
    ∀ P ∈ ((aliveB UB10).drop 230).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 230 2 1 (by norm_num)
    parK11_s230 parK11_s231

theorem parK11_t228 :
    ∀ P ∈ ((aliveB UB10).drop 233).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 233 2 1 (by norm_num)
    parK11_s233 parK11_s234

theorem parK11_t229 :
    ∀ P ∈ ((aliveB UB10).drop 232).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 232 3 1 (by norm_num)
    parK11_s232 parK11_t228

theorem parK11_t230 :
    ∀ P ∈ ((aliveB UB10).drop 230).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 230 5 2 (by norm_num)
    parK11_t227 parK11_t229

theorem parK11_t231 :
    ∀ P ∈ ((aliveB UB10).drop 235).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 235 2 1 (by norm_num)
    parK11_s235 parK11_s236

theorem parK11_t232 :
    ∀ P ∈ ((aliveB UB10).drop 238).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 238 2 1 (by norm_num)
    parK11_s238 parK11_s239

theorem parK11_t233 :
    ∀ P ∈ ((aliveB UB10).drop 237).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 237 3 1 (by norm_num)
    parK11_s237 parK11_t232

theorem parK11_t234 :
    ∀ P ∈ ((aliveB UB10).drop 235).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 235 5 2 (by norm_num)
    parK11_t231 parK11_t233

theorem parK11_t235 :
    ∀ P ∈ ((aliveB UB10).drop 230).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 230 10 5 (by norm_num)
    parK11_t230 parK11_t234

theorem parK11_t236 :
    ∀ P ∈ ((aliveB UB10).drop 220).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 220 20 10 (by norm_num)
    parK11_t226 parK11_t235

theorem parK11_t237 :
    ∀ P ∈ ((aliveB UB10).drop 200).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 200 40 20 (by norm_num)
    parK11_t217 parK11_t236

theorem parK11_t238 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 80 40 (by norm_num)
    parK11_t198 parK11_t237

theorem parK11_t239 :
    ∀ P ∈ ((aliveB UB10).drop 240).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 240 2 1 (by norm_num)
    parK11_s240 parK11_s241

theorem parK11_t240 :
    ∀ P ∈ ((aliveB UB10).drop 243).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 243 2 1 (by norm_num)
    parK11_s243 parK11_s244

theorem parK11_t241 :
    ∀ P ∈ ((aliveB UB10).drop 242).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 242 3 1 (by norm_num)
    parK11_s242 parK11_t240

theorem parK11_t242 :
    ∀ P ∈ ((aliveB UB10).drop 240).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 240 5 2 (by norm_num)
    parK11_t239 parK11_t241

theorem parK11_t243 :
    ∀ P ∈ ((aliveB UB10).drop 245).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 245 2 1 (by norm_num)
    parK11_s245 parK11_s246

theorem parK11_t244 :
    ∀ P ∈ ((aliveB UB10).drop 248).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 248 2 1 (by norm_num)
    parK11_s248 parK11_s249

theorem parK11_t245 :
    ∀ P ∈ ((aliveB UB10).drop 247).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 247 3 1 (by norm_num)
    parK11_s247 parK11_t244

theorem parK11_t246 :
    ∀ P ∈ ((aliveB UB10).drop 245).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 245 5 2 (by norm_num)
    parK11_t243 parK11_t245

theorem parK11_t247 :
    ∀ P ∈ ((aliveB UB10).drop 240).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 240 10 5 (by norm_num)
    parK11_t242 parK11_t246

theorem parK11_t248 :
    ∀ P ∈ ((aliveB UB10).drop 250).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 250 2 1 (by norm_num)
    parK11_s250 parK11_s251

theorem parK11_t249 :
    ∀ P ∈ ((aliveB UB10).drop 253).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 253 2 1 (by norm_num)
    parK11_s253 parK11_s254

theorem parK11_t250 :
    ∀ P ∈ ((aliveB UB10).drop 252).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 252 3 1 (by norm_num)
    parK11_s252 parK11_t249

theorem parK11_t251 :
    ∀ P ∈ ((aliveB UB10).drop 250).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 250 5 2 (by norm_num)
    parK11_t248 parK11_t250

theorem parK11_t252 :
    ∀ P ∈ ((aliveB UB10).drop 255).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 255 2 1 (by norm_num)
    parK11_s255 parK11_s256

theorem parK11_t253 :
    ∀ P ∈ ((aliveB UB10).drop 258).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 258 2 1 (by norm_num)
    parK11_s258 parK11_s259

theorem parK11_t254 :
    ∀ P ∈ ((aliveB UB10).drop 257).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 257 3 1 (by norm_num)
    parK11_s257 parK11_t253

theorem parK11_t255 :
    ∀ P ∈ ((aliveB UB10).drop 255).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 255 5 2 (by norm_num)
    parK11_t252 parK11_t254

theorem parK11_t256 :
    ∀ P ∈ ((aliveB UB10).drop 250).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 250 10 5 (by norm_num)
    parK11_t251 parK11_t255

theorem parK11_t257 :
    ∀ P ∈ ((aliveB UB10).drop 240).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 240 20 10 (by norm_num)
    parK11_t247 parK11_t256

theorem parK11_t258 :
    ∀ P ∈ ((aliveB UB10).drop 260).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 260 2 1 (by norm_num)
    parK11_s260 parK11_s261

theorem parK11_t259 :
    ∀ P ∈ ((aliveB UB10).drop 263).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 263 2 1 (by norm_num)
    parK11_s263 parK11_s264

theorem parK11_t260 :
    ∀ P ∈ ((aliveB UB10).drop 262).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 262 3 1 (by norm_num)
    parK11_s262 parK11_t259

theorem parK11_t261 :
    ∀ P ∈ ((aliveB UB10).drop 260).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 260 5 2 (by norm_num)
    parK11_t258 parK11_t260

theorem parK11_t262 :
    ∀ P ∈ ((aliveB UB10).drop 265).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 265 2 1 (by norm_num)
    parK11_s265 parK11_s266

theorem parK11_t263 :
    ∀ P ∈ ((aliveB UB10).drop 268).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 268 2 1 (by norm_num)
    parK11_s268 parK11_s269

theorem parK11_t264 :
    ∀ P ∈ ((aliveB UB10).drop 267).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 267 3 1 (by norm_num)
    parK11_s267 parK11_t263

theorem parK11_t265 :
    ∀ P ∈ ((aliveB UB10).drop 265).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 265 5 2 (by norm_num)
    parK11_t262 parK11_t264

theorem parK11_t266 :
    ∀ P ∈ ((aliveB UB10).drop 260).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 260 10 5 (by norm_num)
    parK11_t261 parK11_t265

theorem parK11_t267 :
    ∀ P ∈ ((aliveB UB10).drop 270).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 270 2 1 (by norm_num)
    parK11_s270 parK11_s271

theorem parK11_t268 :
    ∀ P ∈ ((aliveB UB10).drop 273).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 273 2 1 (by norm_num)
    parK11_s273 parK11_s274

theorem parK11_t269 :
    ∀ P ∈ ((aliveB UB10).drop 272).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 272 3 1 (by norm_num)
    parK11_s272 parK11_t268

theorem parK11_t270 :
    ∀ P ∈ ((aliveB UB10).drop 270).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 270 5 2 (by norm_num)
    parK11_t267 parK11_t269

theorem parK11_t271 :
    ∀ P ∈ ((aliveB UB10).drop 275).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 275 2 1 (by norm_num)
    parK11_s275 parK11_s276

theorem parK11_t272 :
    ∀ P ∈ ((aliveB UB10).drop 278).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 278 2 1 (by norm_num)
    parK11_s278 parK11_s279

theorem parK11_t273 :
    ∀ P ∈ ((aliveB UB10).drop 277).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 277 3 1 (by norm_num)
    parK11_s277 parK11_t272

theorem parK11_t274 :
    ∀ P ∈ ((aliveB UB10).drop 275).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 275 5 2 (by norm_num)
    parK11_t271 parK11_t273

theorem parK11_t275 :
    ∀ P ∈ ((aliveB UB10).drop 270).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 270 10 5 (by norm_num)
    parK11_t270 parK11_t274

theorem parK11_t276 :
    ∀ P ∈ ((aliveB UB10).drop 260).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 260 20 10 (by norm_num)
    parK11_t266 parK11_t275

theorem parK11_t277 :
    ∀ P ∈ ((aliveB UB10).drop 240).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 240 40 20 (by norm_num)
    parK11_t257 parK11_t276

theorem parK11_t278 :
    ∀ P ∈ ((aliveB UB10).drop 280).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 280 2 1 (by norm_num)
    parK11_s280 parK11_s281

theorem parK11_t279 :
    ∀ P ∈ ((aliveB UB10).drop 283).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 283 2 1 (by norm_num)
    parK11_s283 parK11_s284

theorem parK11_t280 :
    ∀ P ∈ ((aliveB UB10).drop 282).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 282 3 1 (by norm_num)
    parK11_s282 parK11_t279

theorem parK11_t281 :
    ∀ P ∈ ((aliveB UB10).drop 280).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 280 5 2 (by norm_num)
    parK11_t278 parK11_t280

theorem parK11_t282 :
    ∀ P ∈ ((aliveB UB10).drop 285).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 285 2 1 (by norm_num)
    parK11_s285 parK11_s286

theorem parK11_t283 :
    ∀ P ∈ ((aliveB UB10).drop 288).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 288 2 1 (by norm_num)
    parK11_s288 parK11_s289

theorem parK11_t284 :
    ∀ P ∈ ((aliveB UB10).drop 287).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 287 3 1 (by norm_num)
    parK11_s287 parK11_t283

theorem parK11_t285 :
    ∀ P ∈ ((aliveB UB10).drop 285).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 285 5 2 (by norm_num)
    parK11_t282 parK11_t284

theorem parK11_t286 :
    ∀ P ∈ ((aliveB UB10).drop 280).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 280 10 5 (by norm_num)
    parK11_t281 parK11_t285

theorem parK11_t287 :
    ∀ P ∈ ((aliveB UB10).drop 290).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 290 2 1 (by norm_num)
    parK11_s290 parK11_s291

theorem parK11_t288 :
    ∀ P ∈ ((aliveB UB10).drop 293).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 293 2 1 (by norm_num)
    parK11_s293 parK11_s294

theorem parK11_t289 :
    ∀ P ∈ ((aliveB UB10).drop 292).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 292 3 1 (by norm_num)
    parK11_s292 parK11_t288

theorem parK11_t290 :
    ∀ P ∈ ((aliveB UB10).drop 290).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 290 5 2 (by norm_num)
    parK11_t287 parK11_t289

theorem parK11_t291 :
    ∀ P ∈ ((aliveB UB10).drop 295).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 295 2 1 (by norm_num)
    parK11_s295 parK11_s296

theorem parK11_t292 :
    ∀ P ∈ ((aliveB UB10).drop 298).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 298 2 1 (by norm_num)
    parK11_s298 parK11_s299

theorem parK11_t293 :
    ∀ P ∈ ((aliveB UB10).drop 297).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 297 3 1 (by norm_num)
    parK11_s297 parK11_t292

theorem parK11_t294 :
    ∀ P ∈ ((aliveB UB10).drop 295).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 295 5 2 (by norm_num)
    parK11_t291 parK11_t293

theorem parK11_t295 :
    ∀ P ∈ ((aliveB UB10).drop 290).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 290 10 5 (by norm_num)
    parK11_t290 parK11_t294

theorem parK11_t296 :
    ∀ P ∈ ((aliveB UB10).drop 280).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 280 20 10 (by norm_num)
    parK11_t286 parK11_t295

theorem parK11_t297 :
    ∀ P ∈ ((aliveB UB10).drop 300).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 300 2 1 (by norm_num)
    parK11_s300 parK11_s301

theorem parK11_t298 :
    ∀ P ∈ ((aliveB UB10).drop 303).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 303 2 1 (by norm_num)
    parK11_s303 parK11_s304

theorem parK11_t299 :
    ∀ P ∈ ((aliveB UB10).drop 302).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 302 3 1 (by norm_num)
    parK11_s302 parK11_t298

theorem parK11_t300 :
    ∀ P ∈ ((aliveB UB10).drop 300).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 300 5 2 (by norm_num)
    parK11_t297 parK11_t299

theorem parK11_t301 :
    ∀ P ∈ ((aliveB UB10).drop 305).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 305 2 1 (by norm_num)
    parK11_s305 parK11_s306

theorem parK11_t302 :
    ∀ P ∈ ((aliveB UB10).drop 308).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 308 2 1 (by norm_num)
    parK11_s308 parK11_s309

theorem parK11_t303 :
    ∀ P ∈ ((aliveB UB10).drop 307).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 307 3 1 (by norm_num)
    parK11_s307 parK11_t302

theorem parK11_t304 :
    ∀ P ∈ ((aliveB UB10).drop 305).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 305 5 2 (by norm_num)
    parK11_t301 parK11_t303

theorem parK11_t305 :
    ∀ P ∈ ((aliveB UB10).drop 300).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 300 10 5 (by norm_num)
    parK11_t300 parK11_t304

theorem parK11_t306 :
    ∀ P ∈ ((aliveB UB10).drop 310).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 310 2 1 (by norm_num)
    parK11_s310 parK11_s311

theorem parK11_t307 :
    ∀ P ∈ ((aliveB UB10).drop 313).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 313 2 1 (by norm_num)
    parK11_s313 parK11_s314

theorem parK11_t308 :
    ∀ P ∈ ((aliveB UB10).drop 312).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 312 3 1 (by norm_num)
    parK11_s312 parK11_t307

theorem parK11_t309 :
    ∀ P ∈ ((aliveB UB10).drop 310).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 310 5 2 (by norm_num)
    parK11_t306 parK11_t308

theorem parK11_t310 :
    ∀ P ∈ ((aliveB UB10).drop 315).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 315 2 1 (by norm_num)
    parK11_s315 parK11_s316

theorem parK11_t311 :
    ∀ P ∈ ((aliveB UB10).drop 318).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 318 2 1 (by norm_num)
    parK11_s318 parK11_s319

theorem parK11_t312 :
    ∀ P ∈ ((aliveB UB10).drop 317).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 317 3 1 (by norm_num)
    parK11_s317 parK11_t311

theorem parK11_t313 :
    ∀ P ∈ ((aliveB UB10).drop 315).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 315 5 2 (by norm_num)
    parK11_t310 parK11_t312

theorem parK11_t314 :
    ∀ P ∈ ((aliveB UB10).drop 310).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 310 10 5 (by norm_num)
    parK11_t309 parK11_t313

theorem parK11_t315 :
    ∀ P ∈ ((aliveB UB10).drop 300).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 300 20 10 (by norm_num)
    parK11_t305 parK11_t314

theorem parK11_t316 :
    ∀ P ∈ ((aliveB UB10).drop 280).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 280 40 20 (by norm_num)
    parK11_t296 parK11_t315

theorem parK11_t317 :
    ∀ P ∈ ((aliveB UB10).drop 240).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 240 80 40 (by norm_num)
    parK11_t277 parK11_t316

theorem parK11_t318 :
    ∀ P ∈ ((aliveB UB10).drop 160).take 160,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 160 160 80 (by norm_num)
    parK11_t238 parK11_t317

theorem parK11_t319 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 320,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 320 160 (by norm_num)
    parK11_t159 parK11_t318

theorem parK11_t320 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 2 1 (by norm_num)
    parK11_s320 parK11_s321

theorem parK11_t321 :
    ∀ P ∈ ((aliveB UB10).drop 323).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 323 2 1 (by norm_num)
    parK11_s323 parK11_s324

theorem parK11_t322 :
    ∀ P ∈ ((aliveB UB10).drop 322).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 322 3 1 (by norm_num)
    parK11_s322 parK11_t321

theorem parK11_t323 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 5 2 (by norm_num)
    parK11_t320 parK11_t322

theorem parK11_t324 :
    ∀ P ∈ ((aliveB UB10).drop 325).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 325 2 1 (by norm_num)
    parK11_s325 parK11_s326

theorem parK11_t325 :
    ∀ P ∈ ((aliveB UB10).drop 328).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 328 2 1 (by norm_num)
    parK11_s328 parK11_s329

theorem parK11_t326 :
    ∀ P ∈ ((aliveB UB10).drop 327).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 327 3 1 (by norm_num)
    parK11_s327 parK11_t325

theorem parK11_t327 :
    ∀ P ∈ ((aliveB UB10).drop 325).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 325 5 2 (by norm_num)
    parK11_t324 parK11_t326

theorem parK11_t328 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 10 5 (by norm_num)
    parK11_t323 parK11_t327

theorem parK11_t329 :
    ∀ P ∈ ((aliveB UB10).drop 330).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 330 2 1 (by norm_num)
    parK11_s330 parK11_s331

theorem parK11_t330 :
    ∀ P ∈ ((aliveB UB10).drop 333).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 333 2 1 (by norm_num)
    parK11_s333 parK11_s334

theorem parK11_t331 :
    ∀ P ∈ ((aliveB UB10).drop 332).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 332 3 1 (by norm_num)
    parK11_s332 parK11_t330

theorem parK11_t332 :
    ∀ P ∈ ((aliveB UB10).drop 330).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 330 5 2 (by norm_num)
    parK11_t329 parK11_t331

theorem parK11_t333 :
    ∀ P ∈ ((aliveB UB10).drop 335).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 335 2 1 (by norm_num)
    parK11_s335 parK11_s336

theorem parK11_t334 :
    ∀ P ∈ ((aliveB UB10).drop 338).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 338 2 1 (by norm_num)
    parK11_s338 parK11_s339

theorem parK11_t335 :
    ∀ P ∈ ((aliveB UB10).drop 337).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 337 3 1 (by norm_num)
    parK11_s337 parK11_t334

theorem parK11_t336 :
    ∀ P ∈ ((aliveB UB10).drop 335).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 335 5 2 (by norm_num)
    parK11_t333 parK11_t335

theorem parK11_t337 :
    ∀ P ∈ ((aliveB UB10).drop 330).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 330 10 5 (by norm_num)
    parK11_t332 parK11_t336

theorem parK11_t338 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 20 10 (by norm_num)
    parK11_t328 parK11_t337

theorem parK11_t339 :
    ∀ P ∈ ((aliveB UB10).drop 340).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 340 2 1 (by norm_num)
    parK11_s340 parK11_s341

theorem parK11_t340 :
    ∀ P ∈ ((aliveB UB10).drop 343).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 343 2 1 (by norm_num)
    parK11_s343 parK11_s344

theorem parK11_t341 :
    ∀ P ∈ ((aliveB UB10).drop 342).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 342 3 1 (by norm_num)
    parK11_s342 parK11_t340

theorem parK11_t342 :
    ∀ P ∈ ((aliveB UB10).drop 340).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 340 5 2 (by norm_num)
    parK11_t339 parK11_t341

theorem parK11_t343 :
    ∀ P ∈ ((aliveB UB10).drop 345).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 345 2 1 (by norm_num)
    parK11_s345 parK11_s346

theorem parK11_t344 :
    ∀ P ∈ ((aliveB UB10).drop 348).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 348 2 1 (by norm_num)
    parK11_s348 parK11_s349

theorem parK11_t345 :
    ∀ P ∈ ((aliveB UB10).drop 347).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 347 3 1 (by norm_num)
    parK11_s347 parK11_t344

theorem parK11_t346 :
    ∀ P ∈ ((aliveB UB10).drop 345).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 345 5 2 (by norm_num)
    parK11_t343 parK11_t345

theorem parK11_t347 :
    ∀ P ∈ ((aliveB UB10).drop 340).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 340 10 5 (by norm_num)
    parK11_t342 parK11_t346

theorem parK11_t348 :
    ∀ P ∈ ((aliveB UB10).drop 350).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 350 2 1 (by norm_num)
    parK11_s350 parK11_s351

theorem parK11_t349 :
    ∀ P ∈ ((aliveB UB10).drop 353).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 353 2 1 (by norm_num)
    parK11_s353 parK11_s354

theorem parK11_t350 :
    ∀ P ∈ ((aliveB UB10).drop 352).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 352 3 1 (by norm_num)
    parK11_s352 parK11_t349

theorem parK11_t351 :
    ∀ P ∈ ((aliveB UB10).drop 350).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 350 5 2 (by norm_num)
    parK11_t348 parK11_t350

theorem parK11_t352 :
    ∀ P ∈ ((aliveB UB10).drop 355).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 355 2 1 (by norm_num)
    parK11_s355 parK11_s356

theorem parK11_t353 :
    ∀ P ∈ ((aliveB UB10).drop 358).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 358 2 1 (by norm_num)
    parK11_s358 parK11_s359

theorem parK11_t354 :
    ∀ P ∈ ((aliveB UB10).drop 357).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 357 3 1 (by norm_num)
    parK11_s357 parK11_t353

theorem parK11_t355 :
    ∀ P ∈ ((aliveB UB10).drop 355).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 355 5 2 (by norm_num)
    parK11_t352 parK11_t354

theorem parK11_t356 :
    ∀ P ∈ ((aliveB UB10).drop 350).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 350 10 5 (by norm_num)
    parK11_t351 parK11_t355

theorem parK11_t357 :
    ∀ P ∈ ((aliveB UB10).drop 340).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 340 20 10 (by norm_num)
    parK11_t347 parK11_t356

theorem parK11_t358 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 40 20 (by norm_num)
    parK11_t338 parK11_t357

theorem parK11_t359 :
    ∀ P ∈ ((aliveB UB10).drop 360).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 360 2 1 (by norm_num)
    parK11_s360 parK11_s361

theorem parK11_t360 :
    ∀ P ∈ ((aliveB UB10).drop 363).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 363 2 1 (by norm_num)
    parK11_s363 parK11_s364

theorem parK11_t361 :
    ∀ P ∈ ((aliveB UB10).drop 362).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 362 3 1 (by norm_num)
    parK11_s362 parK11_t360

theorem parK11_t362 :
    ∀ P ∈ ((aliveB UB10).drop 360).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 360 5 2 (by norm_num)
    parK11_t359 parK11_t361

theorem parK11_t363 :
    ∀ P ∈ ((aliveB UB10).drop 365).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 365 2 1 (by norm_num)
    parK11_s365 parK11_s366

theorem parK11_t364 :
    ∀ P ∈ ((aliveB UB10).drop 368).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 368 2 1 (by norm_num)
    parK11_s368 parK11_s369

theorem parK11_t365 :
    ∀ P ∈ ((aliveB UB10).drop 367).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 367 3 1 (by norm_num)
    parK11_s367 parK11_t364

theorem parK11_t366 :
    ∀ P ∈ ((aliveB UB10).drop 365).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 365 5 2 (by norm_num)
    parK11_t363 parK11_t365

theorem parK11_t367 :
    ∀ P ∈ ((aliveB UB10).drop 360).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 360 10 5 (by norm_num)
    parK11_t362 parK11_t366

theorem parK11_t368 :
    ∀ P ∈ ((aliveB UB10).drop 370).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 370 2 1 (by norm_num)
    parK11_s370 parK11_s371

theorem parK11_t369 :
    ∀ P ∈ ((aliveB UB10).drop 373).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 373 2 1 (by norm_num)
    parK11_s373 parK11_s374

theorem parK11_t370 :
    ∀ P ∈ ((aliveB UB10).drop 372).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 372 3 1 (by norm_num)
    parK11_s372 parK11_t369

theorem parK11_t371 :
    ∀ P ∈ ((aliveB UB10).drop 370).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 370 5 2 (by norm_num)
    parK11_t368 parK11_t370

theorem parK11_t372 :
    ∀ P ∈ ((aliveB UB10).drop 375).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 375 2 1 (by norm_num)
    parK11_s375 parK11_s376

theorem parK11_t373 :
    ∀ P ∈ ((aliveB UB10).drop 378).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 378 2 1 (by norm_num)
    parK11_s378 parK11_s379

theorem parK11_t374 :
    ∀ P ∈ ((aliveB UB10).drop 377).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 377 3 1 (by norm_num)
    parK11_s377 parK11_t373

theorem parK11_t375 :
    ∀ P ∈ ((aliveB UB10).drop 375).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 375 5 2 (by norm_num)
    parK11_t372 parK11_t374

theorem parK11_t376 :
    ∀ P ∈ ((aliveB UB10).drop 370).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 370 10 5 (by norm_num)
    parK11_t371 parK11_t375

theorem parK11_t377 :
    ∀ P ∈ ((aliveB UB10).drop 360).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 360 20 10 (by norm_num)
    parK11_t367 parK11_t376

theorem parK11_t378 :
    ∀ P ∈ ((aliveB UB10).drop 380).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 380 2 1 (by norm_num)
    parK11_s380 parK11_s381

theorem parK11_t379 :
    ∀ P ∈ ((aliveB UB10).drop 383).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 383 2 1 (by norm_num)
    parK11_s383 parK11_s384

theorem parK11_t380 :
    ∀ P ∈ ((aliveB UB10).drop 382).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 382 3 1 (by norm_num)
    parK11_s382 parK11_t379

theorem parK11_t381 :
    ∀ P ∈ ((aliveB UB10).drop 380).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 380 5 2 (by norm_num)
    parK11_t378 parK11_t380

theorem parK11_t382 :
    ∀ P ∈ ((aliveB UB10).drop 385).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 385 2 1 (by norm_num)
    parK11_s385 parK11_s386

theorem parK11_t383 :
    ∀ P ∈ ((aliveB UB10).drop 388).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 388 2 1 (by norm_num)
    parK11_s388 parK11_s389

theorem parK11_t384 :
    ∀ P ∈ ((aliveB UB10).drop 387).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 387 3 1 (by norm_num)
    parK11_s387 parK11_t383

theorem parK11_t385 :
    ∀ P ∈ ((aliveB UB10).drop 385).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 385 5 2 (by norm_num)
    parK11_t382 parK11_t384

theorem parK11_t386 :
    ∀ P ∈ ((aliveB UB10).drop 380).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 380 10 5 (by norm_num)
    parK11_t381 parK11_t385

theorem parK11_t387 :
    ∀ P ∈ ((aliveB UB10).drop 390).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 390 2 1 (by norm_num)
    parK11_s390 parK11_s391

theorem parK11_t388 :
    ∀ P ∈ ((aliveB UB10).drop 393).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 393 2 1 (by norm_num)
    parK11_s393 parK11_s394

theorem parK11_t389 :
    ∀ P ∈ ((aliveB UB10).drop 392).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 392 3 1 (by norm_num)
    parK11_s392 parK11_t388

theorem parK11_t390 :
    ∀ P ∈ ((aliveB UB10).drop 390).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 390 5 2 (by norm_num)
    parK11_t387 parK11_t389

theorem parK11_t391 :
    ∀ P ∈ ((aliveB UB10).drop 395).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 395 2 1 (by norm_num)
    parK11_s395 parK11_s396

theorem parK11_t392 :
    ∀ P ∈ ((aliveB UB10).drop 398).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 398 2 1 (by norm_num)
    parK11_s398 parK11_s399

theorem parK11_t393 :
    ∀ P ∈ ((aliveB UB10).drop 397).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 397 3 1 (by norm_num)
    parK11_s397 parK11_t392

theorem parK11_t394 :
    ∀ P ∈ ((aliveB UB10).drop 395).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 395 5 2 (by norm_num)
    parK11_t391 parK11_t393

theorem parK11_t395 :
    ∀ P ∈ ((aliveB UB10).drop 390).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 390 10 5 (by norm_num)
    parK11_t390 parK11_t394

theorem parK11_t396 :
    ∀ P ∈ ((aliveB UB10).drop 380).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 380 20 10 (by norm_num)
    parK11_t386 parK11_t395

theorem parK11_t397 :
    ∀ P ∈ ((aliveB UB10).drop 360).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 360 40 20 (by norm_num)
    parK11_t377 parK11_t396

theorem parK11_t398 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 80 40 (by norm_num)
    parK11_t358 parK11_t397

theorem parK11_t399 :
    ∀ P ∈ ((aliveB UB10).drop 400).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 400 2 1 (by norm_num)
    parK11_s400 parK11_s401

theorem parK11_t400 :
    ∀ P ∈ ((aliveB UB10).drop 403).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 403 2 1 (by norm_num)
    parK11_s403 parK11_s404

theorem parK11_t401 :
    ∀ P ∈ ((aliveB UB10).drop 402).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 402 3 1 (by norm_num)
    parK11_s402 parK11_t400

theorem parK11_t402 :
    ∀ P ∈ ((aliveB UB10).drop 400).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 400 5 2 (by norm_num)
    parK11_t399 parK11_t401

theorem parK11_t403 :
    ∀ P ∈ ((aliveB UB10).drop 405).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 405 2 1 (by norm_num)
    parK11_s405 parK11_s406

theorem parK11_t404 :
    ∀ P ∈ ((aliveB UB10).drop 408).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 408 2 1 (by norm_num)
    parK11_s408 parK11_s409

theorem parK11_t405 :
    ∀ P ∈ ((aliveB UB10).drop 407).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 407 3 1 (by norm_num)
    parK11_s407 parK11_t404

theorem parK11_t406 :
    ∀ P ∈ ((aliveB UB10).drop 405).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 405 5 2 (by norm_num)
    parK11_t403 parK11_t405

theorem parK11_t407 :
    ∀ P ∈ ((aliveB UB10).drop 400).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 400 10 5 (by norm_num)
    parK11_t402 parK11_t406

theorem parK11_t408 :
    ∀ P ∈ ((aliveB UB10).drop 410).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 410 2 1 (by norm_num)
    parK11_s410 parK11_s411

theorem parK11_t409 :
    ∀ P ∈ ((aliveB UB10).drop 413).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 413 2 1 (by norm_num)
    parK11_s413 parK11_s414

theorem parK11_t410 :
    ∀ P ∈ ((aliveB UB10).drop 412).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 412 3 1 (by norm_num)
    parK11_s412 parK11_t409

theorem parK11_t411 :
    ∀ P ∈ ((aliveB UB10).drop 410).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 410 5 2 (by norm_num)
    parK11_t408 parK11_t410

theorem parK11_t412 :
    ∀ P ∈ ((aliveB UB10).drop 415).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 415 2 1 (by norm_num)
    parK11_s415 parK11_s416

theorem parK11_t413 :
    ∀ P ∈ ((aliveB UB10).drop 418).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 418 2 1 (by norm_num)
    parK11_s418 parK11_s419

theorem parK11_t414 :
    ∀ P ∈ ((aliveB UB10).drop 417).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 417 3 1 (by norm_num)
    parK11_s417 parK11_t413

theorem parK11_t415 :
    ∀ P ∈ ((aliveB UB10).drop 415).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 415 5 2 (by norm_num)
    parK11_t412 parK11_t414

theorem parK11_t416 :
    ∀ P ∈ ((aliveB UB10).drop 410).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 410 10 5 (by norm_num)
    parK11_t411 parK11_t415

theorem parK11_t417 :
    ∀ P ∈ ((aliveB UB10).drop 400).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 400 20 10 (by norm_num)
    parK11_t407 parK11_t416

theorem parK11_t418 :
    ∀ P ∈ ((aliveB UB10).drop 420).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 420 2 1 (by norm_num)
    parK11_s420 parK11_s421

theorem parK11_t419 :
    ∀ P ∈ ((aliveB UB10).drop 423).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 423 2 1 (by norm_num)
    parK11_s423 parK11_s424

theorem parK11_t420 :
    ∀ P ∈ ((aliveB UB10).drop 422).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 422 3 1 (by norm_num)
    parK11_s422 parK11_t419

theorem parK11_t421 :
    ∀ P ∈ ((aliveB UB10).drop 420).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 420 5 2 (by norm_num)
    parK11_t418 parK11_t420

theorem parK11_t422 :
    ∀ P ∈ ((aliveB UB10).drop 425).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 425 2 1 (by norm_num)
    parK11_s425 parK11_s426

theorem parK11_t423 :
    ∀ P ∈ ((aliveB UB10).drop 428).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 428 2 1 (by norm_num)
    parK11_s428 parK11_s429

theorem parK11_t424 :
    ∀ P ∈ ((aliveB UB10).drop 427).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 427 3 1 (by norm_num)
    parK11_s427 parK11_t423

theorem parK11_t425 :
    ∀ P ∈ ((aliveB UB10).drop 425).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 425 5 2 (by norm_num)
    parK11_t422 parK11_t424

theorem parK11_t426 :
    ∀ P ∈ ((aliveB UB10).drop 420).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 420 10 5 (by norm_num)
    parK11_t421 parK11_t425

theorem parK11_t427 :
    ∀ P ∈ ((aliveB UB10).drop 430).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 430 2 1 (by norm_num)
    parK11_s430 parK11_s431

theorem parK11_t428 :
    ∀ P ∈ ((aliveB UB10).drop 433).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 433 2 1 (by norm_num)
    parK11_s433 parK11_s434

theorem parK11_t429 :
    ∀ P ∈ ((aliveB UB10).drop 432).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 432 3 1 (by norm_num)
    parK11_s432 parK11_t428

theorem parK11_t430 :
    ∀ P ∈ ((aliveB UB10).drop 430).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 430 5 2 (by norm_num)
    parK11_t427 parK11_t429

theorem parK11_t431 :
    ∀ P ∈ ((aliveB UB10).drop 435).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 435 2 1 (by norm_num)
    parK11_s435 parK11_s436

theorem parK11_t432 :
    ∀ P ∈ ((aliveB UB10).drop 438).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 438 2 1 (by norm_num)
    parK11_s438 parK11_s439

theorem parK11_t433 :
    ∀ P ∈ ((aliveB UB10).drop 437).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 437 3 1 (by norm_num)
    parK11_s437 parK11_t432

theorem parK11_t434 :
    ∀ P ∈ ((aliveB UB10).drop 435).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 435 5 2 (by norm_num)
    parK11_t431 parK11_t433

theorem parK11_t435 :
    ∀ P ∈ ((aliveB UB10).drop 430).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 430 10 5 (by norm_num)
    parK11_t430 parK11_t434

theorem parK11_t436 :
    ∀ P ∈ ((aliveB UB10).drop 420).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 420 20 10 (by norm_num)
    parK11_t426 parK11_t435

theorem parK11_t437 :
    ∀ P ∈ ((aliveB UB10).drop 400).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 400 40 20 (by norm_num)
    parK11_t417 parK11_t436

theorem parK11_t438 :
    ∀ P ∈ ((aliveB UB10).drop 440).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 440 2 1 (by norm_num)
    parK11_s440 parK11_s441

theorem parK11_t439 :
    ∀ P ∈ ((aliveB UB10).drop 443).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 443 2 1 (by norm_num)
    parK11_s443 parK11_s444

theorem parK11_t440 :
    ∀ P ∈ ((aliveB UB10).drop 442).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 442 3 1 (by norm_num)
    parK11_s442 parK11_t439

theorem parK11_t441 :
    ∀ P ∈ ((aliveB UB10).drop 440).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 440 5 2 (by norm_num)
    parK11_t438 parK11_t440

theorem parK11_t442 :
    ∀ P ∈ ((aliveB UB10).drop 445).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 445 2 1 (by norm_num)
    parK11_s445 parK11_s446

theorem parK11_t443 :
    ∀ P ∈ ((aliveB UB10).drop 448).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 448 2 1 (by norm_num)
    parK11_s448 parK11_s449

theorem parK11_t444 :
    ∀ P ∈ ((aliveB UB10).drop 447).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 447 3 1 (by norm_num)
    parK11_s447 parK11_t443

theorem parK11_t445 :
    ∀ P ∈ ((aliveB UB10).drop 445).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 445 5 2 (by norm_num)
    parK11_t442 parK11_t444

theorem parK11_t446 :
    ∀ P ∈ ((aliveB UB10).drop 440).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 440 10 5 (by norm_num)
    parK11_t441 parK11_t445

theorem parK11_t447 :
    ∀ P ∈ ((aliveB UB10).drop 450).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 450 2 1 (by norm_num)
    parK11_s450 parK11_s451

theorem parK11_t448 :
    ∀ P ∈ ((aliveB UB10).drop 453).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 453 2 1 (by norm_num)
    parK11_s453 parK11_s454

theorem parK11_t449 :
    ∀ P ∈ ((aliveB UB10).drop 452).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 452 3 1 (by norm_num)
    parK11_s452 parK11_t448

theorem parK11_t450 :
    ∀ P ∈ ((aliveB UB10).drop 450).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 450 5 2 (by norm_num)
    parK11_t447 parK11_t449

theorem parK11_t451 :
    ∀ P ∈ ((aliveB UB10).drop 455).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 455 2 1 (by norm_num)
    parK11_s455 parK11_s456

theorem parK11_t452 :
    ∀ P ∈ ((aliveB UB10).drop 458).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 458 2 1 (by norm_num)
    parK11_s458 parK11_s459

theorem parK11_t453 :
    ∀ P ∈ ((aliveB UB10).drop 457).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 457 3 1 (by norm_num)
    parK11_s457 parK11_t452

theorem parK11_t454 :
    ∀ P ∈ ((aliveB UB10).drop 455).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 455 5 2 (by norm_num)
    parK11_t451 parK11_t453

theorem parK11_t455 :
    ∀ P ∈ ((aliveB UB10).drop 450).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 450 10 5 (by norm_num)
    parK11_t450 parK11_t454

theorem parK11_t456 :
    ∀ P ∈ ((aliveB UB10).drop 440).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 440 20 10 (by norm_num)
    parK11_t446 parK11_t455

theorem parK11_t457 :
    ∀ P ∈ ((aliveB UB10).drop 460).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 460 2 1 (by norm_num)
    parK11_s460 parK11_s461

theorem parK11_t458 :
    ∀ P ∈ ((aliveB UB10).drop 463).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 463 2 1 (by norm_num)
    parK11_s463 parK11_s464

theorem parK11_t459 :
    ∀ P ∈ ((aliveB UB10).drop 462).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 462 3 1 (by norm_num)
    parK11_s462 parK11_t458

theorem parK11_t460 :
    ∀ P ∈ ((aliveB UB10).drop 460).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 460 5 2 (by norm_num)
    parK11_t457 parK11_t459

theorem parK11_t461 :
    ∀ P ∈ ((aliveB UB10).drop 465).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 465 2 1 (by norm_num)
    parK11_s465 parK11_s466

theorem parK11_t462 :
    ∀ P ∈ ((aliveB UB10).drop 468).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 468 2 1 (by norm_num)
    parK11_s468 parK11_s469

theorem parK11_t463 :
    ∀ P ∈ ((aliveB UB10).drop 467).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 467 3 1 (by norm_num)
    parK11_s467 parK11_t462

theorem parK11_t464 :
    ∀ P ∈ ((aliveB UB10).drop 465).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 465 5 2 (by norm_num)
    parK11_t461 parK11_t463

theorem parK11_t465 :
    ∀ P ∈ ((aliveB UB10).drop 460).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 460 10 5 (by norm_num)
    parK11_t460 parK11_t464

theorem parK11_t466 :
    ∀ P ∈ ((aliveB UB10).drop 470).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 470 2 1 (by norm_num)
    parK11_s470 parK11_s471

theorem parK11_t467 :
    ∀ P ∈ ((aliveB UB10).drop 473).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 473 2 1 (by norm_num)
    parK11_s473 parK11_s474

theorem parK11_t468 :
    ∀ P ∈ ((aliveB UB10).drop 472).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 472 3 1 (by norm_num)
    parK11_s472 parK11_t467

theorem parK11_t469 :
    ∀ P ∈ ((aliveB UB10).drop 470).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 470 5 2 (by norm_num)
    parK11_t466 parK11_t468

theorem parK11_t470 :
    ∀ P ∈ ((aliveB UB10).drop 475).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 475 2 1 (by norm_num)
    parK11_s475 parK11_s476

theorem parK11_t471 :
    ∀ P ∈ ((aliveB UB10).drop 478).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 478 2 1 (by norm_num)
    parK11_s478 parK11_s479

theorem parK11_t472 :
    ∀ P ∈ ((aliveB UB10).drop 477).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 477 3 1 (by norm_num)
    parK11_s477 parK11_t471

theorem parK11_t473 :
    ∀ P ∈ ((aliveB UB10).drop 475).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 475 5 2 (by norm_num)
    parK11_t470 parK11_t472

theorem parK11_t474 :
    ∀ P ∈ ((aliveB UB10).drop 470).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 470 10 5 (by norm_num)
    parK11_t469 parK11_t473

theorem parK11_t475 :
    ∀ P ∈ ((aliveB UB10).drop 460).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 460 20 10 (by norm_num)
    parK11_t465 parK11_t474

theorem parK11_t476 :
    ∀ P ∈ ((aliveB UB10).drop 440).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 440 40 20 (by norm_num)
    parK11_t456 parK11_t475

theorem parK11_t477 :
    ∀ P ∈ ((aliveB UB10).drop 400).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 400 80 40 (by norm_num)
    parK11_t437 parK11_t476

theorem parK11_t478 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 160,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 160 80 (by norm_num)
    parK11_t398 parK11_t477

theorem parK11_t479 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 2 1 (by norm_num)
    parK11_s480 parK11_s481

theorem parK11_t480 :
    ∀ P ∈ ((aliveB UB10).drop 483).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 483 2 1 (by norm_num)
    parK11_s483 parK11_s484

theorem parK11_t481 :
    ∀ P ∈ ((aliveB UB10).drop 482).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 482 3 1 (by norm_num)
    parK11_s482 parK11_t480

theorem parK11_t482 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 5 2 (by norm_num)
    parK11_t479 parK11_t481

theorem parK11_t483 :
    ∀ P ∈ ((aliveB UB10).drop 485).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 485 2 1 (by norm_num)
    parK11_s485 parK11_s486

theorem parK11_t484 :
    ∀ P ∈ ((aliveB UB10).drop 488).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 488 2 1 (by norm_num)
    parK11_s488 parK11_s489

theorem parK11_t485 :
    ∀ P ∈ ((aliveB UB10).drop 487).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 487 3 1 (by norm_num)
    parK11_s487 parK11_t484

theorem parK11_t486 :
    ∀ P ∈ ((aliveB UB10).drop 485).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 485 5 2 (by norm_num)
    parK11_t483 parK11_t485

theorem parK11_t487 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 10 5 (by norm_num)
    parK11_t482 parK11_t486

theorem parK11_t488 :
    ∀ P ∈ ((aliveB UB10).drop 490).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 490 2 1 (by norm_num)
    parK11_s490 parK11_s491

theorem parK11_t489 :
    ∀ P ∈ ((aliveB UB10).drop 493).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 493 2 1 (by norm_num)
    parK11_s493 parK11_s494

theorem parK11_t490 :
    ∀ P ∈ ((aliveB UB10).drop 492).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 492 3 1 (by norm_num)
    parK11_s492 parK11_t489

theorem parK11_t491 :
    ∀ P ∈ ((aliveB UB10).drop 490).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 490 5 2 (by norm_num)
    parK11_t488 parK11_t490

theorem parK11_t492 :
    ∀ P ∈ ((aliveB UB10).drop 495).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 495 2 1 (by norm_num)
    parK11_s495 parK11_s496

theorem parK11_t493 :
    ∀ P ∈ ((aliveB UB10).drop 498).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 498 2 1 (by norm_num)
    parK11_s498 parK11_s499

theorem parK11_t494 :
    ∀ P ∈ ((aliveB UB10).drop 497).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 497 3 1 (by norm_num)
    parK11_s497 parK11_t493

theorem parK11_t495 :
    ∀ P ∈ ((aliveB UB10).drop 495).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 495 5 2 (by norm_num)
    parK11_t492 parK11_t494

theorem parK11_t496 :
    ∀ P ∈ ((aliveB UB10).drop 490).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 490 10 5 (by norm_num)
    parK11_t491 parK11_t495

theorem parK11_t497 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 20 10 (by norm_num)
    parK11_t487 parK11_t496

theorem parK11_t498 :
    ∀ P ∈ ((aliveB UB10).drop 500).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 500 2 1 (by norm_num)
    parK11_s500 parK11_s501

theorem parK11_t499 :
    ∀ P ∈ ((aliveB UB10).drop 503).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 503 2 1 (by norm_num)
    parK11_s503 parK11_s504

theorem parK11_t500 :
    ∀ P ∈ ((aliveB UB10).drop 502).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 502 3 1 (by norm_num)
    parK11_s502 parK11_t499

theorem parK11_t501 :
    ∀ P ∈ ((aliveB UB10).drop 500).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 500 5 2 (by norm_num)
    parK11_t498 parK11_t500

theorem parK11_t502 :
    ∀ P ∈ ((aliveB UB10).drop 505).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 505 2 1 (by norm_num)
    parK11_s505 parK11_s506

theorem parK11_t503 :
    ∀ P ∈ ((aliveB UB10).drop 508).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 508 2 1 (by norm_num)
    parK11_s508 parK11_s509

theorem parK11_t504 :
    ∀ P ∈ ((aliveB UB10).drop 507).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 507 3 1 (by norm_num)
    parK11_s507 parK11_t503

theorem parK11_t505 :
    ∀ P ∈ ((aliveB UB10).drop 505).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 505 5 2 (by norm_num)
    parK11_t502 parK11_t504

theorem parK11_t506 :
    ∀ P ∈ ((aliveB UB10).drop 500).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 500 10 5 (by norm_num)
    parK11_t501 parK11_t505

theorem parK11_t507 :
    ∀ P ∈ ((aliveB UB10).drop 510).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 510 2 1 (by norm_num)
    parK11_s510 parK11_s511

theorem parK11_t508 :
    ∀ P ∈ ((aliveB UB10).drop 513).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 513 2 1 (by norm_num)
    parK11_s513 parK11_s514

theorem parK11_t509 :
    ∀ P ∈ ((aliveB UB10).drop 512).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 512 3 1 (by norm_num)
    parK11_s512 parK11_t508

theorem parK11_t510 :
    ∀ P ∈ ((aliveB UB10).drop 510).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 510 5 2 (by norm_num)
    parK11_t507 parK11_t509

theorem parK11_t511 :
    ∀ P ∈ ((aliveB UB10).drop 515).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 515 2 1 (by norm_num)
    parK11_s515 parK11_s516

theorem parK11_t512 :
    ∀ P ∈ ((aliveB UB10).drop 518).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 518 2 1 (by norm_num)
    parK11_s518 parK11_s519

theorem parK11_t513 :
    ∀ P ∈ ((aliveB UB10).drop 517).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 517 3 1 (by norm_num)
    parK11_s517 parK11_t512

theorem parK11_t514 :
    ∀ P ∈ ((aliveB UB10).drop 515).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 515 5 2 (by norm_num)
    parK11_t511 parK11_t513

theorem parK11_t515 :
    ∀ P ∈ ((aliveB UB10).drop 510).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 510 10 5 (by norm_num)
    parK11_t510 parK11_t514

theorem parK11_t516 :
    ∀ P ∈ ((aliveB UB10).drop 500).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 500 20 10 (by norm_num)
    parK11_t506 parK11_t515

theorem parK11_t517 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 40 20 (by norm_num)
    parK11_t497 parK11_t516

theorem parK11_t518 :
    ∀ P ∈ ((aliveB UB10).drop 520).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 520 2 1 (by norm_num)
    parK11_s520 parK11_s521

theorem parK11_t519 :
    ∀ P ∈ ((aliveB UB10).drop 523).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 523 2 1 (by norm_num)
    parK11_s523 parK11_s524

theorem parK11_t520 :
    ∀ P ∈ ((aliveB UB10).drop 522).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 522 3 1 (by norm_num)
    parK11_s522 parK11_t519

theorem parK11_t521 :
    ∀ P ∈ ((aliveB UB10).drop 520).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 520 5 2 (by norm_num)
    parK11_t518 parK11_t520

theorem parK11_t522 :
    ∀ P ∈ ((aliveB UB10).drop 525).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 525 2 1 (by norm_num)
    parK11_s525 parK11_s526

theorem parK11_t523 :
    ∀ P ∈ ((aliveB UB10).drop 528).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 528 2 1 (by norm_num)
    parK11_s528 parK11_s529

theorem parK11_t524 :
    ∀ P ∈ ((aliveB UB10).drop 527).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 527 3 1 (by norm_num)
    parK11_s527 parK11_t523

theorem parK11_t525 :
    ∀ P ∈ ((aliveB UB10).drop 525).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 525 5 2 (by norm_num)
    parK11_t522 parK11_t524

theorem parK11_t526 :
    ∀ P ∈ ((aliveB UB10).drop 520).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 520 10 5 (by norm_num)
    parK11_t521 parK11_t525

theorem parK11_t527 :
    ∀ P ∈ ((aliveB UB10).drop 530).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 530 2 1 (by norm_num)
    parK11_s530 parK11_s531

theorem parK11_t528 :
    ∀ P ∈ ((aliveB UB10).drop 533).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 533 2 1 (by norm_num)
    parK11_s533 parK11_s534

theorem parK11_t529 :
    ∀ P ∈ ((aliveB UB10).drop 532).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 532 3 1 (by norm_num)
    parK11_s532 parK11_t528

theorem parK11_t530 :
    ∀ P ∈ ((aliveB UB10).drop 530).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 530 5 2 (by norm_num)
    parK11_t527 parK11_t529

theorem parK11_t531 :
    ∀ P ∈ ((aliveB UB10).drop 535).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 535 2 1 (by norm_num)
    parK11_s535 parK11_s536

theorem parK11_t532 :
    ∀ P ∈ ((aliveB UB10).drop 538).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 538 2 1 (by norm_num)
    parK11_s538 parK11_s539

theorem parK11_t533 :
    ∀ P ∈ ((aliveB UB10).drop 537).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 537 3 1 (by norm_num)
    parK11_s537 parK11_t532

theorem parK11_t534 :
    ∀ P ∈ ((aliveB UB10).drop 535).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 535 5 2 (by norm_num)
    parK11_t531 parK11_t533

theorem parK11_t535 :
    ∀ P ∈ ((aliveB UB10).drop 530).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 530 10 5 (by norm_num)
    parK11_t530 parK11_t534

theorem parK11_t536 :
    ∀ P ∈ ((aliveB UB10).drop 520).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 520 20 10 (by norm_num)
    parK11_t526 parK11_t535

theorem parK11_t537 :
    ∀ P ∈ ((aliveB UB10).drop 540).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 540 2 1 (by norm_num)
    parK11_s540 parK11_s541

theorem parK11_t538 :
    ∀ P ∈ ((aliveB UB10).drop 543).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 543 2 1 (by norm_num)
    parK11_s543 parK11_s544

theorem parK11_t539 :
    ∀ P ∈ ((aliveB UB10).drop 542).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 542 3 1 (by norm_num)
    parK11_s542 parK11_t538

theorem parK11_t540 :
    ∀ P ∈ ((aliveB UB10).drop 540).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 540 5 2 (by norm_num)
    parK11_t537 parK11_t539

theorem parK11_t541 :
    ∀ P ∈ ((aliveB UB10).drop 545).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 545 2 1 (by norm_num)
    parK11_s545 parK11_s546

theorem parK11_t542 :
    ∀ P ∈ ((aliveB UB10).drop 548).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 548 2 1 (by norm_num)
    parK11_s548 parK11_s549

theorem parK11_t543 :
    ∀ P ∈ ((aliveB UB10).drop 547).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 547 3 1 (by norm_num)
    parK11_s547 parK11_t542

theorem parK11_t544 :
    ∀ P ∈ ((aliveB UB10).drop 545).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 545 5 2 (by norm_num)
    parK11_t541 parK11_t543

theorem parK11_t545 :
    ∀ P ∈ ((aliveB UB10).drop 540).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 540 10 5 (by norm_num)
    parK11_t540 parK11_t544

theorem parK11_t546 :
    ∀ P ∈ ((aliveB UB10).drop 550).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 550 2 1 (by norm_num)
    parK11_s550 parK11_s551

theorem parK11_t547 :
    ∀ P ∈ ((aliveB UB10).drop 553).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 553 2 1 (by norm_num)
    parK11_s553 parK11_s554

theorem parK11_t548 :
    ∀ P ∈ ((aliveB UB10).drop 552).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 552 3 1 (by norm_num)
    parK11_s552 parK11_t547

theorem parK11_t549 :
    ∀ P ∈ ((aliveB UB10).drop 550).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 550 5 2 (by norm_num)
    parK11_t546 parK11_t548

theorem parK11_t550 :
    ∀ P ∈ ((aliveB UB10).drop 555).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 555 2 1 (by norm_num)
    parK11_s555 parK11_s556

theorem parK11_t551 :
    ∀ P ∈ ((aliveB UB10).drop 558).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 558 2 1 (by norm_num)
    parK11_s558 parK11_s559

theorem parK11_t552 :
    ∀ P ∈ ((aliveB UB10).drop 557).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 557 3 1 (by norm_num)
    parK11_s557 parK11_t551

theorem parK11_t553 :
    ∀ P ∈ ((aliveB UB10).drop 555).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 555 5 2 (by norm_num)
    parK11_t550 parK11_t552

theorem parK11_t554 :
    ∀ P ∈ ((aliveB UB10).drop 550).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 550 10 5 (by norm_num)
    parK11_t549 parK11_t553

theorem parK11_t555 :
    ∀ P ∈ ((aliveB UB10).drop 540).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 540 20 10 (by norm_num)
    parK11_t545 parK11_t554

theorem parK11_t556 :
    ∀ P ∈ ((aliveB UB10).drop 520).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 520 40 20 (by norm_num)
    parK11_t536 parK11_t555

theorem parK11_t557 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 80 40 (by norm_num)
    parK11_t517 parK11_t556

theorem parK11_t558 :
    ∀ P ∈ ((aliveB UB10).drop 560).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 560 2 1 (by norm_num)
    parK11_s560 parK11_s561

theorem parK11_t559 :
    ∀ P ∈ ((aliveB UB10).drop 563).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 563 2 1 (by norm_num)
    parK11_s563 parK11_s564

theorem parK11_t560 :
    ∀ P ∈ ((aliveB UB10).drop 562).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 562 3 1 (by norm_num)
    parK11_s562 parK11_t559

theorem parK11_t561 :
    ∀ P ∈ ((aliveB UB10).drop 560).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 560 5 2 (by norm_num)
    parK11_t558 parK11_t560

theorem parK11_t562 :
    ∀ P ∈ ((aliveB UB10).drop 565).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 565 2 1 (by norm_num)
    parK11_s565 parK11_s566

theorem parK11_t563 :
    ∀ P ∈ ((aliveB UB10).drop 568).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 568 2 1 (by norm_num)
    parK11_s568 parK11_s569

theorem parK11_t564 :
    ∀ P ∈ ((aliveB UB10).drop 567).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 567 3 1 (by norm_num)
    parK11_s567 parK11_t563

theorem parK11_t565 :
    ∀ P ∈ ((aliveB UB10).drop 565).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 565 5 2 (by norm_num)
    parK11_t562 parK11_t564

theorem parK11_t566 :
    ∀ P ∈ ((aliveB UB10).drop 560).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 560 10 5 (by norm_num)
    parK11_t561 parK11_t565

theorem parK11_t567 :
    ∀ P ∈ ((aliveB UB10).drop 570).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 570 2 1 (by norm_num)
    parK11_s570 parK11_s571

theorem parK11_t568 :
    ∀ P ∈ ((aliveB UB10).drop 573).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 573 2 1 (by norm_num)
    parK11_s573 parK11_s574

theorem parK11_t569 :
    ∀ P ∈ ((aliveB UB10).drop 572).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 572 3 1 (by norm_num)
    parK11_s572 parK11_t568

theorem parK11_t570 :
    ∀ P ∈ ((aliveB UB10).drop 570).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 570 5 2 (by norm_num)
    parK11_t567 parK11_t569

theorem parK11_t571 :
    ∀ P ∈ ((aliveB UB10).drop 575).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 575 2 1 (by norm_num)
    parK11_s575 parK11_s576

theorem parK11_t572 :
    ∀ P ∈ ((aliveB UB10).drop 578).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 578 2 1 (by norm_num)
    parK11_s578 parK11_s579

theorem parK11_t573 :
    ∀ P ∈ ((aliveB UB10).drop 577).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 577 3 1 (by norm_num)
    parK11_s577 parK11_t572

theorem parK11_t574 :
    ∀ P ∈ ((aliveB UB10).drop 575).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 575 5 2 (by norm_num)
    parK11_t571 parK11_t573

theorem parK11_t575 :
    ∀ P ∈ ((aliveB UB10).drop 570).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 570 10 5 (by norm_num)
    parK11_t570 parK11_t574

theorem parK11_t576 :
    ∀ P ∈ ((aliveB UB10).drop 560).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 560 20 10 (by norm_num)
    parK11_t566 parK11_t575

theorem parK11_t577 :
    ∀ P ∈ ((aliveB UB10).drop 580).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 580 2 1 (by norm_num)
    parK11_s580 parK11_s581

theorem parK11_t578 :
    ∀ P ∈ ((aliveB UB10).drop 583).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 583 2 1 (by norm_num)
    parK11_s583 parK11_s584

theorem parK11_t579 :
    ∀ P ∈ ((aliveB UB10).drop 582).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 582 3 1 (by norm_num)
    parK11_s582 parK11_t578

theorem parK11_t580 :
    ∀ P ∈ ((aliveB UB10).drop 580).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 580 5 2 (by norm_num)
    parK11_t577 parK11_t579

theorem parK11_t581 :
    ∀ P ∈ ((aliveB UB10).drop 585).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 585 2 1 (by norm_num)
    parK11_s585 parK11_s586

theorem parK11_t582 :
    ∀ P ∈ ((aliveB UB10).drop 588).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 588 2 1 (by norm_num)
    parK11_s588 parK11_s589

theorem parK11_t583 :
    ∀ P ∈ ((aliveB UB10).drop 587).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 587 3 1 (by norm_num)
    parK11_s587 parK11_t582

theorem parK11_t584 :
    ∀ P ∈ ((aliveB UB10).drop 585).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 585 5 2 (by norm_num)
    parK11_t581 parK11_t583

theorem parK11_t585 :
    ∀ P ∈ ((aliveB UB10).drop 580).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 580 10 5 (by norm_num)
    parK11_t580 parK11_t584

theorem parK11_t586 :
    ∀ P ∈ ((aliveB UB10).drop 590).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 590 2 1 (by norm_num)
    parK11_s590 parK11_s591

theorem parK11_t587 :
    ∀ P ∈ ((aliveB UB10).drop 593).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 593 2 1 (by norm_num)
    parK11_s593 parK11_s594

theorem parK11_t588 :
    ∀ P ∈ ((aliveB UB10).drop 592).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 592 3 1 (by norm_num)
    parK11_s592 parK11_t587

theorem parK11_t589 :
    ∀ P ∈ ((aliveB UB10).drop 590).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 590 5 2 (by norm_num)
    parK11_t586 parK11_t588

theorem parK11_t590 :
    ∀ P ∈ ((aliveB UB10).drop 595).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 595 2 1 (by norm_num)
    parK11_s595 parK11_s596

theorem parK11_t591 :
    ∀ P ∈ ((aliveB UB10).drop 598).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 598 2 1 (by norm_num)
    parK11_s598 parK11_s599

theorem parK11_t592 :
    ∀ P ∈ ((aliveB UB10).drop 597).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 597 3 1 (by norm_num)
    parK11_s597 parK11_t591

theorem parK11_t593 :
    ∀ P ∈ ((aliveB UB10).drop 595).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 595 5 2 (by norm_num)
    parK11_t590 parK11_t592

theorem parK11_t594 :
    ∀ P ∈ ((aliveB UB10).drop 590).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 590 10 5 (by norm_num)
    parK11_t589 parK11_t593

theorem parK11_t595 :
    ∀ P ∈ ((aliveB UB10).drop 580).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 580 20 10 (by norm_num)
    parK11_t585 parK11_t594

theorem parK11_t596 :
    ∀ P ∈ ((aliveB UB10).drop 560).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 560 40 20 (by norm_num)
    parK11_t576 parK11_t595

theorem parK11_t597 :
    ∀ P ∈ ((aliveB UB10).drop 600).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 600 2 1 (by norm_num)
    parK11_s600 parK11_s601

theorem parK11_t598 :
    ∀ P ∈ ((aliveB UB10).drop 603).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 603 2 1 (by norm_num)
    parK11_s603 parK11_s604

theorem parK11_t599 :
    ∀ P ∈ ((aliveB UB10).drop 602).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 602 3 1 (by norm_num)
    parK11_s602 parK11_t598

theorem parK11_t600 :
    ∀ P ∈ ((aliveB UB10).drop 600).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 600 5 2 (by norm_num)
    parK11_t597 parK11_t599

theorem parK11_t601 :
    ∀ P ∈ ((aliveB UB10).drop 605).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 605 2 1 (by norm_num)
    parK11_s605 parK11_s606

theorem parK11_t602 :
    ∀ P ∈ ((aliveB UB10).drop 608).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 608 2 1 (by norm_num)
    parK11_s608 parK11_s609

theorem parK11_t603 :
    ∀ P ∈ ((aliveB UB10).drop 607).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 607 3 1 (by norm_num)
    parK11_s607 parK11_t602

theorem parK11_t604 :
    ∀ P ∈ ((aliveB UB10).drop 605).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 605 5 2 (by norm_num)
    parK11_t601 parK11_t603

theorem parK11_t605 :
    ∀ P ∈ ((aliveB UB10).drop 600).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 600 10 5 (by norm_num)
    parK11_t600 parK11_t604

theorem parK11_t606 :
    ∀ P ∈ ((aliveB UB10).drop 610).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 610 2 1 (by norm_num)
    parK11_s610 parK11_s611

theorem parK11_t607 :
    ∀ P ∈ ((aliveB UB10).drop 613).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 613 2 1 (by norm_num)
    parK11_s613 parK11_s614

theorem parK11_t608 :
    ∀ P ∈ ((aliveB UB10).drop 612).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 612 3 1 (by norm_num)
    parK11_s612 parK11_t607

theorem parK11_t609 :
    ∀ P ∈ ((aliveB UB10).drop 610).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 610 5 2 (by norm_num)
    parK11_t606 parK11_t608

theorem parK11_t610 :
    ∀ P ∈ ((aliveB UB10).drop 615).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 615 2 1 (by norm_num)
    parK11_s615 parK11_s616

theorem parK11_t611 :
    ∀ P ∈ ((aliveB UB10).drop 618).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 618 2 1 (by norm_num)
    parK11_s618 parK11_s619

theorem parK11_t612 :
    ∀ P ∈ ((aliveB UB10).drop 617).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 617 3 1 (by norm_num)
    parK11_s617 parK11_t611

theorem parK11_t613 :
    ∀ P ∈ ((aliveB UB10).drop 615).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 615 5 2 (by norm_num)
    parK11_t610 parK11_t612

theorem parK11_t614 :
    ∀ P ∈ ((aliveB UB10).drop 610).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 610 10 5 (by norm_num)
    parK11_t609 parK11_t613

theorem parK11_t615 :
    ∀ P ∈ ((aliveB UB10).drop 600).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 600 20 10 (by norm_num)
    parK11_t605 parK11_t614

theorem parK11_t616 :
    ∀ P ∈ ((aliveB UB10).drop 620).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 620 2 1 (by norm_num)
    parK11_s620 parK11_s621

theorem parK11_t617 :
    ∀ P ∈ ((aliveB UB10).drop 623).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 623 2 1 (by norm_num)
    parK11_s623 parK11_s624

theorem parK11_t618 :
    ∀ P ∈ ((aliveB UB10).drop 622).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 622 3 1 (by norm_num)
    parK11_s622 parK11_t617

theorem parK11_t619 :
    ∀ P ∈ ((aliveB UB10).drop 620).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 620 5 2 (by norm_num)
    parK11_t616 parK11_t618

theorem parK11_t620 :
    ∀ P ∈ ((aliveB UB10).drop 625).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 625 2 1 (by norm_num)
    parK11_s625 parK11_s626

theorem parK11_t621 :
    ∀ P ∈ ((aliveB UB10).drop 628).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 628 2 1 (by norm_num)
    parK11_s628 parK11_s629

theorem parK11_t622 :
    ∀ P ∈ ((aliveB UB10).drop 627).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 627 3 1 (by norm_num)
    parK11_s627 parK11_t621

theorem parK11_t623 :
    ∀ P ∈ ((aliveB UB10).drop 625).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 625 5 2 (by norm_num)
    parK11_t620 parK11_t622

theorem parK11_t624 :
    ∀ P ∈ ((aliveB UB10).drop 620).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 620 10 5 (by norm_num)
    parK11_t619 parK11_t623

theorem parK11_t625 :
    ∀ P ∈ ((aliveB UB10).drop 630).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 630 2 1 (by norm_num)
    parK11_s630 parK11_s631

theorem parK11_t626 :
    ∀ P ∈ ((aliveB UB10).drop 633).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 633 2 1 (by norm_num)
    parK11_s633 parK11_s634

theorem parK11_t627 :
    ∀ P ∈ ((aliveB UB10).drop 632).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 632 3 1 (by norm_num)
    parK11_s632 parK11_t626

theorem parK11_t628 :
    ∀ P ∈ ((aliveB UB10).drop 630).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 630 5 2 (by norm_num)
    parK11_t625 parK11_t627

theorem parK11_t629 :
    ∀ P ∈ ((aliveB UB10).drop 635).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 635 2 1 (by norm_num)
    parK11_s635 parK11_s636

theorem parK11_t630 :
    ∀ P ∈ ((aliveB UB10).drop 638).take 2,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 638 2 1 (by norm_num)
    parK11_s638 parK11_s639

theorem parK11_t631 :
    ∀ P ∈ ((aliveB UB10).drop 637).take 3,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 637 3 1 (by norm_num)
    parK11_s637 parK11_t630

theorem parK11_t632 :
    ∀ P ∈ ((aliveB UB10).drop 635).take 5,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 635 5 2 (by norm_num)
    parK11_t629 parK11_t631

theorem parK11_t633 :
    ∀ P ∈ ((aliveB UB10).drop 630).take 10,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 630 10 5 (by norm_num)
    parK11_t628 parK11_t632

theorem parK11_t634 :
    ∀ P ∈ ((aliveB UB10).drop 620).take 20,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 620 20 10 (by norm_num)
    parK11_t624 parK11_t633

theorem parK11_t635 :
    ∀ P ∈ ((aliveB UB10).drop 600).take 40,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 600 40 20 (by norm_num)
    parK11_t615 parK11_t634

theorem parK11_t636 :
    ∀ P ∈ ((aliveB UB10).drop 560).take 80,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 560 80 40 (by norm_num)
    parK11_t596 parK11_t635

theorem parK11_t637 :
    ∀ P ∈ ((aliveB UB10).drop 480).take 160,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 480 160 80 (by norm_num)
    parK11_t557 parK11_t636

theorem parK11_t638 :
    ∀ P ∈ ((aliveB UB10).drop 320).take 320,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 320 320 160 (by norm_num)
    parK11_t478 parK11_t637

theorem parK11_t639 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 640,
      ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 640 320 (by norm_num)
    parK11_t319 parK11_t638

theorem parK11 :
    ∀ P ∈ aliveB UB10, ParentGood (13 / 50 : ℚ) 10 (by norm_num) UB11 P :=
  forall_of_slice _ 640 (by decide +kernel) parK11_t639

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
