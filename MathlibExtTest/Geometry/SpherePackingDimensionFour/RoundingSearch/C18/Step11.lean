/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step11_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step11_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18.Step11_2

/-! The step to level 11: every parent of level 10 is good. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem parK11_t1 :
    ∀ P ∈ ((aliveB UB10).drop 1).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 1 2 1 (by norm_num)
    parK11_s1 parK11_s2

theorem parK11_t2 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 3 1 (by norm_num)
    parK11_s0 parK11_t1

theorem parK11_t3 :
    ∀ P ∈ ((aliveB UB10).drop 4).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 4 2 1 (by norm_num)
    parK11_s4 parK11_s5

theorem parK11_t4 :
    ∀ P ∈ ((aliveB UB10).drop 3).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 3 3 1 (by norm_num)
    parK11_s3 parK11_t3

theorem parK11_t5 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 6,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 6 3 (by norm_num)
    parK11_t2 parK11_t4

theorem parK11_t6 :
    ∀ P ∈ ((aliveB UB10).drop 7).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 7 2 1 (by norm_num)
    parK11_s7 parK11_s8

theorem parK11_t7 :
    ∀ P ∈ ((aliveB UB10).drop 6).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 6 3 1 (by norm_num)
    parK11_s6 parK11_t6

theorem parK11_t8 :
    ∀ P ∈ ((aliveB UB10).drop 9).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 9 2 1 (by norm_num)
    parK11_s9 parK11_s10

theorem parK11_t9 :
    ∀ P ∈ ((aliveB UB10).drop 11).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 11 2 1 (by norm_num)
    parK11_s11 parK11_s12

theorem parK11_t10 :
    ∀ P ∈ ((aliveB UB10).drop 9).take 4,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 9 4 2 (by norm_num)
    parK11_t8 parK11_t9

theorem parK11_t11 :
    ∀ P ∈ ((aliveB UB10).drop 6).take 7,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 6 7 3 (by norm_num)
    parK11_t7 parK11_t10

theorem parK11_t12 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 13,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 13 6 (by norm_num)
    parK11_t5 parK11_t11

theorem parK11_t13 :
    ∀ P ∈ ((aliveB UB10).drop 14).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 14 2 1 (by norm_num)
    parK11_s14 parK11_s15

theorem parK11_t14 :
    ∀ P ∈ ((aliveB UB10).drop 13).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 13 3 1 (by norm_num)
    parK11_s13 parK11_t13

theorem parK11_t15 :
    ∀ P ∈ ((aliveB UB10).drop 17).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 17 2 1 (by norm_num)
    parK11_s17 parK11_s18

theorem parK11_t16 :
    ∀ P ∈ ((aliveB UB10).drop 16).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 16 3 1 (by norm_num)
    parK11_s16 parK11_t15

theorem parK11_t17 :
    ∀ P ∈ ((aliveB UB10).drop 13).take 6,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 13 6 3 (by norm_num)
    parK11_t14 parK11_t16

theorem parK11_t18 :
    ∀ P ∈ ((aliveB UB10).drop 20).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 20 2 1 (by norm_num)
    parK11_s20 parK11_s21

theorem parK11_t19 :
    ∀ P ∈ ((aliveB UB10).drop 19).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 19 3 1 (by norm_num)
    parK11_s19 parK11_t18

theorem parK11_t20 :
    ∀ P ∈ ((aliveB UB10).drop 22).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 22 2 1 (by norm_num)
    parK11_s22 parK11_s23

theorem parK11_t21 :
    ∀ P ∈ ((aliveB UB10).drop 24).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 24 2 1 (by norm_num)
    parK11_s24 parK11_s25

theorem parK11_t22 :
    ∀ P ∈ ((aliveB UB10).drop 22).take 4,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 22 4 2 (by norm_num)
    parK11_t20 parK11_t21

theorem parK11_t23 :
    ∀ P ∈ ((aliveB UB10).drop 19).take 7,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 19 7 3 (by norm_num)
    parK11_t19 parK11_t22

theorem parK11_t24 :
    ∀ P ∈ ((aliveB UB10).drop 13).take 13,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 13 13 6 (by norm_num)
    parK11_t17 parK11_t23

theorem parK11_t25 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 26,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 26 13 (by norm_num)
    parK11_t12 parK11_t24

theorem parK11_t26 :
    ∀ P ∈ ((aliveB UB10).drop 27).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 27 2 1 (by norm_num)
    parK11_s27 parK11_s28

theorem parK11_t27 :
    ∀ P ∈ ((aliveB UB10).drop 26).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 26 3 1 (by norm_num)
    parK11_s26 parK11_t26

theorem parK11_t28 :
    ∀ P ∈ ((aliveB UB10).drop 30).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 30 2 1 (by norm_num)
    parK11_s30 parK11_s31

theorem parK11_t29 :
    ∀ P ∈ ((aliveB UB10).drop 29).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 29 3 1 (by norm_num)
    parK11_s29 parK11_t28

theorem parK11_t30 :
    ∀ P ∈ ((aliveB UB10).drop 26).take 6,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 26 6 3 (by norm_num)
    parK11_t27 parK11_t29

theorem parK11_t31 :
    ∀ P ∈ ((aliveB UB10).drop 33).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 33 2 1 (by norm_num)
    parK11_s33 parK11_s34

theorem parK11_t32 :
    ∀ P ∈ ((aliveB UB10).drop 32).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 32 3 1 (by norm_num)
    parK11_s32 parK11_t31

theorem parK11_t33 :
    ∀ P ∈ ((aliveB UB10).drop 35).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 35 2 1 (by norm_num)
    parK11_s35 parK11_s36

theorem parK11_t34 :
    ∀ P ∈ ((aliveB UB10).drop 37).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 37 2 1 (by norm_num)
    parK11_s37 parK11_s38

theorem parK11_t35 :
    ∀ P ∈ ((aliveB UB10).drop 35).take 4,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 35 4 2 (by norm_num)
    parK11_t33 parK11_t34

theorem parK11_t36 :
    ∀ P ∈ ((aliveB UB10).drop 32).take 7,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 32 7 3 (by norm_num)
    parK11_t32 parK11_t35

theorem parK11_t37 :
    ∀ P ∈ ((aliveB UB10).drop 26).take 13,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 26 13 6 (by norm_num)
    parK11_t30 parK11_t36

theorem parK11_t38 :
    ∀ P ∈ ((aliveB UB10).drop 40).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 40 2 1 (by norm_num)
    parK11_s40 parK11_s41

theorem parK11_t39 :
    ∀ P ∈ ((aliveB UB10).drop 39).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 39 3 1 (by norm_num)
    parK11_s39 parK11_t38

theorem parK11_t40 :
    ∀ P ∈ ((aliveB UB10).drop 43).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 43 2 1 (by norm_num)
    parK11_s43 parK11_s44

theorem parK11_t41 :
    ∀ P ∈ ((aliveB UB10).drop 42).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 42 3 1 (by norm_num)
    parK11_s42 parK11_t40

theorem parK11_t42 :
    ∀ P ∈ ((aliveB UB10).drop 39).take 6,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 39 6 3 (by norm_num)
    parK11_t39 parK11_t41

theorem parK11_t43 :
    ∀ P ∈ ((aliveB UB10).drop 46).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 46 2 1 (by norm_num)
    parK11_s46 parK11_s47

theorem parK11_t44 :
    ∀ P ∈ ((aliveB UB10).drop 45).take 3,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 45 3 1 (by norm_num)
    parK11_s45 parK11_t43

theorem parK11_t45 :
    ∀ P ∈ ((aliveB UB10).drop 48).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 48 2 1 (by norm_num)
    parK11_s48 parK11_s49

theorem parK11_t46 :
    ∀ P ∈ ((aliveB UB10).drop 50).take 2,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 50 2 1 (by norm_num)
    parK11_s50 parK11_s51

theorem parK11_t47 :
    ∀ P ∈ ((aliveB UB10).drop 48).take 4,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 48 4 2 (by norm_num)
    parK11_t45 parK11_t46

theorem parK11_t48 :
    ∀ P ∈ ((aliveB UB10).drop 45).take 7,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 45 7 3 (by norm_num)
    parK11_t44 parK11_t47

theorem parK11_t49 :
    ∀ P ∈ ((aliveB UB10).drop 39).take 13,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 39 13 6 (by norm_num)
    parK11_t42 parK11_t48

theorem parK11_t50 :
    ∀ P ∈ ((aliveB UB10).drop 26).take 26,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 26 26 13 (by norm_num)
    parK11_t37 parK11_t49

theorem parK11_t51 :
    ∀ P ∈ ((aliveB UB10).drop 0).take 52,
      ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_slice_split _ 0 52 26 (by norm_num)
    parK11_t25 parK11_t50

theorem parK11 :
    ∀ P ∈ aliveB UB10, ParentGood (18 / 100 : ℚ) 10 (by norm_num) UB11 P :=
  forall_of_slice _ 52 (by decide +kernel) parK11_t51

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C18
