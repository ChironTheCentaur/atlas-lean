/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_0
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_1
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_2
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_3
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_4
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_5
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_6
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_7
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_8
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_9
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_10
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_11
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_12
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_13
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_14
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_15
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_16
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_17
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_18
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_19
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_20
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_21
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_22
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_23
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_24
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_25
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_26
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_27
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_28
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_29
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_30
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_31
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_32
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_33
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_34
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_35
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_36
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_37
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_38
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_39
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_40
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_41
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_42
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_43
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_44
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_45
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Lag11_46

/-! Every matrix of level 11 is valid, with a Lagrangian discard if discarded. -/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

theorem lagK11 : LagGood (13 / 50 : ℚ) 11 UB11 := by
  refine lagGood_flatten fun C hC => ?_
  simp only [UBC11, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [lagK11_c0, lagK11_c1, lagK11_c2, lagK11_c3, lagK11_c4, lagK11_c5, lagK11_c6, lagK11_c7,
    lagK11_c8, lagK11_c9, lagK11_c10, lagK11_c11, lagK11_c12, lagK11_c13, lagK11_c14, lagK11_c15,
    lagK11_c16, lagK11_c17, lagK11_c18, lagK11_c19, lagK11_c20, lagK11_c21, lagK11_c22,
    lagK11_c23, lagK11_c24, lagK11_c25, lagK11_c26, lagK11_c27, lagK11_c28, lagK11_c29,
    lagK11_c30, lagK11_c31, lagK11_c32, lagK11_c33, lagK11_c34, lagK11_c35, lagK11_c36,
    lagK11_c37, lagK11_c38, lagK11_c39, lagK11_c40, lagK11_c41, lagK11_c42, lagK11_c43,
    lagK11_c44, lagK11_c45, lagK11_c46]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
