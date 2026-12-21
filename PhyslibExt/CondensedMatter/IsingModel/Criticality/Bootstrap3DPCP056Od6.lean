/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP056Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp056_od6_s0_0 :
    pcp056_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_1 :
    pcp056_odBoxOk 6
      ⟨113, 114, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_2 :
    pcp056_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_3 :
    pcp056_odBoxOk 6
      ⟨229, 230, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_4 :
    pcp056_odBoxOk 6
      ⟨460, 461, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_5 :
    pcp056_odBoxOk 6
      ⟨461, 462, 64, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_6 :
    pcp056_odBoxOk 6
      ⟨1848, 1849, 256, 47, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s0_7 :
    pcp056_odBoxOk 6
      ⟨3698, 3699, 512, 47, 15, 4, true⟩ = true := by
  decide +kernel
def pcp056_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 13, 4, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 13, 1, true⟩,
   ⟨460, 461, 64, 41, 13, 1, true⟩, ⟨461, 462, 64, 41, 13, 4, true⟩,
   ⟨1848, 1849, 256, 47, 13, 4, true⟩, ⟨3698, 3699, 512, 47, 15, 4, true⟩]
theorem pcp056_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 6 48 1 3699 512 112 16 pcp056_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od6_s0 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 6
        112 16 3699 512) :=
  pcp056_oddSeg 6 112 16 (by decide) 3699 512 (by decide)
    pcp056_od6_s0_boxes rfl pcp056_od6_s0_ok

theorem pcp056_od6_s1_0 :
    pcp056_odBoxOk 6
      ⟨3819, 3821, 512, 47, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_1 :
    pcp056_odBoxOk 6
      ⟨3821, 3825, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_2 :
    pcp056_odBoxOk 6
      ⟨3825, 3833, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_3 :
    pcp056_odBoxOk 6
      ⟨3833, 3849, 512, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_4 :
    pcp056_odBoxOk 6
      ⟨3849, 3865, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_5 :
    pcp056_odBoxOk 6
      ⟨3865, 3881, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_6 :
    pcp056_odBoxOk 6
      ⟨3881, 3897, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_7 :
    pcp056_odBoxOk 6
      ⟨3897, 3913, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_8 :
    pcp056_odBoxOk 6
      ⟨3913, 3945, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_9 :
    pcp056_odBoxOk 6
      ⟨3945, 3977, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_10 :
    pcp056_odBoxOk 6
      ⟨3977, 4009, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_11 :
    pcp056_odBoxOk 6
      ⟨4009, 4041, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_12 :
    pcp056_odBoxOk 6
      ⟨4041, 4073, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_13 :
    pcp056_odBoxOk 6
      ⟨4073, 4105, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_14 :
    pcp056_odBoxOk 6
      ⟨4105, 4169, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_15 :
    pcp056_odBoxOk 6
      ⟨4169, 4233, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_16 :
    pcp056_odBoxOk 6
      ⟨4233, 4297, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_17 :
    pcp056_odBoxOk 6
      ⟨4297, 4361, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_18 :
    pcp056_odBoxOk 6
      ⟨4361, 4425, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_19 :
    pcp056_odBoxOk 6
      ⟨4425, 4489, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_20 :
    pcp056_odBoxOk 6
      ⟨4489, 4553, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_21 :
    pcp056_odBoxOk 6
      ⟨4553, 4681, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_22 :
    pcp056_odBoxOk 6
      ⟨4681, 4809, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_23 :
    pcp056_odBoxOk 6
      ⟨4809, 4937, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_24 :
    pcp056_odBoxOk 6
      ⟨4937, 5065, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_25 :
    pcp056_odBoxOk 6
      ⟨5065, 5193, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_26 :
    pcp056_odBoxOk 6
      ⟨5193, 5321, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_27 :
    pcp056_odBoxOk 6
      ⟨5321, 5449, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_28 :
    pcp056_odBoxOk 6
      ⟨5449, 5577, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_29 :
    pcp056_odBoxOk 6
      ⟨5577, 5833, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_30 :
    pcp056_odBoxOk 6
      ⟨5833, 6089, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_31 :
    pcp056_odBoxOk 6
      ⟨6089, 6345, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_32 :
    pcp056_odBoxOk 6
      ⟨6345, 6601, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_33 :
    pcp056_odBoxOk 6
      ⟨6601, 6857, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_34 :
    pcp056_odBoxOk 6
      ⟨6857, 7113, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_35 :
    pcp056_odBoxOk 6
      ⟨7113, 7369, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_36 :
    pcp056_odBoxOk 6
      ⟨7369, 7881, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_37 :
    pcp056_odBoxOk 6
      ⟨7881, 8393, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_38 :
    pcp056_odBoxOk 6
      ⟨8393, 8905, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_39 :
    pcp056_odBoxOk 6
      ⟨8905, 9417, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_40 :
    pcp056_odBoxOk 6
      ⟨9417, 9929, 512, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_41 :
    pcp056_odBoxOk 6
      ⟨9929, 10441, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_42 :
    pcp056_odBoxOk 6
      ⟨10441, 10953, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_43 :
    pcp056_odBoxOk 6
      ⟨10953, 11977, 512, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_44 :
    pcp056_odBoxOk 6
      ⟨11977, 13001, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_45 :
    pcp056_odBoxOk 6
      ⟨13001, 14025, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_46 :
    pcp056_odBoxOk 6
      ⟨14025, 15049, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_47 :
    pcp056_odBoxOk 6
      ⟨15049, 16073, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_48 :
    pcp056_odBoxOk 6
      ⟨16073, 17097, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_49 :
    pcp056_odBoxOk 6
      ⟨17097, 18121, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_50 :
    pcp056_odBoxOk 6
      ⟨18121, 20169, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_51 :
    pcp056_odBoxOk 6
      ⟨20169, 22217, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_52 :
    pcp056_odBoxOk 6
      ⟨22217, 24265, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od6_s1_53 :
    pcp056_odBoxOk 6
      ⟨24265, 24576, 512, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp056_od6_s1_boxes : List OddFastBox :=
  [⟨3819, 3821, 512, 47, 14, 1, true⟩, ⟨3821, 3825, 512, 41, 13, 1, true⟩,
   ⟨3825, 3833, 512, 41, 13, 1, true⟩, ⟨3833, 3849, 512, 41, 14, 1, true⟩,
   ⟨3849, 3865, 512, 41, 12, 1, false⟩, ⟨3865, 3881, 512, 41, 11, 1, false⟩,
   ⟨3881, 3897, 512, 41, 10, 1, false⟩, ⟨3897, 3913, 512, 41, 10, 1, false⟩,
   ⟨3913, 3945, 512, 41, 11, 1, false⟩, ⟨3945, 3977, 512, 41, 10, 1, false⟩,
   ⟨3977, 4009, 512, 41, 9, 1, false⟩, ⟨4009, 4041, 512, 41, 9, 1, false⟩,
   ⟨4041, 4073, 512, 41, 9, 1, false⟩, ⟨4073, 4105, 512, 41, 8, 1, false⟩,
   ⟨4105, 4169, 512, 40, 10, 1, false⟩, ⟨4169, 4233, 512, 40, 9, 1, false⟩,
   ⟨4233, 4297, 512, 40, 8, 1, false⟩, ⟨4297, 4361, 512, 40, 8, 1, false⟩,
   ⟨4361, 4425, 512, 40, 8, 1, false⟩, ⟨4425, 4489, 512, 40, 7, 1, false⟩,
   ⟨4489, 4553, 512, 40, 7, 1, false⟩, ⟨4553, 4681, 512, 40, 10, 1, false⟩,
   ⟨4681, 4809, 512, 39, 8, 1, false⟩, ⟨4809, 4937, 512, 39, 7, 1, false⟩,
   ⟨4937, 5065, 512, 39, 7, 1, false⟩, ⟨5065, 5193, 512, 39, 7, 1, false⟩,
   ⟨5193, 5321, 512, 38, 6, 1, false⟩, ⟨5321, 5449, 512, 38, 6, 1, false⟩,
   ⟨5449, 5577, 512, 38, 6, 1, false⟩, ⟨5577, 5833, 512, 38, 8, 1, false⟩,
   ⟨5833, 6089, 512, 37, 7, 1, false⟩, ⟨6089, 6345, 512, 37, 6, 1, false⟩,
   ⟨6345, 6601, 512, 36, 6, 1, false⟩, ⟨6601, 6857, 512, 36, 6, 1, false⟩,
   ⟨6857, 7113, 512, 35, 5, 1, false⟩, ⟨7113, 7369, 512, 35, 5, 1, false⟩,
   ⟨7369, 7881, 512, 34, 8, 1, false⟩, ⟨7881, 8393, 512, 33, 6, 1, false⟩,
   ⟨8393, 8905, 512, 32, 6, 1, false⟩, ⟨8905, 9417, 512, 31, 5, 1, false⟩,
   ⟨9417, 9929, 512, 30, 8, 0, false⟩, ⟨9929, 10441, 512, 29, 6, 0, false⟩,
   ⟨10441, 10953, 512, 28, 5, 0, false⟩, ⟨10953, 11977, 512, 27, 7, 1, false⟩,
   ⟨11977, 13001, 512, 25, 6, 0, false⟩, ⟨13001, 14025, 512, 23, 6, 0, false⟩,
   ⟨14025, 15049, 512, 21, 5, 0, false⟩, ⟨15049, 16073, 512, 19, 5, 0, false⟩,
   ⟨16073, 17097, 512, 17, 5, 0, false⟩, ⟨17097, 18121, 512, 15, 4, 0, false⟩,
   ⟨18121, 20169, 512, 13, 7, 0, false⟩, ⟨20169, 22217, 512, 9, 6, 0, false⟩,
   ⟨22217, 24265, 512, 5, 4, 0, false⟩, ⟨24265, 24576, 512, 1, 1, 0, false⟩]
theorem pcp056_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 6 48 1 24576 512 3819 512 pcp056_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od6_s1_53 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od6_s1 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 6
        3819 512 24576 512) :=
  pcp056_oddSeg 6 3819 512 (by decide) 24576 512 (by decide)
    pcp056_od6_s1_boxes rfl pcp056_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
