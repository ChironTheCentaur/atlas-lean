/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP009Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp009_od2_s0_0 :
    pcp009_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od2_s0_1 :
    pcp009_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od2_s0_2 :
    pcp009_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp009_od2_s0_3 :
    pcp009_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od2_s0_4 :
    pcp009_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp009_od2_s0_5 :
    pcp009_odBoxOk 2
      ⟨207, 208, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp009_od2_s0_6 :
    pcp009_odBoxOk 2
      ⟨3328, 3329, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp009_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨207, 208, 64, 45, 15, 4, true⟩, ⟨3328, 3329, 1024, 51, 15, 4, true⟩]
theorem pcp009_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 2 48 1 3329 1024 48 16 pcp009_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp009_od2_s0 :
    OnRect 1027 1030 2500 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp009_alpha 48 1 2
        48 16 3329 1024) :=
  pcp009_oddSeg 2 48 16 (by decide) 3329 1024 (by decide)
    pcp009_od2_s0_boxes rfl pcp009_od2_s0_ok

theorem pcp009_od2_s1_0 :
    pcp009_odBoxOk 2
      ⟨4929, 4931, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_1 :
    pcp009_odBoxOk 2
      ⟨4931, 4935, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_2 :
    pcp009_odBoxOk 2
      ⟨4935, 4943, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_3 :
    pcp009_odBoxOk 2
      ⟨4943, 4959, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_4 :
    pcp009_odBoxOk 2
      ⟨4959, 4991, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_5 :
    pcp009_odBoxOk 2
      ⟨4991, 5023, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_6 :
    pcp009_odBoxOk 2
      ⟨5023, 5055, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_7 :
    pcp009_odBoxOk 2
      ⟨5055, 5119, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_8 :
    pcp009_odBoxOk 2
      ⟨5119, 5183, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_9 :
    pcp009_odBoxOk 2
      ⟨5183, 5247, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_10 :
    pcp009_odBoxOk 2
      ⟨5247, 5311, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_11 :
    pcp009_odBoxOk 2
      ⟨5311, 5375, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_12 :
    pcp009_odBoxOk 2
      ⟨5375, 5439, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_13 :
    pcp009_odBoxOk 2
      ⟨5439, 5503, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_14 :
    pcp009_odBoxOk 2
      ⟨5503, 5631, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_15 :
    pcp009_odBoxOk 2
      ⟨5631, 5759, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_16 :
    pcp009_odBoxOk 2
      ⟨5759, 5887, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_17 :
    pcp009_odBoxOk 2
      ⟨5887, 6015, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_18 :
    pcp009_odBoxOk 2
      ⟨6015, 6143, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_19 :
    pcp009_odBoxOk 2
      ⟨6143, 6271, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_20 :
    pcp009_odBoxOk 2
      ⟨6271, 6399, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_21 :
    pcp009_odBoxOk 2
      ⟨6399, 6527, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_22 :
    pcp009_odBoxOk 2
      ⟨6527, 6655, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_23 :
    pcp009_odBoxOk 2
      ⟨6655, 6911, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_24 :
    pcp009_odBoxOk 2
      ⟨6911, 7167, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_25 :
    pcp009_odBoxOk 2
      ⟨7167, 7423, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_26 :
    pcp009_odBoxOk 2
      ⟨7423, 7679, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_27 :
    pcp009_odBoxOk 2
      ⟨7679, 7935, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_28 :
    pcp009_odBoxOk 2
      ⟨7935, 8191, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_29 :
    pcp009_odBoxOk 2
      ⟨8191, 8447, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_30 :
    pcp009_odBoxOk 2
      ⟨8447, 8703, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_31 :
    pcp009_odBoxOk 2
      ⟨8703, 8959, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_32 :
    pcp009_odBoxOk 2
      ⟨8959, 9215, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_33 :
    pcp009_odBoxOk 2
      ⟨9215, 9471, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_34 :
    pcp009_odBoxOk 2
      ⟨9471, 9727, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_35 :
    pcp009_odBoxOk 2
      ⟨9727, 9983, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_36 :
    pcp009_odBoxOk 2
      ⟨9983, 10495, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_37 :
    pcp009_odBoxOk 2
      ⟨10495, 11007, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_38 :
    pcp009_odBoxOk 2
      ⟨11007, 11519, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_39 :
    pcp009_odBoxOk 2
      ⟨11519, 12031, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_40 :
    pcp009_odBoxOk 2
      ⟨12031, 12543, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_41 :
    pcp009_odBoxOk 2
      ⟨12543, 13055, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_42 :
    pcp009_odBoxOk 2
      ⟨13055, 13567, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_43 :
    pcp009_odBoxOk 2
      ⟨13567, 14079, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_44 :
    pcp009_odBoxOk 2
      ⟨14079, 14591, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_45 :
    pcp009_odBoxOk 2
      ⟨14591, 15103, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_46 :
    pcp009_odBoxOk 2
      ⟨15103, 15615, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_47 :
    pcp009_odBoxOk 2
      ⟨15615, 16127, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_48 :
    pcp009_odBoxOk 2
      ⟨16127, 16639, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_49 :
    pcp009_odBoxOk 2
      ⟨16639, 17663, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_50 :
    pcp009_odBoxOk 2
      ⟨17663, 18687, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_51 :
    pcp009_odBoxOk 2
      ⟨18687, 19711, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_52 :
    pcp009_odBoxOk 2
      ⟨19711, 20735, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_53 :
    pcp009_odBoxOk 2
      ⟨20735, 21759, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_54 :
    pcp009_odBoxOk 2
      ⟨21759, 22783, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_55 :
    pcp009_odBoxOk 2
      ⟨22783, 23807, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_56 :
    pcp009_odBoxOk 2
      ⟨23807, 24831, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_57 :
    pcp009_odBoxOk 2
      ⟨24831, 25855, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_58 :
    pcp009_odBoxOk 2
      ⟨25855, 26879, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_59 :
    pcp009_odBoxOk 2
      ⟨26879, 27903, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_60 :
    pcp009_odBoxOk 2
      ⟨27903, 29951, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_61 :
    pcp009_odBoxOk 2
      ⟨29951, 31999, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_62 :
    pcp009_odBoxOk 2
      ⟨31999, 34047, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_63 :
    pcp009_odBoxOk 2
      ⟨34047, 36095, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_64 :
    pcp009_odBoxOk 2
      ⟨36095, 38143, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_65 :
    pcp009_odBoxOk 2
      ⟨38143, 40191, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_66 :
    pcp009_odBoxOk 2
      ⟨40191, 42239, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_67 :
    pcp009_odBoxOk 2
      ⟨42239, 44287, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_68 :
    pcp009_odBoxOk 2
      ⟨44287, 46335, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp009_od2_s1_69 :
    pcp009_odBoxOk 2
      ⟨46335, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp009_od2_s1_boxes : List OddFastBox :=
  [⟨4929, 4931, 1024, 50, 13, 1, false⟩, ⟨4931, 4935, 1024, 50, 13, 1, false⟩,
   ⟨4935, 4943, 1024, 44, 13, 1, false⟩, ⟨4943, 4959, 1024, 44, 13, 1, false⟩,
   ⟨4959, 4991, 1024, 44, 13, 1, false⟩, ⟨4991, 5023, 1024, 44, 11, 1, false⟩,
   ⟨5023, 5055, 1024, 44, 11, 1, false⟩, ⟨5055, 5119, 1024, 44, 13, 1, false⟩,
   ⟨5119, 5183, 1024, 44, 11, 1, false⟩, ⟨5183, 5247, 1024, 43, 11, 1, false⟩,
   ⟨5247, 5311, 1024, 43, 10, 1, false⟩, ⟨5311, 5375, 1024, 43, 9, 1, false⟩,
   ⟨5375, 5439, 1024, 43, 9, 1, false⟩, ⟨5439, 5503, 1024, 43, 9, 1, false⟩,
   ⟨5503, 5631, 1024, 43, 11, 1, false⟩, ⟨5631, 5759, 1024, 43, 9, 1, false⟩,
   ⟨5759, 5887, 1024, 43, 9, 1, false⟩, ⟨5887, 6015, 1024, 43, 9, 1, false⟩,
   ⟨6015, 6143, 1024, 43, 8, 1, false⟩, ⟨6143, 6271, 1024, 43, 8, 1, false⟩,
   ⟨6271, 6399, 1024, 42, 7, 1, false⟩, ⟨6399, 6527, 1024, 42, 7, 1, false⟩,
   ⟨6527, 6655, 1024, 42, 7, 1, false⟩, ⟨6655, 6911, 1024, 42, 9, 1, false⟩,
   ⟨6911, 7167, 1024, 42, 8, 1, false⟩, ⟨7167, 7423, 1024, 42, 7, 1, false⟩,
   ⟨7423, 7679, 1024, 41, 7, 1, false⟩, ⟨7679, 7935, 1024, 41, 7, 1, false⟩,
   ⟨7935, 8191, 1024, 41, 7, 1, false⟩, ⟨8191, 8447, 1024, 41, 7, 1, false⟩,
   ⟨8447, 8703, 1024, 40, 6, 1, false⟩, ⟨8703, 8959, 1024, 40, 6, 1, false⟩,
   ⟨8959, 9215, 1024, 40, 6, 1, false⟩, ⟨9215, 9471, 1024, 40, 5, 1, false⟩,
   ⟨9471, 9727, 1024, 39, 5, 1, false⟩, ⟨9727, 9983, 1024, 39, 5, 1, false⟩,
   ⟨9983, 10495, 1024, 39, 9, 1, false⟩, ⟨10495, 11007, 1024, 38, 7, 1, false⟩,
   ⟨11007, 11519, 1024, 38, 7, 1, false⟩, ⟨11519, 12031, 1024, 37, 6, 1, false⟩,
   ⟨12031, 12543, 1024, 37, 6, 1, false⟩, ⟨12543, 13055, 1024, 36, 5, 1, false⟩,
   ⟨13055, 13567, 1024, 36, 5, 1, false⟩, ⟨13567, 14079, 1024, 35, 5, 1, false⟩,
   ⟨14079, 14591, 1024, 35, 5, 1, false⟩, ⟨14591, 15103, 1024, 34, 5, 1, false⟩,
   ⟨15103, 15615, 1024, 34, 5, 1, false⟩, ⟨15615, 16127, 1024, 33, 5, 1, false⟩,
   ⟨16127, 16639, 1024, 33, 4, 1, false⟩, ⟨16639, 17663, 1024, 32, 7, 1, false⟩,
   ⟨17663, 18687, 1024, 31, 6, 1, false⟩, ⟨18687, 19711, 1024, 30, 5, 1, false⟩,
   ⟨19711, 20735, 1024, 29, 5, 1, false⟩, ⟨20735, 21759, 1024, 28, 6, 0, false⟩,
   ⟨21759, 22783, 1024, 27, 5, 0, false⟩, ⟨22783, 23807, 1024, 26, 5, 0, false⟩,
   ⟨23807, 24831, 1024, 25, 5, 0, false⟩, ⟨24831, 25855, 1024, 24, 4, 0, false⟩,
   ⟨25855, 26879, 1024, 23, 4, 0, false⟩, ⟨26879, 27903, 1024, 22, 4, 0, false⟩,
   ⟨27903, 29951, 1024, 21, 7, 1, false⟩, ⟨29951, 31999, 1024, 19, 6, 0, false⟩,
   ⟨31999, 34047, 1024, 17, 5, 0, false⟩, ⟨34047, 36095, 1024, 15, 5, 0, false⟩,
   ⟨36095, 38143, 1024, 13, 5, 0, false⟩, ⟨38143, 40191, 1024, 11, 5, 0, false⟩,
   ⟨40191, 42239, 1024, 9, 4, 0, false⟩, ⟨42239, 44287, 1024, 7, 4, 0, false⟩,
   ⟨44287, 46335, 1024, 5, 4, 0, false⟩, ⟨46335, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp009_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp009_pPos pcp009_pNeg pcp009_pPosCol pcp009_pNegCol
      1027 1030 2500 2520 2000 2 48 1 49152 1024 4929 1024 pcp009_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp009_od2_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp009_od2_s1 :
    OnRect 1027 1030 2500 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp009_alpha 48 1 2
        4929 1024 49152 1024) :=
  pcp009_oddSeg 2 4929 1024 (by decide) 49152 1024 (by decide)
    pcp009_od2_s1_boxes rfl pcp009_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
