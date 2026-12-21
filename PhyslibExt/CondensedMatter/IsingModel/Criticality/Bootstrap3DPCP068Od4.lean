/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP068Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[2499/2000,1257/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp068_od4_s0_0 :
    pcp068_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_1 :
    pcp068_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_2 :
    pcp068_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_3 :
    pcp068_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_4 :
    pcp068_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_5 :
    pcp068_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_6 :
    pcp068_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_7 :
    pcp068_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_8 :
    pcp068_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_9 :
    pcp068_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_10 :
    pcp068_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_11 :
    pcp068_odBoxOk 4
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_12 :
    pcp068_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_13 :
    pcp068_odBoxOk 4
      ⟨183, 184, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_14 :
    pcp068_odBoxOk 4
      ⟨184, 185, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_15 :
    pcp068_odBoxOk 4
      ⟨370, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_16 :
    pcp068_odBoxOk 4
      ⟨371, 372, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_17 :
    pcp068_odBoxOk 4
      ⟨372, 373, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_18 :
    pcp068_odBoxOk 4
      ⟨373, 374, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_19 :
    pcp068_odBoxOk 4
      ⟨748, 749, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_20 :
    pcp068_odBoxOk 4
      ⟨749, 750, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_21 :
    pcp068_odBoxOk 4
      ⟨1500, 1501, 256, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_22 :
    pcp068_odBoxOk 4
      ⟨1501, 1502, 256, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_23 :
    pcp068_odBoxOk 4
      ⟨3004, 3005, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s0_24 :
    pcp068_odBoxOk 4
      ⟨6010, 6011, 1024, 49, 19, 2, false⟩ = true := by
  decide +kernel
def pcp068_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 12, 4, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩,
   ⟨85, 86, 16, 43, 10, 1, true⟩, ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩,
   ⟨176, 177, 32, 43, 10, 1, false⟩, ⟨177, 178, 32, 43, 10, 1, false⟩,
   ⟨178, 179, 32, 43, 10, 1, false⟩, ⟨179, 180, 32, 43, 11, 1, false⟩,
   ⟨180, 181, 32, 43, 11, 1, false⟩, ⟨181, 182, 32, 43, 11, 1, false⟩,
   ⟨182, 183, 32, 43, 11, 1, false⟩, ⟨183, 184, 32, 43, 12, 1, false⟩,
   ⟨184, 185, 32, 43, 13, 1, false⟩, ⟨370, 371, 64, 43, 12, 1, false⟩,
   ⟨371, 372, 64, 43, 13, 1, false⟩, ⟨372, 373, 64, 43, 13, 1, false⟩,
   ⟨373, 374, 64, 43, 15, 1, false⟩, ⟨748, 749, 128, 43, 14, 1, false⟩,
   ⟨749, 750, 128, 43, 16, 1, false⟩, ⟨1500, 1501, 256, 49, 17, 1, false⟩,
   ⟨1501, 1502, 256, 49, 16, 2, false⟩, ⟨3004, 3005, 512, 49, 17, 2, false⟩,
   ⟨6010, 6011, 1024, 49, 19, 2, false⟩]
theorem pcp068_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 4 48 1 6011 1024 40 8 pcp068_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp068_od4_s0 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 4
        40 8 6011 1024) :=
  pcp068_oddSeg 4 40 8 (by decide) 6011 1024 (by decide)
    pcp068_od4_s0_boxes rfl pcp068_od4_s0_ok

theorem pcp068_od4_s1_0 :
    pcp068_odBoxOk 4
      ⟨6043, 6045, 1024, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_1 :
    pcp068_odBoxOk 4
      ⟨6045, 6049, 1024, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_2 :
    pcp068_odBoxOk 4
      ⟨6049, 6057, 1024, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_3 :
    pcp068_odBoxOk 4
      ⟨6057, 6065, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_4 :
    pcp068_odBoxOk 4
      ⟨6065, 6081, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_5 :
    pcp068_odBoxOk 4
      ⟨6081, 6097, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_6 :
    pcp068_odBoxOk 4
      ⟨6097, 6113, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_7 :
    pcp068_odBoxOk 4
      ⟨6113, 6145, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_8 :
    pcp068_odBoxOk 4
      ⟨6145, 6177, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_9 :
    pcp068_odBoxOk 4
      ⟨6177, 6209, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_10 :
    pcp068_odBoxOk 4
      ⟨6209, 6241, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_11 :
    pcp068_odBoxOk 4
      ⟨6241, 6273, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_12 :
    pcp068_odBoxOk 4
      ⟨6273, 6337, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_13 :
    pcp068_odBoxOk 4
      ⟨6337, 6401, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_14 :
    pcp068_odBoxOk 4
      ⟨6401, 6465, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_15 :
    pcp068_odBoxOk 4
      ⟨6465, 6529, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_16 :
    pcp068_odBoxOk 4
      ⟨6529, 6593, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_17 :
    pcp068_odBoxOk 4
      ⟨6593, 6657, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_18 :
    pcp068_odBoxOk 4
      ⟨6657, 6785, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_19 :
    pcp068_odBoxOk 4
      ⟨6785, 6913, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_20 :
    pcp068_odBoxOk 4
      ⟨6913, 7041, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_21 :
    pcp068_odBoxOk 4
      ⟨7041, 7169, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_22 :
    pcp068_odBoxOk 4
      ⟨7169, 7297, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_23 :
    pcp068_odBoxOk 4
      ⟨7297, 7425, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_24 :
    pcp068_odBoxOk 4
      ⟨7425, 7553, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_25 :
    pcp068_odBoxOk 4
      ⟨7553, 7681, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_26 :
    pcp068_odBoxOk 4
      ⟨7681, 7809, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_27 :
    pcp068_odBoxOk 4
      ⟨7809, 8065, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_28 :
    pcp068_odBoxOk 4
      ⟨8065, 8321, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_29 :
    pcp068_odBoxOk 4
      ⟨8321, 8577, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_30 :
    pcp068_odBoxOk 4
      ⟨8577, 8833, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_31 :
    pcp068_odBoxOk 4
      ⟨8833, 9089, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_32 :
    pcp068_odBoxOk 4
      ⟨9089, 9345, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_33 :
    pcp068_odBoxOk 4
      ⟨9345, 9601, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_34 :
    pcp068_odBoxOk 4
      ⟨9601, 9857, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_35 :
    pcp068_odBoxOk 4
      ⟨9857, 10113, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_36 :
    pcp068_odBoxOk 4
      ⟨10113, 10369, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_37 :
    pcp068_odBoxOk 4
      ⟨10369, 10625, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_38 :
    pcp068_odBoxOk 4
      ⟨10625, 11137, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_39 :
    pcp068_odBoxOk 4
      ⟨11137, 11649, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_40 :
    pcp068_odBoxOk 4
      ⟨11649, 12161, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_41 :
    pcp068_odBoxOk 4
      ⟨12161, 12673, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_42 :
    pcp068_odBoxOk 4
      ⟨12673, 13185, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_43 :
    pcp068_odBoxOk 4
      ⟨13185, 13697, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_44 :
    pcp068_odBoxOk 4
      ⟨13697, 14209, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_45 :
    pcp068_odBoxOk 4
      ⟨14209, 14721, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_46 :
    pcp068_odBoxOk 4
      ⟨14721, 15233, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_47 :
    pcp068_odBoxOk 4
      ⟨15233, 15745, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_48 :
    pcp068_odBoxOk 4
      ⟨15745, 16769, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_49 :
    pcp068_odBoxOk 4
      ⟨16769, 17793, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_50 :
    pcp068_odBoxOk 4
      ⟨17793, 18817, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_51 :
    pcp068_odBoxOk 4
      ⟨18817, 19841, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_52 :
    pcp068_odBoxOk 4
      ⟨19841, 20865, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_53 :
    pcp068_odBoxOk 4
      ⟨20865, 21889, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_54 :
    pcp068_odBoxOk 4
      ⟨21889, 22913, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_55 :
    pcp068_odBoxOk 4
      ⟨22913, 23937, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_56 :
    pcp068_odBoxOk 4
      ⟨23937, 24961, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_57 :
    pcp068_odBoxOk 4
      ⟨24961, 27009, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_58 :
    pcp068_odBoxOk 4
      ⟨27009, 29057, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_59 :
    pcp068_odBoxOk 4
      ⟨29057, 31105, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_60 :
    pcp068_odBoxOk 4
      ⟨31105, 33153, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_61 :
    pcp068_odBoxOk 4
      ⟨33153, 35201, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_62 :
    pcp068_odBoxOk 4
      ⟨35201, 37249, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_63 :
    pcp068_odBoxOk 4
      ⟨37249, 39297, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_64 :
    pcp068_odBoxOk 4
      ⟨39297, 41345, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_65 :
    pcp068_odBoxOk 4
      ⟨41345, 43393, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_66 :
    pcp068_odBoxOk 4
      ⟨43393, 47489, 1024, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od4_s1_67 :
    pcp068_odBoxOk 4
      ⟨47489, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp068_od4_s1_boxes : List OddFastBox :=
  [⟨6043, 6045, 1024, 49, 16, 2, false⟩, ⟨6045, 6049, 1024, 49, 15, 2, false⟩,
   ⟨6049, 6057, 1024, 43, 15, 2, false⟩, ⟨6057, 6065, 1024, 43, 15, 1, false⟩,
   ⟨6065, 6081, 1024, 43, 16, 1, false⟩, ⟨6081, 6097, 1024, 43, 13, 1, false⟩,
   ⟨6097, 6113, 1024, 43, 13, 1, false⟩, ⟨6113, 6145, 1024, 43, 15, 1, false⟩,
   ⟨6145, 6177, 1024, 42, 12, 1, false⟩, ⟨6177, 6209, 1024, 42, 11, 1, false⟩,
   ⟨6209, 6241, 1024, 42, 11, 1, false⟩, ⟨6241, 6273, 1024, 42, 10, 1, false⟩,
   ⟨6273, 6337, 1024, 42, 12, 1, false⟩, ⟨6337, 6401, 1024, 42, 10, 1, false⟩,
   ⟨6401, 6465, 1024, 42, 10, 1, false⟩, ⟨6465, 6529, 1024, 42, 9, 1, false⟩,
   ⟨6529, 6593, 1024, 42, 9, 1, false⟩, ⟨6593, 6657, 1024, 42, 9, 1, false⟩,
   ⟨6657, 6785, 1024, 42, 11, 1, false⟩, ⟨6785, 6913, 1024, 42, 9, 1, false⟩,
   ⟨6913, 7041, 1024, 42, 9, 1, false⟩, ⟨7041, 7169, 1024, 42, 8, 1, false⟩,
   ⟨7169, 7297, 1024, 41, 8, 1, false⟩, ⟨7297, 7425, 1024, 41, 7, 1, false⟩,
   ⟨7425, 7553, 1024, 41, 7, 1, false⟩, ⟨7553, 7681, 1024, 41, 7, 1, false⟩,
   ⟨7681, 7809, 1024, 41, 7, 1, false⟩, ⟨7809, 8065, 1024, 41, 9, 1, false⟩,
   ⟨8065, 8321, 1024, 41, 8, 1, false⟩, ⟨8321, 8577, 1024, 40, 7, 1, false⟩,
   ⟨8577, 8833, 1024, 40, 7, 1, false⟩, ⟨8833, 9089, 1024, 40, 7, 1, false⟩,
   ⟨9089, 9345, 1024, 40, 6, 1, false⟩, ⟨9345, 9601, 1024, 39, 6, 1, false⟩,
   ⟨9601, 9857, 1024, 39, 6, 1, false⟩, ⟨9857, 10113, 1024, 39, 5, 1, false⟩,
   ⟨10113, 10369, 1024, 39, 5, 1, false⟩, ⟨10369, 10625, 1024, 38, 5, 1, false⟩,
   ⟨10625, 11137, 1024, 38, 8, 1, false⟩, ⟨11137, 11649, 1024, 38, 7, 1, false⟩,
   ⟨11649, 12161, 1024, 37, 6, 1, false⟩, ⟨12161, 12673, 1024, 37, 6, 1, false⟩,
   ⟨12673, 13185, 1024, 36, 5, 1, false⟩, ⟨13185, 13697, 1024, 36, 5, 1, false⟩,
   ⟨13697, 14209, 1024, 35, 5, 1, false⟩, ⟨14209, 14721, 1024, 35, 5, 1, false⟩,
   ⟨14721, 15233, 1024, 34, 6, 0, false⟩, ⟨15233, 15745, 1024, 34, 5, 0, false⟩,
   ⟨15745, 16769, 1024, 33, 7, 1, false⟩, ⟨16769, 17793, 1024, 32, 6, 1, false⟩,
   ⟨17793, 18817, 1024, 31, 6, 0, false⟩, ⟨18817, 19841, 1024, 30, 5, 0, false⟩,
   ⟨19841, 20865, 1024, 29, 5, 0, false⟩, ⟨20865, 21889, 1024, 28, 5, 0, false⟩,
   ⟨21889, 22913, 1024, 27, 4, 0, false⟩, ⟨22913, 23937, 1024, 26, 4, 0, false⟩,
   ⟨23937, 24961, 1024, 25, 4, 0, false⟩, ⟨24961, 27009, 1024, 24, 6, 1, false⟩,
   ⟨27009, 29057, 1024, 22, 6, 0, false⟩, ⟨29057, 31105, 1024, 20, 5, 0, false⟩,
   ⟨31105, 33153, 1024, 18, 5, 0, false⟩, ⟨33153, 35201, 1024, 16, 5, 0, false⟩,
   ⟨35201, 37249, 1024, 14, 4, 0, false⟩, ⟨37249, 39297, 1024, 12, 4, 0, false⟩,
   ⟨39297, 41345, 1024, 10, 4, 0, false⟩, ⟨41345, 43393, 1024, 8, 4, 0, false⟩,
   ⟨43393, 47489, 1024, 6, 6, 0, false⟩, ⟨47489, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp068_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 4 48 1 49152 1024 6043 1024 pcp068_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od4_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp068_od4_s1 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 4
        6043 1024 49152 1024) :=
  pcp068_oddSeg 4 6043 1024 (by decide) 49152 1024 (by decide)
    pcp068_od4_s1_boxes rfl pcp068_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
