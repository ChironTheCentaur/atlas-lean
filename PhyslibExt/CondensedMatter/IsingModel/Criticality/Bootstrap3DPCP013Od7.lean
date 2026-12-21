/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od7_s0_0 :
    pcp013_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_1 :
    pcp013_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_2 :
    pcp013_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_3 :
    pcp013_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_4 :
    pcp013_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_5 :
    pcp013_odBoxOk 7
      ⟨133, 134, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_6 :
    pcp013_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_7 :
    pcp013_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_8 :
    pcp013_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_9 :
    pcp013_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_10 :
    pcp013_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_11 :
    pcp013_odBoxOk 7
      ⟨273, 274, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_12 :
    pcp013_odBoxOk 7
      ⟨274, 275, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_13 :
    pcp013_odBoxOk 7
      ⟨550, 551, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_14 :
    pcp013_odBoxOk 7
      ⟨551, 552, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_15 :
    pcp013_odBoxOk 7
      ⟨552, 553, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_16 :
    pcp013_odBoxOk 7
      ⟨553, 554, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_17 :
    pcp013_odBoxOk 7
      ⟨554, 555, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_18 :
    pcp013_odBoxOk 7
      ⟨1110, 1111, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_19 :
    pcp013_odBoxOk 7
      ⟨2222, 2223, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_20 :
    pcp013_odBoxOk 7
      ⟨4446, 4447, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s0_21 :
    pcp013_odBoxOk 7
      ⟨8894, 8895, 1024, 46, 16, 1, false⟩ = true := by
  decide +kernel
def pcp013_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 9, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨132, 133, 16, 40, 10, 1, true⟩, ⟨133, 134, 16, 40, 12, 1, true⟩,
   ⟨268, 269, 32, 40, 10, 1, true⟩, ⟨269, 270, 32, 40, 10, 1, true⟩,
   ⟨270, 271, 32, 40, 10, 1, true⟩, ⟨271, 272, 32, 40, 10, 1, true⟩,
   ⟨272, 273, 32, 40, 11, 1, false⟩, ⟨273, 274, 32, 40, 12, 1, false⟩,
   ⟨274, 275, 32, 40, 13, 1, false⟩, ⟨550, 551, 64, 40, 11, 1, false⟩,
   ⟨551, 552, 64, 40, 12, 1, false⟩, ⟨552, 553, 64, 40, 12, 1, false⟩,
   ⟨553, 554, 64, 40, 12, 1, false⟩, ⟨554, 555, 64, 40, 15, 1, false⟩,
   ⟨1110, 1111, 128, 40, 14, 1, false⟩, ⟨2222, 2223, 256, 46, 14, 1, false⟩,
   ⟨4446, 4447, 512, 46, 14, 1, false⟩, ⟨8894, 8895, 1024, 46, 16, 1, false⟩]
theorem pcp013_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 7 48 1 8895 1024 128 16 pcp013_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od7_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 7
        128 16 8895 1024) :=
  pcp013_oddSeg 7 128 16 (by decide) 8895 1024 (by decide)
    pcp013_od7_s0_boxes rfl pcp013_od7_s0_ok

theorem pcp013_od7_s1_0 :
    pcp013_odBoxOk 7
      ⟨9103, 9105, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_1 :
    pcp013_odBoxOk 7
      ⟨9105, 9109, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_2 :
    pcp013_odBoxOk 7
      ⟨9109, 9117, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_3 :
    pcp013_odBoxOk 7
      ⟨9117, 9133, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_4 :
    pcp013_odBoxOk 7
      ⟨9133, 9149, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_5 :
    pcp013_odBoxOk 7
      ⟨9149, 9165, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_6 :
    pcp013_odBoxOk 7
      ⟨9165, 9197, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_7 :
    pcp013_odBoxOk 7
      ⟨9197, 9229, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_8 :
    pcp013_odBoxOk 7
      ⟨9229, 9261, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_9 :
    pcp013_odBoxOk 7
      ⟨9261, 9293, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_10 :
    pcp013_odBoxOk 7
      ⟨9293, 9325, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_11 :
    pcp013_odBoxOk 7
      ⟨9325, 9389, 1024, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_12 :
    pcp013_odBoxOk 7
      ⟨9389, 9453, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_13 :
    pcp013_odBoxOk 7
      ⟨9453, 9517, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_14 :
    pcp013_odBoxOk 7
      ⟨9517, 9581, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_15 :
    pcp013_odBoxOk 7
      ⟨9581, 9645, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_16 :
    pcp013_odBoxOk 7
      ⟨9645, 9709, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_17 :
    pcp013_odBoxOk 7
      ⟨9709, 9773, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_18 :
    pcp013_odBoxOk 7
      ⟨9773, 9901, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_19 :
    pcp013_odBoxOk 7
      ⟨9901, 10029, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_20 :
    pcp013_odBoxOk 7
      ⟨10029, 10157, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_21 :
    pcp013_odBoxOk 7
      ⟨10157, 10285, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_22 :
    pcp013_odBoxOk 7
      ⟨10285, 10413, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_23 :
    pcp013_odBoxOk 7
      ⟨10413, 10541, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_24 :
    pcp013_odBoxOk 7
      ⟨10541, 10669, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_25 :
    pcp013_odBoxOk 7
      ⟨10669, 10797, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_26 :
    pcp013_odBoxOk 7
      ⟨10797, 11053, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_27 :
    pcp013_odBoxOk 7
      ⟨11053, 11309, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_28 :
    pcp013_odBoxOk 7
      ⟨11309, 11565, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_29 :
    pcp013_odBoxOk 7
      ⟨11565, 11821, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_30 :
    pcp013_odBoxOk 7
      ⟨11821, 12077, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_31 :
    pcp013_odBoxOk 7
      ⟨12077, 12333, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_32 :
    pcp013_odBoxOk 7
      ⟨12333, 12589, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_33 :
    pcp013_odBoxOk 7
      ⟨12589, 12845, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_34 :
    pcp013_odBoxOk 7
      ⟨12845, 13101, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_35 :
    pcp013_odBoxOk 7
      ⟨13101, 13357, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_36 :
    pcp013_odBoxOk 7
      ⟨13357, 13613, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_37 :
    pcp013_odBoxOk 7
      ⟨13613, 14125, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_38 :
    pcp013_odBoxOk 7
      ⟨14125, 14637, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_39 :
    pcp013_odBoxOk 7
      ⟨14637, 15149, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_40 :
    pcp013_odBoxOk 7
      ⟨15149, 15661, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_41 :
    pcp013_odBoxOk 7
      ⟨15661, 16173, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_42 :
    pcp013_odBoxOk 7
      ⟨16173, 16685, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_43 :
    pcp013_odBoxOk 7
      ⟨16685, 17197, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_44 :
    pcp013_odBoxOk 7
      ⟨17197, 17709, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_45 :
    pcp013_odBoxOk 7
      ⟨17709, 18221, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_46 :
    pcp013_odBoxOk 7
      ⟨18221, 18733, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_47 :
    pcp013_odBoxOk 7
      ⟨18733, 19757, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_48 :
    pcp013_odBoxOk 7
      ⟨19757, 20781, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_49 :
    pcp013_odBoxOk 7
      ⟨20781, 21805, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_50 :
    pcp013_odBoxOk 7
      ⟨21805, 22829, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_51 :
    pcp013_odBoxOk 7
      ⟨22829, 23853, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_52 :
    pcp013_odBoxOk 7
      ⟨23853, 24877, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_53 :
    pcp013_odBoxOk 7
      ⟨24877, 25901, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_54 :
    pcp013_odBoxOk 7
      ⟨25901, 26925, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_55 :
    pcp013_odBoxOk 7
      ⟨26925, 28973, 1024, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_56 :
    pcp013_odBoxOk 7
      ⟨28973, 31021, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_57 :
    pcp013_odBoxOk 7
      ⟨31021, 33069, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_58 :
    pcp013_odBoxOk 7
      ⟨33069, 35117, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_59 :
    pcp013_odBoxOk 7
      ⟨35117, 37165, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_60 :
    pcp013_odBoxOk 7
      ⟨37165, 39213, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_61 :
    pcp013_odBoxOk 7
      ⟨39213, 41261, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_62 :
    pcp013_odBoxOk 7
      ⟨41261, 45357, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od7_s1_63 :
    pcp013_odBoxOk 7
      ⟨45357, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp013_od7_s1_boxes : List OddFastBox :=
  [⟨9103, 9105, 1024, 46, 13, 1, false⟩, ⟨9105, 9109, 1024, 46, 13, 1, false⟩,
   ⟨9109, 9117, 1024, 40, 12, 1, false⟩, ⟨9117, 9133, 1024, 40, 13, 1, false⟩,
   ⟨9133, 9149, 1024, 40, 12, 1, false⟩, ⟨9149, 9165, 1024, 40, 11, 1, false⟩,
   ⟨9165, 9197, 1024, 40, 12, 1, false⟩, ⟨9197, 9229, 1024, 40, 11, 1, false⟩,
   ⟨9229, 9261, 1024, 39, 10, 1, false⟩, ⟨9261, 9293, 1024, 39, 10, 1, false⟩,
   ⟨9293, 9325, 1024, 39, 10, 1, false⟩, ⟨9325, 9389, 1024, 39, 12, 1, false⟩,
   ⟨9389, 9453, 1024, 39, 10, 1, false⟩, ⟨9453, 9517, 1024, 39, 9, 1, false⟩,
   ⟨9517, 9581, 1024, 39, 9, 1, false⟩, ⟨9581, 9645, 1024, 39, 8, 1, false⟩,
   ⟨9645, 9709, 1024, 39, 8, 1, false⟩, ⟨9709, 9773, 1024, 39, 8, 1, false⟩,
   ⟨9773, 9901, 1024, 39, 10, 1, false⟩, ⟨9901, 10029, 1024, 39, 8, 1, false⟩,
   ⟨10029, 10157, 1024, 39, 8, 1, false⟩, ⟨10157, 10285, 1024, 39, 8, 1, false⟩,
   ⟨10285, 10413, 1024, 38, 7, 1, false⟩, ⟨10413, 10541, 1024, 38, 7, 1, false⟩,
   ⟨10541, 10669, 1024, 38, 7, 1, false⟩, ⟨10669, 10797, 1024, 38, 6, 1, false⟩,
   ⟨10797, 11053, 1024, 38, 10, 1, false⟩, ⟨11053, 11309, 1024, 38, 8, 1, false⟩,
   ⟨11309, 11565, 1024, 37, 7, 1, false⟩, ⟨11565, 11821, 1024, 37, 7, 1, false⟩,
   ⟨11821, 12077, 1024, 37, 6, 1, false⟩, ⟨12077, 12333, 1024, 37, 6, 1, false⟩,
   ⟨12333, 12589, 1024, 36, 6, 1, false⟩, ⟨12589, 12845, 1024, 36, 6, 1, false⟩,
   ⟨12845, 13101, 1024, 36, 6, 1, false⟩, ⟨13101, 13357, 1024, 36, 6, 1, false⟩,
   ⟨13357, 13613, 1024, 35, 6, 1, false⟩, ⟨13613, 14125, 1024, 35, 8, 1, false⟩,
   ⟨14125, 14637, 1024, 35, 7, 1, false⟩, ⟨14637, 15149, 1024, 34, 6, 1, false⟩,
   ⟨15149, 15661, 1024, 34, 6, 1, false⟩, ⟨15661, 16173, 1024, 33, 6, 1, false⟩,
   ⟨16173, 16685, 1024, 33, 6, 1, false⟩, ⟨16685, 17197, 1024, 32, 6, 1, false⟩,
   ⟨17197, 17709, 1024, 32, 6, 1, false⟩, ⟨17709, 18221, 1024, 31, 5, 1, false⟩,
   ⟨18221, 18733, 1024, 31, 6, 0, false⟩, ⟨18733, 19757, 1024, 30, 8, 1, false⟩,
   ⟨19757, 20781, 1024, 29, 6, 1, false⟩, ⟨20781, 21805, 1024, 28, 7, 0, false⟩,
   ⟨21805, 22829, 1024, 27, 6, 0, false⟩, ⟨22829, 23853, 1024, 26, 6, 0, false⟩,
   ⟨23853, 24877, 1024, 25, 5, 0, false⟩, ⟨24877, 25901, 1024, 24, 5, 0, false⟩,
   ⟨25901, 26925, 1024, 23, 5, 0, false⟩, ⟨26925, 28973, 1024, 22, 8, 0, false⟩,
   ⟨28973, 31021, 1024, 20, 6, 0, false⟩, ⟨31021, 33069, 1024, 18, 6, 0, false⟩,
   ⟨33069, 35117, 1024, 16, 5, 0, false⟩, ⟨35117, 37165, 1024, 14, 5, 0, false⟩,
   ⟨37165, 39213, 1024, 12, 5, 0, false⟩, ⟨39213, 41261, 1024, 10, 5, 0, false⟩,
   ⟨41261, 45357, 1024, 8, 6, 0, false⟩, ⟨45357, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp013_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 7 48 1 49152 1024 9103 1024 pcp013_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od7_s1_63 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od7_s1 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 7
        9103 1024 49152 1024) :=
  pcp013_oddSeg 7 9103 1024 (by decide) 49152 1024 (by decide)
    pcp013_od7_s1_boxes rfl pcp013_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
