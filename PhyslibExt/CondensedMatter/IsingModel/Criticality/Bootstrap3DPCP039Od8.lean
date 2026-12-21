/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP039Core

/-!
# Parent Odd Continuum Chunk 8 for `[1021/2000,64/125]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp039_od8_s0_0 :
    pcp039_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_1 :
    pcp039_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_2 :
    pcp039_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_3 :
    pcp039_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_4 :
    pcp039_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_5 :
    pcp039_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_6 :
    pcp039_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_7 :
    pcp039_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_8 :
    pcp039_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_9 :
    pcp039_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_10 :
    pcp039_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_11 :
    pcp039_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_12 :
    pcp039_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_13 :
    pcp039_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_14 :
    pcp039_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_15 :
    pcp039_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_16 :
    pcp039_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_17 :
    pcp039_odBoxOk 8
      ⟨644, 645, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_18 :
    pcp039_odBoxOk 8
      ⟨1290, 1291, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_19 :
    pcp039_odBoxOk 8
      ⟨5164, 5165, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s0_20 :
    pcp039_odBoxOk 8
      ⟨10330, 10331, 1024, 44, 15, 2, false⟩ = true := by
  decide +kernel
def pcp039_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨642, 643, 64, 38, 10, 1, false⟩,
   ⟨643, 644, 64, 38, 11, 1, false⟩, ⟨644, 645, 64, 38, 13, 1, false⟩,
   ⟨1290, 1291, 128, 38, 14, 1, false⟩, ⟨5164, 5165, 512, 44, 16, 1, false⟩,
   ⟨10330, 10331, 1024, 44, 15, 2, false⟩]
theorem pcp039_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 8 48 1 10331 1024 72 8 pcp039_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od8_s0 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 8
        72 8 10331 1024) :=
  pcp039_oddSeg 8 72 8 (by decide) 10331 1024 (by decide)
    pcp039_od8_s0_boxes rfl pcp039_od8_s0_ok

theorem pcp039_od8_s1_0 :
    pcp039_odBoxOk 8
      ⟨10443, 10445, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_1 :
    pcp039_odBoxOk 8
      ⟨10445, 10449, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_2 :
    pcp039_odBoxOk 8
      ⟨10449, 10457, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_3 :
    pcp039_odBoxOk 8
      ⟨10457, 10473, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_4 :
    pcp039_odBoxOk 8
      ⟨10473, 10505, 1024, 38, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_5 :
    pcp039_odBoxOk 8
      ⟨10505, 10537, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_6 :
    pcp039_odBoxOk 8
      ⟨10537, 10569, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_7 :
    pcp039_odBoxOk 8
      ⟨10569, 10601, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_8 :
    pcp039_odBoxOk 8
      ⟨10601, 10665, 1024, 38, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_9 :
    pcp039_odBoxOk 8
      ⟨10665, 10729, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_10 :
    pcp039_odBoxOk 8
      ⟨10729, 10793, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_11 :
    pcp039_odBoxOk 8
      ⟨10793, 10857, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_12 :
    pcp039_odBoxOk 8
      ⟨10857, 10921, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_13 :
    pcp039_odBoxOk 8
      ⟨10921, 10985, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_14 :
    pcp039_odBoxOk 8
      ⟨10985, 11049, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_15 :
    pcp039_odBoxOk 8
      ⟨11049, 11177, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_16 :
    pcp039_odBoxOk 8
      ⟨11177, 11305, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_17 :
    pcp039_odBoxOk 8
      ⟨11305, 11433, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_18 :
    pcp039_odBoxOk 8
      ⟨11433, 11561, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_19 :
    pcp039_odBoxOk 8
      ⟨11561, 11689, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_20 :
    pcp039_odBoxOk 8
      ⟨11689, 11817, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_21 :
    pcp039_odBoxOk 8
      ⟨11817, 11945, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_22 :
    pcp039_odBoxOk 8
      ⟨11945, 12073, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_23 :
    pcp039_odBoxOk 8
      ⟨12073, 12201, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_24 :
    pcp039_odBoxOk 8
      ⟨12201, 12329, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_25 :
    pcp039_odBoxOk 8
      ⟨12329, 12457, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_26 :
    pcp039_odBoxOk 8
      ⟨12457, 12585, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_27 :
    pcp039_odBoxOk 8
      ⟨12585, 12841, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_28 :
    pcp039_odBoxOk 8
      ⟨12841, 13097, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_29 :
    pcp039_odBoxOk 8
      ⟨13097, 13353, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_30 :
    pcp039_odBoxOk 8
      ⟨13353, 13609, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_31 :
    pcp039_odBoxOk 8
      ⟨13609, 13865, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_32 :
    pcp039_odBoxOk 8
      ⟨13865, 14121, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_33 :
    pcp039_odBoxOk 8
      ⟨14121, 14377, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_34 :
    pcp039_odBoxOk 8
      ⟨14377, 14633, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_35 :
    pcp039_odBoxOk 8
      ⟨14633, 14889, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_36 :
    pcp039_odBoxOk 8
      ⟨14889, 15145, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_37 :
    pcp039_odBoxOk 8
      ⟨15145, 15401, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_38 :
    pcp039_odBoxOk 8
      ⟨15401, 15657, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_39 :
    pcp039_odBoxOk 8
      ⟨15657, 16169, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_40 :
    pcp039_odBoxOk 8
      ⟨16169, 16681, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_41 :
    pcp039_odBoxOk 8
      ⟨16681, 17193, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_42 :
    pcp039_odBoxOk 8
      ⟨17193, 17705, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_43 :
    pcp039_odBoxOk 8
      ⟨17705, 18217, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_44 :
    pcp039_odBoxOk 8
      ⟨18217, 18729, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_45 :
    pcp039_odBoxOk 8
      ⟨18729, 19241, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_46 :
    pcp039_odBoxOk 8
      ⟨19241, 19753, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_47 :
    pcp039_odBoxOk 8
      ⟨19753, 20265, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_48 :
    pcp039_odBoxOk 8
      ⟨20265, 21289, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_49 :
    pcp039_odBoxOk 8
      ⟨21289, 22313, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_50 :
    pcp039_odBoxOk 8
      ⟨22313, 23337, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_51 :
    pcp039_odBoxOk 8
      ⟨23337, 24361, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_52 :
    pcp039_odBoxOk 8
      ⟨24361, 25385, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_53 :
    pcp039_odBoxOk 8
      ⟨25385, 26409, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_54 :
    pcp039_odBoxOk 8
      ⟨26409, 27433, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_55 :
    pcp039_odBoxOk 8
      ⟨27433, 28457, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_56 :
    pcp039_odBoxOk 8
      ⟨28457, 29481, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_57 :
    pcp039_odBoxOk 8
      ⟨29481, 31529, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_58 :
    pcp039_odBoxOk 8
      ⟨31529, 33577, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_59 :
    pcp039_odBoxOk 8
      ⟨33577, 35625, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_60 :
    pcp039_odBoxOk 8
      ⟨35625, 37673, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_61 :
    pcp039_odBoxOk 8
      ⟨37673, 39721, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_62 :
    pcp039_odBoxOk 8
      ⟨39721, 41769, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_63 :
    pcp039_odBoxOk 8
      ⟨41769, 43817, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_64 :
    pcp039_odBoxOk 8
      ⟨43817, 45865, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od8_s1_65 :
    pcp039_odBoxOk 8
      ⟨45865, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp039_od8_s1_boxes : List OddFastBox :=
  [⟨10443, 10445, 1024, 44, 12, 1, false⟩, ⟨10445, 10449, 1024, 44, 11, 1, false⟩,
   ⟨10449, 10457, 1024, 38, 11, 1, false⟩, ⟨10457, 10473, 1024, 38, 11, 1, false⟩,
   ⟨10473, 10505, 1024, 38, 13, 2, false⟩, ⟨10505, 10537, 1024, 38, 11, 1, false⟩,
   ⟨10537, 10569, 1024, 38, 10, 1, false⟩, ⟨10569, 10601, 1024, 38, 9, 1, false⟩,
   ⟨10601, 10665, 1024, 38, 13, 2, false⟩, ⟨10665, 10729, 1024, 38, 9, 1, false⟩,
   ⟨10729, 10793, 1024, 38, 9, 1, false⟩, ⟨10793, 10857, 1024, 38, 8, 1, false⟩,
   ⟨10857, 10921, 1024, 38, 8, 1, false⟩, ⟨10921, 10985, 1024, 38, 8, 1, false⟩,
   ⟨10985, 11049, 1024, 38, 7, 1, false⟩, ⟨11049, 11177, 1024, 38, 10, 1, false⟩,
   ⟨11177, 11305, 1024, 38, 8, 1, false⟩, ⟨11305, 11433, 1024, 37, 8, 1, false⟩,
   ⟨11433, 11561, 1024, 37, 7, 1, false⟩, ⟨11561, 11689, 1024, 37, 7, 1, false⟩,
   ⟨11689, 11817, 1024, 37, 7, 1, false⟩, ⟨11817, 11945, 1024, 37, 7, 1, false⟩,
   ⟨11945, 12073, 1024, 37, 7, 1, false⟩, ⟨12073, 12201, 1024, 37, 7, 1, false⟩,
   ⟨12201, 12329, 1024, 37, 6, 1, false⟩, ⟨12329, 12457, 1024, 36, 6, 1, false⟩,
   ⟨12457, 12585, 1024, 36, 6, 1, false⟩, ⟨12585, 12841, 1024, 36, 8, 1, false⟩,
   ⟨12841, 13097, 1024, 36, 7, 1, false⟩, ⟨13097, 13353, 1024, 36, 7, 1, false⟩,
   ⟨13353, 13609, 1024, 35, 7, 1, false⟩, ⟨13609, 13865, 1024, 35, 6, 1, false⟩,
   ⟨13865, 14121, 1024, 35, 6, 1, false⟩, ⟨14121, 14377, 1024, 35, 6, 1, false⟩,
   ⟨14377, 14633, 1024, 34, 6, 1, false⟩, ⟨14633, 14889, 1024, 34, 5, 1, false⟩,
   ⟨14889, 15145, 1024, 34, 5, 1, false⟩, ⟨15145, 15401, 1024, 34, 5, 1, false⟩,
   ⟨15401, 15657, 1024, 33, 5, 1, false⟩, ⟨15657, 16169, 1024, 33, 8, 1, false⟩,
   ⟨16169, 16681, 1024, 33, 6, 1, false⟩, ⟨16681, 17193, 1024, 32, 6, 1, false⟩,
   ⟨17193, 17705, 1024, 32, 6, 1, false⟩, ⟨17705, 18217, 1024, 31, 5, 1, false⟩,
   ⟨18217, 18729, 1024, 31, 5, 1, false⟩, ⟨18729, 19241, 1024, 30, 5, 1, false⟩,
   ⟨19241, 19753, 1024, 30, 5, 1, false⟩, ⟨19753, 20265, 1024, 29, 5, 1, false⟩,
   ⟨20265, 21289, 1024, 29, 8, 1, false⟩, ⟨21289, 22313, 1024, 28, 6, 1, false⟩,
   ⟨22313, 23337, 1024, 27, 5, 1, false⟩, ⟨23337, 24361, 1024, 26, 6, 0, false⟩,
   ⟨24361, 25385, 1024, 25, 5, 0, false⟩, ⟨25385, 26409, 1024, 24, 5, 0, false⟩,
   ⟨26409, 27433, 1024, 23, 5, 0, false⟩, ⟨27433, 28457, 1024, 22, 4, 0, false⟩,
   ⟨28457, 29481, 1024, 21, 4, 0, false⟩, ⟨29481, 31529, 1024, 20, 6, 1, false⟩,
   ⟨31529, 33577, 1024, 18, 6, 0, false⟩, ⟨33577, 35625, 1024, 16, 5, 0, false⟩,
   ⟨35625, 37673, 1024, 14, 5, 0, false⟩, ⟨37673, 39721, 1024, 12, 5, 0, false⟩,
   ⟨39721, 41769, 1024, 10, 4, 0, false⟩, ⟨41769, 43817, 1024, 8, 4, 0, false⟩,
   ⟨43817, 45865, 1024, 6, 4, 0, false⟩, ⟨45865, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp039_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 8 48 1 49152 1024 10443 1024 pcp039_od8_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od8_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od8_s1 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 8
        10443 1024 49152 1024) :=
  pcp039_oddSeg 8 10443 1024 (by decide) 49152 1024 (by decide)
    pcp039_od8_s1_boxes rfl pcp039_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
