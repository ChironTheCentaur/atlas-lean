/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 19 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od40_s0_0 :
    pcp044_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od40_s0_1 :
    pcp044_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od40_s0_2 :
    pcp044_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od40_s0_3 :
    pcp044_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od40_s0_4 :
    pcp044_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od40_s0_5 :
    pcp044_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od40_s0_6 :
    pcp044_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp044_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 1, true⟩, ⟨83, 84, 2, 7, 6, 1, false⟩, ⟨42, 43, 1, 6, 6, 1, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp044_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 40 48 1 48 1 82 2 pcp044_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od40_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 40
        82 2 48 1) :=
  pcp044_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp044_od40_s0_boxes rfl pcp044_od40_s0_ok

theorem pcp044_od41_s0_0 :
    pcp044_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_1 :
    pcp044_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_2 :
    pcp044_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_3 :
    pcp044_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_4 :
    pcp044_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_5 :
    pcp044_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_6 :
    pcp044_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od41_s0_7 :
    pcp044_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp044_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨170, 171, 4, 6, 5, 1, false⟩, ⟨171, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 177, 4, 5, 5, 1, false⟩, ⟨177, 181, 4, 4, 4, 1, false⟩, ⟨181, 185, 4, 3, 3, 1, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 1, false⟩]
theorem pcp044_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 41 48 1 384 8 84 2 pcp044_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od41_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 41
        84 2 384 8) :=
  pcp044_oddSeg 41 84 2 (by decide) 384 8 (by decide)
    pcp044_od41_s0_boxes rfl pcp044_od41_s0_ok

theorem pcp044_od42_s0_0 :
    pcp044_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od42_s0_1 :
    pcp044_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od42_s0_2 :
    pcp044_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od42_s0_3 :
    pcp044_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od42_s0_4 :
    pcp044_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od42_s0_5 :
    pcp044_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp044_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp044_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 42 48 1 48 1 86 2 pcp044_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od42_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 42
        86 2 48 1) :=
  pcp044_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp044_od42_s0_boxes rfl pcp044_od42_s0_ok

theorem pcp044_od43_s0_0 :
    pcp044_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp044_od43_s0_1 :
    pcp044_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od43_s0_2 :
    pcp044_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od43_s0_3 :
    pcp044_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od43_s0_4 :
    pcp044_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od43_s0_5 :
    pcp044_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp044_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 0, false⟩, ⟨179, 181, 4, 4, 4, 1, false⟩,
   ⟨181, 185, 4, 3, 3, 1, false⟩, ⟨370, 377, 8, 2, 2, 1, false⟩, ⟨377, 384, 8, 1, 1, 1, false⟩]
theorem pcp044_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 43 48 1 384 8 88 2 pcp044_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od43_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 43
        88 2 384 8) :=
  pcp044_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp044_od43_s0_boxes rfl pcp044_od43_s0_ok

theorem pcp044_od44_s0_0 :
    pcp044_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
theorem pcp044_od44_s0_1 :
    pcp044_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od44_s0_2 :
    pcp044_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od44_s0_3 :
    pcp044_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp044_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 3, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp044_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 44 48 1 48 1 90 2 pcp044_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od44_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 44
        90 2 48 1) :=
  pcp044_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp044_od44_s0_boxes rfl pcp044_od44_s0_ok

theorem pcp044_od45_s0_0 :
    pcp044_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp044_od45_s0_1 :
    pcp044_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od45_s0_2 :
    pcp044_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp044_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp044_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 45 48 1 48 1 92 2 pcp044_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od45_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 45
        92 2 48 1) :=
  pcp044_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp044_od45_s0_boxes rfl pcp044_od45_s0_ok

theorem pcp044_od46_s0_0 :
    pcp044_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
theorem pcp044_od46_s0_1 :
    pcp044_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp044_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 3, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp044_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 46 48 1 96 2 94 2 pcp044_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od46_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 46
        94 2 96 2) :=
  pcp044_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp044_od46_s0_boxes rfl pcp044_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
