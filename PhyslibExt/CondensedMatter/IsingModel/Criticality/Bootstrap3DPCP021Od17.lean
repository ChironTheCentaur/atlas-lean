/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 17 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od39_s0_0 :
    pcp021_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_1 :
    pcp021_odBoxOk 39
      ⟨162, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_2 :
    pcp021_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_3 :
    pcp021_odBoxOk 39
      ⟨165, 167, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_4 :
    pcp021_odBoxOk 39
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_5 :
    pcp021_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_6 :
    pcp021_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_7 :
    pcp021_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_8 :
    pcp021_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od39_s0_9 :
    pcp021_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp021_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 7, 0, false⟩, ⟨163, 165, 4, 8, 6, 1, false⟩,
   ⟨165, 167, 4, 7, 7, 0, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩,
   ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp021_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 39 48 1 192 4 80 2 pcp021_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od39_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 39
        80 2 192 4) :=
  pcp021_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp021_od39_s0_boxes rfl pcp021_od39_s0_ok

theorem pcp021_od40_s0_0 :
    pcp021_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp021_od40_s0_1 :
    pcp021_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od40_s0_2 :
    pcp021_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od40_s0_3 :
    pcp021_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od40_s0_4 :
    pcp021_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od40_s0_5 :
    pcp021_odBoxOk 40
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od40_s0_6 :
    pcp021_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp021_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 3, true⟩, ⟨83, 84, 2, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 47, 1, 3, 3, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp021_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 40 48 1 48 1 82 2 pcp021_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od40_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 40
        82 2 48 1) :=
  pcp021_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp021_od40_s0_boxes rfl pcp021_od40_s0_ok

theorem pcp021_od41_s0_0 :
    pcp021_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_1 :
    pcp021_odBoxOk 41
      ⟨170, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_2 :
    pcp021_odBoxOk 41
      ⟨171, 173, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_3 :
    pcp021_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_4 :
    pcp021_odBoxOk 41
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_5 :
    pcp021_odBoxOk 41
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_6 :
    pcp021_odBoxOk 41
      ⟨183, 187, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od41_s0_7 :
    pcp021_odBoxOk 41
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp021_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨170, 171, 4, 6, 6, 0, false⟩, ⟨171, 173, 4, 6, 5, 1, false⟩,
   ⟨173, 175, 4, 5, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩,
   ⟨183, 187, 4, 3, 3, 1, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp021_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 41 48 1 192 4 84 2 pcp021_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od41_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 41
        84 2 192 4) :=
  pcp021_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp021_od41_s0_boxes rfl pcp021_od41_s0_ok

theorem pcp021_od42_s0_0 :
    pcp021_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp021_od42_s0_1 :
    pcp021_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od42_s0_2 :
    pcp021_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od42_s0_3 :
    pcp021_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od42_s0_4 :
    pcp021_odBoxOk 42
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp021_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 42 48 1 48 1 86 2 pcp021_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od42_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 42
        86 2 48 1) :=
  pcp021_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp021_od42_s0_boxes rfl pcp021_od42_s0_ok

theorem pcp021_od43_s0_0 :
    pcp021_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp021_od43_s0_1 :
    pcp021_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od43_s0_2 :
    pcp021_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od43_s0_3 :
    pcp021_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od43_s0_4 :
    pcp021_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od43_s0_5 :
    pcp021_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp021_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 0, false⟩, ⟨179, 181, 4, 4, 4, 1, false⟩,
   ⟨181, 185, 4, 3, 3, 1, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 1, false⟩]
theorem pcp021_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 43 48 1 384 8 88 2 pcp021_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od43_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 43
        88 2 384 8) :=
  pcp021_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp021_od43_s0_boxes rfl pcp021_od43_s0_ok

theorem pcp021_od44_s0_0 :
    pcp021_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp021_od44_s0_1 :
    pcp021_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od44_s0_2 :
    pcp021_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od44_s0_3 :
    pcp021_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp021_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp021_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 44 48 1 48 1 90 2 pcp021_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od44_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 44
        90 2 48 1) :=
  pcp021_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp021_od44_s0_boxes rfl pcp021_od44_s0_ok

theorem pcp021_od45_s0_0 :
    pcp021_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp021_od45_s0_1 :
    pcp021_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od45_s0_2 :
    pcp021_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od45_s0_3 :
    pcp021_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp021_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨186, 187, 4, 2, 2, 0, false⟩, ⟨187, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 1, false⟩]
theorem pcp021_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 45 48 1 192 4 92 2 pcp021_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od45_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 45
        92 2 192 4) :=
  pcp021_oddSeg 45 92 2 (by decide) 192 4 (by decide)
    pcp021_od45_s0_boxes rfl pcp021_od45_s0_ok

theorem pcp021_od46_s0_0 :
    pcp021_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
theorem pcp021_od46_s0_1 :
    pcp021_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp021_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 3, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp021_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 46 48 1 96 2 94 2 pcp021_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od46_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 46
        94 2 96 2) :=
  pcp021_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp021_od46_s0_boxes rfl pcp021_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
