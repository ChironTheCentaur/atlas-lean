/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP111Core

/-!
# Parent Odd Continuum Chunk 12 for `[517/1000,324/625]x[5277/4000,2113/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp111_od38_s0_0 :
    pcp111_odBoxOk 38
      ⟨78, 79, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od38_s0_1 :
    pcp111_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od38_s0_2 :
    pcp111_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od38_s0_3 :
    pcp111_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od38_s0_4 :
    pcp111_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od38_s0_5 :
    pcp111_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp111_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 5, 0, true⟩, ⟨79, 80, 2, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp111_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 38 48 1 48 1 78 2 pcp111_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od38_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od38_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 38
        78 2 48 1) :=
  pcp111_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp111_od38_s0_boxes rfl pcp111_od38_s0_ok

theorem pcp111_od39_s0_0 :
    pcp111_odBoxOk 39
      ⟨80, 81, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od39_s0_1 :
    pcp111_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od39_s0_2 :
    pcp111_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od39_s0_3 :
    pcp111_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od39_s0_4 :
    pcp111_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od39_s0_5 :
    pcp111_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp111_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 5, 0, true⟩, ⟨81, 82, 2, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp111_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 39 48 1 48 1 80 2 pcp111_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od39_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od39_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 39
        80 2 48 1) :=
  pcp111_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp111_od39_s0_boxes rfl pcp111_od39_s0_ok

theorem pcp111_od40_s0_0 :
    pcp111_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od40_s0_1 :
    pcp111_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od40_s0_2 :
    pcp111_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od40_s0_3 :
    pcp111_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od40_s0_4 :
    pcp111_odBoxOk 40
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp111_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 5, 0, true⟩, ⟨83, 84, 2, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp111_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 40 48 1 48 1 82 2 pcp111_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od40_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od40_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 40
        82 2 48 1) :=
  pcp111_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp111_od40_s0_boxes rfl pcp111_od40_s0_ok

theorem pcp111_od41_s0_0 :
    pcp111_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od41_s0_1 :
    pcp111_odBoxOk 41
      ⟨85, 86, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od41_s0_2 :
    pcp111_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od41_s0_3 :
    pcp111_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od41_s0_4 :
    pcp111_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp111_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 5, 0, true⟩, ⟨85, 86, 2, 6, 4, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp111_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 41 48 1 48 1 84 2 pcp111_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od41_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od41_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 41
        84 2 48 1) :=
  pcp111_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp111_od41_s0_boxes rfl pcp111_od41_s0_ok

theorem pcp111_od42_s0_0 :
    pcp111_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od42_s0_1 :
    pcp111_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od42_s0_2 :
    pcp111_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od42_s0_3 :
    pcp111_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od42_s0_4 :
    pcp111_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp111_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp111_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 42 48 1 48 1 86 2 pcp111_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od42_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 42
        86 2 48 1) :=
  pcp111_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp111_od42_s0_boxes rfl pcp111_od42_s0_ok

theorem pcp111_od43_s0_0 :
    pcp111_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od43_s0_1 :
    pcp111_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od43_s0_2 :
    pcp111_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od43_s0_3 :
    pcp111_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp111_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp111_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 43 48 1 48 1 88 2 pcp111_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od43_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od43_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 43
        88 2 48 1) :=
  pcp111_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp111_od43_s0_boxes rfl pcp111_od43_s0_ok

theorem pcp111_od44_s0_0 :
    pcp111_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od44_s0_1 :
    pcp111_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od44_s0_2 :
    pcp111_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od44_s0_3 :
    pcp111_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp111_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp111_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 44 48 1 48 1 90 2 pcp111_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od44_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 44
        90 2 48 1) :=
  pcp111_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp111_od44_s0_boxes rfl pcp111_od44_s0_ok

theorem pcp111_od45_s0_0 :
    pcp111_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od45_s0_1 :
    pcp111_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od45_s0_2 :
    pcp111_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp111_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp111_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 45 48 1 48 1 92 2 pcp111_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od45_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 45
        92 2 48 1) :=
  pcp111_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp111_od45_s0_boxes rfl pcp111_od45_s0_ok

theorem pcp111_od46_s0_0 :
    pcp111_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp111_od46_s0_1 :
    pcp111_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp111_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp111_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 46 48 1 96 2 94 2 pcp111_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od46_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 46
        94 2 96 2) :=
  pcp111_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp111_od46_s0_boxes rfl pcp111_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
