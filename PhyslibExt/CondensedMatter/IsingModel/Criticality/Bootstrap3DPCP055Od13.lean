/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP055Core

/-!
# Parent Odd Continuum Chunk 13 for `[129/250,517/1000]x[961/800,969/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp055_od43_s0_0 :
    pcp055_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp055_od43_s0_1 :
    pcp055_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od43_s0_2 :
    pcp055_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od43_s0_3 :
    pcp055_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp055_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp055_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 43 48 1 48 1 88 2 pcp055_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od43_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od43_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 43
        88 2 48 1) :=
  pcp055_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp055_od43_s0_boxes rfl pcp055_od43_s0_ok

theorem pcp055_od44_s0_0 :
    pcp055_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp055_od44_s0_1 :
    pcp055_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od44_s0_2 :
    pcp055_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od44_s0_3 :
    pcp055_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp055_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp055_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 44 48 1 48 1 90 2 pcp055_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od44_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 44
        90 2 48 1) :=
  pcp055_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp055_od44_s0_boxes rfl pcp055_od44_s0_ok

theorem pcp055_od45_s0_0 :
    pcp055_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp055_od45_s0_1 :
    pcp055_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od45_s0_2 :
    pcp055_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp055_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp055_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 45 48 1 48 1 92 2 pcp055_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od45_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 45
        92 2 48 1) :=
  pcp055_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp055_od45_s0_boxes rfl pcp055_od45_s0_ok

theorem pcp055_od46_s0_0 :
    pcp055_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp055_od46_s0_1 :
    pcp055_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp055_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp055_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 46 48 1 96 2 94 2 pcp055_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od46_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 46
        94 2 96 2) :=
  pcp055_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp055_od46_s0_boxes rfl pcp055_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
