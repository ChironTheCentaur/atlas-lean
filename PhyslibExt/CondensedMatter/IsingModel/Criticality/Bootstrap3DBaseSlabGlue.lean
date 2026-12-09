/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0c
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC2a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC2b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAM0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAM1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAM1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB10a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB10b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAC0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAC1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAC1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAC0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAC1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL35
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR35a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR35b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbb

/-!
# `Base` slab tile gluing (`P46-C2B-SLAB-GLUING`)

Exact rational KD-tree covers, emitted by `emit_slab_gluing.py`, of the rectangles of
the `Base` slab that the landed pure-kernel tiles cover:
* `ising_base_rect_excluded`: `[1/2, 324/625] × [1/2, 9/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

private lemma ising_base_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (64 : ℝ) / 125)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((2053 : ℝ) / 4000) with hs1 | hs0
  ·
    rcases le_total de ((51 : ℝ) / 100) with he1 | he0
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        rcases le_total ds ((1021 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm3LoAC1a_excluded.{u, v}
              ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS10_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1021 : ℝ) / 2000 ≤ (512 : ℝ) / 1000))
              ((by norm_num : (505 : ℝ) / 1000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (51 : ℝ) / 100 ≤ (510 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm3LoAC1b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS10_excluded.{u, v}
              ((by norm_num : (509 : ℝ) / 1000 ≤ (1021 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
              ((by norm_num : (505 : ℝ) / 1000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (51 : ℝ) / 100 ≤ (510 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((1017 : ℝ) / 2000) with he1 | he0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm6LoAC0_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000))
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAS00a_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAS00ba_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2034 : ℝ) / 4000 ≤ (1017 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (51 : ℝ) / 100 ≤ (2041 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        exact lm3LoAS11_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
          ((by norm_num : (510 : ℝ) / 1000 ≤ (51 : ℝ) / 100).trans he0)
          (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (513 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((2041 : ℝ) / 4000) with he1 | he0
        ·
          exact lm6LoAS00ba_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2034 : ℝ) / 4000 ≤ (51 : ℝ) / 100).trans he0)
            he1
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAS00bba_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            he0
            (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((1017 : ℝ) / 2000) with he1 | he0
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm6LoAC0_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (2053 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAS00a_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (2053 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm6LoAC1_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAD1_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (1017 : ℝ) / 2000 ≤ (1040 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((101 : ℝ) / 200) with he1 | he0
        ·
          exact b1aaa_0a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2500 : ℝ) / 5000 ≤ (1 : ℝ) / 2).trans he0)
            (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (2525 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB1aaa0b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2525 : ℝ) / 5000 ≤ (101 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (1017 : ℝ) / 2000 ≤ (2575 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((2041 : ℝ) / 4000) with he1 | he0
          ·
            exact lm6LoAS00ba_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (2053 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2034 : ℝ) / 4000 ≤ (1017 : ℝ) / 2000).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAS00bbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              he0
              (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAD1_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1010 : ℝ) / 2000 ≤ (1017 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1040 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact botB1aaa0b_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (2525 : ℝ) / 5000 ≤ (1017 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2575 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (64 : ℝ) / 125 ≤ de) (he1 : de ≤ (13 : ℝ) / 25)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
  ·
    rcases le_total de ((129 : ℝ) / 250) with he1 | he0
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        rcases le_total de ((513 : ℝ) / 1000) with he1 | he0
        ·
          exact lm3LoAS11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (510 : ℝ) / 1000 ≤ (64 : ℝ) / 125).trans he0)
            he1
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAS12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            he0
            (he1.trans (by norm_num : (129 : ℝ) / 250 ≤ (516 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoAD0_excluded.{u, v}
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
          hs1
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans he0)
          (he1.trans (by norm_num : (129 : ℝ) / 250 ≤ (1040 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        exact lm3LoAS13_excluded.{u, v}
          ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
          ((by norm_num : (1032 : ℝ) / 2000 ≤ (129 : ℝ) / 250).trans he0)
          (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1055 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoAD0_excluded.{u, v}
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
          hs1
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (129 : ℝ) / 250).trans he0)
          (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1040 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
    ·
      exact lm6LoAD1_excluded.{u, v}
        hs0
        (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
        ((by norm_num : (1010 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans he0)
        (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1040 : ℝ) / 2000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((103 : ℝ) / 200) with he1 | he0
      ·
        exact botB1aaa0b_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (2525 : ℝ) / 5000 ≤ (64 : ℝ) / 125).trans he0)
          (he1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2575 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact botB1aaa0c_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (2575 : ℝ) / 5000 ≤ (103 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (2625 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub2.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (64 : ℝ) / 125)
    (he0 : (13 : ℝ) / 25 ≤ de) (he1 : de ≤ (3 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((203 : ℝ) / 400) with hs1 | hs0
  ·
    rcases le_total de ((11 : ℝ) / 20) with he1 | he0
    ·
      rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm1LoAS0a_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS0b_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm1LoAS1a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS1b_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((211 : ℝ) / 400) with he1 | he0
        ·
          exact lm3LoAS0aab_excluded.{u, v}
            ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (2030 : ℝ) / 4000))
            ((by norm_num : (2065 : ℝ) / 4000 ≤ (13 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAS0b_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1LoAM0_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (550 : ℝ) / 1000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (625 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((47 : ℝ) / 80) with he1 | he0
          ·
            exact lm1LoAM1a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAM1b_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (1250 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((47 : ℝ) / 80) with he1 | he0
        ·
          exact lm3LoAM0a_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAM0b_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((11 : ℝ) / 20) with he1 | he0
    ·
      rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((211 : ℝ) / 400) with he1 | he0
        ·
          exact lm3LoAS0abb_excluded.{u, v}
            ((by norm_num : (2030 : ℝ) / 4000 ≤ (203 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
            ((by norm_num : (2065 : ℝ) / 4000 ≤ (13 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAS0b_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (203 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((211 : ℝ) / 400) with he1 | he0
        ·
          exact lm3LoAS13_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1032 : ℝ) / 2000 ≤ (13 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAS14_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((47 : ℝ) / 80) with he1 | he0
        ·
          exact lm3LoAM0a_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (203 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAM0b_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (203 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((47 : ℝ) / 80) with he1 | he0
        ·
          exact lm3LoAM1a_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAM1b_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub3.{u, v} {ds de : ℝ}
    (hs0 : (64 : ℝ) / 125 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (13 : ℝ) / 25 ≤ de) (he1 : de ≤ (3 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((11 : ℝ) / 20) with he1 | he0
  ·
    rcases le_total de ((107 : ℝ) / 200) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((2053 : ℝ) / 4000) with hs1 | hs0
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm6LoAL20aa_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              hs1
              ((by norm_num : (2080 : ℝ) / 4000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAL20b_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000))
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm6LoAL20ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2080 : ℝ) / 4000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAL20b_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (2053 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm6LoAR20_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1040 : ℝ) / 2000 ≤ (13 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((21 : ℝ) / 40) with he1 | he0
          ·
            exact botB1aaa0c_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (2575 : ℝ) / 5000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (21 : ℝ) / 40 ≤ (2625 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact botB1aaa1_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (2625 : ℝ) / 5000 ≤ (21 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (2750 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm6LoAL35_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1070 : ℝ) / 2000 ≤ (107 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((217 : ℝ) / 400) with he1 | he0
          ·
            exact lm6LoAR35a_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1070 : ℝ) / 2000 ≤ (107 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (217 : ℝ) / 400 ≤ (1085 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAR35b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1085 : ℝ) / 2000 ≤ (217 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact botB1aaa1_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (2625 : ℝ) / 5000 ≤ (107 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (2750 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((23 : ℝ) / 40) with he1 | he0
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((91 : ℝ) / 160) with he1 | he0
          ·
            exact lm6LoAM0aa_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2200 : ℝ) / 4000 ≤ (11 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (91 : ℝ) / 160 ≤ (2275 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAM0ab_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2275 : ℝ) / 4000 ≤ (91 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (23 : ℝ) / 40 ≤ (2350 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAM1a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 40 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact b1aab_0_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (2750 : ℝ) / 5000 ≤ (11 : ℝ) / 20).trans he0)
          (he1.trans (by norm_num : (23 : ℝ) / 40 ≤ (2875 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((47 : ℝ) / 80) with he1 | he0
          ·
            exact lm6LoAM0ab_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2275 : ℝ) / 4000 ≤ (23 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (2350 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAM0ba_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2350 : ℝ) / 4000 ≤ (47 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (2425 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((47 : ℝ) / 80) with he1 | he0
          ·
            exact lm6LoAM1a_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1100 : ℝ) / 2000 ≤ (23 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAM1b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (1250 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact b1aab_1_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (2875 : ℝ) / 5000 ≤ (23 : ℝ) / 40).trans he0)
          (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (3000 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub4.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (3 : ℝ) / 5 ≤ de) (he1 : de ≤ (27 : ℝ) / 40)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
  ·
    rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
    ·
      rcases le_total de ((53 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((5 : ℝ) / 8) with he1 | he0
          ·
            exact lm1LoAM0_excluded.{u, v}
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
              hs1
              ((by norm_num : (550 : ℝ) / 1000 ≤ (3 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (625 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAT0a_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((5 : ℝ) / 8) with he1 | he0
          ·
            exact lm1LoAM1b_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1175 : ℝ) / 2000 ≤ (3 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAT1a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1LoAT0b_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1325 : ℝ) / 2000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoAT1ba_excluded.{u, v}
            ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (2650 : ℝ) / 4000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (2725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((53 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((5 : ℝ) / 8) with he1 | he0
          ·
            exact lm3LoAM0b_excluded.{u, v}
              ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
              ((by norm_num : (1175 : ℝ) / 2000 ≤ (3 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAT0a_excluded.{u, v}
              ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
              ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((5 : ℝ) / 8) with he1 | he0
          ·
            exact lm3LoAM1b_excluded.{u, v}
              ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
              ((by norm_num : (1175 : ℝ) / 2000 ≤ (3 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAT1a_excluded.{u, v}
              ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
              ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm3LoAT0ba_excluded.{u, v}
            ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
            ((by norm_num : (2650 : ℝ) / 4000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (2725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAT1ba_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (2650 : ℝ) / 4000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (2725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((5 : ℝ) / 8) with he1 | he0
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((97 : ℝ) / 160) with he1 | he0
          ·
            exact lm6LoAM0ba_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2350 : ℝ) / 4000 ≤ (3 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (97 : ℝ) / 160 ≤ (2425 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAM0bb_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2425 : ℝ) / 4000 ≤ (97 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (2500 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAM1b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (3 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact b1ab_0_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (3000 : ℝ) / 5000 ≤ (3 : ℝ) / 5).trans he0)
          (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (3125 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm6LoAT0a_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (1350 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAT1a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (1350 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((13 : ℝ) / 20) with he1 | he0
        ·
          exact b1ab_1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3125 : ℝ) / 5000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (13 : ℝ) / 20 ≤ (3250 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact b1ab_2_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3250 : ℝ) / 5000 ≤ (13 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (3375 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub5.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (27 : ℝ) / 40 ≤ de) (he1 : de ≤ (29 : ℝ) / 40)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
  ·
    rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
    ·
      rcases le_total de ((7 : ℝ) / 10) with he1 | he0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1LoAT0b_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1325 : ℝ) / 2000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((109 : ℝ) / 160) with he1 | he0
          ·
            exact lm1LoAT1ba_excluded.{u, v}
              ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
              ((by norm_num : (2650 : ℝ) / 4000 ≤ (27 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (109 : ℝ) / 160 ≤ (2725 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAT1bb_excluded.{u, v}
              ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
              ((by norm_num : (2725 : ℝ) / 4000 ≤ (109 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (2800 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1LoB00_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (725 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB10a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
            ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (725 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((221 : ℝ) / 320) with he1 | he0
      ·
        rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((109 : ℝ) / 160) with he1 | he0
          ·
            exact lm3LoAT0ba_excluded.{u, v}
              ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
              ((by norm_num : (2650 : ℝ) / 4000 ≤ (27 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (109 : ℝ) / 160 ≤ (2725 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAT0bba_excluded.{u, v}
              ((by norm_num : (4048 : ℝ) / 8000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (4072 : ℝ) / 8000))
              ((by norm_num : (5450 : ℝ) / 8000 ≤ (109 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (221 : ℝ) / 320 ≤ (5525 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((109 : ℝ) / 160) with he1 | he0
          ·
            exact lm3LoAT1ba_excluded.{u, v}
              ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
              ((by norm_num : (2650 : ℝ) / 4000 ≤ (27 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (109 : ℝ) / 160 ≤ (2725 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAT1bb_excluded.{u, v}
              ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
              ((by norm_num : (2725 : ℝ) / 4000 ≤ (109 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (221 : ℝ) / 320 ≤ (2800 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((7 : ℝ) / 10) with he1 | he0
          ·
            exact lm3LoAT0bbb_excluded.{u, v}
              ((by norm_num : (4048 : ℝ) / 8000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (4072 : ℝ) / 8000))
              ((by norm_num : (5525 : ℝ) / 8000 ≤ (221 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (5600 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoB00a_excluded.{u, v}
              ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
              hs1
              ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
              (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (725 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((7 : ℝ) / 10) with he1 | he0
          ·
            exact lm3LoAT1bb_excluded.{u, v}
              ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
              ((by norm_num : (2725 : ℝ) / 4000 ≤ (221 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (2800 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoB10_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
              ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
              (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (750 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((7 : ℝ) / 10) with he1 | he0
        ·
          exact lm6LoAT0b_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1350 : ℝ) / 2000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB00_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((7 : ℝ) / 10) with he1 | he0
        ·
          exact lm6LoAT1b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1350 : ℝ) / 2000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((7 : ℝ) / 10) with he1 | he0
      ·
        rcases le_total de ((11 : ℝ) / 16) with he1 | he0
        ·
          exact b1ab_3a_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (6750 : ℝ) / 10000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 16 ≤ (6875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact b1ab_3b_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (6875 : ℝ) / 10000 ≤ (11 : ℝ) / 16).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (7000 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact botB1b0_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (3500 : ℝ) / 5000 ≤ (7 : ℝ) / 10).trans he0)
          (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (3750 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub6.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (29 : ℝ) / 40 ≤ de) (he1 : de ≤ (7 : ℝ) / 8)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
  ·
    rcases le_total de ((4 : ℝ) / 5) with he1 | he0
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm3LoB10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (700 : ℝ) / 1000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (750 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (750 : ℝ) / 1000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (800 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm6LoB00_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB01_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1500 : ℝ) / 2000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm3LoB12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB13a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm6LoB02_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1600 : ℝ) / 2000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (1700 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB03a_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1700 : ℝ) / 2000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (1750 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((4 : ℝ) / 5) with he1 | he0
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm6LoB10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1500 : ℝ) / 2000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact botB1b0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3500 : ℝ) / 5000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (3750 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB1b1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3750 : ℝ) / 5000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (4000 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm6LoB12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1600 : ℝ) / 2000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (1700 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB13a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1700 : ℝ) / 2000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (1750 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact botB1b2_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4000 : ℝ) / 5000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (4250 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB1b3a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4250 : ℝ) / 5000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (4375 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub7.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (7 : ℝ) / 8 ≤ de) (he1 : de ≤ (9 : ℝ) / 10)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
  ·
    rcases le_total de ((143 : ℝ) / 160) with he1 | he0
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact lm3LoB13ba_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB13bba_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (3550 : ℝ) / 4000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (3575 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact lm6LoB03ba_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB03bb_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1775 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
      ·
        exact lm3LoB13bbb_excluded.{u, v}
          ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
          ((by norm_num : (3575 : ℝ) / 4000 ≤ (143 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (3600 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoB03bb_excluded.{u, v}
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
          hs1
          ((by norm_num : (1775 : ℝ) / 2000 ≤ (143 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((143 : ℝ) / 160) with he1 | he0
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact lm6LoB13ba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB13bba_excluded.{u, v}
            ((by norm_num : (2058 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (2068 : ℝ) / 4000))
            ((by norm_num : (3550 : ℝ) / 4000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (3575 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact botB1b3ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (8750 : ℝ) / 10000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (8875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB1b3bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (8875 : ℝ) / 10000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (9000 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((517 : ℝ) / 1000) with hs1 | hs0
      ·
        exact lm6LoB13bbb_excluded.{u, v}
          ((by norm_num : (2058 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (2068 : ℝ) / 4000))
          ((by norm_num : (3575 : ℝ) / 4000 ≤ (143 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (3600 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact botB1b3bb_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (8875 : ℝ) / 10000 ≤ (143 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (9000 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub8.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (509 : ℝ) / 1000)
    (he0 : (29 : ℝ) / 40 ≤ de) (he1 : de ≤ (9 : ℝ) / 10)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((4 : ℝ) / 5) with he1 | he0
  ·
    rcases le_total de ((61 : ℝ) / 80) with he1 | he0
    ·
      rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1LoB01_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1450 : ℝ) / 2000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (61 : ℝ) / 80 ≤ (1525 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((3 : ℝ) / 4) with he1 | he0
          ·
            exact lm1LoB10b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (725 : ℝ) / 1000 ≤ (29 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (750 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoB11_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (750 : ℝ) / 1000 ≤ (3 : ℝ) / 4).trans he0)
              (he1.trans (by norm_num : (61 : ℝ) / 80 ≤ (800 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm3LoB00b_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (725 : ℝ) / 1000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (750 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB01a_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (750 : ℝ) / 1000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (61 : ℝ) / 80 ≤ (775 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1LoB02_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1525 : ℝ) / 2000 ≤ (61 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
            ((by norm_num : (750 : ℝ) / 1000 ≤ (61 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (800 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((31 : ℝ) / 40) with he1 | he0
        ·
          exact lm3LoB01a_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (750 : ℝ) / 1000 ≤ (61 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (31 : ℝ) / 40 ≤ (775 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB01b_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (775 : ℝ) / 1000 ≤ (31 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (800 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((7 : ℝ) / 8) with he1 | he0
        ·
          rcases le_total de ((17 : ℝ) / 20) with he1 | he0
          ·
            exact lm1LoB03_excluded.{u, v}
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
              hs1
              ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoB04a_excluded.{u, v}
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
              hs1
              ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
          ·
            exact lm1LoB04ba_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
              hs1
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoB04bb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((7 : ℝ) / 8) with he1 | he0
        ·
          rcases le_total de ((17 : ℝ) / 20) with he1 | he0
          ·
            exact lm1LoB12_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoB13a_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB13ba_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((7 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
        ·
          rcases le_total de ((17 : ℝ) / 20) with he1 | he0
          ·
            exact lm1LoB12_excluded.{u, v}
              ((by norm_num : (503 : ℝ) / 1000 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoB13a_excluded.{u, v}
              ((by norm_num : (503 : ℝ) / 1000 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((17 : ℝ) / 20) with he1 | he0
          ·
            exact lm3LoB02_excluded.{u, v}
              ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
              hs1
              ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoB03a_excluded.{u, v}
              ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
              hs1
              ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
        ·
          rcases le_total de ((71 : ℝ) / 80) with he1 | he0
          ·
            exact lm1LoB13bba_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoB13bbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1775 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((71 : ℝ) / 80) with he1 | he0
          ·
            exact lm3LoB03ba_excluded.{u, v}
              ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoB03bb_excluded.{u, v}
              ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
              ((by norm_num : (1775 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_base_rect_excluded_sub9.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (29 : ℝ) / 40 ≤ de) (he1 : de ≤ (9 : ℝ) / 10)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((7 : ℝ) / 8) with he1 | he0
  ·
    exact ising_base_rect_excluded_sub6.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_base_rect_excluded_sub7.{u, v}
      hs0
      hs1
      he0
      he1
      hM

private lemma ising_base_rect_excluded_sub10.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (3 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((13 : ℝ) / 25) with he1 | he0
  ·
    rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total ds ((501 : ℝ) / 1000) with hs1 | hs0
          ·
            rcases le_total de ((101 : ℝ) / 200) with he1 | he0
            ·
              exact lm1LoAC0_excluded.{u, v}
                ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
                hs1
                ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
                (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm1LoAS0a_excluded.{u, v}
                ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
                (hs1.trans (by norm_num : (501 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
                ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
                (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1055 : ℝ) / 2000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            rcases le_total de ((101 : ℝ) / 200) with he1 | he0
            ·
              exact lm1LoAC1_excluded.{u, v}
                hs0
                hs1
                ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
                (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm1LoAS0a_excluded.{u, v}
                ((by norm_num : (1000 : ℝ) / 2000 ≤ (501 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
                ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
                (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1055 : ℝ) / 2000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm1LoAC2a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS1a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((203 : ℝ) / 400) with hs1 | hs0
        ·
          rcases le_total de ((413 : ℝ) / 800) with he1 | he0
          ·
            rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
            ·
              rcases le_total de ((101 : ℝ) / 200) with he1 | he0
              ·
                exact lm1LoAC2b_excluded.{u, v}
                  hs0
                  (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
                  ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
                  (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              ·
                exact lm1LoAS1a_excluded.{u, v}
                  ((by norm_num : (1006 : ℝ) / 2000 ≤ (1009 : ℝ) / 2000).trans hs0)
                  (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
                  ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
                  (he1.trans (by norm_num : (413 : ℝ) / 800 ≤ (1055 : ℝ) / 2000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              rcases le_total de ((101 : ℝ) / 200) with he1 | he0
              ·
                exact lm3LoAC0_excluded.{u, v}
                  ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
                  (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (509 : ℝ) / 1000))
                  ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
                  (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              ·
                exact lm3LoAS0aaa_excluded.{u, v}
                  ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
                  (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (2030 : ℝ) / 4000))
                  ((by norm_num : (2020 : ℝ) / 4000 ≤ (101 : ℝ) / 200).trans he0)
                  (he1.trans (by norm_num : (413 : ℝ) / 800 ≤ (2065 : ℝ) / 4000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            rcases le_total ds ((253 : ℝ) / 500) with hs1 | hs0
            ·
              exact lm1LoAS1a_excluded.{u, v}
                ((by norm_num : (1006 : ℝ) / 2000 ≤ (1009 : ℝ) / 2000).trans hs0)
                (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
                ((by norm_num : (1010 : ℝ) / 2000 ≤ (413 : ℝ) / 800).trans he0)
                (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1055 : ℝ) / 2000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm3LoAS0aab_excluded.{u, v}
                ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
                (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (2030 : ℝ) / 4000))
                ((by norm_num : (2065 : ℝ) / 4000 ≤ (413 : ℝ) / 800).trans he0)
                (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (2110 : ℝ) / 4000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((413 : ℝ) / 800) with he1 | he0
          ·
            rcases le_total de ((101 : ℝ) / 200) with he1 | he0
            ·
              exact lm3LoAC0_excluded.{u, v}
                ((by norm_num : (506 : ℝ) / 1000 ≤ (203 : ℝ) / 400).trans hs0)
                hs1
                ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
                (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm3LoAS0aba_excluded.{u, v}
                ((by norm_num : (2030 : ℝ) / 4000 ≤ (203 : ℝ) / 400).trans hs0)
                (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
                ((by norm_num : (2020 : ℝ) / 4000 ≤ (101 : ℝ) / 200).trans he0)
                (he1.trans (by norm_num : (413 : ℝ) / 800 ≤ (2065 : ℝ) / 4000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS0abb_excluded.{u, v}
              ((by norm_num : (2030 : ℝ) / 4000 ≤ (203 : ℝ) / 400).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
              ((by norm_num : (2065 : ℝ) / 4000 ≤ (413 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((64 : ℝ) / 125) with he1 | he0
      ·
        exact ising_base_rect_excluded_sub0.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      ·
        exact ising_base_rect_excluded_sub1.{u, v}
          hs0
          hs1
          he0
          he1
          hM
  ·
    rcases le_total ds ((64 : ℝ) / 125) with hs1 | hs0
    ·
      exact ising_base_rect_excluded_sub2.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    ·
      exact ising_base_rect_excluded_sub3.{u, v}
        hs0
        hs1
        he0
        he1
        hM

private lemma ising_base_rect_excluded_sub11.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (3 : ℝ) / 5 ≤ de) (he1 : de ≤ (9 : ℝ) / 10)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((29 : ℝ) / 40) with he1 | he0
  ·
    rcases le_total de ((27 : ℝ) / 40) with he1 | he0
    ·
      exact ising_base_rect_excluded_sub4.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    ·
      exact ising_base_rect_excluded_sub5.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  ·
    rcases le_total ds ((509 : ℝ) / 1000) with hs1 | hs0
    ·
      exact ising_base_rect_excluded_sub8.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    ·
      exact ising_base_rect_excluded_sub9.{u, v}
        hs0
        hs1
        he0
        he1
        hM

/-- Exact 2D rational tile exclusion of the `base` slab `[1/2, 324/625] × [1/2, 9/10]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_base_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (1 / 2) (324 / 625) (1 / 2) (9 / 10) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((3 : ℝ) / 5) with he1 | he0
  ·
    exact ising_base_rect_excluded_sub10.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_base_rect_excluded_sub11.{u, v}
      hs0
      hs1
      he0
      he1
      hM

end Bootstrap3D
end Criticality
end Ising
end StatMech
