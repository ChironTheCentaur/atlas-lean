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
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbb

/-!
# `Bottom` slab tile gluing (`P46-C2B-SLAB-GLUING`)

Exact rational KD-tree covers, emitted by `emit_slab_gluing.py`, of the rectangles of
the `Bottom` slab that the landed pure-kernel tiles cover:
* `ising_bottom_lo_rect_excluded`: `[517/1000, 324/625] × [1/2, 6/5]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

private lemma ising_bottom_lo_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (9 : ℝ) / 10)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((27 : ℝ) / 40) with he1 | he0
  ·
    rcases le_total de ((23 : ℝ) / 40) with he1 | he0
    ·
      rcases le_total de ((21 : ℝ) / 40) with he1 | he0
      ·
        rcases le_total de ((103 : ℝ) / 200) with he1 | he0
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
              (he1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2575 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB1aaa0c_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2575 : ℝ) / 5000 ≤ (103 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 40 ≤ (2625 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((11 : ℝ) / 20) with he1 | he0
        ·
          exact botB1aaa1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2625 : ℝ) / 5000 ≤ (21 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (2750 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact b1aab_0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2750 : ℝ) / 5000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 40 ≤ (2875 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((5 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total de ((3 : ℝ) / 5) with he1 | he0
        ·
          exact b1aab_1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2875 : ℝ) / 5000 ≤ (23 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (3000 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact b1ab_0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3000 : ℝ) / 5000 ≤ (3 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (3125 : ℝ) / 5000))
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
  ·
    rcases le_total de ((4 : ℝ) / 5) with he1 | he0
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
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact botB1b0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3500 : ℝ) / 5000 ≤ (7 : ℝ) / 10).trans he0)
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
      rcases le_total de ((7 : ℝ) / 8) with he1 | he0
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
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (9000 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_lo_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (9 : ℝ) / 10 ≤ de) (he1 : de ≤ (6 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((357 : ℝ) / 320) with he1 | he0
  ·
    rcases le_total de ((83 : ℝ) / 80) with he1 | he0
    ·
      rcases le_total de ((1 : ℝ) / 1) with he1 | he0
      ·
        rcases le_total de ((19 : ℝ) / 20) with he1 | he0
        ·
          exact botB2a0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4500 : ℝ) / 5000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (4750 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2a1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4750 : ℝ) / 5000 ≤ (19 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (5000 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((41 : ℝ) / 40) with he1 | he0
        ·
          exact botB2a2a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (5000 : ℝ) / 5000 ≤ (1 : ℝ) / 1).trans he0)
            (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (5125 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2a2ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10250 : ℝ) / 10000 ≤ (41 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (83 : ℝ) / 80 ≤ (10375 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((87 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((21 : ℝ) / 20) with he1 | he0
        ·
          exact botB2a2bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10375 : ℝ) / 10000 ≤ (83 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 20 ≤ (10500 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2ba0_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10500 : ℝ) / 10000 ≤ (21 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (10875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((177 : ℝ) / 160) with he1 | he0
        ·
          exact botB2ba1a_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (21750 : ℝ) / 20000 ≤ (87 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (177 : ℝ) / 160 ≤ (22125 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2ba1ba_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (44250 : ℝ) / 40000 ≤ (177 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (357 : ℝ) / 320 ≤ (44625 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((189 : ℝ) / 160) with he1 | he0
    ·
      rcases le_total de ((9 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total de ((717 : ℝ) / 640) with he1 | he0
        ·
          exact botB2ba1bba_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (89250 : ℝ) / 80000 ≤ (357 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (717 : ℝ) / 640 ≤ (89625 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2ba1bbb_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (89625 : ℝ) / 80000 ≤ (717 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 8 ≤ (90000 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((93 : ℝ) / 80) with he1 | he0
        ·
          exact botB2bb0_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (11250 : ℝ) / 10000 ≤ (9 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (93 : ℝ) / 80 ≤ (11625 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2bb1a_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (23250 : ℝ) / 20000 ≤ (93 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (189 : ℝ) / 160 ≤ (23625 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((153 : ℝ) / 128) with he1 | he0
      ·
        rcases le_total de ((381 : ℝ) / 320) with he1 | he0
        ·
          exact botB2bb1ba_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (47250 : ℝ) / 40000 ≤ (189 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (47625 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2bb1bba_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (95250 : ℝ) / 80000 ≤ (381 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (153 : ℝ) / 128 ≤ (95625 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((1533 : ℝ) / 1280) with he1 | he0
        ·
          exact botB2bb1bbba_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (191250 : ℝ) / 160000 ≤ (153 : ℝ) / 128).trans he0)
            (he1.trans (by norm_num : (1533 : ℝ) / 1280 ≤ (191625 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact botB2bb1bbbb_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (191625 : ℝ) / 160000 ≤ (1533 : ℝ) / 1280).trans he0)
            (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (192000 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

/-- Exact 2D rational tile exclusion of the `bottom_lo` slab `[517/1000, 324/625] × [1/2, 6/5]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_bottom_lo_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (517 / 1000) (324 / 625) (1 / 2) (6 / 5) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((9 : ℝ) / 10) with he1 | he0
  ·
    exact ising_bottom_lo_rect_excluded_sub0.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_bottom_lo_rect_excluded_sub1.{u, v}
      hs0
      hs1
      he0
      he1
      hM

end Bootstrap3D
end Criticality
end Ising
end StatMech
