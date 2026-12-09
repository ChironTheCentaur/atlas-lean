/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1bb

/-!
# `Top` slab tile gluing (`P46-C2B-SLAB-GLUING`)

Exact rational KD-tree covers, emitted by `emit_slab_gluing.py`, of the rectangles of
the `Top` slab that the landed pure-kernel tiles cover:
* `ising_top_rect_excluded`: `[517/1000, 324/625] × [57/40, 73/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

/-- Exact 2D rational tile exclusion of the `top` slab `[517/1000, 324/625] × [57/40, 73/50]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_top_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (517 / 1000) (324 / 625) (57 / 40) (73 / 50) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
  ·
    rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    ·
      rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      ·
        exact top_0_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          he0
          hM
      ·
        exact top_0b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
          he0
          hM
    ·
      exact top_1a_excluded.{u, v}
        ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
        hs1
        he0
        hM
  ·
    rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
    ·
      exact top_1ba_excluded.{u, v}
        ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
        hs1
        he0
        hM
    ·
      exact top_1bb_excluded.{u, v}
        hs0
        (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
        he0
        hM

end Bootstrap3D
end Criticality
end Ising
end StatMech
