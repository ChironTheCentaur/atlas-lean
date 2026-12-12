/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5R00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbaba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S101
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S102
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S105
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S106
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S200
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S201
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S202
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S206
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbb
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
# `Bottom` slab tile gluing with named holes (`P46-C2B-SLAB-GLUING`)

Exact rational KD-tree cover (emitted by `emit_slab_gluing.py`) of the `Bottom` slab
`[517/1000, 324/625] × [1/2, 7/5]` by `124` landed pure-kernel tiles and the `9`
cells no landed tile covers yet (`0.1841` of the slab's area). Each such cell
is one field of `BottomSlabHoles`; the slab exclusion
`ising_bottom_slab_excluded_of_holes` assumes only `BottomSlabHoles`.
A tile push shrinks or removes fields when the module is re-emitted.

| field | `Δ_σ` | `Δ_ε` |
| --- | --- | --- |
| `hole0` | `[517/1000, 10347/20000]` | `[2767/2000, 174/125]` |
| `hole1` | `[517/1000, 5177/10000]` | `[349/250, 7/5]` |
| `hole2` | `[517/1000, 324/625]` | `[6/5, 627/500]` |
| `hole3` | `[517/1000, 324/625]` | `[63/50, 657/500]` |
| `hole4` | `[517/1000, 324/625]` | `[53/40, 137/100]` |
| `hole5` | `[10347/20000, 5177/10000]` | `[33187/24000, 174/125]` |
| `hole6` | `[5177/10000, 324/625]` | `[2767/2000, 174/125]` |
| `hole7` | `[5177/10000, 324/625]` | `[174/125, 557/400]` |
| `hole8` | `[5177/10000, 324/625]` | `[2793/2000, 7/5]` |
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

universe u v

/-- The cells of the `Bottom` slab that no landed tile covers yet, each as the statement
that the `Λ = 15` mixed system has no solution there. -/
structure BottomSlabHoles : Prop where
  hole0 : ∀ {ds de : ℝ}, (517 : ℝ) / 1000 ≤ ds → ds ≤ (10347 : ℝ) / 20000 →
    (2767 : ℝ) / 2000 ≤ de → de ≤ (174 : ℝ) / 125 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole1 : ∀ {ds de : ℝ}, (517 : ℝ) / 1000 ≤ ds → ds ≤ (5177 : ℝ) / 10000 →
    (349 : ℝ) / 250 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole2 : ∀ {ds de : ℝ}, (517 : ℝ) / 1000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (6 : ℝ) / 5 ≤ de → de ≤ (627 : ℝ) / 500 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole3 : ∀ {ds de : ℝ}, (517 : ℝ) / 1000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (63 : ℝ) / 50 ≤ de → de ≤ (657 : ℝ) / 500 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole4 : ∀ {ds de : ℝ}, (517 : ℝ) / 1000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (53 : ℝ) / 40 ≤ de → de ≤ (137 : ℝ) / 100 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole5 : ∀ {ds de : ℝ}, (10347 : ℝ) / 20000 ≤ ds → ds ≤ (5177 : ℝ) / 10000 →
    (33187 : ℝ) / 24000 ≤ de → de ≤ (174 : ℝ) / 125 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole6 : ∀ {ds de : ℝ}, (5177 : ℝ) / 10000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (2767 : ℝ) / 2000 ≤ de → de ≤ (174 : ℝ) / 125 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole7 : ∀ {ds de : ℝ}, (5177 : ℝ) / 10000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (174 : ℝ) / 125 ≤ de → de ≤ (557 : ℝ) / 400 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole8 : ∀ {ds de : ℝ}, (5177 : ℝ) / 10000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (2793 : ℝ) / 2000 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de

private lemma ising_bottom_slab_excluded_of_holes_sub0 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (83 : ℝ) / 80 ≤ de) (he1 : de ≤ (153 : ℝ) / 128)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((717 : ℝ) / 640) with he1 | he0
  · rcases le_total de ((177 : ℝ) / 160) with he1 | he0
    · rcases le_total de ((87 : ℝ) / 80) with he1 | he0
      · rcases le_total de ((21 : ℝ) / 20) with he1 | he0
        · exact botB2a2bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10375 : ℝ) / 10000 ≤ (83 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 20 ≤ (10500 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2ba0_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10500 : ℝ) / 10000 ≤ (21 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (10875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2ba1a_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (21750 : ℝ) / 20000 ≤ (87 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (177 : ℝ) / 160 ≤ (22125 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((357 : ℝ) / 320) with he1 | he0
      · exact botB2ba1ba_excluded.{u, v}
          ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
          ((by norm_num : (44250 : ℝ) / 40000 ≤ (177 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (357 : ℝ) / 320 ≤ (44625 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2ba1bba_excluded.{u, v}
          ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
          ((by norm_num : (89250 : ℝ) / 80000 ≤ (357 : ℝ) / 320).trans he0)
          (he1.trans (by norm_num : (717 : ℝ) / 640 ≤ (89625 : ℝ) / 80000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((189 : ℝ) / 160) with he1 | he0
    · rcases le_total de ((93 : ℝ) / 80) with he1 | he0
      · rcases le_total de ((9 : ℝ) / 8) with he1 | he0
        · exact botB2ba1bbb_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (89625 : ℝ) / 80000 ≤ (717 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 8 ≤ (90000 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2bb0_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (11250 : ℝ) / 10000 ≤ (9 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (93 : ℝ) / 80 ≤ (11625 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2bb1a_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (23250 : ℝ) / 20000 ≤ (93 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (189 : ℝ) / 160 ≤ (23625 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((381 : ℝ) / 320) with he1 | he0
      · exact botB2bb1ba_excluded.{u, v}
          ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
          ((by norm_num : (47250 : ℝ) / 40000 ≤ (189 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (47625 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2bb1bba_excluded.{u, v}
          ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
          ((by norm_num : (95250 : ℝ) / 80000 ≤ (381 : ℝ) / 320).trans he0)
          (he1.trans (by norm_num : (153 : ℝ) / 128 ≤ (95625 : ℝ) / 80000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub1 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (153 : ℝ) / 128 ≤ de) (he1 : de ≤ (2631 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((1257 : ℝ) / 1000) with he1 | he0
  · rcases le_total de ((627 : ℝ) / 500) with he1 | he0
    · rcases le_total de ((6 : ℝ) / 5) with he1 | he0
      · rcases le_total de ((1533 : ℝ) / 1280) with he1 | he0
        · exact botB2bb1bbba_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (191250 : ℝ) / 160000 ≤ (153 : ℝ) / 128).trans he0)
            (he1.trans (by norm_num : (1533 : ℝ) / 1280 ≤ (191625 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2bb1bbbb_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (191625 : ℝ) / 160000 ≤ (1533 : ℝ) / 1280).trans he0)
            (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (192000 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact P.hole2
          hs0
          hs1
          he0
          he1
          hM
    · rcases le_total de ((2511 : ℝ) / 2000) with he1 | he0
      · exact b3a_09aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12540 : ℝ) / 10000 ≤ (627 : ℝ) / 500).trans he0)
          (he1.trans (by norm_num : (2511 : ℝ) / 2000 ≤ (12555 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3a_09ab_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12555 : ℝ) / 10000 ≤ (2511 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (1257 : ℝ) / 1000 ≤ (12570 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((63 : ℝ) / 50) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((5037 : ℝ) / 4000) with he1 | he0
        · rcases le_total de ((2517 : ℝ) / 2000) with he1 | he0
          · exact b3a_09ba_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (12570 : ℝ) / 10000 ≤ (1257 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (2517 : ℝ) / 2000 ≤ (12585 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b3a_09bbaa_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (25170 : ℝ) / 20000 ≤ (2517 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (5037 : ℝ) / 4000 ≤ (25185 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
          · exact b3a_09bbaba_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (25185 : ℝ) / 20000 ≤ (5037 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (63 : ℝ) / 50 ≤ (25200 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b3a_09bbabb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (25185 : ℝ) / 20000 ≤ (5037 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (63 : ℝ) / 50 ≤ (25200 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((2517 : ℝ) / 2000) with he1 | he0
        · exact b3a_09ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12570 : ℝ) / 10000 ≤ (1257 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2517 : ℝ) / 2000 ≤ (12585 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_09bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12585 : ℝ) / 10000 ≤ (2517 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (63 : ℝ) / 50 ≤ (12600 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((657 : ℝ) / 500) with he1 | he0
        · exact P.hole3
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (324 : ℝ) / 625))
            he0
            he1
            hM
        · exact b3b_09aaa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13140 : ℝ) / 10000 ≤ (657 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2631 : ℝ) / 2000 ≤ (13155 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((657 : ℝ) / 500) with he1 | he0
        · exact P.hole3
            ((by norm_num : (517 : ℝ) / 1000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            he0
            he1
            hM
        · exact b3b_09aab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13140 : ℝ) / 10000 ≤ (657 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2631 : ℝ) / 2000 ≤ (13155 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub2 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2631 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1057 : ℝ) / 800)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((5277 : ℝ) / 4000) with he1 | he0
  · rcases le_total de ((2637 : ℝ) / 2000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((1317 : ℝ) / 1000) with he1 | he0
        · exact b3b_09aba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13155 : ℝ) / 10000 ≤ (2631 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1317 : ℝ) / 1000 ≤ (13170 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_09baa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13170 : ℝ) / 10000 ≤ (1317 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2637 : ℝ) / 2000 ≤ (13185 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1317 : ℝ) / 1000) with he1 | he0
        · exact b3b_09abb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13155 : ℝ) / 10000 ≤ (2631 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1317 : ℝ) / 1000 ≤ (13170 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_09bab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13170 : ℝ) / 10000 ≤ (1317 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2637 : ℝ) / 2000 ≤ (13185 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b3b_09bbaa_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
          ((by norm_num : (26370 : ℝ) / 20000 ≤ (2637 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (5277 : ℝ) / 4000 ≤ (26385 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3b_09bbba_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (26370 : ℝ) / 20000 ≤ (2637 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (5277 : ℝ) / 4000 ≤ (26385 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
        · exact b3b_09bbaba_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00aaa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26400 : ℝ) / 20000 ≤ (33 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (26425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
        · exact b3b_09bbabb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00aaa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26400 : ℝ) / 20000 ≤ (33 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (26425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2113 : ℝ) / 1600) with he1 | he0
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
          · exact b3b_09bbbba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00abaa_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (26400 : ℝ) / 20000 ≤ (33 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (2113 : ℝ) / 1600 ≤ (26425 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
          · exact b3b_09bbbbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00ababa_excluded.{u, v}
              ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (52800 : ℝ) / 40000 ≤ (33 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (2113 : ℝ) / 1600 ≤ (52825 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · exact b4_00abaa_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (26400 : ℝ) / 20000 ≤ (2113 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (26425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00ababb_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (52825 : ℝ) / 40000 ≤ (2113 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (52850 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub3 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1057 : ℝ) / 800 ≤ de) (he1 : de ≤ (1097 : ℝ) / 800)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((53 : ℝ) / 40) with he1 | he0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((1059 : ℝ) / 800) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((529 : ℝ) / 400) with he1 | he0
          · exact b4_00aab_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (26425 : ℝ) / 20000 ≤ (1057 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (529 : ℝ) / 400 ≤ (26450 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00baa_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (26450 : ℝ) / 20000 ≤ (529 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1059 : ℝ) / 800 ≤ (26475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((529 : ℝ) / 400) with he1 | he0
          · exact b4_00abba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (26425 : ℝ) / 20000 ≤ (1057 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (529 : ℝ) / 400 ≤ (26450 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00bba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (26450 : ℝ) / 20000 ≤ (529 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1059 : ℝ) / 800 ≤ (26475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b4_00bab_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26475 : ℝ) / 20000 ≤ (1059 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 40 ≤ (26500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00bbb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26475 : ℝ) / 20000 ≤ (1059 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 40 ≤ (26500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1059 : ℝ) / 800) with he1 | he0
      · rcases le_total de ((529 : ℝ) / 400) with he1 | he0
        · exact b4_00abbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26425 : ℝ) / 20000 ≤ (1057 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (529 : ℝ) / 400 ≤ (26450 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00bba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26450 : ℝ) / 20000 ≤ (529 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1059 : ℝ) / 800 ≤ (26475 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_00bbb_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (26475 : ℝ) / 20000 ≤ (1059 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (53 : ℝ) / 40 ≤ (26500 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((137 : ℝ) / 100) with he1 | he0
      · exact P.hole4
          hs0
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (324 : ℝ) / 625))
          he0
          he1
          hM
      · exact b4_10aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13700 : ℝ) / 10000 ≤ (137 : ℝ) / 100).trans he0)
          (he1.trans (by norm_num : (1097 : ℝ) / 800 ≤ (13725 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((137 : ℝ) / 100) with he1 | he0
      · exact P.hole4
          ((by norm_num : (517 : ℝ) / 1000 ≤ (5177 : ℝ) / 10000).trans hs0)
          hs1
          he0
          he1
          hM
      · exact b4_10aba_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27400 : ℝ) / 20000 ≤ (137 : ℝ) / 100).trans he0)
          (he1.trans (by norm_num : (1097 : ℝ) / 800 ≤ (27425 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub4 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1097 : ℝ) / 800 ≤ de) (he1 : de ≤ (66017 : ℝ) / 48000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2199 : ℝ) / 1600) with he1 | he0
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((1099 : ℝ) / 800) with he1 | he0
      · rcases le_total de ((549 : ℝ) / 400) with he1 | he0
        · exact b4_10aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13700 : ℝ) / 10000 ≤ (1097 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (549 : ℝ) / 400 ≤ (13725 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_10baa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · exact b4_10babaa_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
            ((by norm_num : (54950 : ℝ) / 40000 ≤ (1099 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (54975 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_10babb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27475 : ℝ) / 20000 ≤ (1099 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (27500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1099 : ℝ) / 800) with he1 | he0
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((549 : ℝ) / 400) with he1 | he0
          · exact b4_10abb_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (27425 : ℝ) / 20000 ≤ (1097 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (549 : ℝ) / 400 ≤ (27450 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_10bbaa_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((549 : ℝ) / 400) with he1 | he0
          · exact b4_10abb_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (27425 : ℝ) / 20000 ≤ (1097 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (549 : ℝ) / 400 ≤ (27450 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_10bbab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · exact b4_10bbba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27475 : ℝ) / 20000 ≤ (1099 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (27500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_10bbbba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (54950 : ℝ) / 40000 ≤ (1099 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (54975 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
        · exact b4_10babab_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
            ((by norm_num : (54975 : ℝ) / 40000 ≤ (2199 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (55000 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5a_00_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82500 : ℝ) / 60000 ≤ (11 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (82585 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
        · exact b4_10babb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27475 : ℝ) / 20000 ≤ (2199 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (27500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5a_00_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82500 : ℝ) / 60000 ≤ (11 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (82585 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
        · exact b4_10bbba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27475 : ℝ) / 20000 ≤ (2199 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (27500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_00aa_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
            ((by norm_num : (165000 : ℝ) / 120000 ≤ (11 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (165085 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
        · exact b4_10bbbbb_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (54975 : ℝ) / 40000 ≤ (2199 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (55000 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_00aba_excluded.{u, v}
            ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
            ((by norm_num : (330000 : ℝ) / 240000 ≤ (11 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (330085 : ℝ) / 240000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub5 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (66017 : ℝ) / 48000 ≤ de) (he1 : de ≤ (5517 : ℝ) / 4000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((11017 : ℝ) / 8000) with he1 | he0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((16517 : ℝ) / 12000) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b5a_00_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82500 : ℝ) / 60000 ≤ (66017 : ℝ) / 48000).trans he0)
            (he1.trans (by norm_num : (16517 : ℝ) / 12000 ≤ (82585 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((33017 : ℝ) / 24000) with he1 | he0
          · exact b5ar_00aa_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
              ((by norm_num : (165000 : ℝ) / 120000 ≤ (66017 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (33017 : ℝ) / 24000 ≤ (165085 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5ar_00b_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62208 : ℝ) / 120000))
              ((by norm_num : (165085 : ℝ) / 120000 ≤ (33017 : ℝ) / 24000).trans he0)
              (he1.trans (by norm_num : (16517 : ℝ) / 12000 ≤ (165170 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b5a_01_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82585 : ℝ) / 60000 ≤ (16517 : ℝ) / 12000).trans he0)
            (he1.trans (by norm_num : (11017 : ℝ) / 8000 ≤ (82670 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_01a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165170 : ℝ) / 120000 ≤ (16517 : ℝ) / 12000).trans he0)
            (he1.trans (by norm_num : (11017 : ℝ) / 8000 ≤ (165255 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((16517 : ℝ) / 12000) with he1 | he0
      · rcases le_total de ((33017 : ℝ) / 24000) with he1 | he0
        · exact b5ar_00abb_excluded.{u, v}
            ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
            ((by norm_num : (330085 : ℝ) / 240000 ≤ (66017 : ℝ) / 48000).trans he0)
            (he1.trans (by norm_num : (33017 : ℝ) / 24000 ≤ (330170 : ℝ) / 240000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_00b_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165085 : ℝ) / 120000 ≤ (33017 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (16517 : ℝ) / 12000 ≤ (165170 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5ar_01a_excluded.{u, v}
          ((by norm_num : (62124 : ℝ) / 120000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
          ((by norm_num : (165170 : ℝ) / 120000 ≤ (16517 : ℝ) / 12000).trans he0)
          (he1.trans (by norm_num : (11017 : ℝ) / 8000 ≤ (165255 : ℝ) / 120000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((8267 : ℝ) / 6000) with he1 | he0
      · exact b5a_01_excluded.{u, v}
          ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
          ((by norm_num : (82585 : ℝ) / 60000 ≤ (11017 : ℝ) / 8000).trans he0)
          (he1.trans (by norm_num : (8267 : ℝ) / 6000 ≤ (82670 : ℝ) / 60000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5a_02_excluded.{u, v}
          ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
          ((by norm_num : (82670 : ℝ) / 60000 ≤ (8267 : ℝ) / 6000).trans he0)
          (he1.trans (by norm_num : (5517 : ℝ) / 4000 ≤ (82755 : ℝ) / 60000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((8267 : ℝ) / 6000) with he1 | he0
      · exact b5ar_01b_excluded.{u, v}
          ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
          ((by norm_num : (165255 : ℝ) / 120000 ≤ (11017 : ℝ) / 8000).trans he0)
          (he1.trans (by norm_num : (8267 : ℝ) / 6000 ≤ (165340 : ℝ) / 120000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5ar_02_excluded.{u, v}
          ((by norm_num : (31062 : ℝ) / 60000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (31104 : ℝ) / 60000))
          ((by norm_num : (82670 : ℝ) / 60000 ≤ (8267 : ℝ) / 6000).trans he0)
          (he1.trans (by norm_num : (5517 : ℝ) / 4000 ≤ (82755 : ℝ) / 60000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub6 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (5517 : ℝ) / 4000 ≤ de) (he1 : de ≤ (66391 : ℝ) / 48000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((3317 : ℝ) / 2400) with he1 | he0
  · rcases le_total de ((11051 : ℝ) / 8000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((2071 : ℝ) / 1500) with he1 | he0
        · exact b5a_03_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82755 : ℝ) / 60000 ≤ (5517 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2071 : ℝ) / 1500 ≤ (82840 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5a_04_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82840 : ℝ) / 60000 ≤ (2071 : ℝ) / 1500).trans he0)
            (he1.trans (by norm_num : (11051 : ℝ) / 8000 ≤ (82925 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((2071 : ℝ) / 1500) with he1 | he0
        · exact b5ar_03_excluded.{u, v}
            ((by norm_num : (31062 : ℝ) / 60000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (31104 : ℝ) / 60000))
            ((by norm_num : (82755 : ℝ) / 60000 ≤ (5517 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2071 : ℝ) / 1500 ≤ (82840 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_04a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165680 : ℝ) / 120000 ≤ (2071 : ℝ) / 1500).trans he0)
            (he1.trans (by norm_num : (11051 : ℝ) / 8000 ≤ (165765 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b5a_04_excluded.{u, v}
          ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
          ((by norm_num : (82840 : ℝ) / 60000 ≤ (11051 : ℝ) / 8000).trans he0)
          (he1.trans (by norm_num : (3317 : ℝ) / 2400 ≤ (82925 : ℝ) / 60000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5ar_04b_excluded.{u, v}
          ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
          ((by norm_num : (165765 : ℝ) / 120000 ≤ (11051 : ℝ) / 8000).trans he0)
          (he1.trans (by norm_num : (3317 : ℝ) / 2400 ≤ (165850 : ℝ) / 120000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((33187 : ℝ) / 24000) with he1 | he0
        · exact b5a5sh_00_excluded.{u, v}
            ((by norm_num : (62040 : ℝ) / 120000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (62082 : ℝ) / 120000))
            ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
            (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5a5sh_01_excluded.{u, v}
            ((by norm_num : (62040 : ℝ) / 120000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (62082 : ℝ) / 120000))
            ((by norm_num : (165935 : ℝ) / 120000 ≤ (33187 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (166020 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((33187 : ℝ) / 24000) with he1 | he0
        · exact b5a5r_00_excluded.{u, v}
            ((by norm_num : (62082 : ℝ) / 120000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (62124 : ℝ) / 120000))
            ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
            (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole5
            hs0
            hs1
            he0
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (174 : ℝ) / 125))
            hM
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((33187 : ℝ) / 24000) with he1 | he0
        · exact b5art5_00a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
            (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5art5_00ba_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
            ((by norm_num : (165935 : ℝ) / 120000 ≤ (33187 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (166020 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((33187 : ℝ) / 24000) with he1 | he0
        · exact b5art5_00a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
            (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5art5_00bba_excluded.{u, v}
            ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
            ((by norm_num : (331870 : ℝ) / 240000 ≤ (33187 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (331955 : ℝ) / 240000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub7 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (66391 : ℝ) / 48000 ≤ de) (he1 : de ≤ (2787 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((557 : ℝ) / 400) with he1 | he0
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
          · exact b5a5sh_01_excluded.{u, v}
              ((by norm_num : (62040 : ℝ) / 120000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (62082 : ℝ) / 120000))
              ((by norm_num : (165935 : ℝ) / 120000 ≤ (66391 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (166020 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact P.hole0
              hs0
              hs1
              he0
              he1
              hM
        · exact P.hole5
            hs0
            hs1
            ((by norm_num : (33187 : ℝ) / 24000 ≤ (66391 : ℝ) / 48000).trans he0)
            he1
            hM
      · exact b6s1_00_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13920 : ℝ) / 10000 ≤ (174 : ℝ) / 125).trans he0)
          (he1.trans (by norm_num : (557 : ℝ) / 400 ≤ (13925 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
          · exact b5art5_00ba_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
              ((by norm_num : (165935 : ℝ) / 120000 ≤ (66391 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (166020 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact P.hole6
              hs0
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (324 : ℝ) / 625))
              he0
              he1
              hM
        · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
          · exact b5art5_00bbb_excluded.{u, v}
              ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
              ((by norm_num : (331955 : ℝ) / 240000 ≤ (66391 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (332040 : ℝ) / 240000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact P.hole6
              ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
              hs1
              he0
              he1
              hM
      · exact P.hole7
          hs0
          hs1
          he0
          he1
          hM
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((1393 : ℝ) / 1000) with he1 | he0
      · exact b6s1_01_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13925 : ℝ) / 10000 ≤ (557 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (1393 : ℝ) / 1000 ≤ (13930 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6s1_02_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13930 : ℝ) / 10000 ≤ (1393 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (2787 : ℝ) / 2000 ≤ (13935 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1393 : ℝ) / 1000) with he1 | he0
      · exact b6s1_05_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13925 : ℝ) / 10000 ≤ (557 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (1393 : ℝ) / 1000 ≤ (13930 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6s1_06_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13930 : ℝ) / 10000 ≤ (1393 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (2787 : ℝ) / 2000 ≤ (13935 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub8 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2787 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2791 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
  · rcases le_total de ((2789 : ℝ) / 2000) with he1 | he0
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
          · exact b6p1_00_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (13935 : ℝ) / 10000 ≤ (2787 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (13940 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6s2_00_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (13940 : ℝ) / 10000 ≤ (697 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (13945 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
          · exact b6p1d_00a_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27870 : ℝ) / 20000 ≤ (2787 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (27880 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6p1_03a_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27880 : ℝ) / 20000 ≤ (697 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (27890 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
        · exact b6p1d_00ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55740 : ℝ) / 40000 ≤ (2787 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (55760 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6p1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55760 : ℝ) / 40000 ≤ (697 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (55780 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
          · exact b6s2_01_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (13945 : ℝ) / 10000 ≤ (2789 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (13950 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6s2_02_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
          · exact b6s2_05a_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27890 : ℝ) / 20000 ≤ (2789 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (27900 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6s2_06_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
        · exact b6s2_05b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27890 : ℝ) / 20000 ≤ (2789 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (27900 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s2_06_excluded.{u, v}
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((2789 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
      · exact b6s1_07bb_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
          ((by norm_num : (55740 : ℝ) / 40000 ≤ (2787 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (55760 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6p1_03bb_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
          ((by norm_num : (55760 : ℝ) / 40000 ≤ (697 : ℝ) / 500).trans he0)
          (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (55780 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
      · exact b6s2_05b_excluded.{u, v}
          ((by norm_num : (10361 : ℝ) / 20000 ≤ (20729 : ℝ) / 40000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27890 : ℝ) / 20000 ≤ (2789 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (27900 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6s2_06_excluded.{u, v}
          ((by norm_num : (5177 : ℝ) / 10000 ≤ (20729 : ℝ) / 40000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub9 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2791 : ℝ) / 2000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((1117 : ℝ) / 800) with he1 | he0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
        · exact b6q1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13955 : ℝ) / 10000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (13960 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole1
            hs0
            hs1
            he0
            (he1.trans (by norm_num : (1117 : ℝ) / 800 ≤ (7 : ℝ) / 5))
            hM
      · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
        · exact b6s2t7_00a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27910 : ℝ) / 20000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (27920 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6q1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27920 : ℝ) / 20000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (1117 : ℝ) / 800 ≤ (27930 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · exact b6s2t7_00ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55820 : ℝ) / 40000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (55840 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((5583 : ℝ) / 4000) with he1 | he0
          · exact b6s2t7_00bba_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (55820 : ℝ) / 40000 ≤ (2791 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (5583 : ℝ) / 4000 ≤ (55830 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6s2t7_00bbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (55830 : ℝ) / 40000 ≤ (5583 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (55840 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · exact b6q1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55840 : ℝ) / 40000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (1117 : ℝ) / 800 ≤ (55860 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6q1_03bba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55840 : ℝ) / 40000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (1117 : ℝ) / 800 ≤ (55850 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact P.hole1
          hs0
          hs1
          ((by norm_num : (349 : ℝ) / 250 ≤ (1117 : ℝ) / 800).trans he0)
          he1
          hM
      · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
        · exact b6q1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27920 : ℝ) / 20000 ≤ (1117 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (27930 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole8
            hs0
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (324 : ℝ) / 625))
            he0
            he1
            hM
    · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
        · exact b6q1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55840 : ℝ) / 40000 ≤ (1117 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55860 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole8
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (324 : ℝ) / 625))
            he0
            he1
            hM
      · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
        · exact b6q1_03bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55850 : ℝ) / 40000 ≤ (1117 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55860 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole8
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (20729 : ℝ) / 40000).trans hs0)
            hs1
            he0
            he1
            hM

private lemma ising_bottom_slab_excluded_of_holes_sub10 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (2631 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((83 : ℝ) / 80) with he1 | he0
  · rcases le_total de ((7 : ℝ) / 10) with he1 | he0
    · rcases le_total de ((3 : ℝ) / 5) with he1 | he0
      · rcases le_total de ((21 : ℝ) / 40) with he1 | he0
        · rcases le_total de ((103 : ℝ) / 200) with he1 | he0
          · rcases le_total de ((101 : ℝ) / 200) with he1 | he0
            · exact b1aaa_0a_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (2500 : ℝ) / 5000 ≤ (1 : ℝ) / 2).trans he0)
                (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (2525 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact botB1aaa0b_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (2525 : ℝ) / 5000 ≤ (101 : ℝ) / 200).trans he0)
                (he1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2575 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact botB1aaa0c_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (2575 : ℝ) / 5000 ≤ (103 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (21 : ℝ) / 40 ≤ (2625 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((23 : ℝ) / 40) with he1 | he0
          · rcases le_total de ((11 : ℝ) / 20) with he1 | he0
            · exact botB1aaa1_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (2625 : ℝ) / 5000 ≤ (21 : ℝ) / 40).trans he0)
                (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (2750 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b1aab_0_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (2750 : ℝ) / 5000 ≤ (11 : ℝ) / 20).trans he0)
                (he1.trans (by norm_num : (23 : ℝ) / 40 ≤ (2875 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b1aab_1_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (2875 : ℝ) / 5000 ≤ (23 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (3000 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((27 : ℝ) / 40) with he1 | he0
        · rcases le_total de ((13 : ℝ) / 20) with he1 | he0
          · rcases le_total de ((5 : ℝ) / 8) with he1 | he0
            · exact b1ab_0_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (3000 : ℝ) / 5000 ≤ (3 : ℝ) / 5).trans he0)
                (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (3125 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b1ab_1_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (3125 : ℝ) / 5000 ≤ (5 : ℝ) / 8).trans he0)
                (he1.trans (by norm_num : (13 : ℝ) / 20 ≤ (3250 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b1ab_2_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (3250 : ℝ) / 5000 ≤ (13 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (3375 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((11 : ℝ) / 16) with he1 | he0
          · exact b1ab_3a_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (6750 : ℝ) / 10000 ≤ (27 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 16 ≤ (6875 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b1ab_3b_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (6875 : ℝ) / 10000 ≤ (11 : ℝ) / 16).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (7000 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((71 : ℝ) / 80) with he1 | he0
      · rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        · rcases le_total de ((4 : ℝ) / 5) with he1 | he0
          · rcases le_total de ((3 : ℝ) / 4) with he1 | he0
            · exact botB1b0_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (3500 : ℝ) / 5000 ≤ (7 : ℝ) / 10).trans he0)
                (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (3750 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact botB1b1_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (3750 : ℝ) / 5000 ≤ (3 : ℝ) / 4).trans he0)
                (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (4000 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact botB1b2_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (4000 : ℝ) / 5000 ≤ (4 : ℝ) / 5).trans he0)
              (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (4250 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((7 : ℝ) / 8) with he1 | he0
          · exact botB1b3a_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (4250 : ℝ) / 5000 ≤ (17 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (4375 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact botB1b3ba_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (8750 : ℝ) / 10000 ≤ (7 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (8875 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1 : ℝ) / 1) with he1 | he0
        · rcases le_total de ((19 : ℝ) / 20) with he1 | he0
          · rcases le_total de ((9 : ℝ) / 10) with he1 | he0
            · exact botB1b3bb_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (8875 : ℝ) / 10000 ≤ (71 : ℝ) / 80).trans he0)
                (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (9000 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact botB2a0_excluded.{u, v}
                ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
                ((by norm_num : (4500 : ℝ) / 5000 ≤ (9 : ℝ) / 10).trans he0)
                (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (4750 : ℝ) / 5000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact botB2a1_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (4750 : ℝ) / 5000 ≤ (19 : ℝ) / 20).trans he0)
              (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (5000 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((41 : ℝ) / 40) with he1 | he0
          · exact botB2a2a_excluded.{u, v}
              ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
              ((by norm_num : (5000 : ℝ) / 5000 ≤ (1 : ℝ) / 1).trans he0)
              (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (5125 : ℝ) / 5000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact botB2a2ba_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (10250 : ℝ) / 10000 ≤ (41 : ℝ) / 40).trans he0)
              (he1.trans (by norm_num : (83 : ℝ) / 80 ≤ (10375 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((153 : ℝ) / 128) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub0.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub1 P
        hs0
        hs1
        he0
        he1
        hM

private lemma ising_bottom_slab_excluded_of_holes_sub11 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2631 : ℝ) / 2000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((5517 : ℝ) / 4000) with he1 | he0
  · rcases le_total de ((1097 : ℝ) / 800) with he1 | he0
    · rcases le_total de ((1057 : ℝ) / 800) with he1 | he0
      · exact ising_bottom_slab_excluded_of_holes_sub2.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      · exact ising_bottom_slab_excluded_of_holes_sub3 P
          hs0
          hs1
          he0
          he1
          hM
    · rcases le_total de ((66017 : ℝ) / 48000) with he1 | he0
      · exact ising_bottom_slab_excluded_of_holes_sub4.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      · exact ising_bottom_slab_excluded_of_holes_sub5.{u, v}
          hs0
          hs1
          he0
          he1
          hM
  · rcases le_total de ((2787 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((66391 : ℝ) / 48000) with he1 | he0
      · exact ising_bottom_slab_excluded_of_holes_sub6 P
          hs0
          hs1
          he0
          he1
          hM
      · exact ising_bottom_slab_excluded_of_holes_sub7 P
          hs0
          hs1
          he0
          he1
          hM
    · rcases le_total de ((2791 : ℝ) / 2000) with he1 | he0
      · exact ising_bottom_slab_excluded_of_holes_sub8.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      · exact ising_bottom_slab_excluded_of_holes_sub9 P
          hs0
          hs1
          he0
          he1
          hM

/-- The `Bottom` slab `[517/1000, 324/625] × [1/2, 7/5]` is excluded for the `Λ = 15` PDE-route
island system, given only the uncovered cells `BottomSlabHoles`. -/
theorem ising_bottom_slab_excluded_of_holes (P : BottomSlabHoles.{u, v}) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (517 / 1000) (324 / 625) (1 / 2) (7 / 5) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((2631 : ℝ) / 2000) with he1 | he0
  · exact ising_bottom_slab_excluded_of_holes_sub10 P
      hs0
      hs1
      he0
      he1
      hM
  · exact ising_bottom_slab_excluded_of_holes_sub11 P
      hs0
      hs1
      he0
      he1
      hM

end Bootstrap3D
end Criticality
end Ising
end StatMech
