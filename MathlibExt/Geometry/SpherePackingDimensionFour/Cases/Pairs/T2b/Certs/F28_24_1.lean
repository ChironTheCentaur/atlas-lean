/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Systems
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Scalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Psd.F28_24_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Pairs.PF28_24_1

/-!
# `MarkedCertF` of `pairs/28-24/marked_piece1.json` from its triple-row bounds

`marked_F28_24_1_of` assembles the file's `MarkedData` (`markedData_tab`) for the system of
`Side2824.c2824_1`, given the triple-row obligation `Triples_F28_24_1`; the caps of
the statement's system are bounded by the file's affine caps through `ChordSide.cap_le`.

sha256: `a5967e0285c8d3033f82ae1b3ad0dfe72d59825b4036fd25212e134fcee7b07c`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a

/-- Triple-row obligation for `pairs/28-24/marked_piece1.json`. -/
def Triples_F28_24_1 : Prop :=
  ∀ t ∈ F28_24_1.tab.md.ts,
    Charts.TripleBound (sys_F28_24_1.h t.1) (sys_F28_24_1.h t.2.1) (sys_F28_24_1.h t.2.2)
      (b_F28_24_1 t.1 t.2.1) (b_F28_24_1 t.1 t.2.2) (b_F28_24_1 t.2.1 t.2.2)
      (w_F28_24_1 t.1 t.2.1) (w_F28_24_1 t.2.1 t.1) (w_F28_24_1 t.1 t.2.2)
      (w_F28_24_1 t.2.2 t.1) (w_F28_24_1 t.2.1 t.2.2) (w_F28_24_1 t.2.2 t.2.1)
      (FileTab.boundOf F28_24_1.tab.ts F28_24_1.upT t)
      (rowT sys_F28_24_1 F28_24_1.tab.fd F28_24_1.tab.md t)

private theorem h_pos_F28_24_1 (r : Fin 2) : 0 < sys_F28_24_1.h r := by
  fin_cases r <;> norm_num [sys_F28_24_1, sysOf, f2]

/-- The file's `MarkedCertF` for the system of `Side2824.c2824_1`, from its triple rows. -/
theorem marked_F28_24_1_of (hT : Triples_F28_24_1) :
    MarkedCertF (cls2 (n := 28) 25) (f2 (21211 / 125000 : ℝ) (27219 / 125000 : ℝ))
      (chordCap (cls2 (n := 28) 25) (f2 2 2.115246) (f2 2.16 2.572730) 0) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, -⟩ :=
    layout_cls2_full (N := 25) (m := 3) (by omega) (by omega) sys_F28_24_1 rfl
  refine ⟨_, _, _, _, F28_24_1.tab.markedData_tab sys_F28_24_1 F28_24_1.ubar F28_24_1.cC
    F28_24_1.upP F28_24_1.upT b_F28_24_1 w_F28_24_1 (fun _ hu => hu) hh_F28_24_1
    hn_F28_24_1 (fun r => (h_pos_F28_24_1 r).le) (fun r hr => absurd (h_pos_F28_24_1 r) hr)
    (fun r s _ _ ha _ hb _ => Side2824.c2824_1.cap_le r s ha hb)
    F28_24_1.tab_Q_psd F28_24_1.tab_F_psd hP hTr hWP hWT hside hW scalars_F28_24_1 ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · convert PF28_24_1.bound_0_0 sys_F28_24_1 hh_F28_24_1 hn_F28_24_1 using 1 <;>
      norm_num [b_F28_24_1, w_F28_24_1]
  · convert PF28_24_1.bound_0_1 sys_F28_24_1 hh_F28_24_1 hn_F28_24_1 using 1 <;>
      norm_num [b_F28_24_1, w_F28_24_1]
  · convert PF28_24_1.bound_1_1 sys_F28_24_1 hh_F28_24_1 hn_F28_24_1 using 1 <;>
      norm_num [b_F28_24_1, w_F28_24_1]

end D4Packing.CasePairs.T2b
