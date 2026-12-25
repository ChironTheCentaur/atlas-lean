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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Systems3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Scalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Psd.F27_24B_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Pairs.PF27_24B_1

/-!
# `MarkedCertF` of `pairs/27-24/marked3_2.22-2.24.json` from its triple-row bounds

`marked_F27_24B_1_of` assembles the file's `MarkedData` (`markedData_tab`) for the system of
`Side2824.c2724B_2_22`, given the triple-row obligation `Triples_F27_24B_1`; the caps of
the statement's system are bounded by the file's affine caps through `ChordSide.cap_le`.

sha256: `9b5aac7b3069e4de371704721c41ed705549a1c0d0045d1c2bbf1df297014db6`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a

/-- Triple-row obligation for `pairs/27-24/marked3_2.22-2.24.json`. -/
def Triples_F27_24B_1 : Prop :=
  ∀ t ∈ F27_24B_1.tab.md.ts,
    Charts.TripleBound (sys_F27_24B_1.h t.1) (sys_F27_24B_1.h t.2.1) (sys_F27_24B_1.h t.2.2)
      (b_F27_24B_1 t.1 t.2.1) (b_F27_24B_1 t.1 t.2.2) (b_F27_24B_1 t.2.1 t.2.2)
      (w_F27_24B_1 t.1 t.2.1) (w_F27_24B_1 t.2.1 t.1) (w_F27_24B_1 t.1 t.2.2)
      (w_F27_24B_1 t.2.2 t.1) (w_F27_24B_1 t.2.1 t.2.2) (w_F27_24B_1 t.2.2 t.2.1)
      (FileTab.boundOf F27_24B_1.tab.ts F27_24B_1.upT t)
      (rowT sys_F27_24B_1 F27_24B_1.tab.fd F27_24B_1.tab.md t)

private theorem h_pos_F27_24B_1 (r : Fin 3) : 0 < sys_F27_24B_1.h r := by
  fin_cases r <;> norm_num [sys_F27_24B_1, sysOf, f3]

/-- The file's `MarkedCertF` for the system of `Side2824.c2724B_2_22`, from its triple rows. -/
theorem marked_F27_24B_1_of (hT : Triples_F27_24B_1) :
    MarkedCertF (cls3) (f3 (165193 / 500000 : ℝ) (35289 / 1000000 : ℝ) (166667 / 500000 : ℝ))
      (chordCap (cls3) (f3 2 2.22 2.22) (f3 2.11525 2.24 2.572730) 0) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, -⟩ :=
    layout_cls3 sys_F27_24B_1 rfl
  refine ⟨_, _, _, _, F27_24B_1.tab.markedData_tab sys_F27_24B_1 F27_24B_1.ubar F27_24B_1.cC
    F27_24B_1.upP F27_24B_1.upT b_F27_24B_1 w_F27_24B_1 (fun _ hu => hu) hh_F27_24B_1
    hn_F27_24B_1 (fun r => (h_pos_F27_24B_1 r).le) (fun r hr => absurd (h_pos_F27_24B_1 r) hr)
    (fun r s _ _ ha _ hb _ => Side2824.c2724B_2_22.cap_le r s ha hb)
    F27_24B_1.tab_Q_psd F27_24B_1.tab_F_psd hP hTr hWP hWT hside hW scalars_F27_24B_1 ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · convert PF27_24B_1.bound_0_0 sys_F27_24B_1 hh_F27_24B_1 hn_F27_24B_1 using 1 <;>
      norm_num [b_F27_24B_1, w_F27_24B_1]
  · convert PF27_24B_1.bound_0_1 sys_F27_24B_1 hh_F27_24B_1 hn_F27_24B_1 using 1 <;>
      norm_num [b_F27_24B_1, w_F27_24B_1]
  · convert PF27_24B_1.bound_0_2 sys_F27_24B_1 hh_F27_24B_1 hn_F27_24B_1 using 1 <;>
      norm_num [b_F27_24B_1, w_F27_24B_1]
  · convert PF27_24B_1.bound_1_2 sys_F27_24B_1 hh_F27_24B_1 hn_F27_24B_1 using 1 <;>
      norm_num [b_F27_24B_1, w_F27_24B_1]
  · convert PF27_24B_1.bound_2_2 sys_F27_24B_1 hh_F27_24B_1 hn_F27_24B_1 using 1 <;>
      norm_num [b_F27_24B_1, w_F27_24B_1]

end D4Packing.CasePairs.T2b
