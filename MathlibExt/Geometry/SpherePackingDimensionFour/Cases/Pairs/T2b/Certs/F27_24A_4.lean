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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Psd.F27_24A_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Pairs.PF27_24A_4

/-!
# `MarkedCertF` of `pairs/27-24/marked_2.18-2.20.json` from its triple-row bounds

`marked_F27_24A_4_of` assembles the file's `MarkedData` (`markedData_tab`) for the system of
`Side2824.c2724A_2_18`, given the triple-row obligation `Triples_F27_24A_4`; the caps of
the statement's system are bounded by the file's affine caps through `ChordSide.cap_le`.

sha256: `2b891883442882d72ead58e11c45b33aa83b23252a16d33ee1cf691605c9c1b0`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a

/-- Triple-row obligation for `pairs/27-24/marked_2.18-2.20.json`. -/
def Triples_F27_24A_4 : Prop :=
  ∀ t ∈ F27_24A_4.tab.md.ts,
    Charts.TripleBound (sys_F27_24A_4.h t.1) (sys_F27_24A_4.h t.2.1) (sys_F27_24A_4.h t.2.2)
      (b_F27_24A_4 t.1 t.2.1) (b_F27_24A_4 t.1 t.2.2) (b_F27_24A_4 t.2.1 t.2.2)
      (w_F27_24A_4 t.1 t.2.1) (w_F27_24A_4 t.2.1 t.1) (w_F27_24A_4 t.1 t.2.2)
      (w_F27_24A_4 t.2.2 t.1) (w_F27_24A_4 t.2.1 t.2.2) (w_F27_24A_4 t.2.2 t.2.1)
      (FileTab.boundOf F27_24A_4.tab.ts F27_24A_4.upT t)
      (rowT sys_F27_24A_4 F27_24A_4.tab.fd F27_24A_4.tab.md t)

private theorem h_pos_F27_24A_4 (r : Fin 2) : 0 < sys_F27_24A_4.h r := by
  fin_cases r <;> norm_num [sys_F27_24A_4, sysOf, f2]

/-- The file's `MarkedCertF` for the system of `Side2824.c2724A_2_18`, from its triple rows. -/
theorem marked_F27_24A_4_of (hT : Triples_F27_24A_4) :
    MarkedCertF (cls2 (n := 27) 25) (f2 (302389 / 1000000 : ℝ) (12017 / 50000 : ℝ))
      (chordCap (cls2 (n := 27) 25) (f2 2 2.18) (f2 2.20 2.572730) 0) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, -⟩ :=
    layout_cls2_m2 (N := 25) (by omega) sys_F27_24A_4 rfl
  refine ⟨_, _, _, _, F27_24A_4.tab.markedData_tab sys_F27_24A_4 F27_24A_4.ubar F27_24A_4.cC
    F27_24A_4.upP F27_24A_4.upT b_F27_24A_4 w_F27_24A_4 (fun _ hu => hu) hh_F27_24A_4
    hn_F27_24A_4 (fun r => (h_pos_F27_24A_4 r).le) (fun r hr => absurd (h_pos_F27_24A_4 r) hr)
    (fun r s _ _ ha _ hb _ => Side2824.c2724A_2_18.cap_le r s ha hb)
    F27_24A_4.tab_Q_psd F27_24A_4.tab_F_psd hP hTr hWP hWT hside hW scalars_F27_24A_4 ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · convert PF27_24A_4.bound_0_0 sys_F27_24A_4 hh_F27_24A_4 hn_F27_24A_4 using 1 <;>
      norm_num [b_F27_24A_4, w_F27_24A_4]
  · convert PF27_24A_4.bound_0_1 sys_F27_24A_4 hh_F27_24A_4 hn_F27_24A_4 using 1 <;>
      norm_num [b_F27_24A_4, w_F27_24A_4]
  · convert PF27_24A_4.bound_1_1 sys_F27_24A_4 hh_F27_24A_4 hn_F27_24A_4 using 1 <;>
      norm_num [b_F27_24A_4, w_F27_24A_4]

end D4Packing.CasePairs.T2b
