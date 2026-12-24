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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Psd.F27_24A_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Pairs.PF27_24A_3

/-!
# `MarkedCertF` of `pairs/27-24/marked_2.16-2.18.json` from its triple-row bounds

`marked_F27_24A_3_of` assembles the file's `MarkedData` (`markedData_tab`) for the system of
`Side2824.c2724A_2_16`, given the triple-row obligation `Triples_F27_24A_3`; the caps of
the statement's system are bounded by the file's affine caps through `ChordSide.cap_le`.

sha256: `cffcf9bdff244d66d6ded55496b58b5091807b718fafa51fc4862acaff095805`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a

/-- Triple-row obligation for `pairs/27-24/marked_2.16-2.18.json`. -/
def Triples_F27_24A_3 : Prop :=
  ∀ t ∈ F27_24A_3.tab.md.ts,
    Charts.TripleBound (sys_F27_24A_3.h t.1) (sys_F27_24A_3.h t.2.1) (sys_F27_24A_3.h t.2.2)
      (b_F27_24A_3 t.1 t.2.1) (b_F27_24A_3 t.1 t.2.2) (b_F27_24A_3 t.2.1 t.2.2)
      (w_F27_24A_3 t.1 t.2.1) (w_F27_24A_3 t.2.1 t.1) (w_F27_24A_3 t.1 t.2.2)
      (w_F27_24A_3 t.2.2 t.1) (w_F27_24A_3 t.2.1 t.2.2) (w_F27_24A_3 t.2.2 t.2.1)
      (FileTab.boundOf F27_24A_3.tab.ts F27_24A_3.upT t)
      (rowT sys_F27_24A_3 F27_24A_3.tab.fd F27_24A_3.tab.md t)

private theorem h_pos_F27_24A_3 (r : Fin 2) : 0 < sys_F27_24A_3.h r := by
  fin_cases r <;> norm_num [sys_F27_24A_3, sysOf, f2]

/-- The file's `MarkedCertF` for the system of `Side2824.c2724A_2_16`, from its triple rows. -/
theorem marked_F27_24A_3_of (hT : Triples_F27_24A_3) :
    MarkedCertF (cls2 (n := 27) 25) (f2 (265777 / 1000000 : ℝ) (25263 / 100000 : ℝ))
      (chordCap (cls2 (n := 27) 25) (f2 2 2.16) (f2 2.18 2.572730) 0) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, -⟩ :=
    layout_cls2_m2 (N := 25) (by omega) sys_F27_24A_3 rfl
  refine ⟨_, _, _, _, F27_24A_3.tab.markedData_tab sys_F27_24A_3 F27_24A_3.ubar F27_24A_3.cC
    F27_24A_3.upP F27_24A_3.upT b_F27_24A_3 w_F27_24A_3 (fun _ hu => hu) hh_F27_24A_3
    hn_F27_24A_3 (fun r => (h_pos_F27_24A_3 r).le) (fun r hr => absurd (h_pos_F27_24A_3 r) hr)
    (fun r s _ _ ha _ hb _ => Side2824.c2724A_2_16.cap_le r s ha hb)
    F27_24A_3.tab_Q_psd F27_24A_3.tab_F_psd hP hTr hWP hWT hside hW scalars_F27_24A_3 ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · convert PF27_24A_3.bound_0_0 sys_F27_24A_3 hh_F27_24A_3 hn_F27_24A_3 using 1 <;>
      norm_num [b_F27_24A_3, w_F27_24A_3]
  · convert PF27_24A_3.bound_0_1 sys_F27_24A_3 hh_F27_24A_3 hn_F27_24A_3 using 1 <;>
      norm_num [b_F27_24A_3, w_F27_24A_3]
  · convert PF27_24A_3.bound_1_1 sys_F27_24A_3 hh_F27_24A_3 hn_F27_24A_3 using 1 <;>
      norm_num [b_F27_24A_3, w_F27_24A_3]

end D4Packing.CasePairs.T2b
