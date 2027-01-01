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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Psd.F27_24C
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Pairs.PF27_24C

/-!
# `MarkedCertF` of `pairs/27-24/marked_above-2.30.json` from its triple-row bounds

`marked_F27_24C_of` assembles the file's `MarkedData` (`markedData_tab`) for the system of
`Side2824.c2724C`, given the triple-row obligation `Triples_F27_24C`; the caps of
the statement's system are bounded by the file's affine caps through `ChordSide.cap_le`.

sha256: `6ac9f3a43dcaacbac1fa576078f079ce27c03d70155bdddca209b702b0ac2c94`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a

/-- Triple-row obligation for `pairs/27-24/marked_above-2.30.json`. -/
def Triples_F27_24C : Prop :=
  ∀ t ∈ F27_24C.tab.md.ts,
    Charts.TripleBound (sys_F27_24C.h t.1) (sys_F27_24C.h t.2.1) (sys_F27_24C.h t.2.2)
      (b_F27_24C t.1 t.2.1) (b_F27_24C t.1 t.2.2) (b_F27_24C t.2.1 t.2.2)
      (w_F27_24C t.1 t.2.1) (w_F27_24C t.2.1 t.1) (w_F27_24C t.1 t.2.2)
      (w_F27_24C t.2.2 t.1) (w_F27_24C t.2.1 t.2.2) (w_F27_24C t.2.2 t.2.1)
      (FileTab.boundOf F27_24C.tab.ts F27_24C.upT t)
      (rowT sys_F27_24C F27_24C.tab.fd F27_24C.tab.md t)

private theorem h_pos_F27_24C (r : Fin 2) : 0 < sys_F27_24C.h r := by
  fin_cases r <;> norm_num [sys_F27_24C, sysOf, f2]

/-- The file's `MarkedCertF` for the system of `Side2824.c2724C`, from its triple rows. -/
theorem marked_F27_24C_of (hT : Triples_F27_24C) :
    MarkedCertF (cls2 (n := 27) 24) (f2 (26773 / 50000 : ℝ) (166667 / 500000 : ℝ))
      (chordCap (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, -⟩ :=
    layout_cls2_full (N := 24) (m := 3) (by omega) (by omega) sys_F27_24C rfl
  refine ⟨_, _, _, _, F27_24C.tab.markedData_tab sys_F27_24C F27_24C.ubar F27_24C.cC
    F27_24C.upP F27_24C.upT b_F27_24C w_F27_24C (fun _ hu => hu) hh_F27_24C
    hn_F27_24C (fun r => (h_pos_F27_24C r).le) (fun r hr => absurd (h_pos_F27_24C r) hr)
    (fun r s _ _ ha _ hb _ => Side2824.c2724C.cap_le r s ha hb)
    F27_24C.tab_Q_psd F27_24C.tab_F_psd hP hTr hWP hWT hside hW scalars_F27_24C ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · convert PF27_24C.bound_0_0 sys_F27_24C hh_F27_24C hn_F27_24C using 1 <;>
      norm_num [b_F27_24C, w_F27_24C]
  · convert PF27_24C.bound_0_1 sys_F27_24C hh_F27_24C hn_F27_24C using 1 <;>
      norm_num [b_F27_24C, w_F27_24C]
  · convert PF27_24C.bound_1_1 sys_F27_24C hh_F27_24C hn_F27_24C using 1 <;>
      norm_num [b_F27_24C, w_F27_24C]

end D4Packing.CasePairs.T2b
