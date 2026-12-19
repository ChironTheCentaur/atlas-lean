/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Assembly of `Cert2725F` and `Cert2720F` from their triple-row bounds, targeting
M. Jaswal, "The sphere packing problem in dimension 4" (2026), certificate deposit
doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Side
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Layout
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Scalars
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Psd.F27_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Psd.F27_20_le
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Psd.F27_20_ge
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Pairs.P27_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Pairs.P27_20_le
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Pairs.P27_20_ge

/-!
# BB7-T2a assembly: `Cert2725F` and `Cert2720F` from their triple-row bounds

Combines the kernel-checked `FileTab` data, rounded-congruence PSD certificates (`PsdTab`),
one-point scalar checks (`Scalars`), 2-class layouts (`Layout`), side conditions (`Side`), and
kernel-checked pair-row covers (`Pairs`) via `FileTab.markedData_tab`:
- `cert2725F_of`: proves `D4Packing.CasePairsData.Cert2725F` from the three triple-row bounds of
  `pairs/27-25/two_class.json`.
- `cert2720F_le_of`, `cert2720F_ge_of`, `cert2720F_of`: proves `D4Packing.CasePairsData.Cert2720F`
  from the four triple-row bounds of `pairs/27-20/s27_le_2.35.json` and the four triple-row bounds
  of `pairs/27-20/s27_ge_2.35.json`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.Cases
open D4Packing.Marked D4Packing.MarkedExplicit D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary

/-- The system of Proposition 6.1 (`Cert2725F`). -/
noncomputable def sys2725 : System (Fin 2) (Fin 27) :=
  sysOf (cls2 (n := 27) 25) h2725 (capGen vStd b2725 w2725)

/-- The system of `Cert2720F`, branch `s₂₇ ≤ 2.35` (`n = 20 + 7`). -/
noncomputable def sys2720_le : System (Fin 2) (Fin 27) :=
  sysOf (cls2 (n := 27) 20) (fun r => (F27_20_le.ubar r : ℝ))
    (capGen (stepV (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753))
      (kapA (f2 2 2.115))
      (slopeW (f2 2 2.115) (stepV (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753))
        (f2 0.25017 0.35753)))

/-- The system of `Cert2720F`, branch `s₂₇ ≥ 2.35` (`n = 20 + 6`). -/
noncomputable def sys2720_ge : System (Fin 2) (Fin 26) :=
  sysOf (cls2 (n := 26) 20) (fun r => (F27_20_ge.ubar r : ℝ))
    (capGen (stepV (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128))
      (kapA (f2 2 2.115))
      (slopeW (f2 2 2.115) (stepV (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128))
        (f2 0.0844 0.128)))

/-- Triple-row obligation for `pairs/27-25/two_class.json`. -/
def Triples27_25 : Prop :=
  ∀ t ∈ F27_25.tab.md.ts, Charts.TripleBound (sys2725.h t.1) (sys2725.h t.2.1) (sys2725.h t.2.2)
    (b27_25 t.1 t.2.1) (b27_25 t.1 t.2.2) (b27_25 t.2.1 t.2.2)
    (w27_25 t.1 t.2.1) (w27_25 t.2.1 t.1) (w27_25 t.1 t.2.2) (w27_25 t.2.2 t.1)
    (w27_25 t.2.1 t.2.2) (w27_25 t.2.2 t.2.1)
    (FileTab.boundOf F27_25.tab.ts F27_25.upT t)
    (rowT sys2725 F27_25.tab.fd F27_25.tab.md t)

/-- Triple-row obligation for `pairs/27-20/s27_le_2.35.json`. -/
def Triples27_20_le : Prop :=
  ∀ t ∈ F27_20_le.tab.md.ts,
    Charts.TripleBound (sys2720_le.h t.1) (sys2720_le.h t.2.1) (sys2720_le.h t.2.2)
      (b27_20_le t.1 t.2.1) (b27_20_le t.1 t.2.2) (b27_20_le t.2.1 t.2.2)
      (w27_20_le t.1 t.2.1) (w27_20_le t.2.1 t.1) (w27_20_le t.1 t.2.2) (w27_20_le t.2.2 t.1)
      (w27_20_le t.2.1 t.2.2) (w27_20_le t.2.2 t.2.1)
      (FileTab.boundOf F27_20_le.tab.ts F27_20_le.upT t)
      (rowT sys2720_le F27_20_le.tab.fd F27_20_le.tab.md t)

/-- Triple-row obligation for `pairs/27-20/s27_ge_2.35.json`. -/
def Triples27_20_ge : Prop :=
  ∀ t ∈ F27_20_ge.tab.md.ts,
    Charts.TripleBound (sys2720_ge.h t.1) (sys2720_ge.h t.2.1) (sys2720_ge.h t.2.2)
      (b27_20_ge t.1 t.2.1) (b27_20_ge t.1 t.2.2) (b27_20_ge t.2.1 t.2.2)
      (w27_20_ge t.1 t.2.1) (w27_20_ge t.2.1 t.1) (w27_20_ge t.1 t.2.2) (w27_20_ge t.2.2 t.1)
      (w27_20_ge t.2.1 t.2.2) (w27_20_ge t.2.2 t.2.1)
      (FileTab.boundOf F27_20_ge.tab.ts F27_20_ge.upT t)
      (rowT sys2720_ge F27_20_ge.tab.fd F27_20_ge.tab.md t)

private theorem marksOK_sysOf {κ : Type} {n : ℕ} (cls : Fin n → κ) (h : κ → ℝ)
    (β : κ → κ → ℝ → ℝ → ℝ) : (sysOf cls h β).MarksOK :=
  fun _ hu => hu

/-- **Proposition 6.1 (`Cert2725F`)** from the three triple-row bounds of
`pairs/27-25/two_class.json`. -/
theorem cert2725F_of (hT : Triples27_25) : Cert2725F := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, hncl⟩ := layout_cls2_m2 (N := 25) (by omega) sys2725 rfl
  have hn : ∀ q : Fin 2, MarkedBridge.ncl sys2725.cls q = (F27_25.tab.n.getD q 0 : ℝ) :=
    fun q => by
      rw [hncl q]
      have hq : F27_25.tab.n.getD q 0 = if q = 0 then 25 else 2 := by
        fin_cases q <;> rfl
      rw [hq]; split_ifs <;> simp
  have hh : ∀ r, sys2725.h r = (F27_25.ubar r : ℝ) := h2725_eq_ubar
  refine ⟨_, _, _, _, F27_25.tab.markedData_tab sys2725 F27_25.ubar F27_25.cC F27_25.upP
    F27_25.upT b27_25 w27_25 (marksOK_sysOf _ _ _) hh hn h2725_nonneg
    (fun r hr => absurd (h2725_pos r) hr) beta_27_25 F27_25.tab_Q_psd F27_25.tab_F_psd
    hP hTr hWP hWT hside hW scalars_F27_25 ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [b27_25, w27_25] using P27_25.bound_0_0 sys2725 hh hn
  · simpa [b27_25, w27_25] using P27_25.bound_0_1 sys2725 hh hn
  · simpa [b27_25, w27_25] using P27_25.bound_1_1 sys2725 hh hn

/-- **Section E.3 (`Cert2720F`, first branch)** from the four triple-row bounds of
`pairs/27-20/s27_le_2.35.json`. -/
theorem cert2720F_le_of (hT : Triples27_20_le) :
    StepCertF (cls2 (n := 27) 20) (f2 2 2.115) (f2 2.11525 2.35) (f2 0.25017 0.35753) := by
  refine ⟨fun r => (F27_20_le.ubar r : ℝ), stepH_27_20_le, ?_⟩
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, hncl⟩ :=
    layout_cls2_full (N := 20) (m := 7) (by omega) (by omega) sys2720_le rfl
  have hn : ∀ q : Fin 2, MarkedBridge.ncl sys2720_le.cls q = (F27_20_le.tab.n.getD q 0 : ℝ) :=
    fun q => by
      rw [hncl q]
      have hq : F27_20_le.tab.n.getD q 0 = if q = 0 then 20 else 7 := by
        fin_cases q <;> rfl
      rw [hq]; split_ifs <;> simp
  have hh : ∀ r, sys2720_le.h r = (F27_20_le.ubar r : ℝ) := fun _ => rfl
  refine ⟨_, _, _, _, F27_20_le.tab.markedData_tab sys2720_le F27_20_le.ubar F27_20_le.cC
    F27_20_le.upP F27_20_le.upT b27_20_le w27_20_le (marksOK_sysOf _ _ _) hh hn
    (fun r => (ubar_27_20_le_pos r).le) (fun r hr => absurd (ubar_27_20_le_pos r) hr)
    beta_27_20_le F27_20_le.tab_Q_psd F27_20_le.tab_F_psd hP hTr hWP hWT hside hW
    scalars_F27_20_le ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [b27_20_le, w27_20_le] using P27_20_le.bound_0_0 sys2720_le hh hn
  · simpa [b27_20_le, w27_20_le] using P27_20_le.bound_0_1 sys2720_le hh hn
  · simpa [b27_20_le, w27_20_le] using P27_20_le.bound_1_1 sys2720_le hh hn

/-- **Section E.3 (`Cert2720F`, second branch)** from the four triple-row bounds of
`pairs/27-20/s27_ge_2.35.json`. -/
theorem cert2720F_ge_of (hT : Triples27_20_ge) :
    StepCertF (cls2 (n := 26) 20) (f2 2 2.115) (f2 2.11525 2.64) (f2 0.0844 0.128) := by
  refine ⟨fun r => (F27_20_ge.ubar r : ℝ), stepH_27_20_ge, ?_⟩
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, hncl⟩ :=
    layout_cls2_full (N := 20) (m := 6) (by omega) (by omega) sys2720_ge rfl
  have hn : ∀ q : Fin 2, MarkedBridge.ncl sys2720_ge.cls q = (F27_20_ge.tab.n.getD q 0 : ℝ) :=
    fun q => by
      rw [hncl q]
      have hq : F27_20_ge.tab.n.getD q 0 = if q = 0 then 20 else 6 := by
        fin_cases q <;> rfl
      rw [hq]; split_ifs <;> simp
  have hh : ∀ r, sys2720_ge.h r = (F27_20_ge.ubar r : ℝ) := fun _ => rfl
  refine ⟨_, _, _, _, F27_20_ge.tab.markedData_tab sys2720_ge F27_20_ge.ubar F27_20_ge.cC
    F27_20_ge.upP F27_20_ge.upT b27_20_ge w27_20_ge (marksOK_sysOf _ _ _) hh hn
    (fun r => (ubar_27_20_ge_pos r).le) (fun r hr => absurd (ubar_27_20_ge_pos r) hr)
    beta_27_20_ge F27_20_ge.tab_Q_psd F27_20_ge.tab_F_psd hP hTr hWP hWT hside hW
    scalars_F27_20_ge ?_ hT⟩
  intro p hp
  change p ∈ [(0, 0), (0, 1), (1, 1)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [b27_20_ge, w27_20_ge] using P27_20_ge.bound_0_0 sys2720_ge hh hn
  · simpa [b27_20_ge, w27_20_ge] using P27_20_ge.bound_0_1 sys2720_ge hh hn
  · simpa [b27_20_ge, w27_20_ge] using P27_20_ge.bound_1_1 sys2720_ge hh hn

/-- **Section E.3 (`Cert2720F`)** from the triple-row bounds of its two deposit files. -/
theorem cert2720F_of (hLe : Triples27_20_le) (hGe : Triples27_20_ge) : Cert2720F :=
  ⟨cert2720F_le_of hLe, cert2720F_ge_of hGe⟩

end D4Packing.CasePairs.T2a
