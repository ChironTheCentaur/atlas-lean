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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CutMixGen
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.C002
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.CutTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c00
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c01
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c02
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c03
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c05
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c06
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c07
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c08
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c09
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_4.T002_c62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hhm_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hmh_j1_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hmh_j2_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hhm_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hmh_j3_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hmm_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hmm_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_hmm_j23_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_mmh_j03_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_mmh_j13_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_mmm_j013_c0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_4.K002_mmm_j123_c0

/-!
# Dispatch theorem `bound` for the triple `t002` of `F27_24B_4`, with the cut

The mark box of this triple goes over `u0 + u1 + u2 = 1`, and there the row is false. On the cut
domain `u0 + u1 + u2 ≤ 1` its charts are, up to symmetry, 32 box charts and 12 charts proved
by 12 cells; the others are empty. Generated by `gen_dispatch_cutg.py`.

Deposit file: `pairs/27-24/marked3_2.28-2.30.json`
sha256: `0683c144b01492675fb4252238c0003bd5c253ff88152f0eeed3c1a45a6e1a9a`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace D4Packing.CasePairs.T2b.Triples.F27_24B_4.T002

open D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.CutMix
open D4Packing.CasePairs.T2b D4Packing.CasePairs.T2b.Triples.F27_24B_4
open D4Packing.CasePairs.T2b.Cut.F27_24B_4

/-- The row. -/
noncomputable def row : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  rowT sys_F27_24B_4 F27_24B_4.tab.fd F27_24B_4.tab.md Tab.t002

/-- One chart of the cut domain of this triple. -/
def OK (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) : Prop :=
  CutOK (fun a => (C002.hA a : ℝ)) (fun e => (CutTab.bq Tab.t002 e : ℝ))
    (fun e a => (CutTab.wq Tab.t002 e a : ℝ)) (Tab.L002 : ℝ) row F J

theorem L_eq : CutTab.L Tab.t002 = Tab.L002 := by decide +kernel

theorem hA0 : C002.hA 0 = F27_24B_4.ubar Tab.t002.1 := by decide +kernel
theorem hA1 : C002.hA 1 = F27_24B_4.ubar Tab.t002.2.1 := by decide +kernel
theorem hA2 : C002.hA 2 = F27_24B_4.ubar Tab.t002.2.2 := by decide +kernel

theorem hR01 : ∀ X Y Z A B D : ℝ, row X Z Y B A D = row X Y Z A B D :=
  rowT_swap01 F27_24B_4.tab sys_F27_24B_4 (t := Tab.t002) rfl Tab.flow_sym_002_01

theorem sw01 {F : Fin 3 → Option Bool} {J : Finset (Fin 4)} (h : OK (swap01F F) (swap01J4 J)) :
    OK F J :=
  cutOK_swap01_gen
    (congrArg (Rat.cast (K := ℝ)) (show C002.hA 0 = C002.hA 1 by decide +kernel))
    (congrArg (Rat.cast (K := ℝ)) (show CutTab.bq Tab.t002 1 = CutTab.bq Tab.t002 2 by decide +kernel))
    (congrArg (Rat.cast (K := ℝ)) (show CutTab.wq Tab.t002 0 0 = CutTab.wq Tab.t002 0 1 by decide +kernel))
    (congrArg (Rat.cast (K := ℝ)) (show CutTab.wq Tab.t002 1 0 = CutTab.wq Tab.t002 2 1 by decide +kernel))
    (congrArg (Rat.cast (K := ℝ)) (show CutTab.wq Tab.t002 1 2 = CutTab.wq Tab.t002 2 2 by decide +kernel))
    hR01 h

/-- A box chart, on the cut domain. -/
theorem box_of {F : Fin 3 → Option Bool} {J : Finset (Fin 4)} {J' : Finset (Fin 3)}
    (hJ : ∀ e ∈ J', e.castSucc ∈ J)
    (h : ChartOK
      ![(F27_24B_4.ubar Tab.t002.1 : ℝ), (F27_24B_4.ubar Tab.t002.2.1 : ℝ), (F27_24B_4.ubar Tab.t002.2.2 : ℝ)]
      ![(Tab.bQ Tab.t002.1 Tab.t002.2.1 : ℝ), (Tab.bQ Tab.t002.1 Tab.t002.2.2 : ℝ),
        (Tab.bQ Tab.t002.2.1 Tab.t002.2.2 : ℝ)]
      (triW (Tab.wQ Tab.t002.1 Tab.t002.2.1 : ℝ) (Tab.wQ Tab.t002.2.1 Tab.t002.1 : ℝ)
        (Tab.wQ Tab.t002.1 Tab.t002.2.2 : ℝ) (Tab.wQ Tab.t002.2.2 Tab.t002.1 : ℝ)
        (Tab.wQ Tab.t002.2.1 Tab.t002.2.2 : ℝ) (Tab.wQ Tab.t002.2.2 Tab.t002.2.1 : ℝ))
      (Tab.L002 : ℝ) row F J') : OK F J := by
  refine cutOK_of_box hJ ?_
  have e1 : (fun a => (C002.hA a : ℝ)) = ![(F27_24B_4.ubar Tab.t002.1 : ℝ),
      (F27_24B_4.ubar Tab.t002.2.1 : ℝ), (F27_24B_4.ubar Tab.t002.2.2 : ℝ)] := by
    funext a; fin_cases a
    · exact congrArg _ hA0
    · exact congrArg _ hA1
    · exact congrArg _ hA2
  have e2 : (fun e => (CutTab.bq Tab.t002 e : ℝ)) = ![(Tab.bQ Tab.t002.1 Tab.t002.2.1 : ℝ),
      (Tab.bQ Tab.t002.1 Tab.t002.2.2 : ℝ), (Tab.bQ Tab.t002.2.1 Tab.t002.2.2 : ℝ)] := by
    funext e; fin_cases e <;> rfl
  rw [e1, e2]
  exact h

/-! ## The charts used -/

theorem box_c00 : OK ![some false, some false, some false] ∅ := box_of (by decide) T002_c00.c00

theorem box_c01 : OK ![some false, some false, some true] ∅ := box_of (by decide) T002_c01.c01

theorem box_c02 : OK ![some false, some false, none] {0} := box_of (by decide) T002_c02.c02

theorem box_c03 : OK ![some false, some false, none] {1} := box_of (by decide) T002_c03.c03

theorem box_c05 : OK ![some false, some true, some false] ∅ := box_of (by decide) T002_c05.c05

theorem box_c06 : OK ![some false, some true, some true] ∅ := box_of (by decide) T002_c06.c06

theorem box_c07 : OK ![some false, some true, none] {0} := box_of (by decide) T002_c07.c07

theorem box_c08 : OK ![some false, some true, none] {1} := box_of (by decide) T002_c08.c08

theorem box_c09 : OK ![some false, some true, none] {2} := box_of (by decide) T002_c09.c09

theorem box_c10 : OK ![some false, none, some false] {0} := box_of (by decide) T002_c10.c10

theorem box_c11 : OK ![some false, none, some false] {1} := box_of (by decide) T002_c11.c11

theorem box_c12 : OK ![some false, none, some false] {2} := box_of (by decide) T002_c12.c12

theorem box_c13 : OK ![some false, none, some true] {0} := box_of (by decide) T002_c13.c13

theorem box_c14 : OK ![some false, none, some true] {1} := box_of (by decide) T002_c14.c14

theorem box_c15 : OK ![some false, none, some true] {2} := box_of (by decide) T002_c15.c15

theorem box_c16 : OK ![some false, none, none] {0, 1} := box_of (by decide) T002_c16.c16

theorem box_c17 : OK ![some false, none, none] {0, 2} := box_of (by decide) T002_c17.c17

theorem box_c18 : OK ![some false, none, none] {1, 2} := box_of (by decide) T002_c18.c18

theorem box_c24 : OK ![some true, some true, some false] ∅ := box_of (by decide) T002_c24.c24

theorem box_c26 : OK ![some true, some true, none] {0} := box_of (by decide) T002_c26.c26

theorem box_c29 : OK ![some true, none, some false] {0} := box_of (by decide) T002_c29.c29

theorem box_c30 : OK ![some true, none, some false] {1} := box_of (by decide) T002_c30.c30

theorem box_c31 : OK ![some true, none, some false] {2} := box_of (by decide) T002_c31.c31

theorem box_c32 : OK ![some true, none, some true] {0} := box_of (by decide) T002_c32.c32

theorem box_c35 : OK ![some true, none, none] {0, 1} := box_of (by decide) T002_c35.c35

theorem box_c36 : OK ![some true, none, none] {0, 2} := box_of (by decide) T002_c36.c36

theorem box_c37 : OK ![some true, none, none] {1, 2} := box_of (by decide) T002_c37.c37

theorem box_c56 : OK ![none, none, some false] {0, 1} := box_of (by decide) T002_c56.c56

theorem box_c58 : OK ![none, none, some false] {1, 2} := box_of (by decide) T002_c58.c58

theorem box_c59 : OK ![none, none, some true] {0, 1} := box_of (by decide) T002_c59.c59

theorem box_c61 : OK ![none, none, some true] {1, 2} := box_of (by decide) T002_c61.c61

theorem box_c62 : OK ![none, none, none] {0, 1, 2} := box_of (by decide) T002_c62.c62

theorem cut_chhm_j1 : OK
    ![some true, some true, none] {1} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chhm_j1 (by decide +kernel) ?_
  simp only [C002.cells_chhm_j1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hhm_j1_c0.cell

theorem cut_chmh_j1 : OK
    ![some true, none, some true] {1} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chmh_j1 (by decide +kernel) ?_
  simp only [C002.cells_chmh_j1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hmh_j1_c0.cell

theorem cut_chmh_j2 : OK
    ![some true, none, some true] {2} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chmh_j2 (by decide +kernel) ?_
  simp only [C002.cells_chmh_j2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hmh_j2_c0.cell

theorem cut_chhm_j3 : OK
    ![some true, some true, none] {3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chhm_j3 (by decide +kernel) ?_
  simp only [C002.cells_chhm_j3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hhm_j3_c0.cell

theorem cut_chmh_j3 : OK
    ![some true, none, some true] {3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chmh_j3 (by decide +kernel) ?_
  simp only [C002.cells_chmh_j3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hmh_j3_c0.cell

theorem cut_chmm_j03 : OK
    ![some true, none, none] {0, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chmm_j03 (by decide +kernel) ?_
  simp only [C002.cells_chmm_j03, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hmm_j03_c0.cell

theorem cut_chmm_j13 : OK
    ![some true, none, none] {1, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chmm_j13 (by decide +kernel) ?_
  simp only [C002.cells_chmm_j13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hmm_j13_c0.cell

theorem cut_chmm_j23 : OK
    ![some true, none, none] {2, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_chmm_j23 (by decide +kernel) ?_
  simp only [C002.cells_chmm_j23, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_hmm_j23_c0.cell

theorem cut_cmmh_j03 : OK
    ![none, none, some true] {0, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_cmmh_j03 (by decide +kernel) ?_
  simp only [C002.cells_cmmh_j03, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_mmh_j03_c0.cell

theorem cut_cmmh_j13 : OK
    ![none, none, some true] {1, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_cmmh_j13 (by decide +kernel) ?_
  simp only [C002.cells_cmmh_j13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_mmh_j13_c0.cell

theorem cut_cmmm_j013 : OK
    ![none, none, none] {0, 1, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_cmmm_j013 (by decide +kernel) ?_
  simp only [C002.cells_cmmm_j013, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_mmm_j013_c0.cell

theorem cut_cmmm_j123 : OK
    ![none, none, none] {1, 2, 3} := by
  unfold OK; rw [← L_eq]
  refine cutOK_rowT F27_24B_4.tab F27_24B_4.ubar sys_F27_24B_4 Tab.hh_sys Tab.hn_sys Tab.t002 _ C002.hA _ _
    C002.cov_cmmm_j123 (by decide +kernel) ?_
  simp only [C002.cells_cmmm_j123, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact K002_mmm_j123_c0.cell

/-! ## Dispatch -/

theorem all (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) (hJ : J.card = nfree F) : OK F J := by
  have hF0 : F 0 = some false ∨ F 0 = some true ∨ F 0 = none := by
    cases F 0 with | none => simp | some b => cases b <;> simp
  have hF1 : F 1 = some false ∨ F 1 = some true ∨ F 1 = none := by
    cases F 1 with | none => simp | some b => cases b <;> simp
  have hF2 : F 2 = some false ∨ F 2 = some true ∨ F 2 = none := by
    cases F 2 with | none => simp | some b => cases b <;> simp
  rcases hF0 with h0 | h0 | h0 <;> rcases hF1 with h1 | h1 | h1 <;> rcases hF2 with h2 | h2 | h2
  · have hFeq : F = ![some false, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    exact box_c00
  · have hFeq : F = ![some false, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    exact box_c01
  · have hFeq : F = ![some false, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c02
    · exact box_c03
    · apply sw01
      rw [show swap01F ![some false, some false, none] = ![some false, some false, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact box_c03
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some false, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    exact box_c05
  · have hFeq : F = ![some false, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    exact box_c06
  · have hFeq : F = ![some false, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c07
    · exact box_c08
    · exact box_c09
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some false, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c10
    · exact box_c11
    · exact box_c12
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some false, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c13
    · exact box_c14
    · exact box_c15
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some false, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact box_c16
    · exact box_c17
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
    · exact box_c18
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some true, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    apply sw01
    rw [show swap01F ![some true, some false, some false] = ![some false, some true, some false] by
          funext a; fin_cases a <;> rfl,
        show swap01J4 ∅ = ∅ by decide]
    exact box_c05
  · have hFeq : F = ![some true, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    apply sw01
    rw [show swap01F ![some true, some false, some true] = ![some false, some true, some true] by
          funext a; fin_cases a <;> rfl,
        show swap01J4 ∅ = ∅ by decide]
    exact box_c06
  · have hFeq : F = ![some true, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0} = {0} by decide]
      exact box_c07
    · apply sw01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1} = {2} by decide]
      exact box_c09
    · apply sw01
      rw [show swap01F ![some true, some false, none] = ![some false, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact box_c08
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some true, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    exact box_c24
  · have hFeq : F = ![some true, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := Finset.card_eq_zero.1 (hJ.trans (by decide))
    subst hJeq
    exact cutOK_sum_gt (by decide +kernel)
  · have hFeq : F = ![some true, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c26
    · exact cut_chhm_j1
    · apply sw01
      rw [show swap01F ![some true, some true, none] = ![some true, some true, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact cut_chhm_j1
    · exact cut_chhm_j3
  · have hFeq : F = ![some true, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c29
    · exact box_c30
    · exact box_c31
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![some true, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c32
    · exact cut_chmh_j1
    · exact cut_chmh_j2
    · exact cut_chmh_j3
  · have hFeq : F = ![some true, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact box_c35
    · exact box_c36
    · exact cut_chmm_j03
    · exact box_c37
    · exact cut_chmm_j13
    · exact cut_chmm_j23
  · have hFeq : F = ![none, some false, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![none, some false, some false] = ![some false, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0} = {0} by decide]
      exact box_c10
    · apply sw01
      rw [show swap01F ![none, some false, some false] = ![some false, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1} = {2} by decide]
      exact box_c12
    · apply sw01
      rw [show swap01F ![none, some false, some false] = ![some false, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact box_c11
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![none, some false, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![none, some false, some true] = ![some false, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0} = {0} by decide]
      exact box_c13
    · apply sw01
      rw [show swap01F ![none, some false, some true] = ![some false, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1} = {2} by decide]
      exact box_c15
    · apply sw01
      rw [show swap01F ![none, some false, some true] = ![some false, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact box_c14
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![none, some false, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 1} = {0, 2} by decide]
      exact box_c17
    · apply sw01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 2} = {0, 1} by decide]
      exact box_c16
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
    · apply sw01
      rw [show swap01F ![none, some false, none] = ![some false, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1, 2} = {1, 2} by decide]
      exact box_c18
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![none, some true, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![none, some true, some false] = ![some true, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0} = {0} by decide]
      exact box_c29
    · apply sw01
      rw [show swap01F ![none, some true, some false] = ![some true, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1} = {2} by decide]
      exact box_c31
    · apply sw01
      rw [show swap01F ![none, some true, some false] = ![some true, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact box_c30
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![none, some true, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_1 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0} = {0} by decide]
      exact box_c32
    · apply sw01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1} = {2} by decide]
      exact cut_chmh_j2
    · apply sw01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2} = {1} by decide]
      exact cut_chmh_j1
    · apply sw01
      rw [show swap01F ![none, some true, some true] = ![some true, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {3} = {3} by decide]
      exact cut_chmh_j3
  · have hFeq : F = ![none, some true, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl | rfl | rfl
    · apply sw01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 1} = {0, 2} by decide]
      exact box_c36
    · apply sw01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 2} = {0, 1} by decide]
      exact box_c35
    · apply sw01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 3} = {0, 3} by decide]
      exact cut_chmm_j03
    · apply sw01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1, 2} = {1, 2} by decide]
      exact box_c37
    · apply sw01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {1, 3} = {2, 3} by decide]
      exact cut_chmm_j23
    · apply sw01
      rw [show swap01F ![none, some true, none] = ![some true, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2, 3} = {1, 3} by decide]
      exact cut_chmm_j13
  · have hFeq : F = ![none, none, some false] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact box_c56
    · apply sw01
      rw [show swap01F ![none, none, some false] = ![none, none, some false] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 2} = {0, 1} by decide]
      exact box_c56
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
    · exact box_c58
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
    · exact cutOK_sum_lt (by decide) (by decide +kernel)
  · have hFeq : F = ![none, none, some true] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_2 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact box_c59
    · apply sw01
      rw [show swap01F ![none, none, some true] = ![none, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 2} = {0, 1} by decide]
      exact box_c59
    · exact cut_cmmh_j03
    · exact box_c61
    · exact cut_cmmh_j13
    · apply sw01
      rw [show swap01F ![none, none, some true] = ![none, none, some true] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {2, 3} = {1, 3} by decide]
      exact cut_cmmh_j13
  · have hFeq : F = ![none, none, none] := by
      funext a; fin_cases a <;> assumption
    subst hFeq
    have hJeq := finset_fin4_card_3 J (hJ.trans (by decide))
    rcases hJeq with rfl | rfl | rfl | rfl
    · exact box_c62
    · exact cut_cmmm_j013
    · apply sw01
      rw [show swap01F ![none, none, none] = ![none, none, none] by
            funext a; fin_cases a <;> rfl,
          show swap01J4 {0, 2, 3} = {0, 1, 3} by decide]
      exact cut_cmmm_j013
    · exact cut_cmmm_j123

theorem bound :
    TripleBound (sys_F27_24B_4.h Tab.t002.1) (sys_F27_24B_4.h Tab.t002.2.1) (sys_F27_24B_4.h Tab.t002.2.2)
      (b_F27_24B_4 Tab.t002.1 Tab.t002.2.1) (b_F27_24B_4 Tab.t002.1 Tab.t002.2.2)
      (b_F27_24B_4 Tab.t002.2.1 Tab.t002.2.2)
      (w_F27_24B_4 Tab.t002.1 Tab.t002.2.1) (w_F27_24B_4 Tab.t002.2.1 Tab.t002.1)
      (w_F27_24B_4 Tab.t002.1 Tab.t002.2.2) (w_F27_24B_4 Tab.t002.2.2 Tab.t002.1)
      (w_F27_24B_4 Tab.t002.2.1 Tab.t002.2.2) (w_F27_24B_4 Tab.t002.2.2 Tab.t002.2.1)
      (FileTab.boundOf F27_24B_4.tab.ts F27_24B_4.upT Tab.t002)
      (rowT sys_F27_24B_4 F27_24B_4.tab.fd F27_24B_4.tab.md Tab.t002) := by
  simp only [Tab.L002_eq, Tab.hh_sys, ← Tab.bQ_cast, ← Tab.wQ_cast]
  have h := tripleBound_cutQ F27_24B_4.tab sys_F27_24B_4 Tab.t002 (Tab.L002 : ℝ) C002.hA
    (CutTab.bq Tab.t002) (CutTab.wq Tab.t002) all
  rw [hA0, hA1, hA2] at h
  exact h

end D4Packing.CasePairs.T2b.Triples.F27_24B_4.T002
