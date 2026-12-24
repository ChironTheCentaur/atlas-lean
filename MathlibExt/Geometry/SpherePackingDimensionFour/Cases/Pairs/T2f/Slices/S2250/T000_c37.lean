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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_S72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c37_Qhcut_tr_ch_35

/-!
# Piece-split canonical chart `c37` (`F = ['0', '0', '0']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.25-2.275.json`
sha256: `dc559c7aa16cc1bbcd052689da9d8752f635bc0cbb0a3599436d1a9a521052a5`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 22421 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2250.T000_c37

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCut D4Packing.CasePairs.T2f.S2250 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2250.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2250.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 159 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6

theorem hS_cons {c : Cfg} {a : Tree} {x y : ℕ} {l : List (Tree × ℕ × ℕ)}
    (h : check c a x y = true) (hl : ∀ p ∈ l, check c p.1 p.2.1 p.2.2 = true) :
    ∀ p ∈ (a, x, y) :: l, check c p.1 p.2.1 p.2.2 = true := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  exacts [h, hl p hp]

set_option maxHeartbeats 0 in

theorem hS_tr_ch_0 : ∀ p ∈ HS_tr_ch_0, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0_0
    (hS_cons hsub_tr_ch_0_1
    (hS_cons hsub_tr_ch_0_2
    (hS_cons hsub_tr_ch_0_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_1 : ∀ p ∈ HS_tr_ch_1, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_1_0
    (hS_cons hsub_tr_ch_1_1
    (hS_cons hsub_tr_ch_1_2
    (hS_cons hsub_tr_ch_1_3
    (hS_cons hsub_tr_ch_1_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_2 : ∀ p ∈ HS_tr_ch_2, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_2_0
    (hS_cons hsub_tr_ch_2_1
    (hS_cons hsub_tr_ch_2_2
    (hS_cons hsub_tr_ch_2_3
    (hS_cons hsub_tr_ch_2_4
    (hS_cons hsub_tr_ch_2_5
    (hS_cons hsub_tr_ch_2_6
    (hS_cons hsub_tr_ch_2_7
    (hS_cons hsub_tr_ch_2_8
    (hS_cons hsub_tr_ch_2_9
    (hS_cons hsub_tr_ch_2_10
    (hS_cons hsub_tr_ch_2_11
    (hS_cons hsub_tr_ch_2_12
    (hS_cons hsub_tr_ch_2_13
    (hS_cons hsub_tr_ch_2_14
    (hS_cons hsub_tr_ch_2_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_3 : ∀ p ∈ HS_tr_ch_3, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_3_0
    (hS_cons hsub_tr_ch_3_1
    (hS_cons hsub_tr_ch_3_2
    (hS_cons hsub_tr_ch_3_3
    (hS_cons hsub_tr_ch_3_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_4 : ∀ p ∈ HS_tr_ch_4, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_4_0
    (hS_cons hsub_tr_ch_4_1
    (hS_cons hsub_tr_ch_4_2
    (hS_cons hsub_tr_ch_4_3
    (hS_cons hsub_tr_ch_4_4
    (hS_cons hsub_tr_ch_4_5
    (hS_cons hsub_tr_ch_4_6
    (hS_cons hsub_tr_ch_4_7
    (hS_cons hsub_tr_ch_4_8
    (hS_cons hsub_tr_ch_4_9
    (hS_cons hsub_tr_ch_4_10
    (hS_cons hsub_tr_ch_4_11
    (hS_cons hsub_tr_ch_4_12
    (hS_cons hsub_tr_ch_4_13
    (hS_cons hsub_tr_ch_4_14
    (hS_cons hsub_tr_ch_4_15
    (hS_cons hsub_tr_ch_4_16
    (hS_cons hsub_tr_ch_4_17
    (fun _ h => nomatch h))))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_6 : ∀ p ∈ HS_tr_ch_6, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_6_0
    (hS_cons hsub_tr_ch_6_1
    (hS_cons hsub_tr_ch_6_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_7 : ∀ p ∈ HS_tr_ch_7, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_7_0
    (hS_cons hsub_tr_ch_7_1
    (hS_cons hsub_tr_ch_7_2
    (hS_cons hsub_tr_ch_7_3
    (hS_cons hsub_tr_ch_7_4
    (hS_cons hsub_tr_ch_7_5
    (hS_cons hsub_tr_ch_7_6
    (hS_cons hsub_tr_ch_7_7
    (hS_cons hsub_tr_ch_7_8
    (hS_cons hsub_tr_ch_7_9
    (hS_cons hsub_tr_ch_7_10
    (hS_cons hsub_tr_ch_7_11
    (hS_cons hsub_tr_ch_7_12
    (hS_cons hsub_tr_ch_7_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_8 : ∀ p ∈ HS_tr_ch_8, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_8_0
    (hS_cons hsub_tr_ch_8_1
    (hS_cons hsub_tr_ch_8_2
    (hS_cons hsub_tr_ch_8_3
    (hS_cons hsub_tr_ch_8_4
    (hS_cons hsub_tr_ch_8_5
    (hS_cons hsub_tr_ch_8_6
    (hS_cons hsub_tr_ch_8_7
    (hS_cons hsub_tr_ch_8_8
    (hS_cons hsub_tr_ch_8_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_12 : ∀ p ∈ HS_tr_ch_12, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_12_0
    (hS_cons hsub_tr_ch_12_1
    (hS_cons hsub_tr_ch_12_2
    (hS_cons hsub_tr_ch_12_3
    (hS_cons hsub_tr_ch_12_4
    (hS_cons hsub_tr_ch_12_5
    (hS_cons hsub_tr_ch_12_6
    (hS_cons hsub_tr_ch_12_7
    (hS_cons hsub_tr_ch_12_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_13 : ∀ p ∈ HS_tr_ch_13, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_13_0
    (hS_cons hsub_tr_ch_13_1
    (hS_cons hsub_tr_ch_13_2
    (hS_cons hsub_tr_ch_13_3
    (hS_cons hsub_tr_ch_13_4
    (hS_cons hsub_tr_ch_13_5
    (hS_cons hsub_tr_ch_13_6
    (hS_cons hsub_tr_ch_13_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_18 : ∀ p ∈ HS_tr_ch_18, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_18_0
    (hS_cons hsub_tr_ch_18_1
    (hS_cons hsub_tr_ch_18_2
    (hS_cons hsub_tr_ch_18_3
    (hS_cons hsub_tr_ch_18_4
    (hS_cons hsub_tr_ch_18_5
    (hS_cons hsub_tr_ch_18_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_19 : ∀ p ∈ HS_tr_ch_19, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_19_0
    (hS_cons hsub_tr_ch_19_1
    (hS_cons hsub_tr_ch_19_2
    (hS_cons hsub_tr_ch_19_3
    (hS_cons hsub_tr_ch_19_4
    (hS_cons hsub_tr_ch_19_5
    (hS_cons hsub_tr_ch_19_6
    (hS_cons hsub_tr_ch_19_7
    (hS_cons hsub_tr_ch_19_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_20 : ∀ p ∈ HS_tr_ch_20, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_20_0
    (hS_cons hsub_tr_ch_20_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_21 : ∀ p ∈ HS_tr_ch_21, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_21_0
    (hS_cons hsub_tr_ch_21_1
    (hS_cons hsub_tr_ch_21_2
    (hS_cons hsub_tr_ch_21_3
    (hS_cons hsub_tr_ch_21_4
    (hS_cons hsub_tr_ch_21_5
    (hS_cons hsub_tr_ch_21_6
    (hS_cons hsub_tr_ch_21_7
    (hS_cons hsub_tr_ch_21_8
    (hS_cons hsub_tr_ch_21_9
    (hS_cons hsub_tr_ch_21_10
    (hS_cons hsub_tr_ch_21_11
    (hS_cons hsub_tr_ch_21_12
    (hS_cons hsub_tr_ch_21_13
    (hS_cons hsub_tr_ch_21_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_22 : ∀ p ∈ HS_tr_ch_22, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_22_0
    (hS_cons hsub_tr_ch_22_1
    (hS_cons hsub_tr_ch_22_2
    (hS_cons hsub_tr_ch_22_3
    (hS_cons hsub_tr_ch_22_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_23 : ∀ p ∈ HS_tr_ch_23, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_23_0
    (hS_cons hsub_tr_ch_23_1
    (hS_cons hsub_tr_ch_23_2
    (hS_cons hsub_tr_ch_23_3
    (hS_cons hsub_tr_ch_23_4
    (hS_cons hsub_tr_ch_23_5
    (hS_cons hsub_tr_ch_23_6
    (hS_cons hsub_tr_ch_23_7
    (hS_cons hsub_tr_ch_23_8
    (hS_cons hsub_tr_ch_23_9
    (hS_cons hsub_tr_ch_23_10
    (hS_cons hsub_tr_ch_23_11
    (hS_cons hsub_tr_ch_23_12
    (hS_cons hsub_tr_ch_23_13
    (hS_cons hsub_tr_ch_23_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_25 : ∀ p ∈ HS_tr_ch_25, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_25_0
    (hS_cons hsub_tr_ch_25_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_26 : ∀ p ∈ HS_tr_ch_26, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_26_0
    (hS_cons hsub_tr_ch_26_1
    (hS_cons hsub_tr_ch_26_2
    (hS_cons hsub_tr_ch_26_3
    (hS_cons hsub_tr_ch_26_4
    (hS_cons hsub_tr_ch_26_5
    (hS_cons hsub_tr_ch_26_6
    (hS_cons hsub_tr_ch_26_7
    (hS_cons hsub_tr_ch_26_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_27 : ∀ p ∈ HS_tr_ch_27, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_27_0
    (hS_cons hsub_tr_ch_27_1
    (hS_cons hsub_tr_ch_27_2
    (hS_cons hsub_tr_ch_27_3
    (hS_cons hsub_tr_ch_27_4
    (hS_cons hsub_tr_ch_27_5
    (hS_cons hsub_tr_ch_27_6
    (hS_cons hsub_tr_ch_27_7
    (hS_cons hsub_tr_ch_27_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_30 : ∀ p ∈ HS_tr_ch_30, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_30_0
    (hS_cons hsub_tr_ch_30_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_32 : ∀ p ∈ HS_tr_ch_32, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_32_0
    (hS_cons hsub_tr_ch_32_1
    (hS_cons hsub_tr_ch_32_2
    (hS_cons hsub_tr_ch_32_3
    (hS_cons hsub_tr_ch_32_4
    (hS_cons hsub_tr_ch_32_5
    (hS_cons hsub_tr_ch_32_6
    (hS_cons hsub_tr_ch_32_7
    (hS_cons hsub_tr_ch_32_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_33 : ∀ p ∈ HS_tr_ch_33, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_33_0
    (hS_cons hsub_tr_ch_33_1
    (hS_cons hsub_tr_ch_33_2
    (hS_cons hsub_tr_ch_33_3
    (hS_cons hsub_tr_ch_33_4
    (hS_cons hsub_tr_ch_33_5
    (hS_cons hsub_tr_ch_33_6
    (hS_cons hsub_tr_ch_33_7
    (hS_cons hsub_tr_ch_33_8
    (hS_cons hsub_tr_ch_33_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_34 : ∀ p ∈ HS_tr_ch_34, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_34_0
    (hS_cons hsub_tr_ch_34_1
    (hS_cons hsub_tr_ch_34_2
    (hS_cons hsub_tr_ch_34_3
    (hS_cons hsub_tr_ch_34_4
    (hS_cons hsub_tr_ch_34_5
    (hS_cons hsub_tr_ch_34_6
    (hS_cons hsub_tr_ch_34_7
    (hS_cons hsub_tr_ch_34_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_35 : ∀ p ∈ HS_tr_ch_35, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_35_0
    (hS_cons hsub_tr_ch_35_1
    (hS_cons hsub_tr_ch_35_2
    (hS_cons hsub_tr_ch_35_3
    (hS_cons hsub_tr_ch_35_4
    (hS_cons hsub_tr_ch_35_5
    (hS_cons hsub_tr_ch_35_6
    (hS_cons hsub_tr_ch_35_7
    (hS_cons hsub_tr_ch_35_8
    (hS_cons hsub_tr_ch_35_9
    (hS_cons hsub_tr_ch_35_10
    (fun _ h => nomatch h)))))))))))

theorem hsub_tr_ch_0 : check cfg (fillT HS_tr_ch_0 stub_tr_ch_0) hx_tr_ch_0 hy_tr_ch_0 = true :=
  check_fill hS_tr_ch_0 stub_tr_ch_0 hx_tr_ch_0 hy_tr_ch_0 hcut_tr_ch_0

theorem hsub_tr_ch_1 : check cfg (fillT HS_tr_ch_1 stub_tr_ch_1) hx_tr_ch_1 hy_tr_ch_1 = true :=
  check_fill hS_tr_ch_1 stub_tr_ch_1 hx_tr_ch_1 hy_tr_ch_1 hcut_tr_ch_1

theorem hsub_tr_ch_2 : check cfg (fillT HS_tr_ch_2 stub_tr_ch_2) hx_tr_ch_2 hy_tr_ch_2 = true :=
  check_fill hS_tr_ch_2 stub_tr_ch_2 hx_tr_ch_2 hy_tr_ch_2 hcut_tr_ch_2

theorem hsub_tr_ch_3 : check cfg (fillT HS_tr_ch_3 stub_tr_ch_3) hx_tr_ch_3 hy_tr_ch_3 = true :=
  check_fill hS_tr_ch_3 stub_tr_ch_3 hx_tr_ch_3 hy_tr_ch_3 hcut_tr_ch_3

theorem hsub_tr_ch_4 : check cfg (fillT HS_tr_ch_4 stub_tr_ch_4) hx_tr_ch_4 hy_tr_ch_4 = true :=
  check_fill hS_tr_ch_4 stub_tr_ch_4 hx_tr_ch_4 hy_tr_ch_4 hcut_tr_ch_4

theorem hsub_tr_ch_6 : check cfg (fillT HS_tr_ch_6 stub_tr_ch_6) hx_tr_ch_6 hy_tr_ch_6 = true :=
  check_fill hS_tr_ch_6 stub_tr_ch_6 hx_tr_ch_6 hy_tr_ch_6 hcut_tr_ch_6

theorem hsub_tr_ch_7 : check cfg (fillT HS_tr_ch_7 stub_tr_ch_7) hx_tr_ch_7 hy_tr_ch_7 = true :=
  check_fill hS_tr_ch_7 stub_tr_ch_7 hx_tr_ch_7 hy_tr_ch_7 hcut_tr_ch_7

theorem hsub_tr_ch_8 : check cfg (fillT HS_tr_ch_8 stub_tr_ch_8) hx_tr_ch_8 hy_tr_ch_8 = true :=
  check_fill hS_tr_ch_8 stub_tr_ch_8 hx_tr_ch_8 hy_tr_ch_8 hcut_tr_ch_8

theorem hsub_tr_ch_12 : check cfg (fillT HS_tr_ch_12 stub_tr_ch_12) hx_tr_ch_12 hy_tr_ch_12 = true :=
  check_fill hS_tr_ch_12 stub_tr_ch_12 hx_tr_ch_12 hy_tr_ch_12 hcut_tr_ch_12

theorem hsub_tr_ch_13 : check cfg (fillT HS_tr_ch_13 stub_tr_ch_13) hx_tr_ch_13 hy_tr_ch_13 = true :=
  check_fill hS_tr_ch_13 stub_tr_ch_13 hx_tr_ch_13 hy_tr_ch_13 hcut_tr_ch_13

theorem hsub_tr_ch_18 : check cfg (fillT HS_tr_ch_18 stub_tr_ch_18) hx_tr_ch_18 hy_tr_ch_18 = true :=
  check_fill hS_tr_ch_18 stub_tr_ch_18 hx_tr_ch_18 hy_tr_ch_18 hcut_tr_ch_18

theorem hsub_tr_ch_19 : check cfg (fillT HS_tr_ch_19 stub_tr_ch_19) hx_tr_ch_19 hy_tr_ch_19 = true :=
  check_fill hS_tr_ch_19 stub_tr_ch_19 hx_tr_ch_19 hy_tr_ch_19 hcut_tr_ch_19

theorem hsub_tr_ch_20 : check cfg (fillT HS_tr_ch_20 stub_tr_ch_20) hx_tr_ch_20 hy_tr_ch_20 = true :=
  check_fill hS_tr_ch_20 stub_tr_ch_20 hx_tr_ch_20 hy_tr_ch_20 hcut_tr_ch_20

theorem hsub_tr_ch_21 : check cfg (fillT HS_tr_ch_21 stub_tr_ch_21) hx_tr_ch_21 hy_tr_ch_21 = true :=
  check_fill hS_tr_ch_21 stub_tr_ch_21 hx_tr_ch_21 hy_tr_ch_21 hcut_tr_ch_21

theorem hsub_tr_ch_22 : check cfg (fillT HS_tr_ch_22 stub_tr_ch_22) hx_tr_ch_22 hy_tr_ch_22 = true :=
  check_fill hS_tr_ch_22 stub_tr_ch_22 hx_tr_ch_22 hy_tr_ch_22 hcut_tr_ch_22

theorem hsub_tr_ch_23 : check cfg (fillT HS_tr_ch_23 stub_tr_ch_23) hx_tr_ch_23 hy_tr_ch_23 = true :=
  check_fill hS_tr_ch_23 stub_tr_ch_23 hx_tr_ch_23 hy_tr_ch_23 hcut_tr_ch_23

theorem hsub_tr_ch_25 : check cfg (fillT HS_tr_ch_25 stub_tr_ch_25) hx_tr_ch_25 hy_tr_ch_25 = true :=
  check_fill hS_tr_ch_25 stub_tr_ch_25 hx_tr_ch_25 hy_tr_ch_25 hcut_tr_ch_25

theorem hsub_tr_ch_26 : check cfg (fillT HS_tr_ch_26 stub_tr_ch_26) hx_tr_ch_26 hy_tr_ch_26 = true :=
  check_fill hS_tr_ch_26 stub_tr_ch_26 hx_tr_ch_26 hy_tr_ch_26 hcut_tr_ch_26

theorem hsub_tr_ch_27 : check cfg (fillT HS_tr_ch_27 stub_tr_ch_27) hx_tr_ch_27 hy_tr_ch_27 = true :=
  check_fill hS_tr_ch_27 stub_tr_ch_27 hx_tr_ch_27 hy_tr_ch_27 hcut_tr_ch_27

theorem hsub_tr_ch_30 : check cfg (fillT HS_tr_ch_30 stub_tr_ch_30) hx_tr_ch_30 hy_tr_ch_30 = true :=
  check_fill hS_tr_ch_30 stub_tr_ch_30 hx_tr_ch_30 hy_tr_ch_30 hcut_tr_ch_30

theorem hsub_tr_ch_32 : check cfg (fillT HS_tr_ch_32 stub_tr_ch_32) hx_tr_ch_32 hy_tr_ch_32 = true :=
  check_fill hS_tr_ch_32 stub_tr_ch_32 hx_tr_ch_32 hy_tr_ch_32 hcut_tr_ch_32

theorem hsub_tr_ch_33 : check cfg (fillT HS_tr_ch_33 stub_tr_ch_33) hx_tr_ch_33 hy_tr_ch_33 = true :=
  check_fill hS_tr_ch_33 stub_tr_ch_33 hx_tr_ch_33 hy_tr_ch_33 hcut_tr_ch_33

theorem hsub_tr_ch_34 : check cfg (fillT HS_tr_ch_34 stub_tr_ch_34) hx_tr_ch_34 hy_tr_ch_34 = true :=
  check_fill hS_tr_ch_34 stub_tr_ch_34 hx_tr_ch_34 hy_tr_ch_34 hcut_tr_ch_34

theorem hsub_tr_ch_35 : check cfg (fillT HS_tr_ch_35 stub_tr_ch_35) hx_tr_ch_35 hy_tr_ch_35 = true :=
  check_fill hS_tr_ch_35 stub_tr_ch_35 hx_tr_ch_35 hy_tr_ch_35 hcut_tr_ch_35

set_option maxHeartbeats 0 in

theorem hS_tr_ch : ∀ p ∈ HS_tr_ch, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0
    (hS_cons hsub_tr_ch_1
    (hS_cons hsub_tr_ch_2
    (hS_cons hsub_tr_ch_3
    (hS_cons hsub_tr_ch_4
    (hS_cons hsub_tr_ch_5
    (hS_cons hsub_tr_ch_6
    (hS_cons hsub_tr_ch_7
    (hS_cons hsub_tr_ch_8
    (hS_cons hsub_tr_ch_9
    (hS_cons hsub_tr_ch_10
    (hS_cons hsub_tr_ch_11
    (hS_cons hsub_tr_ch_12
    (hS_cons hsub_tr_ch_13
    (hS_cons hsub_tr_ch_14
    (hS_cons hsub_tr_ch_15
    (hS_cons hsub_tr_ch_16
    (hS_cons hsub_tr_ch_17
    (hS_cons hsub_tr_ch_18
    (hS_cons hsub_tr_ch_19
    (hS_cons hsub_tr_ch_20
    (hS_cons hsub_tr_ch_21
    (hS_cons hsub_tr_ch_22
    (hS_cons hsub_tr_ch_23
    (hS_cons hsub_tr_ch_24
    (hS_cons hsub_tr_ch_25
    (hS_cons hsub_tr_ch_26
    (hS_cons hsub_tr_ch_27
    (hS_cons hsub_tr_ch_28
    (hS_cons hsub_tr_ch_29
    (hS_cons hsub_tr_ch_30
    (hS_cons hsub_tr_ch_31
    (hS_cons hsub_tr_ch_32
    (hS_cons hsub_tr_ch_33
    (hS_cons hsub_tr_ch_34
    (hS_cons hsub_tr_ch_35
    (hS_cons hsub_tr_ch_36
    (fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

theorem c37 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2250.sys (D4Packing.CasePairs.T2f.S2250.tab.fd.G3 D4Packing.CasePairs.T2f.S2250.sys) (mdK D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.kap) Tab.t000)
  ![some false, some false, some false] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2250.kap D4Packing.CasePairs.T2f.S2250.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2250.T000_c37
