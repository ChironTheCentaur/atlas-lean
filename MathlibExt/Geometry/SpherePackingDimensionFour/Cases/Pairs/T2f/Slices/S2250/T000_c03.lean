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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c03_Qhcut_tr_ch_6

/-!
# Piece-split canonical chart `c03` (`F = ['n', 'n', '0']`, `J = [1, 2]`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.25-2.275.json`
sha256: `dc559c7aa16cc1bbcd052689da9d8752f635bc0cbb0a3599436d1a9a521052a5`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x30x15, 6703 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2250.T000_c03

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
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 167 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6
  · exact hp_7
  · exact hp_8

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6
  · exact hqB_7
  · exact hqB_8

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
    (hS_cons hsub_tr_ch_0_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_1 : ∀ p ∈ HS_tr_ch_1, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_1_0
    (hS_cons hsub_tr_ch_1_1
    (hS_cons hsub_tr_ch_1_2
    (hS_cons hsub_tr_ch_1_3
    (fun _ h => nomatch h))))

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
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_3 : ∀ p ∈ HS_tr_ch_3, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_3_0
    (hS_cons hsub_tr_ch_3_1
    (hS_cons hsub_tr_ch_3_2
    (hS_cons hsub_tr_ch_3_3
    (hS_cons hsub_tr_ch_3_4
    (hS_cons hsub_tr_ch_3_5
    (hS_cons hsub_tr_ch_3_6
    (hS_cons hsub_tr_ch_3_7
    (hS_cons hsub_tr_ch_3_8
    (hS_cons hsub_tr_ch_3_9
    (hS_cons hsub_tr_ch_3_10
    (hS_cons hsub_tr_ch_3_11
    (fun _ h => nomatch h))))))))))))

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
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_5 : ∀ p ∈ HS_tr_ch_5, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_5_0
    (hS_cons hsub_tr_ch_5_1
    (hS_cons hsub_tr_ch_5_2
    (hS_cons hsub_tr_ch_5_3
    (hS_cons hsub_tr_ch_5_4
    (hS_cons hsub_tr_ch_5_5
    (hS_cons hsub_tr_ch_5_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_6 : ∀ p ∈ HS_tr_ch_6, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_6_0
    (hS_cons hsub_tr_ch_6_1
    (hS_cons hsub_tr_ch_6_2
    (hS_cons hsub_tr_ch_6_3
    (hS_cons hsub_tr_ch_6_4
    (hS_cons hsub_tr_ch_6_5
    (hS_cons hsub_tr_ch_6_6
    (hS_cons hsub_tr_ch_6_7
    (hS_cons hsub_tr_ch_6_8
    (hS_cons hsub_tr_ch_6_9
    (hS_cons hsub_tr_ch_6_10
    (hS_cons hsub_tr_ch_6_11
    (hS_cons hsub_tr_ch_6_12
    (fun _ h => nomatch h)))))))))))))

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

theorem hsub_tr_ch_5 : check cfg (fillT HS_tr_ch_5 stub_tr_ch_5) hx_tr_ch_5 hy_tr_ch_5 = true :=
  check_fill hS_tr_ch_5 stub_tr_ch_5 hx_tr_ch_5 hy_tr_ch_5 hcut_tr_ch_5

theorem hsub_tr_ch_6 : check cfg (fillT HS_tr_ch_6 stub_tr_ch_6) hx_tr_ch_6 hy_tr_ch_6 = true :=
  check_fill hS_tr_ch_6 stub_tr_ch_6 hx_tr_ch_6 hy_tr_ch_6 hcut_tr_ch_6

set_option maxHeartbeats 0 in

theorem hS_tr_ch : ∀ p ∈ HS_tr_ch, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0
    (hS_cons hsub_tr_ch_1
    (hS_cons hsub_tr_ch_2
    (hS_cons hsub_tr_ch_3
    (hS_cons hsub_tr_ch_4
    (hS_cons hsub_tr_ch_5
    (hS_cons hsub_tr_ch_6
    (fun _ h => nomatch h)))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

theorem c03 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2250.sys (D4Packing.CasePairs.T2f.S2250.tab.fd.G3 D4Packing.CasePairs.T2f.S2250.sys) (mdK D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.kap) Tab.t000)
  ![none, none, some false] {1, 2} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2250.kap D4Packing.CasePairs.T2f.S2250.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2250.T000_c03
