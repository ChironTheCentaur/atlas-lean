/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut

/-!
# Cells with free marks and cosines, and a free sign condition

On the chart with every side at its cap, sweeping the three marks gives a polynomial of degree 28 in
each of them, which is too large for a kernel check. In the sums `s e = u i + u j` of the marks of a
side the caps are affine in one variable each, so the degree drops to 15. The cells of `FExCut` do not
allow this, because the condition that a mark is `≥ 0` is no longer a face of the unit cube.

`row_le_of_piecesUX` is the per-cell fact of the engine for marks `U` and cosines `X` that are any
polynomials on the cube, where the tree may use one inequality `0 ≤ G` with `G` any polynomial (the
engine itself never asks that its second net be a Gram determinant).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.FExSide

open PackedBernstein PackedBernstein.Hom D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FastFExPieces
open D4Packing.CasePairs.T2a.FExBridge D4Packing.CasePairs.T2a.FExCut

/-- Decidable check that `Terms.ev G z = E * g` for the polynomial `g`, with `0 < E`. -/
def termsOK (g : QE) (E : ℕ) (G : List Term) : Bool :=
  decide (0 < E) && p3Zero (p3add (p3OfTerms G) (p3smul (-(E : ℚ)) (p3OfQE g)))

theorem nonneg_of_termsOK (g : QE) (E : ℕ) (G : List Term) (hOK : termsOK g E G = true)
    (z : Fin 3 → ℝ) (hg : 0 ≤ g.ev z) : 0 ≤ Terms.ev G z := by
  simp only [termsOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  have hz := p3ev_zero z _ hOK.2
  rw [p3ev_add, p3ev_ofTerms, p3ev_smul, p3ev_ofQE] at hz
  have hE : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hOK.1
  have hmul : 0 ≤ (E : ℝ) * g.ev z := mul_nonneg hE.le hg
  push_cast at hz
  linarith

/-- The weight `1 − U a / ū`. -/
def omU {c : ℕ} (ubar : Fin c → ℚ) (t : Fin c × Fin c × Fin c) (U : Fin 3 → QE) (a : Fin 3) : QE :=
  .add (.q 1) (.mul (.q (-(1 / ubar (![t.1, t.2.1, t.2.2] a)))) (U a))

/-- The fast pieces of `L − rowT` at the marks `U` and the cosines `X`. -/
def piecesS {c : ℕ} (P : List ℕ) (FT : FastTab c) (ubar : Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (U X : Fin 3 → QE) : List FEx :=
  piecesUX P FT t L (fun _ => none) (fun a => qeFEx P (U a)) (fun e => qeFEx P (X e))
    (fun a => qeFEx P (omU ubar t U a))

/-- Every constant of `U`, `X` and the weights encodes along `P`. -/
def sideOK {c : ℕ} (P : List ℕ) (ubar : Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (U X : Fin 3 → QE) : Bool :=
  (List.finRange 3).all fun a =>
    qeOKF P (U a) && qeOKF P (omU ubar t U a) && qeOKF P (X a)

theorem ev_sum_piecesS {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ) (U X : Fin 3 → QE)
    (hOK : chartFExOK P FT t L (fun _ => none) ∅ = true) (hs : sideOK P ubar t U X = true)
    (z : Fin 3 → ℝ) :
    ((piecesS P FT ubar t L U X).map fun e => (e.toEx P i2).ev P z).sum =
      (L : ℝ) - rowT S T.fd T.md t ((X 0).ev z) ((X 1).ev z) ((X 2).ev z)
        ((U 0).ev z) ((U 1).ev z) ((U 2).ev z) := by
  simp only [sideOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at hs
  have h := ev_piecesUX P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L (fun _ => none) ∅ hOK z
    (fun a => qeFEx P (U a)) (fun e => qeFEx P (X e)) (fun a => qeFEx P (omU ubar t U a)) U X
    (fun a => ev_qeFEx P i2 z _ (hs a).1.1) (fun e => ev_qeFEx P i2 z _ (hs e).2)
    (fun a ha => by simp at ha) (fun a ha => by simp at ha)
    (fun a _ => by rw [ev_qeFEx P i2 z _ (hs a).1.2]; simp only [omU, QE.ev]; push_cast; ring)
  rwa [ev_sumFEx] at h

/-- **The per-cell fact at free marks and cosines.** On the unit cube, wherever `g ≥ 0`, the row at
the marks `U` and the cosines `X` is at most `L`. -/
theorem row_le_of_piecesUX {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ) (U X : Fin 3 → QE) (g : QE)
    (hOK : chartFExOK P FT t L (fun _ => none) ∅ = true) (hs : sideOK P ubar t U X = true)
    (ms : List ℕ) (hg3 : (piecesS P FT ubar t L U X).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = splitAll ms (piecesS P FT ubar t L U X))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : termsOK g E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) → 0 ≤ g.ev z →
      rowT S T.fd T.md t ((X 0).ev z) ((X 1).ev z) ((X 2).ev z)
        ((U 0).ev z) ((U 1).ev z) ((U 2).ev z) ≤ (L : ℝ) := by
  intro z hz hg
  have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk z hz
    (nonneg_of_termsOK g E_G G hGOK z hg)
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (piecesS P FT ubar t L U X)).map fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_piecesS hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L U X hOK hs z] at hpos
  linarith

/-- `row_le_of_piecesUX` with the elevation in two levels (as `cellOK_of_cutPieces_groups`). -/
theorem row_le_of_piecesUX_groups {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ) (U X : Fin 3 → QE) (g : QE)
    (hOK : chartFExOK P FT t L (fun _ => none) ∅ = true) (hs : sideOK P ubar t U X = true)
    (ms : List ℕ) (hg3 : (piecesS P FT ubar t L U X).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = splitAll ms (piecesS P FT ubar t L U X))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (gs : List (ℕ × ℕ × List (Cfg × ℕ)))
    (hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2))
    (hgel : ∀ g ∈ gs, elevSumOK cfg extra g.1 g.2.1 g.2.2 = true)
    (hgx : ∀ g ∈ gs, okBFast cfg g.2.1 = true)
    (helev : elevSumOK cfg 0 We x (gs.map fun g => (cfg, g.2.1)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : termsOK g E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) → 0 ≤ g.ev z →
      rowT S T.fd T.md t ((X 0).ev z) ((X 1).ev z) ((X 2).ev z)
        ((U 0).ev z) ((U 1).ev z) ((U 2).ev z) ≤ (L : ℝ) := by
  intro z hz hg
  have hpos := sound_FEx_elev_groups hc hP ps hp hqB gs hgs hgel hgx helev hx hy hG hbG tr hchk
    z hz (nonneg_of_termsOK g E_G G hGOK z hg)
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (piecesS P FT ubar t L U X)).map fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_piecesS hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L U X hOK hs z] at hpos
  linarith

end D4Packing.CasePairs.T2a.FExSide
