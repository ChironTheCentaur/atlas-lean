/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExBridge
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleCut

/-!
# Cut-domain triple cells through the `FastFEx` engine

`Ordinary/TripleCut.lean` reduces the bound of a triple row on its cut domain
(`a + b + d ≤ 1`, `Charts.TripleBound`) to one fact per cell of a table of charts:
`0 ≤ ∑ rowPiecesC` at the cell's point wherever the Gram determinant of the cell's cosines is
`≥ 0`. Here that fact is certified by the native-degree piece binding of `FastFExPieces`
(`bindFExScaled`, `elevSumOK`) and the packed Bernstein tree, exactly as `chartOK_of_FEx_pieces`
does for box charts:

* `qeFEx`: a `QE` expression compiled to `FEx`, with `ev_qeFEx` (same value when every rational
  constant encodes exactly along `P`, `qeOKF`).
* `gramTermsOKC`, `gram_nonneg_of_OKC`: the Gram determinant of the cell's cosines as engine
  terms.
* `cellOK_of_FEx_pieces`: the per-cell fact from kernel-checked certificate data.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.FExCut

open PackedBernstein PackedBernstein.Hom D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FastFExPieces
open D4Packing.CasePairs.T2a.FExBridge

-- Decidable equality of `FEx` terms, so that a cell module can check its piece list against
-- `splitAll` in the kernel (`decide +kernel`) instead of by elaborator `rfl`.
deriving instance DecidableEq for FEx

/-! ## Splitting a tree check -/

/-- A tree check at a node from the checks of its two subtrees on the halved data, so that a
large tree can be checked as several kernel-sized pieces. -/
theorem check_node_of {c : Cfg} {a : ℕ} {l r : Tree} {x y : ℕ}
    (hl : check c l (halve c a 0 false x) (halve c a 0 true y) = true)
    (hr : check c r (halve c a 1 false x) (halve c a 1 true y) = true) :
    check c (.node a l r) x y = true := by
  simp only [check, hl, hr, Bool.and_self]

/-! ## `QE` as `FEx` -/

/-- A `QE` expression as an `FEx` (rational constants through `qFEx`). -/
def qeFEx (P : List ℕ) : QE → FEx
  | .q r => qFEx P r
  | .v i => .v i
  | .add a b => .add (qeFEx P a) (qeFEx P b)
  | .mul a b => .mul (qeFEx P a) (qeFEx P b)

/-- Every rational constant of the expression encodes exactly along `P`. -/
def qeOKF (P : List ℕ) : QE → Bool
  | .q r => qokF P r
  | .v _ => true
  | .add a b => qeOKF P a && qeOKF P b
  | .mul a b => qeOKF P a && qeOKF P b

theorem ev_qeFEx (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) :
    ∀ e : QE, qeOKF P e = true → ((qeFEx P e).toEx P i2).ev P z = e.ev z
  | .q r, h => by
    simp only [qeOKF] at h
    simp only [qeFEx, QE.ev, ev_qFEx_i2 P i2 z r h]
  | .v i, _ => by
    simp only [qeFEx, FEx.toEx, QE.ev]
    exact QE.ev_v P z i
  | .add a b, h => by
    simp only [qeOKF, Bool.and_eq_true] at h
    simp only [qeFEx, FEx.toEx, Ex.ev, QE.ev, ev_qeFEx P i2 z a h.1, ev_qeFEx P i2 z b h.2]
  | .mul a b, h => by
    simp only [qeOKF, Bool.and_eq_true] at h
    simp only [qeFEx, FEx.toEx, Ex.ev, QE.ev, ev_qeFEx P i2 z a h.1, ev_qeFEx P i2 z b h.2]

theorem ev_map_qeFEx (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (l : List QE)
    (h : l.all (qeOKF P) = true) :
    (l.map fun e => ((qeFEx P e).toEx P i2).ev P z) = l.map (QE.ev z) := by
  rw [List.all_eq_true] at h
  exact List.map_congr_left fun e he => ev_qeFEx P i2 z e (h e he)

/-! ## The Gram determinant of a cell -/

/-- The Gram determinant `1 + 2 x0 x1 x2 − x0² − x1² − x2²` of the cell's cosines. -/
def gramQEC (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (cl : Cell) : QE :=
  let x0 := chartXC b w J cl 0
  let x1 := chartXC b w J cl 1
  let x2 := chartXC b w J cl 2
  .add (.add (.q 1) (.mul (.q 2) (.mul x0 (.mul x1 x2))))
    (.mul (.q (-1)) (.add (.mul x0 x0) (.add (.mul x1 x1) (.mul x2 x2))))

/-- Decidable check that `Terms.ev G z = E_G * gram` of the cell's cosines, with `0 < E_G`. -/
def gramTermsOKC (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (cl : Cell)
    (E_G : ℕ) (G : List Term) : Bool :=
  decide (0 < E_G) &&
    p3Zero (p3add (p3OfTerms G) (p3smul (-(E_G : ℚ)) (p3OfQE (gramQEC b w J cl))))

theorem gram_nonneg_of_OKC (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (E_G : ℕ) (G : List Term) (hOK : gramTermsOKC b w J cl E_G G = true)
    (z : Fin 3 → ℝ) (hg : 0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z)) :
    0 ≤ Terms.ev G z := by
  simp only [gramTermsOKC, Bool.and_eq_true, decide_eq_true_eq] at hOK
  have hz := p3ev_zero z _ hOK.2
  rw [p3ev_add, p3ev_ofTerms, p3ev_smul, p3ev_ofQE] at hz
  have hge : (gramQEC b w J cl).ev z = Charts.gram (fun e => (chartXC b w J cl e).ev z) := by
    simp [gramQEC, Charts.gram, QE.ev]; ring
  rw [hge] at hz
  have hE : (0 : ℝ) < (E_G : ℝ) := by exact_mod_cast hOK.1
  have hmul : 0 ≤ (E_G : ℝ) * Charts.gram (fun e => (chartXC b w J cl e).ev z) :=
    mul_nonneg hE.le hg
  push_cast at hz
  linarith

/-! ## The per-cell fact -/

/-- **One cell of a cut chart through the `FastFEx` engine.** The pieces of `L − rowT` on the
cell (`rowPiecesC`), compiled to `FEx`, each bound at its own degree grid (`bindFExScaled`),
elevated and summed into the root `x` (`elevSumOK`), the Gram terms bound into `y`, and the
engine's tree accepted: then on the unit cube, wherever the Gram determinant of the cell's
cosines is `≥ 0`, the pieces sum to `≥ 0` — the hypothesis `H` of `tripleBound_rowT_cut`. -/
theorem cellOK_of_FEx_pieces {c : ℕ} (T : FileTab c) (ubar : Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (J : Finset (Fin 4)) (cl : Cell)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) (i2 : ℕ)
    (hOK : (rowPiecesC T ubar t L b w J cl).all (qeOKF P) = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = (rowPiecesC T ubar t L b w J cl).map (qeFEx P))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : gramTermsOKC b w J cl E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        0 ≤ ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk z hz hGz
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      ((rowPiecesC T ubar t L b w J cl).map (qeFEx P)).map fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, List.map_map] at hpos
  have h2 := ev_map_qeFEx P i2 z (rowPiecesC T ubar t L b w J cl) hOK
  simp only [Function.comp_def] at hpos
  rw [h2] at hpos
  exact hpos

/-! ## The per-cell fact through the fast pieces (`piecesUX`) -/

/-- The mark `a` of a point of the cell. -/
def cutU (cl : Cell) (a : Fin 3) : QE := ![cl.u0, cl.u1, cl.u2] a

/-- The weight `1 − u_a/ū` at the mark `a` of the cell. -/
def cutOM {c : ℕ} (ubar : Fin c → ℚ) (t : Fin c × Fin c × Fin c) (cl : Cell) (a : Fin 3) : QE :=
  .add (.q 1) (.mul (.q (-(1 / ubar (![t.1, t.2.1, t.2.2] a)))) (cutU cl a))

/-- The fast pieces of `L − rowT` on a cell of the cut chart `(F, J)`. -/
def cutPieces {c : ℕ} (P : List ℕ) (FT : FastTab c) (ubar : Fin c → ℚ)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ)
    (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (cl : Cell) : List FEx :=
  piecesUX P FT t L F (fun a => qeFEx P (cutU cl a)) (fun e => qeFEx P (chartXC b w J cl e))
    (fun a => qeFEx P (cutOM ubar t cl a))

/-- Decidable side conditions of a cell: constants encode along `P`, and the marks fixed by `F`
are `0` / `ū` as polynomials. -/
def cutOK {c : ℕ} (P : List ℕ) (ubar : Fin c → ℚ) (t : Fin c × Fin c × Fin c)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) : Bool :=
  (List.finRange 3).all fun a =>
    qeOKF P (cutU cl a) && qeOKF P (cutOM ubar t cl a) && qeOKF P (chartXC b w J cl a) &&
      (if F a = some false then p3Zero (p3OfQE (cutU cl a)) else true) &&
      (if F a = some true then
        p3Zero (p3OfQE (.add (cutU cl a) (.q (-(ubar (![t.1, t.2.1, t.2.2] a)))))) else true)

theorem ev_sum_cutPieces {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hcut : cutOK P ubar t F b w J cl = true)
    (z : Fin 3 → ℝ) :
    ((cutPieces P FT ubar t L F b w J cl).map fun e => (e.toEx P i2).ev P z).sum =
      ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  simp only [cutOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at hcut
  have hevU : ∀ a, ((qeFEx P (cutU cl a)).toEx P i2).ev P z = (cutU cl a).ev z := fun a =>
    ev_qeFEx P i2 z _ (hcut a).1.1.1.1
  have hevO : ∀ a, ((qeFEx P (cutOM ubar t cl a)).toEx P i2).ev P z =
      (cutOM ubar t cl a).ev z := fun a => ev_qeFEx P i2 z _ (hcut a).1.1.1.2
  have hevX : ∀ e, ((qeFEx P (chartXC b w J cl e)).toEx P i2).ev P z =
      (chartXC b w J cl e).ev z := fun e => ev_qeFEx P i2 z _ (hcut e).1.1.2
  have hZ : ∀ a, F a = some false → (cutU cl a).ev z = 0 := fun a ha => by
    have h := (hcut a).1.2
    simp only [ha, ↓reduceIte] at h
    rw [← p3ev_ofQE z]; exact p3ev_zero z _ h
  have hT : ∀ a, F a = some true →
      (cutU cl a).ev z = (ubar (![t.1, t.2.1, t.2.2] a) : ℝ) := fun a ha => by
    have h := (hcut a).2
    simp only [ha, ↓reduceIte] at h
    have := p3ev_zero z _ h
    rw [p3ev_ofQE] at this
    simp only [QE.ev] at this
    push_cast at this
    linarith
  have hOM : ∀ a, F a = none → ((qeFEx P (cutOM ubar t cl a)).toEx P i2).ev P z =
      1 - (cutU cl a).ev z / (ubar (![t.1, t.2.1, t.2.2] a) : ℝ) := fun a _ => by
    rw [hevO]; simp only [cutOM, QE.ev]; push_cast; ring
  have h := ev_piecesUX P i2 hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F ∅ hOK z
    (fun a => qeFEx P (cutU cl a)) (fun e => qeFEx P (chartXC b w J cl e))
    (fun a => qeFEx P (cutOM ubar t cl a)) (cutU cl) (chartXC b w J cl) hevU hevX hZ hT hOM
  rw [ev_sumFEx] at h
  unfold cutPieces
  rw [h, rowPiecesC, sum_pieces T ubar S z hh hn]
  rfl

/-- **One cell of a cut chart through the fast pieces.** As `cellOK_of_FEx_pieces`, with the
pieces `cutPieces` (the `g3`/`qpoly` pieces of `FExBridge` at the cell's marks and cosines). -/
theorem cellOK_of_cutPieces {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hcut : cutOK P ubar t F b w J cl = true)
    (ms : List ℕ) (hg3 : (cutPieces P FT ubar t L F b w J cl).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = splitAll ms (cutPieces P FT ubar t L F b w J cl))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : gramTermsOKC b w J cl E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        0 ≤ ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk z hz hGz
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (cutPieces P FT ubar t L F b w J cl)).map fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3, ev_sum_cutPieces hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut z]
    at hpos
  exact hpos

/-- `cellOK_of_cutPieces` with the elevation in two levels (`sound_FEx_elev_groups`): the pieces
are summed into group nets `gs` first, each group a separate kernel check. -/
theorem cellOK_of_cutPieces_groups {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hcut : cutOK P ubar t F b w J cl = true)
    (ms : List ℕ) (hg3 : (cutPieces P FT ubar t L F b w J cl).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = splitAll ms (cutPieces P FT ubar t L F b w J cl))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (gs : List (ℕ × ℕ × List (Cfg × ℕ)))
    (hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2))
    (hgel : ∀ g ∈ gs, elevSumOK cfg extra g.1 g.2.1 g.2.2 = true)
    (hgx : ∀ g ∈ gs, okBFast cfg g.2.1 = true)
    (helev : elevSumOK cfg 0 We x (gs.map fun g => (cfg, g.2.1)) = true)
    (hx : okBFast cfg x = true) (hy : okBFast cfg y = true)
    {E_G : ℕ} {G : List Term} (hGOK : gramTermsOKC b w J cl E_G G = true)
    (hG : Terms.fits cfg G = true) (hbG : bindUpFast cfg y kg FG (Terms.conv cfg G) = true)
    (tr : Tree) (hchk : check cfg tr x y = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        0 ≤ ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_groups hc hP ps hp hqB gs hgs hgel hgx helev hx hy hG hbG tr hchk
    z hz hGz
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (cutPieces P FT ubar t L F b w J cl)).map fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3, ev_sum_cutPieces hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut z]
    at hpos
  exact hpos

end D4Packing.CasePairs.T2a.FExCut
