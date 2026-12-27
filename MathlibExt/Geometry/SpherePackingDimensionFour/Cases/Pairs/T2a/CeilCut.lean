/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.CeilChart
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFExPieces

/-!
# Cut-domain triple cells under cosine ceilings

`FExCut` closes the cells of a triple row on its cut domain (`a + b + d ≤ 1`) where every cosine is
under its linear cap. Some certificate files (the ladder files with `upper_cos`) bound the row only
where every cosine is also at most a ceiling `κ_rs`; `CeilChart` has that form for box charts. This
file is the same for cut cells.

* `TripleBoundK`: `Charts.TripleBound` with the hypotheses `X ≤ κ₀₁`, `Y ≤ κ₀₂`, `Z ≤ κ₁₂`;
  `tripleBoundK_rowT_cut`: it holds for a triple row of a file once every cell of a table of cut
  charts holds under the ceilings (the mirror of `TripleCut.tripleBound_rowT_cut`).
* `conQEC`, `conOKC`: a constraint net of a cell (the Gram determinant of the cell's cosines, or
  `κ_e − cos_e`), checked against the cell's own cosines.
* `cellOKK_of_cutPieces`, `cellOKK_of_cutPieces_groups`: the per-cell fact under the ceilings from
  kernel-checked data, with a `CeilChart.CTree` and any list of constraint nets.
* `checkC_node_of`: a tree check from those of its two subtrees, to split it over modules.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a.CeilCut

open Finset MvPolynomial PackedBernstein PackedBernstein.Hom
open D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2a.FExCut D4Packing.CasePairs.T2a.CeilChart
open scoped Classical

/-! ## The statement -/

/-- `Charts.TripleBound` with a ceiling on each cosine: the row is at most `L` on its cut domain
wherever `X ≤ κ₀₁`, `Y ≤ κ₀₂` and `Z ≤ κ₁₂`. -/
def TripleBoundK (h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ X Y Z a b d, 0 ≤ a → a ≤ h0 → 0 ≤ b → b ≤ h1 → 0 ≤ d → d ≤ h2 → a + b + d ≤ 1 →
    -1 ≤ X → X ≤ b01 + w01 * a + w10 * b → -1 ≤ Y → Y ≤ b02 + w02 * a + w20 * d →
    -1 ≤ Z → Z ≤ b12 + w12 * b + w21 * d → 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2 →
    X ≤ κ01 → Y ≤ κ02 → Z ≤ κ12 → R X Y Z a b d ≤ L

/-- Without ceilings the bound is stronger. -/
theorem TripleBoundK.of_tripleBound
    {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (H : Charts.TripleBound h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R) :
    TripleBoundK h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 κ01 κ02 κ12 L R :=
  fun X Y Z a b d a0 a1 b0 b1 d0 d1 hs X0 X1 Y0 Y1 Z0 Z1 hg _ _ _ =>
    H X Y Z a b d a0 a1 b0 b1 d0 d1 hs X0 X1 Y0 Y1 Z0 Z1 hg

/-- **The bound of a triple row of the file on its cut domain under the ceilings `κ`**, from the
sums of its pieces on the cells of a table of cut charts. A cell may use that its cosines are under
the ceilings; a cell proved without them (`FExCut.cellOK_of_cutPieces`) fits as it is, by dropping
that hypothesis. -/
theorem tripleBoundK_rowT_cut {c : ℕ} (T : FileTab c) (ubar : Fin c → ℚ) {ι : Type} [Fintype ι]
    (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (κ : Fin 3 → ℚ)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell))
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : ∀ q ∈ tab, ∀ cl ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 cl e).ev z) →
        (∀ e, (chartXC b w q.2.1 cl e).ev z ≤ (κ e : ℝ)) →
          0 ≤ ((rowPiecesC T ubar t L b w q.2.1 cl).map (QE.ev z)).sum) :
    TripleBoundK (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2)
      (w 2 1) (w 2 2) (κ 0) (κ 1) (κ 2) L (rowT S T.fd T.md t) := by
  obtain ⟨A, B0, B1, B2, hR⟩ := rowT_affT T S t
  -- the folded row `ceilR` is affine in the marks, so the cut charts apply to it
  let K : ℝ → ℝ → ℝ → Prop := fun X Y Z => X ≤ κ 0 ∧ Y ≤ κ 1 ∧ Z ≤ κ 2
  have key : Charts.TripleBound (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0)
      (w 1 2) (w 2 1) (w 2 2) L (ceilR (κ 0) (κ 1) (κ 2) L (rowT S T.fd T.md t)) := by
    refine Charts.tripleBound_of_cut (fun X Y Z => if K X Y Z then A X Y Z else L)
      (fun X Y Z => if K X Y Z then B0 X Y Z else 0) (fun X Y Z => if K X Y Z then B1 X Y Z else 0)
      (fun X Y Z => if K X Y Z then B2 X Y Z else 0) (fun X Y Z a b d => ?_) ?_
    · by_cases hK : K X Y Z
      · simp only [ceilR, if_pos hK, hR, if_pos (show X ≤ κ 0 ∧ Y ≤ κ 1 ∧ Z ≤ κ 2 from hK)]
      · simp only [ceilR, if_neg hK, if_neg (show ¬(X ≤ κ 0 ∧ Y ≤ κ 1 ∧ Z ≤ κ 2) from hK)]
        ring
    · refine tripleChartsCut_of hA b w L _ tab hcomp hcov hfit fun q hq cl hc z hz hg => ?_
      unfold ceilR
      split_ifs with hκ
      · have := H q hq cl hc z hz hg fun e => by
          fin_cases e
          · exact hκ.1
          · exact hκ.2.1
          · exact hκ.2.2
        rw [rowPiecesC, sum_pieces T ubar S z hh hn] at this
        linarith
      · exact le_rfl
  intro X Y Z a b' d a0 a1 b0 b1 d0 d1 hs X0 X1 Y0 Y1 Z0 Z1 hg hX hY hZ
  have := key X Y Z a b' d a0 a1 b0 b1 d0 d1 hs X0 X1 Y0 Y1 Z0 Z1 hg
  rwa [ceilR, if_pos ⟨hX, hY, hZ⟩] at this

/-! ## Splitting a tree check -/

/-- A `checkC` at a node from the checks of its two subtrees on the halved data, so that a large
tree can be checked as several kernel-sized pieces. -/
theorem checkC_node_of {c : Cfg} {HS : List (Tree × ℕ × ℕ)} {a : ℕ} {l r : CTree} {x : ℕ}
    {ys : List ℕ}
    (hl : checkC c HS l (halve c a 0 false x) (ys.map (halve c a 0 true)) = true)
    (hr : checkC c HS r (halve c a 1 false x) (ys.map (halve c a 1 true)) = true) :
    checkC c HS (.node a l r) x ys = true := by
  simp only [checkC, hl, hr, Bool.and_self]

/-! ## The constraints of a cell -/

/-- The constraint as an expression on the cell: the Gram determinant of its cosines, or
`κ_e − cos_e`. -/
def conQEC (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (κ : Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) : Option (Fin 3) → QE
  | none => gramQEC b w J cl
  | some e => .add (.q (κ e)) (.mul (.q (-1)) (chartXC b w J cl e))

/-- The check of a constraint of a cell: the terms are the expression times `E > 0`, and the net
lies above their root tensor. -/
def conOKC (cfg : Cfg) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (κ : Fin 3 → ℚ)
    (J : Finset (Fin 4)) (cl : Cell) (q : Con) : Bool :=
  decide (0 < q.E) &&
    p3Zero (p3add (p3OfTerms q.G) (p3smul (-(q.E : ℚ)) (p3OfQE (conQEC b w κ J cl q.kind)))) &&
    Terms.fits cfg q.G && okBFast cfg q.y && bindUpFast cfg q.y q.kg q.FG (Terms.conv cfg q.G)

section Con

variable {cfg : Cfg} {b : Fin 3 → ℚ} {w : Fin 3 → Fin 3 → ℚ} {κ : Fin 3 → ℚ}
  {J : Finset (Fin 4)} {cl : Cell} {q : Con}

theorem upNet_of_conOKC (hc : cfg.Good) (h : conOKC cfg b w κ J cl q = true) :
    UpNet cfg q.y (q.net cfg) := by
  simp only [conOKC, Bool.and_eq_true] at h
  exact ⟨Cfg.okB_spec (okB_of_Fast h.1.2), bindUp_spec hc (bindUp_of_Fast h.2)⟩

theorem nonneg_of_conOKC (hc : cfg.Good) (h : conOKC cfg b w κ J cl q = true) (z : Fin 3 → ℝ)
    (hg : 0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z))
    (hκ : ∀ e, (chartXC b w J cl e).ev z ≤ (κ e : ℝ)) :
    0 ≤ eval z (bernsteinExpansion cfg.deg (q.net cfg)) := by
  simp only [conOKC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hE, h0⟩, hfit⟩, -⟩, -⟩ := h
  have hz := p3ev_zero z _ h0
  rw [p3ev_add, p3ev_ofTerms, p3ev_smul, p3ev_ofQE] at hz
  have hq : 0 ≤ (conQEC b w κ J cl q.kind).ev z := by
    rcases q.kind with _ | e
    · have hge : (gramQEC b w J cl).ev z =
          Charts.gram (fun e => (chartXC b w J cl e).ev z) := by
        simp [gramQEC, Charts.gram, QE.ev]; ring
      simpa only [conQEC, hge] using hg
    · have := hκ e
      simp only [conQEC, QE.ev]
      push_cast; linarith
  have hE' : (0 : ℝ) < q.E := by exact_mod_cast hE
  have hT : 0 ≤ Terms.ev q.G z := by
    have := mul_nonneg hE'.le hq
    push_cast at hz; linarith
  have hF : 0 < ∏ i, ((cfg.deg i).factorial : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hdiv : eval z (bernsteinExpansion cfg.deg (q.net cfg)) =
      (∏ i, ((cfg.deg i).factorial : ℝ)) * Terms.ev q.G z / 2 ^ q.kg := by
    rw [← Terms.eval_bernsteinExpansion_rt hc hfit z, eval_bernsteinExpansion_eq,
      eval_bernsteinExpansion_eq, sum_div]
    exact sum_congr rfl fun k _ => by simp only [Con.net]; ring
  rw [hdiv]
  exact div_nonneg (mul_nonneg hF.le hT) (by positivity)

/-- The row's net is `≥ 0` at the points of the cell where the Gram determinant is and the cosines
are under the ceilings. -/
theorem netC_nonneg (hc : cfg.Good) (cons : List Con)
    (hcons : ∀ q ∈ cons, conOKC cfg b w κ J cl q = true) {HS : List (Tree × ℕ × ℕ)}
    (hS : ∀ p ∈ HS, check cfg p.1 p.2.1 p.2.2 = true) {x : ℕ} (hx : okBFast cfg x = true)
    (tr : CTree) (hchk : checkC cfg HS tr x (cons.map Con.y) = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hg : 0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z))
    (hκ : ∀ e, (chartXC b w J cl e).ev z ≤ (κ e : ℝ)) :
    0 ≤ eval z (bernsteinExpansion cfg.deg fun k => (cfg.decode x k : ℝ)) := by
  refine checkC_sound hc hS tr x _ _ (cons.map (Con.net cfg)) (Cfg.okB_spec (okB_of_Fast hx))
    (fun _ _ => le_rfl) ?_ hchk z hz ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun q hq => upNet_of_conOKC hc (hcons q hq)
  · intro cg hcg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hcg
    exact nonneg_of_conOKC hc (hcons q hq) z hg hκ

end Con

/-! ## The pieces above the root net -/

/-- The pieces' scaled values bound their nets, summed. -/
private theorem sum_nets_le {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 shL shR : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 shL shR q.2.2.2.2 = true)
    (hs : ∀ r ∈ ps, 0 < r.2.1.n0 ∧ 0 < r.2.1.n1 ∧ 0 < r.2.1.n2)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) :
    (ps.map fun q =>
      eval z (bernsteinExpansion q.2.1.deg fun k => (q.2.1.decode q.2.2.2.2 k : ℝ))).sum ≤
      ((2 ^ shL : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) *
        (ps.map fun q => (q.1.toEx P i2).ev P z).sum := by
  induction ps with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (bindFExScaled_eval (hs r (by simp)) hP (hp r (by simp)) z hz)
      (ih (fun q hq => hp q (by simp [hq])) fun q hq => hs q (by simp [hq]))

/-- The shapes of the nets that `elevSumOK` elevates are positive. -/
private theorem shapes_of_elev {c : Cfg} {extra We x : ℕ} {qs : List (Cfg × ℕ)}
    (h : elevSumOK c extra We x qs = true) :
    ∀ q ∈ qs, 0 < q.1.n0 ∧ 0 < q.1.n1 ∧ 0 < q.1.n2 := by
  intro q hq
  simp only [elevSumOK, bindNat_eq, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Nat.ble_eq] at h
  have hs := h.1.1.2 q hq
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.2, hs.1.2⟩

/-! ## The per-cell fact under the ceilings -/

section Cell

variable {c : ℕ} {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
  (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
  (FT : FastTab c) (T : FileTab c) (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ)
  (S : System (Fin c) ι)
  (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
  (hmatch : FT.matches T ubar bQ wQ = true)
  (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
  (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (κ : Fin 3 → ℚ)
  (J : Finset (Fin 4)) (cl : Cell)
  (hOK : chartFExOK P FT t L F ∅ = true) (hcut : cutOK P ubar t F b w J cl = true)
  (ms : List ℕ) (hg3 : (cutPieces P FT ubar t L F b w J cl).all g3ok = true)
  {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x : ℕ}
  (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
  (hps : ps.map Prod.fst = splitAll ms (cutPieces P FT ubar t L F b w J cl))
  (hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
  (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)

include hi2 hilen hh hn hmatch ht hOK hcut hg3 hps in
/-- The bound pieces sum to the row's pieces on the cell. -/
theorem sum_ps_eq (z : Fin 3 → ℝ) :
    (ps.map fun q => (q.1.toEx P i2).ev P z).sum =
      ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (cutPieces P FT ubar t L F b w J cl)).map fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_cutPieces hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut z]

include hP hi2 hilen hh hn hmatch ht hOK hcut hg3 hc hps hp hqB in
/-- **One cell of a cut chart under the ceilings.** As `FExCut.cellOK_of_cutPieces`, with the
constraint nets `cons` (the Gram determinant and the ceilings `κ_e − cos_e`) in place of the Gram
net, and a `CTree` whose leaves each use one of them. -/
theorem cellOKK_of_cutPieces
    (helev : elevSumOK cfg extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast cfg x = true) (cons : List Con)
    (hcons : ∀ q ∈ cons, conOKC cfg b w κ J cl q = true) {HS : List (Tree × ℕ × ℕ)}
    (hS : ∀ p ∈ HS, check cfg p.1 p.2.1 p.2.2 = true)
    (tr : CTree) (hchk : checkC cfg HS tr x (cons.map Con.y) = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        (∀ e, (chartXC b w J cl e).ev z ≤ (κ e : ℝ)) →
          0 ≤ ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  intro z hz hg hκ
  have htree := netC_nonneg hc cons hcons hS hx tr hchk z hz hg hκ
  have hqok : ∀ q ∈ ps.map fun r => (r.2.1, r.2.2.2.2), q.1.Ok q.2 := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact Cfg.okB_spec (okB_of_Fast (hqB r hr))
  have hup := elevSumOK_eval ⟨hc.1, hc.2.1, hc.2.2.1⟩ hqok helev z hz
  rw [List.map_map] at hup
  have hb := sum_nets_le hP ps hp (fun r hr =>
    shapes_of_elev helev (r.2.1, r.2.2.2.2) (List.mem_map.2 ⟨r, hr, rfl⟩)) z hz
  rw [← sum_ps_eq hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut ms hg3 ps
    hps z]
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) htree).trans (hup.trans hb))
    (by positivity)

include hP hi2 hilen hh hn hmatch ht hOK hcut hg3 hc hps hp hqB in
/-- `cellOKK_of_cutPieces` with the elevation in two levels, as
`FExCut.cellOK_of_cutPieces_groups`. -/
theorem cellOKK_of_cutPieces_groups
    (gs : List (ℕ × ℕ × List (Cfg × ℕ)))
    (hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2))
    (hgel : ∀ g ∈ gs, elevSumOK cfg extra g.1 g.2.1 g.2.2 = true)
    (hgx : ∀ g ∈ gs, okBFast cfg g.2.1 = true)
    (helev : elevSumOK cfg 0 We x (gs.map fun g => (cfg, g.2.1)) = true)
    (hx : okBFast cfg x = true) (cons : List Con)
    (hcons : ∀ q ∈ cons, conOKC cfg b w κ J cl q = true) {HS : List (Tree × ℕ × ℕ)}
    (hS : ∀ p ∈ HS, check cfg p.1 p.2.1 p.2.2 = true)
    (tr : CTree) (hchk : checkC cfg HS tr x (cons.map Con.y) = true) :
    ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w J cl e).ev z) →
        (∀ e, (chartXC b w J cl e).ev z ≤ (κ e : ℝ)) →
          0 ≤ ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum := by
  intro z hz hg hκ
  have htree := netC_nonneg hc cons hcons hS hx tr hchk z hz hg hκ
  have hback : ∀ g ∈ gs, ∀ q ∈ g.2.2, ∃ r ∈ ps, (r.2.1, r.2.2.2.2) = q := by
    intro g hg' q hq
    have : q ∈ ps.map fun r => (r.2.1, r.2.2.2.2) := by
      rw [← hgs]; exact List.mem_flatten.2 ⟨g.2.2, List.mem_map.2 ⟨g, hg', rfl⟩, hq⟩
    simpa only [List.mem_map] using this
  have hqok : ∀ g ∈ gs, ∀ q ∈ g.2.2, q.1.Ok q.2 := by
    intro g hg' q hq
    obtain ⟨r, hr, rfl⟩ := hback g hg' q hq
    exact Cfg.okB_spec (okB_of_Fast (hqB r hr))
  have hup := elevSumOK_groups_eval ⟨hc.1, hc.2.1, hc.2.2.1⟩ gs hqok hgel hgx helev z hz
  rw [hgs, List.map_map] at hup
  have hb := sum_nets_le hP ps hp (fun r hr => by
    have : (r.2.1, r.2.2.2.2) ∈ (gs.map fun g => g.2.2).flatten := by
      rw [hgs]; exact List.mem_map.2 ⟨r, hr, rfl⟩
    simp only [List.mem_flatten, List.mem_map] at this
    obtain ⟨l, ⟨g, hg', rfl⟩, hl⟩ := this
    exact shapes_of_elev (hgel g hg') _ hl) z hz
  rw [← sum_ps_eq hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hcut ms hg3 ps
    hps z]
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) htree).trans (hup.trans hb))
    (by positivity)

end Cell

end D4Packing.CasePairs.T2a.CeilCut
