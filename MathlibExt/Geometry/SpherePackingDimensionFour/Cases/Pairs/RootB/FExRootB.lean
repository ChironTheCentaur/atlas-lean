/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.RootBAssembly

/-!
# Triple rows with the forms of Lemma 4.4 (b) through the `FastFEx` cut engine

A triple row of a `FormDataB` (`rowTB`) is the triple row of its base forms (`rowT`) plus the
part `mainT` of the triple terms `G3R` of the forms (b):

  `G3R r s t X Y Z b d = Σ_k (blk_ff + b·[h_s > 0] blk_tf + d·[h_t > 0] blk_ft)(X, Y) · H_k(X, Y, Z)`

(`rowTB_eq`). With symmetric matrices `F′_{r,k}` the two orders of the two neighbours of a root
give the same term (`G3R_swap`), so the six orders of `mainT` fold into three roots with weight
`2` (`mainT_G3R`). Each root gives at most three `g3` pieces of the engine (`rootPieces`): the
block × block part, and the further-block parts multiplied by the mark of the neighbour that owns
the further block. Their value is `−mainT` of `G3R` (`ev_sum_rbPieces`), so the pieces of the cut
engine (`cutPieces`) followed by these (`cutPiecesB`) sum to `L − rowTB` on a cell
(`ev_sum_cutPiecesB`), and the cut-cell certificates of `FExCut` carry over unchanged
(`cellOK_of_cutPiecesB`, `cellOK_of_cutPiecesB_groups`). `tripleBound_rowTB_cut` turns the cell
facts into the `TripleBound` of the row on its cut domain.

The new pieces have the shapes `c • g3 …` and `c • (u * g3 …)`, so `g3ok` and the Legendre split
`splitAll` apply to them as to the base pieces; a generator reads them through `cutPiecesB` in the
place of `cutPieces`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.RootB.FExRootB

open Finset PackedBernstein PackedBernstein.Hom D4Packing.Marked D4Packing.MarkedBridge
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a.FastFEx D4Packing.CasePairs.T2a.FastFExPieces
open D4Packing.CasePairs.T2a.FExBridge D4Packing.CasePairs.T2a.FExCut

/-! ## The triple terms of the forms (b) in `mainT` -/

section Generic

variable {C ι : Type} [Fintype ι]

/-- The triple part of the forms (b) as a `Fn3`. -/
noncomputable def G3Rfn (rb : RootBData C) (S : System C ι) : Fn3 C :=
  fun r s t X Y Z _ b d => rb.G3R S r s t X Y Z b d

theorem mainT_add (S : System C ι) (G G' : Fn3 C) (r s t : C) (X Y Z A B D : ℝ) :
    mainT S (fun r s t X Y Z a b d => G r s t X Y Z a b d + G' r s t X Y Z a b d) r s t
        X Y Z A B D =
      mainT S G r s t X Y Z A B D + mainT S G' r s t X Y Z A B D := by
  simp only [mainT, termσ, perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **A triple row of a `FormDataB`**: that of its base forms plus `mainT` of `G3R`. -/
theorem rowTB_eq [Fintype C] (S : System C ι) (fb : FormDataB C) (M : MoveData C)
    (t : C × C × C) (X Y Z A B D : ℝ) :
    rowTB S fb M t X Y Z A B D =
      rowT S fb.fd M t X Y Z A B D + mainT S (G3Rfn fb.rb S) t.1 t.2.1 t.2.2 X Y Z A B D := by
  simp only [rowTB, rowT]
  have h : fb.G3 S = fun r s t X Y Z a b d =>
      fb.fd.G3 S r s t X Y Z a b d + G3Rfn fb.rb S r s t X Y Z a b d := rfl
  rw [h, mainT_add]
  ring

/-- The matrices `F′_{r,k}` are symmetric. -/
def FBSym (rb : RootBData C) : Prop :=
  ∀ r k a b, rb.FB r k (some a) (some b) = rb.FB r k (some b) (some a)

theorem blk_swap (rb : RootBData C) (hsym : FBSym rb) (r : C) (k : ℕ) (β : Bool) (s : C)
    (β' : Bool) (s' : C) (X Y : ℝ) :
    rb.blk r k β s β' s' X Y = rb.blk r k β' s' β s Y X := by
  unfold RootBData.blk
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t2 _ => sum_congr rfl fun t1 _ => ?_
  rw [hsym]
  ring

omit [Fintype ι] in
/-- The two orders of the neighbours of a root give the same term. -/
theorem G3R_swap (rb : RootBData C) (hsym : FBSym rb) (S : System C ι) (r s t : C)
    (X Y Z b d : ℝ) :
    rb.G3R S r t s Y X Z d b = rb.G3R S r s t X Y Z b d := by
  unfold RootBData.G3R
  refine sum_congr rfl fun k _ => ?_
  rw [Hk_swap_xy, blk_swap rb hsym r k false t false s, blk_swap rb hsym r k true t false s,
    blk_swap rb hsym r k false t true s]
  ring

/-- **The six orders folded into three roots.** -/
theorem mainT_G3R (rb : RootBData C) (hsym : FBSym rb) (S : System C ι) (r s t : C)
    (X Y Z A B D : ℝ) :
    mainT S (G3Rfn rb S) r s t X Y Z A B D =
      ((S.tripleTuples r s t).card : ℝ) / mT r s t *
        (2 * (rb.G3R S r s t X Y Z B D + rb.G3R S s r t X Z Y A D + rb.G3R S t r s Y Z X A B)) := by
  simp only [mainT, termσ, perms3, G3Rfn, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sd3]
  rw [G3R_swap rb hsym S r s t X Y Z B D, G3R_swap rb hsym S s r t X Z Y A D,
    G3R_swap rb hsym S t r s Y Z X A B]
  ring

end Generic

/-! ## The pieces -/

variable {c : ℕ}

/-- The blocks `(β, s) × (β′, t)` of the matrices `F′_{r,k}`, `k < nb r`, as `g3` matrices. -/
def blocksB (rb : RootBData (Fin c)) (β β' : Bool) (r s t : Fin c) : List (List (List ℤ)) :=
  (List.range (rb.nb r)).map fun k =>
    (List.range (D4Packing.Engine.blen (rb.degB r s) k)).map fun t1 =>
      (List.range (D4Packing.Engine.blen (rb.degB r t) k)).map fun t2 =>
        rb.FB r k (some (β, s, t1)) (some (β', t, t2))

theorem getD_map_range {α : Type} (n k : ℕ) (f : ℕ → α) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem ev_g3_blocksB (rb : RootBData (Fin c)) (P : List ℕ) (i2 : ℕ) (hi2 : P.getD i2 0 = 2)
    (hilen : i2 < P.length) (z' : Fin 3 → ℝ) (x y z : FEx) (β β' : Bool) (r s t : Fin c)
    (hnb : rb.nb r ≤ 15) :
    ((FEx.g3 x y z (blocksB rb β β' r s t)).toEx P i2).ev P z' =
      ∑ k ∈ range (rb.nb r),
        rb.blk r k β s β' t ((x.toEx P i2).ev P z') ((y.toEx P i2).ev P z') *
          D4Packing.Engine.Hk k ((x.toEx P i2).ev P z') ((y.toEx P i2).ev P z')
            ((z.toEx P i2).ev P z') := by
  simp only [FEx.toEx]
  rw [ev_g3Ex P i2 hi2 hilen z' _ _ _ _ (by simp only [blocksB, List.length_map, List.length_range]; omega)]
  have hlen : (blocksB rb β β' r s t).length = rb.nb r := by simp [blocksB]
  rw [hlen]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  congr 1
  unfold blocksB RootBData.blk
  rw [getD_map_range _ _ _ _ hk]
  simp only [List.length_map, List.length_range]
  rw [Finset.sum_range]
  refine Fintype.sum_congr _ _ fun t1 => ?_
  rw [getD_map_range _ _ _ _ t1.isLt]
  simp only [List.length_map, List.length_range]
  rw [Finset.sum_range]
  refine Fintype.sum_congr _ _ fun t2 => ?_
  rw [getD_map_range _ _ _ _ t2.isLt]

/-- The pieces of one root `r` with neighbours `s`, `t` (cosines `x = x_rs`, `y = x_rt`,
`z = x_st`, marks `ub`, `ud` of `s`, `t`), with the factor `cm`. -/
def rootPieces (rb : RootBData (Fin c)) (ubar : Fin c → ℚ) (cm : ℤ) (r s t : Fin c)
    (x y z ub ud : FEx) : List FEx :=
  .smul cm (.g3 x y z (blocksB rb false false r s t)) ::
    ((if 0 < ubar s then [.smul cm (.mul ub (.g3 x y z (blocksB rb true false r s t)))] else []) ++
      (if 0 < ubar t then [.smul cm (.mul ud (.g3 x y z (blocksB rb false true r s t)))]
        else []))

private theorem ev_smul' (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (k : ℤ) (e : FEx) :
    ((FEx.smul k e).toEx P i2).ev P z = (k : ℝ) * (e.toEx P i2).ev P z := by
  simp [FEx.toEx, Ex.ev, kf_nil]

private theorem ev_mul' (P : List ℕ) (i2 : ℕ) (z : Fin 3 → ℝ) (a b : FEx) :
    ((FEx.mul a b).toEx P i2).ev P z = (a.toEx P i2).ev P z * (b.toEx P i2).ev P z := by
  rfl

theorem ev_rootPieces {ι : Type} [Fintype ι] (rb : RootBData (Fin c)) (S : System (Fin c) ι)
    (ubar : Fin c → ℚ) (hh : ∀ r, S.h r = ubar r) (P : List ℕ) (i2 : ℕ)
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length) (z' : Fin 3 → ℝ) (cm : ℤ) (r s t : Fin c)
    (x y z ub ud : FEx) (hnb : rb.nb r ≤ 15) :
    ((rootPieces rb ubar cm r s t x y z ub ud).map fun e => (e.toEx P i2).ev P z').sum =
      (cm : ℝ) * rb.G3R S r s t ((x.toEx P i2).ev P z') ((y.toEx P i2).ev P z')
        ((z.toEx P i2).ev P z') ((ub.toEx P i2).ev P z') ((ud.toEx P i2).ev P z') := by
  have hs : (0 < S.h s) ↔ (0 < ubar s) := by rw [hh]; exact_mod_cast Iff.rfl
  have ht : (0 < S.h t) ↔ (0 < ubar t) := by rw [hh]; exact_mod_cast Iff.rfl
  unfold rootPieces RootBData.G3R
  simp only [hs, ht]
  by_cases hs' : 0 < ubar s <;> by_cases ht' : 0 < ubar t <;>
    simp only [hs', ht', ↓reduceIte, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
      List.sum_append, List.sum_nil, ev_smul', ev_mul',
      ev_g3_blocksB rb P i2 hi2 hilen z' _ _ _ _ _ r s t hnb, mul_zero, add_zero, zero_add, mul_sum,
      add_mul, sum_add_distrib, mul_add] <;>
    simp only [mul_assoc, mul_left_comm, add_assoc]

/-- The pieces of the forms (b) of a triple row `t`, for the marks `U` and cosines `X`
(`X 0 = x_01`, `X 1 = x_02`, `X 2 = x_12`), with the factor `cm`. -/
def rbPieces (rb : RootBData (Fin c)) (ubar : Fin c → ℚ) (cm : ℤ) (t : Fin c × Fin c × Fin c)
    (U X : Fin 3 → FEx) : List FEx :=
  rootPieces rb ubar cm t.1 t.2.1 t.2.2 (X 0) (X 1) (X 2) (U 1) (U 2) ++
    rootPieces rb ubar cm t.2.1 t.1 t.2.2 (X 0) (X 2) (X 1) (U 0) (U 2) ++
      rootPieces rb ubar cm t.2.2 t.1 t.2.1 (X 1) (X 2) (X 0) (U 0) (U 1)

/-- The factor of the pieces of the forms (b): `−2 N_t / m_t`. -/
def cmBQ (n : List ℕ) (t : Fin c × Fin c × Fin c) : ℚ := -(2 * cardQN n t / mTQ t)

/-- Decidable side conditions of the pieces of the forms (b) of a row `t`: the factor is an
integer, and every root has at most `15` matrices. -/
def rbOK (rb : RootBData (Fin c)) (n : List ℕ) (t : Fin c × Fin c × Fin c) : Bool :=
  (cmBQ n t).den == 1 && decide (rb.nb t.1 ≤ 15) && decide (rb.nb t.2.1 ≤ 15) &&
    decide (rb.nb t.2.2 ≤ 15)

/-- **The value of the pieces of the forms (b)**: `−mainT` of `G3R`. -/
theorem ev_sum_rbPieces {ι : Type} [Fintype ι] (T : FileTab c) (rb : RootBData (Fin c))
    (hsym : FBSym rb) (S : System (Fin c) ι) (ubar : Fin c → ℚ) (hh : ∀ r, S.h r = ubar r)
    (hn : ∀ r, ncl S.cls r = T.n.getD r 0) (t : Fin c × Fin c × Fin c)
    (hOK : rbOK rb T.n t = true) {P : List ℕ} {i2 : ℕ} (hi2 : P.getD i2 0 = 2)
    (hilen : i2 < P.length) (z : Fin 3 → ℝ) (UF XF : Fin 3 → FEx) (UQ XQ : Fin 3 → QE)
    (hevU : ∀ a, ((UF a).toEx P i2).ev P z = (UQ a).ev z)
    (hevX : ∀ e, ((XF e).toEx P i2).ev P z = (XQ e).ev z) :
    ((rbPieces rb ubar (cmBQ T.n t).num t UF XF).map fun e => (e.toEx P i2).ev P z).sum =
      -mainT S (G3Rfn rb S) t.1 t.2.1 t.2.2 ((XQ 0).ev z) ((XQ 1).ev z) ((XQ 2).ev z)
        ((UQ 0).ev z) ((UQ 1).ev z) ((UQ 2).ev z) := by
  simp only [rbOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOK
  obtain ⟨⟨⟨hden, h0⟩, h1⟩, h2⟩ := hOK
  have hcm : ((cmBQ T.n t).num : ℝ) =
      -(2 * (((S.tripleTuples t.1 t.2.1 t.2.2).card : ℝ) / mT t.1 t.2.1 t.2.2)) := by
    have e1 : ((cmBQ T.n t).num : ℝ) = ((cmBQ T.n t : ℚ) : ℝ) := by
      rw [← Rat.num_div_den (cmBQ T.n t), hden]; simp
    rw [e1, ← cm_eq T S hn t]
    simp only [cmBQ, cardQ, cardQN, nQ]
    push_cast
    ring
  unfold rbPieces
  simp only [List.map_append, List.sum_append]
  rw [ev_rootPieces rb S ubar hh P i2 hi2 hilen z _ _ _ _ _ _ _ _ _ h0,
    ev_rootPieces rb S ubar hh P i2 hi2 hilen z _ _ _ _ _ _ _ _ _ h1,
    ev_rootPieces rb S ubar hh P i2 hi2 hilen z _ _ _ _ _ _ _ _ _ h2,
    mainT_G3R rb hsym, hcm]
  simp only [hevU, hevX]
  ring

/-! ## Cut cells -/

/-- The pieces of `L − rowTB` on a cell of the cut chart `(F, J)`: the pieces of the base forms
(`cutPieces`) and those of the forms (b) at the cell's marks and cosines. -/
def cutPiecesB (P : List ℕ) (FT : FastTab c) (rb : RootBData (Fin c)) (n : List ℕ)
    (ubar : Fin c → ℚ) (t : Fin c × Fin c × Fin c) (L : ℚ) (F : Fin 3 → Option Bool)
    (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (cl : Cell) : List FEx :=
  cutPieces P FT ubar t L F b w J cl ++
    rbPieces rb ubar (cmBQ n t).num t (fun a => qeFEx P (cutU cl a))
      (fun e => qeFEx P (chartXC b w J cl e))

theorem ev_sum_cutPiecesB {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (rb : RootBData (Fin c)) (hsym : FBSym rb)
    (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ) (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hrb : rbOK rb T.n t = true)
    (hcut : cutOK P ubar t F b w J cl = true) (z : Fin 3 → ℝ) :
    ((cutPiecesB P FT rb T.n ubar t L F b w J cl).map fun e => (e.toEx P i2).ev P z).sum =
      (L : ℝ) - rowTB S ⟨T.fd, rb⟩ T.md t ((chartXC b w J cl 0).ev z)
        ((chartXC b w J cl 1).ev z) ((chartXC b w J cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z)
        (cl.u2.ev z) := by
  have hbase := ev_sum_cutPieces hi2 hilen FT T ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK
    hcut z
  rw [rowPiecesC, sum_pieces T ubar S z hh hn] at hbase
  have hcut' := hcut
  simp only [cutOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at hcut'
  have hevU : ∀ a, ((qeFEx P (cutU cl a)).toEx P i2).ev P z = (cutU cl a).ev z := fun a =>
    ev_qeFEx P i2 z _ (hcut' a).1.1.1.1
  have hevX : ∀ e, ((qeFEx P (chartXC b w J cl e)).toEx P i2).ev P z =
      (chartXC b w J cl e).ev z := fun e => ev_qeFEx P i2 z _ (hcut' e).1.1.2
  have hrbv := ev_sum_rbPieces T rb hsym S ubar hh hn t hrb hi2 hilen z
    (fun a => qeFEx P (cutU cl a)) (fun e => qeFEx P (chartXC b w J cl e)) (cutU cl)
    (chartXC b w J cl) hevU hevX
  unfold cutPiecesB
  rw [List.map_append, List.sum_append, hbase, hrbv, rowTB_eq]
  simp only [cutU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **One cell of a cut chart of a row with the forms (b).** As `cellOK_of_cutPieces`, with the
pieces `cutPiecesB`: on the unit cube, wherever the Gram determinant of the cell's cosines is
`≥ 0`, `rowTB ≤ L` at the cell's point. -/
theorem cellOK_of_cutPiecesB {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (rb : RootBData (Fin c)) (hsym : FBSym rb)
    (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ) (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hrb : rbOK rb T.n t = true)
    (hcut : cutOK P ubar t F b w J cl = true)
    (ms : List ℕ) (hg3 : (cutPiecesB P FT rb T.n ubar t L F b w J cl).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = splitAll ms (cutPiecesB P FT rb T.n ubar t L F b w J cl))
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
        rowTB S ⟨T.fd, rb⟩ T.md t ((chartXC b w J cl 0).ev z) ((chartXC b w J cl 1).ev z)
          ((chartXC b w J cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z) (cl.u2.ev z) ≤ L := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_pieces hc hP ps hp hqB helev hx hy hG hbG tr hchk z hz hGz
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (cutPiecesB P FT rb T.n ubar t L F b w J cl)).map
        fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_cutPiecesB hi2 hilen FT T rb hsym ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hrb
      hcut z] at hpos
  linarith

/-- `cellOK_of_cutPiecesB` with the elevation in two levels (`sound_FEx_elev_groups`). -/
theorem cellOK_of_cutPiecesB_groups {ι : Type} [Fintype ι] {P : List ℕ} {i2 : ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hi2 : P.getD i2 0 = 2) (hilen : i2 < P.length)
    (FT : FastTab c) (T : FileTab c) (rb : RootBData (Fin c)) (hsym : FBSym rb)
    (ubar : Fin c → ℚ) (bQ wQ : Fin c → Fin c → ℚ) (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (hmatch : FT.matches T ubar bQ wQ = true)
    (t : Fin c × Fin c × Fin c) (ht : t ∈ T.ts) (L : ℚ)
    (F : Fin 3 → Option Bool) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4))
    (cl : Cell) (hOK : chartFExOK P FT t L F ∅ = true) (hrb : rbOK rb T.n t = true)
    (hcut : cutOK P ubar t F b w J cl = true)
    (ms : List ℕ) (hg3 : (cutPiecesB P FT rb T.n ubar t L F b w J cl).all g3ok = true)
    {cfg : Cfg} (hc : cfg.Good) {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hps : ps.map Prod.fst = splitAll ms (cutPiecesB P FT rb T.n ubar t L F b w J cl))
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
        rowTB S ⟨T.fd, rb⟩ T.md t ((chartXC b w J cl 0).ev z) ((chartXC b w J cl 1).ev z)
          ((chartXC b w J cl 2).ev z) (cl.u0.ev z) (cl.u1.ev z) (cl.u2.ev z) ≤ L := by
  intro z hz hg
  have hGz := gram_nonneg_of_OKC b w J cl E_G G hGOK z hg
  have hpos := sound_FEx_elev_groups hc hP ps hp hqB gs hgs hgel hgx helev hx hy hG hbG tr hchk
    z hz hGz
  have heq : (ps.map fun q => (q.1.toEx P i2).ev P z) =
      (splitAll ms (cutPiecesB P FT rb T.n ubar t L F b w J cl)).map
        fun e => (e.toEx P i2).ev P z := by
    rw [← hps, List.map_map]; rfl
  rw [heq, ev_splitAll P i2 hi2 hilen z ms _ hg3,
    ev_sum_cutPiecesB hi2 hilen FT T rb hsym ubar bQ wQ S hh hn hmatch t ht L F b w J cl hOK hrb
      hcut z] at hpos
  linarith

/-! ## The bound of a row on its cut domain -/

theorem rowTB_affT {ι : Type} [Fintype ι] (T : FileTab c) (rb : RootBData (Fin c))
    (S : System (Fin c) ι) (t : Fin c × Fin c × Fin c) :
    AffT (rowTB S ⟨T.fd, rb⟩ T.md t) := by
  have hfl : ∀ t p, AffP (T.md.flow t p) := fun t p =>
    ⟨fun y => QPoly.ev (T.flowOf t p).1 y, fun y => QPoly.ev (T.flowOf t p).2.1 y,
      fun y => QPoly.ev (T.flowOf t p).2.2 y, fun y a b => by simp only [FileTab.md]; ring⟩
  obtain ⟨A, B0, B1, B2, h1⟩ := mainT_affT' S (FormDataB.G3 ⟨T.fd, rb⟩ S)
    (FormDataB.G3_affT ⟨T.fd, rb⟩ S) t.1 t.2.1 t.2.2
  obtain ⟨A', B0', B1', B2', h2⟩ := movT_affT T.md S hfl t
  exact ⟨fun X Y Z => A X Y Z + A' X Y Z, fun X Y Z => B0 X Y Z + B0' X Y Z,
    fun X Y Z => B1 X Y Z + B1' X Y Z, fun X Y Z => B2 X Y Z + B2' X Y Z,
    fun X Y Z a b d => by simp only [rowTB, h1, h2]; ring⟩

/-- **The bound of a triple row with the forms (b) on its cut domain**, from a fact per cell of a
table of cut charts (`cellOK_of_cutPiecesB`). -/
theorem tripleBound_rowTB_cut {ι : Type} [Fintype ι] (T : FileTab c) (rb : RootBData (Fin c))
    (S : System (Fin c) ι) (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ)
    (w : Fin 3 → Fin 3 → ℚ)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell))
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : ∀ q ∈ tab, ∀ cl ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 cl e).ev z) →
        rowTB S ⟨T.fd, rb⟩ T.md t ((chartXC b w q.2.1 cl 0).ev z)
          ((chartXC b w q.2.1 cl 1).ev z) ((chartXC b w q.2.1 cl 2).ev z) (cl.u0.ev z)
          (cl.u1.ev z) (cl.u2.ev z) ≤ L) :
    Charts.TripleBound (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2)
      (w 2 1) (w 2 2) L (rowTB S ⟨T.fd, rb⟩ T.md t) := by
  obtain ⟨A, B0, B1, B2, hR⟩ := rowTB_affT T rb S t
  exact Charts.tripleBound_of_cut A B0 B1 B2 hR
    (tripleChartsCut_of hA b w L _ tab hcomp hcov hfit H)

end D4Packing.CasePairs.RootB.FExRootB
