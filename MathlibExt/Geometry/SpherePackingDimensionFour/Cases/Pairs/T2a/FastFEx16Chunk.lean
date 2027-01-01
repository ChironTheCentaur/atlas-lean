/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx16
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx16
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFExPieces
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastHom
import all MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHom

/-!
# Chunked evaluation of the strict `g3` node (`k = 16` engine)

A piece check `bindFExScaledK16` evaluates the piece's `FEx` at the packed point in one kernel
run. On the largest cells that run does not fit in memory, and nearly all of it is the `g3` node
`∑_k bil(M_k, x, y) H_k`. This file lets a piece check take the value of each outermost `g3` node
from separate kernel runs over consecutive ranges of `k`:

* `addHVS_assoc`: `addHVS` is associative (the lifts compose exactly);
* `loop_eq_loopChunks`: the `g3` loop over `Ms` equals the `addHVS` fold of the loops over
  consecutive chunks of `Ms` (and of the Legendre list);
* `g3HVSK16_eq_chunks`: so `g3HVSK16` is the fold of `g3ChunkK16` values;
* `evalFExSK16_eq_G`: if every outermost `g3` node has value `G`, the piece's value is
  `evalFExSK16G G`, which never evaluates a `g3` node;
* `bindFExScaledK16_of_R`: the piece check with its packed value supplied.

Nothing here changes an existing definition; the piece check proved is `bindFExScaledK16` itself.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace D4Packing.CasePairs.T2a.FastFEx

open PackedBernstein PackedBernstein.Hom D4Packing.CasePairs.T2a.FastHom
open D4Packing.CasePairs.T2a.FastFExPieces

/-! ## `addHVS` is associative -/

theorem zmax_nil_right (l : List ℕ) : zmax l [] = l := by cases l <;> rfl

theorem zmax_assoc : ∀ a b c : List ℕ, zmax (zmax a b) c = zmax a (zmax b c)
  | [], b, c => by simp [zmax]
  | _ :: _, [], c => by simp [zmax]
  | a :: as, b :: bs, [] => by simp [zmax, zmax_nil_right]
  | a :: as, b :: bs, c :: cs => by simp [zmax, max_assoc, zmax_assoc as bs cs]

theorem pscale_mul_pscale (P : List ℕ) {a b c : List ℕ} (hab : ∀ j, a.getD j 0 ≤ b.getD j 0)
    (hbc : ∀ j, b.getD j 0 ≤ c.getD j 0) : pscale P a b * pscale P b c = pscale P a c := by
  rw [pscale_eq, pscale_eq, pscale_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add]
  congr 1
  have := hab j; have := hbc j; omega

theorem lift_add (P : List ℕ) (b0 b1 b2 u w : ℤ) (ks : List ℕ) (e0 e1 e2 : ℕ) (K : List ℕ)
    (d0 d1 d2 : ℕ) :
    lift P b0 b1 b2 ⟨u + w, ks, e0, e1, e2⟩ K d0 d1 d2 =
      lift P b0 b1 b2 ⟨u, ks, e0, e1, e2⟩ K d0 d1 d2 + lift P b0 b1 b2 ⟨w, ks, e0, e1, e2⟩ K d0 d1 d2 := by
  simp only [lift]; ring

theorem lift_lift (P : List ℕ) (b0 b1 b2 : ℤ) (x : HV) (k1 : List ℕ) (e0 e1 e2 : ℕ) (k2 : List ℕ)
    (d0 d1 d2 : ℕ) (hk1 : ∀ j, x.ks.getD j 0 ≤ k1.getD j 0) (hk2 : ∀ j, k1.getD j 0 ≤ k2.getD j 0)
    (h0 : x.d0 ≤ e0) (h1 : x.d1 ≤ e1) (h2 : x.d2 ≤ e2) (h0' : e0 ≤ d0) (h1' : e1 ≤ d1)
    (h2' : e2 ≤ d2) :
    lift P b0 b1 b2 ⟨lift P b0 b1 b2 x k1 e0 e1 e2, k1, e0, e1, e2⟩ k2 d0 d1 d2 =
      lift P b0 b1 b2 x k2 d0 d1 d2 := by
  simp only [lift]
  rw [← pscale_mul_pscale P hk1 hk2]
  have q0 : d0 - x.d0 = (e0 - x.d0) + (d0 - e0) := by omega
  have q1 : d1 - x.d1 = (e1 - x.d1) + (d1 - e1) := by omega
  have q2 : d2 - x.d2 = (e2 - x.d2) + (d2 - e2) := by omega
  rw [q0, q1, q2, pow_add, pow_add, pow_add]
  ring

private theorem le_zmax_left (a b : List ℕ) (j : ℕ) : a.getD j 0 ≤ (zmax a b).getD j 0 := by
  rw [zmax_getD]; exact le_max_left _ _

private theorem le_zmax_right (a b : List ℕ) (j : ℕ) : b.getD j 0 ≤ (zmax a b).getD j 0 := by
  rw [zmax_getD]; exact le_max_right _ _

theorem addHVS_assoc (P : List ℕ) (s0 s1 s2 : ℕ) (a b c : HV) :
    addHVS P s0 s1 s2 (addHVS P s0 s1 s2 a b) c = addHVS P s0 s1 s2 a (addHVS P s0 s1 s2 b c) := by
  simp only [addHVS, bindListNat_eq, bindNat_eq, liftS_eq]
  rw [zmax_assoc, max_assoc a.d0, max_assoc a.d1, max_assoc a.d2]
  congr 1
  rw [lift_add, lift_add]
  rw [lift_lift (x := a), lift_lift (x := b), lift_lift (x := b), lift_lift (x := c)]
  · ring
  all_goals first
    | omega
    | exact fun j => le_zmax_left _ _ j
    | exact fun j => le_zmax_right _ _ j
    | (intro j; rw [zmax_getD, zmax_getD, zmax_getD]; omega)

/-! ## The `g3` loop over consecutive chunks -/

/-- One term of the `g3` loop (`bil(M, x, y) * h`, or `0` for an empty matrix). -/
def g3TermK16 (x y : HV) (xtab ytab : List (List ℤ)) (M : List (List ℤ)) (h : HV) : HV :=
  bindNat M.length fun l1 =>
  bindNat (maxRowLen M) fun l2 =>
  if l1 = 0 ∨ l2 = 0 then hvZero
  else
    bindShape (powShape x (l1 - 1)) fun ksX dX0 dX1 dX2 =>
    bindShape (powShape y (l2 - 1)) fun ksY dY0 dY1 dY2 =>
    bindListInt (M.map fun row => dotInt row (ytab.getD (l2 - 1) [])) fun rvals =>
    bindHV ⟨dotInt rvals (xtab.getD (l1 - 1) []),
      zadd ksY ksX, dY0 + dX0, dY1 + dX1, dY2 + dX2⟩ fun b =>
      mulHV b h

theorem loop_single (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (M : List (List ℤ)) (h : HV) (hs : List HV) :
    g3HVSK16.loop P s0 s1 s2 x y xtab ytab [M] (h :: hs) = g3TermK16 x y xtab ytab M h := by
  simp only [g3HVSK16.loop, g3TermK16]

theorem loop_cons (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (M M' : List (List ℤ)) (rest : List (List (List ℤ))) (h : HV) (hs : List HV) :
    g3HVSK16.loop P s0 s1 s2 x y xtab ytab (M :: M' :: rest) (h :: hs) =
      addHVS P s0 s1 s2 (g3TermK16 x y xtab ytab M h)
        (g3HVSK16.loop P s0 s1 s2 x y xtab ytab (M' :: rest) hs) := by
  simp only [g3HVSK16.loop, g3TermK16, bindHV_eq, bindNat_eq]
  split_ifs <;> simp only [bindShape_eq, bindListInt_eq]

theorem loop_append (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (B : List (List (List ℤ))) (hB : B ≠ []) (hsB : List HV) :
    ∀ (A : List (List (List ℤ))) (hsA : List HV), A ≠ [] → hsA.length = A.length →
      g3HVSK16.loop P s0 s1 s2 x y xtab ytab (A ++ B) (hsA ++ hsB) =
        addHVS P s0 s1 s2 (g3HVSK16.loop P s0 s1 s2 x y xtab ytab A hsA)
          (g3HVSK16.loop P s0 s1 s2 x y xtab ytab B hsB)
  | [], _, hA, _ => absurd rfl hA
  | [_], [], _, hl => by simp at hl
  | _ :: _ :: _, [], _, hl => by simp at hl
  | [M], h :: hsA, _, hl => by
    obtain ⟨M', rest, rfl⟩ := List.exists_cons_of_ne_nil hB
    have : hsA = [] := by simpa using hl
    subst this
    simp only [List.cons_append, List.nil_append]
    rw [loop_cons, loop_single]
  | M :: M2 :: A', h :: hsA, _, hl => by
    have hl' : hsA.length = (M2 :: A').length := by simpa using hl
    have ih := loop_append P s0 s1 s2 x y xtab ytab B hB hsB (M2 :: A') hsA (by simp) hl'
    simp only [List.cons_append] at ih ⊢
    rw [loop_cons, ih, loop_cons, addHVS_assoc]

/-- The fold of the loops over chunks of lengths `cs`, starting at offset `o`. -/
def loopChunks (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (Ms : List (List (List ℤ))) (hs : List HV) : List ℕ → ℕ → HV
  | [], _ => hvZero
  | [n], o => g3HVSK16.loop P s0 s1 s2 x y xtab ytab ((Ms.drop o).take n) ((hs.drop o).take n)
  | n :: m :: cs, o =>
    addHVS P s0 s1 s2
      (g3HVSK16.loop P s0 s1 s2 x y xtab ytab ((Ms.drop o).take n) ((hs.drop o).take n))
      (loopChunks P s0 s1 s2 x y xtab ytab Ms hs (m :: cs) (o + n))

theorem loop_eq_loopChunks (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (Ms : List (List (List ℤ))) (hs : List HV) (hlen : hs.length = Ms.length) :
    ∀ (cs : List ℕ) (o : ℕ), cs ≠ [] → (∀ n ∈ cs, 0 < n) → o + cs.sum = Ms.length →
      g3HVSK16.loop P s0 s1 s2 x y xtab ytab (Ms.drop o) (hs.drop o) =
        loopChunks P s0 s1 s2 x y xtab ytab Ms hs cs o
  | [], _, h, _, _ => absurd rfl h
  | [n], o, _, _, hsum => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [loopChunks]
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  | n :: m :: cs, o, _, hpos, hsum => by
    simp only [List.sum_cons] at hsum
    have hn : 0 < n := hpos n (by simp)
    have hm : 0 < m := hpos m (by simp)
    have ih := loop_eq_loopChunks P s0 s1 s2 x y xtab ytab Ms hs hlen (m :: cs) (o + n) (by simp)
      (fun k hk => hpos k (List.mem_cons_of_mem _ hk)) (by simp only [List.sum_cons]; omega)
    simp only [loopChunks]
    have eM : Ms.drop o = (Ms.drop o).take n ++ Ms.drop (o + n) := by
      rw [← List.drop_drop, List.take_append_drop]
    have eH : hs.drop o = (hs.drop o).take n ++ hs.drop (o + n) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [← ih]
    conv_lhs => rw [eM, eH]
    rw [loop_append]
    · rw [← List.length_pos_iff_ne_nil]; simp; omega
    · rw [← List.length_pos_iff_ne_nil]; simp; omega
    · simp; omega

/-! ## `g3HVSK16` as a fold over chunks -/

theorem legListHVSK16_length (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr : ℕ) :
    (legListHVSK16 P i2 s0 s1 s2 x y z nr).length = nr := by
  unfold legListHVSK16
  split_ifs with h1 h0
  · simp [h0]
  · simp; omega
  · simp only [bindHV_eq, bindNat_eq, bindListHV_eq, List.length_map, List.length_range]

theorem g3HVSK16_eq_loop (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV)
    (Ms : List (List (List ℤ))) :
    g3HVSK16 P i2 s0 s1 s2 x y z Ms =
      g3HVSK16.loop P s0 s1 s2 x y (liftPowsS P s0 s1 s2 x (maxMatRow Ms - 1))
        (liftPowsS P s0 s1 s2 y (maxMatCol Ms - 1)) Ms
        (legListHVSK16 P i2 s0 s1 s2 x y z Ms.length) := by
  simp only [g3HVSK16, bindNat_eq, bindListListInt_eq, bindListHV_eq]

/-- A `g3` node: its arguments `x, y, z` and its matrices. -/
abbrev G3Node := FEx × FEx × FEx × List (List (List ℤ))

/-- The value of the `g3` loop of node `n` over the matrices `o, …, o + k - 1` (with the node's
full power tables and Legendre list). -/
def g3ChunkK16 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (o k : ℕ) : HV :=
  bindHV (evalFExSK16 P i2 s0 s1 s2 n.1) fun hx =>
  bindHV (evalFExSK16 P i2 s0 s1 s2 n.2.1) fun hy =>
  bindHV (evalFExSK16 P i2 s0 s1 s2 n.2.2.1) fun hz =>
  bindListListInt (liftPowsS P s0 s1 s2 hx (maxMatRow n.2.2.2 - 1)) fun xtab =>
  bindListListInt (liftPowsS P s0 s1 s2 hy (maxMatCol n.2.2.2 - 1)) fun ytab =>
  bindListHV (legListHVSK16 P i2 s0 s1 s2 hx hy hz n.2.2.2.length) fun hs =>
    g3HVSK16.loop P s0 s1 s2 hx hy xtab ytab ((n.2.2.2.drop o).take k) ((hs.drop o).take k)

/-- The `addHVS` fold of chunk values, chunk lengths `cs`, from offset `o`. -/
def g3FoldK16 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) : List ℕ → ℕ → HV
  | [], _ => hvZero
  | [k], o => g3ChunkK16 P i2 s0 s1 s2 n o k
  | k :: m :: cs, o =>
    addHVS P s0 s1 s2 (g3ChunkK16 P i2 s0 s1 s2 n o k) (g3FoldK16 P i2 s0 s1 s2 n (m :: cs) (o + k))

private theorem loopChunks_eq_fold (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) :
    ∀ (cs : List ℕ) (o : ℕ),
      loopChunks P s0 s1 s2 (evalFExSK16 P i2 s0 s1 s2 n.1) (evalFExSK16 P i2 s0 s1 s2 n.2.1)
        (liftPowsS P s0 s1 s2 (evalFExSK16 P i2 s0 s1 s2 n.1) (maxMatRow n.2.2.2 - 1))
        (liftPowsS P s0 s1 s2 (evalFExSK16 P i2 s0 s1 s2 n.2.1) (maxMatCol n.2.2.2 - 1)) n.2.2.2
        (legListHVSK16 P i2 s0 s1 s2 (evalFExSK16 P i2 s0 s1 s2 n.1)
          (evalFExSK16 P i2 s0 s1 s2 n.2.1) (evalFExSK16 P i2 s0 s1 s2 n.2.2.1) n.2.2.2.length)
        cs o = g3FoldK16 P i2 s0 s1 s2 n cs o
  | [], _ => rfl
  | [k], o => by
    simp only [loopChunks, g3FoldK16, g3ChunkK16, bindHV_eq, bindListListInt_eq, bindListHV_eq]
  | k :: m :: cs, o => by
    simp only [loopChunks, g3FoldK16]
    rw [loopChunks_eq_fold P i2 s0 s1 s2 n (m :: cs) (o + k)]
    simp only [g3ChunkK16, bindHV_eq, bindListListInt_eq, bindListHV_eq]

/-- The `g3` node's value is the fold of its chunk values, for any cut of its matrices into
consecutive nonempty chunks. -/
theorem g3HVSK16_eq_fold (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (cs : List ℕ)
    (hne : cs ≠ []) (hpos : ∀ k ∈ cs, 0 < k) (hsum : cs.sum = n.2.2.2.length) :
    g3HVSK16 P i2 s0 s1 s2 (evalFExSK16 P i2 s0 s1 s2 n.1) (evalFExSK16 P i2 s0 s1 s2 n.2.1)
      (evalFExSK16 P i2 s0 s1 s2 n.2.2.1) n.2.2.2 = g3FoldK16 P i2 s0 s1 s2 n cs 0 := by
  rw [g3HVSK16_eq_loop, ← loopChunks_eq_fold, ← loop_eq_loopChunks _ _ _ _ _ _ _ _ _ _
    (legListHVSK16_length ..) cs 0 hne hpos (by omega)]
  simp only [List.drop_zero]

/-! ## A piece value with its outermost `g3` nodes supplied -/

/-- The outermost `g3` nodes of an expression (below `add`, `mul` and `smul` only). -/
def g3Nodes : FEx → List G3Node
  | .add a b => g3Nodes a ++ g3Nodes b
  | .mul a b => g3Nodes a ++ g3Nodes b
  | .smul _ a => g3Nodes a
  | .g3 x y z Ms => [(x, y, z, Ms)]
  | _ => []

/-- The first outermost `g3` node. -/
def g3Node (e : FEx) : G3Node := (g3Nodes e).headD (.c 0 [], .c 0 [], .c 0 [], [])

/-- `evalFExSK16` with every outermost `g3` node valued `G`. -/
def evalFExSK16G (P : List ℕ) (i2 s0 s1 s2 : ℕ) (G : HV) : FEx → HV
  | .add a b =>
    bindHV (evalFExSK16G P i2 s0 s1 s2 G a) fun ha =>
    bindHV (evalFExSK16G P i2 s0 s1 s2 G b) fun hb =>
      addHVS P s0 s1 s2 ha hb
  | .mul a b =>
    bindHV (evalFExSK16G P i2 s0 s1 s2 G a) fun ha =>
    bindHV (evalFExSK16G P i2 s0 s1 s2 G b) fun hb =>
      mulHV ha hb
  | .smul n a => bindHV (evalFExSK16G P i2 s0 s1 s2 G a) fun ha => smulHV n ha
  | .g3 _ _ _ _ => G
  | .c n ks => evalFExSK16 P i2 s0 s1 s2 (.c n ks)
  | .v i => evalFExSK16 P i2 s0 s1 s2 (.v i)
  | .poly x cs => evalFExSK16 P i2 s0 s1 s2 (.poly x cs)

theorem evalFExSK16_eq_G (P : List ℕ) (i2 s0 s1 s2 : ℕ) (G : HV) : ∀ (e : FEx),
    (∀ n ∈ g3Nodes e, g3HVSK16 P i2 s0 s1 s2 (evalFExSK16 P i2 s0 s1 s2 n.1)
      (evalFExSK16 P i2 s0 s1 s2 n.2.1) (evalFExSK16 P i2 s0 s1 s2 n.2.2.1) n.2.2.2 = G) →
    evalFExSK16 P i2 s0 s1 s2 e = evalFExSK16G P i2 s0 s1 s2 G e
  | .c _ _, _ => rfl
  | .v _, _ => rfl
  | .poly _ _, _ => rfl
  | .add a b, h => by
    have ha := evalFExSK16_eq_G P i2 s0 s1 s2 G a fun n hn => h n (by simp [g3Nodes, hn])
    have hb := evalFExSK16_eq_G P i2 s0 s1 s2 G b fun n hn => h n (by simp [g3Nodes, hn])
    simp only [evalFExSK16, evalFExSK16G, ha, hb]
  | .mul a b, h => by
    have ha := evalFExSK16_eq_G P i2 s0 s1 s2 G a fun n hn => h n (by simp [g3Nodes, hn])
    have hb := evalFExSK16_eq_G P i2 s0 s1 s2 G b fun n hn => h n (by simp [g3Nodes, hn])
    simp only [evalFExSK16, evalFExSK16G, ha, hb]
  | .smul _ a, h => by
    have ha := evalFExSK16_eq_G P i2 s0 s1 s2 G a fun n hn => h n (by simpa [g3Nodes] using hn)
    simp only [evalFExSK16, evalFExSK16G, ha]
  | .g3 x y z Ms, h => by
    have := h (x, y, z, Ms) (by simp [g3Nodes])
    simp only [evalFExSK16, evalFExSK16G, bindHV_eq]
    exact this

/-! ## The piece check from chunk values -/

/-- `bindFExScaledK16` with the packed value of the piece supplied as `R`. -/
def bindFExScaledK16R (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) (R : HV) : Bool :=
  bindNat (c.n0 - 1) fun d0 =>
  bindNat (c.n1 - 1) fun d1 =>
  bindNat (c.n2 - 1) fun d2 =>
  bindNat (F - 1) fun fm1 =>
  bindNat c.N fun N =>
  bindHV (evalFEx1K16 P i2 e) fun A =>
    decide (0 < F) && zle A.ks ks && Nat.ble A.d0 d0 && Nat.ble A.d1 d1 &&
      Nat.ble A.d2 d2 &&
      decide (lift1 P A ks d0 d1 d2 < ((p2 fm1 : ℕ) : ℤ)) &&
      (bindNat F fun s2 =>
       bindNat (F * c.n2) fun s1 =>
       bindNat (F * (c.n1 * c.n2)) fun s0 =>
       bindHV R fun R =>
       bindInt (liftS P s0 s1 s2 R ks d0 d1 d2) fun V =>
       bindNat (V + intShl (repFast N F : ℤ) fm1).toNat fun Q =>
       bindNat x fun x' =>
       bindNat (((kf P ks).toNat * (d0.factorial * d1.factorial * d2.factorial)) <<< shR) fun Dq =>
       bindNat (c.O * Dq) fun cODq =>
         checkDigsScaledS shL fm1 Dq cODq (digsFastSalted F 16 N Q) (digsFast c.W 16 N x')
           (fac3Fast d0 d1 d2))

theorem bindFExScaledK16R_eval (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) :
    bindFExScaledK16R c P i2 e ks F shL shR x (evalFExSK16 P i2 (F * (c.n1 * c.n2)) (F * c.n2) F e) =
      bindFExScaledK16 c P i2 e ks F shL shR x := by
  simp only [bindFExScaledK16R, bindFExScaledK16, bindNat_eq, bindHV_eq]

/-- The chunk lengths and values of a cut: chunk `j` starts where chunk `j - 1` ends. -/
def ChunksAreK16 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) : List (ℕ × HV) → ℕ → Prop
  | [], _ => True
  | (k, R) :: rest, o => g3ChunkK16 P i2 s0 s1 s2 n o k = R ∧ ChunksAreK16 P i2 s0 s1 s2 n rest (o + k)

/-- The `addHVS` fold of the chunk values. -/
def foldValsK16 (P : List ℕ) (s0 s1 s2 : ℕ) : List (ℕ × HV) → HV
  | [] => hvZero
  | [(_, R)] => R
  | (_, R) :: b :: rest => addHVS P s0 s1 s2 R (foldValsK16 P s0 s1 s2 (b :: rest))

private theorem fold_eq_vals (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) :
    ∀ (cks : List (ℕ × HV)) (o : ℕ), ChunksAreK16 P i2 s0 s1 s2 n cks o →
      g3FoldK16 P i2 s0 s1 s2 n (cks.map Prod.fst) o = foldValsK16 P s0 s1 s2 cks
  | [], _, _ => rfl
  | [(k, R)], o, h => by simpa [ChunksAreK16, g3FoldK16, foldValsK16] using h.1
  | (k, R) :: b :: rest, o, h => by
    have ih := fold_eq_vals P i2 s0 s1 s2 n (b :: rest) (o + k) h.2
    simp only [List.map_cons] at ih ⊢
    simp only [g3FoldK16, foldValsK16, h.1]
    rw [ih]

/-- What the kernel checks besides the chunk values: one outermost `g3` node, the cut covers its
matrices with nonempty chunks, and the piece check passes with the folded value. -/
def chunkCheckK16 (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ) (F shL shR x : ℕ)
    (cks : List (ℕ × HV)) : Bool :=
  ((g3Nodes e).length == 1) && !cks.isEmpty && cks.all (fun p => decide (0 < p.1)) &&
    ((cks.map Prod.fst).sum == (g3Node e).2.2.2.length) &&
    bindFExScaledK16R c P i2 e ks F shL shR x
      (evalFExSK16G P i2 (F * (c.n1 * c.n2)) (F * c.n2) F
        (foldValsK16 P (F * (c.n1 * c.n2)) (F * c.n2) F cks) e)

theorem bindFExScaledK16_of_chunks (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) (cks : List (ℕ × HV))
    (hc : ChunksAreK16 P i2 (F * (c.n1 * c.n2)) (F * c.n2) F (g3Node e) cks 0)
    (hk : chunkCheckK16 c P i2 e ks F shL shR x cks = true) :
    bindFExScaledK16 c P i2 e ks F shL shR x = true := by
  simp only [chunkCheckK16, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨h1, hne⟩, hpos⟩, hsum⟩, hR⟩ := hk
  rw [← bindFExScaledK16R_eval]
  have hG := g3HVSK16_eq_fold P i2 (F * (c.n1 * c.n2)) (F * c.n2) F (g3Node e) (cks.map Prod.fst)
    (by simpa using hne) (by simpa using hpos) hsum
  rw [fold_eq_vals P i2 _ _ _ (g3Node e) cks 0 hc] at hG
  rw [evalFExSK16_eq_G P i2 _ _ _ _ e ?_]
  · exact hR
  intro n hn
  obtain ⟨n0, hn0⟩ := List.length_eq_one_iff.1 h1
  have : g3Node e = n0 := by simp [g3Node, hn0]
  rw [hn0, List.mem_singleton] at hn
  subst hn
  rw [← this]
  exact hG

/-- Equality of homogenised values as a `Bool`, for kernel checks. -/
def hvBEq (a b : HV) : Bool :=
  a.v == b.v && a.ks == b.ks && a.d0 == b.d0 && a.d1 == b.d1 && a.d2 == b.d2

theorem eq_of_hvBEq {a b : HV} (h : hvBEq a b = true) : a = b := by
  obtain ⟨v, ks, d0, d1, d2⟩ := a
  obtain ⟨v', ks', d0', d1', d2'⟩ := b
  simp only [hvBEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-! ## A chunk with only its own table rows and Legendre entries -/

theorem term_tables (x y : HV) (xtab xtab' ytab ytab' : List (List ℤ)) (M : List (List ℤ)) (h : HV)
    (hx : xtab.getD (M.length - 1) [] = xtab'.getD (M.length - 1) [])
    (hy : ytab.getD (maxRowLen M - 1) [] = ytab'.getD (maxRowLen M - 1) []) :
    g3TermK16 x y xtab ytab M h = g3TermK16 x y xtab' ytab' M h := by
  simp only [g3TermK16, bindNat_eq, hx, hy]

theorem loop_tables (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab xtab' ytab ytab' : List (List ℤ)) :
    ∀ (Ms : List (List (List ℤ))) (hs : List HV),
      (∀ M ∈ Ms, xtab.getD (M.length - 1) [] = xtab'.getD (M.length - 1) [] ∧
        ytab.getD (maxRowLen M - 1) [] = ytab'.getD (maxRowLen M - 1) []) →
      g3HVSK16.loop P s0 s1 s2 x y xtab ytab Ms hs = g3HVSK16.loop P s0 s1 s2 x y xtab' ytab' Ms hs
  | [], _, _ => by simp only [g3HVSK16.loop]
  | [_], [], _ => by simp only [g3HVSK16.loop]
  | _ :: _ :: _, [], _ => by simp only [g3HVSK16.loop]
  | [M], h :: hs, hM => by
    rw [loop_single, loop_single, term_tables _ _ _ _ _ _ _ _ (hM M (by simp)).1 (hM M (by simp)).2]
  | M :: M' :: rest, h :: hs, hM => by
    rw [loop_cons, loop_cons, term_tables _ _ _ _ _ _ _ _ (hM M (by simp)).1 (hM M (by simp)).2,
      loop_tables P s0 s1 s2 x y xtab xtab' ytab ytab' (M' :: rest) hs
        (fun N hN => hM N (List.mem_cons_of_mem _ hN))]

private theorem liftPowsS_go_take (P : List ℕ) (s0 s1 s2 : ℕ) (x : HV) (ps : ℤ) :
    ∀ (k k' : ℕ) (cur : List ℤ) (p : ℤ), k ≤ k' →
      liftPowsS.go s0 s1 s2 x ps cur p k = (liftPowsS.go s0 s1 s2 x ps cur p k').take k
  | 0, _, _, _, _ => by simp [liftPowsS.go]
  | k + 1, 0, _, _, h => absurd h (by omega)
  | k + 1, k' + 1, cur, p, h => by
    simp only [liftPowsS.go, bindListInt_eq, bindInt_eq, List.take_succ_cons]
    rw [liftPowsS_go_take P s0 s1 s2 x ps k k' _ _ (by omega)]

theorem liftPowsS_getD (P : List ℕ) (s0 s1 s2 : ℕ) (x : HV) {j m m' : ℕ} (hm : j ≤ m)
    (hm' : j ≤ m') :
    (liftPowsS P s0 s1 s2 x m).getD j [] = (liftPowsS P s0 s1 s2 x m').getD j [] := by
  have key : ∀ a b, j ≤ a → a ≤ b →
      (liftPowsS P s0 s1 s2 x a).getD j [] = (liftPowsS P s0 s1 s2 x b).getD j [] := by
    intro a b ha hab
    simp only [liftPowsS, bindInt_eq]
    rw [liftPowsS_go_take P s0 s1 s2 x _ a b _ _ hab, ← List.take_succ_cons]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    simp only [show j < a + 1 by omega, ↓reduceIte]
  rcases le_total m m' with h | h
  · exact key m m' hm h
  · exact (key m' m hm' h).symm

private theorem le_foldl_max {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init
  | [], init => by simp
  | b :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max init (f b))
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha

theorem length_le_maxMatRow {Ms : List (List (List ℤ))} {M : List (List ℤ)} (h : M ∈ Ms) :
    M.length ≤ maxMatRow Ms := (le_foldl_max List.length Ms 0).2 M h

theorem maxRowLen_le_maxMatCol {Ms : List (List (List ℤ))} {M : List (List ℤ)} (h : M ∈ Ms) :
    maxRowLen M ≤ maxMatCol Ms := (le_foldl_max maxRowLen Ms 0).2 M h

/-- The Legendre entries `o, …, o + k - 1` of `legListHVSK16 … nr`, computed alone. -/
def legSliceHVSK16 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr o k : ℕ) : List HV :=
  if nr ≤ 1 then
    ((if nr = 0 then [] else [⟨1, [], 0, 0, 0⟩] : List HV).drop o).take k
  else
    bindHV (smulHV (-1) (mulHV x y)) fun nxy =>
    bindHV (addHVS P s0 s1 s2 z nxy) fun a =>
    bindHV (mulHV a a) fun a2 =>
    bindHV (smulHV (-1) (mulHV x x)) fun nxx =>
    bindHV (addHVS P s0 s1 s2 ⟨1, [], 0, 0, 0⟩ nxx) fun ox =>
    bindHV (smulHV (-1) (mulHV y y)) fun nyy =>
    bindHV (addHVS P s0 s1 s2 ⟨1, [], 0, 0, 0⟩ nyy) fun oy =>
    bindHV (mulHV ox oy) fun b =>
    bindNat ((nr - 1) / 2) fun maxM =>
    bindListHV (powsHV a2 maxM) fun pa =>
    bindListHV (powsHV b maxM) fun pb =>
      (List.range' o (min k (nr - o))).map fun k =>
        if k = 0 then ⟨1, [], 0, 0, 0⟩
        else if k = 1 then a
        else
          let (d2p, cs) := legDataK16 k
          bindListHV (homMonsHV pa pb (k / 2)) fun mons =>
          bindShape (maxShape mons) fun ks d0 d1 d2 =>
          bindListInt (liftValsS P s0 s1 s2 ks d0 d1 d2 mons) fun vals =>
          bindHV ⟨dotInt cs vals, ks, d0, d1, d2⟩ fun h0 =>
          bindHV (if k % 2 = 1 then mulHV a h0 else h0) fun h1 =>
            if d2p = 0 then h1 else mulHV ⟨1, pow2Ks i2 d2p, 0, 0, 0⟩ h1

theorem legSliceHVSK16_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr o k : ℕ) :
    legSliceHVSK16 P i2 s0 s1 s2 x y z nr o k =
      ((legListHVSK16 P i2 s0 s1 s2 x y z nr).drop o).take k := by
  unfold legSliceHVSK16 legListHVSK16
  by_cases hnr : nr ≤ 1
  · simp only [hnr, ↓reduceIte]
  · simp only [hnr, ↓reduceIte, bindHV_eq, bindNat_eq, bindListHV_eq, ← List.map_drop,
      ← List.map_take, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one]
    congr 1
    rcases le_total k (nr - o) with h | h
    · rw [List.take_range'_of_length_ge h, min_eq_left h]
    · rw [List.take_range'_of_length_le h, min_eq_right h]

/-- Take a `g3` node apart once (the kernel then evaluates the node a single time). -/
def bindG3Node {α : Type*} (n : G3Node) (k : FEx → FEx → FEx → List (List (List ℤ)) → α) : α :=
  match n with
  | (a, b, c, d) => k a b c d

theorem bindG3Node_eq {α : Type*} (n : G3Node) (k : FEx → FEx → FEx → List (List (List ℤ)) → α) :
    bindG3Node n k = k n.1 n.2.1 n.2.2.1 n.2.2.2 := by
  rcases n with ⟨a, b, c, d⟩; rfl

/-- Force a matrix list entrywise to kernel literals before passing it to `k`. -/
def bindMats {α : Type*} : List (List (List ℤ)) → (List (List (List ℤ)) → α) → α
  | [], k => k []
  | a :: l, k => bindListListInt a fun a' => bindMats l fun l' => k (a' :: l')

theorem bindMats_eq {α : Type*} : ∀ (l : List (List (List ℤ))) (k : List (List (List ℤ)) → α),
    bindMats l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [bindMats, bindListListInt_eq, bindMats_eq]

/-- `g3ChunkK16` with only the table rows its matrices read and only its own Legendre entries. -/
def g3ChunkLocalK16 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (o k : ℕ) : HV :=
  bindG3Node n fun fx fy fz Ms0 =>
  bindMats Ms0 fun Ms =>
  bindMats ((Ms.drop o).take k) fun A =>
  bindHV (evalFExSK16 P i2 s0 s1 s2 fx) fun hx =>
  bindHV (evalFExSK16 P i2 s0 s1 s2 fy) fun hy =>
  bindHV (evalFExSK16 P i2 s0 s1 s2 fz) fun hz =>
  bindNat (maxMatRow A - 1) fun mx =>
  bindNat (maxMatCol A - 1) fun my =>
  bindListListInt (liftPowsS P s0 s1 s2 hx mx) fun xtab =>
  bindListListInt (liftPowsS P s0 s1 s2 hy my) fun ytab =>
  bindListHV (legSliceHVSK16 P i2 s0 s1 s2 hx hy hz Ms.length o k) fun hs =>
    g3HVSK16.loop P s0 s1 s2 hx hy xtab ytab A hs

theorem g3ChunkLocalK16_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (o k : ℕ) :
    g3ChunkLocalK16 P i2 s0 s1 s2 n o k = g3ChunkK16 P i2 s0 s1 s2 n o k := by
  simp only [g3ChunkLocalK16, g3ChunkK16, bindG3Node_eq, bindMats_eq, bindHV_eq, bindNat_eq,
    bindListListInt_eq, bindListHV_eq, legSliceHVSK16_eq]
  apply loop_tables
  intro M hM
  have hMs : M ∈ n.2.2.2 := List.mem_of_mem_drop (List.mem_of_mem_take hM)
  exact ⟨liftPowsS_getD P s0 s1 s2 _ (Nat.sub_le_sub_right (length_le_maxMatRow hM) 1)
      (Nat.sub_le_sub_right (length_le_maxMatRow hMs) 1),
    liftPowsS_getD P s0 s1 s2 _ (Nat.sub_le_sub_right (maxRowLen_le_maxMatCol hM) 1)
      (Nat.sub_le_sub_right (maxRowLen_le_maxMatCol hMs) 1)⟩

end D4Packing.CasePairs.T2a.FastFEx
