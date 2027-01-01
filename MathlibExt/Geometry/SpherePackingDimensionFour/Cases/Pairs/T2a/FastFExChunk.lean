/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx16Chunk
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx16Chunk
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFEx
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastFExPieces
import all MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastHom
import all MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHom

/-!
# Chunked evaluation of the strict `g3` node (`k <= 15` engine)

The same chunking as `FastFEx16Chunk`, for the piece check `bindFExScaled` of the `k <= 15` engine
(`evalFExS`, `g3HVS`, `legListHVS`): each declaration of `FastFEx16Chunk` that names the `k = 16`
engine is repeated here with the `k <= 15` names (the two engines' definitions are the same text up to
those names; a repeated lemma whose name does not name the engine gets the suffix `_k15`). The engine-free lemmas (`addHVS_assoc`, `loop_eq_loopChunks`, `g3Node`, `hvBEq`, ...) are
used from `FastFEx16Chunk` as they are. Nothing here changes an existing definition.
-/

@[expose] public section

namespace D4Packing.CasePairs.T2a.FastFEx

open PackedBernstein PackedBernstein.Hom D4Packing.CasePairs.T2a.FastHom
open D4Packing.CasePairs.T2a.FastFExPieces

/-- One term of the `g3` loop (`bil(M, x, y) * h`, or `0` for an empty matrix). -/
def g3Term (x y : HV) (xtab ytab : List (List ℤ)) (M : List (List ℤ)) (h : HV) : HV :=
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

theorem loop_single_k15 (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (M : List (List ℤ)) (h : HV) (hs : List HV) :
    g3HVS.loop P s0 s1 s2 x y xtab ytab [M] (h :: hs) = g3Term x y xtab ytab M h := by
  simp only [g3HVS.loop, g3Term]

theorem loop_cons_k15 (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (M M' : List (List ℤ)) (rest : List (List (List ℤ))) (h : HV) (hs : List HV) :
    g3HVS.loop P s0 s1 s2 x y xtab ytab (M :: M' :: rest) (h :: hs) =
      addHVS P s0 s1 s2 (g3Term x y xtab ytab M h)
        (g3HVS.loop P s0 s1 s2 x y xtab ytab (M' :: rest) hs) := by
  simp only [g3HVS.loop, g3Term, bindHV_eq, bindNat_eq]
  split_ifs <;> simp only [bindShape_eq, bindListInt_eq]

theorem loop_append_k15 (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (B : List (List (List ℤ))) (hB : B ≠ []) (hsB : List HV) :
    ∀ (A : List (List (List ℤ))) (hsA : List HV), A ≠ [] → hsA.length = A.length →
      g3HVS.loop P s0 s1 s2 x y xtab ytab (A ++ B) (hsA ++ hsB) =
        addHVS P s0 s1 s2 (g3HVS.loop P s0 s1 s2 x y xtab ytab A hsA)
          (g3HVS.loop P s0 s1 s2 x y xtab ytab B hsB)
  | [], _, hA, _ => absurd rfl hA
  | [_], [], _, hl => by simp at hl
  | _ :: _ :: _, [], _, hl => by simp at hl
  | [M], h :: hsA, _, hl => by
    obtain ⟨M', rest, rfl⟩ := List.exists_cons_of_ne_nil hB
    have : hsA = [] := by simpa using hl
    subst this
    simp only [List.cons_append, List.nil_append]
    rw [loop_cons_k15, loop_single_k15]
  | M :: M2 :: A', h :: hsA, _, hl => by
    have hl' : hsA.length = (M2 :: A').length := by simpa using hl
    have ih := loop_append_k15 P s0 s1 s2 x y xtab ytab B hB hsB (M2 :: A') hsA (by simp) hl'
    simp only [List.cons_append] at ih ⊢
    rw [loop_cons_k15, ih, loop_cons_k15, addHVS_assoc]

/-- The fold of the loops over chunks of lengths `cs`, starting at offset `o`. -/
def loopChunks_k15 (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (Ms : List (List (List ℤ))) (hs : List HV) : List ℕ → ℕ → HV
  | [], _ => hvZero
  | [n], o => g3HVS.loop P s0 s1 s2 x y xtab ytab ((Ms.drop o).take n) ((hs.drop o).take n)
  | n :: m :: cs, o =>
    addHVS P s0 s1 s2
      (g3HVS.loop P s0 s1 s2 x y xtab ytab ((Ms.drop o).take n) ((hs.drop o).take n))
      (loopChunks_k15 P s0 s1 s2 x y xtab ytab Ms hs (m :: cs) (o + n))

theorem loop_eq_loopChunks_k15 (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab ytab : List (List ℤ))
    (Ms : List (List (List ℤ))) (hs : List HV) (hlen : hs.length = Ms.length) :
    ∀ (cs : List ℕ) (o : ℕ), cs ≠ [] → (∀ n ∈ cs, 0 < n) → o + cs.sum = Ms.length →
      g3HVS.loop P s0 s1 s2 x y xtab ytab (Ms.drop o) (hs.drop o) =
        loopChunks_k15 P s0 s1 s2 x y xtab ytab Ms hs cs o
  | [], _, h, _, _ => absurd rfl h
  | [n], o, _, _, hsum => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    simp only [loopChunks_k15]
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  | n :: m :: cs, o, _, hpos, hsum => by
    simp only [List.sum_cons] at hsum
    have hn : 0 < n := hpos n (by simp)
    have hm : 0 < m := hpos m (by simp)
    have ih := loop_eq_loopChunks_k15 P s0 s1 s2 x y xtab ytab Ms hs hlen (m :: cs) (o + n) (by simp)
      (fun k hk => hpos k (List.mem_cons_of_mem _ hk)) (by simp only [List.sum_cons]; omega)
    simp only [loopChunks_k15]
    have eM : Ms.drop o = (Ms.drop o).take n ++ Ms.drop (o + n) := by
      rw [← List.drop_drop, List.take_append_drop]
    have eH : hs.drop o = (hs.drop o).take n ++ hs.drop (o + n) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [← ih]
    conv_lhs => rw [eM, eH]
    rw [loop_append_k15]
    · rw [← List.length_pos_iff_ne_nil]; simp; omega
    · rw [← List.length_pos_iff_ne_nil]; simp; omega
    · simp; omega

/-! ## `g3HVS` as a fold over chunks -/

theorem legListHVS_length (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr : ℕ) :
    (legListHVS P i2 s0 s1 s2 x y z nr).length = nr := by
  unfold legListHVS
  split_ifs with h1 h0
  · simp [h0]
  · simp; omega
  · simp only [bindHV_eq, bindNat_eq, bindListHV_eq, List.length_map, List.length_range]

theorem g3HVS_eq_loop (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV)
    (Ms : List (List (List ℤ))) :
    g3HVS P i2 s0 s1 s2 x y z Ms =
      g3HVS.loop P s0 s1 s2 x y (liftPowsS P s0 s1 s2 x (maxMatRow Ms - 1))
        (liftPowsS P s0 s1 s2 y (maxMatCol Ms - 1)) Ms
        (legListHVS P i2 s0 s1 s2 x y z Ms.length) := by
  simp only [g3HVS, bindNat_eq, bindListListInt_eq, bindListHV_eq]

/-- The value of the `g3` loop of node `n` over the matrices `o, …, o + k - 1` (with the node's
full power tables and Legendre list). -/
def g3Chunk (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (o k : ℕ) : HV :=
  bindHV (evalFExS P i2 s0 s1 s2 n.1) fun hx =>
  bindHV (evalFExS P i2 s0 s1 s2 n.2.1) fun hy =>
  bindHV (evalFExS P i2 s0 s1 s2 n.2.2.1) fun hz =>
  bindListListInt (liftPowsS P s0 s1 s2 hx (maxMatRow n.2.2.2 - 1)) fun xtab =>
  bindListListInt (liftPowsS P s0 s1 s2 hy (maxMatCol n.2.2.2 - 1)) fun ytab =>
  bindListHV (legListHVS P i2 s0 s1 s2 hx hy hz n.2.2.2.length) fun hs =>
    g3HVS.loop P s0 s1 s2 hx hy xtab ytab ((n.2.2.2.drop o).take k) ((hs.drop o).take k)

/-- The `addHVS` fold of chunk values, chunk lengths `cs`, from offset `o`. -/
def g3Fold (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) : List ℕ → ℕ → HV
  | [], _ => hvZero
  | [k], o => g3Chunk P i2 s0 s1 s2 n o k
  | k :: m :: cs, o =>
    addHVS P s0 s1 s2 (g3Chunk P i2 s0 s1 s2 n o k) (g3Fold P i2 s0 s1 s2 n (m :: cs) (o + k))

private theorem loopChunks_eq_fold_k15 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) :
    ∀ (cs : List ℕ) (o : ℕ),
      loopChunks_k15 P s0 s1 s2 (evalFExS P i2 s0 s1 s2 n.1) (evalFExS P i2 s0 s1 s2 n.2.1)
        (liftPowsS P s0 s1 s2 (evalFExS P i2 s0 s1 s2 n.1) (maxMatRow n.2.2.2 - 1))
        (liftPowsS P s0 s1 s2 (evalFExS P i2 s0 s1 s2 n.2.1) (maxMatCol n.2.2.2 - 1)) n.2.2.2
        (legListHVS P i2 s0 s1 s2 (evalFExS P i2 s0 s1 s2 n.1)
          (evalFExS P i2 s0 s1 s2 n.2.1) (evalFExS P i2 s0 s1 s2 n.2.2.1) n.2.2.2.length)
        cs o = g3Fold P i2 s0 s1 s2 n cs o
  | [], _ => rfl
  | [k], o => by
    simp only [loopChunks_k15, g3Fold, g3Chunk, bindHV_eq, bindListListInt_eq, bindListHV_eq]
  | k :: m :: cs, o => by
    simp only [loopChunks_k15, g3Fold]
    rw [loopChunks_eq_fold_k15 P i2 s0 s1 s2 n (m :: cs) (o + k)]
    simp only [g3Chunk, bindHV_eq, bindListListInt_eq, bindListHV_eq]

/-- The `g3` node's value is the fold of its chunk values, for any cut of its matrices into
consecutive nonempty chunks. -/
theorem g3HVS_eq_fold (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (cs : List ℕ)
    (hne : cs ≠ []) (hpos : ∀ k ∈ cs, 0 < k) (hsum : cs.sum = n.2.2.2.length) :
    g3HVS P i2 s0 s1 s2 (evalFExS P i2 s0 s1 s2 n.1) (evalFExS P i2 s0 s1 s2 n.2.1)
      (evalFExS P i2 s0 s1 s2 n.2.2.1) n.2.2.2 = g3Fold P i2 s0 s1 s2 n cs 0 := by
  rw [g3HVS_eq_loop, ← loopChunks_eq_fold_k15, ← loop_eq_loopChunks_k15 _ _ _ _ _ _ _ _ _ _
    (legListHVS_length ..) cs 0 hne hpos (by omega)]
  simp only [List.drop_zero]

/-- `evalFExS` with every outermost `g3` node valued `G`. -/
def evalFExSG (P : List ℕ) (i2 s0 s1 s2 : ℕ) (G : HV) : FEx → HV
  | .add a b =>
    bindHV (evalFExSG P i2 s0 s1 s2 G a) fun ha =>
    bindHV (evalFExSG P i2 s0 s1 s2 G b) fun hb =>
      addHVS P s0 s1 s2 ha hb
  | .mul a b =>
    bindHV (evalFExSG P i2 s0 s1 s2 G a) fun ha =>
    bindHV (evalFExSG P i2 s0 s1 s2 G b) fun hb =>
      mulHV ha hb
  | .smul n a => bindHV (evalFExSG P i2 s0 s1 s2 G a) fun ha => smulHV n ha
  | .g3 _ _ _ _ => G
  | .c n ks => evalFExS P i2 s0 s1 s2 (.c n ks)
  | .v i => evalFExS P i2 s0 s1 s2 (.v i)
  | .poly x cs => evalFExS P i2 s0 s1 s2 (.poly x cs)

theorem evalFExS_eq_G (P : List ℕ) (i2 s0 s1 s2 : ℕ) (G : HV) : ∀ (e : FEx),
    (∀ n ∈ g3Nodes e, g3HVS P i2 s0 s1 s2 (evalFExS P i2 s0 s1 s2 n.1)
      (evalFExS P i2 s0 s1 s2 n.2.1) (evalFExS P i2 s0 s1 s2 n.2.2.1) n.2.2.2 = G) →
    evalFExS P i2 s0 s1 s2 e = evalFExSG P i2 s0 s1 s2 G e
  | .c _ _, _ => rfl
  | .v _, _ => rfl
  | .poly _ _, _ => rfl
  | .add a b, h => by
    have ha := evalFExS_eq_G P i2 s0 s1 s2 G a fun n hn => h n (by simp [g3Nodes, hn])
    have hb := evalFExS_eq_G P i2 s0 s1 s2 G b fun n hn => h n (by simp [g3Nodes, hn])
    simp only [evalFExS, evalFExSG, ha, hb]
  | .mul a b, h => by
    have ha := evalFExS_eq_G P i2 s0 s1 s2 G a fun n hn => h n (by simp [g3Nodes, hn])
    have hb := evalFExS_eq_G P i2 s0 s1 s2 G b fun n hn => h n (by simp [g3Nodes, hn])
    simp only [evalFExS, evalFExSG, ha, hb]
  | .smul _ a, h => by
    have ha := evalFExS_eq_G P i2 s0 s1 s2 G a fun n hn => h n (by simpa [g3Nodes] using hn)
    simp only [evalFExS, evalFExSG, ha]
  | .g3 x y z Ms, h => by
    have := h (x, y, z, Ms) (by simp [g3Nodes])
    simp only [evalFExS, evalFExSG, bindHV_eq]
    exact this

/-- `bindFExScaled` with the packed value of the piece supplied as `R`. -/
def bindFExScaledR (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) (R : HV) : Bool :=
  bindNat (c.n0 - 1) fun d0 =>
  bindNat (c.n1 - 1) fun d1 =>
  bindNat (c.n2 - 1) fun d2 =>
  bindNat (F - 1) fun fm1 =>
  bindNat c.N fun N =>
  bindHV (evalFEx1 P i2 e) fun A =>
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

theorem bindFExScaledR_eval (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) :
    bindFExScaledR c P i2 e ks F shL shR x (evalFExS P i2 (F * (c.n1 * c.n2)) (F * c.n2) F e) =
      bindFExScaled c P i2 e ks F shL shR x := by
  simp only [bindFExScaledR, bindFExScaled, bindNat_eq, bindHV_eq]

/-- The chunk lengths and values of a cut: chunk `j` starts where chunk `j - 1` ends. -/
def ChunksAre (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) : List (ℕ × HV) → ℕ → Prop
  | [], _ => True
  | (k, R) :: rest, o => g3Chunk P i2 s0 s1 s2 n o k = R ∧ ChunksAre P i2 s0 s1 s2 n rest (o + k)

/-- The `addHVS` fold of the chunk values. -/
def foldVals (P : List ℕ) (s0 s1 s2 : ℕ) : List (ℕ × HV) → HV
  | [] => hvZero
  | [(_, R)] => R
  | (_, R) :: b :: rest => addHVS P s0 s1 s2 R (foldVals P s0 s1 s2 (b :: rest))

private theorem fold_eq_vals_k15 (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) :
    ∀ (cks : List (ℕ × HV)) (o : ℕ), ChunksAre P i2 s0 s1 s2 n cks o →
      g3Fold P i2 s0 s1 s2 n (cks.map Prod.fst) o = foldVals P s0 s1 s2 cks
  | [], _, _ => rfl
  | [(k, R)], o, h => by simpa [ChunksAre, g3Fold, foldVals] using h.1
  | (k, R) :: b :: rest, o, h => by
    have ih := fold_eq_vals_k15 P i2 s0 s1 s2 n (b :: rest) (o + k) h.2
    simp only [List.map_cons] at ih ⊢
    simp only [g3Fold, foldVals, h.1]
    rw [ih]

/-- What the kernel checks besides the chunk values: one outermost `g3` node, the cut covers its
matrices with nonempty chunks, and the piece check passes with the folded value. -/
def chunkCheck (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ) (F shL shR x : ℕ)
    (cks : List (ℕ × HV)) : Bool :=
  ((g3Nodes e).length == 1) && !cks.isEmpty && cks.all (fun p => decide (0 < p.1)) &&
    ((cks.map Prod.fst).sum == (g3Node e).2.2.2.length) &&
    bindFExScaledR c P i2 e ks F shL shR x
      (evalFExSG P i2 (F * (c.n1 * c.n2)) (F * c.n2) F
        (foldVals P (F * (c.n1 * c.n2)) (F * c.n2) F cks) e)

theorem bindFExScaled_of_chunks (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) (cks : List (ℕ × HV))
    (hc : ChunksAre P i2 (F * (c.n1 * c.n2)) (F * c.n2) F (g3Node e) cks 0)
    (hk : chunkCheck c P i2 e ks F shL shR x cks = true) :
    bindFExScaled c P i2 e ks F shL shR x = true := by
  simp only [chunkCheck, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨h1, hne⟩, hpos⟩, hsum⟩, hR⟩ := hk
  rw [← bindFExScaledR_eval]
  have hG := g3HVS_eq_fold P i2 (F * (c.n1 * c.n2)) (F * c.n2) F (g3Node e) (cks.map Prod.fst)
    (by simpa using hne) (by simpa using hpos) hsum
  rw [fold_eq_vals_k15 P i2 _ _ _ (g3Node e) cks 0 hc] at hG
  rw [evalFExS_eq_G P i2 _ _ _ _ e ?_]
  · exact hR
  intro n hn
  obtain ⟨n0, hn0⟩ := List.length_eq_one_iff.1 h1
  have : g3Node e = n0 := by simp [g3Node, hn0]
  rw [hn0, List.mem_singleton] at hn
  subst hn
  rw [← this]
  exact hG

theorem term_tables_k15 (x y : HV) (xtab xtab' ytab ytab' : List (List ℤ)) (M : List (List ℤ)) (h : HV)
    (hx : xtab.getD (M.length - 1) [] = xtab'.getD (M.length - 1) [])
    (hy : ytab.getD (maxRowLen M - 1) [] = ytab'.getD (maxRowLen M - 1) []) :
    g3Term x y xtab ytab M h = g3Term x y xtab' ytab' M h := by
  simp only [g3Term, bindNat_eq, hx, hy]

theorem loop_tables_k15 (P : List ℕ) (s0 s1 s2 : ℕ) (x y : HV) (xtab xtab' ytab ytab' : List (List ℤ)) :
    ∀ (Ms : List (List (List ℤ))) (hs : List HV),
      (∀ M ∈ Ms, xtab.getD (M.length - 1) [] = xtab'.getD (M.length - 1) [] ∧
        ytab.getD (maxRowLen M - 1) [] = ytab'.getD (maxRowLen M - 1) []) →
      g3HVS.loop P s0 s1 s2 x y xtab ytab Ms hs = g3HVS.loop P s0 s1 s2 x y xtab' ytab' Ms hs
  | [], _, _ => by simp only [g3HVS.loop]
  | [_], [], _ => by simp only [g3HVS.loop]
  | _ :: _ :: _, [], _ => by simp only [g3HVS.loop]
  | [M], h :: hs, hM => by
    rw [loop_single_k15, loop_single_k15, term_tables_k15 _ _ _ _ _ _ _ _ (hM M (by simp)).1 (hM M (by simp)).2]
  | M :: M' :: rest, h :: hs, hM => by
    rw [loop_cons_k15, loop_cons_k15, term_tables_k15 _ _ _ _ _ _ _ _ (hM M (by simp)).1 (hM M (by simp)).2,
      loop_tables_k15 P s0 s1 s2 x y xtab xtab' ytab ytab' (M' :: rest) hs
        (fun N hN => hM N (List.mem_cons_of_mem _ hN))]

/-- The Legendre entries `o, …, o + k - 1` of `legListHVS … nr`, computed alone. -/
def legSliceHVS (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr o k : ℕ) : List HV :=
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
          let (d2p, cs) := legData k
          bindListHV (homMonsHV pa pb (k / 2)) fun mons =>
          bindShape (maxShape mons) fun ks d0 d1 d2 =>
          bindListInt (liftValsS P s0 s1 s2 ks d0 d1 d2 mons) fun vals =>
          bindHV ⟨dotInt cs vals, ks, d0, d1, d2⟩ fun h0 =>
          bindHV (if k % 2 = 1 then mulHV a h0 else h0) fun h1 =>
            if d2p = 0 then h1 else mulHV ⟨1, pow2Ks i2 d2p, 0, 0, 0⟩ h1

theorem legSliceHVS_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) (x y z : HV) (nr o k : ℕ) :
    legSliceHVS P i2 s0 s1 s2 x y z nr o k =
      ((legListHVS P i2 s0 s1 s2 x y z nr).drop o).take k := by
  unfold legSliceHVS legListHVS
  by_cases hnr : nr ≤ 1
  · simp only [hnr, ↓reduceIte]
  · simp only [hnr, ↓reduceIte, bindHV_eq, bindNat_eq, bindListHV_eq, ← List.map_drop,
      ← List.map_take, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one]
    congr 1
    rcases le_total k (nr - o) with h | h
    · rw [List.take_range'_of_length_ge h, min_eq_left h]
    · rw [List.take_range'_of_length_le h, min_eq_right h]

/-- `g3Chunk` with only the table rows its matrices read and only its own Legendre entries. -/
def g3ChunkLocal (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (o k : ℕ) : HV :=
  bindG3Node n fun fx fy fz Ms0 =>
  bindMats Ms0 fun Ms =>
  bindMats ((Ms.drop o).take k) fun A =>
  bindHV (evalFExS P i2 s0 s1 s2 fx) fun hx =>
  bindHV (evalFExS P i2 s0 s1 s2 fy) fun hy =>
  bindHV (evalFExS P i2 s0 s1 s2 fz) fun hz =>
  bindNat (maxMatRow A - 1) fun mx =>
  bindNat (maxMatCol A - 1) fun my =>
  bindListListInt (liftPowsS P s0 s1 s2 hx mx) fun xtab =>
  bindListListInt (liftPowsS P s0 s1 s2 hy my) fun ytab =>
  bindListHV (legSliceHVS P i2 s0 s1 s2 hx hy hz Ms.length o k) fun hs =>
    g3HVS.loop P s0 s1 s2 hx hy xtab ytab A hs

theorem g3ChunkLocal_eq (P : List ℕ) (i2 s0 s1 s2 : ℕ) (n : G3Node) (o k : ℕ) :
    g3ChunkLocal P i2 s0 s1 s2 n o k = g3Chunk P i2 s0 s1 s2 n o k := by
  simp only [g3ChunkLocal, g3Chunk, bindG3Node_eq, bindMats_eq, bindHV_eq, bindNat_eq,
    bindListListInt_eq, bindListHV_eq, legSliceHVS_eq]
  apply loop_tables_k15
  intro M hM
  have hMs : M ∈ n.2.2.2 := List.mem_of_mem_drop (List.mem_of_mem_take hM)
  exact ⟨liftPowsS_getD P s0 s1 s2 _ (Nat.sub_le_sub_right (length_le_maxMatRow hM) 1)
      (Nat.sub_le_sub_right (length_le_maxMatRow hMs) 1),
    liftPowsS_getD P s0 s1 s2 _ (Nat.sub_le_sub_right (maxRowLen_le_maxMatCol hM) 1)
      (Nat.sub_le_sub_right (maxRowLen_le_maxMatCol hMs) 1)⟩

end D4Packing.CasePairs.T2a.FastFEx
