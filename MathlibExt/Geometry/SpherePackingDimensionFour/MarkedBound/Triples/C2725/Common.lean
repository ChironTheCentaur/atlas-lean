/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHom

/-!
# Shared lemmas for the generated triple charts of the Jaswal file 27-25

The generated chart modules (`Triples/C2725/T…/`) bind the pieces of a triple row with `bindH`,
run the packed Bernstein engine on the summed root and conclude with `sound_pieces`. Three cheap
helpers are kept here:

* `check_node`: the engine on a node from its two halves, so a big tree is checked in pieces that
  each start from their own literal data;
* `sumOKD`, `okBD`: the root-sum and range tests of `sound_pieces` read the packed numbers once by
  halving (`digs`) and compare in `ℕ`, instead of extracting each field of a huge number by a
  division (`Cfg.field`), which costs the kernel time and memory quadratic in the size;
* `sum_pieces_eq`: the sum over the pieces as `sound_pieces` states it, as a sum over a list.
-/

@[expose] public section

namespace D4Packing.C2725

open PackedBernstein PackedBernstein.Hom

theorem check_node {c : Cfg} {a : Nat} {l r : Tree} {x y x0 y0 x1 y1 : Nat}
    (h0 : halve c a 0 false x = x0) (h0' : halve c a 0 true y = y0)
    (h1 : halve c a 1 false x = x1) (h1' : halve c a 1 true y = y1)
    (hl : check c l x0 y0 = true) (hr : check c r x1 y1 = true) :
    check c (.node a l r) x y = true := by
  simp [check, h0, h0', h1, h1', hl, hr]

/-- The elementwise sum of lists of length `n`. -/
def lsum (n : ℕ) (L : List (List ℕ)) : List ℕ :=
  L.foldr (fun a acc => List.zipWith (· + ·) a acc) (List.replicate n 0)

theorem lsum_getD {n : ℕ} :
    ∀ (L : List (List ℕ)), (∀ a ∈ L, a.length = n) → ∀ m, m < n →
      (lsum n L).getD m 0 = (L.map fun a => a.getD m 0).sum
  | [], _, m, hm => by simp [lsum, List.getD_eq_getElem?_getD, hm]
  | a :: L, hL, m, hm => by
    have ha := hL a (by simp)
    have ih := lsum_getD L (fun b hb => hL b (by simp [hb])) m hm
    have hlen : (lsum n L).length = n := by
      clear ih
      induction L with
      | nil => simp [lsum]
      | cons b L ihL =>
        simp only [lsum, List.foldr_cons, List.length_zipWith] at ihL ⊢
        rw [hL b (by simp), ihL (fun c hc => hL c (by rcases List.mem_cons.1 hc with h | h <;> simp [h]))]
        simp
    simp only [lsum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, ← ih]
    simp only [lsum] at hlen
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < (List.foldr
      (fun a acc => List.zipWith (· + ·) a acc) (List.replicate n 0) L).length by omega),
      List.getElem?_eq_getElem (show m < a.length by omega)]

/-- `sumOK`, read by halving and compared in `ℕ`: field `m` of `x` plus `k · O_P` is at most the
sum of the fields `m` of the pieces' roots plus `O` (`k` the number of pieces). -/
def sumOKD (c cP : Cfg) (x : ℕ) (xs : List ℕ) : Bool :=
  ((digs c.W 16 c.N x).zip (lsum c.N (xs.map (digs cP.W 16 c.N)))).all fun p =>
    Nat.ble (p.1 + xs.length * cP.O) (p.2 + c.O)

theorem sum_sub_const (f : ℕ → ℕ) (O : ℕ) : ∀ xs : List ℕ,
    (xs.map fun xi => (f xi : ℤ) - O).sum = ((xs.map f).sum : ℤ) - xs.length * O
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_sub_const f O l]
    push_cast; ring

theorem sumOKD_sumOK {c cP : Cfg} {x : ℕ} {xs : List ℕ} (h : sumOKD c cP x xs = true) :
    sumOK c cP x xs = true := by
  have hlen : (digs c.W 16 c.N x).length = c.N := by simp [digs_eq]
  have hL : ∀ a ∈ xs.map (digs cP.W 16 c.N), a.length = c.N := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; simp [digs_eq]
  have hlen2 : (lsum c.N (xs.map (digs cP.W 16 c.N))).length = c.N := by
    clear h
    induction xs with
    | nil => simp [lsum]
    | cons b L ih =>
      simp only [List.map_cons, lsum, List.foldr_cons, List.length_zipWith] at ih ⊢
      rw [ih (fun a ha => hL a (by simp_all))]
      simp [digs_eq]
  simp only [sumOKD, List.all_eq_true] at h
  simp only [sumOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro m hm
  have hmem : ((digs c.W 16 c.N x)[m]'(by omega),
      (lsum c.N (xs.map (digs cP.W 16 c.N)))[m]'(by omega)) ∈
      (digs c.W 16 c.N x).zip (lsum c.N (xs.map (digs cP.W 16 c.N))) := by
    rw [List.mem_iff_getElem]
    exact ⟨m, by simp [hlen, hlen2, hm], by simp⟩
  have hb := Nat.le_of_ble_eq_true (h _ hmem)
  have e1 : (digs c.W 16 c.N x)[m]'(by omega) = c.field x m := by
    simp [digs_eq, Cfg.field, dig]
  have e2 : (lsum c.N (xs.map (digs cP.W 16 c.N)))[m]'(by omega) =
      (xs.map fun xi => cP.field xi m).sum := by
    have := lsum_getD _ hL m hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    rw [this, List.map_map]
    congr 1
    refine List.map_congr_left fun xi _ => ?_
    simp [digs_eq, Cfg.field, dig, List.getD_eq_getElem?_getD, hm]
  rw [e1, e2] at hb
  rw [sum_sub_const]
  have : ((c.field x m + xs.length * cP.O : ℕ) : ℤ) ≤ ((xs.map fun xi => cP.field xi m).sum + c.O : ℕ) :=
    by exact_mod_cast hb
  have hc : (((xs.map fun xi => cP.field xi m).sum : ℕ) : ℤ) =
      (xs.map fun xi => (cP.field xi m : ℤ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  push_cast at this
  rw [← Nat.cast_list_sum] at this
  linarith

/-- The top four bits of every one of `n` fields of width `w`. -/
def maskTop (w n : ℕ) : ℕ := rep n w * (15 <<< (w - 4))

theorem lt_of_land_top {w a : ℕ} (hw : 4 ≤ w) (ha : a < 2 ^ w) (h : a &&& (15 <<< (w - 4)) = 0) :
    a < 2 ^ (w - 4) := by
  apply Nat.lt_pow_two_of_testBit
  intro r hr
  by_cases hrw : r < w
  · have h1 := congrArg (fun y => y.testBit r) h
    simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft] at h1
    have h15 : (15 : ℕ).testBit (r - (w - 4)) = true :=
      (show ∀ k < 4, (15 : ℕ).testBit k = true by decide) _ (by omega)
    simpa [hr, h15] using h1
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem fld_lt_of_mask {w n x : ℕ} (hw : 4 ≤ w) (h : x &&& maskTop w n = 0) {i : ℕ} (hi : i < n) :
    fld w x i < 2 ^ (w - 4) := by
  have hK : 15 <<< (w - 4) < 2 ^ w := by
    rw [Nat.shiftLeft_eq]
    calc 15 * 2 ^ (w - 4) < 16 * 2 ^ (w - 4) := by have := Nat.one_le_two_pow (n := w - 4); omega
      _ = 2 ^ w := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hM : maskTop w n = pk w (fun _ => 15 <<< (w - 4)) n := by
    rw [maskTop, rep_eq_pk (by omega), pk, pk, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h0 := congrArg (fun y => fld w y i) h
  simp only [fld_land, hM, fld_pk (fun _ _ => hK), hi, ↓reduceIte] at h0
  exact lt_of_land_top hw (fld_lt x i) (by simpa [fld] using h0)

/-- `sumOK` with one packed addition: the pieces' roots have empty top four bits in every field
(so at most 16 of them add without carries), and the fields of their sum are compared, in `ℕ`,
with those of `x`. -/
def sumOKP (c cP : Cfg) (x : ℕ) (xs : List ℕ) : Bool :=
  decide (4 ≤ cP.W) && decide (xs.length ≤ 16) &&
    xs.all (fun xi => decide (xi < 2 ^ (cP.W * c.N)) && (xi &&& maskTop cP.W c.N) == 0) &&
    ((digs c.W 16 c.N x).zip (digs cP.W 16 c.N xs.sum)).all fun p =>
      Nat.ble (p.1 + xs.length * cP.O) (p.2 + c.O)

theorem list_sum_eq_range (xs : List ℕ) :
    xs.sum = ∑ j ∈ Finset.range xs.length, xs.getD j 0 := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem sumOKP_sumOK {c cP : Cfg} {x : ℕ} {xs : List ℕ} (h : sumOKP c cP x xs = true) :
    sumOK c cP x xs = true := by
  simp only [sumOKP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hlen⟩, hxs⟩, hcmp⟩ := h
  have hw0 : 0 < cP.W := by omega
  set g : ℕ → ℕ := fun j => xs.getD j 0
  have hmem : ∀ j < xs.length, g j ∈ xs := fun j hj => by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hg : ∀ j < xs.length, g j < 2 ^ (cP.W * c.N) := fun j hj => (hxs _ (hmem j hj)).1
  have hb : ∀ j < xs.length, ∀ i < c.N, fld cP.W (g j) i < 2 ^ (cP.W - 4) := fun j hj i hi =>
    fld_lt_of_mask hw (hxs _ (hmem j hj)).2 hi
  have hsum : ∀ i < c.N, ∑ j ∈ Finset.range xs.length, fld cP.W (g j) i < 2 ^ cP.W := by
    intro i hi
    calc ∑ j ∈ Finset.range xs.length, fld cP.W (g j) i
        ≤ ∑ _j ∈ Finset.range xs.length, (2 ^ (cP.W - 4) - 1) :=
          Finset.sum_le_sum fun j hj => by have := hb j (Finset.mem_range.1 hj) i hi; omega
      _ = xs.length * (2 ^ (cP.W - 4) - 1) := by simp
      _ ≤ 16 * (2 ^ (cP.W - 4) - 1) := Nat.mul_le_mul_right _ hlen
      _ < 2 ^ cP.W := by
          have e : 2 ^ cP.W = 16 * 2 ^ (cP.W - 4) := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
          have := Nat.one_le_two_pow (n := cP.W - 4)
          rw [e]; omega
  obtain ⟨hF, -⟩ := fld_sum hw0 g xs.length hg hsum
  have hS : ∀ i < c.N, cP.field xs.sum i = (xs.map fun xi => cP.field xi i).sum := by
    intro i hi
    have e1 : cP.field xs.sum i = fld cP.W xs.sum i := rfl
    rw [e1, list_sum_eq_range, hF i, list_sum_eq_range, List.length_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp [g, Cfg.field, fld, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  simp only [sumOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro m hm
  have hmem2 : (dig c.W x m, dig cP.W xs.sum m) ∈
      (digs c.W 16 c.N x).zip (digs cP.W 16 c.N xs.sum) := by
    rw [digs_eq, digs_eq, List.mem_iff_getElem]
    exact ⟨m, by simp [hm], by simp⟩
  have hble := Nat.le_of_ble_eq_true (hcmp _ hmem2)
  have e2 : dig cP.W xs.sum m = (xs.map fun xi => cP.field xi m).sum := by
    rw [← hS m hm]; rfl
  have e3 : dig c.W x m = c.field x m := rfl
  rw [e2, e3] at hble
  rw [sum_sub_const]
  have : ((c.field x m + xs.length * cP.O : ℕ) : ℤ) ≤
      ((xs.map fun xi => cP.field xi m).sum + c.O : ℕ) := by exact_mod_cast hble
  push_cast at this
  rw [← Nat.cast_list_sum] at this
  linarith

/-- `okB`, read by halving. -/
def okBD (c : Cfg) (x : ℕ) : Bool :=
  decide (x < 2 ^ (c.W * c.N)) && (digs c.W 16 c.N x).all fun f => Nat.ble f (2 ^ (c.B + 1))

theorem okBD_okB {c : Cfg} {x : ℕ} (h : okBD c x = true) : c.okB x = true := by
  simp only [okBD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, digs_eq, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  simp only [Cfg.okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨h.1, fun i hi => Nat.le_of_ble_eq_true (by simpa [dig, fld] using h.2 i hi)⟩

/-- `bindUp`, read by halving and compared in `ℕ`. -/
def bindUpD (c : Cfg) (y k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((2 ^ (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    ((digs F 16 c.N (Terms.packed c F B).toNat).zip (digs c.W 16 c.N y)).all fun p =>
      Nat.ble (p.1 + c.O * 2 ^ k) (p.2 * 2 ^ k + 2 ^ (F - 1))

theorem bindUpD_bindUp {c : Cfg} {y k F : ℕ} {B : List Term} (h : bindUpD c y k F B = true) :
    bindUp c y k F B = true := by
  simp only [bindUpD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [bindUp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨h1, h2⟩, fun m hm => ?_⟩
  have hmem : (dig F (Terms.packed c F B).toNat m, dig c.W y m) ∈
      (digs F 16 c.N (Terms.packed c F B).toNat).zip (digs c.W 16 c.N y) := by
    rw [digs_eq, digs_eq, List.mem_iff_getElem]
    exact ⟨m, by simp [hm], by simp⟩
  have hb := Nat.le_of_ble_eq_true (h3 _ hmem)
  have e : dig c.W y m = c.field y m := by simp [dig, Cfg.field]
  rw [e] at hb
  have : ((dig F (Terms.packed c F B).toNat m + c.O * 2 ^ k : ℕ) : ℤ) ≤
      ((c.field y m * 2 ^ k + 2 ^ (F - 1) : ℕ) : ℤ) := by exact_mod_cast hb
  push_cast at this ⊢
  linarith

/-- The sum of the pieces as `sound_pieces` states it. -/
theorem sum_pieces_eq (P : List ℕ) (z : Fin 3 → ℝ) {pcs : List (Ex × ℕ × ℕ)} {ps : List Ex}
    (h : pcs.map (·.1) = ps) : (pcs.map fun q => q.1.ev P z).sum = (ps.map (Ex.ev P z)).sum := by
  rw [← h, List.map_map]; rfl

/-- A list from its entries, given its length. -/
theorem eq_range_getD {α : Type} (l : List α) (d : α) {n : ℕ} (h : l.length = n) :
    l = (List.range n).map fun j => l.getD j d := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- `List.all` from the entries, given the length. -/
theorem all_of_getD {α : Type} (l : List α) (d : α) (p : α → Bool) {n : ℕ} (hl : l.length = n)
    (h : ∀ j < n, p (l.getD j d) = true) : l.all p = true := by
  rw [eq_range_getD l d hl, List.all_eq_true]
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  exact h j (List.mem_range.1 hj)

end D4Packing.C2725
