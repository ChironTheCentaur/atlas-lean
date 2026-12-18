/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAFastEng
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassATestE
public import Mathlib.Tactic.LinearCombination

/-!
# Soundness of the fast class A engine: the dominance rows

`symRow S s Ml i` repacks row `i` of `Ml + Mlᵀ` from digit width `S` to digit width `s`. When
`S < s`, every repacked digit fits, so the signed digit `(i, j)` of the dominance data `ddOf` is the
sum of the signed digits `(i, j)` and `(j, i)` of the stored matrix (`ddOf_Az`).
-/

@[expose] public section

open Finset

namespace SpherePackingDimensionFour.Capture

namespace FastEng

open KPack FastTab

/-- The unsigned repacked digit `j` of row `i` of `Ml + Mlᵀ`. -/
def symDig (S s i Yi Yj j : ℕ) : ℕ :=
  (Yi >>> (S * j)) % 2 ^ S + (Yj >>> (S * i)) % 2 ^ S + 2 ^ (s - 1) - 2 ^ S

lemma symAux_eq (S s i Yi : ℕ) (ys : List ℕ) (j acc : ℕ) :
    symAux S s i Yi ys j acc =
      acc + ∑ t ∈ range ys.length, symDig S s i Yi (ys.getD t 0) (j + t) * 2 ^ (s * (j + t)) := by
  induction ys generalizing j acc with
  | nil => simp [symAux]
  | cons y ys ih =>
    rw [symAux, ih, List.length_cons, sum_range_succ', Nat.shiftLeft_eq]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, symDig]
    have : ∀ t, j + 1 + t = j + (t + 1) := fun t => by omega
    simp only [this]
    ring

lemma symDig_lt (S s i Yi Yj j : ℕ) (hs : S < s) : symDig S s i Yi Yj j < 2 ^ s := by
  have h1 : (Yi >>> (S * j)) % 2 ^ S < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : (Yj >>> (S * i)) % 2 ^ S < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h3 : 2 ^ S ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  unfold symDig; omega

lemma symDig_z (S s i Yi Yj j : ℕ) (hS0 : 0 < S) (hs : S < s) :
    (symDig S s i Yi Yj j : ℤ) - 2 ^ (s - 1) = digZ S j Yi + digZ S i Yj := by
  have h3 : 2 ^ S ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS : (2 : ℤ) ^ S = 2 * 2 ^ (S - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd : ∀ Y k, (Y >>> (S * k)) % 2 ^ S = digN S k Y := fun Y k => by
    simp [digN, Nat.shiftRight_eq_div_pow]
  unfold symDig
  rw [hd, hd]
  simp only [digZ]
  push_cast [Nat.cast_sub (by omega : 2 ^ S ≤ digN S j Yi + digN S i Yj + 2 ^ (s - 1))]
  rw [hS]; ring

/-- **The repacked rows.** For `i, j` below the length of `Ml`, the signed digit `j` of
`symRow S s Ml i` is the sum of the signed digits `(i, j)` and `(j, i)` of `Ml`. -/
lemma digZ_symRow (S s : ℕ) (hS0 : 0 < S) (hs : S < s) (Ml : List ℕ) (i j : ℕ)
    (hj : j < Ml.length) :
    digZ s j (symRow S s Ml i) = digZ S j (Ml.getD i 0) + digZ S i (Ml.getD j 0) := by
  rw [symRow, symAux_eq, zero_add]
  simp only [zero_add]
  rw [digZ, digN_sum s Ml.length (fun t => symDig S s i (Ml.getD i 0) (Ml.getD t 0) t)
    (fun t _ => symDig_lt S s i _ _ t hs) j hj]
  exact symDig_z S s i _ _ j hS0 hs

/-- **The dominance data of a row.** Entry `(i, j)` of `ddOf` is the sum of the signed digits
`(i, j)` and `(j, i)` of the stored matrix. -/
lemma ddOf_Az (S s P den bL off : ℕ) (Ml V : List ℕ) (hS0 : 0 < S) (hs : S < s)
    (hl : Ml.length = 367)
    (i j : ℕ) (hi : i < 367) (hj : j < 367) :
    (ddOf S s P den bL off Ml V).Az i j = digZ S j (Ml.getD i 0) + digZ S i (Ml.getD j 0) := by
  simp only [KPack.DDData.Az, ddOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  exact digZ_symRow S s hS0 hs Ml i j (by omega)

/-! ### Values of pairs -/

@[simp] lemma val_addN (x y : NP) : (addN x y).val = x.val + y.val := by
  simp only [addN, NP.val]; push_cast; ring

@[simp] lemma val_smulZ (c : ℤ) (x : NP) : (smulZ c x).val = c * x.val := by
  cases c with
  | ofNat a => simp only [smulZ, NP.val, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc a => simp only [smulZ, NP.val, Int.negSucc_eq]; push_cast; ring

lemma val_mk (a b : ℕ) : NP.val (a, b) = (a : ℤ) - b := rfl

/-- The signed value of a code: `zzI n · 2^k` as the pair the engine adds. -/
lemma zzI_shift (n k : ℕ) :
    (if n % 2 = 0 then ((n / 2) <<< k : ℤ) else -(((n / 2) <<< k : ℕ) : ℤ)) = zzI n * 2 ^ k := by
  unfold zzI; split_ifs <;> simp [Nat.shiftLeft_eq]

/-! ### The accumulator tree -/

/-- A perfect tree of depth `d`. -/
def Perf : ℕ → Acc → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Perf d l ∧ Perf d r
  | _, _ => False

/-- The value of leaf `j`. -/
def leafV (t : Acc) (j : ℕ) : ℤ := ((Acc.toList t).getD j (0, 0)).val

lemma perf_zero (d : ℕ) : Perf d (Acc.zero d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

lemma length_toList (d : ℕ) (t : Acc) (ht : Perf d t) : (Acc.toList t).length = 2 ^ d := by
  induction d generalizing t with
  | zero => cases t with
    | leaf x => rfl
    | node l r => exact ht.elim
  | succ d ih => cases t with
    | leaf x => exact ht.elim
    | node l r => simp [Acc.toList, ih l ht.1, ih r ht.2, pow_succ]; ring

lemma leafV_zero (d j : ℕ) : leafV (Acc.zero d) j = 0 := by
  induction d generalizing j with
  | zero =>
    rcases j with _ | j <;> simp [leafV, Acc.zero, Acc.toList, NP.val]
  | succ d ih =>
    simp only [leafV, Acc.zero, Acc.toList] at ih ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append]
    have hl := length_toList d (Acc.zero d) (perf_zero d)
    split_ifs with h
    · rw [← List.getD_eq_getElem?_getD]; exact ih j
    · rw [← List.getD_eq_getElem?_getD]; exact ih _

lemma getD_append' (a b : List NP) (j : ℕ) :
    (a ++ b).getD j (0, 0) =
      if j < a.length then a.getD j (0, 0) else b.getD (j - a.length) (0, 0) := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

lemma ins_spec (x : NP) (d k : ℕ) (t : Acc) (ht : Perf d t) :
    Perf d (ins x d k t) ∧
      ∀ j, leafV (ins x d k t) j = leafV t j + if j = k % 2 ^ d then x.val else 0 := by
  induction d generalizing t with
  | zero =>
    cases t with
    | node l r => exact ht.elim
    | leaf y =>
      refine ⟨trivial, fun j => ?_⟩
      rcases j with _ | j <;> simp [ins, leafV, Acc.toList, Nat.mod_one]
  | succ d ih =>
    cases t with
    | leaf y => exact ht.elim
    | node l r =>
      have hl := length_toList d l ht.1
      have hk : k % 2 ^ (d + 1) = k % 2 ^ d + 2 ^ d * (k / 2 ^ d % 2) := Nat.mod_pow_succ
      have hkd : k % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hb : (k >>> d) % 2 = k / 2 ^ d % 2 := by rw [Nat.shiftRight_eq_div_pow]
      by_cases h0 : k / 2 ^ d % 2 = 0
      · have hbif : ((k >>> d) % 2).beq 0 = true := by rw [hb, h0]; rfl
        obtain ⟨h1, h2⟩ := ih l ht.1
        simp only [ins, hbif, Bool.cond_true]
        refine ⟨⟨h1, ht.2⟩, fun j => ?_⟩
        have hl' := length_toList d _ h1
        simp only [leafV, Acc.toList] at h2 ⊢
        rw [getD_append', getD_append', hl', hl]
        have hkk : k % 2 ^ (d + 1) = k % 2 ^ d := by rw [hk, h0]; ring
        rw [hkk]
        by_cases hj : j < 2 ^ d
        · simp only [hj, ite_true]; exact h2 j
        · have : ¬ j = k % 2 ^ d := by omega
          simp only [hj, this, ite_false, add_zero]
      · have h1' : k / 2 ^ d % 2 = 1 := by omega
        have hbif : ((k >>> d) % 2).beq 0 = false := by rw [hb, h1']; rfl
        obtain ⟨h1, h2⟩ := ih r ht.2
        simp only [ins, hbif, Bool.cond_false]
        refine ⟨⟨ht.1, h1⟩, fun j => ?_⟩
        simp only [leafV, Acc.toList] at h2 ⊢
        rw [getD_append', getD_append', hl]
        have hkk : k % 2 ^ (d + 1) = k % 2 ^ d + 2 ^ d := by rw [hk, h1']; ring
        rw [hkk]
        by_cases hj : j < 2 ^ d
        · have : ¬ j = k % 2 ^ d + 2 ^ d := by omega
          simp only [hj, this, ite_true, ite_false, add_zero]
        · simp only [hj, ite_false]
          rw [h2 (j - 2 ^ d)]
          congr 1
          exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

/-- The contribution `∑ c·[j = k mod 512]` of the keys of `u`. -/
def keyHit (u : SV) (j : ℕ) : ℤ := (u.map fun x => if j = x.1 % 512 then x.2 else 0).sum

lemma route_spec (W : NP) (u : SV) (t : Acc) (ht : Perf 9 t) :
    Perf 9 (route W u t) ∧ ∀ j, leafV (route W u t) j = leafV t j + keyHit u j * W.val := by
  induction u generalizing t with
  | nil => exact ⟨ht, fun j => by simp [route, keyHit]⟩
  | cons x us ih =>
    obtain ⟨k, c⟩ := x
    obtain ⟨h1, h2⟩ := ins_spec (smulZ c W) 9 k t ht
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, fun j => ?_⟩
    simp only [route]
    rw [h4, h2, show (2 : ℕ) ^ 9 = 512 from rfl]
    simp only [keyHit, List.map_cons, List.sum_cons, val_smulZ]
    split_ifs <;> ring

lemma foldl_route {α : Type*} (l : List α) (f : α → NP) (g : α → SV) (t : Acc) (ht : Perf 9 t) :
    Perf 9 (l.foldl (fun t a => route (f a) (g a) t) t) ∧
      ∀ j, leafV (l.foldl (fun t a => route (f a) (g a) t) t) j =
        leafV t j + (l.map fun a => keyHit (g a) j * (f a).val).sum := by
  induction l generalizing t with
  | nil => exact ⟨ht, fun j => by simp⟩
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := route_spec (f a) (g a) t ht
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, fun j => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [h4, h2]; ring

/-! ### Packs of sparse vectors -/

/-- The entries of `b2S` are rows `< 72` and free coordinates `< 66`. -/
lemma b2S_range : ∀ x ∈ b2S, x.1 < 72 ∧ x.2.1 < 66 := by decide +kernel

/-- Column `b` of the vector of key `k` (read mod `512`): the unit vector of `k` for `k < 367`,
the row `k - 367` of `2·Bst` (free coordinate `f` at column `1 + f`) otherwise. -/
def keyV (k b : ℕ) : ℤ := (if b = k % 512 then 1 else 0) +
  (b2S.map fun x => if 1 + x.2.1 = b ∧ 367 + x.1 = k % 512 then zzI x.2.2 else 0).sum

/-- Column `b` of a sparse vector. -/
def svV (u : SV) (b : ℕ) : ℤ := (u.map fun x => x.2 * keyV x.1 b).sum

/-- The pack `∑_{b < 367} f(b) 2^(S b)`. -/
def pv (S : ℕ) (f : ℕ → ℤ) : ℤ := ∑ b ∈ range 367, f b * 2 ^ (S * b)

lemma pv_add (S : ℕ) (f g : ℕ → ℤ) : pv S (fun b => f b + g b) = pv S f + pv S g := by
  simp only [pv, add_mul, sum_add_distrib]

lemma pv_smul (S : ℕ) (c : ℤ) (f : ℕ → ℤ) : pv S (fun b => c * f b) = c * pv S f := by
  simp only [pv, mul_sum, mul_assoc]

lemma pv_listSum {α : Type*} (S : ℕ) (l : List α) (f : α → ℕ → ℤ) :
    pv S (fun b => (l.map fun a => f a b).sum) = (l.map fun a => pv S (f a)).sum := by
  induction l with
  | nil => simp [pv]
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; rw [pv_add, ih]

lemma pv_single (S k : ℕ) (hk : k < 367) :
    pv S (fun b => if b = k then 1 else 0) = 2 ^ (S * k) := by
  simp only [pv, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hk, ite_true]

/-- A list sum of indicator columns, packed. -/
lemma pv_listInd {α : Type*} (S : ℕ) (l : List α) (g : α → ℕ) (P : α → Prop) [DecidablePred P]
    (f : α → ℤ) (hg : ∀ a ∈ l, P a → g a < 367) :
    pv S (fun b => (l.map fun a => if g a = b ∧ P a then f a else 0).sum) =
      (l.map fun a => if P a then f a * 2 ^ (S * g a) else 0).sum := by
  rw [pv_listSum]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  by_cases hP : P a
  · simp only [hP, and_true, ite_true]
    have := pv_smul S (f a) (fun b => if b = g a then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [show (fun b => if g a = b then f a else 0) = (fun b => if b = g a then f a else 0) from
      funext fun b => by simp only [eq_comm]]
    rw [this, pv_single S _ (hg a ha hP)]
  · simp [hP, pv]

/-- The engine's pack of a row of `2·Bst`. -/
lemma cvPk_val (S m : ℕ) :
    (cvPk S m).val = (b2S.map fun x => if x.1 = m then zzI x.2.2 * 2 ^ (S * (1 + x.2.1))
      else 0).sum := by
  unfold cvPk
  suffices h : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : NP),
      NP.val (l.foldl (fun (acc : NP) (x : ℕ × ℕ × ℕ) => if x.1 = m then
        (if x.2.2 % 2 = 0 then (acc.1 + (x.2.2 / 2) <<< (S * (1 + x.2.1)), acc.2)
          else (acc.1, acc.2 + (x.2.2 / 2) <<< (S * (1 + x.2.1)))) else acc) acc) =
        acc.val + (l.map fun x => if x.1 = m then zzI x.2.2 * 2 ^ (S * (1 + x.2.1))
          else 0).sum by
    rw [h]; simp [NP.val]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    by_cases hx : x.1 = m
    · simp only [hx, ite_true]
      unfold zzI
      split_ifs <;> simp [NP.val, Nat.shiftLeft_eq] <;> ring
    · simp [hx]

lemma cvTab_getD (S m : ℕ) : ((cvTab S).getD m (0, 0)).val = (cvPk S m).val := by
  unfold cvTab
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hm : m < 72
  · rw [List.getElem?_range hm, Option.map_some, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rw [cvPk_val]
    simp only [Option.map_none, Option.getD_none, NP.val, Nat.cast_zero, sub_self]
    symm
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := (b2S_range x hx).1
    rw [ite_eq_right (by omega)]

lemma pv_keyV (S k : ℕ) (hk : k < 512) :
    pv S (keyV k) = if k < 367 then 2 ^ (S * k) else (cvPk S (k - 367)).val := by
  unfold keyV
  rw [show (fun b => (if b = k % 512 then (1 : ℤ) else 0) +
      (b2S.map fun x => if 1 + x.2.1 = b ∧ 367 + x.1 = k % 512 then zzI x.2.2 else 0).sum) =
      (fun b => (if b = k % 512 then (1 : ℤ) else 0) +
      (b2S.map fun x => if 1 + x.2.1 = b ∧ 367 + x.1 = k % 512 then zzI x.2.2 else 0).sum)
      from rfl, pv_add, pv_listInd S b2S (fun x => 1 + x.2.1) (fun x => 367 + x.1 = k % 512)
      (fun x => zzI x.2.2) (fun x hx _ => by have := (b2S_range x hx).2; omega)]
  rw [Nat.mod_eq_of_lt hk, cvPk_val]
  split_ifs with h
  · rw [pv_single S k h]
    have : (b2S.map fun x => if 367 + x.1 = k then zzI x.2.2 * 2 ^ (S * (1 + x.2.1)) else 0) =
        b2S.map fun _ => 0 := List.map_congr_left fun x _ => by rw [ite_eq_right (by omega)]
    rw [this]; simp
  · have h0 : pv S (fun b => if b = k then 1 else 0) = 0 := by
      simp only [pv]
      refine sum_eq_zero fun b hb => ?_
      rw [ite_eq_right (by have := mem_range.1 hb; omega)]; simp
    rw [h0, zero_add]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    exact if_congr ⟨fun h' => by omega, fun h' => by omega⟩ rfl rfl

lemma keyPk_val (S : ℕ) (cv : List NP) (hcv : cv = cvTab S) (k : ℕ) (c : ℤ) (hk : k < 512) :
    (keyPk S cv k c).val = c * pv S (keyV k) := by
  rw [pv_keyV S k hk]
  unfold keyPk
  by_cases h : k < 367
  · have hb : Nat.blt k 367 = true := by rw [Nat.blt_eq]; exact h
    rw [hb, Bool.cond_true, ite_eq_left h]
    cases c with
    | ofNat a => simp [NP.val, Nat.shiftLeft_eq]
    | negSucc a => simp [NP.val, Nat.shiftLeft_eq, Int.negSucc_eq]; ring
  · have hb : Nat.blt k 367 = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [hb, Bool.cond_false, ite_eq_right h, val_smulZ, hcv, cvTab_getD]

lemma svV_cons (x : ℕ × ℤ) (xs : SV) : svV (x :: xs) = fun b => x.2 * keyV x.1 b + svV xs b := by
  funext b; simp [svV]

lemma svPk_val (S : ℕ) (cv : List NP) (hcv : cv = cvTab S) (u : SV) (hu : ∀ x ∈ u, x.1 < 512) :
    (svPk S cv u).val = pv S (svV u) := by
  induction u with
  | nil => simp [svPk, svV, pv, NP.val]
  | cons x xs ih =>
    rw [svPk, val_addN, svV_cons, pv_add, pv_smul, keyPk_val S cv hcv _ _ (hu x (by simp)),
      ih fun y hy => hu y (by simp [hy])]

/-! ### The rows of the engine -/

/-- Expanding the rows of `2·Bst` into the rows. -/
lemma rows_fold (cvl : List NP) (l : List (ℕ × ℕ × ℕ)) (rs : List NP) :
    (l.foldl (fun rs x => rs.modify (1 + x.2.1) fun r =>
        addN r (smulZ (zzI x.2.2) (cvl.getD x.1 (0, 0)))) rs).length = rs.length ∧
    ∀ i < rs.length, ((l.foldl (fun rs x => rs.modify (1 + x.2.1) fun r =>
        addN r (smulZ (zzI x.2.2) (cvl.getD x.1 (0, 0)))) rs).getD i (0, 0)).val =
      (rs.getD i (0, 0)).val + (l.map fun x => if i = 1 + x.2.1 then
        zzI x.2.2 * (cvl.getD x.1 (0, 0)).val else 0).sum := by
  induction l generalizing rs with
  | nil => exact ⟨rfl, fun i _ => by simp⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (rs.modify (1 + x.2.1) fun r =>
        addN r (smulZ (zzI x.2.2) (cvl.getD x.1 (0, 0))))
    simp only [List.foldl_cons, List.length_modify] at h1 h2 ⊢
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, List.map_cons, List.sum_cons]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hi,
      Option.map_eq_map, Option.map_some, Option.getD_some]
    by_cases h : 1 + x.2.1 = i
    · simp only [h, ite_true, val_addN, val_smulZ]; ring
    · simp only [h, ite_false, show ¬ i = 1 + x.2.1 from fun h' => h h'.symm]; ring

/-- The coefficient of a sparse vector in row `i` after the expansion. -/
lemma svV_eq_hits (u : SV) (i : ℕ) :
    svV u i = keyHit u i + (b2S.map fun x => if i = 1 + x.2.1 then
      zzI x.2.2 * keyHit u (367 + x.1) else 0).sum := by
  induction u with
  | nil => simp [svV, keyHit]
  | cons y ys ih =>
    rw [svV_cons]
    simp only at ih ⊢
    rw [ih]
    simp only [keyHit, List.map_cons, List.sum_cons, keyV]
    have : ∀ x : ℕ × ℕ × ℕ, (if i = 1 + x.2.1 then zzI x.2.2 *
        ((if 367 + x.1 = y.1 % 512 then y.2 else 0) +
          (ys.map fun z => if 367 + x.1 = z.1 % 512 then z.2 else 0).sum) else 0) =
        y.2 * (if 1 + x.2.1 = i ∧ 367 + x.1 = y.1 % 512 then zzI x.2.2 else 0) +
        (if i = 1 + x.2.1 then zzI x.2.2 *
          (ys.map fun z => if 367 + x.1 = z.1 % 512 then z.2 else 0).sum else 0) := by
      intro x
      by_cases h1 : i = 1 + x.2.1 <;> by_cases h2 : 367 + x.1 = y.1 % 512 <;>
        simp [h1, h2, eq_comm]
      ring
    rw [List.map_congr_left fun x _ => this x, List.sum_map_add, List.sum_map_mul_left]
    split_ifs <;> ring

/-- A list of groups `(u, W)` contributes `∑ keyHit u j · W` to leaf `j`; after the expansion
row `i` gets `∑ svV u i · W`. -/
lemma hits_expand {α : Type*} (l : List α) (u : α → SV) (w : α → ℤ) (i : ℕ) :
    (l.map fun a => keyHit (u a) i * w a).sum + (b2S.map fun x => if i = 1 + x.2.1 then
      zzI x.2.2 * (l.map fun a => keyHit (u a) (367 + x.1) * w a).sum else 0).sum =
      (l.map fun a => svV (u a) i * w a).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, svV_eq_hits]
    have : ∀ x : ℕ × ℕ × ℕ, (if i = 1 + x.2.1 then zzI x.2.2 *
        (keyHit (u a) (367 + x.1) * w a + (as.map fun a => keyHit (u a) (367 + x.1) * w a).sum)
        else 0) = (if i = 1 + x.2.1 then zzI x.2.2 * keyHit (u a) (367 + x.1) else 0) * w a +
        (if i = 1 + x.2.1 then zzI x.2.2 *
          (as.map fun a => keyHit (u a) (367 + x.1) * w a).sum else 0) := by
      intro x; split_ifs <;> ring
    rw [List.map_congr_left fun x _ => this x, List.sum_map_add, List.sum_map_mul_right]
    ring

/-- **The rows of the engine.** Row `i < 367` of `rowsOfH` is `∑ svV u i · W` over the groups
`(u, W)`: the other groups, the products and the `Z̃` terms of target rows `[lo, hi)`. -/
theorem rowsOfH_row (S lo hi : ℕ) (cv : List NP) (Z : PZ) (C : SC) (E : RowEnc) :
    (rowsOfH S lo hi cv Z C E).length = 367 ∧ ∀ i < 367,
      ((rowsOfH S lo hi cv Z C E).getD i (0, 0)).val =
        ((otherGrps C E).map fun g => svV g.1 i * (svPk S cv g.2).val).sum +
        (E.pg.map fun g => svV (fsp Z g.1) i * (prodW S cv Z C.qP g.2 (0, 0)).val).sum +
        (E.zs.map fun z => svV (fsp Z z.1) i * (zWH S C.qZ lo hi E z).val).sum := by
  obtain ⟨p1, q1⟩ := foldl_route (otherGrps C E) (fun g => svPk S cv g.2) (fun g => g.1)
    (Acc.zero 9) (perf_zero 9)
  obtain ⟨p2, q2⟩ := foldl_route E.pg (fun g => prodW S cv Z C.qP g.2 (0, 0)) (fun g => fsp Z g.1)
    _ p1
  obtain ⟨p3, q3⟩ := foldl_route E.zs (fun z => zWH S C.qZ lo hi E z) (fun z => fsp Z z.1) _ p2
  have hT : accAllH S lo hi cv Z C E =
      E.zs.foldl (fun t z => route (zWH S C.qZ lo hi E z) (fsp Z z.1) t)
      (E.pg.foldl (fun t g => route (prodW S cv Z C.qP g.2 (0, 0)) (fsp Z g.1) t)
        ((otherGrps C E).foldl (fun t g => route (svPk S cv g.2) g.1 t) (Acc.zero 9))) := rfl
  have hR : rowsOfH S lo hi cv Z C E = b2S.foldl (fun rs x => rs.modify (1 + x.2.1) fun r =>
      addN r (smulZ (zzI x.2.2) ((((Acc.toList (accAllH S lo hi cv Z C E)).drop 367).take 72).getD
        x.1 (0, 0)))) ((Acc.toList (accAllH S lo hi cv Z C E)).take 367) := rfl
  have hL : (Acc.toList (accAllH S lo hi cv Z C E)).length = 512 := by
    rw [hT]; exact length_toList 9 _ p3
  have hleaf : ∀ j, leafV (accAllH S lo hi cv Z C E) j =
      ((otherGrps C E).map fun g => keyHit g.1 j * (svPk S cv g.2).val).sum +
      (E.pg.map fun g => keyHit (fsp Z g.1) j * (prodW S cv Z C.qP g.2 (0, 0)).val).sum +
      (E.zs.map fun z => keyHit (fsp Z z.1) j * (zWH S C.qZ lo hi E z).val).sum := by
    intro j; rw [hT, q3, q2, q1, leafV_zero, zero_add]
  rw [hR]
  generalize accAllH S lo hi cv Z C E = t at hL hleaf ⊢
  obtain ⟨r1, r2⟩ := rows_fold ((Acc.toList t).drop 367 |>.take 72) b2S ((Acc.toList t).take 367)
  have hlen : ((Acc.toList t).take 367).length = 367 := by simp [hL]
  refine ⟨r1.trans hlen, fun i hi3 => ?_⟩
  rw [r2 i (lt_of_lt_of_eq hi3 hlen.symm)]
  have hcv : ∀ x ∈ b2S, ((((Acc.toList t).drop 367).take 72).getD x.1 (0, 0)).val =
      leafV t (367 + x.1) := by
    intro x hx
    have := (b2S_range x hx).1
    simp only [leafV, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt this,
      List.getElem?_drop]
  have hrow : (((Acc.toList t).take 367).getD i (0, 0)).val = leafV t i := by
    simp only [leafV, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi3]
  rw [hrow, List.map_congr_left fun x hx => by rw [hcv x hx]]
  simp only [hleaf]
  rw [← hits_expand, ← hits_expand, ← hits_expand]
  have : ∀ x : ℕ × ℕ × ℕ, (if i = 1 + x.2.1 then zzI x.2.2 *
      (((otherGrps C E).map fun g => keyHit g.1 (367 + x.1) * (svPk S cv g.2).val).sum +
      (E.pg.map fun g => keyHit (fsp Z g.1) (367 + x.1) * (prodW S cv Z C.qP g.2 (0, 0)).val).sum +
      (E.zs.map fun z => keyHit (fsp Z z.1) (367 + x.1) * (zWH S C.qZ lo hi E z).val).sum)
      else 0) =
      (if i = 1 + x.2.1 then zzI x.2.2 *
        ((otherGrps C E).map fun g => keyHit g.1 (367 + x.1) * (svPk S cv g.2).val).sum else 0) +
      (if i = 1 + x.2.1 then zzI x.2.2 *
        (E.pg.map fun g => keyHit (fsp Z g.1) (367 + x.1) *
          (prodW S cv Z C.qP g.2 (0, 0)).val).sum else 0) +
      (if i = 1 + x.2.1 then zzI x.2.2 *
        (E.zs.map fun z => keyHit (fsp Z z.1) (367 + x.1) * (zWH S C.qZ lo hi E z).val).sum
        else 0) := by
    intro x; split_ifs <;> ring
  rw [List.map_congr_left fun x _ => this x, List.sum_map_add, List.sum_map_add]
  ring

/-! ### The weights of the products -/

lemma nbeq_false {a b : ℕ} (h : a ≠ b) : a.beq b = false := by
  cases hh : a.beq b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

lemma prodW_val (S : ℕ) (cv : List NP) (Z : PZ) (q : ℕ) (l : List (ℕ × ℕ)) (acc : NP) :
    (prodW S cv Z q l acc).val =
      acc.val + (l.map fun x => -(zzI x.2 * q) * (svPk S cv (fsp Z x.1)).val).sum := by
  induction l generalizing acc with
  | nil => simp [prodW]
  | cons x xs ih =>
    obtain ⟨b, m⟩ := x
    simp only [prodW, List.map_cons, List.sum_cons]
    rw [ih]
    by_cases hm : m % 2 = 0
    · have hb : (m % 2).beq 0 = true := by rw [hm]; rfl
      rw [show zzI m = ((m / 2 : ℕ) : ℤ) by simp [zzI, hm]]
      simp only [hb, Bool.cond_true, NP.val]; push_cast; ring
    · have hb : (m % 2).beq 0 = false := nbeq_false hm
      rw [show zzI m = -((m / 2 : ℕ) : ℤ) by simp [zzI, hm]]
      simp only [hb, Bool.cond_false, NP.val]; push_cast; ring

/-! ### The weights of the `Z̃` terms -/

/-- The diagonal code of a `Z̃` row: the entry at slot `1` (the last one), else `d`. -/
def diagOf : List ℕ → List ℕ → ℕ → ℕ
  | z :: zs, s :: ss, d => if s = 1 then diagOf zs ss z else diagOf zs ss d
  | _, _, d => d

/-- The segment of a `Z̃` row, as a number: `∑ 2 zzI(z) 2^(S (s - 2))` over slots `s ≥ 2`. -/
def segP (S : ℕ) : List ℕ → List ℕ → ℤ
  | z :: zs, s :: ss => (if 2 ≤ s then zzI z * 2 ^ (S * (s - 2) + 1) else 0) + segP S zs ss
  | _, _ => 0

/-- The segment of a `Z̃` row, as columns, starting at column `base`. -/
def segF : List ℕ → List ℕ → ℕ → ℕ → ℤ
  | z :: zs, s :: ss, base, b =>
    (if 2 ≤ s ∧ b = base + (s - 2) then 2 * zzI z else 0) + segF zs ss base b
  | _, _, _, _ => 0

lemma segRow_spec (S : ℕ) (zs ss : List ℕ) (acc : NP) (d : ℕ) :
    (segRow S zs ss acc d).2 = diagOf zs ss d ∧
      (segRow S zs ss acc d).1.val = acc.val + segP S zs ss := by
  induction zs generalizing ss acc d with
  | nil => cases ss <;> simp [segRow, diagOf, segP]
  | cons z zs ih =>
    cases ss with
    | nil => simp [segRow, diagOf, segP]
    | cons s ss =>
      by_cases h0 : s = 0
      · subst h0
        have := ih ss acc d
        simp only [segRow, Nat.beq_refl, Bool.cond_true, diagOf, segP]
        refine ⟨this.1, ?_⟩; rw [this.2]; simp
      · by_cases h1 : s = 1
        · subst h1
          have := ih ss acc z
          have hb : (1 : ℕ).beq 0 = false := rfl
          simp only [segRow, hb, Nat.beq_refl, Bool.cond_true, Bool.cond_false, diagOf, ite_true,
              segP]
          refine ⟨this.1, ?_⟩; rw [this.2]; simp
        · have hb0 : s.beq 0 = false := nbeq_false h0
          have hb1 : s.beq 1 = false := nbeq_false h1
          have h2 : 2 ≤ s := by omega
          simp only [segRow, hb0, hb1, Bool.cond_false, diagOf, h1, ite_false, segP, h2, ite_true]
          by_cases hz : z % 2 = 0
          · have hzb : (z % 2).beq 0 = true := by rw [hz]; rfl
            have := ih ss ((acc.1 + (z >>> 1) <<< (S * (s - 2) + 1), acc.2)) d
            simp only [hzb, Bool.cond_true]
            refine ⟨this.1, ?_⟩; rw [this.2]
            simp only [NP.val, zzI, hz, ite_true, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
              pow_one]
            push_cast; ring
          · have hzb : (z % 2).beq 0 = false := nbeq_false hz
            have := ih ss ((acc.1, acc.2 + (z >>> 1) <<< (S * (s - 2) + 1))) d
            simp only [hzb, Bool.cond_false]
            refine ⟨this.1, ?_⟩; rw [this.2]
            simp only [NP.val, zzI, hz, ite_false, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
              pow_one]
            push_cast; ring

lemma pv_segF (S : ℕ) (zs ss : List ℕ) (base : ℕ)
    (hpos : ∀ s ∈ ss, 2 ≤ s → base + (s - 2) < 367) :
    pv S (segF zs ss base) = segP S zs ss * 2 ^ (S * base) := by
  induction zs generalizing ss with
  | nil => cases ss <;> simp [segF, segP, pv]
  | cons z zs ih =>
    cases ss with
    | nil => simp [segF, segP, pv]
    | cons s ss =>
      have e : segF (z :: zs) (s :: ss) base = fun b =>
          (if 2 ≤ s ∧ b = base + (s - 2) then 2 * zzI z else 0) + segF zs ss base b := rfl
      rw [e, pv_add, ih ss fun s' hs' => hpos s' (by simp [hs']), segP]
      by_cases h2 : 2 ≤ s
      · have hp := hpos s (by simp) h2
        have : (fun b => if 2 ≤ s ∧ b = base + (s - 2) then 2 * zzI z else 0) =
            fun b => (2 * zzI z) * (if b = base + (s - 2) then 1 else 0) := by
          funext b; simp [h2]
        rw [this, pv_smul, pv_single S _ hp, ite_eq_left h2, pow_succ, Nat.mul_add, pow_add]
        ring
      · have : (fun b => if 2 ≤ s ∧ b = base + (s - 2) then 2 * zzI z else 0) = fun _ => 0 := by
          funext b; simp [h2]
        rw [this, ite_eq_right h2]; simp [pv]

/-- The `Z̃` rows of target rows `[lo, hi)`, as columns. -/
def zF (lo hi : ℕ) : List (List ℕ) → List (List ℕ) → List ℕ → ℕ → ℤ
  | r :: rs, s :: ss, p :: ps, b =>
    (if lo ≤ p ∧ p < hi then segF r s (rowBase p) b + (if b = 67 + p then zzI (diagOf r s 0)
      else 0) else 0) + zF lo hi rs ss ps b
  | _, _, _, _ => 0

/-- The segment part of `zRowsH`. -/
def zA (S lo hi : ℕ) : List (List ℕ) → List (List ℕ) → List ℕ → ℤ
  | r :: rs, s :: ss, p :: ps =>
    (if lo ≤ p ∧ p < hi then segP S r s * 2 ^ (S * rowBase p) else 0) + zA S lo hi rs ss ps
  | _, _, _ => 0

/-- The diagonal part of `zRowsH`. -/
def zD (S lo hi : ℕ) : List (List ℕ) → List (List ℕ) → List ℕ → ℤ
  | r :: rs, s :: ss, p :: ps =>
    (if lo ≤ p ∧ p < hi then zzI (diagOf r s 0) * 2 ^ (S * p) else 0) + zD S lo hi rs ss ps
  | _, _, _ => 0

lemma zRowsH_spec (S lo hi : ℕ) (rs ss : List (List ℕ)) (ps : List ℕ) (acc dg : NP) :
    (zRowsH S lo hi rs ss ps acc dg).1.val = acc.val + zA S lo hi rs ss ps ∧
      (zRowsH S lo hi rs ss ps acc dg).2.val = dg.val + zD S lo hi rs ss ps := by
  induction rs generalizing ss ps acc dg with
  | nil => simp [zRowsH, zA, zD]
  | cons r rs ih =>
    cases ss with
    | nil => simp [zRowsH, zA, zD]
    | cons s ss =>
      cases ps with
      | nil => simp [zRowsH, zA, zD]
      | cons p ps =>
        by_cases hin : lo ≤ p ∧ p < hi
        · have hb1 : Nat.blt p lo = false := by
            rw [← Bool.not_eq_true, Nat.blt_eq]; omega
          have hb2 : Nat.blt p hi = true := by rw [Nat.blt_eq]; exact hin.2
          obtain ⟨g1, g2⟩ := segRow_spec S r s (0, 0) 0
          simp only [zRowsH, hb1, hb2, Bool.not_true, Bool.or_false, Bool.cond_false, zA, zD, hin,
            and_self, ite_true]
          rw [(ih ss ps _ _).1, (ih ss ps _ _).2]
          refine ⟨?_, ?_⟩
          · simp only [NP.val, Nat.shiftLeft_eq] at g2 ⊢
            push_cast
            have : ((segRow S r s (0, 0) 0).1.1 : ℤ) - (segRow S r s (0, 0) 0).1.2 =
                segP S r s := by rw [g2]; simp
            linear_combination (2 : ℤ) ^ (S * rowBase p) * this
          · rw [g1]
            by_cases hd : diagOf r s 0 % 2 = 0
            · have hdb : (diagOf r s 0 % 2).beq 0 = true := by rw [hd]; rfl
              rw [show zzI (diagOf r s 0) = ((diagOf r s 0 / 2 : ℕ) : ℤ) by simp [zzI, hd]]
              simp only [hdb, Bool.cond_true, NP.val, Nat.shiftLeft_eq]; push_cast; ring
            · have hdb : (diagOf r s 0 % 2).beq 0 = false := nbeq_false hd
              rw [show zzI (diagOf r s 0) = -((diagOf r s 0 / 2 : ℕ) : ℤ) by simp [zzI, hd]]
              simp only [hdb, Bool.cond_false, NP.val, Nat.shiftLeft_eq]; push_cast; ring
        · have hb : (Nat.blt p lo || !Nat.blt p hi) = true := by
            by_cases h : p < lo
            · have : Nat.blt p lo = true := by rw [Nat.blt_eq]; exact h
              rw [this, Bool.true_or]
            · have : Nat.blt p hi = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
              rw [this, Bool.not_false, Bool.or_true]
          simp only [zRowsH, hb, Bool.cond_true, zA, zD, hin, ite_false, zero_add]
          exact ih ss ps acc dg

/-- The rows of a `Z̃` term stay inside the columns of their target row: the diagonal is
`67 + p` and the segment is `[rowBase p, rowBase (p + 1))`, with `p < 24`. -/
def RowsIn : List (List ℕ) → List ℕ → Prop
  | s :: ss, p :: ps => (p < 24 ∧ ∀ x ∈ s, 2 ≤ x → rowBase p + (x - 2) < rowBase (p + 1)) ∧
      RowsIn ss ps
  | _, _ => True

lemma rowBase_le : ∀ a < 24, rowBase (a + 1) ≤ 367 := by decide

lemma pv_zF (S lo hi : ℕ) (rs ss : List (List ℕ)) (ps : List ℕ) (hin : RowsIn ss ps) :
    pv S (zF lo hi rs ss ps) = zA S lo hi rs ss ps + zD S lo hi rs ss ps * 2 ^ (S * 67) := by
  induction rs generalizing ss ps with
  | nil => simp [zF, zA, zD, pv]
  | cons r rs ih =>
    cases ss with
    | nil => simp [zF, zA, zD, pv]
    | cons s ss =>
      cases ps with
      | nil => simp [zF, zA, zD, pv]
      | cons p ps =>
        obtain ⟨⟨hp, hs⟩, hrest⟩ := hin
        have e : zF lo hi (r :: rs) (s :: ss) (p :: ps) = fun b =>
            (if lo ≤ p ∧ p < hi then segF r s (rowBase p) b + (if b = 67 + p then
              zzI (diagOf r s 0) else 0) else 0) + zF lo hi rs ss ps b := rfl
        rw [e, pv_add, ih ss ps hrest, zA, zD]
        by_cases hpq : lo ≤ p ∧ p < hi
        · simp only [hpq, and_self, ite_true]
          rw [pv_add, pv_segF S r s (rowBase p)
            (fun x hx h2 => by have := hs x hx h2; have := rowBase_le p hp; omega)]
          have : (fun b => if b = 67 + p then zzI (diagOf r s 0) else 0) =
              fun b => zzI (diagOf r s 0) * (if b = 67 + p then 1 else 0) := by
            funext b; split_ifs <;> simp
          rw [this, pv_smul, pv_single S _ (by omega), mul_add, pow_add]
          ring
        · simp only [hpq, ite_false]
          simp [pv]

/-- **The weight of a `Z̃` term.** -/
lemma zWH_val (S q lo hi : ℕ) (E : RowEnc) (z : ℕ × ℕ × ℕ)
    (hin : RowsIn (slotL.getD z.2.1 []) (g0Tab.getD z.2.1 [])) :
    (zWH S q lo hi E z).val = pv S (fun b => -(q : ℤ) *
      zF lo hi (E.zt.getD z.2.2 []) (slotL.getD z.2.1 []) (g0Tab.getD z.2.1 []) b) := by
  rw [pv_smul, pv_zF S lo hi _ _ _ hin]
  obtain ⟨h1, h2⟩ := zRowsH_spec S lo hi (E.zt.getD z.2.2 []) (slotL.getD z.2.1 [])
    (g0Tab.getD z.2.1 []) (0, 0) (0, 0)
  simp only [zWH, NP.val, Nat.shiftLeft_eq] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  linear_combination (-(q : ℤ)) * h1 + (-(q : ℤ) * 2 ^ (S * 67)) * h2

end FastEng

end SpherePackingDimensionFour.Capture
