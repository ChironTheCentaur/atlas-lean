/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinRoot

/-!
# Root binding for large layouts

`bindLo` reads the packed root tensor back field by field (`dig F Q m` for every `m`) and adds the
offset `2 ^ (F - 1)` to every field by Horner evaluation of a constant list. Both cost the kernel
time and memory quadratic in the number `N` of fields; at `N = 23 · 23 · 11` (the near certificates
of the Jaswal reduction, whose pair test carries the cap credits) they no longer fit in memory.

`bindLoD` is the same test with both steps done in `O(N log N)`: the offset is
`2 ^ (F - 1) · rep N F` (`hz_replicate`), and the fields are read by halving the packed number
(`digs`, `digs_eq`). `bindLoD_bindLo` shows that it implies `bindLo`, and `Terms.acceptsD` is
`Terms.accepts` with `bindLoD` in place of `bindLo` (`Terms.acceptsD_accepts`).
-/

@[expose] public section

namespace PackedBernstein

open Finset

/-- The first `n` fields of `Q`, `F` bits wide, read by halving `Q` (at most `d` levels; past
them, field by field). -/
def digs (F : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, n, Q => (List.range n).map (dig F Q)
  | d + 1, n, Q => if n ≤ 1 then (List.range n).map (dig F Q) else
      digs F d (n / 2) (Q % 2 ^ (F * (n / 2))) ++ digs F d (n - n / 2) (Q / 2 ^ (F * (n / 2)))

theorem dig_mod {F Q h m : ℕ} (hm : m < h) : dig F (Q % 2 ^ (F * h)) m = dig F Q m := by
  unfold dig
  have e : 2 ^ (F * h) = 2 ^ (F * m) * 2 ^ (F * (h - m)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hm.le]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (Nat.le_mul_of_pos_right F (by omega))

theorem dig_div {F Q h m : ℕ} : dig F (Q / 2 ^ (F * h)) m = dig F Q (h + m) := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← mul_add]

theorem digs_eq (F : ℕ) : ∀ d n Q, digs F d n Q = (List.range n).map (dig F Q)
  | 0, _, _ => rfl
  | d + 1, n, Q => by
    rw [digs]
    split_ifs with hn
    · rfl
    rw [digs_eq F d, digs_eq F d]
    have e : n = n / 2 + (n - n / 2) := by omega
    conv_rhs => rw [e, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun m hm => dig_mod (List.mem_range.1 hm)
    · refine List.map_congr_left fun m _ => ?_
      simp only [Function.comp]
      exact dig_div

theorem hz_replicate (b v : ℤ) : ∀ n, hz b (List.replicate n v) = v * ∑ i ∈ range n, b ^ i
  | 0 => by simp [hz]
  | n + 1 => by
    rw [List.replicate_succ, hz, hz_replicate b v n, sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    ring

theorem rep_eq {F : ℕ} (hF : 0 < F) (n : ℕ) :
    (rep n F : ℤ) = ∑ i ∈ range n, ((2 ^ F : ℕ) : ℤ) ^ i := by
  have h1 : 1 ≤ 2 ^ F := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ F := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) hF
  have hS : ((∑ i ∈ range n, (2 ^ F) ^ i : ℕ) : ℤ) * ((2 ^ F - 1 : ℕ) : ℤ) =
      ((2 ^ (F * n) - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [geom_sum_mul, pow_mul]
  have hS' : (∑ i ∈ range n, (2 ^ F) ^ i) * (2 ^ F - 1) = 2 ^ (F * n) - 1 := by
    exact_mod_cast hS
  rw [rep, ← hS', Nat.mul_div_cancel _ (by omega)]
  push_cast
  rfl

/-- `Terms.packed`, with the offset computed in closed form. -/
def Terms.packedD (c : Cfg) (F : ℕ) (B : List Term) : ℤ :=
  (B.map fun t => t.1 * hz ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) t.2.1 *
      hz ((2 ^ (F * c.n2) : ℕ) : ℤ) t.2.2.1 * hz ((2 ^ F : ℕ) : ℤ) t.2.2.2).sum +
    ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)

theorem Terms.packedD_eq (c : Cfg) {F : ℕ} (hF : 0 < F) (B : List Term) :
    Terms.packedD c F B = Terms.packed c F B := by
  rw [Terms.packedD, Terms.packed, hz_replicate, rep_eq hF]

/-- `bindLo`, with the fields of the packed root tensor read by halving. -/
def bindLoD (c : Cfg) (x k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((2 ^ (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    ((List.range c.N).zip (digs F 16 c.N (Terms.packedD c F B).toNat)).all fun p =>
      decide (((c.field x p.1 : ℤ) - c.O) * ((2 ^ k : ℕ) : ℤ) + ((2 ^ (F - 1) : ℕ) : ℤ) ≤
        (p.2 : ℤ))

theorem all_zip_map {α β : Type*} (P : α × β → Bool) (g : α → β) :
    ∀ L : List α, (L.zip (L.map g)).all P = L.all fun m => P (m, g m)
  | [] => rfl
  | a :: L => by simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_map P g L]

theorem bindLoD_bindLo {c : Cfg} {x k F : ℕ} {B : List Term} (h : bindLoD c x k F B = true) :
    bindLo c x k F B = true := by
  simp only [bindLoD, bindLo, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hB, hF⟩, hall⟩ := h
  refine ⟨⟨hB, hF⟩, ?_⟩
  rw [Terms.packedD_eq c hF, digs_eq, all_zip_map] at hall
  exact hall

/-- `Terms.accepts` with `bindLoD` in place of `bindLo`. -/
def Terms.acceptsD (c : Cfg) (t : Tree) (x y kp kg FP FG : ℕ) (a b e : Axis) (P G : List Term) :
    Bool :=
  decide c.Good && a.ok && b.ok && e.ok && Terms.short a b e P && Terms.short a b e G &&
    Terms.fits c (Terms.homT a b e P) && Terms.fits c (Terms.homT a b e G) && c.okB x &&
    c.okB y && bindLoD c x kp FP (Terms.conv c (Terms.homT a b e P)) &&
    bindUp c y kg FG (Terms.conv c (Terms.homT a b e G)) && check c t x y

theorem Terms.acceptsD_accepts {c : Cfg} {t : Tree} {x y kp kg FP FG : ℕ} {a b e : Axis}
    {P G : List Term} (h : Terms.acceptsD c t x y kp kg FP FG a b e P G = true) :
    Terms.accepts c t x y kp kg FP FG a b e P G = true := by
  simp only [Terms.acceptsD, Terms.accepts, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, bindLoD_bindLo h11⟩, h12⟩,
    h13⟩

end PackedBernstein
