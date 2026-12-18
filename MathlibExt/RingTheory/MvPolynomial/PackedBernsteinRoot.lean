/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinSpec
public import MathlibExt.RingTheory.Polynomial.BernsteinConversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Root binding for the packed Bernstein engine

`PackedBernstein.check_sound_of_good` speaks about the decoded root nets of the engine. This module
ties those nets to polynomials given by integer data, so that an accepted tree becomes a sign
statement about a polynomial on the unit cube.

The polynomials are sums of products of univariate integer polynomials (coefficient lists,
constant first), one factor per coordinate: `∑ₜ cₜ · uₜ(z₀) · vₜ(z₁) · wₜ(z₂)` (`Terms.ev`). Every
polynomial of the Jaswal reduction checks has this shape before expansion, and the shape is kept
by the affine change of variables onto a box (`IPoly.hom`, one coordinate at a time).

* `IPoly`: evaluation, sum, product, powers and the homogenised affine substitution of integer
  coefficient lists, each with its evaluation lemma.
* `IPoly.bcoef n q i = ∑_{j ≤ i} i!/(i-j)! · (n-j)! · q_j`, which is `n!` times the `i`-th
  degree-`n` Bernstein coefficient of `q` (`IPoly.sum_bcoef_bernstein`).
* `Terms.rt`: the integer root tensor of a sum of products, `(n₀! n₁! n₂!)` times its Bernstein
  coefficients (`Terms.eval_bernsteinExpansion_rt`).
* `bindLo` / `bindUp`: decidable tests that the fields of a packed number, scaled by `2 ^ k`, are
  below (above) the root tensor.
* `Terms.sound`: if the engine accepts, the binding tests pass and the degrees fit the layout, then
  on the closed unit cube the polynomial `P` is `≥ 0` wherever `G` is `≥ 0`.
-/

@[expose] public section

namespace PackedBernstein

open Finset

/-! ### Integer polynomials in one variable -/

namespace IPoly

/-- Horner evaluation of a coefficient list, constant coefficient first. -/
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, s => a + s * ev p s

/-- The sum of two coefficient lists. -/
def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- A coefficient list times an integer. -/
def smul (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

/-- The product of two coefficient lists. -/
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | [a], q => smul a q
  | a :: b :: p, q => add (smul a q) (0 :: mul (b :: p) q)

/-- Powers of a coefficient list. -/
def pow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mul p (pow p n)

/-- `∑ⱼ pⱼ uʲ d^(N-j)` for a list `p` of length `N + 1`: `d ^ N · p(u / d)`. -/
def hom (u : List ℤ) (d : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => add [a * d ^ p.length] (mul u (hom u d p))

/-- `p` followed by zeros up to length `N + 1`. -/
def pad (N : ℕ) (p : List ℤ) : List ℤ := p ++ List.replicate (N + 1 - p.length) 0

@[simp] theorem ev_nil (s : ℝ) : ev [] s = 0 := rfl

@[simp] theorem ev_cons (a : ℤ) (p : List ℤ) (s : ℝ) : ev (a :: p) s = a + s * ev p s := rfl

theorem ev_add (p q : List ℤ) (s : ℝ) : ev (add p q) s = ev p s + ev q s := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, ev_cons, ih, Int.cast_add]; ring

theorem ev_smul (c : ℤ) (p : List ℤ) (s : ℝ) : ev (smul c p) s = c * ev p s := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    simp only [smul, List.map_cons, ev_cons, Int.cast_mul] at ih ⊢
    rw [ih]; ring

theorem ev_mul (s : ℝ) : ∀ p q : List ℤ, ev (mul p q) s = ev p s * ev q s
  | [], _ => by simp [mul]
  | [a], q => by simp [mul, ev_smul]
  | a :: b :: p, q => by
    simp only [mul, ev_add, ev_smul, ev_cons, ev_mul s (b :: p) q, Int.cast_zero]; ring

theorem ev_pow (p : List ℤ) (n : ℕ) (s : ℝ) : ev (pow p n) s = ev p s ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow, ev_mul s, ih]; ring

theorem ev_hom (u : List ℤ) {d : ℤ} (hd : (d : ℝ) ≠ 0) (p : List ℤ) (s : ℝ) :
    ev (hom u d p) s = (d : ℝ) ^ (p.length - 1) * ev p (ev u s / d) := by
  induction p with
  | nil => simp [hom]
  | cons a p ih =>
    simp only [hom, ev_add, ev_mul s, ih, ev_cons, ev_nil, Int.cast_mul, Int.cast_pow,
      List.length_cons, Nat.add_sub_cancel]
    rcases p with _ | ⟨b, p⟩
    · simp
    · simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]
      field_simp
      ring

theorem ev_append_replicate (p : List ℤ) (m : ℕ) (s : ℝ) :
    ev (p ++ List.replicate m 0) s = ev p s := by
  induction p with
  | nil =>
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.nil_append] at ih ⊢
      rw [List.replicate_succ, ev_cons, ih]; simp
  | cons a p ih => simp [ih]

theorem ev_pad (N : ℕ) (p : List ℤ) (s : ℝ) : ev (pad N p) s = ev p s :=
  ev_append_replicate p _ s

theorem length_pad {N : ℕ} {p : List ℤ} (h : p.length ≤ N + 1) : (pad N p).length = N + 1 := by
  simp [pad]; omega

/-- Evaluation as a finite sum over any range covering the list. -/
theorem ev_eq_sum (p : List ℤ) (s : ℝ) {m : ℕ} (hm : p.length ≤ m) :
    ev p s = ∑ j ∈ range m, (p.getD j 0 : ℝ) * s ^ j := by
  induction p generalizing m with
  | nil => simp
  | cons a p ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [sum_range_succ', ev_cons, ih (by simpa using hm), mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by ring

/-- A sum over `List.range` is the `Finset` sum over `range`. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- `n!` times the `i`-th degree-`n` Bernstein coefficient of `q`. -/
def bcoef (n : ℕ) (q : List ℤ) (i : ℕ) : ℤ :=
  ((List.range (i + 1)).map fun j =>
    ((i.descFactorial j * (n - j).factorial : ℕ) : ℤ) * q.getD j 0).sum

/-- The vector of the `n + 1` numbers `bcoef n q i`. -/
def bvec (n : ℕ) (q : List ℤ) : List ℤ := (List.range (n + 1)).map (bcoef n q)

theorem bvec_getD {n : ℕ} (q : List ℤ) {i : ℕ} (hi : i ≤ n) :
    (bvec n q).getD i 0 = bcoef n q i := by
  simp [bvec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hi)]

theorem bcoef_real (n : ℕ) (q : List ℤ) {i : ℕ} (hi : i ≤ n) :
    (bcoef n q i : ℝ) =
      ∑ j ∈ range (n + 1), (q.getD j 0 : ℝ) * (n.factorial * ((i.choose j : ℝ) / n.choose j)) := by
  have hsplit :
      ∑ j ∈ range (n + 1), (q.getD j 0 : ℝ) * (n.factorial * ((i.choose j : ℝ) / n.choose j)) =
        ∑ j ∈ range (i + 1),
          (q.getD j 0 : ℝ) * (n.factorial * ((i.choose j : ℝ) / n.choose j)) := by
    symm
    apply sum_subset (range_subset_range.2 (Nat.succ_le_succ hi))
    intro j hj hj'
    simp only [mem_range, not_lt] at hj hj'
    simp [Nat.choose_eq_zero_of_lt (by omega : i < j)]
  rw [hsplit, bcoef, sum_map_range, Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hjn : j ≤ n := hji.trans hi
  have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
  have h1 : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have h2 : (i.descFactorial j : ℝ) = j.factorial * i.choose j := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose i j
  push_cast
  rw [h2, ← h1]
  field_simp

/-- **The univariate root conversion.** For `q` with at most `n + 1` coefficients,
`∑ᵢ bcoef n q i · Bₙ,ᵢ(s) = n! · q(s)`. -/
theorem sum_bcoef_bernstein {n : ℕ} {q : List ℤ} (hq : q.length ≤ n + 1) (s : ℝ) :
    ∑ i ∈ range (n + 1), (bcoef n q i : ℝ) * (bernsteinPolynomial ℝ n i).eval s =
      n.factorial * ev q s := by
  rw [ev_eq_sum q s hq, mul_sum]
  rw [sum_congr rfl fun i hi => by rw [bcoef_real n q (Nat.lt_succ_iff.1 (mem_range.1 hi))]]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [← bernsteinPolynomial.monomial_bernstein n j hjn s, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end IPoly

/-! ### Sums of products of univariate polynomials -/

/-- One term `c · u(z₀) · v(z₁) · w(z₂)` of a sum of products: the integer `c` and the three
coefficient lists. -/
abbrev Term := ℤ × List ℤ × List ℤ × List ℤ

namespace Term

/-- The factor of a term along coordinate `i`. -/
def fac (t : Term) : Fin 3 → List ℤ := ![t.2.1, t.2.2.1, t.2.2.2]

/-- The value of a term at a point. -/
def ev (t : Term) (z : Fin 3 → ℝ) : ℝ := t.1 * ∏ i, IPoly.ev (t.fac i) (z i)

end Term

namespace Terms

/-- The value of a sum of products at a point. -/
def ev (T : List Term) (z : Fin 3 → ℝ) : ℝ := (T.map fun t => t.ev z).sum

/-- Each factor replaced by its scaled Bernstein vector at the layout's degrees. -/
def conv (c : Cfg) (T : List Term) : List Term :=
  T.map fun t => (t.1, IPoly.bvec (c.deg 0) t.2.1, IPoly.bvec (c.deg 1) t.2.2.1,
    IPoly.bvec (c.deg 2) t.2.2.2)

/-- The root tensor of converted terms at a multi-index. -/
def rt (B : List Term) (k : Fin 3 → ℕ) : ℤ :=
  (B.map fun t => t.1 * (t.2.1.getD (k 0) 0 * t.2.2.1.getD (k 1) 0 * t.2.2.2.getD (k 2) 0)).sum

/-- Every factor has at most as many coefficients as the layout's size along its axis. -/
def fits (c : Cfg) (T : List Term) : Bool :=
  T.all fun t => decide (t.2.1.length ≤ c.n0) && decide (t.2.2.1.length ≤ c.n1) &&
    decide (t.2.2.2.length ≤ c.n2)

end Terms

/-- The flat (last index fastest) tensor `u ⊗ v ⊗ w`. -/
def outer (u v w : List ℤ) : List ℤ :=
  u.flatMap fun a => v.flatMap fun b => w.map fun e => a * b * e

/-- The flat root tensor of converted terms, as a list of `N` integers, computed once term by
term (no index lookups). -/
def Terms.flat (N : ℕ) (B : List Term) : List ℤ :=
  B.foldr (fun t acc => List.zipWith (· + ·) (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2) acc)
    (List.replicate N 0)


theorem idx_lt {a b c i j l : ℕ} (hi : i < a) (hj : j < b) (hl : l < c) :
    (i * b + j) * c + l < a * b * c := by
  have h1 : i * b + j + 1 ≤ a * b := by
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
  have h2 : (i * b + j + 1) * c ≤ a * b * c := Nat.mul_le_mul_right c h1
  rw [Nat.add_mul, one_mul] at h2; omega

theorem getD_append_left' {l l' : List ℤ} {n : ℕ} (h : n < l.length) :
    (l ++ l').getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {l l' : List ℤ} (n : ℕ) :
    (l ++ l').getD (l.length + n) 0 = l'.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_flatMap {L : List ℤ} {f : ℤ → List ℤ} {m : ℕ} (hf : ∀ a, (f a).length = m)
    {i j : ℕ} (hi : i < L.length) (hj : j < m) :
    (L.flatMap f).getD (i * m + j) 0 = (f (L.getD i 0)).getD j 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.flatMap_cons]
    rcases i with _ | i
    · simpa using getD_append_left' (l' := L.flatMap f) (by rw [hf]; omega)
    · have := getD_append_right' (l := f a) (l' := L.flatMap f) (i * m + j)
      rw [hf] at this
      rw [show (i + 1) * m + j = m + (i * m + j) by ring, this, ih (by simpa using hi)]
      simp

theorem length_flatMap_const {L : List ℤ} {f : ℤ → List ℤ} {m : ℕ} (hf : ∀ a, (f a).length = m) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, hf, ih]; ring

theorem length_outer (u v w : List ℤ) : (outer u v w).length = u.length * v.length * w.length := by
  unfold outer
  rw [length_flatMap_const (m := v.length * w.length) fun a => by
    rw [length_flatMap_const (m := w.length) fun b => by simp]]
  ring

theorem getD_outer (u v w : List ℤ) {i j l : ℕ} (hi : i < u.length) (hj : j < v.length)
    (hl : l < w.length) :
    (outer u v w).getD ((i * v.length + j) * w.length + l) 0 =
      u.getD i 0 * v.getD j 0 * w.getD l 0 := by
  unfold outer
  rw [show (i * v.length + j) * w.length + l = i * (v.length * w.length) + (j * w.length + l)
    by ring]
  rw [getD_flatMap (m := v.length * w.length) (fun a => by
      rw [length_flatMap_const (m := w.length) fun b => by simp]) hi
    (by nlinarith), getD_flatMap (m := w.length) (fun b => by simp) hj hl]
  simp [List.getD_eq_getElem?_getD, hl]

/-- The flat tensor has `N` entries and, at an index below `N`, the sum over the terms. -/
theorem Terms.flat_spec (N : ℕ) (B : List Term)
    (hB : ∀ t ∈ B, (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2).length = N) :
    (Terms.flat N B).length = N ∧ ∀ m < N, (Terms.flat N B).getD m 0 =
      (B.map fun t => (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2).getD m 0).sum := by
  induction B with
  | nil =>
    refine ⟨by simp [Terms.flat], fun m hm => ?_⟩
    simp [Terms.flat, List.getD_eq_getElem?_getD, hm]
  | cons t B ih =>
    obtain ⟨hl, hg⟩ := ih fun t' ht' => hB t' (List.mem_cons_of_mem _ ht')
    have ht := hB t List.mem_cons_self
    have hfl : Terms.flat N (t :: B) = List.zipWith (· + ·)
        (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2) (Terms.flat N B) := rfl
    refine ⟨by rw [hfl, List.length_zipWith, ht, hl, min_self], fun m hm => ?_⟩
    rw [hfl, List.map_cons, List.sum_cons, ← hg m hm]
    simp [List.getD_eq_getElem?_getD, hm, ht, hl]

/-! ### The root tensor as one packed integer -/

/-- Horner evaluation in base `b`: `∑ᵢ Lᵢ bⁱ`. -/
def hz (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: L => a + b * hz b L

/-- Horner evaluation in base `b` over `ℕ`. -/
def hn (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L => a + b * hn b L

/-- The largest absolute value of a list's entries (`0` for the empty list). -/
def maxAbs (L : List ℤ) : ℤ := L.foldr (fun a m => max |a| m) 0

/-- A bound for every entry of the root tensor of converted terms. -/
def Terms.bnd (B : List Term) : ℤ :=
  (B.map fun t => |t.1| * (maxAbs t.2.1 * maxAbs t.2.2.1 * maxAbs t.2.2.2)).sum

/-- The root tensor of converted terms packed into one integer, fields of `F` bits, each moved
up by `2 ^ (F - 1)`: `∑ₜ cₜ U V W + ∑ₘ 2 ^ (F - 1) 2 ^ (F m)`, three products per term. -/
def Terms.packed (c : Cfg) (F : ℕ) (B : List Term) : ℤ :=
  (B.map fun t => t.1 * hz ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) t.2.1 *
      hz ((2 ^ (F * c.n2) : ℕ) : ℤ) t.2.2.1 * hz ((2 ^ F : ℕ) : ℤ) t.2.2.2).sum +
    hz ((2 ^ F : ℕ) : ℤ) (List.replicate c.N ((2 ^ (F - 1) : ℕ) : ℤ))

/-- Field `m` of a packed natural number, `F` bits wide. -/
def dig (F Q m : ℕ) : ℕ := Q / 2 ^ (F * m) % 2 ^ F

/-- The fields of `x`, times `2 ^ k`, are at most the root tensor of `B`: packed, `F`-bit fields. -/
def bindLo (c : Cfg) (x k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((2 ^ (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    (List.range c.N).all fun m => decide (((c.field x m : ℤ) - c.O) * ((2 ^ k : ℕ) : ℤ) +
      ((2 ^ (F - 1) : ℕ) : ℤ) ≤ (dig F (Terms.packed c F B).toNat m : ℤ))

/-- The fields of `y`, times `2 ^ k`, are at least the root tensor of `B`. -/
def bindUp (c : Cfg) (y k F : ℕ) (B : List Term) : Bool :=
  decide (Terms.bnd B < ((2 ^ (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    (List.range c.N).all fun m => decide ((dig F (Terms.packed c F B).toNat m : ℤ) ≤
      ((c.field y m : ℤ) - c.O) * ((2 ^ k : ℕ) : ℤ) + ((2 ^ (F - 1) : ℕ) : ℤ))

theorem hz_append (b : ℤ) (L L' : List ℤ) : hz b (L ++ L') = hz b L + b ^ L.length * hz b L' := by
  induction L with
  | nil => simp [hz]
  | cons a L ih => simp only [List.cons_append, hz, ih, List.length_cons, pow_succ]; ring

theorem hz_map_mul (b c : ℤ) (L : List ℤ) : hz b (L.map (c * ·)) = c * hz b L := by
  induction L with
  | nil => simp [hz]
  | cons a L ih => simp only [List.map_cons, hz, ih]; ring

theorem hz_flatMap (b : ℤ) {f : ℤ → List ℤ} {m : ℕ} (hf : ∀ a, (f a).length = m) (L : List ℤ) :
    hz b (L.flatMap f) = hz (b ^ m) (L.map fun a => hz b (f a)) := by
  induction L with
  | nil => simp [hz]
  | cons a L ih => rw [List.flatMap_cons, hz_append, hf, ih]; simp [hz]

theorem hz_zipWith (b : ℤ) : ∀ L L' : List ℤ, L.length = L'.length →
    hz b (List.zipWith (· + ·) L L') = hz b L + hz b L'
  | [], [], _ => by simp [hz]
  | a :: L, a' :: L', h => by
    simp only [List.zipWith_cons_cons, hz, hz_zipWith b L L' (by simpa using h)]; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem hz_outer (b : ℤ) (u v w : List ℤ) :
    hz b (outer u v w) = hz (b ^ (v.length * w.length)) u * hz (b ^ w.length) v * hz b w := by
  have e : outer u v w = u.flatMap fun a => (v.flatMap fun d => w.map (d * ·)).map (a * ·) := by
    unfold outer; congr 1; funext a; simp [List.map_flatMap, List.map_map, mul_assoc]
  have hl : ∀ a : ℤ, ((v.flatMap fun d => w.map (d * ·)).map (a * ·)).length =
      v.length * w.length := fun a => by
    rw [List.length_map, length_flatMap_const (m := w.length) fun d => by simp]
  rw [e, hz_flatMap b hl]
  simp only [hz_map_mul]
  rw [hz_flatMap b (m := w.length) (fun d => by simp)]
  simp only [hz_map_mul]
  have key : ∀ (B C : ℤ) (L : List ℤ), hz B (L.map fun a => a * C) = hz B L * C := by
    intro B C L; induction L with
    | nil => simp [hz]
    | cons a L ih => simp only [List.map_cons, hz, ih]; ring
  rw [key, key]
  ring

theorem hz_flat (b : ℤ) (N : ℕ) (B : List Term)
    (hB : ∀ t ∈ B, (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2).length = N) :
    hz b (Terms.flat N B) = (B.map fun t => t.1 * hz (b ^ (t.2.2.1.length * t.2.2.2.length)) t.2.1 *
      hz (b ^ t.2.2.2.length) t.2.2.1 * hz b t.2.2.2).sum := by
  induction B with
  | nil =>
    simp only [Terms.flat, List.foldr_nil, List.map_nil, List.sum_nil]
    induction N with
    | zero => simp [hz]
    | succ N ih => simp [List.replicate_succ, hz, ih]
  | cons t B ih =>
    have ih := ih fun t' ht' => hB t' (List.mem_cons_of_mem _ ht')
    have hl := (Terms.flat_spec N B fun t' ht' => hB t' (List.mem_cons_of_mem _ ht')).1
    have hfl : Terms.flat N (t :: B) = List.zipWith (· + ·)
        (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2) (Terms.flat N B) := rfl
    rw [hfl, hz_zipWith _ _ _ (by rw [hB t List.mem_cons_self, hl]), ih, hz_outer, hz_map_mul,
      List.map_cons, List.sum_cons]

theorem hz_cast (b : ℕ) (L : List ℕ) : hz (b : ℤ) (L.map (↑)) = (hn b L : ℤ) := by
  induction L with
  | nil => simp [hz, hn]
  | cons a L ih => simp [hz, hn, ih]

theorem hn_digit {b : ℕ} (hb : 0 < b) : ∀ (L : List ℕ), (∀ a ∈ L, a < b) →
    ∀ m < L.length, hn b L / b ^ m % b = L.getD m 0
  | [], _, m, hm => by simp at hm
  | a :: L, hL, m, hm => by
    have ha : a < b := hL a List.mem_cons_self
    rcases m with _ | m
    · simp [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, hn, show (a + b * hn b L) / b = hn b L by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha, zero_add]]
      simpa using hn_digit hb L (fun a h => hL a (List.mem_cons_of_mem _ h)) m (by simpa using hm)

theorem abs_getD_le_maxAbs (L : List ℤ) (i : ℕ) : |L.getD i 0| ≤ maxAbs L := by
  induction L generalizing i with
  | nil => simp [maxAbs]
  | cons a L ih =>
    rcases i with _ | i
    · simp [maxAbs]
    · simp only [List.getD_cons_succ, maxAbs, List.foldr_cons]
      exact (ih i).trans (le_max_right _ _)

theorem maxAbs_nonneg (L : List ℤ) : 0 ≤ maxAbs L := by
  induction L with
  | nil => simp [maxAbs]
  | cons a L ih => simp only [maxAbs, List.foldr_cons]; exact le_max_of_le_right ih

theorem abs_le_maxAbs_of_mem {L : List ℤ} {a : ℤ} (h : a ∈ L) : |a| ≤ maxAbs L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simpa [List.getD_eq_getElem?_getD, hi] using abs_getD_le_maxAbs L i

theorem hz_map_add (b e : ℤ) (L : List ℤ) :
    hz b (L.map (· + e)) = hz b L + hz b (List.replicate L.length e) := by
  induction L with
  | nil => simp [hz]
  | cons a L ih => simp only [List.map_cons, hz, ih, List.length_cons, List.replicate_succ]; ring

theorem abs_le_of_mem_outer {s : ℤ} {u v w : List ℤ} {a : ℤ} (h : a ∈ outer (u.map (s * ·)) v w) :
    |a| ≤ |s| * (maxAbs u * maxAbs v * maxAbs w) := by
  simp only [outer, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, r, hr, rfl⟩ := h
  rw [abs_mul, abs_mul, abs_mul, mul_assoc, mul_assoc, mul_assoc]
  have hp' := abs_le_maxAbs_of_mem hp; have hq' := abs_le_maxAbs_of_mem hq
  have hr' := abs_le_maxAbs_of_mem hr
  have := abs_nonneg p; have := abs_nonneg q; have := abs_nonneg r; have := abs_nonneg s
  gcongr
  · exact (abs_nonneg p).trans hp'
  · exact (abs_nonneg q).trans hq'

theorem Terms.bnd_nonneg (B : List Term) : 0 ≤ Terms.bnd B := by
  unfold Terms.bnd
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
  have := maxAbs_nonneg t.2.1; have := maxAbs_nonneg t.2.2.1; have := maxAbs_nonneg t.2.2.2
  positivity

theorem Terms.abs_le_bnd (N : ℕ) : ∀ (B : List Term), ∀ a ∈ Terms.flat N B, |a| ≤ Terms.bnd B
  | [], a, h => by
    simp only [Terms.flat, List.foldr_nil] at h
    rw [List.eq_of_mem_replicate h, abs_zero]; exact Terms.bnd_nonneg []
  | t :: B, a, h => by
    have hfl : Terms.flat N (t :: B) = List.zipWith (· + ·)
        (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2) (Terms.flat N B) := rfl
    rw [hfl, List.mem_iff_getElem] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp only [List.length_zipWith, lt_min_iff] at hi
    rw [List.getElem_zipWith]
    have h1 := abs_le_of_mem_outer (List.getElem_mem hi.1)
    have h2 := Terms.abs_le_bnd N B _ (List.getElem_mem hi.2)
    have e : Terms.bnd (t :: B) =
        |t.1| * (maxAbs t.2.1 * maxAbs t.2.2.1 * maxAbs t.2.2.2) + Terms.bnd B := by
      simp [Terms.bnd]
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Reading back the fields of a packed list whose entries are below `2 ^ (F - 1)` in size. -/
theorem dig_hz {F : ℕ} (hF : 0 < F) (L : List ℤ) (hL : ∀ a ∈ L, |a| < ((2 ^ (F - 1) : ℕ) : ℤ))
    {m : ℕ} (hm : m < L.length) :
    (dig F (hz ((2 ^ F : ℕ) : ℤ) (L.map (· + ((2 ^ (F - 1) : ℕ) : ℤ)))).toNat m : ℤ) =
      L.getD m 0 + ((2 ^ (F - 1) : ℕ) : ℤ) := by
  set e : ℤ := ((2 ^ (F - 1) : ℕ) : ℤ)
  have h2 : ((2 ^ F : ℕ) : ℤ) = 2 * e := by
    simp only [e]; push_cast; rw [← pow_succ', Nat.sub_add_cancel hF]
  set D : List ℕ := L.map fun a => (a + e).toNat
  have hD : L.map (· + e) = D.map (↑) := by
    simp only [D, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have := hL a ha
    simp only [Function.comp, Int.toNat_of_nonneg (show 0 ≤ a + e by linarith [neg_abs_le a])]
  rw [hD, hz_cast, Int.toNat_natCast, dig, pow_mul]
  have hb : 0 < 2 ^ F := by positivity
  rw [hn_digit hb D (fun d hd => ?_) m (by simpa [D] using hm)]
  · simp only [D, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem hm]
    simp only [Option.map_some, Option.getD_some]
    have := hL _ (List.getElem_mem hm)
    rw [Int.toNat_of_nonneg (by linarith [neg_abs_le L[m]])]
  · simp only [D, List.mem_map] at hd
    obtain ⟨a, ha, rfl⟩ := hd
    have := hL a ha
    have : a + e < ((2 ^ F : ℕ) : ℤ) := by rw [h2]; linarith [le_abs_self a]
    omega

section Bind

open MvPolynomial

variable {c : Cfg}

theorem Cfg.Good.deg_succ (h : c.Good) (i : Fin 3) :
    c.deg i + 1 = ![c.n0, c.n1, c.n2] i := by
  obtain ⟨h0, h1, h2, -⟩ := h
  fin_cases i <;> simp [Cfg.deg] <;> omega

theorem Cfg.Good.valid_lt (h : c.Good) {k : Fin 3 → ℕ} (hk : c.Valid k) :
    k 0 < c.n0 ∧ k 1 < c.n1 ∧ k 2 < c.n2 := by
  have h0 := h.deg_succ 0; have h1 := h.deg_succ 1; have h2 := h.deg_succ 2
  have := hk 0; have := hk 1; have := hk 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  refine ⟨by omega, by omega, by omega⟩

theorem vec_eta {α : Type*} (k : Fin 3 → α) : ![k 0, k 1, k 2] = k := by
  ext i; fin_cases i <;> rfl

theorem IPoly.length_bvec (n : ℕ) (q : List ℤ) : (IPoly.bvec n q).length = n + 1 := by
  simp [IPoly.bvec]

/-- At a valid index, the flat root tensor of converted terms is `Terms.rt`. -/
theorem Terms.flat_conv (h : c.Good) (T : List Term) :
    (Terms.flat c.N (Terms.conv c T)).length = c.N ∧ ∀ k, c.Valid k →
      (Terms.flat c.N (Terms.conv c T)).getD (c.idx k) 0 = Terms.rt (Terms.conv c T) k := by
  have h0 := h.deg_succ 0; have h1 := h.deg_succ 1; have h2 := h.deg_succ 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hlen : ∀ t ∈ Terms.conv c T, (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2).length = c.N := by
    intro t ht
    simp only [Terms.conv, List.mem_map] at ht
    obtain ⟨t', -, rfl⟩ := ht
    simp [length_outer, IPoly.length_bvec, h0, h1, h2, Cfg.N]
  obtain ⟨hl, hg⟩ := Terms.flat_spec c.N _ hlen
  refine ⟨hl, fun k hk => ?_⟩
  obtain ⟨k0, k1, k2⟩ := h.valid_lt hk
  have hidx : c.idx k < c.N := idx_lt k0 k1 k2
  rw [hg _ hidx, Terms.rt]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Terms.conv, List.mem_map] at ht
  obtain ⟨t', -, rfl⟩ := ht
  have e := getD_outer ((IPoly.bvec (c.deg 0) t'.2.1).map (t'.1 * ·))
    (IPoly.bvec (c.deg 1) t'.2.2.1) (IPoly.bvec (c.deg 2) t'.2.2.2)
    (i := k 0) (j := k 1) (l := k 2) (by simp [IPoly.length_bvec, h0]; omega)
    (by simp [IPoly.length_bvec, h1]; omega) (by simp [IPoly.length_bvec, h2]; omega)
  simp only [IPoly.length_bvec, h1, h2] at e
  simp only [Cfg.idx]
  rw [e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases ((IPoly.bvec (c.deg 0) t'.2.1)[k 0]?) with _ | v
  · simp
  · simp; ring

theorem Terms.length_conv (h : c.Good) {T : List Term} {t : Term} (ht : t ∈ Terms.conv c T) :
    t.2.1.length = c.n0 ∧ t.2.2.1.length = c.n1 ∧ t.2.2.2.length = c.n2 := by
  have h0 := h.deg_succ 0; have h1 := h.deg_succ 1; have h2 := h.deg_succ 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  simp only [Terms.conv, List.mem_map] at ht
  obtain ⟨t', -, rfl⟩ := ht
  simp only [IPoly.length_bvec]
  omega

/-- The packed root tensor is the flat one, moved up by `2 ^ (F - 1)`, in base `2 ^ F`. -/
theorem Terms.packed_conv (h : c.Good) (F : ℕ) (T : List Term) :
    Terms.packed c F (Terms.conv c T) = hz ((2 ^ F : ℕ) : ℤ)
      ((Terms.flat c.N (Terms.conv c T)).map (· + ((2 ^ (F - 1) : ℕ) : ℤ))) := by
  obtain ⟨hl, -⟩ := Terms.flat_conv h T
  have hlen : ∀ t ∈ Terms.conv c T, (outer (t.2.1.map (t.1 * ·)) t.2.2.1 t.2.2.2).length = c.N := by
    intro t ht
    obtain ⟨e0, e1, e2⟩ := Terms.length_conv h ht
    simp [length_outer, e0, e1, e2, Cfg.N]
  rw [hz_map_add, hl, hz_flat _ _ _ hlen, Terms.packed]
  congr 1
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨-, e1, e2⟩ := Terms.length_conv h ht
  rw [e1, e2]
  push_cast
  rw [pow_mul, pow_mul, pow_mul]

theorem Terms.dig_packed (h : c.Good) {F : ℕ} (hF : 0 < F) {T : List Term}
    (hB : Terms.bnd (Terms.conv c T) < ((2 ^ (F - 1) : ℕ) : ℤ)) {k : Fin 3 → ℕ} (hk : c.Valid k) :
    (dig F (Terms.packed c F (Terms.conv c T)).toNat (c.idx k) : ℤ) =
      Terms.rt (Terms.conv c T) k + ((2 ^ (F - 1) : ℕ) : ℤ) := by
  obtain ⟨hl, hg⟩ := Terms.flat_conv h T
  have hidx : c.idx k < c.N := by
    obtain ⟨k0, k1, k2⟩ := h.valid_lt hk; exact idx_lt k0 k1 k2
  rw [Terms.packed_conv h, dig_hz hF _ (fun a ha => (Terms.abs_le_bnd _ _ a ha).trans_lt hB)
    (by rw [hl]; exact hidx), hg k hk]

theorem bindLo_spec (h : c.Good) {x kp F : ℕ} {T : List Term}
    (hb : bindLo c x kp F (Terms.conv c T) = true) :
    ∀ k, c.Valid k → (c.decode x k : ℝ) ≤ (Terms.rt (Terms.conv c T) k : ℝ) / 2 ^ kp := by
  intro k hk
  simp only [bindLo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hb
  obtain ⟨⟨hB, hF⟩, hall⟩ := hb
  have hidx : c.idx k < c.N := by
    obtain ⟨k0, k1, k2⟩ := h.valid_lt hk; exact idx_lt k0 k1 k2
  have := hall _ hidx
  rw [Terms.dig_packed h hF hB hk] at this
  rw [le_div_iff₀ (by positivity)]
  have e : c.decode x k * 2 ^ kp ≤ Terms.rt (Terms.conv c T) k := by
    simp only [Cfg.decode]; push_cast at this ⊢; linarith
  exact_mod_cast e

theorem bindUp_spec (h : c.Good) {y kg F : ℕ} {T : List Term}
    (hb : bindUp c y kg F (Terms.conv c T) = true) :
    ∀ k, c.Valid k → (Terms.rt (Terms.conv c T) k : ℝ) / 2 ^ kg ≤ (c.decode y k : ℝ) := by
  intro k hk
  simp only [bindUp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at hb
  obtain ⟨⟨hB, hF⟩, hall⟩ := hb
  have hidx : c.idx k < c.N := by
    obtain ⟨k0, k1, k2⟩ := h.valid_lt hk; exact idx_lt k0 k1 k2
  have := hall _ hidx
  rw [Terms.dig_packed h hF hB hk] at this
  rw [div_le_iff₀ (by positivity)]
  have e : Terms.rt (Terms.conv c T) k ≤ c.decode y k * 2 ^ kg := by
    simp only [Cfg.decode]; push_cast at this ⊢; linarith
  exact_mod_cast e

theorem eval_bernsteinExpansion_eq (n : Fin 3 → ℕ) (f : (Fin 3 → ℕ) → ℝ) (z : Fin 3 → ℝ) :
    eval z (bernsteinExpansion n f) = ∑ k : (i : Fin 3) → Fin (n i + 1),
      f (fun i => k i) * ∏ i, (bernsteinPolynomial ℝ (n i) (k i)).eval (z i) := by
  simp [bernsteinExpansion, eval_bernstein]

/-- The root tensor of one converted term, at a valid index. -/
theorem rt_term (t : Term) (k : (i : Fin 3) → Fin (c.deg i + 1)) :
    ((t.1 * ((IPoly.bvec (c.deg 0) t.2.1).getD (k 0) 0 *
        (IPoly.bvec (c.deg 1) t.2.2.1).getD (k 1) 0 *
        (IPoly.bvec (c.deg 2) t.2.2.2).getD (k 2) 0) : ℤ) : ℝ) =
      t.1 * ∏ i, (IPoly.bcoef (c.deg i) (t.fac i) (k i) : ℝ) := by
  rw [IPoly.bvec_getD _ (Nat.lt_succ_iff.1 (k 0).isLt),
    IPoly.bvec_getD _ (Nat.lt_succ_iff.1 (k 1).isLt),
    IPoly.bvec_getD _ (Nat.lt_succ_iff.1 (k 2).isLt), Fin.prod_univ_three]
  simp [Term.fac]

/-- **Root tensor of a sum of products.** The Bernstein expansion of the root tensor of `T` is
`(n₀-1)! (n₁-1)! (n₂-1)!` times the polynomial. -/
theorem Terms.eval_bernsteinExpansion_rt (h : c.Good) {T : List Term} (hT : Terms.fits c T = true)
    (z : Fin 3 → ℝ) :
    eval z (bernsteinExpansion c.deg fun k => (Terms.rt (Terms.conv c T) k : ℝ)) =
      (∏ i, ((c.deg i).factorial : ℝ)) * Terms.ev T z := by
  rw [eval_bernsteinExpansion_eq]
  induction T with
  | nil => simp [Terms.rt, Terms.conv, Terms.ev]
  | cons t T ih =>
    simp only [Terms.fits, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨ht0, ht1⟩, ht2⟩, hT⟩ := hT
    simp only [Terms.fits] at ih
    have ih := ih hT
    simp only [Terms.rt, Terms.conv, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
    simp only [add_mul, sum_add_distrib]
    rw [ih]
    simp only [Terms.ev, List.map_cons, List.sum_cons, mul_add]
    congr 1
    rw [sum_congr rfl fun k _ => by rw [rt_term t k]]
    simp_rw [mul_assoc, ← prod_mul_distrib]
    rw [← mul_sum, ← Fintype.prod_sum (fun i (j : Fin (c.deg i + 1)) =>
      (IPoly.bcoef (c.deg i) (t.fac i) j : ℝ) * (bernsteinPolynomial ℝ (c.deg i) j).eval (z i))]
    have hl : ∀ i, (t.fac i).length ≤ c.deg i + 1 := by
      intro i; rw [h.deg_succ i]; fin_cases i <;> simpa [Term.fac]
    rw [prod_congr rfl fun i _ => by
      rw [Fin.sum_univ_eq_sum_range (fun j => (IPoly.bcoef (c.deg i) (t.fac i) j : ℝ) *
        (bernsteinPolynomial ℝ (c.deg i) j).eval (z i)) (c.deg i + 1),
        IPoly.sum_bcoef_bernstein (hl i)]]
    rw [Term.ev, prod_mul_distrib]
    ring

/-- **Soundness from integer data.** If the layout is good, the packed roots `x`, `y` meet the
invariant, the degrees of the terms fit the layout, the fields of `x` (of `y`) times `2 ^ kp`
(`2 ^ kg`) are below (above) the root tensors of `P` (of `G`), and the engine accepts the tree,
then on the closed unit cube `P ≥ 0` wherever `G ≥ 0`. -/
theorem Terms.sound (h : c.Good) (t : Tree) {x y kp kg FP FG : ℕ} {P G : List Term}
    (hx : c.okB x = true) (hy : c.okB y = true) (hP : Terms.fits c P = true)
    (hG : Terms.fits c G = true) (hbP : bindLo c x kp FP (Terms.conv c P) = true)
    (hbG : bindUp c y kg FG (Terms.conv c G) = true) (hc : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ Terms.ev P z := by
  have hF : 0 < ∏ i, ((c.deg i).factorial : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have key := check_sound_of_good h t (Cfg.okB_spec hx) (Cfg.okB_spec hy)
    (fun k => (Terms.rt (Terms.conv c P) k : ℝ) / 2 ^ kp)
    (fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg) (bindLo_spec h hbP) (bindUp_spec h hbG)
    hc z hz
  have hdiv : ∀ (T : List Term) (e : ℕ), Terms.fits c T = true →
      eval z (bernsteinExpansion c.deg fun k => (Terms.rt (Terms.conv c T) k : ℝ) / 2 ^ e) =
        (∏ i, ((c.deg i).factorial : ℝ)) * Terms.ev T z / 2 ^ e := by
    intro T e hT
    rw [← Terms.eval_bernsteinExpansion_rt h hT z, eval_bernsteinExpansion_eq,
      eval_bernsteinExpansion_eq, sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [hdiv P kp hP, hdiv G kg hG] at key
  have := key (div_nonneg (mul_nonneg hF.le hz0) (by positivity))
  have h2 : (0 : ℝ) < 2 ^ kp := by positivity
  rw [div_nonneg_iff] at this
  rcases this with ⟨h1, -⟩ | ⟨-, h3⟩
  · exact nonneg_of_mul_nonneg_right
      (by linarith [mul_comm (Terms.ev P z) (∏ i, ((c.deg i).factorial : ℝ))]) hF
  · linarith

/-! ### Changing variables onto a box, and the one-variable test -/

/-- One coordinate's affine map onto the unit interval, `x = (u₀ + u₁ s) / d`, as the list `u`, the
denominator `d` and the degree `N` the factors are padded to. -/
abbrev Axis := List ℤ × ℤ × ℕ

/-- Each factor of each term, padded to degree `N` and homogenised by its coordinate's map. -/
def Terms.homT (a b e : Axis) (T : List Term) : List Term :=
  T.map fun t => (t.1, IPoly.hom a.1 a.2.1 (IPoly.pad a.2.2 t.2.1),
    IPoly.hom b.1 b.2.1 (IPoly.pad b.2.2 t.2.2.1), IPoly.hom e.1 e.2.1 (IPoly.pad e.2.2 t.2.2.2))

/-- The factors have at most `N + 1` coefficients along each coordinate. -/
def Terms.short (a b e : Axis) (T : List Term) : Bool :=
  T.all fun t => decide (t.2.1.length ≤ a.2.2 + 1) && decide (t.2.2.1.length ≤ b.2.2 + 1) &&
    decide (t.2.2.2.length ≤ e.2.2 + 1)

theorem IPoly.ev_hom_pad (u : List ℤ) {d : ℤ} (hd : (d : ℝ) ≠ 0) {N : ℕ} {p : List ℤ}
    (hp : p.length ≤ N + 1) (s : ℝ) :
    IPoly.ev (IPoly.hom u d (IPoly.pad N p)) s = (d : ℝ) ^ N * IPoly.ev p (IPoly.ev u s / d) := by
  rw [IPoly.ev_hom u hd, IPoly.length_pad hp, IPoly.ev_pad, Nat.add_sub_cancel]

/-- **Change of variables.** The terms after `homT` take, at `s`, the value of the terms at the
image point, times `d₀ ^ N₀ d₁ ^ N₁ d₂ ^ N₂`. -/
theorem Terms.ev_homT {a b e : Axis} (ha : (a.2.1 : ℝ) ≠ 0) (hb : (b.2.1 : ℝ) ≠ 0)
    (he : (e.2.1 : ℝ) ≠ 0) {T : List Term} (hT : Terms.short a b e T = true) (s : Fin 3 → ℝ) :
    Terms.ev (Terms.homT a b e T) s = (a.2.1 : ℝ) ^ a.2.2 * (b.2.1 : ℝ) ^ b.2.2 *
      (e.2.1 : ℝ) ^ e.2.2 * Terms.ev T ![IPoly.ev a.1 (s 0) / a.2.1,
        IPoly.ev b.1 (s 1) / b.2.1, IPoly.ev e.1 (s 2) / e.2.1] := by
  induction T with
  | nil => simp [Terms.ev, Terms.homT]
  | cons t T ih =>
    simp only [Terms.short, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, hT⟩ := hT
    have ih := ih hT
    simp only [Terms.ev, Terms.homT, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    simp only [Term.ev, Term.fac, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [IPoly.ev_hom_pad _ ha h0, IPoly.ev_hom_pad _ hb h1, IPoly.ev_hom_pad _ he h2]
    ring

/-- **The one-variable test.** If the scaled degree-`n` Bernstein coefficients of `q` are all
`≥ 0`, then `q ≥ 0` on `[0, 1]`. -/
theorem IPoly.ev_nonneg_of_bvec {n : ℕ} {q : List ℤ} (hq : q.length ≤ n + 1)
    (hb : (IPoly.bvec n q).all (fun v => decide (0 ≤ v)) = true) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    0 ≤ IPoly.ev q s := by
  have h := IPoly.sum_bcoef_bernstein hq s
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hsum : 0 ≤ ∑ i ∈ range (n + 1), (IPoly.bcoef n q i : ℝ) *
      (bernsteinPolynomial ℝ n i).eval s := by
    refine sum_nonneg fun i hi => mul_nonneg ?_ ?_
    · simp only [List.all_eq_true, decide_eq_true_eq] at hb
      have := hb _ (List.mem_map.2 ⟨i, List.mem_range.2 (mem_range.1 hi), rfl⟩)
      exact_mod_cast this
    · simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs.1 _))
        (pow_nonneg (by linarith [hs.2]) _)
  rw [h] at hsum
  exact nonneg_of_mul_nonneg_right (by linarith) hpos

/-! ### One test on a box, decided by the kernel -/

/-- The affine map of an axis is `x = (u₀ + u₁ s) / d` with `u₁ > 0` and `d > 0`. -/
def Axis.ok (a : Axis) : Bool :=
  match a.1 with
  | [_, w] => decide (0 < w) && decide (0 < a.2.1)
  | _ => false

/-- The left end `u₀ / d` of an axis's interval. -/
noncomputable def Axis.lo (a : Axis) : ℝ := (a.1.getD 0 0 : ℝ) / a.2.1

/-- The right end `(u₀ + u₁) / d` of an axis's interval. -/
noncomputable def Axis.hi (a : Axis) : ℝ := ((a.1.getD 0 0 + a.1.getD 1 0 : ℤ) : ℝ) / a.2.1

theorem Axis.ok_spec {a : Axis} (h : a.ok = true) :
    0 < (a.2.1 : ℝ) ∧ ∀ x ∈ Set.Icc a.lo a.hi, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      IPoly.ev a.1 s / a.2.1 = x := by
  obtain ⟨l, d, N⟩ := a
  match l, h with
  | [u, w], h =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hw, hd⟩ := h
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine ⟨hd', fun x hx => ⟨(x * d - u) / w, ⟨?_, ?_⟩, ?_⟩⟩
    · simp only [lo, List.getD_cons_zero, Set.mem_Icc] at hx
      rw [div_le_iff₀ hd'] at hx
      exact div_nonneg (by linarith [hx.1]) hw'.le
    · simp only [hi, List.getD_cons_zero, List.getD_cons_succ, Set.mem_Icc, Int.cast_add] at hx
      rw [le_div_iff₀ hd'] at hx
      rw [div_le_one hw']; linarith [hx.2]
    · simp only [IPoly.ev_cons, IPoly.ev_nil]
      field_simp
      ring

/-- Everything the kernel checks for one sign test `P ≥ 0` where `G ≥ 0` on a box. -/
def Terms.accepts (c : Cfg) (t : Tree) (x y kp kg FP FG : ℕ) (a b e : Axis) (P G : List Term) :
    Bool :=
  decide c.Good && a.ok && b.ok && e.ok && Terms.short a b e P && Terms.short a b e G &&
    Terms.fits c (Terms.homT a b e P) && Terms.fits c (Terms.homT a b e G) && c.okB x &&
    c.okB y && bindLo c x kp FP (Terms.conv c (Terms.homT a b e P)) &&
    bindUp c y kg FG (Terms.conv c (Terms.homT a b e G)) && check c t x y

/-- **A sign test on a box from integer data.** If the kernel accepts, then on the box of the
three axes, `P ≥ 0` wherever `G ≥ 0`. -/
theorem Terms.sound_box {c : Cfg} {t : Tree} {x y kp kg FP FG : ℕ} {a b e : Axis} {P G : List Term}
    (hA : Terms.accepts c t x y kp kg FP FG a b e P G = true) (z : Fin 3 → ℝ)
    (hz0 : z 0 ∈ Set.Icc a.lo a.hi) (hz1 : z 1 ∈ Set.Icc b.lo b.hi)
    (hz2 : z 2 ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev G z) : 0 ≤ Terms.ev P z := by
  simp only [Terms.accepts, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, ha⟩, hb⟩, he⟩, hsP⟩, hsG⟩, hfP⟩, hfG⟩, hx⟩, hy⟩, hbP⟩, hbG⟩, hchk⟩ := hA
  obtain ⟨da, sa⟩ := Axis.ok_spec ha
  obtain ⟨db, sb⟩ := Axis.ok_spec hb
  obtain ⟨de, se⟩ := Axis.ok_spec he
  obtain ⟨s0, hs0, e0⟩ := sa _ hz0
  obtain ⟨s1, hs1, e1⟩ := sb _ hz1
  obtain ⟨s2, hs2, e2⟩ := se _ hz2
  have hz : ![IPoly.ev a.1 s0 / a.2.1, IPoly.ev b.1 s1 / b.2.1, IPoly.ev e.1 s2 / e.2.1] = z := by
    rw [e0, e1, e2]; exact vec_eta z
  have hD : 0 < (a.2.1 : ℝ) ^ a.2.2 * (b.2.1 : ℝ) ^ b.2.2 * (e.2.1 : ℝ) ^ e.2.2 := by positivity
  have key := Terms.sound hc t hx hy hfP hfG hbP hbG hchk ![s0, s1, s2] (fun i => by
    fin_cases i <;> assumption)
  rw [Terms.ev_homT da.ne' db.ne' de.ne' hsP, Terms.ev_homT da.ne' db.ne' de.ne' hsG] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hz] at key
  exact nonneg_of_mul_nonneg_right (key (mul_nonneg hD.le hG)) hD

end Bind

end PackedBernstein
