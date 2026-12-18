/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinBind
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Root binding for sums of many products

`bindLoD` converts every factor of every term to the Bernstein basis of the box, coefficient by
coefficient (`IPoly.hom`, then `IPoly.bvec`). The kernel pays for each integer operation of these
conversions; with some thousand terms of degree `14` in each coordinate (the triple test of the
Jaswal reduction) the conversions alone no longer fit in memory.

The conversion `X ↦ bvec n (hom u d (pad N X))` is linear in the coefficients of `X`
(`IPoly.getD_bvec_hom`), so the packed root tensor of a sum of products is a combination of the
packed conversions of the unit vectors, which are computed once per axis (`cvec`):

`∑ₜ cₜ · hz(b₀, X'ₜ) · hz(b₁, Y'ₜ) · hz(b₂, Z'ₜ) = ∑ⱼ hz(b₀, cvec j) · ∑ₜ cₜ Xₜⱼ · y(Yₜ) · z(Zₜ)`,

with `y(Y) = ∑ⱼ Yⱼ hz(b₁, cvec j)` and `z` alike (`Terms.packedD_fast`). The kernel then works with
a few big numbers per term instead of some thousand coefficient operations.

* `bindLoF` is `bindLoD` computed this way, with a bound on the root tensor from the factors'
  coefficients (`Terms.bndF`) in place of `Terms.bnd`; `bindLoF_bindLo` shows that it implies
  `bindLo`.
* `Terms.acceptsF` is `Terms.accepts` with `bindLoF` for `P` and the layout test in closed form;
  `Terms.acceptsF_accepts`. `Terms.bindsF` is its part without the tree, for trees checked in
  several declarations.
-/

@[expose] public section

namespace PackedBernstein

open Finset

/-! ### Linearity of the conversion -/

/-- The unit coefficient list `xʲ`. -/
def unitL (j : ℕ) : List ℤ := List.replicate j 0 ++ [1]

theorem length_unitL (j : ℕ) : (unitL j).length = j + 1 := by simp [unitL]

theorem IPoly.ev_unitL (j : ℕ) (s : ℝ) : IPoly.ev (unitL j) s = s ^ j := by
  induction j with
  | zero => simp [unitL]
  | succ j ih =>
    rw [unitL, List.replicate_succ, List.cons_append, IPoly.ev_cons, ← unitL, ih]
    simp [pow_succ]
    ring

/-- Coefficients of a sum, a multiple and a shift. -/
theorem IPoly.getD_add : ∀ (p q : List ℤ) (k : ℕ),
    (IPoly.add p q).getD k 0 = p.getD k 0 + q.getD k 0
  | [], q, k => by simp [IPoly.add]
  | a :: p, [], k => by simp [IPoly.add]
  | a :: p, b :: q, k => by
    rcases k with _ | k
    · simp [IPoly.add]
    · simp only [IPoly.add, List.getD_cons_succ]; exact IPoly.getD_add p q k

theorem IPoly.getD_smul (c : ℤ) (p : List ℤ) (k : ℕ) :
    (IPoly.smul c p).getD k 0 = c * p.getD k 0 := by
  simp only [IPoly.smul, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases p[k]? with _ | v <;> simp

/-- `L` is the combination `∑ⱼ aⱼ Hⱼ`, coefficient by coefficient. -/
def IsComb (M : ℕ) (a : ℕ → ℤ) (H : ℕ → List ℤ) (L : List ℤ) : Prop :=
  ∀ k, L.getD k 0 = ∑ j ∈ range M, a j * (H j).getD k 0

theorem IPoly.isComb_mul {M : ℕ} {a : ℕ → ℤ} {H : ℕ → List ℤ} {q : List ℤ}
    (hq : IsComb M a H q) : ∀ u : List ℤ, IsComb M a (fun j => IPoly.mul u (H j)) (IPoly.mul u q)
  | [] => fun k => by simp [IPoly.mul]
  | [b] => fun k => by
    simp only [IPoly.mul, IPoly.getD_smul, hq k, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  | b :: c :: p => fun k => by
    simp only [IPoly.mul, IPoly.getD_add, IPoly.getD_smul, hq k, mul_sum]
    rcases k with _ | k
    · simp only [List.getD_cons_zero, add_zero]
      exact sum_congr rfl fun j _ => by ring
    · simp only [List.getD_cons_succ, IPoly.isComb_mul hq (c :: p) k, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring

theorem cons_headD_tail {L : List ℤ} (h : L ≠ []) : L = L.headD 0 :: L.tail := by
  cases L with
  | nil => exact absurd rfl h
  | cons a L => rfl

theorem IPoly.getD_hom_cons (u : List ℤ) (d x : ℤ) (T : List ℤ) (k : ℕ) :
    (IPoly.hom u d (x :: T)).getD k 0 =
      (if k = 0 then x * d ^ T.length else 0) + (IPoly.mul u (IPoly.hom u d T)).getD k 0 := by
  rw [IPoly.hom, IPoly.getD_add]
  rcases k with _ | k <;> simp

theorem IPoly.isComb_hom (u : List ℤ) (d : ℤ) {M : ℕ} (a : ℕ → ℤ) :
    ∀ (n : ℕ) (H : ℕ → List ℤ) (P : List ℤ), P.length = n → (∀ j ∈ range M, (H j).length = n) →
      IsComb M a H P → IsComb M a (fun j => IPoly.hom u d (H j)) (IPoly.hom u d P)
  | 0, H, P, hP, hH, _ => by
    intro k
    rw [List.eq_nil_of_length_eq_zero hP]
    refine (sum_eq_zero fun j hj => ?_).symm
    change a j * (IPoly.hom u d (H j)).getD k 0 = 0
    rw [List.eq_nil_of_length_eq_zero (hH j hj)]
    simp [IPoly.hom]
  | n + 1, H, P, hP, hH, hc => by
    have hne : ∀ j ∈ range M, H j ≠ [] := fun j hj h => by simpa [h] using hH j hj
    have hP' : P ≠ [] := fun h => by simp [h] at hP
    have h0 : P.headD 0 = ∑ j ∈ range M, a j * (H j).headD 0 := by
      have := hc 0
      rw [cons_headD_tail hP'] at this
      simp only [List.getD_cons_zero] at this
      rw [this]
      refine sum_congr rfl fun j hj => ?_
      conv_lhs => rw [cons_headD_tail (hne j hj)]
      rfl
    have ht : IsComb M a (fun j => (H j).tail) P.tail := fun k => by
      have := hc (k + 1)
      rw [cons_headD_tail hP'] at this
      simp only [List.getD_cons_succ] at this
      rw [this]
      refine sum_congr rfl fun j hj => ?_
      conv_lhs => rw [cons_headD_tail (hne j hj)]
      rfl
    have ih := IPoly.isComb_hom u d a n (fun j => (H j).tail) P.tail (by simp [hP])
      (fun j hj => by simp [hH j hj]) ht
    intro k
    change (IPoly.hom u d P).getD k 0 = ∑ j ∈ range M, a j * (IPoly.hom u d (H j)).getD k 0
    have hm := IPoly.isComb_mul ih u k
    simp only at hm
    have e : ∀ j ∈ range M, (IPoly.hom u d (H j)).getD k 0 =
        (if k = 0 then (H j).headD 0 * d ^ n else 0) +
          (IPoly.mul u (IPoly.hom u d (H j).tail)).getD k 0 := fun j hj => by
      conv_lhs => rw [cons_headD_tail (hne j hj)]
      rw [IPoly.getD_hom_cons, List.length_tail, hH j hj, Nat.add_sub_cancel]
    rw [sum_congr rfl fun j hj => by rw [e j hj], cons_headD_tail hP', IPoly.getD_hom_cons,
      List.length_tail, hP, Nat.add_sub_cancel, hm]
    simp only [mul_add, sum_add_distrib]
    congr 1
    split_ifs
    · rw [h0, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · simp

theorem IPoly.getD_pad (N : ℕ) (X : List ℤ) (k : ℕ) : (IPoly.pad N X).getD k 0 = X.getD k 0 := by
  simp only [IPoly.pad, List.getD_eq_getElem?_getD]
  rcases lt_or_ge k X.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h, List.getElem?_replicate]
    split_ifs <;> rfl

theorem getD_unitL (j k : ℕ) : (unitL j).getD k 0 = if k = j then 1 else 0 := by
  simp only [unitL, List.getD_eq_getElem?_getD]
  rcases lt_or_ge k j with h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate]
    simp [h, Nat.ne_of_lt h]
  · rw [List.getElem?_append_right (by simpa using h)]
    simp only [List.length_replicate]
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [Nat.ne_of_gt h']

/-- Coefficients of the change of variables are linear in the coefficients. -/
theorem IPoly.getD_hom (u : List ℤ) (d : ℤ) {N : ℕ} {X : List ℤ}
    (hX : X.length ≤ N + 1) (k : ℕ) :
    (IPoly.hom u d (IPoly.pad N X)).getD k 0 =
      ∑ j ∈ range (N + 1), X.getD j 0 * (IPoly.hom u d (IPoly.pad N (unitL j))).getD k 0 := by
  refine IPoly.isComb_hom u d _ (N + 1) _ _ (IPoly.length_pad hX) (fun j hj => ?_) ?_ k
  · refine IPoly.length_pad ?_
    rw [length_unitL]; have := mem_range.1 hj; omega
  · intro k
    simp only [IPoly.getD_pad, getD_unitL, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- `bcoef` is linear in the coefficients. -/
theorem IPoly.bcoef_lin (n : ℕ) {Q : List ℤ} {M : ℕ} (a : ℕ → ℤ) (H : ℕ → List ℤ)
    (hQ : ∀ k, Q.getD k 0 = ∑ j ∈ range M, a j * (H j).getD k 0) (i : ℕ) :
    IPoly.bcoef n Q i = ∑ j ∈ range M, a j * IPoly.bcoef n (H j) i := by
  simp only [IPoly.bcoef, IPoly.sum_map_range, hQ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

/-- Horner evaluation as a finite sum. -/
theorem hz_eq_sum (b : ℤ) (L : List ℤ) : hz b L = ∑ i ∈ range L.length, L.getD i 0 * b ^ i := by
  induction L with
  | nil => simp [hz]
  | cons a L ih =>
    rw [hz, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by ring

/-- The converted unit vector `xʲ`: column `j` of the conversion. -/
def cvec (n N : ℕ) (u : List ℤ) (d : ℤ) (j : ℕ) : List ℤ :=
  IPoly.bvec n (IPoly.hom u d (IPoly.pad N (unitL j)))

theorem IPoly.getD_bvec_hom (n : ℕ) (u : List ℤ) (d : ℤ) {N : ℕ} {X : List ℤ}
    (hX : X.length ≤ N + 1) (i : ℕ) :
    (IPoly.bvec n (IPoly.hom u d (IPoly.pad N X))).getD i 0 =
      ∑ j ∈ range (N + 1), X.getD j 0 * (cvec n N u d j).getD i 0 := by
  rcases le_or_gt i n with hi | hi
  · simp only [cvec, IPoly.bvec_getD _ hi]
    exact IPoly.bcoef_lin n _ _ (IPoly.getD_hom u d hX) i
  · have e : ∀ Q : List ℤ, (IPoly.bvec n Q).getD i 0 = 0 := fun Q => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [IPoly.length_bvec]; omega)]
      rfl
    rw [e]
    refine (sum_eq_zero fun j _ => ?_).symm
    rw [cvec, e, mul_zero]

/-- **The packed conversion is linear.** -/
theorem hz_bvec_hom (b : ℤ) (n : ℕ) (u : List ℤ) (d : ℤ) {N : ℕ} {X : List ℤ}
    (hX : X.length ≤ N + 1) :
    hz b (IPoly.bvec n (IPoly.hom u d (IPoly.pad N X))) =
      ∑ j ∈ range (N + 1), X.getD j 0 * hz b (cvec n N u d j) := by
  rw [hz_eq_sum, IPoly.length_bvec]
  simp only [IPoly.getD_bvec_hom n u d hX, sum_mul, hz_eq_sum, cvec, IPoly.length_bvec, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-! ### The packed root tensor by columns -/

/-- `∑ⱼ Yⱼ · hz(β, cvec j)`: the packed conversion of one factor (`colz_eq`). -/
def colz (β : ℤ) (n N : ℕ) (u : List ℤ) (d : ℤ) (Y : List ℤ) : ℤ :=
  ((List.range (N + 1)).map fun j => Y.getD j 0 * hz β (cvec n N u d j)).sum

theorem colz_eq (β : ℤ) (n N : ℕ) (u : List ℤ) (d : ℤ) {Y : List ℤ} (hY : Y.length ≤ N + 1) :
    colz β n N u d Y = hz β (IPoly.bvec n (IPoly.hom u d (IPoly.pad N Y))) := by
  rw [colz, IPoly.sum_map_range, hz_bvec_hom β n u d hY]

/-- The packed root tensor of `Terms.conv c (Terms.homT a b e T)`, without the offset, summed by the
columns of the first axis. -/
def Terms.packedF (c : Cfg) (F : ℕ) (a b e : Axis) (T : List Term) : ℤ :=
  ((List.range (a.2.2 + 1)).map fun j =>
    hz ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) (cvec (c.deg 0) a.2.2 a.1 a.2.1 j) *
      (T.map fun t => t.1 * t.2.1.getD j 0 *
        (colz ((2 ^ (F * c.n2) : ℕ) : ℤ) (c.deg 1) b.2.2 b.1 b.2.1 t.2.2.1 *
          colz ((2 ^ F : ℕ) : ℤ) (c.deg 2) e.2.2 e.1 e.2.1 t.2.2.2)).sum).sum

theorem List.sum_map_finsetSum {α : Type*} (T : List α) (s : Finset ℕ) (f : α → ℕ → ℤ) :
    (T.map fun t => ∑ j ∈ s, f t j).sum = ∑ j ∈ s, (T.map fun t => f t j).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [ih, sum_add_distrib]

theorem Terms.short_spec {a b e : Axis} {T : List Term} (h : Terms.short a b e T = true) :
    ∀ t ∈ T, t.2.1.length ≤ a.2.2 + 1 ∧ t.2.2.1.length ≤ b.2.2 + 1 ∧
      t.2.2.2.length ≤ e.2.2 + 1 := by
  intro t ht
  simp only [Terms.short, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(h t ht).1.1, (h t ht).1.2, (h t ht).2⟩

/-- **The packed root tensor by columns.** -/
theorem Terms.packedD_fast (c : Cfg) (F : ℕ) {a b e : Axis} {T : List Term}
    (hs : Terms.short a b e T = true) :
    Terms.packedD c F (Terms.conv c (Terms.homT a b e T)) =
      Terms.packedF c F a b e T + ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ) := by
  have hl := Terms.short_spec hs
  rw [Terms.packedD, Terms.packedF, IPoly.sum_map_range, Terms.conv, Terms.homT, List.map_map,
    List.map_map]
  congr 1
  have e : ∀ t ∈ T, (((fun t : Term => t.1 * hz ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) t.2.1 *
      hz ((2 ^ (F * c.n2) : ℕ) : ℤ) t.2.2.1 * hz ((2 ^ F : ℕ) : ℤ) t.2.2.2) ∘
      fun t : Term => (t.1, IPoly.bvec (c.deg 0) t.2.1, IPoly.bvec (c.deg 1) t.2.2.1,
        IPoly.bvec (c.deg 2) t.2.2.2)) ∘
      fun t : Term => (t.1, IPoly.hom a.1 a.2.1 (IPoly.pad a.2.2 t.2.1),
        IPoly.hom b.1 b.2.1 (IPoly.pad b.2.2 t.2.2.1),
        IPoly.hom e.1 e.2.1 (IPoly.pad e.2.2 t.2.2.2)))
      t = ∑ j ∈ range (a.2.2 + 1), hz ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ)
        (cvec (c.deg 0) a.2.2 a.1 a.2.1 j) * (t.1 * t.2.1.getD j 0 *
          (colz ((2 ^ (F * c.n2) : ℕ) : ℤ) (c.deg 1) b.2.2 b.1 b.2.1 t.2.2.1 *
            colz ((2 ^ F : ℕ) : ℤ) (c.deg 2) e.2.2 e.1 e.2.1 t.2.2.2)) := by
    intro t ht
    obtain ⟨h0, h1, h2⟩ := hl t ht
    simp only [Function.comp, hz_bvec_hom _ _ _ _ h0, ← colz_eq _ _ _ _ _ h1,
      ← colz_eq _ _ _ _ _ h2, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [List.map_congr_left e, List.sum_map_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [List.sum_map_mul_left]

/-! ### A bound on the root tensor from the factors -/

/-- The sum of the absolute values of a list. -/
def sabs (X : List ℤ) : ℤ := (X.map fun v => |v|).sum

/-- The largest entry of the converted unit vectors `cvec n N u d j`, `j ≤ N`. -/
def cmax (n N : ℕ) (u : List ℤ) (d : ℤ) : ℤ :=
  ((List.range (N + 1)).map fun j => maxAbs (cvec n N u d j)).foldr max 0

/-- A bound for every entry of the root tensor of `Terms.conv c (Terms.homT a b e T)`. -/
def Terms.bndF (c : Cfg) (a b e : Axis) (T : List Term) : ℤ :=
  (T.map fun t => |t.1| * (sabs t.2.1 * sabs t.2.2.1 * sabs t.2.2.2)).sum *
    (cmax (c.deg 0) a.2.2 a.1 a.2.1 * cmax (c.deg 1) b.2.2 b.1 b.2.1 *
      cmax (c.deg 2) e.2.2 e.1 e.2.1)

theorem le_foldr_max {L : List ℤ} {v : ℤ} (h : v ∈ L) : v ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_nonneg (L : List ℤ) : 0 ≤ L.foldr max 0 := by
  induction L with
  | nil => simp
  | cons a L ih => exact ih.trans (le_max_right _ _)

theorem maxAbs_le {L : List ℤ} {M : ℤ} (h0 : 0 ≤ M) (h : ∀ i, |L.getD i 0| ≤ M) :
    maxAbs L ≤ M := by
  induction L with
  | nil => simpa [maxAbs]
  | cons a L ih =>
    simp only [maxAbs, List.foldr_cons] at ih ⊢
    exact max_le (by simpa using h 0) (ih fun i => by simpa using h (i + 1))

theorem sabs_eq_sum {X : List ℤ} {N : ℕ} (hX : X.length ≤ N + 1) :
    sabs X = ∑ j ∈ range (N + 1), |X.getD j 0| := by
  induction X generalizing N with
  | nil => simp [sabs]
  | cons a X ih =>
    rcases N with _ | N
    · simp only [List.length_cons] at hX
      have : X = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp [sabs]
    · rw [sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih (N := N) (by simpa using hX)]
      simp [sabs, add_comm]

theorem sabs_nonneg (X : List ℤ) : 0 ≤ sabs X :=
  List.sum_nonneg fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact abs_nonneg v

theorem maxAbs_bvec_hom (n N : ℕ) (u : List ℤ) (d : ℤ) {X : List ℤ} (hX : X.length ≤ N + 1) :
    maxAbs (IPoly.bvec n (IPoly.hom u d (IPoly.pad N X))) ≤ sabs X * cmax n N u d := by
  refine maxAbs_le (mul_nonneg (sabs_nonneg X) (foldr_max_nonneg _)) fun i => ?_
  rw [IPoly.getD_bvec_hom n u d hX, sabs_eq_sum hX, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_getD_le_maxAbs _ i).trans (le_foldr_max ?_))
    (abs_nonneg _)
  exact List.mem_map.2 ⟨j, List.mem_range.2 (mem_range.1 hj), rfl⟩

theorem Terms.bnd_le_bndF (c : Cfg) {a b e : Axis} {T : List Term}
    (hs : Terms.short a b e T = true) :
    Terms.bnd (Terms.conv c (Terms.homT a b e T)) ≤ Terms.bndF c a b e T := by
  have hl := Terms.short_spec hs
  rw [Terms.bnd, Terms.bndF, Terms.conv, Terms.homT, List.map_map, List.map_map,
    ← List.sum_map_mul_right]
  refine List.sum_le_sum fun t ht => ?_
  obtain ⟨h0, h1, h2⟩ := hl t ht
  simp only [Function.comp]
  have m0 := maxAbs_bvec_hom (c.deg 0) a.2.2 a.1 a.2.1 h0
  have m1 := maxAbs_bvec_hom (c.deg 1) b.2.2 b.1 b.2.1 h1
  have m2 := maxAbs_bvec_hom (c.deg 2) e.2.2 e.1 e.2.1 h2
  have := maxAbs_nonneg (IPoly.bvec (c.deg 0) (IPoly.hom a.1 a.2.1 (IPoly.pad a.2.2 t.2.1)))
  have := maxAbs_nonneg (IPoly.bvec (c.deg 1) (IPoly.hom b.1 b.2.1 (IPoly.pad b.2.2 t.2.2.1)))
  have := maxAbs_nonneg (IPoly.bvec (c.deg 2) (IPoly.hom e.1 e.2.1 (IPoly.pad e.2.2 t.2.2.2)))
  have hA := mul_nonneg (sabs_nonneg t.2.1) (foldr_max_nonneg
    ((List.range (a.2.2 + 1)).map fun j => maxAbs (cvec (c.deg 0) a.2.2 a.1 a.2.1 j)))
  have hB := maxAbs_nonneg (IPoly.bvec (c.deg 1) (IPoly.hom b.1 b.2.1 (IPoly.pad b.2.2 t.2.2.1)))
  have hC := maxAbs_nonneg (IPoly.bvec (c.deg 2) (IPoly.hom e.1 e.2.1 (IPoly.pad e.2.2 t.2.2.2)))
  have hB' := mul_nonneg (sabs_nonneg t.2.2.1) (foldr_max_nonneg
    ((List.range (b.2.2 + 1)).map fun j => maxAbs (cvec (c.deg 1) b.2.2 b.1 b.2.1 j)))
  simp only [cmax] at m0 m1 m2 ⊢
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul m0 m1 hB hA) m2 hC
    (mul_nonneg hA hB')) (abs_nonneg t.1)).trans (le_of_eq ?_)
  ring

/-! ### The binding test and the acceptance test -/

/-- `bindLoD` for the terms `Terms.conv c (Terms.homT a b e T)`, with the packed root tensor by
columns (`Terms.packedF`) and the bound `Terms.bndF`. -/
def bindLoF (c : Cfg) (x k F : ℕ) (a b e : Axis) (T : List Term) : Bool :=
  decide (Terms.bndF c a b e T < ((2 ^ (F - 1) : ℕ) : ℤ)) && decide (0 < F) &&
    ((List.range c.N).zip (digs F 16 c.N (Terms.packedF c F a b e T +
      ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat)).all fun p =>
      decide (((c.field x p.1 : ℤ) - c.O) * ((2 ^ k : ℕ) : ℤ) + ((2 ^ (F - 1) : ℕ) : ℤ) ≤
        (p.2 : ℤ))

theorem bindLoF_bindLoD {c : Cfg} {x k F : ℕ} {a b e : Axis} {T : List Term}
    (hs : Terms.short a b e T = true) (h : bindLoF c x k F a b e T = true) :
    bindLoD c x k F (Terms.conv c (Terms.homT a b e T)) = true := by
  simp only [bindLoF, bindLoD, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hB, hF⟩, hall⟩ := h
  refine ⟨⟨(Terms.bnd_le_bndF c hs).trans_lt hB, hF⟩, ?_⟩
  rw [Terms.packedD_fast c F hs]
  exact hall

theorem IPoly.length_add : ∀ p q : List ℤ, (IPoly.add p q).length = max p.length q.length
  | [], q => by simp [IPoly.add]
  | a :: p, [] => by simp [IPoly.add]
  | a :: p, b :: q => by simp [IPoly.add, IPoly.length_add p q]

theorem IPoly.length_mul_two (u0 u1 : ℤ) (q : List ℤ) :
    (IPoly.mul [u0, u1] q).length = q.length + 1 := by
  simp [IPoly.mul, IPoly.length_add, IPoly.smul]

theorem IPoly.length_hom (u0 u1 d : ℤ) : ∀ L : List ℤ, (IPoly.hom [u0, u1] d L).length = L.length
  | [] => rfl
  | x :: L => by
    rw [IPoly.hom, IPoly.length_add, IPoly.length_mul_two, IPoly.length_hom u0 u1 d L]
    simp

theorem Axis.ok_two {a : Axis} (h : a.ok = true) : ∃ u0 u1, a.1 = [u0, u1] := by
  obtain ⟨l, d, N⟩ := a
  match l, h with
  | [u, w], _ => exact ⟨u, w, rfl⟩

theorem fits_homT {c : Cfg} {a b e : Axis} {T : List Term} (ha : a.ok = true) (hb : b.ok = true)
    (he : e.ok = true) (hs : Terms.short a b e T = true) (h0 : a.2.2 + 1 ≤ c.n0)
    (h1 : b.2.2 + 1 ≤ c.n1) (h2 : e.2.2 + 1 ≤ c.n2) : Terms.fits c (Terms.homT a b e T) = true := by
  obtain ⟨a0, a1, ea⟩ := Axis.ok_two ha
  obtain ⟨b0, b1, eb⟩ := Axis.ok_two hb
  obtain ⟨e0, e1, ee⟩ := Axis.ok_two he
  have hl := Terms.short_spec hs
  simp only [Terms.fits, Terms.homT, List.all_map, List.all_eq_true, Function.comp,
    Bool.and_eq_true, decide_eq_true_eq]
  intro t ht
  obtain ⟨l0, l1, l2⟩ := hl t ht
  rw [ea, eb, ee, IPoly.length_hom, IPoly.length_hom, IPoly.length_hom, IPoly.length_pad l0,
    IPoly.length_pad l1, IPoly.length_pad l2]
  exact ⟨⟨h0, h1⟩, h2⟩

/-- `Terms.acceptsD` with `bindLoF` for `P` and the layout test for `P` in closed form, without
the tree. -/
def Terms.bindsF (c : Cfg) (x y kp kg FP FG : ℕ) (a b e : Axis) (P G : List Term) : Bool :=
  decide c.Good && a.ok && b.ok && e.ok && Terms.short a b e P && Terms.short a b e G &&
    decide (a.2.2 + 1 ≤ c.n0) && decide (b.2.2 + 1 ≤ c.n1) && decide (e.2.2 + 1 ≤ c.n2) &&
    Terms.fits c (Terms.homT a b e G) && c.okB x && c.okB y && bindLoF c x kp FP a b e P &&
    bindUp c y kg FG (Terms.conv c (Terms.homT a b e G))

/-- `Terms.bindsF` and the tree. -/
def Terms.acceptsF (c : Cfg) (t : Tree) (x y kp kg FP FG : ℕ) (a b e : Axis) (P G : List Term) :
    Bool :=
  Terms.bindsF c x y kp kg FP FG a b e P G && check c t x y

theorem Terms.acceptsF_of_bindsF {c : Cfg} {t : Tree} {x y kp kg FP FG : ℕ} {a b e : Axis}
    {P G : List Term} (h1 : Terms.bindsF c x y kp kg FP FG a b e P G = true)
    (h2 : check c t x y = true) : Terms.acceptsF c t x y kp kg FP FG a b e P G = true := by
  rw [Terms.acceptsF, h1, h2]
  rfl

theorem Terms.acceptsF_accepts {c : Cfg} {t : Tree} {x y kp kg FP FG : ℕ} {a b e : Axis}
    {P G : List Term} (h : Terms.acceptsF c t x y kp kg FP FG a b e P G = true) :
    Terms.accepts c t x y kp kg FP FG a b e P G = true := by
  simp only [Terms.acceptsF, Terms.bindsF, Terms.accepts, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, ha⟩, hb⟩, he⟩, hsP⟩, hsG⟩, h0⟩, h1⟩, h2⟩, hfG⟩, hx⟩, hy⟩, hbP⟩, hbG⟩,
    hchk⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, ha⟩, hb⟩, he⟩, hsP⟩, hsG⟩, fits_homT ha hb he hsP h0 h1 h2⟩, hfG⟩, hx⟩,
    hy⟩, bindLoD_bindLo (bindLoF_bindLoD hsP hbP)⟩, hbG⟩, hchk⟩

/-! ### The binding in several declarations

The kernel keeps the intermediate numbers of a declaration until it is checked. A sum of many
products is bound in chunks of terms (`chunk s i P`), each against its own rounded root `xs i` in a
layout `cP` of the same shape (wide enough for the chunk's root), one declaration each; the root
`x` of the tree is at most the sum of the chunks' roots, field by field (`sumOK`). -/

/-- Terms `i s, …, i s + s - 1` of `P`. -/
def chunk (s i : ℕ) (P : List Term) : List Term := (P.drop (i * s)).take s

theorem flatMap_chunk (s : ℕ) : ∀ (k : ℕ) (P : List Term), P.length ≤ k * s →
    (List.range k).flatMap (fun i => chunk s i P) = P := by
  intro k
  induction k with
  | zero =>
    intro P h
    have : P.length = 0 := by simpa using h
    simp [List.eq_nil_of_length_eq_zero this]
  | succ k ih =>
    intro P h
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hk : P.length ≤ k * s
    · rw [ih P hk, chunk, List.drop_eq_nil_of_le hk, List.take_nil, List.append_nil]
    · have e : (List.range k).flatMap (fun i => chunk s i P) = P.take (k * s) := by
        rw [← ih (P.take (k * s)) (by simp)]
        refine List.flatMap_congr fun i hi => ?_
        have hi' := List.mem_range.1 hi
        simp only [chunk, List.drop_take]
        rw [List.take_take]
        congr 1
        have : i * s + s ≤ k * s := by nlinarith
        omega
      rw [e, chunk, List.take_of_length_le (l := P.drop (k * s)) (by simp; nlinarith),
        List.take_append_drop]

theorem Terms.rt_append (B B' : List Term) (k : Fin 3 → ℕ) :
    Terms.rt (B ++ B') k = Terms.rt B k + Terms.rt B' k := by
  simp [Terms.rt, List.map_append, List.sum_append]

theorem Terms.rt_conv_homT_flatMap (c : Cfg) (a b e : Axis) (f : ℕ → List Term) (k : Fin 3 → ℕ) :
    ∀ n, Terms.rt (Terms.conv c (Terms.homT a b e ((List.range n).flatMap f))) k =
      ∑ i ∈ range n, Terms.rt (Terms.conv c (Terms.homT a b e (f i))) k
  | 0 => by simp [Terms.rt, Terms.conv, Terms.homT]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, sum_range_succ,
      ← Terms.rt_conv_homT_flatMap c a b e f k n, Terms.homT, Terms.homT, Terms.homT,
      List.map_append, Terms.conv, Terms.conv, Terms.conv, List.map_append, Terms.rt_append]

theorem Terms.short_chunk {a b e : Axis} {P : List Term} (h : Terms.short a b e P = true)
    (s i : ℕ) : Terms.short a b e (chunk s i P) = true := by
  simp only [Terms.short, List.all_eq_true] at h ⊢
  exact fun t ht => h t (List.mem_of_mem_drop (List.mem_of_mem_take ht))

/-- The fields of `x` are at most the sums of the fields of the chunks' roots `xs` (in `cP`). -/
def sumOK (c cP : Cfg) (x : ℕ) (xs : List ℕ) : Bool :=
  (List.range c.N).all fun m =>
    decide ((c.field x m : ℤ) - c.O ≤ (xs.map fun xi => (cP.field xi m : ℤ) - cP.O).sum)

theorem Terms.conv_shape {c cP : Cfg} (h0 : cP.n0 = c.n0) (h1 : cP.n1 = c.n1) (h2 : cP.n2 = c.n2)
    (T : List Term) : Terms.conv cP T = Terms.conv c T := by
  simp [Terms.conv, Cfg.deg, h0, h1, h2]

/-- **Binding in chunks.** -/
theorem bind_chunks {c cP : Cfg} (hc : c.Good) (hcP : cP.Good) (h0 : cP.n0 = c.n0)
    (h1 : cP.n1 = c.n1) (h2 : cP.n2 = c.n2) {a b e : Axis} {P : List Term}
    (hs : Terms.short a b e P = true) {s k kp : ℕ} (hk : P.length ≤ k * s) {x : ℕ}
    {xs Fs : List ℕ} (hl : xs.length = k)
    (hb : ∀ i < k, bindLoF cP (xs.getD i 0) kp (Fs.getD i 0) a b e (chunk s i P) = true)
    (hsum : sumOK c cP x xs = true) :
    ∀ kk, c.Valid kk → (c.decode x kk : ℝ) ≤
      (Terms.rt (Terms.conv c (Terms.homT a b e P)) kk : ℝ) / 2 ^ kp := by
  intro kk hkk
  have hv : cP.Valid kk := by
    intro i; have := hkk i; fin_cases i <;> simp_all [Cfg.deg]
  have hidx : cP.idx kk = c.idx kk := by simp [Cfg.idx, h1, h2]
  have hN : c.N = cP.N := by simp [Cfg.N, h0, h1, h2]
  have hm : c.idx kk < c.N := by
    obtain ⟨k0, k1, k2⟩ := hc.valid_lt hkk; exact idx_lt k0 k1 k2
  have hsm : ((c.field x (c.idx kk) : ℤ) - c.O) ≤
      (xs.map fun xi => (cP.field xi (c.idx kk) : ℤ) - cP.O).sum := by
    simp only [sumOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsum
    exact hsum _ hm
  have hpart : ∀ i < k, ((cP.decode (xs.getD i 0) kk : ℤ) : ℝ) ≤
      (Terms.rt (Terms.conv c (Terms.homT a b e (chunk s i P))) kk : ℝ) / 2 ^ kp := by
    intro i hi
    have := bindLo_spec hcP (bindLoD_bindLo (bindLoF_bindLoD (Terms.short_chunk hs s i)
      (hb i hi))) kk hv
    rwa [Terms.conv_shape h0 h1 h2] at this
  rw [← flatMap_chunk s k P hk, Terms.rt_conv_homT_flatMap, Int.cast_sum, sum_div]
  have e : (xs.map fun xi => (cP.field xi (c.idx kk) : ℤ) - cP.O).sum =
      ∑ i ∈ range k, cP.decode (xs.getD i 0) kk := by
    rw [← hl]
    clear hpart hsm hb hl hsum
    induction xs with
    | nil => simp
    | cons x0 xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ']
      simp [Cfg.decode, hidx, add_comm]
  calc (c.decode x kk : ℝ) = (((c.field x (c.idx kk) : ℤ) - c.O : ℤ) : ℝ) := by
        simp [Cfg.decode]
    _ ≤ ((∑ i ∈ range k, cP.decode (xs.getD i 0) kk : ℤ) : ℝ) := by
        rw [← e]; exact_mod_cast hsm
    _ ≤ _ := by
        push_cast
        exact sum_le_sum fun i hi => hpart i (mem_range.1 hi)

open MvPolynomial in
/-- `Terms.sound` with the lower bounds of the root tensor of `P` as a hypothesis. -/
theorem Terms.sound_spec {c : Cfg} (h : c.Good) (t : Tree) {x y kp kg FG : ℕ} {P G : List Term}
    (hx : c.okB x = true) (hy : c.okB y = true) (hP : Terms.fits c P = true)
    (hG : Terms.fits c G = true)
    (hp : ∀ k, c.Valid k → (c.decode x k : ℝ) ≤ (Terms.rt (Terms.conv c P) k : ℝ) / 2 ^ kp)
    (hbG : bindUp c y kg FG (Terms.conv c G) = true) (hc : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ Terms.ev P z := by
  have hF : 0 < ∏ i, ((c.deg i).factorial : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have key := check_sound_of_good h t (Cfg.okB_spec hx) (Cfg.okB_spec hy)
    (fun k => (Terms.rt (Terms.conv c P) k : ℝ) / 2 ^ kp)
    (fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg) hp (bindUp_spec h hbG)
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

/-- `Terms.sound_box` with the lower bounds of the root tensor of `P` as a hypothesis (from
`bind_chunks`). -/
theorem Terms.sound_box_spec {c : Cfg} {t : Tree} {x y kp kg FG : ℕ} {a b e : Axis}
    {P G : List Term} (hc : c.Good) (ha : a.ok = true) (hb : b.ok = true) (he : e.ok = true)
    (hsP : Terms.short a b e P = true) (hsG : Terms.short a b e G = true)
    (h0 : a.2.2 + 1 ≤ c.n0) (h1 : b.2.2 + 1 ≤ c.n1) (h2 : e.2.2 + 1 ≤ c.n2)
    (hfG : Terms.fits c (Terms.homT a b e G) = true) (hx : c.okB x = true)
    (hy : c.okB y = true)
    (hp : ∀ k, c.Valid k → (c.decode x k : ℝ) ≤
      (Terms.rt (Terms.conv c (Terms.homT a b e P)) k : ℝ) / 2 ^ kp)
    (hbG : bindUp c y kg FG (Terms.conv c (Terms.homT a b e G)) = true)
    (hchk : check c t x y = true) (z : Fin 3 → ℝ)
    (hz0 : z 0 ∈ Set.Icc a.lo a.hi) (hz1 : z 1 ∈ Set.Icc b.lo b.hi)
    (hz2 : z 2 ∈ Set.Icc e.lo e.hi) (hG : 0 ≤ Terms.ev G z) : 0 ≤ Terms.ev P z := by
  obtain ⟨da, sa⟩ := Axis.ok_spec ha
  obtain ⟨db, sb⟩ := Axis.ok_spec hb
  obtain ⟨de, se⟩ := Axis.ok_spec he
  obtain ⟨s0, hs0, e0⟩ := sa _ hz0
  obtain ⟨s1, hs1, e1⟩ := sb _ hz1
  obtain ⟨s2, hs2, e2⟩ := se _ hz2
  have hz : ![IPoly.ev a.1 s0 / a.2.1, IPoly.ev b.1 s1 / b.2.1, IPoly.ev e.1 s2 / e.2.1] = z := by
    rw [e0, e1, e2]; exact vec_eta z
  have hD : 0 < (a.2.1 : ℝ) ^ a.2.2 * (b.2.1 : ℝ) ^ b.2.2 * (e.2.1 : ℝ) ^ e.2.2 := by positivity
  have key := Terms.sound_spec hc t hx hy (fits_homT ha hb he hsP h0 h1 h2) hfG hp hbG hchk
    ![s0, s1, s2] (fun i => by fin_cases i <;> assumption)
  rw [Terms.ev_homT da.ne' db.ne' de.ne' hsP, Terms.ev_homT da.ne' db.ne' de.ne' hsG] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hz] at key
  exact nonneg_of_mul_nonneg_right (key (mul_nonneg hD.le hG)) hD

end PackedBernstein
