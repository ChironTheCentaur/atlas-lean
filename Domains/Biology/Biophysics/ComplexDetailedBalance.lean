/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex balancing and detailed balancing under formal balancing

This file proves Theorem 1.1 of Dickenstein–Pérez Millán (2011): for a finite reversible
mass-action system, the rate constants are formally balanced and the system is complex balanced
if and only if the system is detailed balanced.

## Proof outline

1. **Detailed balance ⇒ formal + complex balance.** Summing `κ_{ij} c^{y_i} = κ_{ji} c^{y_j}`
   over `j` gives complex balance; multiplying along any cycle `v_0 → ⋯ → v_{m+2} → v_0` cancels
   the positive product `∏_i c^{y_{v_i}}` by cyclic shift invariance.
2. **Formal balance ⇒ closed-walk ratio product equals `1`.** Strong induction on the length of a
   closed walk: lengths `0` and `2` are direct, length `1` is ruled out by `κ_{ii} = 0`, simple
   cycles of length `≥ 3` invoke formal balance, and non-simple closed walks split at a repeated
   vertex into two strictly shorter closed walks.
3. **Componentwise detailed-balance potential `π > 0`.** Picking one canonical representative per
   connected component of the positive-rate graph and defining `π(u)` as the path ratio product
   from its representative yields `κ_{ij} π_i = κ_{ji} π_j` for all `i, j`.
4. **Dirichlet energy identity.** Setting `w_{ij} = κ_{ij} π_i = w_{ji} ≥ 0` and
   `r_i = c^{y_i} / π_i`, complex balance reads `∑_j w_{ij} (r_j - r_i) = 0`, so
   `∑_i ∑_j w_{ij} (r_i - r_j)^2 = 0`. Hence `r_i = r_j` on every positive edge, giving detailed
   balance for the same concentration vector `c`.

## References

* A. Dickenstein, M. Pérez Millán, *How far is complex balancing from detailed balancing?*,
  Bull. Math. Biol. 73 (2011), 811–828, Theorem 1.1.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.ComplexDetailedBalance

variable {V S : Type*} [Fintype V] [Fintype S]

/-- The monomial `c^y = ∏_s c_s ^ y_s`. -/
noncomputable def monomial (c : S → ℝ) (y : S → ℕ) : ℝ :=
  ∏ s, c s ^ y s

/-- `κ` is the rate matrix of a reversible mass-action system on the vertices `V`: no loops,
nonnegative entries, and `κ i j > 0` exactly when `κ j i > 0`. -/
def IsReversibleRates (κ : V → V → ℝ) : Prop :=
  (∀ i, κ i i = 0) ∧ (∀ i j, 0 ≤ κ i j) ∧ ∀ i j, 0 < κ i j → 0 < κ j i

/-- The system is complex balanced: some positive `c` has
`∑_j κ_{ji} c^{y_j} = (∑_j κ_{ij}) c^{y_i}` at every vertex `i`. -/
def IsComplexBalanced (y : V → S → ℕ) (κ : V → V → ℝ) : Prop :=
  ∃ c : S → ℝ, (∀ s, 0 < c s) ∧
    ∀ i, ∑ j, κ j i * monomial c (y j) = (∑ j, κ i j) * monomial c (y i)

/-- The system is detailed balanced: some positive `c` has `κ_{ij} c^{y_i} = κ_{ji} c^{y_j}`
for all vertices `i`, `j`. -/
def IsDetailedBalanced (y : V → S → ℕ) (κ : V → V → ℝ) : Prop :=
  ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ ∀ i j, κ i j * monomial c (y i) = κ j i * monomial c (y j)

/-- The rate constants are formally balanced: for every simple cycle of length `m + 3 ≥ 3`
along positive-rate edges, the forward and reverse edge-rate products agree. -/
def IsFormallyBalanced (κ : V → V → ℝ) : Prop :=
  ∀ (m : ℕ) (v : Fin (m + 3) → V), Function.Injective v →
    (∀ i, 0 < κ (v i) (v (i + 1))) →
      ∏ i, κ (v i) (v (i + 1)) = ∏ i, κ (v (i + 1)) (v i)

/-! ### Walk helpers and closed-walk ratio product -/

private def ValidWalk {W : Type*} (κ : W → W → ℝ) : List W → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => 0 < κ a b ∧ ValidWalk κ (b :: rest)

private noncomputable def ratioProd {W : Type*} (κ : W → W → ℝ) : List W → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: rest => (κ a b / κ b a) * ratioProd κ (b :: rest)

private lemma validWalk_append_cons {W : Type*} {κ : W → W → ℝ} {p q : List W} {b : W} :
    ValidWalk κ (p ++ b :: q) ↔ ValidWalk κ (p ++ [b]) ∧ ValidWalk κ (b :: q) := by
  induction p with
  | nil => simp [ValidWalk]
  | cons a rest ih =>
    cases rest with
    | nil => simp [ValidWalk]
    | cons c tail =>
      change (0 < κ a c ∧ ValidWalk κ ((c :: tail) ++ b :: q)) ↔
        (0 < κ a c ∧ ValidWalk κ ((c :: tail) ++ [b])) ∧ ValidWalk κ (b :: q)
      rw [ih, and_assoc]

private lemma ratioProd_append_cons {W : Type*} {κ : W → W → ℝ} {p q : List W} {b : W} :
    ratioProd κ (p ++ b :: q) = ratioProd κ (p ++ [b]) * ratioProd κ (b :: q) := by
  induction p with
  | nil => simp [ratioProd]
  | cons a rest ih =>
    cases rest with
    | nil => simp [ratioProd]
    | cons c tail =>
      change (κ a c / κ c a) * ratioProd κ ((c :: tail) ++ b :: q) =
        ((κ a c / κ c a) * ratioProd κ ((c :: tail) ++ [b])) * ratioProd κ (b :: q)
      rw [ih, mul_assoc]

private lemma validWalk_reverse {W : Type*} {κ : W → W → ℝ}
    (hrev : ∀ i j, 0 < κ i j → 0 < κ j i) {p : List W} (hp : ValidWalk κ p) :
    ValidWalk κ p.reverse := by
  induction p with
  | nil => simp [ValidWalk]
  | cons a rest ih =>
    cases rest with
    | nil => simp [ValidWalk]
    | cons b tail =>
      rcases hp with ⟨hab, htail⟩
      have hrev_tail : ValidWalk κ (b :: tail).reverse := ih htail
      have heq : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
      rw [heq, validWalk_append_cons]
      refine ⟨by simpa using hrev_tail, hrev a b hab, trivial⟩

private lemma ratioProd_reverse {W : Type*} {κ : W → W → ℝ}
    (hrev : ∀ i j, 0 < κ i j → 0 < κ j i) {p : List W} (hp : ValidWalk κ p) :
    ratioProd κ p.reverse = (ratioProd κ p)⁻¹ := by
  induction p with
  | nil => simp [ratioProd]
  | cons a rest ih =>
    cases rest with
    | nil => simp [ratioProd]
    | cons b tail =>
      rcases hp with ⟨hab, htail⟩
      have hba : 0 < κ b a := hrev a b hab
      have hrev_tail : ratioProd κ (b :: tail).reverse = (ratioProd κ (b :: tail))⁻¹ := ih htail
      have heq : (a :: b :: tail).reverse = tail.reverse ++ b :: [a] := by simp
      rw [heq, ratioProd_append_cons]
      have htail_eq : tail.reverse ++ [b] = (b :: tail).reverse := by simp
      rw [htail_eq, hrev_tail]
      change (ratioProd κ (b :: tail))⁻¹ * ((κ b a / κ a b) * 1) =
        ((κ a b / κ b a) * ratioProd κ (b :: tail))⁻¹
      rw [mul_one, mul_inv, inv_div, mul_comm]

private lemma ratioProd_pos {W : Type*} {κ : W → W → ℝ}
    (hrev : ∀ i j, 0 < κ i j → 0 < κ j i) {p : List W} (hp : ValidWalk κ p) :
    0 < ratioProd κ p := by
  induction p with
  | nil => simp [ratioProd]
  | cons a rest ih =>
    cases rest with
    | nil => simp [ratioProd]
    | cons b tail =>
      rcases hp with ⟨hab, htail⟩
      exact mul_pos (div_pos hab (hrev a b hab)) (ih htail)

private lemma exists_split_of_not_nodup {W : Type*} {L : List W} (h : ¬ L.Nodup) :
    ∃ (A B C : List W) (w : W), L = A ++ w :: (B ++ w :: C) := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    by_cases hmem : a ∈ rest
    · obtain ⟨B, C, rfl⟩ := List.append_of_mem hmem
      exact ⟨[], B, C, a, rfl⟩
    · have hrest : ¬ rest.Nodup := fun hr => h ⟨hmem, hr⟩
      obtain ⟨A, B, C, w, rfl⟩ := ih hrest
      exact ⟨a :: A, B, C, w, rfl⟩

private lemma validWalk_append_singleton_getElem {W : Type*} {κ : W → W → ℝ}
    {L : List W} {last : W} (hvalid : ValidWalk κ (L ++ [last])) :
    ∀ i : Fin L.length,
      0 < κ L[i.1] (if h : i.1 + 1 < L.length then L[i.1 + 1] else last) := by
  induction L with
  | nil => intro i; exact Fin.elim0 i
  | cons a rest ih =>
    intro i
    cases rest with
    | nil =>
      simpa using hvalid.1
    | cons b tail =>
      rcases hvalid with ⟨hab, htail⟩
      cases i using Fin.cases with
      | zero => simpa using hab
      | succ j =>
        have hj := ih htail j
        simpa [Fin.val_succ] using hj

private lemma ratioProd_append_singleton_eq {W : Type*} {κ : W → W → ℝ}
    (L : List W) (last : W) :
    ratioProd κ (L ++ [last]) =
      ∏ i : Fin L.length,
        κ L[i.1] (if h : i.1 + 1 < L.length then L[i.1 + 1] else last) /
          κ (if h : i.1 + 1 < L.length then L[i.1 + 1] else last) L[i.1] := by
  induction L with
  | nil => simp [ratioProd]
  | cons a rest ih =>
    cases rest with
    | nil => simp [ratioProd]
    | cons b tail =>
      change (κ a b / κ b a) * ratioProd κ ((b :: tail) ++ [last]) = _
      have hrhs :
          (∏ i : Fin (a :: b :: tail).length,
            κ (a :: b :: tail)[i.1] (if h : i.1 + 1 < (a :: b :: tail).length
              then (a :: b :: tail)[i.1 + 1] else last) /
            κ (if h : i.1 + 1 < (a :: b :: tail).length
              then (a :: b :: tail)[i.1 + 1] else last) (a :: b :: tail)[i.1]) =
          (κ a b / κ b a) *
            ∏ j : Fin (b :: tail).length,
              κ (b :: tail)[j.1] (if h : j.1 + 1 < (b :: tail).length
                then (b :: tail)[j.1 + 1] else last) /
              κ (if h : j.1 + 1 < (b :: tail).length
                then (b :: tail)[j.1 + 1] else last) (b :: tail)[j.1] := by
        simpa [Fin.val_succ] using Fin.prod_univ_succ (n := (b :: tail).length)
          (fun i : Fin ((b :: tail).length + 1) =>
            κ (a :: b :: tail)[i.1] (if h : i.1 + 1 < (a :: b :: tail).length
              then (a :: b :: tail)[i.1 + 1] else last) /
            κ (if h : i.1 + 1 < (a :: b :: tail).length
              then (a :: b :: tail)[i.1 + 1] else last) (a :: b :: tail)[i.1])
      rw [ih, hrhs]

omit [Fintype V] in
private lemma ratioProd_closed_eq_one_of_nodup {κ : V → V → ℝ}
    (hκ : IsReversibleRates κ) (hFB : IsFormallyBalanced κ)
    {L : List V} {u : V} (hhead : L.head? = some u) (hnodup : L.Nodup)
    (hvalid : ValidWalk κ (L ++ [u])) :
    ratioProd κ (L ++ [u]) = 1 := by
  rcases hL : L with _ | ⟨a, rest⟩
  · simp [hL] at hhead
  · have hau : a = u := by simpa [hL] using hhead
    subst hau
    rw [hL] at hvalid hnodup
    cases rest with
    | nil =>
      exfalso
      have hpos : 0 < κ a a := hvalid.1
      linarith [hκ.1 a]
    | cons b tail =>
      cases tail with
      | nil =>
        rcases hvalid with ⟨hab, hba, _⟩
        change (κ a b / κ b a) * ((κ b a / κ a b) * 1) = 1
        have hab0 : κ a b ≠ 0 := hab.ne'
        have hba0 : κ b a ≠ 0 := hba.ne'
        field_simp [hab0, hba0]
      | cons c tail' =>
        set L' : List V := a :: b :: c :: tail'
        set m : ℕ := tail'.length
        have hlen : L'.length = m + 3 := by simp [L', m]
        let v : Fin (m + 3) → V := fun i => L'[i.1]'(by omega)
        have hvinj : Function.Injective v := by
          intro i j hij
          have := (List.Nodup.getElem_inj_iff hnodup).mp hij
          exact Fin.ext this
        have h1mod : 1 % (m + 3) = 1 := Nat.mod_eq_of_lt (by omega)
        have hv_succ : ∀ i : Fin (m + 3),
            v (i + 1) = if h : i.1 + 1 < L'.length then L'[i.1 + 1] else a := by
          intro i
          by_cases hlt : i.1 + 1 < m + 3
          · have hlt' : i.1 + 1 < L'.length := by omega
            simp only [hlt', ↓reduceDIte]
            have hval : (i + 1 : Fin (m + 3)).1 = i.1 + 1 := by
              change (i.1 + 1 % (m + 3)) % (m + 3) = i.1 + 1
              rw [h1mod, Nat.mod_eq_of_lt hlt]
            simp [v, hval]
          · have hnot : ¬ (i.1 + 1 < L'.length) := by omega
            simp only [hnot, ↓reduceDIte]
            have hi_last : i.1 = m + 2 := by omega
            have hval : (i + 1 : Fin (m + 3)).1 = 0 := by
              change (i.1 + 1 % (m + 3)) % (m + 3) = 0
              rw [h1mod, hi_last]
              exact Nat.mod_self (m + 3)
            simp [v, hval, L']
        have hvalid_e := validWalk_append_singleton_getElem hvalid
        have hvedges : ∀ i : Fin (m + 3), 0 < κ (v i) (v (i + 1)) := by
          intro i
          rw [hv_succ i]
          exact hvalid_e ⟨i.1, by omega⟩
        have hprod_eq : ∏ i : Fin (m + 3), κ (v i) (v (i + 1)) =
            ∏ i : Fin (m + 3), κ (v (i + 1)) (v i) := hFB m v hvinj hvedges
        have hden_pos : 0 < ∏ i : Fin (m + 3), κ (v (i + 1)) (v i) :=
          Finset.prod_pos fun i _ => hκ.2.2 _ _ (hvedges i)
        rw [ratioProd_append_singleton_eq L' a]
        have hreindex :
            (∏ i : Fin L'.length,
              κ L'[i.1] (if h : i.1 + 1 < L'.length then L'[i.1 + 1] else a) /
                κ (if h : i.1 + 1 < L'.length then L'[i.1 + 1] else a) L'[i.1]) =
            ∏ i : Fin (m + 3), κ (v i) (v (i + 1)) / κ (v (i + 1)) (v i) := by
          let e : Fin (m + 3) ≃ Fin L'.length := finCongr hlen.symm
          rw [← Equiv.prod_comp e]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [e, v, hv_succ i]
        rw [hreindex, Finset.prod_div_distrib, hprod_eq, div_self hden_pos.ne']

omit [Fintype V] in
private lemma ratioProd_closed_eq_one {κ : V → V → ℝ}
    (hκ : IsReversibleRates κ) (hFB : IsFormallyBalanced κ) :
    ∀ n : ℕ, ∀ (L : List V) (u : V), L.length = n → L.head? = some u →
      ValidWalk κ (L ++ [u]) → ratioProd κ (L ++ [u]) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L u hlen hhead hvalid
    by_cases hnodup : L.Nodup
    · exact ratioProd_closed_eq_one_of_nodup hκ hFB hhead hnodup hvalid
    · obtain ⟨A, B, C, w, rfl⟩ := exists_split_of_not_nodup hnodup
      have hrew : (A ++ w :: (B ++ w :: C)) ++ [u] =
          A ++ w :: ((B ++ w :: (C ++ [u]))) := by simp [List.append_assoc]
      have hvalid1 := hvalid
      rw [hrew, validWalk_append_cons] at hvalid1
      rcases hvalid1 with ⟨hvA, hvRest⟩
      have hrew2 : w :: (B ++ w :: (C ++ [u])) = (w :: B) ++ w :: (C ++ [u]) := rfl
      rw [hrew2, validWalk_append_cons] at hvRest
      rcases hvRest with ⟨hvInner, hvC⟩
      have hvOuter : ValidWalk κ ((A ++ w :: C) ++ [u]) := by
        have hrew3 : (A ++ w :: C) ++ [u] = A ++ w :: (C ++ [u]) := by simp [List.append_assoc]
        rw [hrew3, validWalk_append_cons]
        exact ⟨hvA, hvC⟩
      have hheadOuter : (A ++ w :: C).head? = some u := by
        cases A with
        | nil => simpa using hhead
        | cons a A' => simpa using hhead
      have hlenInner : (w :: B).length < n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hlenOuter : (A ++ w :: C).length < n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hInner1 : ratioProd κ ((w :: B) ++ [w]) = 1 :=
        ih _ hlenInner (w :: B) w rfl rfl hvInner
      have hOuter1 : ratioProd κ ((A ++ w :: C) ++ [u]) = 1 :=
        ih _ hlenOuter (A ++ w :: C) u rfl hheadOuter hvOuter
      rw [hrew, ratioProd_append_cons]
      have hmid : ratioProd κ (w :: (B ++ w :: (C ++ [u]))) =
          ratioProd κ ((w :: B) ++ [w]) * ratioProd κ (w :: (C ++ [u])) :=
        ratioProd_append_cons (p := w :: B) (q := C ++ [u]) (b := w)
      rw [hmid]
      have hrew3 : (A ++ w :: C) ++ [u] = A ++ w :: (C ++ [u]) := by simp [List.append_assoc]
      rw [hrew3, ratioProd_append_cons] at hOuter1
      calc
        ratioProd κ (A ++ [w]) * (ratioProd κ ((w :: B) ++ [w]) * ratioProd κ (w :: (C ++ [u])))
            = (ratioProd κ (A ++ [w]) * ratioProd κ (w :: (C ++ [u]))) *
                ratioProd κ ((w :: B) ++ [w]) := by ring
        _ = 1 * 1 := by rw [hOuter1, hInner1]
        _ = 1 := one_mul 1

/-! ### Componentwise detailed-balance potential from formal balance -/

private def Reachable {W : Type*} (κ : W → W → ℝ) (u v : W) : Prop :=
  ∃ p : List W, p.head? = some u ∧ p.getLast? = some v ∧ ValidWalk κ p

private lemma reachable_refl {W : Type*} (κ : W → W → ℝ) (u : W) : Reachable κ u u :=
  ⟨[u], rfl, rfl, trivial⟩

private lemma reachable_symm {W : Type*} {κ : W → W → ℝ}
    (hrev : ∀ i j, 0 < κ i j → 0 < κ j i) {u v : W} (h : Reachable κ u v) :
    Reachable κ v u := by
  obtain ⟨p, hhead, hlast, hvalid⟩ := h
  refine ⟨p.reverse, ?_, ?_, validWalk_reverse hrev hvalid⟩
  · rw [List.head?_reverse, hlast]
  · rw [List.getLast?_reverse, hhead]

private lemma reachable_trans {W : Type*} {κ : W → W → ℝ} {u v w : W}
    (h1 : Reachable κ u v) (h2 : Reachable κ v w) : Reachable κ u w := by
  obtain ⟨p, hp_head, hp_last, hp_valid⟩ := h1
  obtain ⟨q, hq_head, hq_last, hq_valid⟩ := h2
  rcases hq : q with _ | ⟨v', q'⟩
  · simp [hq] at hq_head
  · have hvv' : v' = v := by simpa [hq] using hq_head
    rw [hvv'] at hq
    have hp_ne : p ≠ [] := by intro h; simp [h] at hp_head
    have hp_eq : p.dropLast ++ [v] = p := by
      have hlast' : p.getLast hp_ne = v := by
        rw [List.getLast?_eq_some_getLast hp_ne] at hp_last
        exact Option.some.inj hp_last
      rw [← hlast']
      exact List.dropLast_append_getLast hp_ne
    refine ⟨p.dropLast ++ v :: q', ?_, ?_, ?_⟩
    · cases hp' : p.dropLast with
      | nil =>
        have hpu : p = [v] := by simpa [hp'] using hp_eq.symm
        simpa [hpu] using hp_head
      | cons a rest =>
        have : p.head? = some a := by
          rw [← hp_eq, hp']
          rfl
        simpa [this] using hp_head
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v q')]
      simpa [hq] using hq_last
    · rw [validWalk_append_cons, hp_eq]
      exact ⟨hp_valid, by simpa [hq] using hq_valid⟩

omit [Fintype V] in
private lemma exists_detailed_balance_potential {κ : V → V → ℝ}
    (hκ : IsReversibleRates κ) (hFB : IsFormallyBalanced κ) :
    ∃ π : V → ℝ, (∀ i, 0 < π i) ∧ ∀ i j, κ i j * π i = κ j i * π j := by
  classical
  let s : Setoid V :=
    ⟨Reachable κ, ⟨reachable_refl κ, fun h => reachable_symm hκ.2.2 h, reachable_trans⟩⟩
  let rep : V → V := fun u => Quotient.out (Quotient.mk s u)
  have hrep_reach : ∀ u, Reachable κ (rep u) u := fun u =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s u))
  have hrep_eq : ∀ {u v}, Reachable κ u v → rep u = rep v := fun huv =>
    congrArg Quotient.out (Quotient.sound huv)
  let walk : ∀ u : V, List V := fun u => (hrep_reach u).choose
  let π : V → ℝ := fun u => ratioProd κ (walk u)
  have hwalk_spec : ∀ u, (walk u).head? = some (rep u) ∧ (walk u).getLast? = some u ∧
      ValidWalk κ (walk u) := fun u => (hrep_reach u).choose_spec
  refine ⟨π, fun u => ratioProd_pos hκ.2.2 (hwalk_spec u).2.2, fun u v => ?_⟩
  by_cases huv : 0 < κ u v
  · have hvu : 0 < κ v u := hκ.2.2 u v huv
    have hreach_uv : Reachable κ u v := ⟨[u, v], rfl, rfl, huv, trivial⟩
    have hrep_uv : rep u = rep v := hrep_eq hreach_uv
    set p := walk u
    set q := walk v
    have ⟨hp_head, hp_last, hp_valid⟩ := hwalk_spec u
    have ⟨hq_head, hq_last, hq_valid⟩ := hwalk_spec v
    rw [← hrep_uv] at hq_head
    have hp_ne : p ≠ [] := by intro h; rw [show walk u = [] from h] at hp_head; simp at hp_head
    have hq_ne : q ≠ [] := by intro h; rw [show walk v = [] from h] at hq_head; simp at hq_head
    have hp_split : p.dropLast ++ [u] = p := by
      have : p.getLast hp_ne = u := by
        rw [List.getLast?_eq_some_getLast hp_ne] at hp_last
        exact Option.some.inj hp_last
      rw [← this]
      exact List.dropLast_append_getLast hp_ne
    have hqr_head : q.reverse.head? = some v := by rw [List.head?_reverse, hq_last]
    have hqr_last : q.reverse.getLast? = some (rep u) := by rw [List.getLast?_reverse, hq_head]
    have hqr_valid : ValidWalk κ q.reverse := validWalk_reverse hκ.2.2 hq_valid
    have hqr_ne : q.reverse ≠ [] := by simp [hq_ne]
    -- Build closed walk `L ++ [rep u]` from `p` (`rep u → u`), edge `u → v`,
    -- and `q.reverse` (`v → rep u`).
    rcases hqr : q.reverse with _ | ⟨v', qr'⟩
    · exact absurd hqr hqr_ne
    · have hvv' : v' = v := by simpa [hqr] using hqr_head
      rw [hvv'] at hqr
      have hqr_valid' : ValidWalk κ (v :: qr') := by simpa [hqr] using hqr_valid
      have hwalk_uv : ValidWalk κ (p ++ v :: qr') := by
        rw [← hp_split, List.append_assoc, List.singleton_append, validWalk_append_cons]
        refine ⟨by rwa [hp_split], ?_⟩
        change 0 < κ u v ∧ ValidWalk κ (v :: qr')
        exact ⟨huv, hqr_valid'⟩
      have hwalk_end : (p ++ v :: qr').getLast? = some (rep u) := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v qr'), ← hqr]
        exact hqr_last
      set W := p ++ v :: qr'
      have hW_ne : W ≠ [] := by simp [W, hp_ne]
      have hW_split : W.dropLast ++ [rep u] = W := by
        have : W.getLast hW_ne = rep u := by
          rw [List.getLast?_eq_some_getLast hW_ne] at hwalk_end
          exact Option.some.inj hwalk_end
        rw [← this]
        exact List.dropLast_append_getLast hW_ne
      have hW_head : W.dropLast.head? = some (rep u) := by
        have hW_h : W.head? = some (rep u) := by
          rw [List.head?_append_of_ne_nil _ hp_ne]
          exact hp_head
        cases hd : W.dropLast with
        | nil =>
          have : W = [rep u] := by simpa [hd] using hW_split.symm
          have hlen : W.length = 1 := by simp [this]
          have hlen2 : 2 ≤ W.length := by
            simp only [W, List.length_append, List.length_cons]
            have : 1 ≤ p.length := List.length_pos_of_ne_nil hp_ne
            omega
          omega
        | cons a rest =>
          have : W.head? = some a := by
            rw [← hW_split, hd]
            rfl
          simpa [this] using hW_h
      have hclosed : ratioProd κ W = 1 := by
        rw [← hW_split]
        exact ratioProd_closed_eq_one hκ hFB W.dropLast.length W.dropLast (rep u) rfl hW_head
          (by rwa [hW_split])
      have hprod_W : ratioProd κ W = π u * (κ u v / κ v u) * (π v)⁻¹ := by
        dsimp [W, π]
        rw [← hp_split, List.append_assoc, List.singleton_append, ratioProd_append_cons, hp_split]
        change ratioProd κ p * ((κ u v / κ v u) * ratioProd κ (v :: qr')) = _
        rw [← hqr, ratioProd_reverse hκ.2.2 hq_valid]
        ring
      rw [hprod_W] at hclosed
      have hπv_ne : (π v) ≠ 0 := (ratioProd_pos hκ.2.2 hq_valid).ne'
      have hvu_ne : κ v u ≠ 0 := hvu.ne'
      have hstep : π u * κ u v = κ v u * π v := by
        field_simp [hπv_ne, hvu_ne] at hclosed
        linarith
      linarith
  · have huv0 : κ u v = 0 := le_antisymm (le_of_not_gt huv) (hκ.2.1 u v)
    have hvu0 : κ v u = 0 := by
      by_contra hne
      have hpos : 0 < κ v u := lt_of_le_of_ne (hκ.2.1 v u) (Ne.symm hne)
      exact huv (hκ.2.2 v u hpos)
    rw [huv0, hvu0, zero_mul, zero_mul]

/-! ### Main theorem: Dickenstein–Pérez Millán (2011), Theorem 1.1 -/

/-- **Complex balance under formal balance is detailed balance** (Dickenstein–Pérez Millán 2011,
Theorem 1.1). For a finite reversible mass-action system, formal balance together with complex
balance is equivalent to detailed balance. -/
theorem isFormallyBalanced_and_isComplexBalanced_iff_isDetailedBalanced
    (y : V → S → ℕ) {κ : V → V → ℝ} (hκ : IsReversibleRates κ) :
    IsFormallyBalanced κ ∧ IsComplexBalanced y κ ↔ IsDetailedBalanced y κ := by
  constructor
  · rintro ⟨hFB, c, hc, hCB⟩
    obtain ⟨π, hπ_pos, hπ_db⟩ := exists_detailed_balance_potential hκ hFB
    let w : V → V → ℝ := fun i j => κ i j * π i
    let r : V → ℝ := fun i => monomial c (y i) / π i
    have hw_symm : ∀ i j, w i j = w j i := hπ_db
    have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j => mul_nonneg (hκ.2.1 i j) (hπ_pos i).le
    have hCB_w : ∀ i, ∑ j, w i j * (r j - r i) = 0 := by
      intro i
      have h1 : ∑ j, w i j * r j = ∑ j, κ j i * monomial c (y j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw_symm i j]
        dsimp [w, r]
        rw [mul_assoc, mul_div_cancel₀ _ (hπ_pos j).ne']
      have h2 : ∑ j, w i j * r i = (∑ j, κ i j) * monomial c (y i) := by
        rw [← Finset.sum_mul]
        dsimp [w, r]
        rw [← Finset.sum_mul, mul_assoc, mul_div_cancel₀ _ (hπ_pos i).ne']
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, hCB i, sub_self]
    have hsum_dirichlet : ∑ i : V, ∑ j : V, w i j * (r i - r j) ^ 2 = 0 := by
      have hA : ∑ i : V, ∑ j : V, w i j * r i * (r j - r i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have : ∑ j : V, w i j * r i * (r j - r i) = r i * ∑ j : V, w i j * (r j - r i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hCB_w i, mul_zero]
      have hB : ∑ i : V, ∑ j : V, w i j * r j * (r i - r j) = 0 := by
        rw [Finset.sum_comm]
        have : (∑ j : V, ∑ i : V, w i j * r j * (r i - r j)) =
            ∑ j : V, ∑ i : V, w j i * r j * (r i - r j) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hw_symm i j]
        rw [this]
        exact hA
      have hcomb : ∑ i : V, ∑ j : V, w i j * (r i - r j) ^ 2 =
          -(∑ i : V, ∑ j : V, w i j * r i * (r j - r i)) -
            (∑ i : V, ∑ j : V, w i j * r j * (r i - r j)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcomb, hA, hB]
      ring
    have hterm_zero : ∀ i j : V, w i j * (r i - r j) ^ 2 = 0 := by
      have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hw_nonneg i j) (sq_nonneg _))).mp hsum_dirichlet
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hw_nonneg i k) (sq_nonneg _))).mp (houter i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    refine ⟨c, hc, fun i j => ?_⟩
    by_cases hij : 0 < κ i j
    · have hwij : 0 < w i j := mul_pos hij (hπ_pos i)
      have hsq : (r i - r j) ^ 2 = 0 := (mul_eq_zero.mp (hterm_zero i j)).resolve_left hwij.ne'
      have hrij : r i = r j := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      calc
        κ i j * monomial c (y i) = w i j * r i := by
          dsimp [w, r]; rw [mul_assoc, mul_div_cancel₀ _ (hπ_pos i).ne']
        _ = w j i * r j := by rw [hw_symm i j, hrij]
        _ = κ j i * monomial c (y j) := by
          dsimp [w, r]; rw [mul_assoc, mul_div_cancel₀ _ (hπ_pos j).ne']
    · have hij0 : κ i j = 0 := le_antisymm (le_of_not_gt hij) (hκ.2.1 i j)
      have hji0 : κ j i = 0 := by
        by_contra hne
        exact hij (hκ.2.2 j i (lt_of_le_of_ne (hκ.2.1 j i) (Ne.symm hne)))
      rw [hij0, hji0, zero_mul, zero_mul]
  · rintro ⟨c, hc, hDB⟩
    refine ⟨?_, c, hc, ?_⟩
    · intro m v _ _
      have hm_pos : ∀ i : Fin (m + 3), 0 < monomial c (y (v i)) := fun i =>
        Finset.prod_pos fun s _ => pow_pos (hc s) _
      have hprod_eq :
          ∏ i : Fin (m + 3), (κ (v i) (v (i + 1)) * monomial c (y (v i))) =
            ∏ i : Fin (m + 3), (κ (v (i + 1)) (v i) * monomial c (y (v (i + 1)))) :=
        Finset.prod_congr rfl fun i _ => hDB (v i) (v (i + 1))
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_eq
      have hshift : ∏ i : Fin (m + 3), monomial c (y (v (i + 1))) =
          ∏ i : Fin (m + 3), monomial c (y (v i)) :=
        Equiv.prod_comp (Equiv.addRight (1 : Fin (m + 3))) (fun i => monomial c (y (v i)))
      rw [hshift] at hprod_eq
      exact mul_right_cancel₀ (Finset.prod_pos fun i _ => hm_pos i).ne' hprod_eq
    · intro i
      calc
        ∑ j, κ j i * monomial c (y j) = ∑ j, κ i j * monomial c (y i) :=
          Finset.sum_congr rfl fun j _ => (hDB i j).symm
        _ = (∑ j, κ i j) * monomial c (y i) := (Finset.sum_mul _ _ _).symm

end Domains.Biology.Biophysics.ComplexDetailedBalance
