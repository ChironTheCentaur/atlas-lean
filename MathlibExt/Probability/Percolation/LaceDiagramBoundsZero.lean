/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceExpansionIdentity
public import MathlibExt.Probability.CorrelationInequalities.BK
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# BK diagram bounds for the lace expansion coefficients `Π^{(0)}` and `Π^{(1)}`

# BK diagram bounds for the lace expansion coefficients `Π^{(0)}` and `Π^{(1)}`

For bond percolation with independent bonds (bond `e` open with probability `q e ∈ [0, 1]`) on a
finite site set `V`, in the setting of `LaceExpansionIdentity.lean`, this file bounds the first
two lace expansion coefficients by products of two-point functions `τ = lei_tau q`, through the
BK inequality. There is no hypothesis beyond `0 ≤ q ≤ 1`.

* `N = 0`: `0 ≤ Π^{(0)}(o, x) ≤ (1 - δ_{o,x}) τ(o, x) ∑_v q_{ov} τ(v, x) ≤ (1 - δ_{o,x}) τ(o, x)²`
  (`ldz_Pi0_bound`), from `ℙ(o ⇔ x) ≤ τ(o, x)²` (`ldz_dbl_le_tau_sq`) and the first-step bound
  `τ(o, x) ≤ ∑_v q_{ov} τ(v, x)` for `o ≠ x` (`ldz_tau_le_step`).
* `N = 1`: `0 ≤ Π^{(1)}(o, x) ≤ ∑_{(u,v)} q_{uv} ∑_{t,y} τ(v,t) τ(t,y) τ(t,x) τ(y,x)
  ∑_z τ(o,u) τ(o,z) τ(z,u) τ(z,y)` (`ldz_Pi1_bound`, the diagram `ldz_diag1`).
* Weighted forms for every weight `w ≥ 0` (`ldz_sum_Pi0_bound`), and the `1 - cos(k · x)`
  difference forms with a weight split along the lines of the diagram (`ldz_sum_Pi0_split`,
  `ldz_sum_Pi1_split`, the latter with the factor `4` of the cosine-splitting lemma).

In `ℤ^d` notation (`q = p` on nearest-neighbour bonds, translation invariance), the `N = 0` bound
summed over `x` is `p ∑_{|e| = 1} (τ * τ)(e)`, i.e. `2dp` times the open bubble at a neighbour,
and the `N = 1` diagram summed over `x` is a product of two open triangles with a bond.

## The combinatorial inputs, proved

* `ldz_menger2`: **Menger's theorem for two bond-disjoint paths.** If `o ⇔ x` (connected, no
  pivotal bond), there are two open walks from `o` to `x` with no bond in common. The proof
  extends two bond-disjoint walks along a path from `o` to `x` one bond at a time
  (`ldz_extend`): a walk back to `o` avoiding the new bond `{a, b}` (no pivotal bond, so it
  exists) is cut at its first visit `z` of the two walks, which are rerouted through `z`.
* `ldz_dbl_conn_do`: if `o ⇔ u` and `o ↔ y`, then for some `z`,
  `{o ↔ u} □ {o ↔ z} □ {z ↔ u} □ {z ↔ y}`.
* `ldz_epDiagram`: if Slade's `E'(v, x; A)` occurs, then for some `t` and `y ∈ A`,
  `{v ↔ t} □ {t ↔ y} □ {t ↔ x} □ {y ↔ x}`. Here `t` is where a path from `v` first enters the
  set of sites doubly connected to `x`; the bond entering it is pivotal for `v ↔ x`, so `E'`
  gives a path from `v` to it off `A`, and `A` is met on a path from `t` to `x`.
* `ldz_bk`: the BK inequality for `lei_P`, from `bk_wprob_general`.

## Main results

* `ldz_menger2`, `ldz_dbl_of_walks` (the converse), `ldz_dbl_le_tau_sq`.
* `ldz_tau_le_step`, `ldz_Pi0_bound`, `ldz_sum_Pi0_bound`, `ldz_sum_Pi0_split`.
* `ldz_Ep_le`, `ldz_dbl_conn_le`, `ldz_Pi1_bound`, `ldz_sum_Pi1_split`.

## Notes

* Everything is on a finite site set, as in `LaceExpansionIdentity.lean`; the box
  `Λ_n ⊂ ℤ^d` is the case `V = Λ_n`. The limit `n → ∞` is not taken here.
* The intermediate theorems carry the combinatorial inputs as hypotheses `ldz_Menger2 V` and
  `ldz_EpDiagram V`; both are proved (`ldz_menger2`, `ldz_epDiagram`), and the statements in
  section I have no hypothesis.

## References

* T. Hara and G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990), 333–391.
* G. Slade, *The lace expansion and its applications*, Lecture Notes in Math. 1879, Springer,
  2006, Ch. 4.
* J. van den Berg and H. Kesten, *Inequalities with applications to percolation and
  reliability*, J. Appl. Probab. 22 (1985), 556–569.
* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96–115.
-/

@[expose] public section

noncomputable section

open Finset Relation

namespace StatMech.Percolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A. The open graph of a configuration -/

/-- The graph of open bonds of `ω`: `a ~ c` iff `a ≠ c` and the bond `{a, c}` is open. -/
def ldz_G (ω : LeiCfg V) : SimpleGraph V where
  Adj a c := a ≠ c ∧ ω s(a, c) = true
  symm := ⟨fun a c h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem ldz_conn_iff (ω : LeiCfg V) (a c : V) : lei_conn ω a c ↔ (ldz_G ω).Reachable a c := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor <;> intro h <;> refine ReflTransGen.mono (fun y z hs => ?_) _ _ h
  · exact ⟨hs.2.2.1, hs.2.2.2⟩
  · exact ⟨Set.notMem_empty _, Set.notMem_empty _, hs.1, hs.2⟩

omit [Fintype V] [DecidableEq V] in
theorem ldz_edge_open {ω : LeiCfg V} {e : Sym2 V} (he : e ∈ (ldz_G ω).edgeSet) : ω e = true := by
  induction e using Sym2.ind with
  | h a c => exact ((SimpleGraph.mem_edgeSet _).1 he).2

omit [Fintype V] [DecidableEq V] in
/-- A walk in the open graph gives a connection. -/
theorem ldz_conn_of_walk {ω : LeiCfg V} {a c : V} (W : (ldz_G ω).Walk a c) : lei_conn ω a c :=
  (ldz_conn_iff ω a c).2 ⟨W⟩

/-! ### B. The BK inequality for `lei_P` -/

/-- The one-bond law: open with probability `q e`. -/
def ldz_phi (q : Sym2 V → ℝ) (e : Sym2 V) (b : Bool) : ℝ := if b then q e else 1 - q e

theorem ldz_P_eq_wprob (q : Sym2 V → ℝ) (S : Set (LeiCfg V)) :
    lei_P q (· ∈ S) = wprob (ldz_phi q) S := by
  unfold lei_P lei_E wprob
  refine sum_congr rfl fun ω _ => ?_
  have hw : lei_wt q ω = pweight (ldz_phi q) ω := rfl
  rw [hw, mul_comm]
  by_cases h : ω ∈ S <;> simp [lei_ind, h]

theorem ldz_P_mono {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {P Q : LeiCfg V → Prop}
    (h : ∀ ω, P ω → Q ω) : lei_P q P ≤ lei_P q Q :=
  lei_E_le hq fun ω => by
    by_cases hp : P ω
    · rw [lei_ind_pos hp, lei_ind_pos (h ω hp)]
    · rw [lei_ind_neg hp]; exact lei_ind_nonneg _

/-- **BK** for independent bonds on a finite site set. -/
theorem ldz_bk {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {A B : Set (LeiCfg V)}
    (hA : IsIncreasing A) (hB : IsIncreasing B) :
    lei_P q (· ∈ disjointOccurrence A B) ≤ lei_P q (· ∈ A) * lei_P q (· ∈ B) := by
  rw [ldz_P_eq_wprob, ldz_P_eq_wprob, ldz_P_eq_wprob]
  refine bk_wprob_general _ (fun e b => ?_) (fun e => ?_) hA hB
  · cases b <;> simp [ldz_phi] <;> linarith [hq e]
  · simp [ldz_phi]

/-- The connection event `{a ↔ c}`. -/
def ldz_ev (a c : V) : Set (LeiCfg V) := {ω | lei_conn ω a c}

/-- The event that the bond `b` is open. -/
def ldz_bond (b : Sym2 V) : Set (LeiCfg V) := {ω | ω b = true}

omit [Fintype V] [DecidableEq V] in
theorem ldz_le_of {ω ω' : LeiCfg V} (h : ω ≤ ω') : lei_le ω ω' := fun e he => by
  have := h e; rw [he] at this; revert this; cases ω' e <;> simp

omit [Fintype V] [DecidableEq V] in
theorem ldz_ev_inc (a c : V) : IsIncreasing (ldz_ev (V := V) a c) :=
  fun _ _ hle h => lei_conn_mono (ldz_le_of hle) h

omit [Fintype V] [DecidableEq V] in
theorem ldz_bond_inc (b : Sym2 V) : IsIncreasing (ldz_bond (V := V) b) :=
  fun _ _ hle h => ldz_le_of hle b h

theorem ldz_P_ev (q : Sym2 V → ℝ) (a c : V) : lei_P q (· ∈ ldz_ev a c) = lei_tau q a c := rfl

theorem ldz_P_bond (q : Sym2 V → ℝ) (b : Sym2 V) : lei_P q (· ∈ ldz_bond b) = q b :=
  lei_E_bond q b

omit [Fintype V] [DecidableEq V] in
/-- An open walk is a witness for `{a ↔ c}` on its own bonds. -/
theorem ldz_occurs_walk {ω : LeiCfg V} {a c : V} (W : (ldz_G ω).Walk a c) :
    OccursOn (ldz_ev a c) {e | e ∈ W.edges} ω := by
  intro ω' hag
  have hsub : ∀ e ∈ W.edges, e ∈ (ldz_G ω').edgeSet := by
    intro e he
    have h1 := W.edges_subset_edgeSet he
    have h2 : ω' e = ω e := hag e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at h1 ⊢
      exact ⟨h1.1, h2.trans h1.2⟩
  exact ldz_conn_of_walk (W.transfer _ hsub)

omit [Fintype V] [DecidableEq V] in
theorem ldz_occurs_bond {ω : LeiCfg V} {b : Sym2 V} (h : ω b = true) :
    OccursOn (ldz_bond b) {b} ω := fun _ hag => (hag b rfl).trans h

omit [Fintype V] [DecidableEq V] in
/-- A trivial connection `{a ↔ a}` occurs on the empty set. -/
theorem ldz_occurs_refl (ω : LeiCfg V) (a : V) : OccursOn (ldz_ev a a) ∅ ω :=
  fun _ _ => ReflTransGen.refl

omit [Fintype V] [DecidableEq V] in
theorem ldz_occurs_transfer {A : Set (LeiCfg V)} {K : Set (Sym2 V)} {ω ω' : LeiCfg V}
    (h : OccursOn A K ω) (hag : agreeOn K ω ω') : OccursOn A K ω' :=
  fun ω'' h'' => h ω'' (agreeOn_trans hag h'')

omit [Fintype V] [DecidableEq V] in
/-- Disjoint occurrences combine: `A` on `K`, `B` on `L`, `K ∩ L = ∅` give `A □ B` on `K ∪ L`. -/
theorem ldz_occurs_do {A B : Set (LeiCfg V)} {K L : Set (Sym2 V)} {ω : LeiCfg V}
    (hA : OccursOn A K ω) (hB : OccursOn B L ω) (hKL : Disjoint K L) :
    OccursOn (disjointOccurrence A B) (K ∪ L) ω := fun _ hag =>
  ⟨K, L, hKL, ldz_occurs_transfer hA (agreeOn_mono Set.subset_union_left hag),
    ldz_occurs_transfer hB (agreeOn_mono Set.subset_union_right hag)⟩

omit [Fintype V] [DecidableEq V] in
/-- Two bond-disjoint open walks give the disjoint occurrence of the two connections. -/
theorem ldz_mem_do {ω : LeiCfg V} {a c a' c' : V} (W₁ : (ldz_G ω).Walk a c)
    (W₂ : (ldz_G ω).Walk a' c') (h : W₁.edges.Disjoint W₂.edges) :
    ω ∈ disjointOccurrence (ldz_ev a c) (ldz_ev a' c') :=
  ⟨_, _, Set.disjoint_left.2 fun _ h1 h2 => h h1 h2, ldz_occurs_walk W₁, ldz_occurs_walk W₂⟩

/-! ### C. Elementary probability tools -/

theorem ldz_P_congr (q : Sym2 V → ℝ) {P Q : LeiCfg V → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    lei_P q P = lei_P q Q :=
  lei_E_congr q fun ω => lei_ind_congr (h ω)

theorem ldz_P_true (q : Sym2 V → ℝ) : lei_P q (fun _ => True) = 1 := by
  simp [lei_P, lei_E, lei_ind, lei_sum_wt]

theorem ldz_ind_exists_le {ι : Type*} [Fintype ι] (R : ι → Prop) :
    lei_ind (∃ i, R i) ≤ ∑ i, lei_ind (R i) := by
  by_cases h : ∃ i, R i
  · obtain ⟨i, hi⟩ := h
    rw [lei_ind_pos ⟨i, hi⟩]
    calc (1 : ℝ) = lei_ind (R i) := (lei_ind_pos hi).symm
      _ ≤ ∑ j, lei_ind (R j) := single_le_sum (fun j _ => lei_ind_nonneg _) (mem_univ i)
  · rw [lei_ind_neg h]; exact sum_nonneg fun j _ => lei_ind_nonneg _

/-- The union bound. -/
theorem ldz_P_exists_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {ι : Type*} [Fintype ι]
    (R : ι → LeiCfg V → Prop) : lei_P q (fun ω => ∃ i, R i ω) ≤ ∑ i, lei_P q (R i) := by
  unfold lei_P
  rw [← lei_E_sum]
  exact lei_E_le hq fun ω => ldz_ind_exists_le _

theorem ldz_tau_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (a c : V) :
    0 ≤ lei_tau q a c := lei_P_nonneg hq _

/-- BK for four increasing events. -/
theorem ldz_bk4 {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {A B C D : Set (LeiCfg V)}
    (hA : IsIncreasing A) (hB : IsIncreasing B) (hC : IsIncreasing C) (hD : IsIncreasing D) :
    lei_P q (· ∈ disjointOccurrence A (disjointOccurrence B (disjointOccurrence C D))) ≤
      lei_P q (· ∈ A) * lei_P q (· ∈ B) * lei_P q (· ∈ C) * lei_P q (· ∈ D) := by
  have hCD := disjointOccurrence_isIncreasing hC hD
  have hBCD := disjointOccurrence_isIncreasing hB hCD
  have h1 := ldz_bk hq hA hBCD
  have h2 := ldz_bk hq hB hCD
  have h3 := ldz_bk hq hC hD
  have a0 : 0 ≤ lei_P q (· ∈ A) := lei_P_nonneg hq _
  have b0 : 0 ≤ lei_P q (· ∈ B) := lei_P_nonneg hq _
  calc _ ≤ _ := h1
    _ ≤ lei_P q (· ∈ A) * (lei_P q (· ∈ B) * (lei_P q (· ∈ C) * lei_P q (· ∈ D))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 b0)) a0
    _ = _ := by ring

/-! ### D. `N = 0`: `Π^{(0)}(o, x) ≤ τ(o, x)²` -/

/-- **Menger's theorem for two bond-disjoint paths** (Menger 1927), in the form the BK bound
uses: if `o ≠ x` are connected with no pivotal bond, there are two open walks from `o` to `x`
with no bond in common. Pure graph theory (no probability). -/
def ldz_Menger2 (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (ω : LeiCfg V) (o x : V), o ≠ x → lei_dbl ω o x →
    ∃ W₁ W₂ : (ldz_G ω).Walk o x, W₁.edges.Disjoint W₂.edges

omit [Fintype V] in
theorem ldz_dbl_self (ω : LeiCfg V) (o : V) : lei_dbl ω o o :=
  ⟨ReflTransGen.refl, fun _ _ h => h.2.2.2.2 ReflTransGen.refl⟩

theorem ldz_Pi0_self (q : Sym2 V → ℝ) (o : V) : lei_Pi q o o 0 = 0 := by
  have h : lei_P q (fun ω => lei_dbl ω o o) = 1 :=
    (ldz_P_congr q fun ω => iff_true_intro (ldz_dbl_self ω o)).trans (ldz_P_true q)
  rw [lei_Pi_zero, h]; simp [lei_delta]

theorem ldz_Pi0_eq {q : Sym2 V → ℝ} {o x : V} (hox : o ≠ x) :
    lei_Pi q o x 0 = lei_P q (fun ω => lei_dbl ω o x) := by
  rw [lei_Pi_zero]; simp [lei_delta, hox]

theorem ldz_Pi0_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) :
    0 ≤ lei_Pi q o x 0 := by
  by_cases h : o = x
  · subst h; rw [ldz_Pi0_self]
  · rw [ldz_Pi0_eq h]; exact lei_P_nonneg hq _

/-- The double connection `o ⇔ x` (`o ≠ x`) is contained in `{o ↔ x} □ {o ↔ x}`. -/
theorem ldz_dbl_do (hM : ldz_Menger2 V) {ω : LeiCfg V} {o x : V} (hox : o ≠ x)
    (h : lei_dbl ω o x) : ω ∈ disjointOccurrence (ldz_ev o x) (ldz_ev o x) := by
  obtain ⟨W₁, W₂, hd⟩ := hM ω o x hox h
  exact ldz_mem_do W₁ W₂ hd

/-- **BK for the double connection**: `ℙ(o ⇔ x) ≤ τ(o, x)²` for `o ≠ x`. -/
theorem ldz_dbl_le_sq {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    {o x : V} (hox : o ≠ x) : lei_P q (fun ω => lei_dbl ω o x) ≤ lei_tau q o x ^ 2 := by
  calc lei_P q (fun ω => lei_dbl ω o x)
      ≤ lei_P q (· ∈ disjointOccurrence (ldz_ev o x) (ldz_ev o x)) :=
        ldz_P_mono hq fun ω h => ldz_dbl_do hM hox h
    _ ≤ lei_P q (· ∈ ldz_ev o x) * lei_P q (· ∈ ldz_ev o x) :=
        ldz_bk hq (ldz_ev_inc o x) (ldz_ev_inc o x)
    _ = _ := by rw [ldz_P_ev, sq]

/-- `0 ≤ Π^{(0)}(o, x) ≤ (1 - δ_{o,x}) τ(o, x)²`. -/
theorem ldz_Pi0_le_sq {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    (o x : V) : lei_Pi q o x 0 ≤ (1 - lei_delta o x) * lei_tau q o x ^ 2 := by
  by_cases h : o = x
  · subst h; rw [ldz_Pi0_self]; simp [lei_delta]
  · rw [ldz_Pi0_eq h]; simp only [lei_delta, h, ite_false, sub_zero, one_mul]
    exact ldz_dbl_le_sq hq hM h

omit [Fintype V] [DecidableEq V] in
/-- The first bond of a connection: `o ↔ x`, `o ≠ x`, gives an open bond `{o, v}` occurring
disjointly from `v ↔ x`. -/
theorem ldz_first_step {ω : LeiCfg V} {o x : V} (hox : o ≠ x) (h : lei_conn ω o x) :
    ∃ v, ω ∈ disjointOccurrence (ldz_bond s(o, v)) (ldz_ev v x) := by
  classical
  obtain ⟨W⟩ := (ldz_conn_iff ω o x).1 h
  have hnd := W.toPath.2.isTrail.edges_nodup
  generalize (W.toPath : (ldz_G ω).Walk o x) = P at hnd
  cases P with
  | nil => exact absurd rfl hox
  | cons hadj R =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    exact ⟨_, {s(o, _)}, {e | e ∈ R.edges}, Set.disjoint_singleton_left.2 hnd.1,
      ldz_occurs_bond hadj.2, ldz_occurs_walk R⟩

/-- **The first-step (BK) bound**: `τ(o, x) ≤ ∑_v q_{ov} τ(v, x)` for `o ≠ x`. -/
theorem ldz_tau_le_step {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {o x : V} (hox : o ≠ x) :
    lei_tau q o x ≤ ∑ v, q s(o, v) * lei_tau q v x := by
  calc lei_tau q o x
      ≤ lei_P q (fun ω => ∃ v, ω ∈ disjointOccurrence (ldz_bond s(o, v)) (ldz_ev v x)) :=
        ldz_P_mono hq fun ω h => ldz_first_step hox h
    _ ≤ ∑ v, lei_P q (· ∈ disjointOccurrence (ldz_bond s(o, v)) (ldz_ev v x)) :=
        ldz_P_exists_le hq _
    _ ≤ _ := sum_le_sum fun v _ => by
        have := ldz_bk hq (ldz_bond_inc s(o, v)) (ldz_ev_inc v x)
        rwa [ldz_P_bond, ldz_P_ev] at this

/-- `Π^{(0)}(o, x) ≤ (1 - δ_{o,x}) τ(o, x) ∑_v q_{ov} τ(v, x)`: one line of the bubble opened by
the first bond, which is what makes `Π^{(0)}` small (`O(2dp)`). -/
theorem ldz_Pi0_le_step {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    (o x : V) :
    lei_Pi q o x 0 ≤ (1 - lei_delta o x) * (lei_tau q o x * ∑ v, q s(o, v) * lei_tau q v x) := by
  by_cases h : o = x
  · subst h; rw [ldz_Pi0_self]; simp [lei_delta]
  · have h1 := ldz_Pi0_le_sq hq hM o x
    simp only [lei_delta, h, ite_false, sub_zero, one_mul] at h1 ⊢
    rw [sq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (ldz_tau_le_step hq h) (ldz_tau_nonneg hq o x))

/-- **The `N = 0` diagram bound, weighted.** For every weight `w ≥ 0` (e.g. `w ≡ 1`, or
`w(x) = 1 - cos(k · x)` on a box of `ℤ^d`),
`∑_x w(x) Π^{(0)}(o, x) ≤ ∑_v q_{ov} ∑_{x ≠ o} w(x) τ(o, x) τ(v, x)`. -/
theorem ldz_sum_Pi0_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    (o : V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, w x * lei_Pi q o x 0 ≤
      ∑ v, q s(o, v) * ∑ x ∈ univ.erase o, w x * lei_tau q o x * lei_tau q v x := by
  rw [← add_sum_erase _ _ (mem_univ o), ldz_Pi0_self, mul_zero, zero_add]
  calc ∑ x ∈ univ.erase o, w x * lei_Pi q o x 0
      ≤ ∑ x ∈ univ.erase o, w x * (lei_tau q o x * ∑ v, q s(o, v) * lei_tau q v x) := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x)
        have h := ldz_Pi0_le_step hq hM o x
        simpa [lei_delta, (ne_of_mem_erase hx).symm] using h
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring

/-- The `N = 0` bound against the bubble: `∑_x w(x) Π^{(0)}(o, x) ≤ ∑_{x ≠ o} w(x) τ(o, x)²`. -/
theorem ldz_sum_Pi0_le_bubble {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (hM : ldz_Menger2 V) (o : V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, w x * lei_Pi q o x 0 ≤ ∑ x ∈ univ.erase o, w x * lei_tau q o x ^ 2 := by
  rw [← add_sum_erase _ _ (mem_univ o), ldz_Pi0_self, mul_zero, zero_add]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hw x)
  have h := ldz_Pi0_le_sq hq hM o x
  simpa [lei_delta, (ne_of_mem_erase hx).symm] using h

/-! ### E. Walk surgery -/

omit [Fintype V] [DecidableEq V] in
theorem ldz_sdisj {l₁ l₂ : List (Sym2 V)} (h : l₁.Disjoint l₂) :
    Disjoint {e | e ∈ l₁} {e | e ∈ l₂} :=
  Set.disjoint_left.2 fun _ h1 h2 => h h1 h2

omit [Fintype V] [DecidableEq V] in
theorem ldz_ldisj_mono {l₁ l₂ m₁ m₂ : List (Sym2 V)} (h : l₁.Disjoint l₂) (h₁ : m₁ ⊆ l₁)
    (h₂ : m₂ ⊆ l₂) : m₁.Disjoint m₂ := fun _ a b => h (h₁ a) (h₂ b)

omit [Fintype V] [DecidableEq V] in
/-- Along a walk `R` from `y` to a point of `S`, the part up to the first visit of `S`: every bond
of it has an endpoint outside `S`. -/
theorem ldz_first_hit {G : SimpleGraph V} {S : Set V} :
    ∀ {y o : V} (R : G.Walk y o), o ∈ S →
      ∃ z ∈ S, ∃ Q : G.Walk y z, Q.edges ⊆ R.edges ∧ ∀ e ∈ Q.edges, ∃ a ∈ e, a ∉ S
  | _, _, .nil, ho => ⟨_, ho, .nil, by simp, by simp⟩
  | y, _, .cons h R', ho => by
    by_cases hy : y ∈ S
    · exact ⟨y, hy, .nil, by simp, by simp⟩
    · obtain ⟨z, hz, Q, hsub, hQ⟩ := ldz_first_hit R' ho
      refine ⟨z, hz, .cons h Q, ?_, fun e he => ?_⟩
      · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons]
        exact List.cons_subset_cons _ hsub
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨y, Sym2.mem_mk_left _ _, hy⟩
      · exact hQ e he

omit [Fintype V] [DecidableEq V] in
theorem ldz_mem_support_of_edge {G : SimpleGraph V} {a c : V} (W : G.Walk a c) {e : Sym2 V}
    (he : e ∈ W.edges) {b : V} (hb : b ∈ e) : b ∈ W.support := by
  induction e using Sym2.ind with
  | h t u =>
    rcases Sym2.mem_iff.1 hb with rfl | rfl
    · exact W.fst_mem_support_of_mem_edges he
    · exact W.snd_mem_support_of_mem_edges he

omit [Fintype V] [DecidableEq V] in
/-- Splitting a bond-simple walk `P : o → u` at a vertex `z`, next to a bond-disjoint walk
`W : o → u` and a walk `Q : z → y` disjoint from both, realizes
`{o ↔ u} □ {o ↔ z} □ {z ↔ u} □ {z ↔ y}`. -/
theorem ldz_split_do {ω : LeiCfg V} {o u z y : V} (P W : (ldz_G ω).Walk o u)
    (hP : P.edges.Nodup) (hPW : P.edges.Disjoint W.edges) (hz : z ∈ P.support)
    (Q : (ldz_G ω).Walk z y) (hQP : Q.edges.Disjoint P.edges) (hQW : Q.edges.Disjoint W.edges) :
    ω ∈ disjointOccurrence (ldz_ev o u)
      (disjointOccurrence (ldz_ev o z) (disjointOccurrence (ldz_ev z u) (ldz_ev z y))) := by
  classical
  set T := P.takeUntil z hz
  set D := P.dropUntil z hz
  have hsp : P.edges = T.edges ++ D.edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hT : T.edges ⊆ P.edges := by rw [hsp]; exact List.subset_append_left _ _
  have hD : D.edges ⊆ P.edges := by rw [hsp]; exact List.subset_append_right _ _
  have hTD : T.edges.Disjoint D.edges := by
    rw [hsp] at hP; exact (List.nodup_append.1 hP).2.2 |> fun h a ha hb => h a ha a hb rfl
  have h1 := ldz_occurs_do (ldz_occurs_walk D) (ldz_occurs_walk Q)
    (ldz_sdisj (ldz_ldisj_mono hQP.symm hD (List.Subset.refl _)))
  have h2 := ldz_occurs_do (ldz_occurs_walk T) h1 (Set.disjoint_union_right.2
    ⟨ldz_sdisj hTD, ldz_sdisj (ldz_ldisj_mono hQP.symm hT (List.Subset.refl _))⟩)
  refine ⟨_, _, ?_, ldz_occurs_walk W, h2⟩
  refine Set.disjoint_union_right.2 ⟨ldz_sdisj (ldz_ldisj_mono hPW.symm (List.Subset.refl _) hT),
    Set.disjoint_union_right.2 ⟨ldz_sdisj (ldz_ldisj_mono hPW.symm (List.Subset.refl _) hD),
      ldz_sdisj hQW.symm⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- The walk part of the next lemma: two bond-disjoint walks `o → u` and a walk from `y` to `o`
give the four-fold disjoint occurrence. -/
theorem ldz_two_walks_conn_do {ω : LeiCfg V} {o u y : V} (W₁ W₂ : (ldz_G ω).Walk o u)
    (hd : W₁.edges.Disjoint W₂.edges) (R : (ldz_G ω).Walk y o) :
    ∃ z, ω ∈ disjointOccurrence (ldz_ev o u)
      (disjointOccurrence (ldz_ev o z) (disjointOccurrence (ldz_ev z u) (ldz_ev z y))) := by
  classical
  set P₁ := (W₁.toPath : (ldz_G ω).Walk o u)
  set P₂ := (W₂.toPath : (ldz_G ω).Walk o u)
  have hd' : P₁.edges.Disjoint P₂.edges := ldz_ldisj_mono hd
    (SimpleGraph.Walk.edges_toPath_subset_edges _) (SimpleGraph.Walk.edges_toPath_subset_edges _)
  obtain ⟨z, hz, Q, -, hQ⟩ := ldz_first_hit (S := {a | a ∈ P₁.support ∨ a ∈ P₂.support}) R
    (Or.inl P₁.start_mem_support)
  have hQi : ∀ (P : (ldz_G ω).Walk o u), (∀ a ∈ P.support, a ∈ P₁.support ∨ a ∈ P₂.support) →
      Q.edges.Disjoint P.edges := fun P hPs e he1 he2 => by
    obtain ⟨a, ha, hna⟩ := hQ e he1
    exact hna (hPs a (ldz_mem_support_of_edge P he2 ha))
  have hQ1 := hQi P₁ fun a ha => Or.inl ha
  have hQ2 := hQi P₂ fun a ha => Or.inr ha
  rcases hz with hz | hz
  · exact ⟨z, ldz_split_do P₁ P₂ W₁.toPath.2.isTrail.edges_nodup hd' hz Q.reverse
      (by rw [SimpleGraph.Walk.edges_reverse]; exact fun _ a b => hQ1 (List.mem_reverse.1 a) b)
      (by rw [SimpleGraph.Walk.edges_reverse]; exact fun _ a b => hQ2 (List.mem_reverse.1 a) b)⟩
  · exact ⟨z, ldz_split_do P₂ P₁ W₂.toPath.2.isTrail.edges_nodup hd'.symm hz Q.reverse
      (by rw [SimpleGraph.Walk.edges_reverse]; exact fun _ a b => hQ2 (List.mem_reverse.1 a) b)
      (by rw [SimpleGraph.Walk.edges_reverse]; exact fun _ a b => hQ1 (List.mem_reverse.1 a) b)⟩

/-- **The cluster of a double connection.** If `o ⇔ u` and `o ↔ y`, there is `z` with
`{o ↔ u} □ {o ↔ z} □ {z ↔ u} □ {z ↔ y}` (`z` is where the connection to `y` leaves the two
bond-disjoint paths from `o` to `u`). -/
theorem ldz_dbl_conn_do (hM : ldz_Menger2 V) {ω : LeiCfg V} {o u y : V} (hd : lei_dbl ω o u)
    (hy : lei_conn ω o y) :
    ∃ z, ω ∈ disjointOccurrence (ldz_ev o u)
      (disjointOccurrence (ldz_ev o z) (disjointOccurrence (ldz_ev z u) (ldz_ev z y))) := by
  obtain ⟨R⟩ := (ldz_conn_iff ω o y).1 hy
  by_cases hou : o = u
  · subst hou
    exact ldz_two_walks_conn_do .nil .nil (by simp) R.reverse
  · obtain ⟨W₁, W₂, hW⟩ := hM ω o u hou hd
    exact ldz_two_walks_conn_do W₁ W₂ hW R.reverse

/-! ### F. `N = 1` -/

/-- **The diagram event for `E'`** (Hara–Slade): if `E'(v, x; A)` occurs, there are `t` and
`y ∈ A` with `{v ↔ t} □ {t ↔ y} □ {t ↔ x} □ {y ↔ x}` (`t` is the far end of the last pivotal
bond of `v ↔ x`, or `v`; `y` a point of `A` on one of the two bond-disjoint paths from `t` to `x`).
Pure graph theory (no probability). -/
def ldz_EpDiagram (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (ω : LeiCfg V) (A : Set V) (v x : V), lei_Ep ω A v x → ∃ t y, y ∈ A ∧
    ω ∈ disjointOccurrence (ldz_ev v t)
      (disjointOccurrence (ldz_ev t y) (disjointOccurrence (ldz_ev t x) (ldz_ev y x)))

/-- `ℙ(E'(v, x; A)) ≤ ∑_{t, y ∈ A} τ(v, t) τ(t, y) τ(t, x) τ(y, x)`. -/
theorem ldz_Ep_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hE : ldz_EpDiagram V)
    (A : Set V) (v x : V) :
    lei_P q (fun ω => lei_Ep ω A v x) ≤ ∑ t, ∑ y, lei_ind (y ∈ A) *
      (lei_tau q v t * lei_tau q t y * lei_tau q t x * lei_tau q y x) := by
  calc lei_P q (fun ω => lei_Ep ω A v x)
      ≤ lei_P q (fun ω => ∃ p : V × V, p.2 ∈ A ∧ ω ∈ disjointOccurrence (ldz_ev v p.1)
          (disjointOccurrence (ldz_ev p.1 p.2)
            (disjointOccurrence (ldz_ev p.1 x) (ldz_ev p.2 x)))) :=
        ldz_P_mono hq fun ω h => by
          obtain ⟨t, y, hy, h⟩ := hE ω A v x h
          exact ⟨(t, y), hy, h⟩
    _ ≤ ∑ p : V × V, lei_P q (fun ω => p.2 ∈ A ∧ ω ∈ disjointOccurrence (ldz_ev v p.1)
          (disjointOccurrence (ldz_ev p.1 p.2)
            (disjointOccurrence (ldz_ev p.1 x) (ldz_ev p.2 x)))) := ldz_P_exists_le hq _
    _ ≤ ∑ p : V × V, lei_ind (p.2 ∈ A) *
          (lei_tau q v p.1 * lei_tau q p.1 p.2 * lei_tau q p.1 x * lei_tau q p.2 x) := by
        refine sum_le_sum fun p _ => ?_
        by_cases hp : p.2 ∈ A
        · rw [lei_ind_pos hp, one_mul,
            ldz_P_congr q fun ω => and_iff_right_of_imp (fun _ => hp)]
          exact ldz_bk4 hq (ldz_ev_inc _ _) (ldz_ev_inc _ _) (ldz_ev_inc _ _) (ldz_ev_inc _ _)
        · rw [lei_ind_neg hp, zero_mul, ldz_P_congr q fun ω => iff_false_intro fun h => hp h.1]
          exact le_of_eq (lei_P_false q fun _ h => h)
    _ = _ := Fintype.sum_prod_type _

/-- `ℙ(o ⇔ u, o ↔ y) ≤ ∑_z τ(o, u) τ(o, z) τ(z, u) τ(z, y)`. -/
theorem ldz_dbl_conn_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    (o u y : V) :
    lei_P q (fun ω => lei_dbl ω o u ∧ lei_conn ω o y) ≤
      ∑ z, lei_tau q o u * lei_tau q o z * lei_tau q z u * lei_tau q z y :=
  calc _ ≤ lei_P q (fun ω => ∃ z, ω ∈ disjointOccurrence (ldz_ev o u)
          (disjointOccurrence (ldz_ev o z) (disjointOccurrence (ldz_ev z u) (ldz_ev z y)))) :=
        ldz_P_mono hq fun _ h => ldz_dbl_conn_do hM h.1 h.2
    _ ≤ _ := ldz_P_exists_le hq _
    _ ≤ _ := sum_le_sum fun _ _ =>
        ldz_bk4 hq (ldz_ev_inc _ _) (ldz_ev_inc _ _) (ldz_ev_inc _ _) (ldz_ev_inc _ _)

/-- The `N = 1` diagram: `∑_{(u,v)} q_{uv} ∑_{t,y} [τ(v,t) τ(t,y) τ(t,x) τ(y,x)]
∑_z [τ(o,u) τ(o,z) τ(z,u) τ(z,y)]`. -/
def ldz_diag1 (q : Sym2 V → ℝ) (o x : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ t, ∑ y,
    (lei_tau q v t * lei_tau q t y * lei_tau q t x * lei_tau q y x) *
      ∑ z, lei_tau q o u * lei_tau q o z * lei_tau q z u * lei_tau q z y

theorem ldz_Pi1_eq (q : Sym2 V → ℝ) (o x : V) :
    lei_Pi q o x 1 = ∑ u, ∑ v, q s(u, v) * lei_E q fun ω => lei_ind (lei_dbl ω o u) *
      lei_P q (fun ω' => lei_Ep ω' (lei_clus ω s(u, v) o) v x) := by
  rw [lei_Pi_succ]
  simp only [lei_F, lei_K]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  congr 1
  exact lei_E_congr q fun ω => by rw [lei_ind_congr (lei_Ep_univ_iff ω o u)]

/-- **The `N = 1` diagram bound**: `0 ≤ Π^{(1)}(o, x) ≤ ldz_diag1 q o x`. -/
theorem ldz_Pi1_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    (hE : ldz_EpDiagram V) (o x : V) : lei_Pi q o x 1 ≤ ldz_diag1 q o x := by
  rw [ldz_Pi1_eq, ldz_diag1]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hq _).1
  set D : V → V → ℝ := fun t y =>
    lei_tau q v t * lei_tau q t y * lei_tau q t x * lei_tau q y x with hDdef
  have hD : ∀ t y, 0 ≤ D t y := fun t y => by
    simp only [hDdef]
    have h := ldz_tau_nonneg hq
    exact mul_nonneg (mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _)
  calc lei_E q (fun ω => lei_ind (lei_dbl ω o u) *
        lei_P q (fun ω' => lei_Ep ω' (lei_clus ω s(u, v) o) v x))
      ≤ lei_E q (fun ω => ∑ t, ∑ y, D t y * lei_ind (lei_dbl ω o u ∧ lei_conn ω o y)) := by
        refine lei_E_le hq fun ω => ?_
        calc lei_ind (lei_dbl ω o u) * lei_P q (fun ω' => lei_Ep ω' (lei_clus ω s(u, v) o) v x)
            ≤ lei_ind (lei_dbl ω o u) * ∑ t, ∑ y, lei_ind (y ∈ lei_clus ω s(u, v) o) * D t y :=
              mul_le_mul_of_nonneg_left (ldz_Ep_le hq hE _ v x) (lei_ind_nonneg _)
          _ ≤ _ := by
              rw [mul_sum]
              refine sum_le_sum fun t _ => ?_
              rw [mul_sum]
              refine sum_le_sum fun y _ => ?_
              rw [lei_ind_and, mul_comm (D t y), ← mul_assoc]
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ (lei_ind_nonneg _)) (hD t y)
              by_cases hy : y ∈ lei_clus ω s(u, v) o
              · rw [lei_ind_pos hy, lei_ind_pos (lei_conn_mono (lei_close_le ω _) hy)]
              · rw [lei_ind_neg hy]; exact lei_ind_nonneg _
    _ = ∑ t, ∑ y, D t y * lei_P q (fun ω => lei_dbl ω o u ∧ lei_conn ω o y) := by
        rw [lei_E_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [lei_E_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [lei_P, mul_comm, ← lei_E_mul_const]
        exact lei_E_congr q fun ω => mul_comm _ _
    _ ≤ _ := sum_le_sum fun t _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (ldz_dbl_conn_le hq hM o u y) (hD t y)

/-- The weighted `N = 1` bound: `∑_x w(x) Π^{(1)}(o, x) ≤ ∑_x w(x) ldz_diag1 q o x` for `w ≥ 0`. -/
theorem ldz_sum_Pi1_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hM : ldz_Menger2 V)
    (hE : ldz_EpDiagram V) (o : V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, w x * lei_Pi q o x 1 ≤ ∑ x, w x * ldz_diag1 q o x :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ldz_Pi1_le hq hM hE o x) (hw x)

/-! ### G. The `E'` diagram event from Menger -/

omit [Fintype V] [DecidableEq V] in
/-- An open walk avoiding `A` gives a connection off `A`. -/
theorem ldz_connOff_of_walk {ω : LeiCfg V} {A : Set V} :
    ∀ {a c : V} (W : (ldz_G ω).Walk a c), (∀ z ∈ W.support, z ∉ A) → lei_connOff ω A a c
  | _, _, .nil, h => ⟨h _ (by simp), ReflTransGen.refl⟩
  | _, _, .cons hadj W, h => by
    have ih := ldz_connOff_of_walk W fun z hz => h z (by simp [hz])
    exact ⟨h _ (by simp), ReflTransGen.head ⟨h _ (by simp), ih.1, hadj.1, hadj.2⟩ ih.2⟩

omit [Fintype V] in
/-- An open walk not using the bond `b` is a connection with `b` closed. -/
theorem ldz_conn_close_of_walk {ω : LeiCfg V} {b : Sym2 V} {a c : V} (W : (ldz_G ω).Walk a c)
    (h : b ∉ W.edges) : lei_conn (lei_close ω b) a c := by
  have hsub : ∀ e ∈ W.edges, e ∈ (ldz_G (lei_close ω b)).edgeSet := by
    intro e he
    have h1 := W.edges_subset_edgeSet he
    have hne : e ≠ b := fun h' => h (h' ▸ he)
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at h1 ⊢
      exact ⟨h1.1, (lei_close_ne hne).trans h1.2⟩
  exact ldz_conn_of_walk (W.transfer _ hsub)

omit [Fintype V] in
/-- Converse Menger (the easy half): two bond-disjoint open walks give a double connection. -/
theorem ldz_dbl_of_walks {ω : LeiCfg V} {z x : V} (W₁ W₂ : (ldz_G ω).Walk z x)
    (hd : W₁.edges.Disjoint W₂.edges) : lei_dbl ω z x := by
  refine ⟨ldz_conn_of_walk W₁, fun a b hp => ?_⟩
  have h1 : s(a, b) ∈ W₁.edges := by
    by_contra h; exact hp.2.2.2.2 (ldz_conn_close_of_walk W₁ h)
  have h2 : s(a, b) ∈ W₂.edges := by
    by_contra h; exact hp.2.2.2.2 (ldz_conn_close_of_walk W₂ h)
  exact hd h1 h2

omit [Fintype V] in
theorem ldz_take_drop {G : SimpleGraph V} {t x z : V} (W : G.Walk t x) (hn : W.edges.Nodup)
    (hz : z ∈ W.support) :
    W.edges = (W.takeUntil z hz).edges ++ (W.dropUntil z hz).edges ∧
      (W.takeUntil z hz).edges.Disjoint (W.dropUntil z hz).edges := by
  have hsp : W.edges = (W.takeUntil z hz).edges ++ (W.dropUntil z hz).edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  refine ⟨hsp, ?_⟩
  rw [hsp] at hn
  exact (List.nodup_append.1 hn).2.2 |> fun h a ha hb => h a ha a hb rfl

/-- Two bond-disjoint paths (`t ⇔ x`, `t = x` allowed). -/
theorem ldz_two_paths (hM : ldz_Menger2 V) {ω : LeiCfg V} {t x : V} (h : lei_dbl ω t x) :
    ∃ W₁ W₂ : (ldz_G ω).Walk t x,
      W₁.edges.Nodup ∧ W₂.edges.Nodup ∧ W₁.edges.Disjoint W₂.edges := by
  by_cases htx : t = x
  · subst htx; exact ⟨.nil, .nil, by simp, by simp, by simp⟩
  · obtain ⟨W₁, W₂, hd⟩ := hM ω t x htx h
    exact ⟨W₁.toPath.1, W₂.toPath.1, W₁.toPath.2.isTrail.edges_nodup,
      W₂.toPath.2.isTrail.edges_nodup, ldz_ldisj_mono hd (W₁.edges_toPath_subset_edges)
        (W₂.edges_toPath_subset_edges)⟩

omit [Fintype V] in
/-- Every vertex of one of two bond-disjoint walks `t → x` (the first bond-simple) is doubly
connected to `x`. -/
theorem ldz_dbl_of_mem {ω : LeiCfg V} {t x z : V} (W₁ W₂ : (ldz_G ω).Walk t x)
    (hn : W₁.edges.Nodup) (hd : W₁.edges.Disjoint W₂.edges) (hz : z ∈ W₁.support) :
    lei_dbl ω z x := by
  obtain ⟨hsp, hTD⟩ := ldz_take_drop W₁ hn hz
  refine ldz_dbl_of_walks (W₁.dropUntil z hz) ((W₁.takeUntil z hz).reverse.append W₂) ?_
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse]
  intro e h1 h2
  rcases List.mem_append.1 h2 with h2 | h2
  · exact hTD (List.mem_reverse.1 h2) h1
  · exact hd (hsp ▸ List.mem_append_right _ h1) h2

omit [Fintype V] [DecidableEq V] in
/-- The first bond of a walk from outside `X` into `X`. -/
theorem ldz_first_cross {G : SimpleGraph V} {X : Set V} :
    ∀ {a c : V} (_ : G.Walk a c), a ∉ X → c ∈ X →
      ∃ s t, G.Adj s t ∧ s ∉ X ∧ t ∈ X ∧ ∃ Pre : G.Walk a s, ∀ z ∈ Pre.support, z ∉ X
  | _, _, .nil, ha, hc => absurd hc ha
  | a, _, .cons (v := b) hadj R, ha, hc => by
    by_cases hb : b ∈ X
    · exact ⟨a, b, hadj, ha, hb, .nil, by simpa using ha⟩
    · obtain ⟨s, t, h1, h2, h3, Pre, hP⟩ := ldz_first_cross R hb hc
      refine ⟨s, t, h1, h2, h3, .cons hadj Pre, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact hP z hz

omit [Fintype V] [DecidableEq V] in
/-- Assembling `{v ↔ t} □ {t ↔ y} □ {t ↔ x} □ {y ↔ x}` from a walk `v → t`, two bond-disjoint
walks `t → x` (the first bond-simple, through `y`), the first disjoint from both. -/
theorem ldz_sausage_do {ω : LeiCfg V} {v t x y : V} (Pre : (ldz_G ω).Walk v t)
    (W₁ W₂ : (ldz_G ω).Walk t x) (hn : W₁.edges.Nodup) (h12 : W₁.edges.Disjoint W₂.edges)
    (hy : y ∈ W₁.support) (hP1 : Pre.edges.Disjoint W₁.edges)
    (hP2 : Pre.edges.Disjoint W₂.edges) :
    ω ∈ disjointOccurrence (ldz_ev v t)
      (disjointOccurrence (ldz_ev t y) (disjointOccurrence (ldz_ev t x) (ldz_ev y x))) := by
  classical
  obtain ⟨hsp, hTD⟩ := ldz_take_drop W₁ hn hy
  set T := W₁.takeUntil y hy
  set D := W₁.dropUntil y hy
  have hT : T.edges ⊆ W₁.edges := by rw [hsp]; exact List.subset_append_left _ _
  have hD : D.edges ⊆ W₁.edges := by rw [hsp]; exact List.subset_append_right _ _
  have h1 := ldz_occurs_do (ldz_occurs_walk W₂) (ldz_occurs_walk D)
    (ldz_sdisj (ldz_ldisj_mono h12.symm (List.Subset.refl _) hD))
  have h2 := ldz_occurs_do (ldz_occurs_walk T) h1 (Set.disjoint_union_right.2
    ⟨ldz_sdisj (ldz_ldisj_mono h12 hT (List.Subset.refl _)), ldz_sdisj hTD⟩)
  refine ⟨_, _, ?_, ldz_occurs_walk Pre, h2⟩
  exact Set.disjoint_union_right.2 ⟨ldz_sdisj (ldz_ldisj_mono hP1 (List.Subset.refl _) hT),
    Set.disjoint_union_right.2 ⟨ldz_sdisj hP2,
      ldz_sdisj (ldz_ldisj_mono hP1 (List.Subset.refl _) hD)⟩⟩

/-- **`ldz_EpDiagram` from Menger.** -/
theorem ldz_EpDiagram_of_Menger (hM : ldz_Menger2 V) : ldz_EpDiagram V := by
  intro ω A v x hE
  obtain ⟨⟨hc, hoff⟩, hpiv⟩ := hE
  -- `y ∈ A` on a walk `t → x`, once `v ↔ t` off `A` (or `t = v`) and an open bond leads there
  by_cases hvx : lei_dbl ω v x
  · obtain ⟨W₁, W₂, n₁, -, h12⟩ := ldz_two_paths hM hvx
    obtain ⟨y, hyW, hyA⟩ : ∃ y ∈ W₁.support, y ∈ A := by
      by_contra h
      push Not at h
      exact hoff (ldz_connOff_of_walk W₁ h)
    exact ⟨v, y, hyA, ldz_sausage_do .nil W₁ W₂ n₁ h12 hyW (by simp) (by simp)⟩
  · obtain ⟨P⟩ := (ldz_conn_iff ω v x).1 hc
    obtain ⟨s, t, hadj, hs, ht, Pre0, hPre⟩ :=
      ldz_first_cross (X := {z | lei_dbl ω z x}) P hvx (ldz_dbl_self ω x)
    obtain ⟨W₁, W₂, n₁, n₂, h12⟩ := ldz_two_paths hM ht
    have hX1 : ∀ z ∈ W₁.support, lei_dbl ω z x := fun z hz => ldz_dbl_of_mem W₁ W₂ n₁ h12 hz
    have hX2 : ∀ z ∈ W₂.support, lei_dbl ω z x :=
      fun z hz => ldz_dbl_of_mem W₂ W₁ n₂ h12.symm hz
    have hst1 : s(s, t) ∉ W₁.edges := fun h => hs (hX1 s (W₁.fst_mem_support_of_mem_edges h))
    have hst2 : s(s, t) ∉ W₂.edges := fun h => hs (hX2 s (W₂.fst_mem_support_of_mem_edges h))
    -- the bond `{s, t}` is pivotal for `s ↔ x`
    have hns : ¬ lei_conn (lei_close ω s(s, t)) s x := by
      have hsx : ¬ lei_dbl ω s x := hs
      simp only [lei_dbl, not_and, not_forall, not_not] at hsx
      obtain ⟨a, b, hp⟩ := hsx (ldz_conn_of_walk (.cons hadj W₁))
      have hm : ∀ W : (ldz_G ω).Walk t x, s(a, b) ∈ s(s, t) :: W.edges := fun W => by
        by_contra h
        exact hp.2.2.2.2 (ldz_conn_close_of_walk (.cons hadj W) (by simpa using h))
      have hab : s(a, b) = s(s, t) := by
        rcases List.mem_cons.1 (hm W₁) with h | h1
        · exact h
        · rcases List.mem_cons.1 (hm W₂) with h | h2
          · exact h
          · exact absurd h2 (h12 h1)
      rw [← hab]; exact hp.2.2.2.2
    have hPst : s(s, t) ∉ Pre0.edges := fun h => hPre t (Pre0.snd_mem_support_of_mem_edges h) ht
    have hvs : lei_conn (lei_close ω s(s, t)) v s := ldz_conn_close_of_walk Pre0 hPst
    have hpvx : lei_piv ω v x s t := ⟨hadj.1, hadj.2, hvs, ldz_conn_close_of_walk W₁ hst1,
      fun h => hns ((lei_rt_symm hvs).trans h)⟩
    have hoffs : lei_connOff ω A v s := by
      by_contra h
      exact hpiv s t hpvx ⟨ldz_conn_of_walk Pre0, h⟩
    obtain ⟨y, hyW, hyA⟩ : ∃ y ∈ W₁.support, y ∈ A := by
      by_contra h
      push Not at h
      have hoff1 := ldz_connOff_of_walk W₁ h
      have hsA : s ∉ A := lei_rt_notMem hoffs.1 hoffs.2
      exact hoff ⟨hoffs.1, (hoffs.2.tail ⟨hsA, hoff1.1, hadj.1, hadj.2⟩).trans hoff1.2⟩
    have hdisj : ∀ W : (ldz_G ω).Walk t x, (∀ z ∈ W.support, lei_dbl ω z x) →
        s(s, t) ∉ W.edges → (Pre0.concat hadj).edges.Disjoint W.edges := by
      intro W hW hsW e h1 h2
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at h1
      rcases h1 with h1 | rfl
      · have key : ∀ p r : V, s(p, r) ∈ Pre0.edges → s(p, r) ∈ W.edges → False :=
          fun p r a b => hPre p (Pre0.fst_mem_support_of_mem_edges a)
            (hW p (W.fst_mem_support_of_mem_edges b))
        induction e using Sym2.ind with
        | h p r => exact key p r h1 h2
      · exact hsW h2
    exact ⟨t, y, hyA, ldz_sausage_do (Pre0.concat hadj) W₁ W₂ n₁ h12 hyW
      (hdisj W₁ hX1 hst1) (hdisj W₂ hX2 hst2)⟩

/-! ### H. Menger's theorem for two bond-disjoint paths -/

omit [Fintype V] in
/-- A walk `a → c` either survives closing `b`, or crosses `b` from a point reachable from `a`
to a point from which `c` is reachable, both with `b` closed. -/
theorem ldz_conn_close_split {ω : LeiCfg V} {b : Sym2 V} :
    ∀ {a c : V} (_ : (ldz_G ω).Walk a c), lei_conn (lei_close ω b) a c ∨
      ∃ p r, s(p, r) = b ∧ lei_conn (lei_close ω b) a p ∧ lei_conn (lei_close ω b) r c
  | _, _, .nil => Or.inl ReflTransGen.refl
  | a, _, .cons (v := a') hadj W => by
    have ih := ldz_conn_close_split (b := b) W
    by_cases hb : s(a, a') = b
    · rcases ih with h | ⟨p, r, hpr, h1, h2⟩
      · exact Or.inr ⟨a, a', hb, ReflTransGen.refl, h⟩
      · rw [← hb] at hpr
        rcases Sym2.eq_iff.1 hpr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨p, r, hb, ReflTransGen.refl, h2⟩
        · exact Or.inl h2
    · have hs : lei_step (lei_close ω b) ∅ a a' :=
        ⟨Set.notMem_empty _, Set.notMem_empty _, hadj.1, by rw [lei_close_ne hb]; exact hadj.2⟩
      rcases ih with h | ⟨p, r, hpr, h1, h2⟩
      · exact Or.inl (ReflTransGen.head hs h)
      · exact Or.inr ⟨p, r, hpr, ReflTransGen.head hs h1, h2⟩

omit [Fintype V] in
/-- No pivotal bond: `o ↔ x` survives closing any one bond. -/
theorem ldz_dbl_close {ω : LeiCfg V} {o x : V} (hd : lei_dbl ω o x) (b : Sym2 V) :
    lei_conn (lei_close ω b) o x := by
  by_contra hno
  obtain ⟨W⟩ := (ldz_conn_iff ω o x).1 hd.1
  rcases ldz_conn_close_split (b := b) W with h | ⟨p, r, rfl, h1, h2⟩
  · exact hno h
  · by_cases hpr : p = r
    · subst hpr; exact hno (h1.trans h2)
    · by_cases hb : ω s(p, r) = true
      · exact hd.2 p r ⟨hpr, hb, h1, h2, hno⟩
      · apply hno
        have hω : lei_close ω s(p, r) = ω := by
          funext e
          by_cases he : e = s(p, r)
          · subst he; rw [lei_close_self]; exact (Bool.eq_false_iff.2 hb).symm
          · exact lei_close_ne he
        rw [hω]; exact hd.1

omit [Fintype V] in
/-- A connection with `b` closed is an open walk not using `b`. -/
theorem ldz_walk_avoid {ω : LeiCfg V} {b : Sym2 V} {a c : V}
    (h : lei_conn (lei_close ω b) a c) : ∃ R : (ldz_G ω).Walk a c, b ∉ R.edges := by
  obtain ⟨R⟩ := (ldz_conn_iff _ a c).1 h
  have hle : ldz_G (lei_close ω b) ≤ ldz_G ω := fun u v huv =>
    ⟨huv.1, lei_close_le ω b _ huv.2⟩
  refine ⟨R.mapLe hle, ?_⟩
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
  intro hb
  have := ldz_edge_open (R.edges_subset_edgeSet hb)
  rw [lei_close_self] at this
  exact Bool.false_ne_true this

omit [Fintype V] in
/-- In a path `P : o → a` using the bond `{a, b}`, the part up to `b` does not use it. -/
theorem ldz_take_avoid {G : SimpleGraph V} {o a b : V} (P : G.Walk o a) (hP : P.IsPath)
    (hab : a ≠ b) (hb : b ∈ P.support) : s(a, b) ∉ (P.takeUntil b hb).edges := by
  intro he
  have ha : a ∈ (P.takeUntil b hb).support := (P.takeUntil b hb).fst_mem_support_of_mem_edges he
  have ha' : a ∈ (P.dropUntil b hb).support.tail :=
    SimpleGraph.Walk.end_mem_tail_support_of_ne (Ne.symm hab) _
  have hn := hP.support_nodup
  rw [← SimpleGraph.Walk.take_spec P hb, SimpleGraph.Walk.support_append] at hn
  exact (List.nodup_append.1 hn).2.2 a ha a ha' rfl

omit [Fintype V] [DecidableEq V] in
/-- Extension when the new bond `{a, b}` lies on the path `P`. -/
theorem ldz_extend_on {G : SimpleGraph V} {o a b : V} (P Q : G.Walk o a) (hP : P.IsPath)
    (hPQ : P.edges.Disjoint Q.edges) (h : G.Adj a b) (he : s(a, b) ∈ P.edges) :
    ∃ A' B' : G.Walk o b, A'.edges.Disjoint B'.edges := by
  classical
  have hb : b ∈ P.support := P.snd_mem_support_of_mem_edges he
  refine ⟨Q.concat h, P.takeUntil b hb, ?_⟩
  rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]
  intro e h1 h2
  rcases List.mem_append.1 h1 with h1 | h1
  · exact hPQ (SimpleGraph.Walk.edges_takeUntil_subset_edges P hb h2) h1
  · rw [List.mem_singleton] at h1; subst h1
    exact ldz_take_avoid P hP h.ne hb h2

omit [Fintype V] [DecidableEq V] in
/-- Extension through a walk `Q' : b → z` that first meets the two walks at `z ∈ P`. -/
theorem ldz_extend_off {G : SimpleGraph V} {o a b z : V} (P Q : G.Walk o a)
    (hPQ : P.edges.Disjoint Q.edges) (h : G.Adj a b) (heP : s(a, b) ∉ P.edges)
    (hz : z ∈ P.support) (Q' : G.Walk b z) (hQ'e : s(a, b) ∉ Q'.edges)
    (hQ'Q : Q'.edges.Disjoint Q.edges) :
    ∃ A' B' : G.Walk o b, A'.edges.Disjoint B'.edges := by
  classical
  refine ⟨(P.takeUntil z hz).append Q'.reverse, Q.concat h, ?_⟩
  rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, SimpleGraph.Walk.edges_append,
    SimpleGraph.Walk.edges_reverse]
  intro e h1 h2
  have hT := SimpleGraph.Walk.edges_takeUntil_subset_edges P hz
  rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
  · exact hPQ (hT h1) h2
  · rw [List.mem_singleton] at h2; subst h2; exact heP (hT h1)
  · exact hQ'Q (List.mem_reverse.1 h1) h2
  · rw [List.mem_singleton] at h2; subst h2; exact hQ'e (List.mem_reverse.1 h1)

omit [Fintype V] [DecidableEq V] in
/-- **One Menger step**: two bond-disjoint walks `o → a`, a bond `{a, b}` and a walk `b → o`
not using it give two bond-disjoint walks `o → b`. -/
theorem ldz_extend {G : SimpleGraph V} {o a b : V} (A B : G.Walk o a)
    (hAB : A.edges.Disjoint B.edges) (h : G.Adj a b) (R : G.Walk b o) (hR : s(a, b) ∉ R.edges) :
    ∃ A' B' : G.Walk o b, A'.edges.Disjoint B'.edges := by
  classical
  set P := A.toPath.1
  set Q := B.toPath.1
  have hPQ : P.edges.Disjoint Q.edges := ldz_ldisj_mono hAB
    (A.edges_toPath_subset_edges) (B.edges_toPath_subset_edges)
  by_cases heP : s(a, b) ∈ P.edges
  · exact ldz_extend_on P Q A.toPath.2 hPQ h heP
  by_cases heQ : s(a, b) ∈ Q.edges
  · obtain ⟨A', B', hd⟩ := ldz_extend_on Q P B.toPath.2 hPQ.symm h heQ
    exact ⟨A', B', hd⟩
  obtain ⟨z, hz, Q', hsub, hQ'⟩ := ldz_first_hit (S := {c | c ∈ P.support ∨ c ∈ Q.support}) R
    (Or.inl P.start_mem_support)
  have hQ'e : s(a, b) ∉ Q'.edges := fun h' => hR (hsub h')
  have hQi : ∀ (W : G.Walk o a), (∀ c ∈ W.support, c ∈ P.support ∨ c ∈ Q.support) →
      Q'.edges.Disjoint W.edges := fun W hWs e he1 he2 => by
    obtain ⟨c, hc, hnc⟩ := hQ' e he1
    exact hnc (hWs c (ldz_mem_support_of_edge W he2 hc))
  rcases hz with hz | hz
  · exact ldz_extend_off P Q hPQ h heP hz Q' hQ'e (hQi Q fun c hc => Or.inr hc)
  · exact ldz_extend_off Q P hPQ.symm h heQ hz Q' hQ'e (hQi P fun c hc => Or.inl hc)

omit [Fintype V] in
theorem ldz_menger_aux {ω : LeiCfg V} {o x : V} (hall : ∀ b, lei_conn (lei_close ω b) o x) :
    ∀ {a : V} (P : (ldz_G ω).Walk a x), P.edges.Nodup →
      (∃ A B : (ldz_G ω).Walk o a, A.edges.Disjoint B.edges) →
      ∃ A B : (ldz_G ω).Walk o x, A.edges.Disjoint B.edges
  | _, .nil, _, h => h
  | a, .cons (v := b) hadj P', hn, ⟨A, B, hAB⟩ => by
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hn
    have hbx := ldz_conn_close_of_walk P' hn.1
    obtain ⟨R, hR⟩ := ldz_walk_avoid ((hall s(a, b)).trans (lei_rt_symm hbx))
    obtain ⟨A', B', hd⟩ := ldz_extend A B hAB hadj R.reverse
      (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hR)
    exact ldz_menger_aux hall P' hn.2 ⟨A', B', hd⟩

/-- **Menger's theorem for two bond-disjoint paths**, proved: `ldz_Menger2` holds on every finite
site set. -/
theorem ldz_menger2 : ldz_Menger2 V := by
  intro ω o x _ hd
  obtain ⟨W⟩ := (ldz_conn_iff ω o x).1 hd.1
  exact ldz_menger_aux (ldz_dbl_close hd) W.toPath.1 W.toPath.2.isTrail.edges_nodup
    ⟨.nil, .nil, by simp⟩

/-! ### I. The bounds with no hypothesis -/

/-- `ldz_EpDiagram` holds on every finite site set. -/
theorem ldz_epDiagram : ldz_EpDiagram V := ldz_EpDiagram_of_Menger ldz_menger2

/-- **BK for the double connection**: `ℙ(o ⇔ x) ≤ τ(o, x)²` for `o ≠ x`. -/
theorem ldz_dbl_le_tau_sq {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {o x : V}
    (hox : o ≠ x) : lei_P q (fun ω => lei_dbl ω o x) ≤ lei_tau q o x ^ 2 :=
  ldz_dbl_le_sq hq ldz_menger2 hox

/-- **`N = 0`**: `0 ≤ Π^{(0)}(o, x) ≤ (1 - δ_{o,x}) τ(o, x) ∑_v q_{ov} τ(v, x)
≤ (1 - δ_{o,x}) τ(o, x)²`. -/
theorem ldz_Pi0_bound {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) :
    0 ≤ lei_Pi q o x 0 ∧
      lei_Pi q o x 0 ≤ (1 - lei_delta o x) * (lei_tau q o x * ∑ v, q s(o, v) * lei_tau q v x) ∧
      lei_Pi q o x 0 ≤ (1 - lei_delta o x) * lei_tau q o x ^ 2 :=
  ⟨ldz_Pi0_nonneg hq o x, ldz_Pi0_le_step hq ldz_menger2 o x, ldz_Pi0_le_sq hq ldz_menger2 o x⟩

/-- **`N = 0`, weighted**: for every weight `w ≥ 0`,
`∑_x w(x) Π^{(0)}(o, x) ≤ ∑_v q_{ov} ∑_{x ≠ o} w(x) τ(o, x) τ(v, x)`. -/
theorem ldz_sum_Pi0_bound {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o : V) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    ∑ x, w x * lei_Pi q o x 0 ≤
      ∑ v, q s(o, v) * ∑ x ∈ univ.erase o, w x * lei_tau q o x * lei_tau q v x :=
  ldz_sum_Pi0_le hq ldz_menger2 o w hw

/-- **`N = 1`**: `0 ≤ Π^{(1)}(o, x) ≤ ldz_diag1 q o x`. -/
theorem ldz_Pi1_bound {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) :
    0 ≤ lei_Pi q o x 1 ∧ lei_Pi q o x 1 ≤ ldz_diag1 q o x :=
  ⟨lei_Pi_nonneg hq o x one_ne_zero, ldz_Pi1_le hq ldz_menger2 ldz_epDiagram o x⟩

/-- The `N = 1` diagram with a displacement weight `c` put on its four lines from `o` to `x`
(`o → u`, the bond `u → v`, `v → t`, `t → x`). -/
def ldz_diag1C (q : Sym2 V → ℝ) (c : V → V → ℝ) (o x : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ t, ∑ y,
    (lei_tau q v t * lei_tau q t y * lei_tau q t x * lei_tau q y x) *
      ∑ z, lei_tau q o u * lei_tau q o z * lei_tau q z u * lei_tau q z y *
        (c o u + c u v + c v t + c t x)

/-- **`N = 1` with a split weight** (the `1 - cos(k · x)` difference form): if `c ≥ 0` is
subadditive along four-step chains up to the factor `4` (for `c(a, b) = 1 - cos(k · (b - a))`
on `ℤ^d` this is the cosine-splitting lemma `lsb_one_sub_cos_sum_le` of P37-A), then
`∑_x c(o, x) Π^{(1)}(o, x) ≤ 4 ∑_x ldz_diag1C q c o x`. -/
theorem ldz_sum_Pi1_split {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (c : V → V → ℝ)
    (hc0 : ∀ a b, 0 ≤ c a b)
    (hc : ∀ a b d f g, c a g ≤ 4 * (c a b + c b d + c d f + c f g)) (o : V) :
    ∑ x, c o x * lei_Pi q o x 1 ≤ 4 * ∑ x, ldz_diag1C q c o x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hτ := ldz_tau_nonneg hq
  calc c o x * lei_Pi q o x 1 ≤ c o x * ldz_diag1 q o x :=
        mul_le_mul_of_nonneg_left (ldz_Pi1_bound hq o x).2 (hc0 o x)
    _ ≤ 4 * ldz_diag1C q c o x := by
        simp only [ldz_diag1, ldz_diag1C, mul_sum]
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun t _ =>
          sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
        have hw := hc o u v t x
        have h1 : 0 ≤ q s(u, v) * (lei_tau q v t * lei_tau q t y * lei_tau q t x *
            lei_tau q y x) * (lei_tau q o u * lei_tau q o z * lei_tau q z u * lei_tau q z y) := by
          have := (hq s(u, v)).1
          have a := hτ v t; have b := hτ t y; have d := hτ t x; have e := hτ y x
          have f := hτ o u; have g := hτ o z; have h := hτ z u; have i := hτ z y
          positivity
        nlinarith [mul_le_mul_of_nonneg_left hw h1]

/-- **`N = 0` with a split weight**: if `c ≥ 0` and `c(a, f) ≤ 2 (c(a, b) + c(b, f))`, then
`∑_x c(o, x) Π^{(0)}(o, x) ≤ 2 ∑_v q_{ov} ∑_{x ≠ o} (c(o, v) + c(v, x)) τ(o, x) τ(v, x)`. -/
theorem ldz_sum_Pi0_split {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (c : V → V → ℝ)
    (hc0 : ∀ a b, 0 ≤ c a b) (hc : ∀ a b f, c a f ≤ 2 * (c a b + c b f)) (o : V) :
    ∑ x, c o x * lei_Pi q o x 0 ≤ 2 * ∑ v, q s(o, v) *
      ∑ x ∈ univ.erase o, (c o v + c v x) * lei_tau q o x * lei_tau q v x := by
  rw [← add_sum_erase _ _ (mem_univ o), ldz_Pi0_self, mul_zero, zero_add]
  have hτ := ldz_tau_nonneg hq
  calc ∑ x ∈ univ.erase o, c o x * lei_Pi q o x 0
      ≤ ∑ x ∈ univ.erase o, ∑ v, c o x * (q s(o, v) * (lei_tau q o x * lei_tau q v x)) := by
        refine sum_le_sum fun x hx => ?_
        have h := (ldz_Pi0_bound hq o x).2.1
        simp only [lei_delta, (ne_of_mem_erase hx).symm, ite_false, sub_zero, one_mul] at h
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (hc0 o x)
        rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    _ ≤ ∑ x ∈ univ.erase o, ∑ v,
          2 * (c o v + c v x) * (q s(o, v) * (lei_tau q o x * lei_tau q v x)) :=
        sum_le_sum fun x _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hc o v x)
          (mul_nonneg (hq _).1 (mul_nonneg (hτ o x) (hτ v x)))
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by ring

end StatMech.Percolation
