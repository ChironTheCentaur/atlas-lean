/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Logic.Relation
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# The lace expansion identity for bond percolation on a finite graph

For bond percolation with independent bonds (bond `e` open with probability `q e`) on a finite
site set `V`, this file proves the exact `M`-step lace expansion identity of Hara–Slade:

`τ(o,x) = δ_{o,x} + Π_M(o,x) + ∑_{(u,v)} q_{uv} (δ_{o,u} + Π_M(o,u)) τ(v,x) + (-1)^{M+1} R_M(o,x)`,

with `Π_M = ∑_{N ≤ M} (-1)^N Π^{(N)}`, `Π^{(0)}(o,x) = ℙ(o ⇔ x) - δ_{o,x}`, `Π^{(N)}` the `N`-fold
nested expectation over `N + 1` independent copies, and `0 ≤ R_M`. On a finite graph with bond
density `p` the convolution term is `p D * (δ + Π_M) * τ`, `D` summing over neighbours
(`lei_laceExpansionIdentity_graph`). Everything is a finite sum: there is no limit and no
summability condition. The nearest-neighbour box `Λ_n ⊂ ℤ^d` is the case `V = Λ_n`,
`q = p` on the box bonds.

All expectations are finite sums over configurations `ω : Sym2 V → Bool`
(`lei_E q f = ∑_ω (∏_e q_e^{ω_e} (1 - q_e)^{1 - ω_e}) f ω`). The `N + 1` independent copies appear
as nested expectations: the expansion operator `lei_K` takes a fresh expectation at each step.

## Definitions (Slade, *The lace expansion and its applications*, LNM 1879, Ch. 3)

* `lei_conn ω a c`, `lei_connOff ω A a c` (`a ↔ c` with the sites of `A` removed),
  `lei_thru ω A a c` (`a ↔ c` through `A`: connected, but not off `A`).
* `lei_piv ω a c u v`: the directed bond `(u, v)` is open and pivotal for `a ↔ c`.
* `lei_dbl ω a c`: double connection `a ⇔ c`, i.e. connected with no pivotal bond.
* `lei_Ep ω A v x`: Slade's `E'(v, x; A)`.
* `lei_clus ω b w`: the cluster `C̃^{b}(w)` of `w` with `b` closed.
* `lei_K q Φ A w = ∑_{(u,v)} q_{uv} 𝔼[1{E'(w,u;A)} Φ(C̃^{uv}(w), v)]`; `lei_F` (`Π^{(N)}`) and
  `lei_G` (`R_M = G_{M+1}`) are its iterates on `ℙ(E')` and on `ℙ(through)`.

## Main results

* `lei_ind_cut`: the cutting-bond decomposition `{w ↔ x through A} = E'(w,x;A) ⊔
  ⨆_{(u,v)} E'(w,u;A) ∩ {(u,v) pivotal}`, with existence and uniqueness of the first such bond
  (`lei_exists_first`, `lei_first_unique`, from the ordering of pivotal bonds `lei_piv_order`).
* `lei_factor`: the factorization lemma, conditioning on `C̃^{(u,v)}(w)`
  (`lei_E_indep`, `lei_clus_eq`, `lei_twin_Ep`).
* `lei_oneStep`: `ℙ(w ↔ x through A) = ℙ(E'(w,x;A)) + K[τ^·(·,x)](A, w)`.
* `lei_laceExpansionIdentity`: the `M`-step identity, no hypothesis.
* `lei_R_nonneg`, `lei_R_le`: `0 ≤ R_M ≤ Π^{(M+1)}(x) + ∑_{(u,v)} q_{uv} Π^{(M+1)}(u) τ(v,x)`;
  `lei_Pi_nonneg` (`N ≥ 1`), `lei_Pi_zero`.

## Notes

* The bound `R_M ≤ Π^{(M+1)}` (without the convolution term) is false in general: `R_M` carries
  `{v ↔ x through C̃}` where `Π^{(M+1)}` carries the smaller `E'(v, x; C̃)`. An exact rational
  brute force on three small graphs finds `R_M > Π^{(M+1)}` at every tested `(M, x)`.
* `o ⇔ x` is defined as "connected with no pivotal bond". Its equivalence with two bond-disjoint
  open paths (Menger for two paths) is what the BK diagram bounds use; it is not needed here.

## References

* T. Hara and G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990), 333–391.
* G. Slade, *The lace expansion and its applications*, Lecture Notes in Math. 1879, Springer,
  2006.
-/

@[expose] public section

noncomputable section

open Finset Relation

namespace StatMech.Percolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A. Independent bonds on a finite site set -/

/-- Bond configurations on the finite site set `V`: `ω e = true` means that the bond `e` is
open. Loops `s(a, a)` are never used by a path. -/
abbrev LeiCfg (V : Type*) := Sym2 V → Bool

/-- The product weight of `ω` when each bond `e` is open independently with probability `q e`. -/
def lei_wt (q : Sym2 V → ℝ) (ω : LeiCfg V) : ℝ := ∏ e, if ω e then q e else 1 - q e

/-- Expectation under independent bonds with probabilities `q`, as a finite sum. -/
def lei_E (q : Sym2 V → ℝ) (f : LeiCfg V → ℝ) : ℝ := ∑ ω, lei_wt q ω * f ω

open Classical in
/-- The real indicator of a proposition. -/
def lei_ind (P : Prop) : ℝ := if P then 1 else 0

/-- Probability of an event under independent bonds with probabilities `q`. -/
def lei_P (q : Sym2 V → ℝ) (P : LeiCfg V → Prop) : ℝ := lei_E q fun ω => lei_ind (P ω)

/-- Kronecker delta on sites. -/
def lei_delta (a c : V) : ℝ := if a = c then 1 else 0

/-! ### B. Connections -/

/-- One open step between distinct sites, both outside `A`. -/
def lei_step (ω : LeiCfg V) (A : Set V) (a c : V) : Prop :=
  a ∉ A ∧ c ∉ A ∧ a ≠ c ∧ ω s(a, c) = true

/-- `a ↔ c` in the configuration with the sites of `A` removed (`a ∉ A` is required). -/
def lei_connOff (ω : LeiCfg V) (A : Set V) (a c : V) : Prop :=
  a ∉ A ∧ ReflTransGen (lei_step ω A) a c

/-- `a ↔ c`: an open path from `a` to `c`. -/
def lei_conn (ω : LeiCfg V) (a c : V) : Prop := ReflTransGen (lei_step ω ∅) a c

/-- `a ↔ c` through `A`: connected, but every open path from `a` to `c` meets `A`. -/
def lei_thru (ω : LeiCfg V) (A : Set V) (a c : V) : Prop :=
  lei_conn ω a c ∧ ¬ lei_connOff ω A a c

/-- The configuration `ω` with the bond `b` made closed. -/
def lei_close (ω : LeiCfg V) (b : Sym2 V) : LeiCfg V := Function.update ω b false

/-- The directed bond `(u, v)` is open and pivotal for `a ↔ c`, with `u` on the side of `a`:
with `{u, v}` closed, `a ↔ u` and `v ↔ c` but not `a ↔ c`. -/
def lei_piv (ω : LeiCfg V) (a c u v : V) : Prop :=
  u ≠ v ∧ ω s(u, v) = true ∧ lei_conn (lei_close ω s(u, v)) a u ∧
    lei_conn (lei_close ω s(u, v)) v c ∧ ¬ lei_conn (lei_close ω s(u, v)) a c

/-- Double connection `a ⇔ c`: connected with no pivotal bond (`a ⇔ a` always holds). -/
def lei_dbl (ω : LeiCfg V) (a c : V) : Prop := lei_conn ω a c ∧ ∀ u v, ¬ lei_piv ω a c u v

/-- Slade's event `E'(v, x; A)`: `v ↔ x` through `A`, and no pivotal bond `(u', v')` for
`v ↔ x` has `v ↔ u'` through `A`. -/
def lei_Ep (ω : LeiCfg V) (A : Set V) (v x : V) : Prop :=
  lei_thru ω A v x ∧ ∀ u' v', lei_piv ω v x u' v' → ¬ lei_thru ω A v u'

/-- The cluster `C̃^{b}(w)` of `w` in `ω` with the bond `b` made closed. -/
def lei_clus (ω : LeiCfg V) (b : Sym2 V) (w : V) : Set V := {z | lei_conn (lei_close ω b) w z}

/-- The two-point function `τ(a, c) = ℙ(a ↔ c)`. -/
def lei_tau (q : Sym2 V → ℝ) (a c : V) : ℝ := lei_P q fun ω => lei_conn ω a c

/-- The restricted two-point function `τ^A(a, c) = ℙ(a ↔ c off A)`. -/
def lei_tauOff (q : Sym2 V → ℝ) (A : Set V) (a c : V) : ℝ := lei_P q fun ω => lei_connOff ω A a c

/-! ### C. The expansion operator and the coefficients `Π^{(N)}` -/

/-- One expansion step: `(KΦ)(A, w) = ∑_{(u,v)} q_{uv} 𝔼[1{E'(w, u; A)} Φ(C̃^{uv}(w), v)]`. The
expectation is over a fresh copy of the bonds, so iterating `K` nests `N + 1` independent copies. -/
def lei_K (q : Sym2 V → ℝ) (Φ : Set V → V → ℝ) (A : Set V) (w : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * lei_E q fun ω => lei_ind (lei_Ep ω A w u) * Φ (lei_clus ω s(u, v) w) v

/-- `F_N(A, w) = K^N[ℙ(E'(·, x; ·))](A, w)`; `F_N(V, o) = Π^{(N)}(o, x)` (plus `δ` at `N = 0`). -/
def lei_F (q : Sym2 V → ℝ) (x : V) : ℕ → Set V → V → ℝ
  | 0 => fun A w => lei_P q fun ω => lei_Ep ω A w x
  | N + 1 => lei_K q (lei_F q x N)

/-- `G_N(A, w) = K^N[ℙ(· ↔ x through ·)](A, w)`; `G_{M+1}(V, o)` is the remainder `R_M`. -/
def lei_G (q : Sym2 V → ℝ) (x : V) : ℕ → Set V → V → ℝ
  | 0 => fun A w => lei_P q fun ω => lei_thru ω A w x
  | N + 1 => lei_K q (lei_G q x N)

/-- `Π^{(N)}(o, x)`, with `Π^{(0)}(o, x) = ℙ(o ⇔ x) - δ_{o,x}`. -/
def lei_Pi (q : Sym2 V → ℝ) (o x : V) (N : ℕ) : ℝ :=
  lei_F q x N Set.univ o - if N = 0 then lei_delta o x else 0

/-- `Π_M(o, x) = ∑_{N ≤ M} (-1)^N Π^{(N)}(o, x)`. -/
def lei_PiM (q : Sym2 V → ℝ) (o x : V) (M : ℕ) : ℝ :=
  ∑ N ∈ range (M + 1), (-1) ^ N * lei_Pi q o x N

/-- The remainder `R_M(o, x) = G_{M+1}(V, o)`. -/
def lei_R (q : Sym2 V → ℝ) (o x : V) (M : ℕ) : ℝ := lei_G q x (M + 1) Set.univ o

/-- The one-step expansion: `ℙ(w ↔ x through A) = ℙ(E'(w, x; A)) + K[τ^·(·, x)](A, w)`.
Proved below as `lei_oneStep`. -/
def lei_OneStep (q : Sym2 V → ℝ) : Prop :=
  ∀ (A : Set V) (w x : V), lei_P q (fun ω => lei_thru ω A w x) =
    lei_P q (fun ω => lei_Ep ω A w x) + lei_K q (fun B y => lei_tauOff q B y x) A w

/-! ### D. Linearity -/

theorem lei_E_add (q : Sym2 V → ℝ) (f g : LeiCfg V → ℝ) :
    lei_E q (fun ω => f ω + g ω) = lei_E q f + lei_E q g := by
  simp [lei_E, mul_add, sum_add_distrib]

theorem lei_E_sub (q : Sym2 V → ℝ) (f g : LeiCfg V → ℝ) :
    lei_E q (fun ω => f ω - g ω) = lei_E q f - lei_E q g := by
  simp [lei_E, mul_sub, sum_sub_distrib]

theorem lei_E_mul_const (q : Sym2 V → ℝ) (f : LeiCfg V → ℝ) (c : ℝ) :
    lei_E q (fun ω => f ω * c) = lei_E q f * c := by
  simp [lei_E, sum_mul, mul_assoc]

theorem lei_E_congr (q : Sym2 V → ℝ) {f g : LeiCfg V → ℝ} (h : ∀ ω, f ω = g ω) :
    lei_E q f = lei_E q g := by
  simp [lei_E, h]

theorem lei_K_congr (q : Sym2 V → ℝ) {Φ Ψ : Set V → V → ℝ} (h : ∀ B y, Φ B y = Ψ B y)
    (A : Set V) (w : V) : lei_K q Φ A w = lei_K q Ψ A w := by
  simp [lei_K, h]

theorem lei_K_add (q : Sym2 V → ℝ) (Φ Ψ : Set V → V → ℝ) (A : Set V) (w : V) :
    lei_K q (fun B y => Φ B y + Ψ B y) A w = lei_K q Φ A w + lei_K q Ψ A w := by
  simp only [lei_K, ← sum_add_distrib, mul_add, lei_E_add]

theorem lei_K_sub (q : Sym2 V → ℝ) (Φ Ψ : Set V → V → ℝ) (A : Set V) (w : V) :
    lei_K q (fun B y => Φ B y - Ψ B y) A w = lei_K q Φ A w - lei_K q Ψ A w := by
  simp only [lei_K, ← sum_sub_distrib, mul_sub, lei_E_sub]

theorem lei_K_smul (q : Sym2 V → ℝ) (c : ℝ) (Φ : Set V → V → ℝ) (A : Set V) (w : V) :
    lei_K q (fun B y => c * Φ B y) A w = c * lei_K q Φ A w := by
  simp only [lei_K, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have : (fun ω => lei_ind (lei_Ep ω A w u) * (c * Φ (lei_clus ω s(u, v) w) v)) =
      fun ω => (lei_ind (lei_Ep ω A w u) * Φ (lei_clus ω s(u, v) w) v) * c := by
    funext ω; ring
  rw [this, lei_E_mul_const]; ring

theorem lei_K_sum (q : Sym2 V → ℝ) (c : V → ℝ) (Φ : V → Set V → V → ℝ) (A : Set V) (w : V) :
    lei_K q (fun B y => ∑ i, c i * Φ i B y) A w = ∑ i, c i * lei_K q (Φ i) A w := by
  have key : ∀ s : Finset V,
      lei_K q (fun B y => ∑ i ∈ s, c i * Φ i B y) A w = ∑ i ∈ s, c i * lei_K q (Φ i) A w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [lei_K, lei_E]
    | insert a s ha ih =>
      simp only [sum_insert ha]
      rw [lei_K_add, lei_K_smul, ih]
  exact key univ

/-- `K` applied to a function of the site only. -/
theorem lei_K_const (q : Sym2 V → ℝ) (g : V → ℝ) (A : Set V) (w : V) :
    lei_K q (fun _ y => g y) A w = ∑ u, (∑ v, q s(u, v) * g v) * lei_F q u 0 A w := by
  simp only [lei_K, lei_F, lei_P, sum_mul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [lei_E_mul_const]; ring

/-! ### D'. Probability: total mass, a single bond, independence -/

theorem lei_E_zero (q : Sym2 V → ℝ) : lei_E q (fun _ => 0) = 0 := by simp [lei_E]

theorem lei_E_sum (q : Sym2 V → ℝ) {ι : Type*} (s : Finset ι) (f : ι → LeiCfg V → ℝ) :
    lei_E q (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, lei_E q (f i) := by
  simp only [lei_E, mul_sum]; exact sum_comm

theorem lei_ind_and (P Q : Prop) : lei_ind (P ∧ Q) = lei_ind P * lei_ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [lei_ind, hP, hQ]

theorem lei_ind_neg {P : Prop} (h : ¬ P) : lei_ind P = 0 := by simp [lei_ind, h]

theorem lei_ind_pos {P : Prop} (h : P) : lei_ind P = 1 := by simp [lei_ind, h]

theorem lei_ind_nonneg (P : Prop) : 0 ≤ lei_ind P := by
  unfold lei_ind; split_ifs <;> norm_num

theorem lei_sum_wt (q : Sym2 V → ℝ) : ∑ ω : LeiCfg V, lei_wt q ω = 1 := by
  simp only [lei_wt]
  rw [Fintype.prod_sum (fun e (t : Bool) => if t then q e else 1 - q e) |>.symm]
  simp

omit [DecidableEq V] in
theorem lei_wt_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ω : LeiCfg V) :
    0 ≤ lei_wt q ω :=
  prod_nonneg fun e _ => by split_ifs <;> linarith [hq e]

theorem lei_E_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {f : LeiCfg V → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ lei_E q f :=
  sum_nonneg fun ω _ => mul_nonneg (lei_wt_nonneg hq ω) (hf ω)

theorem lei_E_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {f g : LeiCfg V → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : lei_E q f ≤ lei_E q g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (lei_wt_nonneg hq ω)

open Classical in
/-- Mixing two configurations along `T`. -/
def lei_mix (T : Set (Sym2 V)) (α β : LeiCfg V) : LeiCfg V := fun e => if e ∈ T then α e else β e

omit [DecidableEq V] in
open Classical in
theorem lei_wt_mix (q : Sym2 V → ℝ) (T : Set (Sym2 V)) (α β : LeiCfg V) :
    lei_wt q (lei_mix T α β) * lei_wt q (lei_mix T β α) = lei_wt q α * lei_wt q β := by
  simp only [lei_wt, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ T <;> simp [lei_mix, h, mul_comm]

open Classical in
/-- **Independence**: a function of the bonds in `T` and a function of the bonds off `T`. -/
theorem lei_E_indep (q : Sym2 V → ℝ) (T : Set (Sym2 V)) {f g : LeiCfg V → ℝ}
    (hf : ∀ ω ω', (∀ e ∈ T, ω e = ω' e) → f ω = f ω')
    (hg : ∀ ω ω', (∀ e ∉ T, ω e = ω' e) → g ω = g ω') :
    lei_E q (fun ω => f ω * g ω) = lei_E q f * lei_E q g := by
  let σ : LeiCfg V × LeiCfg V → LeiCfg V × LeiCfg V :=
    fun p => (lei_mix T p.1 p.2, lei_mix T p.2 p.1)
  have hinv : Function.Involutive σ := by
    intro p; ext e <;> by_cases h : e ∈ T <;> simp [σ, lei_mix, h]
  have key : lei_E q f * lei_E q g =
      ∑ p : LeiCfg V × LeiCfg V, lei_wt q p.1 * lei_wt q p.2 * (f p.1 * g p.1) := by
    rw [lei_E, lei_E, sum_mul_sum, ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp (hinv.toPerm σ)]
    refine Fintype.sum_congr _ _ fun p => ?_
    simp only [Function.Involutive.coe_toPerm, σ]
    have h1 : f (lei_mix T p.1 p.2) = f p.1 := hf _ _ fun e he => by simp [lei_mix, he]
    have h2 : g (lei_mix T p.2 p.1) = g p.1 := hg _ _ fun e he => by simp [lei_mix, he]
    rw [h1, h2, ← lei_wt_mix q T p.1 p.2]; ring
  rw [key, Fintype.sum_prod_type]
  simp only [lei_E]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_mul, ← mul_sum, lei_sum_wt, mul_one]

/-! ### F. Connection toolkit -/

/-- `ω' ≤ ω`: every bond open in `ω'` is open in `ω`. -/
def lei_le (ω' ω : LeiCfg V) : Prop := ∀ e, ω' e = true → ω e = true

/-- No open bond of `ω` joins `S` to its complement. -/
def lei_closedIn (ω : LeiCfg V) (S : Set V) : Prop := ∀ a c, a ∈ S → c ∉ S → ω s(a, c) = false

omit [Fintype V] in
theorem lei_close_le (ω : LeiCfg V) (b : Sym2 V) : lei_le (lei_close ω b) ω := by
  intro e he; by_cases h : e = b
  · subst h; simp [lei_close] at he
  · simpa [lei_close, h] using he

omit [Fintype V] in
theorem lei_close_ne {ω : LeiCfg V} {b e : Sym2 V} (h : e ≠ b) : lei_close ω b e = ω e := by
  simp [lei_close, h]

omit [Fintype V] in
theorem lei_close_self (ω : LeiCfg V) (b : Sym2 V) : lei_close ω b b = false := by
  simp [lei_close]

omit [Fintype V] in
theorem lei_le_close {ω ω' : LeiCfg V} (h : lei_le ω' ω) (b : Sym2 V) :
    lei_le (lei_close ω' b) (lei_close ω b) := by
  intro e he; by_cases hb : e = b
  · subst hb; simp [lei_close] at he
  · rw [lei_close_ne hb] at he ⊢; exact h e he

omit [Fintype V] [DecidableEq V] in
theorem lei_closedIn_mono {ω ω' : LeiCfg V} {S : Set V} (h : lei_closedIn ω S)
    (hle : lei_le ω' ω) : lei_closedIn ω' S := by
  intro a c ha hc
  by_contra h'
  have := hle _ (by simpa using h')
  simp [h a c ha hc] at this

omit [Fintype V] [DecidableEq V] in
theorem lei_rt_mono {ω ω' : LeiCfg V} {A A' : Set V} (h : lei_le ω ω') (hA : A' ⊆ A) {a c : V}
    (hp : ReflTransGen (lei_step ω A) a c) : ReflTransGen (lei_step ω' A') a c := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    exact ih.tail ⟨fun h' => hs.1 (hA h'), fun h' => hs.2.1 (hA h'), hs.2.2.1, h _ hs.2.2.2⟩

omit [Fintype V] [DecidableEq V] in
theorem lei_conn_mono {ω ω' : LeiCfg V} (h : lei_le ω ω') {a c : V} (hp : lei_conn ω a c) :
    lei_conn ω' a c := lei_rt_mono h subset_rfl hp

omit [Fintype V] [DecidableEq V] in
theorem lei_connOff_conn {ω : LeiCfg V} {A : Set V} {a c : V} (h : lei_connOff ω A a c) :
    lei_conn ω a c := lei_rt_mono (fun _ h => h) (Set.empty_subset A) h.2

omit [Fintype V] [DecidableEq V] in
theorem lei_rt_symm {ω : LeiCfg V} {A : Set V} {a c : V}
    (h : ReflTransGen (lei_step ω A) a c) : ReflTransGen (lei_step ω A) c a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    exact ReflTransGen.head ⟨hs.2.1, hs.1, hs.2.2.1.symm,
      by rw [Sym2.eq_swap]; exact hs.2.2.2⟩ ih

omit [Fintype V] [DecidableEq V] in
theorem lei_rt_notMem {ω : LeiCfg V} {A : Set V} {a z : V} (ha : a ∉ A)
    (h : ReflTransGen (lei_step ω A) a z) : z ∉ A := by
  induction h with
  | refl => exact ha
  | tail _ hs _ => exact hs.2.1

omit [Fintype V] [DecidableEq V] in
/-- A closed set traps every path that starts in it. -/
theorem lei_trap {ω : LeiCfg V} {A S : Set V} (hS : lei_closedIn ω S) {a z : V} (ha : a ∈ S)
    (h : ReflTransGen (lei_step ω A) a z) : z ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hs ih =>
    by_contra hc; exact absurd hs.2.2.2 (by simp [hS _ _ ih hc])

omit [Fintype V] [DecidableEq V] in
/-- A path that starts outside a closed set avoids it. -/
theorem lei_avoid {ω : LeiCfg V} {S : Set V} (hS : lei_closedIn ω S) {a z : V} (ha : a ∉ S)
    (h : lei_conn ω a z) : ReflTransGen (lei_step ω S) a z := by
  have : ReflTransGen (lei_step ω S) a z ∧ z ∉ S := by
    induction h with
    | refl => exact ⟨ReflTransGen.refl, ha⟩
    | @tail y c _ hs ih =>
      have hc : c ∉ S := by
        intro hc
        have := hS c y hc ih.2
        exact absurd hs.2.2.2 (by rw [Sym2.eq_swap, this]; simp)
      exact ⟨ih.1.tail ⟨ih.2, hc, hs.2.2.1, hs.2.2.2⟩, hc⟩
  exact this.1

omit [Fintype V] [DecidableEq V] in
/-- Locality: from a closed set, paths only see bonds touching the set. -/
theorem lei_local {ω₁ ω₂ : LeiCfg V} {A S : Set V} (hS : lei_closedIn ω₁ S)
    (hag : ∀ a c, a ∈ S → ω₁ s(a, c) = ω₂ s(a, c)) {a z : V} (ha : a ∈ S)
    (h : ReflTransGen (lei_step ω₁ A) a z) : ReflTransGen (lei_step ω₂ A) a z := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail y c hp hs ih =>
    exact ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, by rw [← hag y c (lei_trap hS ha hp)]; exact hs.2.2.2⟩

omit [Fintype V] [DecidableEq V] in
theorem lei_closedIn_of_agree {ω₁ ω₂ : LeiCfg V} {S : Set V} (hS : lei_closedIn ω₁ S)
    (hag : ∀ a c, a ∈ S → ω₁ s(a, c) = ω₂ s(a, c)) : lei_closedIn ω₂ S :=
  fun a c ha hc => by rw [← hag a c ha]; exact hS a c ha hc

omit [Fintype V] in
/-- The cluster `C̃^b(w)` is closed in `ω` with `b` closed. -/
theorem lei_clus_closed (ω : LeiCfg V) (b : Sym2 V) (w : V) :
    lei_closedIn (lei_close ω b) (lei_clus ω b w) := by
  intro a c ha hc
  by_contra h
  exact hc (ReflTransGen.tail ha ⟨Set.notMem_empty a, Set.notMem_empty c,
    fun hac => hc (hac ▸ ha), by simpa using h⟩)

omit [Fintype V] in
/-- **Bridge**: if `b = {u, v}` is the only open bond of `ω` leaving `S` (with `u ∈ S`), a path
from `S` reaches `S` without `b`, and reaches `u` without `b` if it leaves `S`. -/
theorem lei_bridge {ω : LeiCfg V} {A S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∉ S)
    (hS : lei_closedIn (lei_close ω s(u, v)) S) {a z : V} (ha : a ∈ S)
    (h : ReflTransGen (lei_step ω A) a z) :
    (z ∈ S → ReflTransGen (lei_step (lei_close ω s(u, v)) A) a z) ∧
      (z ∉ S → ReflTransGen (lei_step (lei_close ω s(u, v)) A) a u) := by
  induction h with
  | refl => exact ⟨fun _ => ReflTransGen.refl, fun h => absurd ha h⟩
  | @tail y c _ hs ih =>
    by_cases hy : y ∈ S <;> by_cases hc : c ∈ S
    · have hne : s(y, c) ≠ s(u, v) := by
        intro he; rcases Sym2.eq_iff.1 he with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hv hc
        · exact hv hy
      exact ⟨fun _ => (ih.1 hy).tail ⟨hs.1, hs.2.1, hs.2.2.1,
        by rw [lei_close_ne hne]; exact hs.2.2.2⟩, fun h => absurd hc h⟩
    · have he : s(y, c) = s(u, v) := by
        by_contra hne; have := hS y c hy hc
        rw [lei_close_ne hne] at this; exact absurd hs.2.2.2 (by simp [this])
      have : y = u := by
        rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact absurd hy hv
      subst this
      exact ⟨fun h => absurd h hc, fun _ => ih.1 hy⟩
    · have he : s(y, c) = s(u, v) := by
        by_contra hne; have := hS c y hc hy
        rw [show s(c, y) = s(y, c) from Sym2.eq_swap, lei_close_ne hne] at this
        exact absurd hs.2.2.2 (by simp [this])
      have : c = u := by
        rcases Sym2.eq_iff.1 he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact absurd hc hv
        · rfl
      subst this
      exact ⟨fun _ => ih.2 hy, fun h => absurd hc h⟩
    · exact ⟨fun h => absurd h hc, fun _ => ih.2 hy⟩

omit [Fintype V] in
/-- Closing one open bond `{u', v'}` with `w ↔ u'` still: the cluster of `w` splits into the
parts of `w` and of `v'`. -/
theorem lei_split {ω : LeiCfg V} {w u' v' z : V} (hw : lei_conn (lei_close ω s(u', v')) w u')
    (h : lei_conn ω w z) :
    lei_conn (lei_close ω s(u', v')) w z ∨ lei_conn (lei_close ω s(u', v')) v' z := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail y c _ hs ih =>
    by_cases he : s(y, c) = s(u', v')
    · rcases Sym2.eq_iff.1 he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr ReflTransGen.refl
      · exact Or.inl hw
    · have hs' : lei_step (lei_close ω s(u', v')) ∅ y c :=
        ⟨hs.1, hs.2.1, hs.2.2.1, by rw [lei_close_ne he]; exact hs.2.2.2⟩
      exact ih.imp (fun h => h.tail hs') (fun h => h.tail hs')

/-! ### G. Pivotal bonds: ordering, the first pivotal bond, the cutting decomposition -/

omit [Fintype V] in
theorem lei_piv_conn {ω : LeiCfg V} {a c u v : V} (h : lei_piv ω a c u v) : lei_conn ω a c := by
  obtain ⟨huv, hb, h1, h2, _⟩ := h
  have hs : lei_step ω ∅ u v := ⟨Set.notMem_empty u, Set.notMem_empty v, huv, hb⟩
  exact ((lei_conn_mono (lei_close_le ω _) h1).tail hs).trans (lei_conn_mono (lei_close_le ω _) h2)

omit [Fintype V] in
theorem lei_piv_v_notMem {ω : LeiCfg V} {a c u v : V} (h : lei_piv ω a c u v) :
    v ∉ lei_clus ω s(u, v) a := fun hv => h.2.2.2.2 (ReflTransGen.trans hv h.2.2.2.1)

omit [Fintype V] in
/-- A pivotal bond for `w ↔ u`, where `(u, v)` is pivotal for `w ↔ x`, is pivotal for `w ↔ x`. -/
theorem lei_piv_trans {ω : LeiCfg V} {w x u v u' v' : V} (h : lei_piv ω w x u v)
    (h' : lei_piv ω w u u' v') : lei_piv ω w x u' v' := by
  obtain ⟨huv', hb', h1, h2, h3⟩ := h'
  have hnx : ¬ lei_conn (lei_close ω s(u', v')) w x := by
    intro hx
    have hcl : lei_closedIn (lei_close (lei_close ω s(u', v')) s(u, v)) (lei_clus ω s(u, v) w) :=
      lei_closedIn_mono (lei_clus_closed ω _ w) (lei_le_close (lei_close_le ω _) _)
    have := (lei_bridge h.2.2.1 (lei_piv_v_notMem h) hcl ReflTransGen.refl hx).2 h.2.2.2.2
    exact h3 (lei_conn_mono (lei_close_le _ _) this)
  refine ⟨huv', hb', h1, ?_, hnx⟩
  exact (lei_split h1 (lei_piv_conn h)).resolve_left hnx

omit [Fintype V] in
/-- Two distinct pivotal bonds for `w ↔ x` are ordered. -/
theorem lei_piv_order {ω : LeiCfg V} {w x u₁ v₁ u₂ v₂ : V} (h₁ : lei_piv ω w x u₁ v₁)
    (h₂ : lei_piv ω w x u₂ v₂) (hne : ¬ (u₁ = u₂ ∧ v₁ = v₂)) :
    lei_piv ω w u₂ u₁ v₁ ∨ lei_piv ω w u₁ u₂ v₂ := by
  by_contra hno
  push Not at hno
  obtain ⟨hn1, hn2⟩ := hno
  have hc1 : lei_conn (lei_close ω s(u₁, v₁)) w u₂ := by
    by_contra hc
    refine hn1 ⟨h₁.1, h₁.2.1, h₁.2.2.1, ?_, hc⟩
    exact (lei_split h₁.2.2.1 (lei_conn_mono (lei_close_le ω _) h₂.2.2.1)).resolve_left hc
  have hc2 : lei_conn (lei_close ω s(u₂, v₂)) w u₁ := by
    by_contra hc
    refine hn2 ⟨h₂.1, h₂.2.1, h₂.2.2.1, ?_, hc⟩
    exact (lei_split h₂.2.2.1 (lei_conn_mono (lei_close_le ω _) h₁.2.2.1)).resolve_left hc
  have hb : s(u₂, v₂) ≠ s(u₁, v₁) := by
    intro he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne ⟨rfl, rfl⟩
    · have e : s(v₂, u₂) = s(u₂, v₂) := Sym2.eq_swap
      have a1 := h₁.2.2.2.1
      have a2 := h₁.2.2.2.2
      rw [e] at a1 a2
      exact a2 (h₂.2.2.1.trans a1)
  have hv2 : v₂ ∈ lei_clus ω s(u₁, v₁) w :=
    ReflTransGen.tail hc1 ⟨Set.notMem_empty _, Set.notMem_empty _, h₂.1,
      by rw [lei_close_ne hb]; exact h₂.2.1⟩
  have hcl : lei_closedIn (lei_close (lei_close ω s(u₂, v₂)) s(u₁, v₁)) (lei_clus ω s(u₁, v₁) w) :=
    lei_closedIn_mono (lei_clus_closed ω _ w) (lei_le_close (lei_close_le ω _) _)
  have hb2 := (lei_bridge h₁.2.2.1 (lei_piv_v_notMem h₁) hcl hv2 h₂.2.2.2.1).2 h₁.2.2.2.2
  have hvu : lei_conn (lei_close ω s(u₂, v₂)) v₂ u₁ := lei_conn_mono (lei_close_le _ _) hb2
  exact h₂.2.2.2.2 ((hc2.trans (lei_rt_symm hvu)).trans h₂.2.2.2.1)

omit [Fintype V] in
theorem lei_Ep_piv_thru {ω : LeiCfg V} {A : Set V} {w x u v : V} (hE : lei_Ep ω A w u)
    (hp : lei_piv ω w x u v) : lei_thru ω A w x := by
  refine ⟨lei_piv_conn hp, fun ⟨hwA, hpath⟩ => ?_⟩
  have := (lei_bridge hp.2.2.1 (lei_piv_v_notMem hp) (lei_clus_closed ω _ w) ReflTransGen.refl
    hpath).2 hp.2.2.2.2
  exact hE.1.2 ⟨hwA, lei_rt_mono (lei_close_le ω _) subset_rfl this⟩

open Classical in
theorem lei_exists_first {ω : LeiCfg V} {A : Set V} {w x : V} :
    ∀ n u v, (univ.filter fun p : V × V => lei_piv ω w u p.1 p.2 ∧ lei_thru ω A w p.1).card = n →
      lei_piv ω w x u v → lei_thru ω A w u → ∃ u v, lei_Ep ω A w u ∧ lei_piv ω w x u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn hp ht
    by_cases hE : lei_Ep ω A w u
    · exact ⟨u, v, hE, hp⟩
    · have : ∃ u' v', lei_piv ω w u u' v' ∧ lei_thru ω A w u' := by
        by_contra hno; push Not at hno; exact hE ⟨ht, hno⟩
      obtain ⟨u', v', hp', ht'⟩ := this
      refine ih _ ?_ u' v' rfl (lei_piv_trans hp hp') ht'
      rw [← hn]
      refine card_lt_card ⟨fun p hpm => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hpm ⊢
        exact ⟨lei_piv_trans hp' hpm.1, hpm.2⟩
      · have : (u', v') ∈ univ.filter
            (fun p : V × V => lei_piv ω w u' p.1 p.2 ∧ lei_thru ω A w p.1) :=
          hsub (by simp [hp', ht'])
        simp only [mem_filter, mem_univ, true_and] at this
        exact this.1.2.2.2.2 this.1.2.2.1

omit [Fintype V] in
theorem lei_first_unique {ω : LeiCfg V} {A : Set V} {w x u₁ v₁ u₂ v₂ : V}
    (h₁ : lei_Ep ω A w u₁ ∧ lei_piv ω w x u₁ v₁) (h₂ : lei_Ep ω A w u₂ ∧ lei_piv ω w x u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  by_contra hne
  rcases lei_piv_order h₁.2 h₂.2 hne with h | h
  · exact h₂.1.2 _ _ h h₁.1.1
  · exact h₁.1.2 _ _ h h₂.1.1

/-- **Cutting-bond decomposition**: `{w ↔ x through A} = E'(w, x; A) ⊔ ⨆_{(u,v)} (E'(w, u; A) ∩
{(u, v) open and pivotal for w ↔ x})`, as an identity of indicators. -/
theorem lei_ind_cut (ω : LeiCfg V) (A : Set V) (w x : V) :
    lei_ind (lei_thru ω A w x) =
      lei_ind (lei_Ep ω A w x) + ∑ u, ∑ v, lei_ind (lei_Ep ω A w u ∧ lei_piv ω w x u v) := by
  rw [← Fintype.sum_prod_type' (fun u v => lei_ind (lei_Ep ω A w u ∧ lei_piv ω w x u v))]
  by_cases hE : lei_Ep ω A w x
  · rw [sum_eq_zero fun p _ => lei_ind_neg fun h => hE.2 _ _ h.2 h.1.1]
    simp [lei_ind, hE.1, hE]
  · by_cases ht : lei_thru ω A w x
    · have : ∃ u v, lei_piv ω w x u v ∧ lei_thru ω A w u := by
        by_contra hno; push Not at hno; exact hE ⟨ht, hno⟩
      obtain ⟨u, v, hp, htu⟩ := this
      obtain ⟨u₀, v₀, h₀⟩ := lei_exists_first _ u v rfl hp htu
      rw [sum_eq_single (u₀, v₀)]
      · simp [lei_ind, ht, hE, h₀]
      · intro p _ hp0
        exact lei_ind_neg fun h =>
          hp0 (Prod.ext (lei_first_unique h h₀).1 (lei_first_unique h h₀).2)
      · simp
    · rw [sum_eq_zero fun p _ => lei_ind_neg fun h => ht (lei_Ep_piv_thru h.1 h.2)]
      simp [lei_ind, ht, hE]

/-! ### H. Transfer of `E'(w, u; A)` across a bridge and across configurations -/

/-- `ω₁` and `ω₂` agree on every bond touching `S` other than `{u, v}`, and `S` is closed in
`ω₁` once `{u, v}` is closed. -/
def lei_twin (S : Set V) (u v : V) (ω₁ ω₂ : LeiCfg V) : Prop :=
  (∀ a c, a ∈ S → s(a, c) ≠ s(u, v) → ω₁ s(a, c) = ω₂ s(a, c)) ∧
    lei_closedIn (lei_close ω₁ s(u, v)) S

omit [Fintype V] in
theorem lei_twin_agree {S : Set V} {u v : V} {ω₁ ω₂ : LeiCfg V} (h : lei_twin S u v ω₁ ω₂) :
    ∀ a c, a ∈ S → lei_close ω₁ s(u, v) s(a, c) = lei_close ω₂ s(u, v) s(a, c) := by
  intro a c ha
  by_cases he : s(a, c) = s(u, v)
  · rw [he, lei_close_self, lei_close_self]
  · rw [lei_close_ne he, lei_close_ne he]; exact h.1 a c ha he

omit [Fintype V] in
theorem lei_twin_symm {S : Set V} {u v : V} {ω₁ ω₂ : LeiCfg V} (h : lei_twin S u v ω₁ ω₂) :
    lei_twin S u v ω₂ ω₁ :=
  ⟨fun a c ha he => (h.1 a c ha he).symm, lei_closedIn_of_agree h.2 (lei_twin_agree h)⟩

omit [Fintype V] in
theorem lei_twin_close {S : Set V} {u v : V} {ω₁ ω₂ : LeiCfg V} (h : lei_twin S u v ω₁ ω₂)
    (b : Sym2 V) : lei_twin S u v (lei_close ω₁ b) (lei_close ω₂ b) := by
  refine ⟨fun a c ha he => ?_, lei_closedIn_mono h.2 (lei_le_close (lei_close_le ω₁ b) _)⟩
  by_cases hb : s(a, c) = b
  · rw [hb, lei_close_self, lei_close_self]
  · rw [lei_close_ne hb, lei_close_ne hb]; exact h.1 a c ha he

omit [Fintype V] in
theorem lei_twin_bridge {S : Set V} {u v : V} {ω : LeiCfg V}
    (hS : lei_closedIn (lei_close ω s(u, v)) S) : lei_twin S u v ω (lei_close ω s(u, v)) :=
  ⟨fun _ _ _ he => (lei_close_ne he).symm, hS⟩

omit [Fintype V] in
theorem lei_twin_reach {S : Set V} {u v : V} {ω₁ ω₂ : LeiCfg V} {A : Set V} (hu : u ∈ S)
    (hv : v ∉ S) (h : lei_twin S u v ω₁ ω₂) {a z : V} (ha : a ∈ S) (hz : z ∈ S)
    (hp : ReflTransGen (lei_step ω₁ A) a z) : ReflTransGen (lei_step ω₂ A) a z :=
  lei_rt_mono (lei_close_le ω₂ _) subset_rfl
    (lei_local h.2 (lei_twin_agree h) ha ((lei_bridge hu hv h.2 ha hp).1 hz))

omit [Fintype V] in
theorem lei_twin_out {S : Set V} {u v : V} {ω₁ ω₂ : LeiCfg V} {A : Set V} (hu : u ∈ S)
    (hv : v ∉ S) (h : lei_twin S u v ω₁ ω₂) {a z : V} (ha : a ∈ S) (hz : z ∉ S)
    (hp : ReflTransGen (lei_step ω₁ A) a z) : ReflTransGen (lei_step ω₁ A) a u :=
  lei_rt_mono (lei_close_le ω₁ _) subset_rfl ((lei_bridge hu hv h.2 ha hp).2 hz)

omit [Fintype V] in
/-- `E'(w, u; A)` is unchanged between twin configurations. -/
theorem lei_twin_Ep {S : Set V} {u v w : V} {A : Set V} {ω₁ ω₂ : LeiCfg V} (hu : u ∈ S)
    (hv : v ∉ S) (hw : w ∈ S) (h : lei_twin S u v ω₁ ω₂) (hE : lei_Ep ω₁ A w u) :
    lei_Ep ω₂ A w u := by
  have h' := lei_twin_symm h
  refine ⟨⟨lei_twin_reach hu hv h hw hu hE.1.1,
    fun hc => hE.1.2 ⟨hc.1, lei_twin_reach hu hv h' hw hu hc.2⟩⟩, ?_⟩
  intro u' v' hp ht
  obtain ⟨huv', hb', h1, h2, h3⟩ := hp
  have h2c := lei_twin_close h' s(u', v')
  have hu' : u' ∈ S := by
    by_contra hu'; exact h3 (lei_twin_out hu hv h2c hw hu' h1)
  have hbne : s(u', v') ≠ s(u, v) := by
    intro he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h3 h1
    · exact hv hu'
  have hv' : v' ∈ S := by
    by_contra hv'
    have := h'.2 u' v' hu' hv'
    rw [lei_close_ne hbne] at this
    exact absurd hb' (by simp [this])
  have hb1 : ω₁ s(u', v') = true := by rw [h.1 u' v' hu' hbne]; exact hb'
  have hp1 : lei_piv ω₁ w u u' v' :=
    ⟨huv', hb1, lei_twin_reach hu hv h2c hw hu' h1, lei_twin_reach hu hv h2c hv' hu h2,
      fun hc => h3 (lei_twin_reach hu hv (lei_twin_close h s(u', v')) hw hu hc)⟩
  exact hE.2 u' v' hp1 ⟨lei_twin_reach hu hv h' hw hu' ht.1,
    fun hc => ht.2 ⟨hc.1, lei_twin_reach hu hv h hw hu' hc.2⟩⟩

/-! ### I. Factorization: conditioning on the cluster `C̃^{(u,v)}(w)` -/

theorem lei_ind_congr {P Q : Prop} (h : P ↔ Q) : lei_ind P = lei_ind Q := by
  rw [show P = Q from propext h]

theorem lei_E_bond (q : Sym2 V → ℝ) (b : Sym2 V) :
    lei_E q (fun ω => lei_ind (ω b = true)) = q b := by
  have h : ∀ ω : LeiCfg V, lei_wt q ω * lei_ind (ω b = true) =
      ∏ e, ((if ω e then q e else 1 - q e) * (if e = b then (if ω e then 1 else 0) else 1)) := by
    intro ω
    rw [prod_mul_distrib, prod_ite_eq' univ b]
    by_cases hb : ω b <;> simp [lei_wt, lei_ind, hb]
  simp only [lei_E, h]
  rw [← Fintype.prod_sum (fun e (t : Bool) =>
    (if t then q e else 1 - q e) * (if e = b then (if t then 1 else 0) else 1))]
  rw [prod_eq_single b]
  · simp
  · intro e _ he; simp [he]
  · simp

omit [Fintype V] [DecidableEq V] in
theorem lei_rt_congr {ω ω' : LeiCfg V} {S : Set V}
    (h : ∀ a c, a ∉ S → c ∉ S → ω s(a, c) = ω' s(a, c)) {a z : V}
    (hp : ReflTransGen (lei_step ω S) a z) : ReflTransGen (lei_step ω' S) a z := by
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    exact ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, by rw [← h _ _ hs.1 hs.2.1]; exact hs.2.2.2⟩

omit [Fintype V] in
theorem lei_rt_close_off {ω : LeiCfg V} {S : Set V} {u v : V} (hu : u ∈ S) {a z : V}
    (hp : ReflTransGen (lei_step ω S) a z) :
    ReflTransGen (lei_step (lei_close ω s(u, v)) S) a z := by
  refine lei_rt_congr (fun a c ha hc => ?_) hp
  have : s(a, c) ≠ s(u, v) := by
    intro he; rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ha hu
    · exact hc hu
  exact (lei_close_ne this).symm

omit [Fintype V] in
/-- The cluster `C̃^b(w)` is determined by the bonds other than `b` touching it. -/
theorem lei_clus_eq {ω ω' : LeiCfg V} {b : Sym2 V} {w : V}
    (hag : ∀ a c, a ∈ lei_clus ω b w → s(a, c) ≠ b → ω s(a, c) = ω' s(a, c)) :
    lei_clus ω' b w = lei_clus ω b w := by
  have hS := lei_clus_closed ω b w
  have hag' : ∀ a c, a ∈ lei_clus ω b w → lei_close ω b s(a, c) = lei_close ω' b s(a, c) := by
    intro a c ha
    by_cases he : s(a, c) = b
    · rw [he, lei_close_self, lei_close_self]
    · rw [lei_close_ne he, lei_close_ne he]; exact hag a c ha he
  have hw : w ∈ lei_clus ω b w := ReflTransGen.refl
  ext z; constructor
  · intro hz
    exact lei_local (lei_closedIn_of_agree hS hag') (fun a c ha => (hag' a c ha).symm) hw hz
  · intro hz; exact lei_local hS hag' hw hz

theorem lei_P_false (q : Sym2 V → ℝ) {P : LeiCfg V → Prop} (h : ∀ ω, ¬ P ω) : lei_P q P = 0 := by
  simp [lei_P, lei_ind, h, lei_E]

theorem lei_tauOff_mem (q : Sym2 V → ℝ) {B : Set V} {a c : V} (h : a ∈ B) :
    lei_tauOff q B a c = 0 := lei_P_false q fun _ hc => hc.1 h

theorem lei_E_decomp (q : Sym2 V → ℝ) (C : LeiCfg V → Set V) (Φ : Set V → LeiCfg V → ℝ) :
    lei_E q (fun ω => Φ (C ω) ω) = ∑ S, lei_E q (fun ω => lei_ind (C ω = S) * Φ S ω) := by
  rw [← lei_E_sum]
  refine lei_E_congr q fun ω => ?_
  rw [sum_eq_single (C ω)]
  · simp [lei_ind]
  · intro S _ hS; rw [lei_ind_neg (Ne.symm hS), zero_mul]
  · simp

omit [Fintype V] in
theorem lei_conn_close_loop {ω : LeiCfg V} {a z u : V} (h : lei_conn ω a z) :
    lei_conn (lei_close ω s(u, u)) a z := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail y c _ hs ih =>
    refine ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    rw [lei_close_ne]
    · exact hs.2.2.2
    · intro he
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hs.2.2.1 rfl

/-- **Factorization lemma**: `ℙ(E'(w,u;A) ∩ {(u,v) open and pivotal for w ↔ x}) =
q_{uv} 𝔼[1{E'(w,u;A)} τ^{C̃^{uv}(w)}(v, x)]`. -/
theorem lei_factor (q : Sym2 V → ℝ) (A : Set V) (w x u v : V) :
    lei_P q (fun ω => lei_Ep ω A w u ∧ lei_piv ω w x u v) =
      q s(u, v) * lei_E q (fun ω =>
        lei_ind (lei_Ep ω A w u) * lei_tauOff q (lei_clus ω s(u, v) w) v x) := by
  by_cases huv : u = v
  · subst huv
    rw [lei_P_false q fun ω h => h.2.1 rfl]
    have : ∀ ω : LeiCfg V,
        lei_ind (lei_Ep ω A w u) * lei_tauOff q (lei_clus ω s(u, u) w) u x = 0 := by
      intro ω
      by_cases hE : lei_Ep ω A w u
      · have hc : lei_conn (lei_close ω s(u, u)) w u := lei_conn_close_loop hE.1.1
        rw [lei_tauOff_mem q hc, mul_zero]
      · rw [lei_ind_neg hE, zero_mul]
    rw [lei_E_congr q this, lei_E_zero, mul_zero]
  set b := s(u, v) with hbdef
  set C : LeiCfg V → Set V := fun ω => lei_clus ω b w with hCdef
  set Fm : LeiCfg V → ℝ := fun ω =>
    lei_ind (lei_Ep (lei_close ω b) A w u ∧ u ∈ C ω ∧ v ∉ C ω) with hFm
  set H : Set V → LeiCfg V → ℝ := fun S ω => lei_ind (lei_connOff ω S v x) with hH
  have hwC : ∀ ω, w ∈ C ω := fun ω => ReflTransGen.refl
  -- pointwise form of the event
  have pw1 : ∀ ω, lei_ind (lei_Ep ω A w u ∧ lei_piv ω w x u v) =
      Fm ω * (lei_ind (ω b = true) * H (C ω) ω) := by
    intro ω
    simp only [hFm, hH, ← lei_ind_and]
    refine lei_ind_congr ⟨fun ⟨hE, hp⟩ => ?_, fun ⟨⟨hE', hu, hv⟩, hb, hv', hpath⟩ => ?_⟩
    · have hS := lei_clus_closed ω b w
      have hu : u ∈ C ω := hp.2.2.1
      have hv : v ∉ C ω := lei_piv_v_notMem hp
      exact ⟨⟨lei_twin_Ep hu hv (hwC ω) (lei_twin_bridge hS) hE, hu, hv⟩, hp.2.1, hv,
        lei_rt_mono (lei_close_le ω _) subset_rfl (lei_avoid hS hv hp.2.2.2.1)⟩
    · have hS := lei_clus_closed ω b w
      have ht : lei_twin (C ω) u v (lei_close ω b) ω :=
        lei_twin_symm (lei_twin_bridge hS)
      refine ⟨lei_twin_Ep hu hv (hwC ω) ht hE', fun h => hv (h ▸ hu), hb, hu, ?_, ?_⟩
      · exact lei_rt_mono (fun _ h => h) (Set.empty_subset _) (lei_rt_close_off hu hpath)
      · exact lei_rt_notMem hv' hpath
  -- the indicator `F` can be read off the cluster and does not see `b`
  have pw3 : ∀ ω, Fm ω * lei_tauOff q (C ω) v x =
      lei_ind (lei_Ep ω A w u) * lei_tauOff q (C ω) v x := by
    intro ω
    by_cases hv : v ∈ C ω
    · rw [lei_tauOff_mem q hv, mul_zero, mul_zero]
    by_cases hu : u ∈ C ω
    · congr 1
      have hS := lei_clus_closed ω b w
      refine lei_ind_congr ⟨fun h => ?_, fun h => ⟨?_, hu, hv⟩⟩
      · exact lei_twin_Ep hu hv (hwC ω) (lei_twin_symm (lei_twin_bridge hS)) h.1
      · exact lei_twin_Ep hu hv (hwC ω) (lei_twin_bridge hS) h
    · have hn : ¬ lei_Ep ω A w u := by
        intro hE
        have hcl : lei_closedIn ω (C ω) := by
          intro a c ha hc
          have hne : s(a, c) ≠ b := by
            intro he; rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hu ha
            · exact hv ha
          have := lei_clus_closed ω b w a c ha hc
          rwa [lei_close_ne hne] at this
        exact hu (lei_trap hcl (hwC ω) hE.1.1)
      have hF : Fm ω = 0 := lei_ind_neg fun h => hu h.2.1
      rw [lei_ind_neg hn, hF]
  have hoffS : ∀ (S : Set V) (ω ω' : LeiCfg V), (∀ a c, a ∉ S → c ∉ S → ω s(a, c) = ω' s(a, c)) →
      H S ω = H S ω' := fun S ω ω' h =>
    lei_ind_congr ⟨fun hc => ⟨hc.1, lei_rt_congr h hc.2⟩,
      fun hc => ⟨hc.1, lei_rt_congr (fun a c ha hc => (h a c ha hc).symm) hc.2⟩⟩
  have hmain : lei_E q (fun ω => Fm ω * (lei_ind (ω b = true) * H (C ω) ω)) =
      q b * lei_E q (fun ω => Fm ω * lei_tauOff q (C ω) v x) := by
    rw [lei_E_decomp q C (fun S ω => Fm ω * (lei_ind (ω b = true) * H S ω)),
      lei_E_decomp q C (fun S ω => Fm ω * lei_tauOff q S v x), mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases hu : u ∈ S
    · let T : Set (Sym2 V) := {e | e ≠ b ∧ ∃ a ∈ S, a ∈ e}
      have hf : ∀ ω ω', (∀ e ∈ T, ω e = ω' e) →
          lei_ind (C ω = S) * Fm ω = lei_ind (C ω' = S) * Fm ω' := by
        intro ω ω' hT
        have hag : ∀ a c, a ∈ S → s(a, c) ≠ b → ω s(a, c) = ω' s(a, c) :=
          fun a c ha hne => hT _ ⟨hne, a, ha, Sym2.mem_mk_left a c⟩
        by_cases hC : C ω = S
        · have hC' : C ω' = S := by
            rw [← hC]; exact lei_clus_eq fun a c ha hne => hag a c (hC ▸ ha) hne
          rw [lei_ind_pos hC, lei_ind_pos hC', one_mul, one_mul]
          refine lei_ind_congr ?_
          rw [hC, hC']
          by_cases huv' : u ∈ S ∧ v ∉ S
          · have hcl : lei_closedIn (lei_close (lei_close ω b) b) S := by
              have := lei_closedIn_mono (lei_clus_closed ω b w) (lei_close_le (lei_close ω b) b)
              rwa [show lei_clus ω b w = S from hC] at this
            have ht : lei_twin S u v (lei_close ω b) (lei_close ω' b) :=
              ⟨fun a c ha hne => by rw [lei_close_ne hne, lei_close_ne hne]; exact hag a c ha hne,
                hcl⟩
            have hw : w ∈ S := hC ▸ hwC ω
            exact ⟨fun h => ⟨lei_twin_Ep huv'.1 huv'.2 hw ht h.1, h.2⟩,
              fun h => ⟨lei_twin_Ep huv'.1 huv'.2 hw (lei_twin_symm ht) h.1, h.2⟩⟩
          · exact ⟨fun h => absurd ⟨h.2.1, h.2.2⟩ huv', fun h => absurd ⟨h.2.1, h.2.2⟩ huv'⟩
        · have hC' : C ω' ≠ S := by
            intro hC'; apply hC; rw [← hC']
            exact lei_clus_eq fun a c ha hne => (hag a c (hC' ▸ ha) hne).symm
          rw [lei_ind_neg hC, lei_ind_neg hC', zero_mul, zero_mul]
      have hg : ∀ ω ω', (∀ e ∉ T, ω e = ω' e) →
          lei_ind (ω b = true) * H S ω = lei_ind (ω' b = true) * H S ω' := by
        intro ω ω' hT
        have hb : ω b = ω' b := hT b fun h => h.1 rfl
        rw [hb, hoffS S ω ω' fun a c ha hc => hT _ fun ⟨_, y, hy, hm⟩ => by
          rcases Sym2.mem_iff.1 hm with rfl | rfl
          · exact ha hy
          · exact hc hy]
      have hH1 : ∀ ω ω', (∀ e ∉ ({b} : Set (Sym2 V)), ω e = ω' e) → H S ω = H S ω' := by
        intro ω ω' hT
        refine hoffS S ω ω' fun a c ha hc => hT _ fun he => ?_
        rcases Sym2.eq_iff.1 (show s(a, c) = s(u, v) from he) with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact ha hu
        · exact hc hu
      have e1 := lei_E_indep q T hf hg
      have e2 := lei_E_indep q {b} (f := fun ω => lei_ind (ω b = true))
        (fun ω ω' h => by rw [h b rfl]) hH1
      calc lei_E q (fun ω => lei_ind (C ω = S) * (Fm ω * (lei_ind (ω b = true) * H S ω)))
          = lei_E q (fun ω => (lei_ind (C ω = S) * Fm ω) * (lei_ind (ω b = true) * H S ω)) :=
            lei_E_congr q fun ω => by ring
        _ = lei_E q (fun ω => lei_ind (C ω = S) * Fm ω) *
            lei_E q (fun ω => lei_ind (ω b = true) * H S ω) := e1
        _ = lei_E q (fun ω => lei_ind (C ω = S) * Fm ω) * (q b * lei_tauOff q S v x) := by
            rw [e2, lei_E_bond]; rfl
        _ = q b * lei_E q (fun ω => lei_ind (C ω = S) * (Fm ω * lei_tauOff q S v x)) := by
            rw [show (fun ω => lei_ind (C ω = S) * (Fm ω * lei_tauOff q S v x)) =
              fun ω => (lei_ind (C ω = S) * Fm ω) * lei_tauOff q S v x from
              funext fun ω => by ring, lei_E_mul_const]
            ring
    · have hz : ∀ ω, lei_ind (C ω = S) * Fm ω = 0 := fun ω => by
        by_cases hC : C ω = S
        · have hF : Fm ω = 0 := lei_ind_neg fun h => hu (hC ▸ h.2.1)
          rw [hF, mul_zero]
        · rw [lei_ind_neg hC, zero_mul]
      have h1 : lei_E q (fun ω => lei_ind (C ω = S) * (Fm ω * (lei_ind (ω b = true) * H S ω))) =
          0 := by
        rw [lei_E_congr q (g := fun _ => 0) fun ω => by rw [← mul_assoc, hz, zero_mul]]
        exact lei_E_zero q
      have h2 : lei_E q (fun ω => lei_ind (C ω = S) * (Fm ω * lei_tauOff q S v x)) = 0 := by
        rw [lei_E_congr q (g := fun _ => 0) fun ω => by rw [← mul_assoc, hz, zero_mul]]
        exact lei_E_zero q
      rw [h1, h2, mul_zero]
  calc lei_P q (fun ω => lei_Ep ω A w u ∧ lei_piv ω w x u v)
      = lei_E q (fun ω => Fm ω * (lei_ind (ω b = true) * H (C ω) ω)) := lei_E_congr q pw1
    _ = q b * lei_E q (fun ω => Fm ω * lei_tauOff q (C ω) v x) := hmain
    _ = _ := by rw [lei_E_congr q pw3]

/-- **The one-step expansion**, proved. -/
theorem lei_oneStep (q : Sym2 V → ℝ) : lei_OneStep q := by
  intro A w x
  simp only [lei_P]
  rw [lei_E_congr q fun ω => lei_ind_cut ω A w x, lei_E_add, lei_E_sum]
  congr 1
  simp only [lei_K]
  refine sum_congr rfl fun u _ => ?_
  rw [lei_E_sum]
  refine sum_congr rfl fun v _ => ?_
  exact lei_factor q A w x u v

/-! ### E. The M-step identity from the one-step expansion -/

/-- The coefficient `a_x(u) = ∑_v q_{uv} τ(v, x)`. -/
def lei_a (q : Sym2 V → ℝ) (x u : V) : ℝ := ∑ v, q s(u, v) * lei_tau q v x

omit [Fintype V] [DecidableEq V] in
theorem lei_ind_conn_split (ω : LeiCfg V) (A : Set V) (a c : V) :
    lei_ind (lei_connOff ω A a c) = lei_ind (lei_conn ω a c) - lei_ind (lei_thru ω A a c) := by
  by_cases h1 : lei_connOff ω A a c
  · simp [lei_ind, lei_thru, h1, lei_connOff_conn h1]
  · by_cases h2 : lei_conn ω a c <;> simp [lei_ind, lei_thru, h1, h2]

/-- `τ^A(a, c) = τ(a, c) - ℙ(a ↔ c through A)`. -/
theorem lei_tauOff_eq (q : Sym2 V → ℝ) (A : Set V) (a c : V) :
    lei_tauOff q A a c = lei_tau q a c - lei_G q c 0 A a := by
  simp only [lei_tauOff, lei_tau, lei_G, lei_P, ← lei_E_sub]
  exact lei_E_congr q fun ω => lei_ind_conn_split ω A a c

theorem lei_G_step (q : Sym2 V → ℝ) (hOne : lei_OneStep q) (x : V) (N : ℕ) :
    ∀ A w, lei_G q x N A w =
      lei_F q x N A w + ∑ u, lei_a q x u * lei_F q u N A w - lei_G q x (N + 1) A w := by
  induction N with
  | zero =>
    intro A w
    have h1 := hOne A w x
    have h2 : lei_K q (fun B y => lei_tauOff q B y x) A w =
        lei_K q (fun _ y => lei_tau q y x) A w - lei_K q (lei_G q x 0) A w := by
      rw [← lei_K_sub]
      exact lei_K_congr q (fun B y => lei_tauOff_eq q B y x) A w
    rw [h2, lei_K_const] at h1
    simp only [lei_G, lei_F] at h1 ⊢
    rw [h1]; simp only [lei_a]; ring
  | succ N ih =>
    intro A w
    have hfun : lei_G q x N = fun B y =>
        lei_F q x N B y + ∑ u, lei_a q x u * lei_F q u N B y - lei_G q x (N + 1) B y := by
      funext B y; exact ih B y
    change lei_K q (lei_G q x N) A w = lei_K q (lei_F q x N) A w +
      ∑ u, lei_a q x u * lei_K q (lei_F q u N) A w - lei_K q (lei_G q x (N + 1)) A w
    rw [hfun, lei_K_sub, lei_K_add, lei_K_sum]

omit [Fintype V] [DecidableEq V] in
theorem lei_thru_univ (ω : LeiCfg V) (a c : V) : lei_thru ω Set.univ a c ↔ lei_conn ω a c := by
  simp [lei_thru, lei_connOff]

/-- The telescoped expansion in terms of `F_N` and `G_{M+1}`. -/
theorem lei_tau_telescope (q : Sym2 V → ℝ) (hOne : lei_OneStep q) (o x : V) (M : ℕ) :
    lei_tau q o x = ∑ N ∈ range (M + 1), (-1) ^ N *
        (lei_F q x N Set.univ o + ∑ u, lei_a q x u * lei_F q u N Set.univ o) +
      (-1) ^ (M + 1) * lei_G q x (M + 1) Set.univ o := by
  induction M with
  | zero =>
    have h0 : lei_tau q o x = lei_G q x 0 Set.univ o := by
      simp only [lei_tau, lei_G]
      exact congrArg _ (funext fun ω => by simp [lei_thru_univ])
    rw [h0, lei_G_step q hOne x 0 Set.univ o]
    simp only [zero_add, range_one, sum_singleton, pow_zero, pow_one, one_mul]; ring
  | succ M ih =>
    rw [ih, lei_G_step q hOne x (M + 1) Set.univ o, sum_range_succ _ (M + 1)]; ring

theorem lei_F_eq_Pi (q : Sym2 V → ℝ) (o x : V) (N : ℕ) :
    lei_F q x N Set.univ o = lei_Pi q o x N + if N = 0 then lei_delta o x else 0 := by
  simp [lei_Pi]

theorem lei_sum_F (q : Sym2 V → ℝ) (o x : V) (M : ℕ) :
    ∑ N ∈ range (M + 1), (-1) ^ N * lei_F q x N Set.univ o = lei_delta o x + lei_PiM q o x M := by
  simp only [lei_F_eq_Pi, mul_add, sum_add_distrib, lei_PiM]
  rw [add_comm]; congr 1
  rw [sum_eq_single 0] <;> simp_all

/-- **The M-step lace expansion identity** (finite graph, any bond probabilities `q`), from the
one-step expansion:
`τ(o,x) = δ + Π_M(x) + ∑_{(u,v)} q_{uv} (δ_{o,u} + Π_M(u)) τ(v,x) + (-1)^{M+1} R_M(x)`. -/
theorem lei_identity_of_oneStep (q : Sym2 V → ℝ) (hOne : lei_OneStep q) (o x : V) (M : ℕ) :
    lei_tau q o x = lei_delta o x + lei_PiM q o x M +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + lei_PiM q o u M) * lei_tau q v x +
      (-1) ^ (M + 1) * lei_R q o x M := by
  have h2 : ∑ N ∈ range (M + 1), (-1) ^ N * ∑ u, lei_a q x u * lei_F q u N Set.univ o =
      ∑ u, lei_a q x u * (lei_delta o u + lei_PiM q o u M) := by
    simp_rw [← lei_sum_F, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun N _ => by ring
  have h3 : ∑ u, lei_a q x u * (lei_delta o u + lei_PiM q o u M) =
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + lei_PiM q o u M) * lei_tau q v x := by
    simp only [lei_a, sum_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [lei_tau_telescope q hOne o x M, lei_R, ← h3, ← h2, ← lei_sum_F]
  simp only [mul_add, sum_add_distrib]

/-! ### J. The identity without hypotheses, the remainder bounds, `Π^{(0)}`, graphs -/

/-- **The M-step lace expansion identity** for independent bonds with probabilities `q` on a
finite site set, with no hypothesis:
`τ(o,x) = δ_{o,x} + Π_M(o,x) + ∑_{(u,v)} q_{uv} (δ_{o,u} + Π_M(o,u)) τ(v,x)
  + (-1)^{M+1} R_M(o,x)`. -/
theorem lei_laceExpansionIdentity (q : Sym2 V → ℝ) (o x : V) (M : ℕ) :
    lei_tau q o x = lei_delta o x + lei_PiM q o x M +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + lei_PiM q o u M) * lei_tau q v x +
      (-1) ^ (M + 1) * lei_R q o x M :=
  lei_identity_of_oneStep q (lei_oneStep q) o x M

theorem lei_P_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (P : LeiCfg V → Prop) :
    0 ≤ lei_P q P := lei_E_nonneg hq fun _ => lei_ind_nonneg _

theorem lei_K_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {Φ : Set V → V → ℝ}
    (hΦ : ∀ B y, 0 ≤ Φ B y) (A : Set V) (w : V) : 0 ≤ lei_K q Φ A w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _).1
    (lei_E_nonneg hq fun _ => mul_nonneg (lei_ind_nonneg _) (hΦ _ _))

theorem lei_F_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) (N : ℕ) :
    ∀ A w, 0 ≤ lei_F q x N A w := by
  induction N with
  | zero => intro A w; exact lei_P_nonneg hq _
  | succ N ih => intro A w; exact lei_K_nonneg hq ih A w

theorem lei_G_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) (N : ℕ) :
    ∀ A w, 0 ≤ lei_G q x N A w := by
  induction N with
  | zero => intro A w; exact lei_P_nonneg hq _
  | succ N ih => intro A w; exact lei_K_nonneg hq ih A w

theorem lei_Pi_succ (q : Sym2 V → ℝ) (o x : V) (N : ℕ) :
    lei_Pi q o x (N + 1) = lei_F q x (N + 1) Set.univ o := by simp [lei_Pi]

/-- `Π^{(N)} ≥ 0` for `N ≥ 1`. -/
theorem lei_Pi_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) {N : ℕ}
    (hN : N ≠ 0) : 0 ≤ lei_Pi q o x N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [lei_Pi_succ]; exact lei_F_nonneg hq x _ _ _

/-- `R_M ≥ 0`. -/
theorem lei_R_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) (M : ℕ) :
    0 ≤ lei_R q o x M := lei_G_nonneg hq x (M + 1) _ _

/-- The remainder bound `R_M ≤ Π^{(M+1)}(x) + ∑_{(u,v)} q_{uv} Π^{(M+1)}(u) τ(v,x)`. The
bound `R_M ≤ Π^{(M+1)}` alone is false in general: `R_M` carries `{· ↔ x through C̃}` where
`Π^{(M+1)}` carries the smaller event `E'`. -/
theorem lei_R_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) (M : ℕ) :
    lei_R q o x M ≤
      lei_Pi q o x (M + 1) + ∑ u, ∑ v, q s(u, v) * lei_Pi q o u (M + 1) * lei_tau q v x := by
  have h := lei_G_step q (lei_oneStep q) x (M + 1) Set.univ o
  have hG := lei_G_nonneg hq x (M + 1 + 1) Set.univ o
  have e : ∑ u, lei_a q x u * lei_F q u (M + 1) Set.univ o =
      ∑ u, ∑ v, q s(u, v) * lei_Pi q o u (M + 1) * lei_tau q v x := by
    simp only [lei_a, lei_Pi_succ, sum_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [lei_R, h, lei_Pi_succ, ← e]; linarith

omit [Fintype V] in
theorem lei_Ep_univ_iff (ω : LeiCfg V) (o x : V) : lei_Ep ω Set.univ o x ↔ lei_dbl ω o x := by
  constructor
  · rintro ⟨ht, hno⟩
    exact ⟨(lei_thru_univ ω o x).1 ht, fun u v hp =>
      hno u v hp ((lei_thru_univ ω o u).2 (lei_conn_mono (lei_close_le ω _) hp.2.2.1))⟩
  · rintro ⟨hc, hno⟩
    exact ⟨(lei_thru_univ ω o x).2 hc, fun u v hp => absurd hp (hno u v)⟩

/-- `Π^{(0)}(o, x) = ℙ(o ⇔ x) - δ_{o,x}`. -/
theorem lei_Pi_zero (q : Sym2 V → ℝ) (o x : V) :
    lei_Pi q o x 0 = lei_P q (fun ω => lei_dbl ω o x) - lei_delta o x := by
  simp only [lei_Pi, lei_F, lei_Ep_univ_iff]; simp

open Classical in
/-- Bond probabilities `p` on the edges of a finite simple graph, `0` elsewhere. -/
def lei_graphQ (G : SimpleGraph V) (p : ℝ) : Sym2 V → ℝ := fun e => if e ∈ G.edgeSet then p else 0

open Classical in
/-- The identity on a finite graph with bond density `p`, in the form
`τ = δ + Π_M + p D * (δ + Π_M) * τ + (-1)^{M+1} R_M`, `D` summing over the neighbours. -/
theorem lei_laceExpansionIdentity_graph (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ)
    (o x : V) (M : ℕ) :
    lei_tau (lei_graphQ G p) o x = lei_delta o x + lei_PiM (lei_graphQ G p) o x M +
      p * ∑ u, ∑ v ∈ G.neighborFinset u,
        (lei_delta o u + lei_PiM (lei_graphQ G p) o u M) * lei_tau (lei_graphQ G p) v x +
      (-1) ^ (M + 1) * lei_R (lei_graphQ G p) o x M := by
  rw [lei_laceExpansionIdentity]
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [SimpleGraph.neighborFinset_eq_filter, sum_filter, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v <;> simp [lei_graphQ, h, mul_assoc]

end StatMech.Percolation
