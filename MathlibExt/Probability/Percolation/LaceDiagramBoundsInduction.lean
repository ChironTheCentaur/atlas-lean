/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceDiagramBoundsZero
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The `N`-step diagram bound and convergence of the lace expansion (finite site set)

For bond percolation with independent bonds (bond `e` open with probability `q e ∈ [0, 1]`) on a
finite site set `V`, in the setting of `LaceExpansionIdentity.lean` and
`LaceDiagramBoundsZero.lean`, this file bounds every lace expansion coefficient `Π^{(N)}` by a
diagram, and proves that the expansion converges as soon as a transfer operator contracts.

## The diagram bound

Write `τ = lei_tau q`. Each copy of the bonds in the nested expectation defining `Π^{(N)}`
contributes one piece of the diagram:

* **last copy** (`E'(v, x; A)`, from P37-C's `ldz_Ep_le`):
  `H₀(v, y) = ∑_t τ(v,t) τ(t,y) τ(t,x) τ(y,x)`, with the point `y` in the previous cluster;
* **middle copies** (`{w ↔ u through A} ∩ {w ↔ y}`, proved here as `ldi_thru_conn_do`): the
  kernel `ldi_mid q w u y' y = ∑_m [τ(w,m) τ(m,y') τ(y',u) τ(m,y) + τ(w,y') τ(y',m) τ(m,u) τ(m,y)]`,
  with `y'` in the previous cluster and `y` the point where the next copy lands;
* **first copy** (`o ⇔ u` and `o ↔ y`, from P37-C's `ldz_dbl_conn_le`):
  `∑_z τ(o,u) τ(o,z) τ(z,u) τ(z,y)`.

The middle pieces compose through the **transfer operator**
`(T h)(w, y') = ∑_{(u,v)} q_{uv} ∑_y h(v, y) ldi_mid q w u y' y` (`ldi_T`), a positive linear map
on kernels `V → V → ℝ`. With `H_N = T^N H₀` (`ldi_H`):

* `ldi_F_le`: `F_N(B, w) ≤ ∑_{y ∈ B} H_N(w, y)` for every set `B` (induction on `N`);
* `ldi_Pi_le`: `Π^{(N+1)}(o, x) ≤ ldi_top q H_N o`, the first-copy piece applied to `H_N`.
  At `N = 0` this is P37-C's `N = 1` diagram (`ldz_diag1`) up to the order of summation.

## Contraction and convergence

* `ldi_Contraction q β` (a named `Prop`, the input left open here): there is a kernel `φ > 0`
  with `T φ ≤ β φ`. In finite volume this holds for every `β` above the spectral radius of `T`
  (take `φ = ∑_k β^{-k} T^k 1`); it holds with `β = 0` at `q = 0` (`ldi_contraction_zero`).
* `ldi_Pi_geom`: under `ldi_Contraction q β`, `0 ≤ β`, there is `C` with
  `Π^{(N+1)}(o, x) ≤ C β^N` for all `N, o, x`.
* `ldi_converge`: if `0 ≤ Π^{(N+1)}(o, x) ≤ C ρ^N` with `ρ < 1`, then `R_M(o, x) → 0`
  (through P37-B's corrected remainder bound
  `0 ≤ R_M ≤ Π^{(M+1)}(o,x) + ∑ q_{uv} Π^{(M+1)}(o,u) τ(v,x)`), the series
  `∑_N (-1)^N Π^{(N)}(o, x)` converges absolutely, and the limit identity
  `τ(o,x) = δ_{o,x} + Π(o,x) + ∑_{(u,v)} q_{uv} (δ_{o,u} + Π(o,u)) τ(v,x)` holds with
  `Π = ∑_N (-1)^N Π^{(N)}` (`ldi_Pi_inf`).
* `ldi_laceExpansion_converges`: the two combined, from `ldi_Contraction q β` with `β < 1`.

## Notes

* Everything is on a finite site set; the box `Λ_n ⊂ ℤ^d` is the case `V = Λ_n`. The limit
  `n → ∞`, and the estimate of the contraction constant `β` by the open triangle `T_p` and
  `2dp` in `ℤ^d`, are not done here.
* The planner's form `∑_x Π^{(N)}(x) ≤ C₁ (C₂ T_p)^N` is a statement about translation-invariant
  `ℤ^d` quantities; on a finite site set its counterpart is the geometric bound `ldi_Pi_geom`.
* Middle copies are bounded through `E'(w, u; A) ⊆ {w ↔ u through A}` (Hara–Slade); the loops of
  the diagram close through the previous cluster (`y' ∈ A`) and the next copy (`y`).

## References

* T. Hara and G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990), 333–391.
* G. Slade, *The lace expansion and its applications*, Lecture Notes in Math. 1879, Springer,
  2006, Ch. 4.
-/

@[expose] public section

noncomputable section

open Finset Relation Filter Topology

namespace StatMech.Percolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A. Splitting a path at two of its vertices -/

omit [Fintype V] [DecidableEq V] in
/-- A walk with no repeated bond, split at two of its vertices `a, b` in the order in which
they are visited. -/
theorem ldi_split3 {G : SimpleGraph V} {w u : V} (P : G.Walk w u) {a b : V}
    (ha : a ∈ P.support) (hb : b ∈ P.support) :
    ∃ m₁ m₂, ((m₁ = a ∧ m₂ = b) ∨ (m₁ = b ∧ m₂ = a)) ∧
      ∃ (T₁ : G.Walk w m₁) (T₂ : G.Walk m₁ m₂) (T₃ : G.Walk m₂ u),
        T₁.edges ++ (T₂.edges ++ T₃.edges) = P.edges := by
  classical
  set T := P.takeUntil a ha
  set D := P.dropUntil a ha
  have hsp : T.edges ++ D.edges = P.edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hb' : b ∈ (T.append D).support := by rw [SimpleGraph.Walk.take_spec]; exact hb
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hb' with hbT | hbD
  · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, T.takeUntil b hbT, T.dropUntil b hbT, D, ?_⟩
    rw [← List.append_assoc, ← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec, hsp]
  · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, T, D.takeUntil b hbD, D.dropUntil b hbD, ?_⟩
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec, hsp]

/-- The four-fold disjoint occurrence `{a ↔ b} □ {b ↔ c} □ {c ↔ d} □ {e ↔ f}`. -/
def ldi_ev4 (a b c d e f : V) : Set (LeiCfg V) :=
  disjointOccurrence (ldz_ev a b)
    (disjointOccurrence (ldz_ev b c) (disjointOccurrence (ldz_ev c d) (ldz_ev e f)))

omit [Fintype V] [DecidableEq V] in
/-- Three consecutive pieces of a bond-simple walk and a fourth walk off it realize the
four-fold disjoint occurrence. -/
theorem ldi_mem_ev4 {ω : LeiCfg V} {a b c d e f : V} (W₁ : (ldz_G ω).Walk a b)
    (W₂ : (ldz_G ω).Walk b c) (W₃ : (ldz_G ω).Walk c d) (W₄ : (ldz_G ω).Walk e f)
    (hnd : (W₁.edges ++ (W₂.edges ++ W₃.edges)).Nodup)
    (h4 : W₄.edges.Disjoint (W₁.edges ++ (W₂.edges ++ W₃.edges))) :
    ω ∈ ldi_ev4 a b c d e f := by
  have d1 := List.disjoint_of_nodup_append hnd
  have d23 := List.disjoint_of_nodup_append (List.nodup_append'.1 hnd).2.1
  have d12 : W₁.edges.Disjoint W₂.edges :=
    ldz_ldisj_mono d1 (List.Subset.refl _) (List.subset_append_left _ _)
  have d13 : W₁.edges.Disjoint W₃.edges :=
    ldz_ldisj_mono d1 (List.Subset.refl _) (List.subset_append_right _ _)
  have d41 : W₄.edges.Disjoint W₁.edges :=
    ldz_ldisj_mono h4 (List.Subset.refl _) (List.subset_append_left _ _)
  have d42 : W₄.edges.Disjoint W₂.edges := ldz_ldisj_mono h4 (List.Subset.refl _)
    (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_right _ _))
  have d43 : W₄.edges.Disjoint W₃.edges := ldz_ldisj_mono h4 (List.Subset.refl _)
    (List.Subset.trans (List.subset_append_right _ _) (List.subset_append_right _ _))
  have h34 := ldz_occurs_do (ldz_occurs_walk W₃) (ldz_occurs_walk W₄) (ldz_sdisj d43.symm)
  have h234 := ldz_occurs_do (ldz_occurs_walk W₂) h34
    (Set.disjoint_union_right.2 ⟨ldz_sdisj d23, ldz_sdisj d42.symm⟩)
  exact ⟨_, _, Set.disjoint_union_right.2 ⟨ldz_sdisj d12,
    Set.disjoint_union_right.2 ⟨ldz_sdisj d13, ldz_sdisj d41.symm⟩⟩, ldz_occurs_walk W₁, h234⟩

/-! ### B. The middle-copy diagram event -/

omit [Fintype V] [DecidableEq V] in
/-- **The middle-copy diagram event.** If `w ↔ u` through `A` and `w ↔ y`, then for some
`y' ∈ A` and `m`, either `{w ↔ m} □ {m ↔ y'} □ {y' ↔ u} □ {m ↔ y}` or
`{w ↔ y'} □ {y' ↔ m} □ {m ↔ u} □ {m ↔ y}`. Here `y'` is a point of `A` on a self-avoiding open
path `w → u`, and `m` is where a path from `y` first meets that path. Pure graph theory. -/
theorem ldi_thru_conn_do {ω : LeiCfg V} {A : Set V} {w u y : V} (ht : lei_thru ω A w u)
    (hy : lei_conn ω w y) :
    ∃ y' ∈ A, ∃ m, ω ∈ ldi_ev4 w m y' u m y ∨ ω ∈ ldi_ev4 w y' m u m y := by
  classical
  obtain ⟨W⟩ := (ldz_conn_iff ω w u).1 ht.1
  set P := (W.toPath : (ldz_G ω).Walk w u)
  have hPnd : P.edges.Nodup := W.toPath.2.isTrail.edges_nodup
  obtain ⟨y', hy'P, hy'A⟩ : ∃ y' ∈ P.support, y' ∈ A := by
    by_contra hne
    exact ht.2 (ldz_connOff_of_walk P fun z hz hzA => hne ⟨z, hz, hzA⟩)
  obtain ⟨R⟩ := (ldz_conn_iff ω w y).1 hy
  obtain ⟨m, hm, Q, -, hQ⟩ := ldz_first_hit (S := {a | a ∈ P.support}) R.reverse
    P.start_mem_support
  have hQP : Q.edges.Disjoint P.edges := fun e he1 he2 => by
    obtain ⟨a, ha, hna⟩ := hQ e he1
    exact hna (ldz_mem_support_of_edge P he2 ha)
  have hQr : Q.reverse.edges.Disjoint P.edges := by
    rw [SimpleGraph.Walk.edges_reverse]; exact fun _ a b => hQP (List.mem_reverse.1 a) b
  obtain ⟨m₁, m₂, hm12, T₁, T₂, T₃, hT⟩ := ldi_split3 P hm hy'P
  refine ⟨y', hy'A, m, ?_⟩
  rcases hm12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (ldi_mem_ev4 T₁ T₂ T₃ Q.reverse (hT ▸ hPnd) (hT ▸ hQr))
  · exact Or.inr (ldi_mem_ev4 T₁ T₂ T₃ Q.reverse (hT ▸ hPnd) (hT ▸ hQr))

/-- The middle-copy kernel
`ldi_mid q w u y' y = ∑_m [τ(w,m) τ(m,y') τ(y',u) τ(m,y) + τ(w,y') τ(y',m) τ(m,u) τ(m,y)]`. -/
def ldi_mid (q : Sym2 V → ℝ) (w u y' y : V) : ℝ :=
  ∑ m, (lei_tau q w m * lei_tau q m y' * lei_tau q y' u * lei_tau q m y +
    lei_tau q w y' * lei_tau q y' m * lei_tau q m u * lei_tau q m y)

theorem ldi_mid_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w u y' y : V) :
    0 ≤ ldi_mid q w u y' y := by
  have h := ldz_tau_nonneg hq
  exact sum_nonneg fun m _ => add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _))
    (mul_nonneg (mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _))

theorem ldi_ind_or_le (P Q : Prop) : lei_ind (P ∨ Q) ≤ lei_ind P + lei_ind Q := by
  by_cases hP : P
  · rw [lei_ind_pos (Or.inl hP), lei_ind_pos hP]; linarith [lei_ind_nonneg Q]
  · by_cases hQ : Q
    · rw [lei_ind_pos (Or.inr hQ), lei_ind_pos hQ]; linarith [lei_ind_nonneg P]
    · rw [lei_ind_neg (by tauto), lei_ind_neg hP, lei_ind_neg hQ]; simp

theorem ldi_P_or_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (P Q : LeiCfg V → Prop) :
    lei_P q (fun ω => P ω ∨ Q ω) ≤ lei_P q P + lei_P q Q := by
  unfold lei_P
  rw [← lei_E_add]
  exact lei_E_le hq fun ω => ldi_ind_or_le _ _

theorem ldi_P_ev4_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (a b c d e f : V) :
    lei_P q (· ∈ ldi_ev4 a b c d e f) ≤
      lei_tau q a b * lei_tau q b c * lei_tau q c d * lei_tau q e f :=
  ldz_bk4 hq (ldz_ev_inc _ _) (ldz_ev_inc _ _) (ldz_ev_inc _ _) (ldz_ev_inc _ _)

/-- **The middle-copy BK bound**:
`ℙ(w ↔ u through A, w ↔ y) ≤ ∑_{y' ∈ A} ldi_mid q w u y' y`. -/
theorem ldi_thru_conn_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (A : Set V)
    (w u y : V) :
    lei_P q (fun ω => lei_thru ω A w u ∧ lei_conn ω w y) ≤
      ∑ y', lei_ind (y' ∈ A) * ldi_mid q w u y' y := by
  calc lei_P q (fun ω => lei_thru ω A w u ∧ lei_conn ω w y)
      ≤ lei_P q (fun ω => ∃ p : V × V, p.1 ∈ A ∧
          (ω ∈ ldi_ev4 w p.2 p.1 u p.2 y ∨ ω ∈ ldi_ev4 w p.1 p.2 u p.2 y)) :=
        ldz_P_mono hq fun ω h => by
          obtain ⟨y', hy', m, hm⟩ := ldi_thru_conn_do h.1 h.2
          exact ⟨(y', m), hy', hm⟩
    _ ≤ ∑ p : V × V, lei_P q (fun ω => p.1 ∈ A ∧
          (ω ∈ ldi_ev4 w p.2 p.1 u p.2 y ∨ ω ∈ ldi_ev4 w p.1 p.2 u p.2 y)) :=
        ldz_P_exists_le hq _
    _ ≤ ∑ p : V × V, lei_ind (p.1 ∈ A) *
          (lei_tau q w p.2 * lei_tau q p.2 p.1 * lei_tau q p.1 u * lei_tau q p.2 y +
            lei_tau q w p.1 * lei_tau q p.1 p.2 * lei_tau q p.2 u * lei_tau q p.2 y) := by
        refine sum_le_sum fun p _ => ?_
        by_cases hp : p.1 ∈ A
        · rw [lei_ind_pos hp, one_mul, ldz_P_congr q fun ω => and_iff_right_of_imp (fun _ => hp)]
          exact (ldi_P_or_le hq _ _).trans
            (add_le_add (ldi_P_ev4_le hq _ _ _ _ _ _) (ldi_P_ev4_le hq _ _ _ _ _ _))
        · rw [lei_ind_neg hp, zero_mul, ldz_P_congr q fun ω => iff_false_intro fun h => hp h.1]
          exact le_of_eq (lei_P_false q fun _ h => h)
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun y' _ => ?_
        rw [ldi_mid, mul_sum]

/-! ### C. One expansion step against a kernel -/

/-- **One expansion step.** If `Φ(B, v) ≤ ∑_{y ∈ B} h(v, y)` with `h ≥ 0`, then
`(KΦ)(A, w) ≤ ∑_{(u,v)} q_{uv} ∑_y h(v, y) ℙ(E'(w, u; A), w ↔ y)`. -/
theorem ldi_K_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {Φ : Set V → V → ℝ}
    {h : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y)
    (hΦ : ∀ B v, Φ B v ≤ ∑ y, lei_ind (y ∈ B) * h v y) (A : Set V) (w : V) :
    lei_K q Φ A w ≤ ∑ u, ∑ v, q s(u, v) *
      ∑ y, h v y * lei_P q (fun ω => lei_Ep ω A w u ∧ lei_conn ω w y) := by
  unfold lei_K
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hq _).1
  calc lei_E q (fun ω => lei_ind (lei_Ep ω A w u) * Φ (lei_clus ω s(u, v) w) v)
      ≤ lei_E q (fun ω => ∑ y, h v y * lei_ind (lei_Ep ω A w u ∧ lei_conn ω w y)) := by
        refine lei_E_le hq fun ω => ?_
        calc lei_ind (lei_Ep ω A w u) * Φ (lei_clus ω s(u, v) w) v
            ≤ lei_ind (lei_Ep ω A w u) * ∑ y, lei_ind (y ∈ lei_clus ω s(u, v) w) * h v y :=
              mul_le_mul_of_nonneg_left (hΦ _ v) (lei_ind_nonneg _)
          _ ≤ _ := by
              rw [mul_sum]
              refine sum_le_sum fun y _ => ?_
              rw [lei_ind_and, mul_comm (h v y), ← mul_assoc]
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ (lei_ind_nonneg _)) (hh v y)
              by_cases hy : y ∈ lei_clus ω s(u, v) w
              · rw [lei_ind_pos hy, lei_ind_pos (lei_conn_mono (lei_close_le ω _) hy)]
              · rw [lei_ind_neg hy]; exact lei_ind_nonneg _
    _ = _ := by
        rw [lei_E_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [lei_P, mul_comm, ← lei_E_mul_const]
        exact lei_E_congr q fun ω => mul_comm _ _

/-! ### D. The transfer operator and the `N`-step diagram bound -/

/-- The **transfer operator** on kernels:
`(T h)(w, y') = ∑_{(u,v)} q_{uv} ∑_y h(v, y) ldi_mid q w u y' y`. -/
def ldi_T (q : Sym2 V → ℝ) (h : V → V → ℝ) (w y' : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * ldi_mid q w u y' y

/-- The last-copy kernel `H₀(v, y) = ∑_t τ(v,t) τ(t,y) τ(t,x) τ(y,x)`. -/
def ldi_H0 (q : Sym2 V → ℝ) (x v y : V) : ℝ :=
  ∑ t, lei_tau q v t * lei_tau q t y * lei_tau q t x * lei_tau q y x

/-- `H_N = T^N H₀`. -/
def ldi_H (q : Sym2 V → ℝ) (x : V) : ℕ → V → V → ℝ
  | 0 => ldi_H0 q x
  | N + 1 => ldi_T q (ldi_H q x N)

/-- The first-copy piece applied to a kernel:
`top h o = ∑_{(u,v)} q_{uv} ∑_y h(v, y) ∑_z τ(o,u) τ(o,z) τ(z,u) τ(z,y)`. -/
def ldi_top (q : Sym2 V → ℝ) (h : V → V → ℝ) (o : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ y, h v y *
    ∑ z, lei_tau q o u * lei_tau q o z * lei_tau q z u * lei_tau q z y

theorem ldi_H0_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x v y : V) :
    0 ≤ ldi_H0 q x v y := by
  have h := ldz_tau_nonneg hq
  exact sum_nonneg fun t _ => mul_nonneg (mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)) (h _ _)

theorem ldi_T_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {h : V → V → ℝ}
    (hh : ∀ v y, 0 ≤ h v y) (w y' : V) : 0 ≤ ldi_T q h w y' :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _).1
    (sum_nonneg fun _ _ => mul_nonneg (hh _ _) (ldi_mid_nonneg hq _ _ _ _))

theorem ldi_H_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) :
    ∀ N v y, 0 ≤ ldi_H q x N v y
  | 0, v, y => ldi_H0_nonneg hq x v y
  | N + 1, v, y => ldi_T_nonneg hq (ldi_H_nonneg hq x N) v y

/-- The last copy: `F₀(B, w) = ℙ(E'(w, x; B)) ≤ ∑_{y ∈ B} H₀(w, y)`. -/
theorem ldi_F0_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) (B : Set V) (w : V) :
    lei_F q x 0 B w ≤ ∑ y, lei_ind (y ∈ B) * ldi_H0 q x w y := by
  refine (ldz_Ep_le hq ldz_epDiagram B w x).trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [ldi_H0, mul_sum]

/-- The middle copies: one step of `T`. -/
theorem ldi_K_le_T {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {Φ : Set V → V → ℝ}
    {h : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y)
    (hΦ : ∀ B v, Φ B v ≤ ∑ y, lei_ind (y ∈ B) * h v y) (A : Set V) (w : V) :
    lei_K q Φ A w ≤ ∑ y', lei_ind (y' ∈ A) * ldi_T q h w y' := by
  refine (ldi_K_le hq hh hΦ A w).trans ?_
  calc ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * lei_P q (fun ω => lei_Ep ω A w u ∧ lei_conn ω w y)
      ≤ ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * ∑ y', lei_ind (y' ∈ A) * ldi_mid q w u y' y := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hq _).1
        refine mul_le_mul_of_nonneg_left ?_ (hh v y)
        exact (ldz_P_mono hq fun ω h => ⟨h.1.1, h.2⟩).trans (ldi_thru_conn_le hq A w u y)
    _ = _ := by
        simp only [ldi_T, mul_sum]
        conv_lhs => enter [2, u, 2, v]; rw [sum_comm]
        conv_lhs => enter [2, u]; rw [sum_comm]
        rw [sum_comm]
        exact sum_congr rfl fun y' _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
          sum_congr rfl fun y _ => by ring

/-- **The `N`-step diagram bound**: `F_N(B, w) ≤ ∑_{y ∈ B} H_N(w, y)` for every `N`, `B`, `w`. -/
theorem ldi_F_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) :
    ∀ N B w, lei_F q x N B w ≤ ∑ y, lei_ind (y ∈ B) * ldi_H q x N w y
  | 0, B, w => ldi_F0_le hq x B w
  | N + 1, B, w => ldi_K_le_T hq (ldi_H_nonneg hq x N) (ldi_F_le hq x N) B w

/-- **The diagram bound for `Π^{(N+1)}`**: `Π^{(N+1)}(o, x) ≤ ldi_top q H_N o`. -/
theorem ldi_Pi_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) (N : ℕ) :
    lei_Pi q o x (N + 1) ≤ ldi_top q (ldi_H q x N) o := by
  rw [lei_Pi_succ]
  refine (ldi_K_le hq (ldi_H_nonneg hq x N) (ldi_F_le hq x N) Set.univ o).trans ?_
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hq _).1
  refine mul_le_mul_of_nonneg_left ?_ (ldi_H_nonneg hq x N v y)
  calc lei_P q (fun ω => lei_Ep ω Set.univ o u ∧ lei_conn ω o y)
      = lei_P q (fun ω => lei_dbl ω o u ∧ lei_conn ω o y) :=
        ldz_P_congr q fun ω => by rw [lei_Ep_univ_iff]
    _ ≤ _ := ldz_dbl_conn_le hq ldz_menger2 o u y

/-! ### E. Contraction -/

theorem ldi_T_mono {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {h g : V → V → ℝ}
    (hle : ∀ v y, h v y ≤ g v y) (w y' : V) : ldi_T q h w y' ≤ ldi_T q g w y' :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hle _ _) (ldi_mid_nonneg hq _ _ _ _))
    (hq _).1

theorem ldi_T_smul (q : Sym2 V → ℝ) (c : ℝ) (h : V → V → ℝ) (w y' : V) :
    ldi_T q (fun v y => c * h v y) w y' = c * ldi_T q h w y' := by
  simp only [ldi_T, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ldi_top_mono {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {h g : V → V → ℝ}
    (hle : ∀ v y, h v y ≤ g v y) (o : V) : ldi_top q h o ≤ ldi_top q g o := by
  have ht := ldz_tau_nonneg hq
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hle _ _) ?_) (hq _).1
  exact sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (ht _ _) (ht _ _)) (ht _ _)) (ht _ _)

theorem ldi_top_smul (q : Sym2 V → ℝ) (c : ℝ) (h : V → V → ℝ) (o : V) :
    ldi_top q (fun v y => c * h v y) o = c * ldi_top q h o := by
  simp only [ldi_top, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring_nf

/-- **The contraction input** (named, not proved here): a strictly positive kernel `φ` with
`T φ ≤ β φ`. On a finite site set this holds for every `β` above the spectral radius of the
transfer operator `T`. -/
def ldi_Contraction (q : Sym2 V → ℝ) (β : ℝ) : Prop :=
  ∃ φ : V → V → ℝ, (∀ v y, 0 < φ v y) ∧ ∀ w y', ldi_T q φ w y' ≤ β * φ w y'

/-- Iterating the contraction: `H₀ ≤ c φ`, `T φ ≤ β φ` give `H_N ≤ c β^N φ`. -/
theorem ldi_H_le_geom {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {x : V}
    {φ : V → V → ℝ} {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hT : ∀ w y', ldi_T q φ w y' ≤ β * φ w y') (h0 : ∀ v y, ldi_H0 q x v y ≤ c * φ v y) :
    ∀ N v y, ldi_H q x N v y ≤ c * β ^ N * φ v y
  | 0, v, y => by
      change ldi_H0 q x v y ≤ c * β ^ 0 * φ v y
      simpa using h0 v y
  | N + 1, v, y => by
      have hN := ldi_H_le_geom hq hβ hc hT h0 N
      calc ldi_H q x (N + 1) v y = ldi_T q (ldi_H q x N) v y := rfl
        _ ≤ ldi_T q (fun a b => c * β ^ N * φ a b) v y := ldi_T_mono hq hN v y
        _ = c * β ^ N * ldi_T q φ v y := ldi_T_smul q _ φ v y
        _ ≤ c * β ^ N * (β * φ v y) :=
            mul_le_mul_of_nonneg_left (hT v y) (mul_nonneg hc (pow_nonneg hβ N))
        _ = c * β ^ (N + 1) * φ v y := by ring

/-- **Geometric decay of `Π^{(N)}`** from the contraction: there is `C` with
`0 ≤ Π^{(N+1)}(o, x) ≤ C β^N` for all `N, o, x`. -/
theorem ldi_Pi_geom {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hC : ldi_Contraction q β) :
    ∃ C, ∀ N o x, 0 ≤ lei_Pi q o x (N + 1) ∧ lei_Pi q o x (N + 1) ≤ C * β ^ N := by
  obtain ⟨φ, hφ, hT⟩ := hC
  set c : ℝ := ∑ x, ∑ v, ∑ y, ldi_H0 q x v y / φ v y with hcdef
  have hc0 : 0 ≤ c := sum_nonneg fun x _ => sum_nonneg fun v _ => sum_nonneg fun y _ =>
    div_nonneg (ldi_H0_nonneg hq x v y) (hφ v y).le
  have h0 : ∀ x v y, ldi_H0 q x v y ≤ c * φ v y := by
    intro x v y
    have hle : ldi_H0 q x v y / φ v y ≤ c := by
      have hnn : ∀ x' v' y', 0 ≤ ldi_H0 q x' v' y' / φ v' y' := fun x' v' y' =>
        div_nonneg (ldi_H0_nonneg hq x' v' y') (hφ v' y').le
      calc ldi_H0 q x v y / φ v y ≤ ∑ y', ldi_H0 q x v y' / φ v y' :=
            single_le_sum (fun y' _ => hnn x v y') (mem_univ y)
        _ ≤ ∑ v', ∑ y', ldi_H0 q x v' y' / φ v' y' :=
            single_le_sum (f := fun v' => ∑ y', ldi_H0 q x v' y' / φ v' y')
              (fun v' _ => sum_nonneg fun y' _ => hnn x v' y') (mem_univ v)
        _ ≤ c := single_le_sum (f := fun x' => ∑ v', ∑ y', ldi_H0 q x' v' y' / φ v' y')
              (fun x' _ => sum_nonneg fun v' _ => sum_nonneg fun y' _ => hnn x' v' y')
              (mem_univ x)
    calc ldi_H0 q x v y = ldi_H0 q x v y / φ v y * φ v y := by
          rw [div_mul_cancel₀ _ (hφ v y).ne']
      _ ≤ c * φ v y := mul_le_mul_of_nonneg_right hle (hφ v y).le
  set C : ℝ := c * ∑ o, ldi_top q φ o
  have htop0 : ∀ o, 0 ≤ ldi_top q φ o := fun o => by
    have := ldi_top_mono hq (h := fun _ _ => (0 : ℝ)) (g := φ) (fun v y => (hφ v y).le) o
    simpa [ldi_top] using this
  refine ⟨C, fun N o x => ⟨lei_Pi_nonneg hq o x N.succ_ne_zero, ?_⟩⟩
  calc lei_Pi q o x (N + 1) ≤ ldi_top q (ldi_H q x N) o := ldi_Pi_le hq o x N
    _ ≤ ldi_top q (fun v y => c * β ^ N * φ v y) o :=
        ldi_top_mono hq (ldi_H_le_geom hq hβ hc0 hT (h0 x) N) o
    _ = c * β ^ N * ldi_top q φ o := ldi_top_smul q _ φ o
    _ ≤ c * β ^ N * ∑ o', ldi_top q φ o' :=
        mul_le_mul_of_nonneg_left (single_le_sum (fun o' _ => htop0 o') (mem_univ o))
          (mul_nonneg hc0 (pow_nonneg hβ N))
    _ = C * β ^ N := by ring

/-- At `q = 0` the contraction holds with `β = 0` (`T = 0`): the named input is not vacuous. -/
theorem ldi_contraction_zero : ldi_Contraction (V := V) (fun _ => 0) 0 :=
  ⟨fun _ _ => 1, fun _ _ => one_pos, fun w y' => by simp [ldi_T]⟩

/-! ### F. Convergence of the expansion -/

/-- The full lace expansion coefficient `Π(o, x) = ∑_N (-1)^N Π^{(N)}(o, x)`. -/
def ldi_Pi_inf (q : Sym2 V → ℝ) (o x : V) : ℝ := ∑' N, (-1) ^ N * lei_Pi q o x N

/-- **Convergence of the lace expansion** from a geometric bound on `Π^{(N)}`. If
`0 ≤ Π^{(N+1)}(o, x) ≤ C ρ^N` with `0 ≤ ρ < 1`, then for all `o, x`:
`R_M(o, x) → 0`; `∑_N |Π^{(N)}(o, x)|` converges; and
`τ(o,x) = δ_{o,x} + Π(o,x) + ∑_{(u,v)} q_{uv} (δ_{o,u} + Π(o,u)) τ(v,x)`. -/
theorem ldi_converge {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {C ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hb : ∀ N o x, 0 ≤ lei_Pi q o x (N + 1) ∧ lei_Pi q o x (N + 1) ≤ C * ρ ^ N) :
    (∀ o x, Tendsto (fun M => lei_R q o x M) atTop (𝓝 0)) ∧
    (∀ o x, Summable fun N => |lei_Pi q o x N|) ∧
    (∀ o x, lei_tau q o x = lei_delta o x + ldi_Pi_inf q o x +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + ldi_Pi_inf q o u) * lei_tau q v x) := by
  have hgeo : Tendsto (fun M : ℕ => C * ρ ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  have hPi0 : ∀ o x, Tendsto (fun M => lei_Pi q o x (M + 1)) atTop (𝓝 0) := fun o x =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
      (fun M => (hb M o x).1) (fun M => (hb M o x).2)
  have hsum : ∀ o x, Summable fun N => |lei_Pi q o x N| := by
    intro o x
    refine (summable_nat_add_iff 1).1 ?_
    refine Summable.of_nonneg_of_le (fun N => abs_nonneg _) (fun N => ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C)
    rw [abs_of_nonneg (hb N o x).1]; exact (hb N o x).2
  have hR : ∀ o x, Tendsto (fun M => lei_R q o x M) atTop (𝓝 0) := by
    intro o x
    have hup : Tendsto (fun M => lei_Pi q o x (M + 1) +
        ∑ u, ∑ v, q s(u, v) * lei_Pi q o u (M + 1) * lei_tau q v x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M => ∑ u, ∑ v, q s(u, v) * lei_Pi q o u (M + 1) * lei_tau q v x)
          atTop (𝓝 (∑ u : V, ∑ v : V, q s(u, v) * 0 * lei_tau q v x)) :=
        tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
          (((hPi0 o u).const_mul (q s(u, v))).mul_const (lei_tau q v x))
      simpa using (hPi0 o x).add h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun M => lei_R_nonneg hq o x M) (fun M => lei_R_le hq o x M)
  have hPiM : ∀ o x, Tendsto (fun M => lei_PiM q o x M) atTop (𝓝 (ldi_Pi_inf q o x)) := by
    intro o x
    have hs : Summable fun N => (-1 : ℝ) ^ N * lei_Pi q o x N :=
      Summable.of_norm (by simpa [norm_mul, norm_pow] using hsum o x)
    exact (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine ⟨hR, hsum, fun o x => ?_⟩
  have hrem : Tendsto (fun M : ℕ => (-1 : ℝ) ^ (M + 1) * lei_R q o x M) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun M => ‖lei_R q o x M‖)
      (fun M => by simp [norm_mul, norm_pow]) ?_
    simpa using (hR o x).norm
  have hlim : Tendsto (fun M => lei_delta o x + lei_PiM q o x M +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + lei_PiM q o u M) * lei_tau q v x +
      (-1) ^ (M + 1) * lei_R q o x M) atTop
      (𝓝 (lei_delta o x + ldi_Pi_inf q o x +
        ∑ u, ∑ v, q s(u, v) * (lei_delta o u + ldi_Pi_inf q o u) * lei_tau q v x + 0)) := by
    refine (((hPiM o x).const_add _).add (tendsto_finsetSum _ fun u _ =>
      tendsto_finsetSum _ fun v _ => ?_)).add hrem
    exact (((hPiM o u).const_add _).const_mul _).mul_const _
  have hconst : Tendsto (fun M => lei_delta o x + lei_PiM q o x M +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + lei_PiM q o u M) * lei_tau q v x +
      (-1) ^ (M + 1) * lei_R q o x M) atTop (𝓝 (lei_tau q o x)) := by
    simp_rw [← lei_laceExpansionIdentity]; exact tendsto_const_nhds
  simpa using tendsto_nhds_unique hconst hlim

/-- **The lace expansion converges under the contraction input.** If `ldi_Contraction q β` with
`0 ≤ β < 1`, then `R_M → 0`, `∑_N (-1)^N Π^{(N)}` converges absolutely, the limit identity
holds, and `Π^{(N+1)}` decays like `β^N`. -/
theorem ldi_laceExpansion_converges {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : ldi_Contraction q β) :
    (∃ C, ∀ N o x, 0 ≤ lei_Pi q o x (N + 1) ∧ lei_Pi q o x (N + 1) ≤ C * β ^ N) ∧
    (∀ o x, Tendsto (fun M => lei_R q o x M) atTop (𝓝 0)) ∧
    (∀ o x, Summable fun N => |lei_Pi q o x N|) ∧
    (∀ o x, lei_tau q o x = lei_delta o x + ldi_Pi_inf q o x +
      ∑ u, ∑ v, q s(u, v) * (lei_delta o u + ldi_Pi_inf q o u) * lei_tau q v x) := by
  obtain ⟨C, hb⟩ := ldi_Pi_geom hq hβ0 hC
  exact ⟨⟨C, hb⟩, ldi_converge hq hβ0 hβ1 hb⟩

end StatMech.Percolation
