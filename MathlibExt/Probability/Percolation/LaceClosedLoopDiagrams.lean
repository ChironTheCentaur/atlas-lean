/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceDiagramBoundsInduction

/-!
# The closed-loop middle-copy bound of the lace expansion (finite site set)

`LaceDiagramBoundsInduction.lean` (P37-D) bounds a middle copy of the lace expansion through
`E'(w, u; A) ⊆ {w ↔ u through A}`. That inclusion forgets the structure of `E'` after the last
pivotal bond, and its kernel `ldi_mid` has a term `τ(w,y') τ(y',m) τ(m,u) τ(m,y)` whose line
`τ(y',m)` is a bridge of the composed diagram: `LaceDiagramSumsNMu.lean` (P37-G3e) shows that the
`N`-step diagram sums built on it carry a factor `χ(p)`.

This file redoes the middle copy keeping the Hara–Slade structure of `E'(w, u; A)`:

* `ldc_Ep_walks`: on `E'(v, x; A)` there are `t` (the far end of the last pivotal bond of
  `v ↔ x`, or `v`) and `y' ∈ A`, a bond-simple open walk `Pre : v → t`, and two bond-simple open
  walks `W₁, W₂ : t → x`, the three pairwise bond-disjoint, with `y'` on `W₁`. This is the walk
  form of P37-C's `ldz_EpDiagram_of_Menger`; the point `y'` of the previous cluster sits on the
  loop `W₁ ∪ W₂` through `t` and `x`.
* `ldc_mid_do`: if moreover `v ↔ y`, a walk from `y` first meets `Pre ∪ W₁ ∪ W₂` at a point `m`
  and, according to the piece that carries `m`, one of four six-fold disjoint occurrences holds:
  - (A) `m` on `Pre`:   `{v↔m} □ {m↔t} □ {t↔y'} □ {y'↔x} □ {t↔x} □ {m↔y}`;
  - (B) `m` on `t→y'`:  `{v↔t} □ {t↔m} □ {m↔y'} □ {y'↔x} □ {t↔x} □ {m↔y}`;
  - (C) `m` on `y'→x`:  `{v↔t} □ {t↔y'} □ {y'↔m} □ {m↔x} □ {t↔x} □ {m↔y}`;
  - (D) `m` on `W₂`:    `{v↔t} □ {t↔y'} □ {y'↔x} □ {t↔m} □ {m↔x} □ {m↔y}`.
* `ldc_Ep_conn_le` (BK): `ℙ(E'(w, u; A), w ↔ y) ≤ ∑_{y' ∈ A} ldc_mid q w u y' y`, with the
  closed-loop kernel `ldc_mid` (`∑_{t,m}` of the four six-line products).
* `ldc_T`, `ldc_H`, `ldc_F_le`, `ldc_Pi_le`: the `N`-step diagram bound
  `Π^{(N+1)}(o, x) ≤ ldi_top q (ldc_H q x N) o` with `ldc_H q x N = ldc_T^N H₀`, exactly as in
  P37-D with `ldi_mid` replaced by `ldc_mid`. The first and last copies are P37-D's.

In every term of `ldc_mid` the point `y'` lies on a cycle through `t` and `u` (`t → y' → u`
and `t → u`, possibly through `m`), so no single line separates the earlier copies from the later
ones: the composed diagrams have no bridge (checked structurally for `N ≤ 3`, with the old kernel
as a planted control, in the P37-G3f gate files).

## References

* T. Hara and G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990), 333–391.
* G. Slade, *The lace expansion and its applications*, Lecture Notes in Math. 1879, Springer,
  2006, Ch. 4.
-/

@[expose] public section

noncomputable section

open Finset Relation

namespace StatMech.Percolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A. Six-fold disjoint occurrence of connections and BK -/

/-- The six-fold disjoint occurrence `{a₁ ↔ b₁} □ ⋯ □ {a₆ ↔ b₆}`. -/
def ldc_ev6 (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ : V) : Set (LeiCfg V) :=
  disjointOccurrence (ldz_ev a₁ b₁) (disjointOccurrence (ldz_ev a₂ b₂)
    (disjointOccurrence (ldz_ev a₃ b₃) (disjointOccurrence (ldz_ev a₄ b₄)
      (disjointOccurrence (ldz_ev a₅ b₅) (ldz_ev a₆ b₆)))))

omit [Fintype V] [DecidableEq V] in
theorem ldc_occ_app {A B : Set (LeiCfg V)} {ω : LeiCfg V} {l₁ l₂ : List (Sym2 V)}
    (hA : OccursOn A {e | e ∈ l₁} ω) (hB : OccursOn B {e | e ∈ l₂} ω) (h : l₁.Disjoint l₂) :
    OccursOn (disjointOccurrence A B) {e | e ∈ l₁ ++ l₂} ω := by
  have h' := ldz_occurs_do hA hB (ldz_sdisj h)
  have hs : {e | e ∈ l₁ ++ l₂} = {e | e ∈ l₁} ∪ {e | e ∈ l₂} := by
    ext e; simp
  rw [hs]; exact h'

omit [Fintype V] [DecidableEq V] in
/-- Six open walks whose bond lists, concatenated, have no repetition realize the six-fold
disjoint occurrence. -/
theorem ldc_mem_ev6 {ω : LeiCfg V} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ : V}
    (W₁ : (ldz_G ω).Walk a₁ b₁) (W₂ : (ldz_G ω).Walk a₂ b₂) (W₃ : (ldz_G ω).Walk a₃ b₃)
    (W₄ : (ldz_G ω).Walk a₄ b₄) (W₅ : (ldz_G ω).Walk a₅ b₅) (W₆ : (ldz_G ω).Walk a₆ b₆)
    (hnd : (W₁.edges ++ (W₂.edges ++ (W₃.edges ++ (W₄.edges ++ (W₅.edges ++ W₆.edges))))).Nodup) :
    ω ∈ ldc_ev6 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ := by
  have n1 := List.nodup_append'.1 hnd
  have n2 := List.nodup_append'.1 n1.2.1
  have n3 := List.nodup_append'.1 n2.2.1
  have n4 := List.nodup_append'.1 n3.2.1
  have n5 := List.nodup_append'.1 n4.2.1
  have h := ldc_occ_app (ldz_occurs_walk W₁) (ldc_occ_app (ldz_occurs_walk W₂)
    (ldc_occ_app (ldz_occurs_walk W₃) (ldc_occ_app (ldz_occurs_walk W₄)
      (ldc_occ_app (ldz_occurs_walk W₅) (ldz_occurs_walk W₆) n5.2.2) n4.2.2) n3.2.2) n2.2.2)
    n1.2.2
  exact h ω fun _ _ => rfl

/-- BK for the six-fold disjoint occurrence of connections. -/
theorem ldc_P_ev6_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ : V) :
    lei_P q (· ∈ ldc_ev6 a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆) ≤
      lei_tau q a₁ b₁ * lei_tau q a₂ b₂ * lei_tau q a₃ b₃ * lei_tau q a₄ b₄ *
        lei_tau q a₅ b₅ * lei_tau q a₆ b₆ := by
  have i := ldz_ev_inc (V := V)
  have h56 := disjointOccurrence_isIncreasing (i a₅ b₅) (i a₆ b₆)
  have h3456 := disjointOccurrence_isIncreasing (i a₃ b₃)
    (disjointOccurrence_isIncreasing (i a₄ b₄) h56)
  have h1 := ldz_bk hq (i a₁ b₁) (disjointOccurrence_isIncreasing (i a₂ b₂) h3456)
  have h2 := ldz_bk hq (i a₂ b₂) h3456
  have h3 := ldz_bk4 hq (i a₃ b₃) (i a₄ b₄) (i a₅ b₅) (i a₆ b₆)
  have t := ldz_tau_nonneg hq
  simp only [ldz_P_ev] at h1 h2 h3
  unfold ldc_ev6
  calc _ ≤ _ := h1
    _ ≤ lei_tau q a₁ b₁ * (lei_tau q a₂ b₂ * (lei_tau q a₃ b₃ * lei_tau q a₄ b₄ *
          lei_tau q a₅ b₅ * lei_tau q a₆ b₆)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (t _ _))) (t _ _)
    _ = _ := by ring

/-! ### B. The walk structure of `E'` -/

omit [Fintype V] in
/-- **The walks of `E'(v, x; A)`** (Hara–Slade): a bond-simple open walk `Pre : v → t` and two
bond-simple open walks `W₁, W₂ : t → x`, pairwise bond-disjoint, with a point `y' ∈ A` on `W₁`.
Here `t` is the far end of the last pivotal bond of `v ↔ x` (or `t = v`). Pure graph theory. -/
theorem ldc_Ep_walks [Finite V] {ω : LeiCfg V} {A : Set V} {v x : V} (hE : lei_Ep ω A v x) :
    ∃ t y', y' ∈ A ∧ ∃ (Pre : (ldz_G ω).Walk v t) (W₁ W₂ : (ldz_G ω).Walk t x),
      Pre.edges.Nodup ∧ W₁.edges.Nodup ∧ W₂.edges.Nodup ∧ Pre.edges.Disjoint W₁.edges ∧
        Pre.edges.Disjoint W₂.edges ∧ W₁.edges.Disjoint W₂.edges ∧ y' ∈ W₁.support := by
  classical
  have := Fintype.ofFinite V
  have hM : ldz_Menger2 V := ldz_menger2
  obtain ⟨⟨hc, hoff⟩, hpiv⟩ := hE
  by_cases hvx : lei_dbl ω v x
  · obtain ⟨W₁, W₂, n₁, n₂, h12⟩ := ldz_two_paths hM hvx
    obtain ⟨y, hyW, hyA⟩ : ∃ y ∈ W₁.support, y ∈ A := by
      by_contra h
      push Not at h
      exact hoff (ldz_connOff_of_walk W₁ h)
    exact ⟨v, y, hyA, .nil, W₁, W₂, by simp, n₁, n₂, by simp, by simp, h12, hyW⟩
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
    set Pre := (Pre0.concat hadj).toPath
    have hsub := (Pre0.concat hadj).edges_toPath_subset_edges
    exact ⟨t, y, hyA, Pre.1, W₁, W₂, Pre.2.isTrail.edges_nodup, n₁, n₂,
      ldz_ldisj_mono (hdisj W₁ hX1 hst1) hsub (List.Subset.refl _),
      ldz_ldisj_mono (hdisj W₂ hX2 hst2) hsub (List.Subset.refl _), h12, hyW⟩

/-! ### C. The middle-copy event -/

omit [Fintype V] in
theorem ldc_nodup_of_count {l l' : List (Sym2 V)} (h : ∀ a, l.count a = l'.count a)
    (hl' : l'.Nodup) : l.Nodup := by
  rw [List.nodup_iff_count_le_one] at hl' ⊢
  intro a; rw [h]; exact hl' a

omit [Fintype V] [DecidableEq V] in
theorem ldc_nodup4 {l₁ l₂ l₃ l₄ : List (Sym2 V)} (n₁ : l₁.Nodup) (n₂ : l₂.Nodup)
    (n₃ : l₃.Nodup) (n₄ : l₄.Nodup) (d12 : l₁.Disjoint l₂) (d13 : l₁.Disjoint l₃)
    (d14 : l₁.Disjoint l₄) (d23 : l₂.Disjoint l₃) (d24 : l₂.Disjoint l₄)
    (d34 : l₃.Disjoint l₄) : (l₁ ++ (l₂ ++ (l₃ ++ l₄))).Nodup := by
  refine List.nodup_append'.2 ⟨n₁, List.nodup_append'.2 ⟨n₂, List.nodup_append'.2
    ⟨n₃, n₄, d34⟩, ?_⟩, ?_⟩
  · exact List.disjoint_append_right.2 ⟨d23, d24⟩
  · exact List.disjoint_append_right.2 ⟨d12, List.disjoint_append_right.2 ⟨d13, d14⟩⟩

omit [Fintype V] in
/-- **The closed-loop middle-copy event.** On `E'(v, x; A) ∩ {v ↔ y}` there are `t`, `y' ∈ A`
and `m` such that one of the four six-fold disjoint occurrences (A)–(D) of the module docstring
holds. Pure graph theory. -/
theorem ldc_mid_do [Finite V] {ω : LeiCfg V} {A : Set V} {v x y : V} (hE : lei_Ep ω A v x)
    (hy : lei_conn ω v y) :
    ∃ t y' m, y' ∈ A ∧
      (ω ∈ ldc_ev6 v m m t t y' y' x t x m y ∨ ω ∈ ldc_ev6 v t t m m y' y' x t x m y ∨
        ω ∈ ldc_ev6 v t t y' y' m m x t x m y ∨ ω ∈ ldc_ev6 v t t y' y' x t m m x m y) := by
  classical
  obtain ⟨t, y', hy'A, Pre, W₁, W₂, nP, n₁, n₂, dP1, dP2, d12, hy'W⟩ := ldc_Ep_walks hE
  obtain ⟨R⟩ := (ldz_conn_iff ω v y).1 hy
  obtain ⟨m, hm, Q0, -, hQ0⟩ :=
    ldz_first_hit (S := {a | a ∈ Pre.support ∨ a ∈ W₁.support ∨ a ∈ W₂.support}) R.reverse
      (Or.inl Pre.start_mem_support)
  -- `Q : m → y`, bond-simple, bond-disjoint from `Pre`, `W₁`, `W₂`
  set Q := (Q0.toPath : (ldz_G ω).Walk y m).reverse
  have hQsub : Q.edges ⊆ Q0.edges := by
    intro e he
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact Q0.edges_toPath_subset_edges he
  have nQ : Q.edges.Nodup := by
    rw [SimpleGraph.Walk.edges_reverse, List.nodup_reverse]
    exact (Q0.toPath).2.isTrail.edges_nodup
  have hQi : ∀ {a b : V} (W : (ldz_G ω).Walk a b),
      (∀ z ∈ W.support, z ∈ Pre.support ∨ z ∈ W₁.support ∨ z ∈ W₂.support) →
        W.edges.Disjoint Q.edges := fun W hWs e he1 he2 => by
    obtain ⟨a, ha, hna⟩ := hQ0 e (hQsub he2)
    exact hna (hWs a (ldz_mem_support_of_edge W he1 ha))
  have dPQ := hQi Pre fun z hz => Or.inl hz
  have d1Q := hQi W₁ fun z hz => Or.inr (Or.inl hz)
  have d2Q := hQi W₂ fun z hz => Or.inr (Or.inr hz)
  have hall := ldc_nodup4 nP n₁ n₂ nQ dP1 dP2 dPQ d12 d1Q d2Q
  -- `W₁` split at `y'`
  obtain ⟨hsp1, -⟩ := ldz_take_drop W₁ n₁ hy'W
  set W₁a := W₁.takeUntil y' hy'W
  set W₁b := W₁.dropUntil y' hy'W
  refine ⟨t, y', m, hy'A, ?_⟩
  rcases hm with hmP | hmW1 | hmW2
  · -- (A) `m` on `Pre`
    obtain ⟨hspP, -⟩ := ldz_take_drop Pre nP hmP
    refine Or.inl (ldc_mem_ev6 (Pre.takeUntil m hmP) (Pre.dropUntil m hmP) W₁a W₁b W₂ Q
      (ldc_nodup_of_count (fun a => ?_) hall))
    simp only [hspP, hsp1, List.count_append]; omega
  · -- (B), (C) `m` on `W₁`
    obtain ⟨m₁, m₂, hm12, T₁, T₂, T₃, hT⟩ := ldi_split3 W₁ hmW1 hy'W
    rcases hm12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl (ldc_mem_ev6 Pre T₁ T₂ T₃ W₂ Q
        (ldc_nodup_of_count (fun a => ?_) hall)))
      simp only [← hT, List.count_append]; omega
    · refine Or.inr (Or.inr (Or.inl (ldc_mem_ev6 Pre T₁ T₂ T₃ W₂ Q
        (ldc_nodup_of_count (fun a => ?_) hall))))
      simp only [← hT, List.count_append]; omega
  · -- (D) `m` on `W₂`
    obtain ⟨hsp2, -⟩ := ldz_take_drop W₂ n₂ hmW2
    refine Or.inr (Or.inr (Or.inr (ldc_mem_ev6 Pre W₁a W₁b (W₂.takeUntil m hmW2)
      (W₂.dropUntil m hmW2) Q (ldc_nodup_of_count (fun a => ?_) hall))))
    simp only [hsp1, hsp2, List.count_append]; omega

/-! ### D. The closed-loop kernel and its BK bound -/

/-- The four six-line products of the closed-loop middle copy, at `t` (end of the last pivotal
bond) and `m` (where the next copy's connection leaves the diagram). -/
def ldc_mid4 (q : Sym2 V → ℝ) (w u y' y t m : V) : ℝ :=
  lei_tau q w m * lei_tau q m t * lei_tau q t y' * lei_tau q y' u * lei_tau q t u *
      lei_tau q m y +
    lei_tau q w t * lei_tau q t m * lei_tau q m y' * lei_tau q y' u * lei_tau q t u *
      lei_tau q m y +
    lei_tau q w t * lei_tau q t y' * lei_tau q y' m * lei_tau q m u * lei_tau q t u *
      lei_tau q m y +
    lei_tau q w t * lei_tau q t y' * lei_tau q y' u * lei_tau q t m * lei_tau q m u *
      lei_tau q m y

/-- **The closed-loop middle-copy kernel** `ldc_mid q w u y' y = ∑_{t, m} ldc_mid4 q w u y' y t m`:
`y'` (in the previous cluster) lies on the loop `t → y' → u → t` in every term. -/
def ldc_mid (q : Sym2 V → ℝ) (w u y' y : V) : ℝ := ∑ t, ∑ m, ldc_mid4 q w u y' y t m

theorem ldc_mid4_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w u y' y t m : V) :
    0 ≤ ldc_mid4 q w u y' y t m := by
  have h := ldz_tau_nonneg hq
  unfold ldc_mid4
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> (repeat' apply mul_nonneg) <;>
    exact h _ _

theorem ldc_mid_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w u y' y : V) :
    0 ≤ ldc_mid q w u y' y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ldc_mid4_nonneg hq _ _ _ _ _ _

/-- **The closed-loop middle-copy BK bound**:
`ℙ(E'(w, u; A), w ↔ y) ≤ ∑_{y' ∈ A} ldc_mid q w u y' y`. -/
theorem ldc_Ep_conn_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (A : Set V)
    (w u y : V) :
    lei_P q (fun ω => lei_Ep ω A w u ∧ lei_conn ω w y) ≤
      ∑ y', lei_ind (y' ∈ A) * ldc_mid q w u y' y := by
  set E : V → V → V → LeiCfg V → Prop := fun t y' m ω =>
    ω ∈ ldc_ev6 w m m t t y' y' u t u m y ∨ ω ∈ ldc_ev6 w t t m m y' y' u t u m y ∨
      ω ∈ ldc_ev6 w t t y' y' m m u t u m y ∨ ω ∈ ldc_ev6 w t t y' y' u t m m u m y with hE
  have hEle : ∀ t y' m, lei_P q (E t y' m) ≤ ldc_mid4 q w u y' y t m := by
    intro t y' m
    simp only [hE]
    refine (ldi_P_or_le hq _ _).trans (add_le_add (ldc_P_ev6_le hq _ _ _ _ _ _ _ _ _ _ _ _)
      ((ldi_P_or_le hq _ _).trans (add_le_add (ldc_P_ev6_le hq _ _ _ _ _ _ _ _ _ _ _ _)
        ((ldi_P_or_le hq _ _).trans (add_le_add (ldc_P_ev6_le hq _ _ _ _ _ _ _ _ _ _ _ _)
          (ldc_P_ev6_le hq _ _ _ _ _ _ _ _ _ _ _ _)))))) |>.trans (le_of_eq ?_)
    unfold ldc_mid4; ring
  calc lei_P q (fun ω => lei_Ep ω A w u ∧ lei_conn ω w y)
      ≤ lei_P q (fun ω => ∃ p : V × V × V, p.2.1 ∈ A ∧ E p.1 p.2.1 p.2.2 ω) :=
        ldz_P_mono hq fun ω h => by
          obtain ⟨t, y', m, hy', hm⟩ := ldc_mid_do h.1 h.2
          exact ⟨(t, y', m), hy', hm⟩
    _ ≤ ∑ p : V × V × V, lei_P q (fun ω => p.2.1 ∈ A ∧ E p.1 p.2.1 p.2.2 ω) :=
        ldz_P_exists_le hq _
    _ ≤ ∑ p : V × V × V, lei_ind (p.2.1 ∈ A) * ldc_mid4 q w u p.2.1 y p.1 p.2.2 := by
        refine sum_le_sum fun p _ => ?_
        by_cases hp : p.2.1 ∈ A
        · rw [lei_ind_pos hp, one_mul,
            ldz_P_congr q fun ω => and_iff_right_of_imp (fun _ => hp)]
          exact hEle _ _ _
        · rw [lei_ind_neg hp, zero_mul, ldz_P_congr q fun ω => iff_false_intro fun h => hp h.1]
          exact le_of_eq (lei_P_false q fun _ h => h)
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y' _ => ?_
        rw [ldc_mid, mul_sum]
        exact sum_congr rfl fun t _ => by rw [mul_sum]

/-! ### E. The transfer operator and the `N`-step diagram bound -/

/-- The **closed-loop transfer operator**:
`(T h)(w, y') = ∑_{(u,v)} q_{uv} ∑_y h(v, y) ldc_mid q w u y' y`. -/
def ldc_T (q : Sym2 V → ℝ) (h : V → V → ℝ) (w y' : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * ldc_mid q w u y' y

/-- `H_N = T^N H₀` with the closed-loop transfer operator (`H₀ = ldi_H0`, the last copy). -/
def ldc_H (q : Sym2 V → ℝ) (x : V) : ℕ → V → V → ℝ
  | 0 => ldi_H0 q x
  | N + 1 => ldc_T q (ldc_H q x N)

theorem ldc_T_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {h : V → V → ℝ}
    (hh : ∀ v y, 0 ≤ h v y) (w y' : V) : 0 ≤ ldc_T q h w y' :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _).1
    (sum_nonneg fun _ _ => mul_nonneg (hh _ _) (ldc_mid_nonneg hq _ _ _ _))

theorem ldc_H_nonneg {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) :
    ∀ N v y, 0 ≤ ldc_H q x N v y
  | 0, v, y => ldi_H0_nonneg hq x v y
  | N + 1, v, y => ldc_T_nonneg hq (ldc_H_nonneg hq x N) v y

/-- The middle copies: one step of the closed-loop `T`. -/
theorem ldc_K_le_T {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {Φ : Set V → V → ℝ}
    {h : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y)
    (hΦ : ∀ B v, Φ B v ≤ ∑ y, lei_ind (y ∈ B) * h v y) (A : Set V) (w : V) :
    lei_K q Φ A w ≤ ∑ y', lei_ind (y' ∈ A) * ldc_T q h w y' := by
  refine (ldi_K_le hq hh hΦ A w).trans ?_
  calc ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * lei_P q (fun ω => lei_Ep ω A w u ∧ lei_conn ω w y)
      ≤ ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * ∑ y', lei_ind (y' ∈ A) * ldc_mid q w u y' y := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hq _).1
        exact mul_le_mul_of_nonneg_left (ldc_Ep_conn_le hq A w u y) (hh v y)
    _ = _ := by
        simp only [ldc_T, mul_sum]
        conv_lhs => enter [2, u, 2, v]; rw [sum_comm]
        conv_lhs => enter [2, u]; rw [sum_comm]
        rw [sum_comm]
        exact sum_congr rfl fun y' _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
          sum_congr rfl fun y _ => by ring

/-- **The closed-loop `N`-step diagram bound**:
`F_N(B, w) ≤ ∑_{y ∈ B} ldc_H q x N w y` for every `N`, `B`, `w`. -/
theorem ldc_F_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (x : V) :
    ∀ N B w, lei_F q x N B w ≤ ∑ y, lei_ind (y ∈ B) * ldc_H q x N w y
  | 0, B, w => ldi_F0_le hq x B w
  | N + 1, B, w => ldc_K_le_T hq (ldc_H_nonneg hq x N) (ldc_F_le hq x N) B w

/-- **The closed-loop diagram bound for `Π^{(N+1)}`**:
`Π^{(N+1)}(o, x) ≤ ldi_top q (ldc_H q x N) o`. -/
theorem ldc_Pi_le {q : Sym2 V → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (o x : V) (N : ℕ) :
    lei_Pi q o x (N + 1) ≤ ldi_top q (ldc_H q x N) o := by
  rw [lei_Pi_succ]
  refine (ldi_K_le hq (ldc_H_nonneg hq x N) (ldc_F_le hq x N) Set.univ o).trans ?_
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hq _).1
  refine mul_le_mul_of_nonneg_left ?_ (ldc_H_nonneg hq x N v y)
  calc lei_P q (fun ω => lei_Ep ω Set.univ o u ∧ lei_conn ω o y)
      = lei_P q (fun ω => lei_dbl ω o u ∧ lei_conn ω o y) :=
        ldz_P_congr q fun ω => by rw [lei_Ep_univ_iff]
    _ ≤ _ := ldz_dbl_conn_le hq ldz_menger2 o u y

end StatMech.Percolation
