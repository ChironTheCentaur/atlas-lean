/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceBootstrapClosure
public import MathlibExt.Probability.Percolation.LaceDiagramBoundsInduction

/-!
# Lace expansion, part E3: the `ℤ^d` diagram bounds, reduced to `ℤ^d` diagram sums

Packet P37-E3 of the nearest-neighbour route to `∃ d₀, ∀ d ≥ d₀, tri_TriangleCondition d`.
P37-E (`LaceBootstrapClosure.lean`) left the named `Prop` `lbc_DiagramBounds d K A`: under the
bootstrap hypothesis, `∑_{x ∈ S} |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N,1)}` and
`∑_{x ∈ S} (1 - cos k·x) |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N-1,1)} (1 - D̂(k))` for every finite `S`,
where `Π^{(N)}_p` is the box limit `lbc_Pi` of P37-B's finite-volume coefficient.

This file proves `lbc_DiagramBounds` from the convergence half of `lbc_BoxLimit` and two
narrower named `Prop`s, neither of which mentions the lace coefficients any more:

* `lzd_BoxTauLe d`: finite-volume connection probabilities are at most the `ℤ^d` ones,
  `ℙ_{Λ_n,p}(a ↔ b) ≤ τ_p(a, b)` (the box graph is a subgraph of `ℤ^d`).
* `lzd_ZdDiagramSums d K A`: the **deterministic** diagram sums of P37-C/P37-D, evaluated on the
  `ℤ^d` two-point function `τ_p` restricted to `Λ_n`, are bounded by `(A β_d)^…` uniformly in
  `n`. These are sums of products of `τ_p` and `p`; no probability and no lace coefficient
  appears.

## What is proved

* `lzd_mid_mono`, `lzd_T_mono`, `lzd_H_mono`, `lzd_top_mono`: P37-D's middle-copy kernel,
  transfer operator, iterated kernel and first-copy piece, rewritten for an arbitrary kernel `t`
  in place of `τ` (`lzd_mid`, `lzd_T`, `lzd_H`, `lzd_top`), are monotone in `t ≥ 0`.
* `lzd_Pi_succ_le`, `lzd_Pi_zero_le`: on any finite site set, `Π^{(N+1)}(o, x) ≤
  lzd_top q t (lzd_H q t x N) o` and `Π^{(0)}(o, x) ≤ (1 - δ_{o,x}) t(o, x)²` for every kernel
  `t ≥ τ` (from `ldi_Pi_le`, `ldz_Pi0_bound`).
* `lzd_sum_dite_le`: a finite sum over `ℤ^d` of a function supported on a subtype is at most the
  full sum over the subtype.
* `lzd_boxBound`, `lzd_boxBound_cos`: the box coefficients obey the `lbc_DiagramBounds`
  inequalities for every `n`, under `lzd_BoxTauLe` and `lzd_ZdDiagramSums`.
* `lzd_le_of_tendsto`: uniform finite-volume bounds pass to the box limit (finite sums only).
* `lzd_diagramBounds`: `lbc_DiagramBounds d K A` from box convergence, `lzd_BoxTauLe` and
  `lzd_ZdDiagramSums`; `lzd_diagramBounds_of_boxLimit` takes the convergence from
  `lbc_BoxLimit`.
* `lzd_triangleCondition`: the P37 target from `lbc_BoxLimit`, `lzd_BoxTauLe`,
  `lzd_ZdDiagramSums` and `lbc_F3Improvement` (P37-E's `lbc_DiagramBounds` is no longer
  assumed).

## Scope and findings

* `lzd_ZdDiagramSums` is the Hara–Slade diagram estimate (Slade, LNM 1879, Thm 4.x/5.x): each
  copy of the lace contributes one factor `O(β_d)`, because every loop of the diagrams of P37-C
  and P37-D contains at least one bond `p` with a displaced endpoint. It is **not** proved here.
  Its natural route is Parseval for the open bubble `∑_{x≠0} τ(x)²` and the open triangles,
  with `τ_+ ≤ 2dp D * τ` and an infrared bound on `τ̂`.
* **Infrared sign.** The bootstrap function `htc_bootF d p = sup_k τ̂_p(k)(1 - D̂(k))` of
  P37 rung 1 bounds `τ̂_p` from **above only**. Parseval needs `τ̂_p(k)²`, i.e. `|τ̂_p(k)|`. In
  percolation `τ_p` is not known to be positive definite, so `τ̂_p ≥ 0` is not available, and
  the bound `f₂ ≤ 8` alone does not control `∫ D̂² τ̂²`. Slade's `f₂` is
  `sup_k |τ̂_p(k)| / Ĉ_{μ_p}(k)`, with the absolute value. A Parseval proof of
  `lzd_ZdDiagramSums` therefore needs either a two-sided `f₂` (a change to
  `htc_bootF`, upstream of P37-A) or a separate lower bound on `τ̂_p`. This matters for P37-E1
  as well.
* `lzd_BoxTauLe` is a finite-volume/infinite-volume comparison: `lei_tau` is a finite sum over
  configurations of the box bonds, `tri_conn` a probability under the product measure on all of
  `ℤ^d`. Its proof is a marginal computation, the same one P37-E2 needs to pass the box identity
  to the limit; it is left named here so the two packets share it.
* The constants `K` and `A` must not depend on `d`.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 4 and 5.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. P37-D's diagrams with a general kernel -/

section Kernel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- P37-D's middle-copy kernel `ldi_mid` with the kernel `t` in place of `τ`. -/
def lzd_mid (t : V → V → ℝ) (w u y' y : V) : ℝ :=
  ∑ m, (t w m * t m y' * t y' u * t m y + t w y' * t y' m * t m u * t m y)

/-- P37-D's transfer operator `ldi_T` with the kernel `t` in place of `τ`. -/
def lzd_T (q : Sym2 V → ℝ) (t : V → V → ℝ) (h : V → V → ℝ) (w y' : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * lzd_mid t w u y' y

/-- P37-D's last-copy kernel `ldi_H0` with the kernel `t` in place of `τ`. -/
def lzd_H0 (t : V → V → ℝ) (x v y : V) : ℝ :=
  ∑ s, t v s * t s y * t s x * t y x

/-- `lzd_H q t x N = (lzd_T q t)^N (lzd_H0 t x)`. -/
def lzd_H (q : Sym2 V → ℝ) (t : V → V → ℝ) (x : V) : ℕ → V → V → ℝ
  | 0 => lzd_H0 t x
  | N + 1 => lzd_T q t (lzd_H q t x N)

/-- P37-D's first-copy piece `ldi_top` with the kernel `t` in place of `τ`. -/
def lzd_top (q : Sym2 V → ℝ) (t : V → V → ℝ) (h : V → V → ℝ) (o : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * ∑ z, t o u * t o z * t z u * t z y

theorem lzd_mul4_le {a b c e a' b' c' e' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : e ≤ e') :
    a * b * c * e ≤ a' * b' * c' * e' := by
  have hb' : 0 ≤ b' := hb.trans h2
  have hc' : 0 ≤ c' := hc.trans h3
  have ha' : 0 ≤ a' := ha.trans h1
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hb ha') h3 hc (mul_nonneg ha' hb')) h4 he
    (mul_nonneg (mul_nonneg ha' hb') hc')

variable {q : Sym2 V → ℝ} {t : V → V → ℝ}

theorem lzd_mul4_nonneg {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    0 ≤ a * b * c * e := by positivity

omit [DecidableEq V] in
theorem lzd_mid_nonneg (ht : ∀ a b, 0 ≤ t a b) (w u y' y : V) : 0 ≤ lzd_mid t w u y' y :=
  sum_nonneg fun _ _ => add_nonneg (lzd_mul4_nonneg (ht _ _) (ht _ _) (ht _ _) (ht _ _))
    (lzd_mul4_nonneg (ht _ _) (ht _ _) (ht _ _) (ht _ _))

omit [DecidableEq V] in
theorem lzd_H0_nonneg (ht : ∀ a b, 0 ≤ t a b) (x v y : V) : 0 ≤ lzd_H0 t x v y :=
  sum_nonneg fun _ _ => lzd_mul4_nonneg (ht _ _) (ht _ _) (ht _ _) (ht _ _)

omit [DecidableEq V] in
theorem lzd_T_nonneg (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ht : ∀ a b, 0 ≤ t a b) {h : V → V → ℝ}
    (hh : ∀ v y, 0 ≤ h v y) (w y' : V) : 0 ≤ lzd_T q t h w y' :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _).1
    (sum_nonneg fun _ _ => mul_nonneg (hh _ _) (lzd_mid_nonneg ht _ _ _ _))

omit [DecidableEq V] in
theorem lzd_H_nonneg (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ht : ∀ a b, 0 ≤ t a b) (x : V) :
    ∀ N v y, 0 ≤ lzd_H q t x N v y
  | 0, v, y => lzd_H0_nonneg ht x v y
  | N + 1, v, y => lzd_T_nonneg hq ht (lzd_H_nonneg hq ht x N) v y

/-- `ldi_mid ≤ lzd_mid t` for a kernel `t ≥ τ`. -/
theorem lzd_mid_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (w u y' y : V) : ldi_mid q w u y' y ≤ lzd_mid t w u y' y := by
  have h0 := ldz_tau_nonneg hq
  refine sum_le_sum fun m _ => add_le_add ?_ ?_ <;>
    exact lzd_mul4_le (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _)

/-- `ldi_T q h ≤ lzd_T q t g` for `0 ≤ h ≤ g` and `t ≥ τ`. -/
theorem lzd_T_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    {h g : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y)
    (hhg : ∀ v y, h v y ≤ g v y) (w y' : V) : ldi_T q h w y' ≤ lzd_T q t g w y' :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul (hhg _ _) (lzd_mid_mono hq hle _ _ _ _)
      (ldi_mid_nonneg hq _ _ _ _) ((hh _ _).trans (hhg _ _))) (hq _).1

theorem lzd_H0_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (x v y : V) : ldi_H0 q x v y ≤ lzd_H0 t x v y := by
  have h0 := ldz_tau_nonneg hq
  exact sum_le_sum fun _ _ =>
    lzd_mul4_le (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _)

/-- `H_N ≤ lzd_H q t x N` for a kernel `t ≥ τ`. -/
theorem lzd_H_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (ht : ∀ a b, 0 ≤ t a b) (x : V) : ∀ N v y, ldi_H q x N v y ≤ lzd_H q t x N v y
  | 0, v, y => lzd_H0_mono hq hle x v y
  | N + 1, v, y => lzd_T_mono hq hle (ldi_H_nonneg hq x N) (lzd_H_mono hq hle ht x N) v y

/-- `ldi_top q h ≤ lzd_top q t g` for `0 ≤ h ≤ g` and `t ≥ τ`. -/
theorem lzd_top_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    {h g : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y) (hhg : ∀ v y, h v y ≤ g v y) (o : V) :
    ldi_top q h o ≤ lzd_top q t g o := by
  have h0 := ldz_tau_nonneg hq
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul (hhg _ _) ?_ ?_ ((hh _ _).trans (hhg _ _))) (hq _).1
  · exact sum_le_sum fun _ _ =>
      lzd_mul4_le (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _)
  · exact sum_nonneg fun _ _ => lzd_mul4_nonneg (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _)

/-- **`N ≥ 1`**: `0 ≤ Π^{(N+1)}(o, x) ≤ lzd_top q t (lzd_H q t x N) o` for every kernel
`t ≥ τ`. -/
theorem lzd_Pi_succ_le (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (ht : ∀ a b, 0 ≤ t a b) (o x : V) (N : ℕ) :
    0 ≤ lei_Pi q o x (N + 1) ∧ lei_Pi q o x (N + 1) ≤ lzd_top q t (lzd_H q t x N) o :=
  ⟨lei_Pi_nonneg hq o x N.succ_ne_zero, (ldi_Pi_le hq o x N).trans
    (lzd_top_mono hq hle (ldi_H_nonneg hq x N) (lzd_H_mono hq hle ht x N) o)⟩

/-- **`N = 0`**: `0 ≤ Π^{(0)}(o, x) ≤ (1 - δ_{o,x}) t(o, x)²` for every kernel `t ≥ τ`. -/
theorem lzd_Pi_zero_le (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (o x : V) :
    0 ≤ lei_Pi q o x 0 ∧ lei_Pi q o x 0 ≤ (1 - lei_delta o x) * t o x ^ 2 := by
  obtain ⟨h0, -, h2⟩ := ldz_Pi0_bound hq o x
  refine ⟨h0, h2.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · exact pow_le_pow_left₀ (ldz_tau_nonneg hq o x) (hle o x) 2
  · unfold lei_delta; split_ifs <;> norm_num

end Kernel

/-! ## B. Sums over sites supported on a subtype -/

/-- A finite sum over `ℤ^d` of a function supported on `{x | P x}` is at most the full sum over
the (finite) subtype, when the function is nonnegative there. -/
theorem lzd_sum_dite_le {d : ℕ} {P : Site d → Prop} [DecidablePred P] [Fintype {x // P x}]
    (g : {x // P x} → ℝ) (hg : ∀ x, 0 ≤ g x) (S : Finset (Site d)) :
    ∑ x ∈ S, (if hx : P x then g ⟨x, hx⟩ else 0) ≤ ∑ x, g x := by
  set F : Site d → ℝ := fun x => if hx : P x then g ⟨x, hx⟩ else 0
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    simp only [F]; split_ifs with hx
    · exact hg _
    · exact le_rfl
  set U : Finset (Site d) := (univ : Finset {x // P x}).map (Function.Embedding.subtype P)
  have hsub : S.filter P ⊆ U := fun x hx => by
    rw [mem_filter] at hx
    exact mem_map.mpr ⟨⟨x, hx.2⟩, mem_univ _, rfl⟩
  calc ∑ x ∈ S, F x = ∑ x ∈ S.filter P, F x := by
        rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : P x
        · simp [hx]
        · simp [F, hx]
    _ ≤ ∑ x ∈ U, F x := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hF0 x
    _ = ∑ x, g x := by
        rw [sum_map]
        exact sum_congr rfl fun x _ => by simp [F, x.2]

/-! ## C. The box: kernel, named `Prop`s -/

variable {d : ℕ}

/-- The origin as a site of `Λ_n`. -/
def lzd_o (d n : ℕ) : lbc_Box d n := ⟨0, lbc_zero_mem_box d n⟩

/-- The `ℤ^d` two-point function restricted to `Λ_n`, as a kernel on the box sites. -/
def lzd_t (d : ℕ) (p : ℝ) (n : ℕ) (a b : lbc_Box d n) : ℝ := tri_conn d p a.1 b.1

theorem lzd_t_nonneg (p : ℝ) (n : ℕ) (a b : lbc_Box d n) : 0 ≤ lzd_t d p n a b :=
  tri_conn_nonneg d p _ _

theorem lzd_boxQ_mem (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Sym2 (lbc_Box d n)) :
    0 ≤ lbc_boxQ d n p e ∧ lbc_boxQ d n p e ≤ 1 := by
  unfold lbc_boxQ lei_graphQ
  split_ifs
  · exact ⟨hp0, hp1⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **Named `Prop`: finite volume is dominated by `ℤ^d`.** For `0 ≤ p ≤ 1`, the connection
probability in the box `Λ_n` with nearest-neighbour bonds is at most `τ_p(a, b)`. -/
def lzd_BoxTauLe (d : ℕ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ a b : lbc_Box d n,
    lei_tau (lbc_boxQ d n p) a b ≤ tri_conn d p a.1 b.1

/-- **Named `Prop`: the `ℤ^d` diagram sums.** Under the bootstrap hypothesis, for every box
`Λ_n`, the diagrams of P37-C (`N = 0`) and P37-D (`N ≥ 1`) evaluated on `τ_p` restricted to
`Λ_n` satisfy, with `x = A β_d`:
`∑_x (1 - δ_{0,x}) τ_p(0,x)² ≤ x`, `∑_x (1 - cos k·x)(1 - δ_{0,x}) τ_p(0,x)² ≤ x (1 - D̂(k))`,
`∑_x top(H_N^{(x)})(0) ≤ x^{N+1}` and `∑_x (1 - cos k·x) top(H_N^{(x)})(0) ≤ x^{max(N,1)}
(1 - D̂(k))`. The left sides are increasing in `n`, so this is the statement for the `ℤ^d`
sums. Nothing probabilistic remains: these are sums of products of `p` and `τ_p`. -/
def lzd_ZdDiagramSums (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → htc_bootF d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ n : ℕ,
      (∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 ≤
          A * lbc_beta d) ∧
      (∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
          ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤
          A * lbc_beta d * (1 - htc_Dhat k)) ∧
      ∀ N : ℕ,
        (∑ x : lbc_Box d n,
            lzd_top (lbc_boxQ d n p) (lzd_t d p n)
              (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
          (A * lbc_beta d) ^ (N + 1)) ∧
        ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
            lzd_top (lbc_boxQ d n p) (lzd_t d p n)
              (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
          (A * lbc_beta d) ^ max N 1 * (1 - htc_Dhat k)

/-! ## D. Box bounds -/

theorem lzd_one_sub_cos_nonneg (k : Fin d → ℝ) (x : Site d) : 0 ≤ 1 - Real.cos (htc_dot k x) :=
  sub_nonneg.mpr (Real.cos_le_one _)

open Classical in
theorem lzd_PiBox_eq (p : ℝ) (n N : ℕ) (x : Site d) :
    lbc_PiBox d p n N x =
      if hx : x ∈ box d n then lei_Pi (lbc_boxQ d n p) (lzd_o d n) ⟨x, hx⟩ N else 0 := rfl

/-- The box coefficient with a weight `w ≥ 0` on sites, summed over the box, is bounded by the
`N`-dependent diagram sum. -/
theorem lzd_box_weighted_le (hT : lzd_BoxTauLe d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n N : ℕ) (w : Site d → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x : lbc_Box d n, w x.1 * |lei_Pi (lbc_boxQ d n p) (lzd_o d n) x N| ≤
      if N = 0 then
        ∑ x : lbc_Box d n, w x.1 *
          ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2)
      else
        ∑ x : lbc_Box d n, w x.1 *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x (N - 1)) (lzd_o d n) := by
  have hq := lzd_boxQ_mem (d := d) n hp0 hp1
  have hle : ∀ a b, lei_tau (lbc_boxQ d n p) a b ≤ lzd_t d p n a b := hT n p hp0 hp1
  have ht := lzd_t_nonneg (d := d) p n
  rcases N with _ | N
  · simp only [↓reduceIte]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw _)
    obtain ⟨h0, h1⟩ := lzd_Pi_zero_le hq hle (lzd_o d n) x
    rw [abs_of_nonneg h0]; exact h1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw _)
    obtain ⟨h0, h1⟩ := lzd_Pi_succ_le hq hle ht (lzd_o d n) x N
    rw [abs_of_nonneg h0]; exact h1

/-- A finite sum over `ℤ^d` of the weighted box coefficient is at most the box sum. -/
theorem lzd_sum_PiBox_le (p : ℝ) (n N : ℕ) (w : Site d → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Finset (Site d)) :
    ∑ x ∈ S, w x * |lbc_PiBox d p n N x| ≤
      ∑ x : lbc_Box d n, w x.1 * |lei_Pi (lbc_boxQ d n p) (lzd_o d n) x N| := by
  classical
  have h := lzd_sum_dite_le (P := fun x => x ∈ box d n)
    (fun x : lbc_Box d n => w x.1 * |lei_Pi (lbc_boxQ d n p) (lzd_o d n) x N|)
    (fun x => mul_nonneg (hw _) (abs_nonneg _)) S
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) h
  rw [lzd_PiBox_eq]
  split_ifs <;> simp

/-- **Unweighted box bound**: `∑_{x ∈ S} |Π^{(N)}_{p,Λ_n}(0, x)| ≤ (A β_d)^{max(N,1)}`. -/
theorem lzd_boxBound (hT : lzd_BoxTauLe d) {K A : ℝ} (hS : lzd_ZdDiagramSums d K A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8)
    (h3 : lsb_f3 d p ≤ K) (n N : ℕ) (S : Finset (Site d)) :
    ∑ x ∈ S, |lbc_PiBox d p n N x| ≤ (A * lbc_beta d) ^ max N 1 := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hS' := hS p hp0 hp h1 h2 h3 n
  have hA := lzd_sum_PiBox_le p n N (fun _ => 1) (fun _ => zero_le_one) S
  have hB := lzd_box_weighted_le hT hp0 hp1 n N (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hA hB
  refine hA.trans (hB.trans ?_)
  rcases N with _ | N
  · simpa using hS'.1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show max (N + 1) 1 = N + 1 by omega]
    exact (hS'.2.2 N).1

/-- **Weighted box bound**: `∑_{x ∈ S} (1 - cos k·x) |Π^{(N)}_{p,Λ_n}(0, x)| ≤
(A β_d)^{max(N-1,1)} (1 - D̂(k))`. -/
theorem lzd_boxBound_cos (hT : lzd_BoxTauLe d) {K A : ℝ} (hS : lzd_ZdDiagramSums d K A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : htc_bootF d p ≤ 8)
    (h3 : lsb_f3 d p ≤ K) (n N : ℕ) (k : Fin d → ℝ) (S : Finset (Site d)) :
    ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_PiBox d p n N x| ≤
      (A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hS' := hS p hp0 hp h1 h2 h3 n
  have hw := lzd_one_sub_cos_nonneg (d := d) k
  refine (lzd_sum_PiBox_le p n N _ hw S).trans
    ((lzd_box_weighted_le hT hp0 hp1 n N _ hw).trans ?_)
  rcases N with _ | N
  · simpa using hS'.2.1 k
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact (hS'.2.2 N).2 k

/-! ## E. Passing to the box limit -/

/-- Uniform bounds on finite sums pass to pointwise limits. -/
theorem lzd_le_of_tendsto {f : ℕ → Site d → ℝ} {g : Site d → ℝ} (w : Site d → ℝ)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (S : Finset (Site d)) {B : ℝ}
    (hB : ∀ n, ∑ x ∈ S, w x * |f n x| ≤ B) : ∑ x ∈ S, w x * |g x| ≤ B := by
  have hlim : Tendsto (fun n => ∑ x ∈ S, w x * |f n x|) atTop (𝓝 (∑ x ∈ S, w x * |g x|)) :=
    tendsto_finsetSum S fun x _ => (hf x).abs.const_mul (w x)
  exact le_of_tendsto' hlim hB

/-- **`lbc_DiagramBounds` from box convergence, `lzd_BoxTauLe` and `lzd_ZdDiagramSums`.** -/
theorem lzd_diagramBounds {K A : ℝ}
    (hconv : ∀ p : ℝ, 0 ≤ p → p < pc d → ∀ N x,
      Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x)))
    (hT : lzd_BoxTauLe d) (hS : lzd_ZdDiagramSums d K A) : lbc_DiagramBounds d K A := by
  intro p hp0 hp h1 h2 h3 N
  refine ⟨fun S => ?_, fun k S => ?_⟩
  · have := lzd_le_of_tendsto (fun _ => 1) (hconv p hp0 hp N) S
      (fun n => by simpa using lzd_boxBound hT hS hp0 hp h1 h2 h3 n N S)
    simpa using this
  · exact lzd_le_of_tendsto (fun x => 1 - Real.cos (htc_dot k x)) (hconv p hp0 hp N) S
      (fun n => lzd_boxBound_cos hT hS hp0 hp h1 h2 h3 n N k S)

/-- **`lbc_DiagramBounds` from `lbc_BoxLimit`, `lzd_BoxTauLe` and `lzd_ZdDiagramSums`.** -/
theorem lzd_diagramBounds_of_boxLimit {K A : ℝ} (hL : lbc_BoxLimit d) (hT : lzd_BoxTauLe d)
    (hS : lzd_ZdDiagramSums d K A) : lbc_DiagramBounds d K A :=
  lzd_diagramBounds (fun p hp0 hp => (hL p hp0 hp).1) hT hS

/-- **The P37 target with `lbc_DiagramBounds` replaced by the two narrower `Prop`s.** If, for one
`K > 0` and one `A ≥ 0`, `lbc_BoxLimit d`, `lzd_BoxTauLe d`, `lzd_ZdDiagramSums d K A` and
`lbc_F3Improvement d K` hold for all `d ≥ d₀`, then `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d`. -/
theorem lzd_triangleCondition {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lzd_ZdDiagramSums d K A ∧
      lbc_F3Improvement d K) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d :=
  lbc_triangleCondition hK hA fun d hd =>
    have hd' := h d hd
    ⟨hd'.1, lzd_diagramBounds_of_boxLimit hd'.1 hd'.2.1 hd'.2.2.1, hd'.2.2.2⟩

end StatMech.Percolation
