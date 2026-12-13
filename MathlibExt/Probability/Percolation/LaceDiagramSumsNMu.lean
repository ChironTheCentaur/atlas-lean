/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceF3Mu

/-!
# Lace expansion, P37-G3e: the `N`-step diagram `Prop` is refuted by its own bootstrap

Packet P37-G3e asked for a proof of `lz2_DiagramSumsNMu d K A`, the last named `Prop` of the
`μ`-weighted capstone `lfm_highDimPercolation`. This file shows that the **unweighted** half of
that `Prop` is **false** for every `d` at which the capstone would use it, so the `Prop` cannot be
discharged and the capstone's hypothesis is never satisfied.

## The mechanism: a bridge in the middle-copy kernel

The second term of P37-D's middle-copy kernel
`lzd_mid t w u y' y = ∑_m [t(w,m) t(m,y') t(y',u) t(m,y) + t(w,y') t(y',m) t(m,u) t(m,y)]`
joins the previous copies (through `w` and `y'`) to the later ones (through `u` and `y`) by the
single line `t(y', m)`. In the composed diagram `∑_x top(H_N^{(x)})(0)` this line is a **bridge**:
summing its far end over the box produces `∑_{m ∈ Λ_n} τ_p(0, m)`, i.e. `χ(p)`, which is not
bounded as `p ↑ p_c`. Hara–Slade avoid this because their middle event `E'(w, u; A)` forces the
point of `A` to be *doubly* connected to `u`, which closes a loop; P37-D bounded `E'` by the
weaker `{w ↔ u through A}` (`LaceDiagramBoundsInduction.lean`, notes), which drops that loop.

Concretely, collapsing every other line (`u = z = y = 0` in the first copy, `u = y = s = x = m` in
the others) gives, for every box `Λ_n` and every `p ∈ [0, 1]`,
`∑_x top(H_1^{(x)})(0) ≥ p⁴ ∑_{m ∈ Λ_n, m + e₀ ∈ Λ_n} τ_p(0, m)` (`lgn_sum_top_H1_ge`).

## What is proved

* `lgn_adj_add_single`, `lgn_boxQ_adj`, `lgn_p_le_t`: nearest-neighbour bonds of the box carry
  `q = p`, and `τ_p(a, b) ≥ p` across such a bond (under `lzd_BoxTauLe`).
* `lgn_top_ge`, `lgn_T_ge`, `lgn_H0_ge`: single-term lower bounds for the three diagram pieces
  (any finite site set).
* `lgn_sum_top_H1_ge`: the `χ` lower bound above.
* `lgn_chi_le`: the first conjunct of `lz2_DiagramSumsNMu` at `N = 1` gives
  `χ(p) ≤ (A β_d)² / p⁴` for every `0 < p < p_c` at which the bootstrap hypotheses hold.
* **`lgn_not_diagramSumsNMu`**: for `d ≥ 32`, `K ≥ 8000`, `A ≥ 288 + 256 K lwm_Q` and
  `A β_d ≤ 1/64` (the regime of `lfm_triangleCondition`), `lbc_BoxLimit d` and `lzd_BoxTauLe d`
  imply `¬ lz2_DiagramSumsNMu d K A`. The hypotheses of the `Prop` hold on all of `[0, p_c)`
  by the bootstrap it feeds (`lbm_bootstrap_closes` via `lfm_laceInputMu`), and `χ → ∞` at
  `p_c` (`tri_chiBlowsUp`).
* **`lgn_lfm_hyp_false`**: the hypothesis of `lfm_triangleCondition` (and so of
  `lfm_highDimPercolation`) is unsatisfiable for every `d₀`.

## Scope

No new named `Prop`. The refutation uses only the unweighted half at `N = 1`; the `N = 0` half
(P37-C, `lzs_bubble`) is unaffected. The older `lzs_DiagramSumsN` and `lzd_ZdDiagramSums(_abs)`
have the same unweighted conjunct and fall with it. The fix is upstream: a middle-copy bound
that keeps the Hara–Slade double connection `y' ⇔ u`.
-/

@[expose] public section

noncomputable section

namespace StatMech.Percolation

open StatMech.Lattice Filter Topology Finset

/-! ## A. Single-term lower bounds for the diagram pieces -/

section Pieces

variable {V : Type*} [Fintype V]

theorem lgn_le_sum {f : V → ℝ} (h : ∀ i, 0 ≤ f i) (i : V) : f i ≤ ∑ j, f j :=
  single_le_sum (fun j _ => h j) (mem_univ i)

variable {q : Sym2 V → ℝ} {t : V → V → ℝ}

omit [Fintype V] in
theorem lgn_mul4_nonneg (ht : ∀ a b, 0 ≤ t a b) (a b c e f g h k : V) :
    0 ≤ t a b * t c e * t f g * t h k :=
  mul_nonneg (mul_nonneg (mul_nonneg (ht _ _) (ht _ _)) (ht _ _)) (ht _ _)

/-- `top h o ≥ q_{o v₀} h(v₀, o) t(o,o)⁴`: the term `u = z = y = o`. -/
theorem lgn_top_ge (hq : ∀ e, 0 ≤ q e) (ht : ∀ a b, 0 ≤ t a b) {h : V → V → ℝ}
    (hh : ∀ a b, 0 ≤ h a b) (o v₀ : V) :
    q s(o, v₀) * (h v₀ o * (t o o * t o o * t o o * t o o)) ≤ lzd_top q t h o := by
  have hZ : ∀ u y, 0 ≤ ∑ z, t o u * t o z * t z u * t z y := fun u y =>
    sum_nonneg fun z _ => lgn_mul4_nonneg ht _ _ _ _ _ _ _ _
  have hY : ∀ u v, 0 ≤ ∑ y, h v y * ∑ z, t o u * t o z * t z u * t z y := fun u v =>
    sum_nonneg fun y _ => mul_nonneg (hh _ _) (hZ _ _)
  have hV : ∀ u, 0 ≤ ∑ v, q s(u, v) * ∑ y, h v y * ∑ z, t o u * t o z * t z u * t z y :=
    fun u => sum_nonneg fun v _ => mul_nonneg (hq _) (hY _ _)
  unfold lzd_top
  refine le_trans ?_ (lgn_le_sum hV o)
  refine le_trans ?_ (lgn_le_sum (fun v => mul_nonneg (hq _) (hY o v)) v₀)
  refine mul_le_mul_of_nonneg_left ?_ (hq _)
  refine le_trans ?_ (lgn_le_sum (fun y => mul_nonneg (hh _ _) (hZ o y)) o)
  refine mul_le_mul_of_nonneg_left ?_ (hh _ _)
  exact lgn_le_sum (f := fun z => t o o * t o z * t z o * t z o)
    (fun z => lgn_mul4_nonneg ht _ _ _ _ _ _ _ _) o

/-- `top h o ≥ 0`. -/
theorem lgn_top_nonneg (hq : ∀ e, 0 ≤ q e) (ht : ∀ a b, 0 ≤ t a b) {h : V → V → ℝ}
    (hh : ∀ a b, 0 ≤ h a b) (o : V) : 0 ≤ lzd_top q t h o :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _)
    (sum_nonneg fun _ _ => mul_nonneg (hh _ _)
      (sum_nonneg fun _ _ => lgn_mul4_nonneg ht _ _ _ _ _ _ _ _))

/-- `(T h)(w, y') ≥ q_{uv} h(v, y) t(w,y') t(y',m) t(m,u) t(m,y)`: one term of the second
summand of `lzd_mid`, the one with the bridge `t(y', m)`. -/
theorem lgn_T_ge (hq : ∀ e, 0 ≤ q e) (ht : ∀ a b, 0 ≤ t a b) {h : V → V → ℝ}
    (hh : ∀ a b, 0 ≤ h a b) (w y' u v y m : V) :
    q s(u, v) * (h v y * (t w y' * t y' m * t m u * t m y)) ≤ lzd_T q t h w y' := by
  have hmid : ∀ u y, 0 ≤ lzd_mid t w u y' y := fun u y => lzd_mid_nonneg ht _ _ _ _
  have hY : ∀ u v, 0 ≤ ∑ y, h v y * lzd_mid t w u y' y := fun u v =>
    sum_nonneg fun y _ => mul_nonneg (hh _ _) (hmid _ _)
  have hV : ∀ u, 0 ≤ ∑ v, q s(u, v) * ∑ y, h v y * lzd_mid t w u y' y :=
    fun u => sum_nonneg fun v _ => mul_nonneg (hq _) (hY _ _)
  unfold lzd_T
  refine le_trans ?_ (lgn_le_sum hV u)
  refine le_trans ?_ (lgn_le_sum (fun v => mul_nonneg (hq _) (hY u v)) v)
  refine mul_le_mul_of_nonneg_left ?_ (hq _)
  refine le_trans ?_ (lgn_le_sum (fun y => mul_nonneg (hh _ _) (hmid u y)) y)
  refine mul_le_mul_of_nonneg_left ?_ (hh _ _)
  unfold lzd_mid
  refine le_trans ?_ (lgn_le_sum (fun m => add_nonneg (lgn_mul4_nonneg ht _ _ _ _ _ _ _ _)
    (lgn_mul4_nonneg ht _ _ _ _ _ _ _ _)) m)
  exact le_add_of_nonneg_left (lgn_mul4_nonneg ht _ _ _ _ _ _ _ _)

/-- `H₀^{(x)}(v, y) ≥ t(v,s) t(s,y) t(s,x) t(y,x)`. -/
theorem lgn_H0_ge (ht : ∀ a b, 0 ≤ t a b) (x v y s : V) :
    t v s * t s y * t s x * t y x ≤ lzd_H0 t x v y :=
  lgn_le_sum (f := fun s => t v s * t s y * t s x * t y x)
    (fun _ => lgn_mul4_nonneg ht _ _ _ _ _ _ _ _) s

end Pieces

/-! ## B. The box: bonds and single-bond connections -/

variable {d : ℕ}

theorem lgn_adj_add_single (x : Site d) (i : Fin d) :
    (hypercubicLattice d).Adj x (x + (Pi.single i (1 : ℤ) : Site d)) := by
  rw [hypercubicLattice_adj]
  have h : ∀ j, (x j - (x + (Pi.single i (1 : ℤ) : Site d)) j).natAbs = if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp_rw [h]
  simp

theorem lgn_boxQ_adj {n : ℕ} (p : ℝ) {a b : lbc_Box d n}
    (h : (hypercubicLattice d).Adj a.1 b.1) : lbc_boxQ d n p s(a, b) = p := by
  have hm : s(a, b) ∈ (lbc_boxGraph d n).edgeSet := (SimpleGraph.mem_edgeSet _).2 h
  unfold lbc_boxQ lei_graphQ
  simp only [hm, ↓reduceIte]

theorem lgn_t_self {n : ℕ} {p : ℝ} (hp1 : p ≤ 1) (a : lbc_Box d n) : lzd_t d p n a a = 1 :=
  tri_conn_self hp1 _

/-- Across a nearest-neighbour bond of the box, `τ_p(a, b) ≥ p` (under `lzd_BoxTauLe`). -/
theorem lgn_p_le_t (hT : lzd_BoxTauLe d) {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {a b : lbc_Box d n} (h : (hypercubicLattice d).Adj a.1 b.1) : p ≤ lzd_t d p n a b := by
  have hq := lzd_boxQ_mem (d := d) n hp0 hp1
  have hab : a ≠ b := fun hab => h.ne (congrArg Subtype.val hab)
  refine le_trans ?_ (hT n p hp0 hp1 a b)
  calc p = lbc_boxQ d n p s(a, b) := (lgn_boxQ_adj p h).symm
    _ = lei_E (lbc_boxQ d n p) (fun ω => lei_ind (ω s(a, b) = true)) := (lei_E_bond _ _).symm
    _ ≤ lei_tau (lbc_boxQ d n p) a b := ?_
  unfold lei_tau lei_P
  refine lei_E_le hq fun ω => ?_
  change lei_ind (ω s(a, b) = true) ≤ lei_ind (lei_conn ω a b)
  by_cases hω : ω s(a, b) = true
  · have hc : lei_conn ω a b := Relation.ReflTransGen.single
      (show lei_step ω ∅ a b from ⟨Set.notMem_empty a, Set.notMem_empty b, hab, hω⟩)
    rw [lei_ind_pos hω, lei_ind_pos hc]
  · rw [lei_ind_neg hω]; exact lei_ind_nonneg _

/-! ## C. The `χ` lower bound -/

/-- **The bridge.** For a site `m` with `m + e_i ∈ Λ_n` and `e_i ∈ Λ_n`:
`top(H_1^{(m)})(0) ≥ p⁴ τ_p(0, m)`. -/
theorem lgn_top_H1_ge (hT : lzd_BoxTauLe d) {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin d) (m v₀ v : lbc_Box d n) (h0 : v₀.1 = Pi.single i 1)
    (hv : v.1 = m.1 + Pi.single i 1) :
    p ^ 4 * tri_conn d p 0 m.1 ≤
      lzd_top (lbc_boxQ d n p) (lzd_t d p n)
        (lzd_H (lbc_boxQ d n p) (lzd_t d p n) m 1) (lzd_o d n) := by
  set q := lbc_boxQ d n p
  set t := lzd_t d p n
  set o := lzd_o d n
  have hq : ∀ e, 0 ≤ q e := fun e => (lzd_boxQ_mem n hp0 hp1 e).1
  have hq' : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := lzd_boxQ_mem n hp0 hp1
  have ht : ∀ a b, 0 ≤ t a b := lzd_t_nonneg p n
  have hself : ∀ a, t a a = 1 := lgn_t_self hp1
  have hadj0 : (hypercubicLattice d).Adj o.1 v₀.1 := by
    have := lgn_adj_add_single (0 : Site d) i
    rwa [zero_add, ← h0] at this
  have hadj : (hypercubicLattice d).Adj m.1 v.1 := by
    rw [hv]; exact lgn_adj_add_single m.1 i
  have hq0 : q s(o, v₀) = p := lgn_boxQ_adj p hadj0
  have hqm : q s(m, v) = p := lgn_boxQ_adj p hadj
  have ha : p ≤ t v₀ o := lgn_p_le_t hT hp0 hp1 hadj0.symm
  have hb : p ≤ t v m := lgn_p_le_t hT hp0 hp1 hadj.symm
  have hc : t o m = tri_conn d p 0 m.1 := rfl
  have hH0 := lzd_H0_nonneg ht m
  have A1 := lgn_top_ge hq ht (lzd_H_nonneg hq' ht m 1) o v₀
  have A2 := lgn_T_ge hq ht hH0 v₀ o m v m m
  have A3 := lgn_H0_ge ht m v m m
  simp only [hself, mul_one, hq0, hqm] at A1 A2 A3
  change p * lzd_T q t (lzd_H0 t m) v₀ o ≤ _ at A1
  rw [← hc]
  have h0p := hp0
  have hc0 := ht o m
  have hav := ht v₀ o
  calc p ^ 4 * t o m = p * (p * (p * (p * t o m))) := by ring
    _ ≤ p * (p * (t v m * (t v₀ o * t o m))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp0) hp0
        exact mul_le_mul hb (mul_le_mul_of_nonneg_right ha hc0) (by positivity)
          (ht _ _)
    _ ≤ p * (p * (lzd_H0 t m v m * (t v₀ o * t o m))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp0) hp0
        exact mul_le_mul_of_nonneg_right A3 (mul_nonneg hav hc0)
    _ ≤ p * lzd_T q t (lzd_H0 t m) v₀ o := mul_le_mul_of_nonneg_left A2 hp0
    _ ≤ _ := A1

open Classical in
/-- **`χ` lower bound for the `N = 1` diagram sum.** For `d > 0`, `n ≥ 1` and `p ∈ [0, 1]`, with
`e₀ = Pi.single ⟨0, hd⟩ 1`:
`p⁴ ∑_{m ∈ Λ_n, m + e₀ ∈ Λ_n} τ_p(0, m) ≤ ∑_x top(H_1^{(x)})(0)`. -/
theorem lgn_sum_top_H1_ge (hd : 0 < d) (hT : lzd_BoxTauLe d) {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 4 * ∑ m : lbc_Box d n, (if m.1 + Pi.single ⟨0, hd⟩ 1 ∈ box d n then
        tri_conn d p 0 m.1 else 0) ≤
      ∑ x : lbc_Box d n, lzd_top (lbc_boxQ d n p) (lzd_t d p n)
        (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x 1) (lzd_o d n) := by
  classical
  set i : Fin d := ⟨0, hd⟩
  have hq : ∀ e, 0 ≤ lbc_boxQ d n p e := fun e => (lzd_boxQ_mem n hp0 hp1 e).1
  have hq' := lzd_boxQ_mem (d := d) n hp0 hp1
  have ht : ∀ a b, 0 ≤ lzd_t d p n a b := lzd_t_nonneg p n
  have hv₀ : (Pi.single i (1 : ℤ) : Site d) ∈ box d n := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hn
    · simp [hj]
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  split_ifs with hm
  · exact lgn_top_H1_ge hT hp0 hp1 i m ⟨_, hv₀⟩ ⟨_, hm⟩ rfl rfl
  · rw [mul_zero]
    exact lgn_top_nonneg hq ht (lzd_H_nonneg hq' ht m 1) _

/-! ## D. The refutation -/

/-- **`χ` from the `N = 1` diagram sums.** If the first conjunct of `lz2_DiagramSumsNMu d K A`
holds at `p ∈ (0, p_c)` (with the bootstrap hypotheses), then `χ(p) ≤ (A β_d)² / p⁴`. -/
theorem lgn_chi_le (hd : 0 < d) (hT : lzd_BoxTauLe d) {K A p : ℝ} (hp0 : 0 < p)
    (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (h3 : lsb_f3 d p ≤ K)
    (hDN : lz2_DiagramSumsNMu d K A) : tri_chi d p ≤ (A * lbc_beta d) ^ 2 / p ^ 4 := by
  classical
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hp4 : 0 < p ^ 4 := by positivity
  set e : Site d := Pi.single ⟨0, hd⟩ 1
  have hbox : ∀ n : ℕ, 1 ≤ n → p ^ 4 * ∑ m : lbc_Box d n,
      (if m.1 + e ∈ box d n then tri_conn d p 0 m.1 else 0) ≤ (A * lbc_beta d) ^ 2 := by
    intro n hn
    have hU := (hDN p hp0.le hp h1 h2 h3 n 1).1
    exact (lgn_sum_top_H1_ge hd hT hn hp0.le hp1).trans hU
  unfold tri_chi
  refine tsum_le_of_sum_le' (by positivity) fun F => ?_
  set n : ℕ := (∑ x ∈ F, ∑ i, (x i).natAbs) + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 _
  have hcoord : ∀ x ∈ F, ∀ i, (x i).natAbs + 1 ≤ n := fun x hx i => by
    have h1' : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
      single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2' : ∑ j, (x j).natAbs ≤ ∑ y ∈ F, ∑ j, (y j).natAbs :=
      single_le_sum (f := fun y => ∑ j, (y j).natAbs) (fun _ _ => Nat.zero_le _) hx
    omega
  have hmem : ∀ x ∈ F, x ∈ box d n ∧ x + e ∈ box d n := fun x hx => by
    refine ⟨fun i => by have := hcoord x hx i; omega, fun i => ?_⟩
    have := hcoord x hx i
    have he : (e i).natAbs ≤ 1 := by
      simp only [e, Pi.single_apply]
      split_ifs <;> simp
    have : ((x + e) i).natAbs ≤ (x i).natAbs + (e i).natAbs := by
      rw [Pi.add_apply]; exact Int.natAbs_add_le _ _
    omega
  set g : lbc_Box d n → ℝ := fun m => if m.1 + e ∈ box d n then tri_conn d p 0 m.1 else 0
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    simp only [g]; split_ifs
    · exact tri_conn_nonneg d p _ _
    · exact le_rfl
  have hF : ∑ x ∈ F, tri_conn d p (origin d) x =
      ∑ x ∈ F, (if hx : x ∈ box d n then g ⟨x, hx⟩ else 0) := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := hmem x hx
    simp only [hx1, ↓reduceDIte, g, hx2, ↓reduceIte]
    rfl
  rw [hF, le_div_iff₀ hp4, mul_comm]
  calc p ^ 4 * ∑ x ∈ F, (if hx : x ∈ box d n then g ⟨x, hx⟩ else 0) ≤ p ^ 4 * ∑ m, g m :=
        mul_le_mul_of_nonneg_left (lzd_sum_dite_le g hg0 F) hp4.le
    _ ≤ _ := hbox n hn

/-- **`lz2_DiagramSumsNMu` is false in the capstone's regime.** For `d ≥ 32`, `K ≥ 8000`,
`A ≥ 288 + 256 K lwm_Q` and `A β_d ≤ 1/64`, the box limit and the box comparison exclude the
`N`-step diagram `Prop`: through `lfm_laceInputMu` and `lbm_bootstrap_closes` it would put every
`p < p_c` under its own hypotheses, so `χ(p) ≤ (A β_d)² / p⁴` on `(0, p_c)` (`lgn_chi_le`),
against `χ(p) → ∞` as `p ↑ p_c` (`tri_chiBlowsUp`). -/
theorem lgn_not_diagramSumsNMu (hd : 32 ≤ d) {K A : ℝ} (hK : 8000 ≤ K)
    (hA : 288 + 256 * K * lwm_Q ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64) (hL : lbc_BoxLimit d)
    (hT : lzd_BoxTauLe d) : ¬ lz2_DiagramSumsNMu d K A := by
  intro hDN
  have hd0 : 0 < d := by omega
  have hKQ : 0 ≤ 256 * K * lwm_Q := mul_nonneg (by linarith) lwm_Q_nonneg
  have hA256 : 256 ≤ A := by linarith
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  have hboot := lbm_bootstrap_closes hd0 hK0
    (lfm_laceInputMu (by omega) hA256 hsmall hK hL hT (lwm_weightedBubbleMu hd hA) hDN)
  set C : ℝ := (A * lbc_beta d) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hchi : ∀ p : ℝ, 0 < p → p < pc d → tri_chi d p ≤ C / p ^ 4 := fun p hp0 hp => by
    obtain ⟨h1, h2, h3⟩ := hboot p hp0.le hp
    exact lgn_chi_le hd0 hT hp0 hp (h1.trans (by norm_num)) (h2.trans (by norm_num))
      (h3.trans (by linarith)) hDN
  set P : ℝ := (pc d : ℝ)
  have hP : 0 < P := by exact_mod_cast pc_pos hd0
  have hB : Tendsto (tri_chi d) (𝓝[<] P) atTop := tri_chiBlowsUp (by omega)
  have ev1 : ∀ᶠ p in 𝓝[<] P, C / (P / 2) ^ 4 + 1 ≤ tri_chi d p :=
    hB.eventually_ge_atTop _
  have ev2 : ∀ᶠ p in 𝓝[<] P, P / 2 < p :=
    Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
  have ev3 : ∀ᶠ p in 𝓝[<] P, p < P := eventually_nhdsWithin_of_forall fun x hx => hx
  obtain ⟨p, hp1, hp2, hp3⟩ := (ev1.and (ev2.and ev3)).exists
  have hp0 : 0 < p := by linarith
  have hle := hchi p hp0 hp3
  have hmono : C / p ^ 4 ≤ C / (P / 2) ^ 4 :=
    div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (by linarith) hp2.le 4)
  linarith

/-- **The hypothesis of `lfm_triangleCondition` is never satisfied.** For `K ≥ 8000` and
`A ≥ 288 + 256 K lwm_Q`, no `d₀` has `lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lz2_DiagramSumsNMu d K A`
for all `d ≥ d₀`. -/
theorem lgn_lfm_hyp_false {K A : ℝ} (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A)
    (d₀ : ℕ) :
    ¬ ∀ d ≥ d₀, lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lz2_DiagramSumsNMu d K A := by
  intro h
  have hKQ : 0 ≤ 256 * K * lwm_Q := mul_nonneg (by linarith) lwm_Q_nonneg
  have hA0 : 0 ≤ A := by linarith
  set C := lsb_C 1 2 + lsb_C 1 3
  set d := max d₀ (max 32 ⌈64 * A * C⌉₊)
  have hd₀ : d₀ ≤ d := le_max_left _ _
  have h32 : 32 ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hceil : ⌈64 * A * C⌉₊ ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAC : 64 * A * C ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hsmall : A * lbc_beta d ≤ 1 / 64 := by
    have hb := lbc_beta_le (show 24 ≤ d by omega)
    calc A * lbc_beta d ≤ A * (C / d) := mul_le_mul_of_nonneg_left hb hA0
      _ = A * C / d := by ring
      _ ≤ 1 / 64 := by rw [div_le_iff₀ hdpos]; linarith
  obtain ⟨hL, hT, hS⟩ := h d hd₀
  exact lgn_not_diagramSumsNMu h32 hK hA hsmall hL hT hS

/-- **The `μ`-weighted lace `Prop`s are inconsistent for large `d`**: the hypothesis of
`lfm_highDimPercolation` is never satisfied. -/
theorem lgn_lacePropsMu_false {K A : ℝ} (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A)
    (d₀ : ℕ) : ¬ ∀ d ≥ d₀, lfm_LacePropsMu d K A := fun h =>
  lgn_lfm_hyp_false hK hA (max d₀ 1) fun d hd => by
    obtain ⟨hC, hX, hT, hS⟩ := h d (le_trans (le_max_left _ _) hd)
    exact ⟨lbx_boxLimit (by omega) hC hX, hT, hS⟩

end StatMech.Percolation
