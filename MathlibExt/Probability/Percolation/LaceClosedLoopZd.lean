/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceF3Mu
public import MathlibExt.Probability.Percolation.LaceClosedLoopDiagrams
public import MathlibExt.Probability.Percolation.LaceBoxLimitProof

/-!
# The closed-loop diagram sums on `ℤ^d` and the re-wired `μ` capstone

`LaceDiagramSumsNMu.lean` (P37-G3e) proves that `lz2_DiagramSumsNMu`, the last named `Prop` of
the `μ_p`-weighted route (`lfm_highDimPercolation`), is false: P37-D's middle kernel `lzd_mid`
has a bridge. `LaceClosedLoopDiagrams.lean` bounds the middle copies by the closed-loop kernel
`ldc_mid` instead. This file carries the new kernel through the `ℤ^d` layer and re-states the
diagram `Prop` and every consumer on it.

## What is proved

* `lcz_mid`, `lcz_T`, `lcz_H`: `ldc_mid`, `ldc_T`, `ldc_H` with a kernel `t` in place of `τ`;
  monotone in `t ≥ τ` (`lcz_mid_mono`, `lcz_T_mono`, `lcz_H_mono`), and
  `lcz_Pi_succ_le`: `Π^{(N+1)}(o, x) ≤ lzd_top q t (lcz_H q t x N) o` on every finite site set.
* `lcz_box_weighted_le`, `lcz_boxBound(_cos)`, `lcz_diagAtW`: the box coefficients, and then the
  box limit `lbc_Pi`, obey the diagram bounds `lbm_DiagAtW` under the closed-loop sums
  `lcz_ZdSumsAtW` (P37-G3b's `lbm_ZdSumsAtW` with `lcz_H` in place of `lzd_H`).
* **New named `Prop`** `lcz_DiagramSumsNMu d K A`: `lz2_DiagramSumsNMu` with the closed-loop
  iterated kernel `lcz_H`. Its diagrams have no bridge (P37-G3f bridge test, `N ≤ 3`).
* Re-wired consumers: `lcz_diagAtMu` (for `lbm_diagAtMu`), `lcz_laceInputMu` (for
  `lfm_laceInputMu`), `lcz_triangleCondition` (for `lfm_triangleCondition`) and the capstone
  `lcz_highDimPercolation` (for `lfm_highDimPercolation`): mean-field exponents for large `d`
  from box convergence, the `x`-space identity, `lzd_BoxTauLe` and `lcz_DiagramSumsNMu`.
* `lcz_highDimPercolation_of_diagramSums`: the same with box convergence, the `x`-space identity
  (P37-G2, `lbp_boxLimit`) and `lzd_BoxTauLe` (P37-G1, `lbm_boxTauLe`) discharged, so the
  mean-field exponents for large `d` rest on `lcz_DiagramSumsNMu` alone.

## Not done here

* `lcz_DiagramSumsNMu` itself (P37-H2 unweighted, P37-H3 weighted) is **not** proved.
* The bridge test is structural (no bridge in the composed graph); it is evidence that the
  `χ(p)` lower bound of P37-G3e does not transfer, not a proof of the `Prop`.

## References

* T. Hara and G. Slade, Comm. Math. Phys. 128 (1990), 333–391.
* G. Slade, *The lace expansion and its applications*, LNM 1879 (2006), Ch. 4–5.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. The closed-loop diagrams with a general kernel -/

section Kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {q : Sym2 V → ℝ} {t : V → V → ℝ}

/-- The four six-line products `ldc_mid4` with the kernel `t` in place of `τ`. -/
def lcz_mid4 (t : V → V → ℝ) (w u y' y s m : V) : ℝ :=
  t w m * t m s * t s y' * t y' u * t s u * t m y +
    t w s * t s m * t m y' * t y' u * t s u * t m y +
    t w s * t s y' * t y' m * t m u * t s u * t m y +
    t w s * t s y' * t y' u * t s m * t m u * t m y

/-- The closed-loop middle kernel `ldc_mid` with the kernel `t` in place of `τ`. -/
def lcz_mid (t : V → V → ℝ) (w u y' y : V) : ℝ := ∑ s, ∑ m, lcz_mid4 t w u y' y s m

/-- The closed-loop transfer operator `ldc_T` with the kernel `t` in place of `τ`. -/
def lcz_T (q : Sym2 V → ℝ) (t : V → V → ℝ) (h : V → V → ℝ) (w y' : V) : ℝ :=
  ∑ u, ∑ v, q s(u, v) * ∑ y, h v y * lcz_mid t w u y' y

/-- `lcz_H q t x N = (lcz_T q t)^N (lzd_H0 t x)`. -/
def lcz_H (q : Sym2 V → ℝ) (t : V → V → ℝ) (x : V) : ℕ → V → V → ℝ
  | 0 => lzd_H0 t x
  | N + 1 => lcz_T q t (lcz_H q t x N)

theorem lcz_mul6_le {a b c e f g a' b' c' e' f' g' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
    (h4 : e ≤ e') (h5 : f ≤ f') (h6 : g ≤ g') :
    a * b * c * e * f * g ≤ a' * b' * c' * e' * f' * g' := by
  have h4' := lzd_mul4_le ha hb hc he h1 h2 h3 h4
  have hb' : 0 ≤ b' := hb.trans h2
  have hc' : 0 ≤ c' := hc.trans h3
  have he' : 0 ≤ e' := he.trans h4
  have ha' : 0 ≤ a' := ha.trans h1
  have hf' : 0 ≤ f' := hf.trans h5
  have h4n : 0 ≤ a' * b' * c' * e' := by positivity
  exact mul_le_mul (mul_le_mul h4' h5 hf h4n) h6 hg (by positivity)

omit [Fintype V] [DecidableEq V] in
theorem lcz_mid4_nonneg (ht : ∀ a b, 0 ≤ t a b) (w u y' y s m : V) :
    0 ≤ lcz_mid4 t w u y' y s m := by
  unfold lcz_mid4
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> (repeat' apply mul_nonneg) <;>
    exact ht _ _

omit [DecidableEq V] in
theorem lcz_mid_nonneg (ht : ∀ a b, 0 ≤ t a b) (w u y' y : V) : 0 ≤ lcz_mid t w u y' y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => lcz_mid4_nonneg ht _ _ _ _ _ _

omit [DecidableEq V] in
theorem lcz_T_nonneg (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ht : ∀ a b, 0 ≤ t a b) {h : V → V → ℝ}
    (hh : ∀ v y, 0 ≤ h v y) (w y' : V) : 0 ≤ lcz_T q t h w y' :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hq _).1
    (sum_nonneg fun _ _ => mul_nonneg (hh _ _) (lcz_mid_nonneg ht _ _ _ _))

omit [DecidableEq V] in
theorem lcz_H_nonneg (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ht : ∀ a b, 0 ≤ t a b) (x : V) :
    ∀ N v y, 0 ≤ lcz_H q t x N v y
  | 0, v, y => lzd_H0_nonneg ht x v y
  | N + 1, v, y => lcz_T_nonneg hq ht (lcz_H_nonneg hq ht x N) v y

/-- `ldc_mid ≤ lcz_mid t` for a kernel `t ≥ τ`. -/
theorem lcz_mid_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (w u y' y : V) : ldc_mid q w u y' y ≤ lcz_mid t w u y' y := by
  have h0 := ldz_tau_nonneg hq
  refine sum_le_sum fun s _ => sum_le_sum fun m _ => ?_
  unfold ldc_mid4 lcz_mid4
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;>
    exact lcz_mul6_le (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (hle _ _) (hle _ _)
      (hle _ _) (hle _ _) (hle _ _) (hle _ _)

/-- `ldc_T q h ≤ lcz_T q t g` for `0 ≤ h ≤ g` and `t ≥ τ`. -/
theorem lcz_T_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    {h g : V → V → ℝ} (hh : ∀ v y, 0 ≤ h v y)
    (hhg : ∀ v y, h v y ≤ g v y) (w y' : V) : ldc_T q h w y' ≤ lcz_T q t g w y' :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul (hhg _ _) (lcz_mid_mono hq hle _ _ _ _)
      (ldc_mid_nonneg hq _ _ _ _) ((hh _ _).trans (hhg _ _))) (hq _).1

/-- `ldc_H ≤ lcz_H q t x N` for a kernel `t ≥ τ`. -/
theorem lcz_H_mono (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (x : V) : ∀ N v y, ldc_H q x N v y ≤ lcz_H q t x N v y
  | 0, v, y => lzd_H0_mono hq hle x v y
  | N + 1, v, y => lcz_T_mono hq hle (ldc_H_nonneg hq x N) (lcz_H_mono hq hle x N) v y

/-- **`N ≥ 1`, closed loop**: `0 ≤ Π^{(N+1)}(o, x) ≤ lzd_top q t (lcz_H q t x N) o` for every
kernel `t ≥ τ`. -/
theorem lcz_Pi_succ_le (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hle : ∀ a b, lei_tau q a b ≤ t a b)
    (o x : V) (N : ℕ) :
    0 ≤ lei_Pi q o x (N + 1) ∧ lei_Pi q o x (N + 1) ≤ lzd_top q t (lcz_H q t x N) o :=
  ⟨lei_Pi_nonneg hq o x N.succ_ne_zero, (ldc_Pi_le hq o x N).trans
    (lzd_top_mono hq hle (ldc_H_nonneg hq x N) (lcz_H_mono hq hle x N) o)⟩

end Kernel

/-! ## B. Box bounds and the box limit -/

variable {d : ℕ}

/-- The box coefficient with a weight `w ≥ 0` on sites, summed over the box, is bounded by the
closed-loop diagram sum. -/
theorem lcz_box_weighted_le (hT : lzd_BoxTauLe d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n N : ℕ) (w : Site d → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x : lbc_Box d n, w x.1 * |lei_Pi (lbc_boxQ d n p) (lzd_o d n) x N| ≤
      if N = 0 then
        ∑ x : lbc_Box d n, w x.1 *
          ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2)
      else
        ∑ x : lbc_Box d n, w x.1 *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x (N - 1)) (lzd_o d n) := by
  have hq := lzd_boxQ_mem (d := d) n hp0 hp1
  have hle : ∀ a b, lei_tau (lbc_boxQ d n p) a b ≤ lzd_t d p n a b := hT n p hp0 hp1
  rcases N with _ | N
  · simp only [↓reduceIte]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw _)
    obtain ⟨h0, h1⟩ := lzd_Pi_zero_le hq hle (lzd_o d n) x
    rw [abs_of_nonneg h0]; exact h1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw _)
    obtain ⟨h0, h1⟩ := lcz_Pi_succ_le hq hle (lzd_o d n) x N
    rw [abs_of_nonneg h0]; exact h1

/-- The closed-loop diagram sums at one `p` with weight `W`: P37-G3b's `lbm_ZdSumsAtW` with
`lcz_H` in place of `lzd_H`. -/
def lcz_ZdSumsAtW (d : ℕ) (p A : ℝ) (W : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ n : ℕ,
    (∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 ≤
        A * lbc_beta d) ∧
    (∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
        ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤
        A * lbc_beta d * W k) ∧
    ∀ N : ℕ,
      (∑ x : lbc_Box d n,
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ (N + 1)) ∧
      ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ max N 1 * W k

/-- Unweighted box bound from the closed-loop sums at `p`. -/
theorem lcz_boxBound (hT : lzd_BoxTauLe d) {p A : ℝ} {W : (Fin d → ℝ) → ℝ}
    (hS : lcz_ZdSumsAtW d p A W) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n N : ℕ)
    (S : Finset (Site d)) :
    ∑ x ∈ S, |lbc_PiBox d p n N x| ≤ (A * lbc_beta d) ^ max N 1 := by
  have hS' := hS n
  have hA := lzd_sum_PiBox_le p n N (fun _ => 1) (fun _ => zero_le_one) S
  have hB := lcz_box_weighted_le hT hp0 hp1 n N (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hA hB
  refine hA.trans (hB.trans ?_)
  rcases N with _ | N
  · simpa using hS'.1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show max (N + 1) 1 = N + 1 by omega]
    exact (hS'.2.2 N).1

/-- Weighted box bound from the closed-loop sums at `p`. -/
theorem lcz_boxBound_cos (hT : lzd_BoxTauLe d) {p A : ℝ} {W : (Fin d → ℝ) → ℝ}
    (hS : lcz_ZdSumsAtW d p A W) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n N : ℕ) (k : Fin d → ℝ)
    (S : Finset (Site d)) :
    ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_PiBox d p n N x| ≤
      (A * lbc_beta d) ^ max (N - 1) 1 * W k := by
  have hS' := hS n
  have hw := lzd_one_sub_cos_nonneg (d := d) k
  refine (lzd_sum_PiBox_le p n N _ hw S).trans
    ((lcz_box_weighted_le hT hp0 hp1 n N _ hw).trans ?_)
  rcases N with _ | N
  · simpa using hS'.2.1 k
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact (hS'.2.2 N).2 k

/-- **The diagram bounds at `p` with weight `W`** from box convergence at `p`, `lzd_BoxTauLe`
and the closed-loop sums at `p`. -/
theorem lcz_diagAtW (hT : lzd_BoxTauLe d) {p A : ℝ} {W : (Fin d → ℝ) → ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hconv : ∀ N x, Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x)))
    (hS : lcz_ZdSumsAtW d p A W) : lbm_DiagAtW d p A W := by
  intro N
  refine ⟨fun S => ?_, fun k S => ?_⟩
  · have := lzd_le_of_tendsto (fun _ => 1) (hconv N) S
      (fun n => by simpa using lcz_boxBound hT hS hp0 hp1 n N S)
    simpa using this
  · exact lzd_le_of_tendsto (fun x => 1 - Real.cos (htc_dot k x)) (hconv N) S
      (fun n => lcz_boxBound_cos hT hS hp0 hp1 n N k S)

/-! ## C. The re-stated `N`-step `Prop` and the re-wired `μ` route -/

/-- **Named `Prop` (re-spec of `lz2_DiagramSumsNMu`): the closed-loop `N`-step diagram sums on
the `μ_p` weight.** Under the bootstrap hypotheses, for every box `Λ_n` and `N`,
`∑_x top(H_N^{(x)})(0) ≤ (A β_d)^{N+1}` and
`∑_x (1 - cos k·x) top(H_N^{(x)})(0) ≤ (A β_d)^{max(N,1)} (1 - μ_p D̂(k))`, with the closed-loop
iterated kernel `lcz_H` evaluated on `τ_p`. Not proved here. -/
def lcz_DiagramSumsNMu (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ n N : ℕ,
      (∑ x : lbc_Box d n,
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ (N + 1)) ∧
      ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lcz_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ max N 1 * (1 - lsb_mu d p * htc_Dhat k)

section Rewire

variable {K A : ℝ}

/-- The closed-loop `μ`-weighted sums at `p` (re-wired `lbm_zdSumsAtMu`). -/
theorem lcz_zdSumsAtMu (hd : 16 ≤ d) (hA : 256 ≤ A)
    (hWB : lz2_WeightedBubbleMu d K A) (hDN : lcz_DiagramSumsNMu d K A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8)
    (h3 : lsb_f3 d p ≤ K) : lcz_ZdSumsAtW d p A (lbm_W d p) := by
  intro n
  refine ⟨?_, fun k => hWB p hp0 hp h1 h2 h3 n k, fun N => hDN p hp0 hp h1 h2 h3 n N⟩
  exact (lzs_bubble hd lz2_firstBond hp0 hp h1 h2 n).trans
    (mul_le_mul_of_nonneg_right hA (lbc_beta_nonneg (by omega)))

/-- **The `μ`-weighted diagram bounds at `p`** from `lbc_BoxLimit`, `lzd_BoxTauLe`, the weighted
bubble and the closed-loop `Prop` (re-wired `lbm_diagAtMu`). -/
theorem lcz_diagAtMu (hd : 16 ≤ d) (hA : 256 ≤ A) (hL : lbc_BoxLimit d)
    (hT : lzd_BoxTauLe d) (hWB : lz2_WeightedBubbleMu d K A) (hDN : lcz_DiagramSumsNMu d K A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8)
    (h3 : lsb_f3 d p ≤ K) : lbm_DiagAtMu d p A :=
  lcz_diagAtW hT hp0 (hp.le.trans (tri_pc_le_one d)) ((hL p hp0 hp).1)
    (lcz_zdSumsAtMu hd hA hWB hDN hp0 hp h1 h2 h3)

/-- **The lace input on the `μ` weight** from the closed-loop `Prop` (re-wired
`lfm_laceInputMu`). -/
theorem lcz_laceInputMu (hd : 16 ≤ d) (hA : 256 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hK : 8000 ≤ K) (hL : lbc_BoxLimit d) (hT : lzd_BoxTauLe d)
    (hWB : lz2_WeightedBubbleMu d K A) (hDN : lcz_DiagramSumsNMu d K A) :
    ltb_LaceInputMu d K := by
  have hd0 : 0 < d := by omega
  have hA0 : 0 ≤ A := by linarith
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA0 (lbc_beta_nonneg hd0)
  have hx : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  refine ⟨lbc_PiHat d, fun p hp0 hp h1 h2 h3 => ?_⟩
  have hDp := lcz_diagAtMu hd hA hL hT hWB hDN hp0 hp h1 h2 h3
  refine ⟨(hL p hp0 hp).2 (fun N => (lbm_PiHatN_bounds hDp N).1) (lbm_summable_PiN hDp hx0 hx),
    fun k => lbm_PiHat_bounds_mu hd0 hDp hp0 hp hx0 hsmall k, ?_⟩
  exact (lfm_f3_le hd0 hA0 hsmall hL hp0 hp h1 hDp).trans (by linarith)

/-- **The P37 target from the closed-loop `Prop`** (re-wired `lfm_triangleCondition`). -/
theorem lcz_triangleCondition (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lcz_DiagramSumsNMu d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  have hKQ : 0 ≤ 256 * K * lwm_Q := mul_nonneg (by linarith) lwm_Q_nonneg
  have hA256 : 256 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  set C := lsb_C 1 2 + lsb_C 1 3
  refine ⟨max d₀ (max 32 ⌈64 * A * C⌉₊), fun d hd => ?_⟩
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have h32 : 32 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hceil : ⌈64 * A * C⌉₊ ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAC : 64 * A * C ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  obtain ⟨hL, hT, hS⟩ := h d hd₀
  have hsmall : A * lbc_beta d ≤ 1 / 64 := by
    have hb := lbc_beta_le (show 24 ≤ d by omega)
    calc A * lbc_beta d ≤ A * (C / d) := mul_le_mul_of_nonneg_left hb hA0
      _ = A * C / d := by ring
      _ ≤ 1 / 64 := by rw [div_le_iff₀ hdpos]; linarith
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  exact htc_triangleCondition_of_fourierIR (by omega)
    (lbm_fourierIR (by omega) hK0
      (lcz_laceInputMu (by omega) hA256 hsmall hK hL hT (lwm_weightedBubbleMu h32 hA) hS))

/-- **The closed-loop lace `Prop`s on the `μ` weight**: box convergence, the `x`-space identity,
the box `τ` comparison and the closed-loop `N`-step diagram sums. -/
def lcz_LacePropsMu (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_BoxTauLe d ∧ lcz_DiagramSumsNMu d K A

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from
the closed-loop lace `Prop`s** (re-wired `lfm_highDimPercolation`): `γ = 1`, `β = 1`, `δ = 2`,
`θ(p_c) = 0` and `Δ = 2`, for one `K ≥ 8000` and one `A ≥ 288 + 256 K lwm_Q`. -/
theorem lcz_highDimPercolation (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lcz_LacePropsMu d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := by
  obtain ⟨d₁, h₁⟩ := lcz_triangleCondition hK hA (d₀ := max d₀ 1) fun d hd => by
    obtain ⟨hC, hX, hT, hS⟩ := h d (le_trans (le_max_left _ _) hd)
    exact ⟨lbx_boxLimit (by omega) hC hX, hT, hS⟩
  refine ⟨max d₁ 2, fun d hd => ?_⟩
  exact hdp_meanFieldExponents_of_triangle (le_trans (le_max_right _ _) hd)
    (h₁ d (le_trans (le_max_left _ _) hd))

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from the
closed-loop diagram sums alone**: box convergence, the `x`-space identity (P37-G2) and the box
`τ` comparison (P37-G1) are discharged, so the only hypothesis left is `lcz_DiagramSumsNMu`. -/
theorem lcz_highDimPercolation_of_diagramSums (hK : 8000 ≤ K) (hA : 288 + 256 * K * lwm_Q ≤ A)
    {d₀ : ℕ} (h : ∀ d ≥ d₀, lcz_DiagramSumsNMu d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := by
  obtain ⟨d₁, h₁⟩ := lcz_triangleCondition hK hA (d₀ := max d₀ 1) fun d hd =>
    ⟨lbp_boxLimit (by have := le_trans (le_max_right d₀ 1) hd; omega), lbm_boxTauLe d,
      h d (le_trans (le_max_left _ _) hd)⟩
  refine ⟨max d₁ 2, fun d hd => ?_⟩
  exact hdp_meanFieldExponents_of_triangle (le_trans (le_max_right _ _) hd)
    (h₁ d (le_trans (le_max_left _ _) hd))

end Rewire

end StatMech.Percolation
