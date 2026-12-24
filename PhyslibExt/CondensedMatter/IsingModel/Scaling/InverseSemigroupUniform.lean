/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.InverseSemigroup
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SlabCost

/-!
# A Height-Independent Bound for the Inverse Semigroup (Qiu, eq. `(move)`, piece 2d-5D-1)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, after eq. `(move)`: "`‖e^{bH} 𝟙_{[L,∞)}(H) UV‖² ≤ C²(e^{-2(κ-b)L} +
2b ∫_L^∞ e^{-2(κ-b)t} dt) ≤ 2C² e^{-κL}`. [...] Bounded spectral cutoffs thus converge uniformly
on each fixed rectangle and give a holomorphic vector inside, with a height-independent norm bound
by taking `L = 0`."

`ReflectionSemigroup.norm_invSemi_le` bounds `‖e^{bH} v‖` by summing the norms of the dyadic
pieces, which costs a factor `(1 - e^{-(κ-b)})⁻¹ ~ κ⁻¹`. Here the Stieltjes form of Qiu's
estimate is done with continuous cutoffs: `e^{bt} = 1 + ∑_k (e^{b(k+1)} - e^{bk}) 𝟙_{t ≥ k-1}`
(Abel summation of the dyadic pieces, `sum_exp_difR_add`), the partial sums of `e^{bH}` are
dominated pointwise on the spectrum by `1 + ∑_k (e^{b(k+1)} - e^{bk}) ψ_{k-1}`, and each `ψ_{k-1}`
costs `C e^{-κ(k-1)}`. The coefficients `e^{bk}(e^b - 1)` are of size `b`, which cancels the `κ⁻¹`
when `2b ≤ κ`:

* `norm_invSemi_le_uniform`: `CutDecay S C κ v`, `0 ≤ b`, `2b ≤ κ`, `0 < κ` ⇒
  `‖e^{bH} v‖ ≤ C (1 + e^{κ+b})`, independent of how small `κ` is.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.ReflectionSemigroup

open Complex Set Filter Topology

/-! ### Scalar facts -/

theorem cutR_eq_clamp (L x : ℝ) :
    cutR L x = max 0 (min 1 ((1 - x * Real.exp L) / (1 - Real.exp (-1)))) := by
  have hg := cutR_gap_pos L
  have he : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have h1 : Real.exp L * Real.exp (-L) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-L - 1) = Real.exp (-L) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  rw [cutR]
  congr 2
  rw [div_eq_div_iff hg.ne' he.ne', h2]
  linear_combination ((1 - Real.exp (-1)) * x) * h1

/-- The cutoffs decrease in `L` at every `x ≥ 0`. -/
theorem cutR_anti {L L' x : ℝ} (hx : 0 ≤ x) (hL : L' ≤ L) : cutR L x ≤ cutR L' x := by
  have he : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  rw [cutR_eq_clamp, cutR_eq_clamp]
  refine max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ he.le))
  have := Real.exp_le_exp.2 hL
  nlinarith

theorem difR_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ difR k x :=
  sub_nonneg.2 (cutR_anti hx (by linarith))

theorem pieceR_nonneg (b : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pieceR b k x :=
  mul_nonneg (Real.rpow_nonneg (le_max_of_le_right (Real.exp_pos _).le) _) (difR_nonneg k hx)

theorem pieceR_le {b : ℝ} (hb : 0 ≤ b) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    pieceR b k x ≤ Real.exp (b * ((k : ℝ) + 1)) * difR k x := by
  have hc := Real.exp_pos (-((k : ℝ) + 1))
  refine mul_le_mul_of_nonneg_right ?_ (difR_nonneg k hx)
  calc (max x (Real.exp (-((k : ℝ) + 1)))) ^ (-b)
      ≤ (Real.exp (-((k : ℝ) + 1))) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos hc (le_max_right _ _) (by linarith)
    _ = Real.exp (b * ((k : ℝ) + 1)) := by rw [← Real.exp_mul]; ring_nf

/-- The Stieltjes coefficients `e^{b(k+1)} - e^{bk}`. -/
noncomputable def stCoef (b : ℝ) (k : ℕ) : ℝ := Real.exp (b * ((k : ℝ) + 1)) - Real.exp (b * k)

theorem stCoef_nonneg {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : 0 ≤ stCoef b k :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))

/-- **Abel summation of the dyadic pieces**: on `(-∞, 1]`,
`∑_{k<n} e^{b(k+1)} (ψ_{k-1} - ψ_k) + e^{bn} ψ_{n-1}`
`= 1 + ∑_{k<n} (e^{b(k+1)} - e^{bk}) ψ_{k-1}`. -/
theorem sum_exp_difR_add (b : ℝ) {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (b * ((k : ℝ) + 1)) * difR k x +
        Real.exp (b * n) * cutR ((n : ℝ) - 1) x =
      1 + ∑ k ∈ Finset.range n, stCoef b k * cutR ((k : ℝ) - 1) x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, CharP.cast_eq_zero, mul_zero,
      Real.exp_zero, one_mul, zero_sub, add_zero]
    exact cutR_eq_one (L := -1) (x := x)
      (by rw [show -(-1 : ℝ) - 1 = 0 by norm_num, Real.exp_zero]; exact hx)
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc (1 : ℝ), ← ih, difR, stCoef]
    push_cast
    ring_nf

/-- The dominating function `1 + ∑_{k<n} (e^{b(k+1)} - e^{bk}) ψ_{k-1}`. -/
noncomputable def domR (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range n, stCoef b k * cutR ((k : ℝ) - 1) x

/-- **Pointwise domination** of the partial sums of `x^{-b}` on `[0, 1]`. -/
theorem sum_pieceR_le {b : ℝ} (hb : 0 ≤ b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, pieceR b k x ∧
      ∑ k ∈ Finset.range n, pieceR b k x ≤ domR b n x := by
  refine ⟨Finset.sum_nonneg fun k _ => pieceR_nonneg b k hx0, ?_⟩
  calc ∑ k ∈ Finset.range n, pieceR b k x
      ≤ ∑ k ∈ Finset.range n, Real.exp (b * ((k : ℝ) + 1)) * difR k x :=
        Finset.sum_le_sum fun k _ => pieceR_le hb k hx0
    _ ≤ ∑ k ∈ Finset.range n, Real.exp (b * ((k : ℝ) + 1)) * difR k x +
          Real.exp (b * n) * cutR ((n : ℝ) - 1) x :=
        le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (cutR_nonneg _ _))
    _ = domR b n x := sum_exp_difR_add b hx1 n

/-! ### Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : H →L[ℂ] H}

/-- Norm comparison through the functional calculus: `|φ| ≤ |ψ|` on the spectrum gives
`‖φ(S)x‖ ≤ ‖ψ(S)x‖`. -/
theorem norm_cfc_apply_le_of_le {φ ψ : ℂ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hle : ∀ w ∈ spectrum ℂ S, ‖φ w‖ ≤ ‖ψ w‖) (x : H) : ‖cfc φ S x‖ ≤ ‖cfc ψ S x‖ := by
  have h := SlabCost.norm_cfc_apply_sq_le (T := S) (ψ₂ := fun _ => (0 : ℂ)) hφ hψ continuous_const
    (fun w hw => by
      show ‖φ w‖ ^ 2 ≤ ‖ψ w‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2
      rw [norm_zero, zero_pow two_ne_zero, add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle w hw) 2) x
  rw [cfc_const_zero, opZero_apply, norm_zero, zero_pow two_ne_zero,
    add_zero] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The dominating function on `ℂ`. -/
noncomputable def dom (b : ℝ) (n : ℕ) : ℂ → ℂ := fun w => (domR b n w.re : ℂ)

theorem cfc_dom (S : H →L[ℂ] H) (b : ℝ) (n : ℕ) :
    cfc (dom b n) S =
      cfc (fun _ : ℂ => (1 : ℂ)) S +
        ∑ k ∈ Finset.range n, (stCoef b k : ℂ) • cfc (cut ((k : ℝ) - 1)) S := by
  have hc : ∀ k : ℕ, ContinuousOn (fun w => (stCoef b k : ℂ) * cut ((k : ℝ) - 1) w)
      (spectrum ℂ S) := fun k => (continuous_const.mul (continuous_cut _)).continuousOn
  have hsum : cfc (fun w => ∑ k ∈ Finset.range n, (stCoef b k : ℂ) * cut ((k : ℝ) - 1) w) S =
      ∑ k ∈ Finset.range n, cfc (fun w => (stCoef b k : ℂ) * cut ((k : ℝ) - 1) w) S := by
    rw [← cfc_sum (fun k w => (stCoef b k : ℂ) * cut ((k : ℝ) - 1) w) S (Finset.range n)
      (fun k _ => hc k)]
    congr 1
    funext w
    simp [Finset.sum_apply]
  have hdom : dom b n = fun w => (1 : ℂ) +
      ∑ k ∈ Finset.range n, (stCoef b k : ℂ) * cut ((k : ℝ) - 1) w := by
    funext w
    simp [dom, domR, cut]
  rw [hdom, cfc_add (a := S) (fun _ => (1 : ℂ))
    (fun w => ∑ k ∈ Finset.range n, (stCoef b k : ℂ) * cut ((k : ℝ) - 1) w) continuousOn_const
    (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_cut _)).continuousOn,
    hsum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cfc_const_mul _ _ S (continuous_cut _).continuousOn]

/-- **Height-independent norm bound for the inverse semigroup**: if `v` has spectral decay at
rate `κ > 0` and `2b ≤ κ`, then `‖e^{bH} v‖ ≤ C (1 + e^{κ+b})` (Qiu: "a height-independent norm
bound by taking `L = 0`"). -/
theorem norm_invSemi_le_uniform (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {b C κ : ℝ} (hb : 0 ≤ b)
    (hκ : 0 < κ) (h2b : 2 * b ≤ κ) {v : H} (hv : CutDecay S C κ v) :
    ‖invSemi S b v‖ ≤ C * (1 + Real.exp (κ + b)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hv.1
  have hκb : b < κ := by linarith
  set r : ℝ := Real.exp (-(κ - b))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  -- each cutoff costs `C e^κ e^{-κk}`
  have hcut : ∀ k : ℕ, ‖cfc (cut ((k : ℝ) - 1)) S v‖ ≤ C * Real.exp κ * Real.exp (-(κ * k)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · calc ‖cfc (cut (((0 : ℕ) : ℝ) - 1)) S v‖ ≤ ‖cfc (cut (((0 : ℕ) : ℝ) - 1)) S‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * C := mul_le_mul (norm_cfc_cut_le S _) hv.1 (norm_nonneg _) zero_le_one
        _ ≤ C * Real.exp κ * Real.exp (-(κ * ((0 : ℕ) : ℝ))) := by
            simp only [CharP.cast_eq_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, one_mul]
            exact le_mul_of_one_le_right hC (Real.one_le_exp hκ.le)
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      refine (hv.2 _ (by linarith)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; ring_nf
  -- the Stieltjes sum
  have hst : ∀ n : ℕ, ∑ k ∈ Finset.range n, stCoef b k * ‖cfc (cut ((k : ℝ) - 1)) S v‖ ≤
      C * Real.exp κ * (Real.exp b - 1) * (1 - r)⁻¹ := by
    intro n
    have hterm : ∀ k : ℕ, stCoef b k * ‖cfc (cut ((k : ℝ) - 1)) S v‖ ≤
        C * Real.exp κ * (Real.exp b - 1) * r ^ k := by
      intro k
      calc stCoef b k * ‖cfc (cut ((k : ℝ) - 1)) S v‖
          ≤ stCoef b k * (C * Real.exp κ * Real.exp (-(κ * k))) :=
            mul_le_mul_of_nonneg_left (hcut k) (stCoef_nonneg hb k)
        _ = C * Real.exp κ * (Real.exp b - 1) * r ^ k := by
            simp only [stCoef, r, ← Real.exp_nat_mul]
            have e1 : Real.exp (b * ((k : ℝ) + 1)) = Real.exp b * Real.exp (b * k) := by
              rw [← Real.exp_add]; ring_nf
            have e2 : Real.exp (b * k) * Real.exp (-(κ * k)) = Real.exp (k * -(κ - b)) := by
              rw [← Real.exp_add]; ring_nf
            rw [e1, ← e2]; ring
    have hgeo := summable_geometric_of_lt_one hr0 hr1
    calc ∑ k ∈ Finset.range n, stCoef b k * ‖cfc (cut ((k : ℝ) - 1)) S v‖
        ≤ ∑ k ∈ Finset.range n, C * Real.exp κ * (Real.exp b - 1) * r ^ k :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = C * Real.exp κ * (Real.exp b - 1) * ∑ k ∈ Finset.range n, r ^ k := by
          rw [Finset.mul_sum]
      _ ≤ C * Real.exp κ * (Real.exp b - 1) * ∑' k, r ^ k := by
          gcongr
          · exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
              (by linarith [Real.add_one_le_exp b])
          · exact hgeo.sum_le_tsum _ fun k _ => pow_nonneg hr0 k
      _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1]
  -- `(e^b - 1)(1 - e^{-(κ-b)})⁻¹ ≤ e^b` when `2b ≤ κ`
  have hratio : Real.exp κ * (Real.exp b - 1) * (1 - r)⁻¹ ≤ Real.exp (κ + b) := by
    have h1r : 0 < 1 - r := by linarith
    rw [mul_assoc, ← div_eq_mul_inv, Real.exp_add]
    gcongr
    rw [div_le_iff₀ h1r]
    have : Real.exp b * r = Real.exp (2 * b - κ) := by
      simp only [r]; rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (2 * b - κ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  -- each partial sum is bounded
  have hpart : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, cfc (piece b k) S v‖ ≤
      C * (1 + Real.exp (κ + b)) := by
    intro n
    have hsum : ∑ k ∈ Finset.range n, cfc (piece b k) S v =
        cfc (fun w => ∑ k ∈ Finset.range n, piece b k w) S v := by
      rw [← opSum_apply]
      congr 1
      rw [← cfc_sum (fun k => piece b k) S (Finset.range n)
        (fun k _ => (continuous_piece b k).continuousOn)]
      congr 1; funext w; simp [Finset.sum_apply]
    rw [hsum]
    have hle := norm_cfc_apply_le_of_le (S := S) (φ := fun w => ∑ k ∈ Finset.range n, piece b k w)
      (ψ := dom b n) (continuous_finsetSum _ fun k _ => continuous_piece b k)
      (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_finsetSum _
        fun k _ => continuous_const.mul ((continuous_cutR _).comp Complex.continuous_re)))))
      (fun w hw => by
        obtain ⟨-, h0, h1⟩ := mem_spectrum_facts hS hS1 hw
        obtain ⟨hp0, hp1⟩ := sum_pieceR_le hb h0 h1 n
        have hd0 : 0 ≤ domR b n w.re := hp0.trans hp1
        simp only [piece, dom, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hp0, abs_of_nonneg hd0]
        exact hp1) v
    refine hle.trans ?_
    rw [cfc_dom, cfc_const_one ℂ S]
    change ‖v + (∑ k ∈ Finset.range n, (stCoef b k : ℂ) • cfc (cut ((k : ℝ) - 1)) S) v‖ ≤ _
    rw [opSum_apply]
    calc ‖v + ∑ k ∈ Finset.range n, ((stCoef b k : ℂ) • cfc (cut ((k : ℝ) - 1)) S) v‖
        ≤ ‖v‖ + ∑ k ∈ Finset.range n, stCoef b k * ‖cfc (cut ((k : ℝ) - 1)) S v‖ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
          refine Finset.sum_le_sum fun k _ => ?_
          rw [show ((stCoef b k : ℂ) • cfc (cut ((k : ℝ) - 1)) S) v =
              (stCoef b k : ℂ) • cfc (cut ((k : ℝ) - 1)) S v from rfl, norm_smul, Complex.norm_real,
            Real.norm_eq_abs,
            abs_of_nonneg (stCoef_nonneg hb k)]
      _ ≤ C + C * (Real.exp κ * (Real.exp b - 1) * (1 - r)⁻¹) := by
          refine add_le_add hv.1 ((hst n).trans_eq (by ring))
      _ ≤ C * (1 + Real.exp (κ + b)) := by nlinarith
  have hs := (summable_invSemi hb hκb hv).hasSum.tendsto_sum_nat
  exact le_of_tendsto' (hs.norm) hpart

end Operators

end StatMech.Ising.Scaling.ReflectionSemigroup
