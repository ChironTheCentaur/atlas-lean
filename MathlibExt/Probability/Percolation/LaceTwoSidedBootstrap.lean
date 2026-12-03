/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HighDimPercolationUncond

/-!
# Lace expansion, part G3a: the two-sided bootstrap

Packet P37-G3a. P37-E3 (`LaceDiagramBoundsZd`) found that the bootstrap function
`htc_bootF d p = sup_k τ̂_p(k) (1 - D̂(k))` bounds `τ̂_p` from above only, while the Parseval
route to the bubble and triangle diagrams needs `|τ̂_p|`. This file replaces `f₂` by Slade's
two-sided bootstrap function

`lsb_f2_abs d p = sup_k |τ̂_p(k)| (1 - D̂(k))`

and re-closes the three-function bootstrap with it, without editing any upstream file.

## The argument

* `f₂^{abs}` starts at `f₂^{abs}(0) ≤ 2` (`τ̂_0 ≡ 1`) and is continuous on every
  `[0, r] ⊂ [0, p_c)`: each `|τ̂_p(k)| (1 - D̂(k))` is `2(χ(q) - χ(p))`-Lipschitz in `p` by
  `||a| - |b|| ≤ |a - b|`.
* `f₂^{abs} ≥ f₂`, so every bound proved upstream under `f₂ ≤ 8` holds under `f₂^{abs} ≤ 8`.
* The improvement is two-sided because on the bootstrap region `τ̂_p(k) = A/b` with
  `A = 1 + Π̂_p(k) ≥ 3/4` and `b = 1 - 2dp D̂(k) A > 0`, so `τ̂_p(k) > 0` and the upstream
  one-sided algebra `htc_improve` already bounds `|τ̂_p(k)| (1 - D̂(k)) ≤ 7`
  (`ltb_improve_abs`).

Upstream lemmas take the diagram bounds as a `Prop` quantified over all `p` with `f₂ ≤ 8`, so
they cannot be fed from a hypothesis with `f₂^{abs} ≤ 8`. Section C restates the ones used here
with the diagram bounds at a single `p` (`ltb_DiagAt`); the proofs are those of P37-E
(`LaceBootstrapClosure`) and P37-E1 (`LaceF3Improvement`) with that one change.

## Named `Prop` (not proved here)

* `lzd_ZdDiagramSums_abs d K A`: P37-E3's `lzd_ZdDiagramSums d K A` with the bootstrap
  hypothesis `f₂ ≤ 8` replaced by `f₂^{abs} ≤ 8`. It is implied by `lzd_ZdDiagramSums`
  (`lzd_ZdDiagramSums_abs_of`), so it is a weaker (easier) target. P37-G3b discharges it.

## Main results

* `lsb_f2_abs`, `ltb_f2_abs_zero` (`≤ 2`), `ltb_continuousOn_f2_abs`, `ltb_bootF_le_f2_abs`.
* `ltb_improve_abs`: the improvement step bounds `|τ̂| (1 - D̂)`.
* `ltb_bootstrap_closes`: under `ltb_LaceInputAbs d K`, `2dp ≤ 4/3`, `f₂^{abs} ≤ 7`,
  `f₃ ≤ K/2` on `[0, p_c)`.
* `ltb_f3_le`: `f₃ ≤ 500` from the box limit and the diagram bounds at one `p`.
* `ltb_triangleCondition`: `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d` from `lbc_BoxLimit`,
  `lzd_BoxTauLe` and `lzd_ZdDiagramSums_abs` (one `K ≥ 1000`, one `A ≥ 0`, all `d ≥ d₀`).
* `ltb_highDimPercolation`: the P37-F capstone (`γ = 1`, `β = 1`, `δ = 2`, `θ(p_c) = 0`,
  `Δ = 2`) with `lzd_ZdDiagramSums` replaced by `lzd_ZdDiagramSums_abs`.

## References

* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 5.
* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The two-sided bootstrap function -/

/-- `|τ̂_p(k)| (1 - D̂(k))`. -/
def ltb_absG (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ :=
  |(htc_tauHat d p k).re| * (1 - htc_Dhat k)

/-- **Slade's two-sided bootstrap function** `f₂(p) = sup_k |τ̂_p(k)| (1 - D̂(k))`. -/
def lsb_f2_abs (d : ℕ) (p : ℝ) : ℝ := ⨆ k, |(htc_tauHat d p k).re| * (1 - htc_Dhat k)

theorem ltb_one_sub_Dhat_nonneg (hd : 0 < d) (k : Fin d → ℝ) : 0 ≤ 1 - htc_Dhat k :=
  sub_nonneg.mpr (htc_Dhat_le_one hd k)

theorem ltb_one_sub_Dhat_le_two (hd : 0 < d) (k : Fin d → ℝ) : 1 - htc_Dhat k ≤ 2 := by
  linarith [htc_neg_one_le_Dhat hd k]

theorem ltb_absG_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : Fin d → ℝ) :
    ltb_absG d p k ≤ 2 * tri_chi d p := by
  have h1 := lsb_abs_tauHat_re_le hd hp0 hp k
  unfold ltb_absG
  calc _ ≤ tri_chi d p * 2 :=
        mul_le_mul h1 (ltb_one_sub_Dhat_le_two hd k) (ltb_one_sub_Dhat_nonneg hd k)
          ((abs_nonneg _).trans h1)
    _ = 2 * tri_chi d p := mul_comm _ _

theorem ltb_bddAbove_absG (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    BddAbove (range (ltb_absG d p)) :=
  ⟨2 * tri_chi d p, by rintro _ ⟨k, rfl⟩; exact ltb_absG_le hd hp0 hp k⟩

theorem ltb_absG_le_f2_abs (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (k : Fin d → ℝ) : |(htc_tauHat d p k).re| * (1 - htc_Dhat k) ≤ lsb_f2_abs d p :=
  le_ciSup (ltb_bddAbove_absG hd hp0 hp) k

/-- **`f₂ ≤ f₂^{abs}`**: the one-sided function is dominated by the two-sided one. -/
theorem ltb_bootF_le_f2_abs (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    htc_bootF d p ≤ lsb_f2_abs d p :=
  ciSup_le fun k => by
    refine le_trans ?_ (ltb_absG_le_f2_abs hd hp0 hp k)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (ltb_one_sub_Dhat_nonneg hd k)

/-- **`f₂^{abs}(0) ≤ 2`**, since `τ̂_0 ≡ 1`. -/
theorem ltb_f2_abs_zero (hd : 0 < d) : lsb_f2_abs d 0 ≤ 2 :=
  ciSup_le fun k => by
    rw [htc_tauHat_zero_p, Complex.one_re, abs_one, one_mul]
    exact ltb_one_sub_Dhat_le_two hd k

/-- `||τ̂_q(k)| (1 - D̂(k)) - |τ̂_p(k)| (1 - D̂(k))| ≤ 2 (χ(q) - χ(p))` for `0 ≤ p ≤ q < p_c`. -/
theorem ltb_abs_absG_sub_le (hd : 0 < d) {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < pc d) (k : Fin d → ℝ) :
    |ltb_absG d q k - ltb_absG d p k| ≤ 2 * (tri_chi d q - tri_chi d p) := by
  have h := htc_tauHat_re_sub_le hd hp0 hpq hq k
  have hab : |(|(htc_tauHat d q k).re| - |(htc_tauHat d p k).re|)| ≤
      tri_chi d q - tri_chi d p := (abs_abs_sub_abs_le_abs_sub _ _).trans h
  unfold ltb_absG
  rw [← sub_mul, abs_mul, abs_of_nonneg (ltb_one_sub_Dhat_nonneg hd k), mul_comm (2 : ℝ)]
  exact mul_le_mul hab (ltb_one_sub_Dhat_le_two hd k) (ltb_one_sub_Dhat_nonneg hd k)
    ((abs_nonneg _).trans hab)

/-- **`f₂^{abs}` is continuous on every `[0, r] ⊂ [0, p_c)`.** -/
theorem ltb_continuousOn_f2_abs (hd : 0 < d) {r : ℝ} (hr : r < pc d) :
    ContinuousOn (lsb_f2_abs d) (Icc 0 r) := by
  have e : lsb_f2_abs d = fun p => ⨆ k, ltb_absG d p k := rfl
  rw [e]
  refine lsb_continuousOn_iSup (h := fun p => 2 * tri_chi d p)
    (fun p hp => ltb_bddAbove_absG hd hp.1 (lt_of_le_of_lt hp.2 hr)) ?_
    ((anT_continuousOn_chi hd le_rfl hr).const_smul (2 : ℝ))
  intro p hp q hq k
  rw [← mul_sub, abs_mul, abs_two]
  rcases le_total p q with h | h
  · exact (ltb_abs_absG_sub_le hd hp.1 h (lt_of_le_of_lt hq.2 hr) k).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · rw [abs_sub_comm, abs_sub_comm (tri_chi d q)]
    exact (ltb_abs_absG_sub_le hd hq.1 h (lt_of_le_of_lt hp.2 hr) k).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

/-! ## B. The two-sided improvement step -/

/-- **The improvement step, two-sided.** Under the hypotheses of `htc_improve`,
`τ̂ = A / (1 - μ D A) > 0`, so `|τ̂| (1 - D) ≤ 7`. -/
theorem ltb_improve_abs {μ D A A0 t β : ℝ} (hμ : 0 ≤ μ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (hD1 : D ≤ 1) (hD2 : -1 ≤ D) (hA : |A - 1| ≤ β) (hA0 : |A0 - 1| ≤ β)
    (hdiff : |A0 - A| ≤ β * (1 - D)) (hμA0 : μ * A0 < 1) (ht : t * (1 - μ * D * A) = A) :
    |t| * (1 - D) ≤ 7 := by
  have h7 := htc_improve hμ hβ0 hβ hD1 hD2 hA hA0 hdiff hμA0 ht
  have hA' := abs_le.mp hA
  have hA0' := abs_le.mp hA0
  have h1D : 0 ≤ 1 - D := by linarith
  have hsplit : 1 - μ * D * A = (1 - μ * A0) + μ * A0 * (1 - D) + μ * D * (A0 - A) := by ring
  have hcross : -(μ * (β * (1 - D))) ≤ μ * D * (A0 - A) := by
    have h1 : |D * (A0 - A)| ≤ β * (1 - D) := by
      rw [abs_mul]
      calc |D| * |A0 - A| ≤ 1 * |A0 - A| :=
            mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hD2, hD1⟩) (abs_nonneg _)
        _ ≤ β * (1 - D) := by rw [one_mul]; exact hdiff
    have h2 := (abs_le.mp h1).1
    nlinarith
  have hlow : (1 - μ * A0) + μ * (1 - D) / 2 ≤ 1 - μ * D * A := by
    rw [hsplit]
    have : μ * (1 - D) / 2 ≤ μ * A0 * (1 - D) - μ * (β * (1 - D)) := by
      have : (1 : ℝ) / 2 ≤ A0 - β := by linarith
      nlinarith [mul_nonneg hμ h1D]
    linarith
  have hDen : 0 < 1 - μ * D * A := by nlinarith [mul_nonneg hμ h1D]
  have hApos : 0 < A := by linarith
  have ht0 : 0 ≤ t := by
    by_contra hneg
    push Not at hneg
    have : t * (1 - μ * D * A) < 0 := mul_neg_of_neg_of_pos hneg hDen
    linarith
  rw [abs_of_nonneg ht0]
  exact h7

/-! ## C. The diagram bounds at a single `p` -/

/-- **The `ℤ^d` diagram bounds at one `p`**: the conclusion of `lbc_DiagramBounds d K A` at
`p`, `∑_{x ∈ S} |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N,1)}` and
`∑_{x ∈ S} (1 - cos k·x) |Π^{(N)}_p(x)| ≤ (A β_d)^{max(N-1,1)} (1 - D̂(k))`. -/
def ltb_DiagAt (d : ℕ) (p A : ℝ) : Prop :=
  ∀ N : ℕ, (∀ S : Finset (Site d), ∑ x ∈ S, |lbc_Pi d p N x| ≤ (A * lbc_beta d) ^ max N 1) ∧
    ∀ (k : Fin d → ℝ) (S : Finset (Site d)),
      ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_Pi d p N x| ≤
        (A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k)

/-- `lbc_DiagramBounds` is `ltb_DiagAt` under the one-sided bootstrap hypothesis. -/
theorem ltb_diagramBounds_iff {K A : ℝ} :
    lbc_DiagramBounds d K A ↔ ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 →
      htc_bootF d p ≤ 8 → lsb_f3 d p ≤ K → ltb_DiagAt d p A :=
  Iff.rfl

section Pi

variable {p A : ℝ}

theorem ltb_PiHatN_bounds (hDp : ltb_DiagAt d p A) (N : ℕ) :
    Summable (fun x => |lbc_Pi d p N x|) ∧
      ∑' x, |lbc_Pi d p N x| ≤ (A * lbc_beta d) ^ max N 1 ∧
      (∀ k, |lbc_PiHatN d p N k| ≤ (A * lbc_beta d) ^ max N 1) ∧
      ∀ k, |lbc_PiHatN d p N 0 - lbc_PiHatN d p N k| ≤
        (A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k) := by
  obtain ⟨hS, hW⟩ := hDp N
  obtain ⟨hs, ht⟩ := lbc_summable_abs_of_le hS
  refine ⟨hs, ht, fun k => (lbc_abs_tsum_cos_le hs k).trans ht, fun k => ?_⟩
  exact lbc_abs_tsum_sub_cos_le hs k (hW k)

theorem ltb_summable_PiN (hDp : ltb_DiagAt d p A) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) : Summable fun N => ∑' x, |lbc_Pi d p N x| := by
  refine Summable.of_nonneg_of_le (fun N => tsum_nonneg fun x => abs_nonneg _) (fun N => ?_)
    (lbc_summable_geom (2 * (A * lbc_beta d)))
  exact (ltb_PiHatN_bounds hDp N).2.1.trans (lbc_pow_max_le hx0 hx N)

theorem ltb_abs_PiHatN_geom (hDp : ltb_DiagAt d p A) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (N : ℕ) (k : Fin d → ℝ) :
    ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤ 2 * (A * lbc_beta d) * (1 / 2) ^ N := by
  rw [lbf_norm_neg_one_pow_mul]
  exact ((ltb_PiHatN_bounds hDp N).2.2.1 k).trans (lbc_pow_max_le hx0 hx N)

theorem ltb_summable_PiHatN (hDp : ltb_DiagAt d p A) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
  Summable.of_norm_bounded (lbc_summable_geom _) (ltb_abs_PiHatN_geom hDp hx0 hx · k)

/-- `|Π̂_p(k)| ≤ 4 A β`. -/
theorem ltb_abs_PiHat_le (hDp : ltb_DiagAt d p A) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    |lbc_PiHat d p k| ≤ 4 * (A * lbc_beta d) := by
  have hb := (ltb_abs_PiHatN_geom hDp hx0 hx · k)
  have hs := ltb_summable_PiHatN hDp hx0 hx k
  unfold lbc_PiHat
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine (hs.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- `|Π̂_p(0) - Π̂_p(k)| ≤ 16 A β (1 - D̂(k))`. -/
theorem ltb_abs_PiHat_sub_le (hd : 0 < d) (hDp : ltb_DiagAt d p A) (hx0 : 0 ≤ A * lbc_beta d)
    (hx : A * lbc_beta d ≤ 1 / 2) (k : Fin d → ℝ) :
    |lbc_PiHat d p 0 - lbc_PiHat d p k| ≤ 16 * (A * lbc_beta d) * (1 - htc_Dhat k) := by
  set x := A * lbc_beta d
  have hD0 := ltb_one_sub_Dhat_nonneg hd k
  have hs : ∀ k', Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k' :=
    ltb_summable_PiHatN hDp hx0 hx
  have hb' : ∀ N, ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N 0 - (-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤
      8 * x * (1 - htc_Dhat k) * (1 / 2) ^ N := fun N => by
    rw [← mul_sub, lbf_norm_neg_one_pow_mul]
    refine ((ltb_PiHatN_bounds hDp N).2.2.2 k).trans ?_
    have := lbc_pow_max_pred_le hx0 hx N
    nlinarith
  have hsd : Summable fun N =>
      (-1 : ℝ) ^ N * lbc_PiHatN d p N 0 - (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
    (hs 0).sub (hs k)
  unfold lbc_PiHat
  rw [← (hs 0).tsum_sub (hs k), ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsd.norm).trans ?_
  refine (hsd.norm.tsum_le_tsum hb' (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- The second difference of `Π̂^{(N)}`:
`|Δ_k Π̂^{(N)}_p(l)| ≤ 2 (A β)^{max(N-1,1)} (1 - D̂(k))`. -/
theorem ltb_abs_lap_PiHatN_le (hDp : ltb_DiagAt d p A) (N : ℕ) (k l : Fin d → ℝ) :
    |lsb_lap (lbc_PiHatN d p N) k l| ≤
      2 * ((A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k)) := by
  obtain ⟨hS, hW⟩ := hDp N
  obtain ⟨hs, -⟩ := lbc_summable_abs_of_le hS
  set f := lbc_Pi d p N
  have hsum : ∀ c : Fin d → ℝ, Summable fun x => f x * Real.cos (htc_dot c x) := fun c =>
    lbc_summable_mul_of_abs hs fun x => lbc_abs_cos_le_two _
  have hw : ∀ x, |Real.cos (htc_dot l x) * (1 - Real.cos (htc_dot k x))| ≤ 2 := fun x => by
    rw [abs_mul]
    calc _ ≤ 1 * 2 := mul_le_mul (Real.abs_cos_le_one _) (lbc_abs_one_sub_cos_le_two _)
          (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hsw := lbc_summable_mul_of_abs hs hw
  have heq : lsb_lap (lbc_PiHatN d p N) k l =
      -2 * ∑' x, f x * (Real.cos (htc_dot l x) * (1 - Real.cos (htc_dot k x))) := by
    unfold lsb_lap lbc_PiHatN
    rw [← (hsum (l + k)).tsum_add (hsum (l - k)), ← (hsum l).tsum_mul_left,
      ← ((hsum (l + k)).add (hsum (l - k))).tsum_sub ((hsum l).mul_left 2),
      ← hsw.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [lbf_dot_add, lbf_dot_sub, Real.cos_add, Real.cos_sub]
    ring
  have hwk : ∀ x, 0 ≤ (1 - Real.cos (htc_dot k x)) * |f x| := fun x =>
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (abs_nonneg _)
  have hsk : Summable fun x => (1 - Real.cos (htc_dot k x)) * |f x| :=
    summable_of_sum_le hwk (hW k)
  rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsw.norm).trans ?_
  refine (hsw.norm.tsum_le_tsum (fun x => ?_) hsk).trans (hsk.tsum_le_of_sum_le (hW k))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  have := Real.abs_cos_le_one (htc_dot l x)
  have h0 : 0 ≤ 1 - Real.cos (htc_dot k x) := sub_nonneg.mpr (Real.cos_le_one _)
  nlinarith [abs_nonneg (f x), abs_nonneg (Real.cos (htc_dot l x)),
    mul_nonneg h0 (abs_nonneg (f x))]

/-- `|Δ_k Π̂_p(l)| ≤ 32 A β (1 - D̂(k))`. -/
theorem ltb_abs_lap_PiHat_le (hd : 0 < d) (hDp : ltb_DiagAt d p A)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k l : Fin d → ℝ) :
    |lsb_lap (lbc_PiHat d p) k l| ≤ 2 * (16 * (A * lbc_beta d)) * (1 - htc_Dhat k) := by
  set x := A * lbc_beta d
  have hs := ltb_summable_PiHatN hDp hx0 hx
  have e : lsb_lap (lbc_PiHat d p) k l =
      ∑' N : ℕ, (-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l := by
    unfold lsb_lap lbc_PiHat
    rw [← (hs (l + k)).tsum_add (hs (l - k)), ← (hs l).tsum_mul_left,
      ← ((hs (l + k)).add (hs (l - k))).tsum_sub ((hs l).mul_left 2)]
    exact tsum_congr fun N => by ring
  have hD0 := ltb_one_sub_Dhat_nonneg hd k
  have hb : ∀ N : ℕ, ‖(-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l‖ ≤
      16 * x * (1 - htc_Dhat k) * (1 / 2) ^ N := fun N => by
    rw [lbf_norm_neg_one_pow_mul]
    have h := ltb_abs_lap_PiHatN_le hDp N k l
    have h8 := mul_le_mul_of_nonneg_right (lbc_pow_max_pred_le hx0 hx N) hD0
    nlinarith
  have hsb : Summable fun N : ℕ => (-1 : ℝ) ^ N * lsb_lap (lbc_PiHatN d p N) k l :=
    Summable.of_norm_bounded (lbc_summable_geom _) hb
  rw [e, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsb.norm).trans ?_
  refine (hsb.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
  rw [lbc_tsum_geom]; ring

/-- The odd part of `Π̂^{(N)}`: for every `t > 0`,
`|Π̂^{(N)}(l + k) - Π̂^{(N)}(l - k)| ≤ 2t w (1 - D̂(l)) + 2 w (1 - D̂(k))/t`,
`w = (A β)^{max(N-1,1)}`. -/
theorem ltb_abs_odd_PiHatN_le (hDp : ltb_DiagAt d p A) (N : ℕ) (k l : Fin d → ℝ) {t : ℝ}
    (ht : 0 < t) :
    |lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k)| ≤
      2 * t * ((A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat l)) +
        2 * ((A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k)) / t := by
  obtain ⟨hS, hW⟩ := hDp N
  obtain ⟨hs, -⟩ := lbc_summable_abs_of_le hS
  set f := lbc_Pi d p N
  set w := (A * lbc_beta d) ^ max (N - 1) 1
  have hsum : ∀ c : Fin d → ℝ, Summable fun x => f x * Real.cos (htc_dot c x) := fun c =>
    lbc_summable_mul_of_abs hs fun x => lbc_abs_cos_le_two _
  have hwk : ∀ c : Fin d → ℝ, ∀ x, 0 ≤ (1 - Real.cos (htc_dot c x)) * |f x| := fun c x =>
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (abs_nonneg _)
  have hsk : ∀ c : Fin d → ℝ, Summable fun x => (1 - Real.cos (htc_dot c x)) * |f x| :=
    fun c => summable_of_sum_le (hwk c) (hW c)
  have htk : ∀ c : Fin d → ℝ,
      ∑' x, (1 - Real.cos (htc_dot c x)) * |f x| ≤ w * (1 - htc_Dhat c) :=
    fun c => (hsk c).tsum_le_of_sum_le (hW c)
  have e : lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k) =
      ∑' x, f x * (Real.cos (htc_dot (l + k) x) - Real.cos (htc_dot (l - k) x)) := by
    unfold lbc_PiHatN
    rw [← (hsum (l + k)).tsum_sub (hsum (l - k))]
    exact tsum_congr fun x => by ring
  set g := fun x => 2 * t * ((1 - Real.cos (htc_dot l x)) * |f x|) +
    2 / t * ((1 - Real.cos (htc_dot k x)) * |f x|) with hg
  have hgs : Summable g := ((hsk l).mul_left _).add ((hsk k).mul_left _)
  have hpt : ∀ x,
      ‖f x * (Real.cos (htc_dot (l + k) x) - Real.cos (htc_dot (l - k) x))‖ ≤ g x :=
    fun x => by
      rw [Real.norm_eq_abs, abs_mul, lbf_dot_add, lbf_dot_sub, hg]
      have := mul_le_mul_of_nonneg_left
        (lbf_abs_cos_add_sub_cos_sub_le (htc_dot l x) (htc_dot k x) ht) (abs_nonneg (f x))
      have e2 : |f x| * (2 * t * (1 - Real.cos (htc_dot l x)) +
          2 * (1 - Real.cos (htc_dot k x)) / t) =
          2 * t * ((1 - Real.cos (htc_dot l x)) * |f x|) +
            2 / t * ((1 - Real.cos (htc_dot k x)) * |f x|) := by ring
      linarith
  have hfs : Summable fun x =>
      f x * (Real.cos (htc_dot (l + k) x) - Real.cos (htc_dot (l - k) x)) :=
    Summable.of_norm_bounded hgs hpt
  rw [e, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hfs.norm).trans ((hfs.norm.tsum_le_tsum hpt hgs).trans ?_)
  rw [hg, ((hsk l).mul_left _).tsum_add ((hsk k).mul_left _), (hsk l).tsum_mul_left,
    (hsk k).tsum_mul_left]
  have a := mul_le_mul_of_nonneg_left (htk l) (by positivity : (0 : ℝ) ≤ 2 * t)
  have b := mul_le_mul_of_nonneg_left (htk k) (by positivity : (0 : ℝ) ≤ 2 / t)
  have e3 : 2 / t * (w * (1 - htc_Dhat k)) = 2 * (w * (1 - htc_Dhat k)) / t := by ring
  linarith

/-- The odd part of `Π̂`:
`(Π̂(l + k) - Π̂(l - k))² ≤ 16 (16 A β)² (1 - D̂(k))(1 - D̂(l))`. -/
theorem ltb_sq_odd_PiHat_le (hd : 0 < d) (hDp : ltb_DiagAt d p A)
    (hx0 : 0 ≤ A * lbc_beta d) (hx : A * lbc_beta d ≤ 1 / 2) (k l : Fin d → ℝ) :
    (lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)) ^ 2 ≤
      16 * (16 * (A * lbc_beta d)) ^ 2 * (1 - htc_Dhat k) * (1 - htc_Dhat l) := by
  set x := A * lbc_beta d
  have hu := ltb_one_sub_Dhat_nonneg hd k
  have hv := ltb_one_sub_Dhat_nonneg hd l
  have hs := ltb_summable_PiHatN hDp hx0 hx
  have e : lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k) =
      ∑' N : ℕ, (-1 : ℝ) ^ N * (lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k)) := by
    unfold lbc_PiHat
    rw [← (hs (l + k)).tsum_sub (hs (l - k))]
    exact tsum_congr fun N => by ring
  have hf : ∀ t : ℝ, 0 < t → |lbc_PiHat d p (l + k) - lbc_PiHat d p (l - k)| ≤
      t * (32 * x * (1 - htc_Dhat l)) + 32 * x * (1 - htc_Dhat k) / t := by
    intro t ht
    set c := 2 * t * (1 - htc_Dhat l) + 2 * (1 - htc_Dhat k) / t with hc
    have hc0 : 0 ≤ c := by positivity
    have hb : ∀ N : ℕ,
        ‖(-1 : ℝ) ^ N * (lbc_PiHatN d p N (l + k) - lbc_PiHatN d p N (l - k))‖ ≤
        8 * x * c * (1 / 2) ^ N := fun N => by
      rw [lbf_norm_neg_one_pow_mul]
      have h := ltb_abs_odd_PiHatN_le hDp N k l ht
      have h8 := lbc_pow_max_pred_le hx0 hx N
      have e2 : 2 * t * (x ^ max (N - 1) 1 * (1 - htc_Dhat l)) +
          2 * (x ^ max (N - 1) 1 * (1 - htc_Dhat k)) / t = x ^ max (N - 1) 1 * c := by
        rw [hc]; ring
      rw [e2] at h
      have := mul_le_mul_of_nonneg_right h8 hc0
      nlinarith
    have hsb := Summable.of_norm_bounded (lbc_summable_geom _) hb
    rw [e, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsb.norm).trans ?_
    refine (hsb.norm.tsum_le_tsum hb (lbc_summable_geom _)).trans_eq ?_
    rw [lbc_tsum_geom, hc]; ring
  have := lbf_sq_le_of_forall (by positivity) (by positivity) hf
  nlinarith

end Pi

/-! ## D. The `f₃` improvement at a single `p` -/

section Improvement

variable {K A : ℝ}

/-- **`|Δ_k τ̂_p(l)| ≤ 500 U_{μ_p}(k, l)`** from the box limit and the diagram bounds at `p`,
once `A β_d ≤ 1/64` and `2dp ≤ 2` (P37-E1's `lbf_abs_lap_tauHat_le`, with the diagram bounds
taken at the one `p`). -/
theorem ltb_abs_lap_tauHat_le (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) {p : ℝ} (hDp : ltb_DiagAt d p A) (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (k l : Fin d → ℝ) :
    |lsb_lap (fun l => (htc_tauHat d p l).re) k l| ≤ 500 * lsb_U (lsb_mu d p) k l := by
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA (lbc_beta_nonneg hd)
  have hx2 : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  have hid := (hL p hp0 hp).2 (fun N => (ltb_PiHatN_bounds hDp N).1)
    (ltb_summable_PiN hDp hx0 hx2)
  obtain ⟨hμ0, hμ1⟩ := lsb_mu_facts hd hp0 hp
  have hχ := tri_chi_pos hd hp0 hp
  have hμlt : lsb_mu d p < 1 := by
    have : 0 < 1 / tri_chi d p := by positivity
    linarith
  have hm0 : 0 ≤ 2 * (d : ℝ) * p := by positivity
  have hm : 2 * (d : ℝ) * p ≤ 2 := h1
  have hP := ltb_abs_PiHat_le hDp hx0 hx2
  have hPd := ltb_abs_PiHat_sub_le hd hDp hx0 hx2
  have h0 : 1 - 2 * (d : ℝ) * p * (1 + lbc_PiHat d p 0) =
      (1 + lbc_PiHat d p 0) * (1 - lsb_mu d p) := by
    have := hid 0
    rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at this
    rw [hμ1]
    field_simp
    linear_combination this
  obtain ⟨hup, hum⟩ := lbf_one_sub_Dhat_split hd k l
  have hDl := lbf_abs_lap_Dhat_le hd k l
  have hPl := ltb_abs_lap_PiHat_le hd hDp hx0 hx2 k l
  unfold lsb_lap at hDl hPl ⊢
  unfold lsb_U lsb_Chat
  exact lbf_core hx0 hsmall hm0 hm hμ0 hμlt (lsb_abs_Dhat_le hd k) (lsb_abs_Dhat_le hd l)
    (lsb_abs_Dhat_le hd (l + k)) (lsb_abs_Dhat_le hd (l - k)) (hP 0) (hP l) (hP (l + k))
    (hP (l - k)) (hPd l) (hPd (l + k)) (hPd (l - k)) h0 (hid l) (hid (l + k)) (hid (l - k))
    hDl (lbf_sq_odd_Dhat_le hd k l) hPl (ltb_sq_odd_PiHat_le hd hDp hx0 hx2 k l)
    hup hum

/-- **`f₃(p) ≤ 500`** from the box limit and the diagram bounds at `p`. -/
theorem ltb_f3_le (hd : 0 < d) (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hL : lbc_BoxLimit d) {p : ℝ} (hDp : ltb_DiagAt d p A) (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) : lsb_f3 d p ≤ 500 := by
  have hχ := tri_chi_pos hd hp0 hp
  refine ciSup_le fun kl => ?_
  have hU := lsb_U_ge hd hp0 hp (c := 1 / tri_chi d p) (by positivity) le_rfl kl.1 kl.2
  have hU0 : 0 < lsb_U (lsb_mu d p) kl.1 kl.2 := lt_of_lt_of_le (by positivity) hU
  unfold lsb_g3
  rw [div_le_iff₀ hU0]
  exact ltb_abs_lap_tauHat_le hd hA hsmall hL hDp hp0 hp h1 kl.1 kl.2

end Improvement

/-! ## E. The two-sided named `Prop` and the diagram bounds -/

/-- The diagram sums of `lzd_ZdDiagramSums` at one `p` (its conclusion). -/
def ltb_ZdSumsAt (d : ℕ) (p A : ℝ) : Prop :=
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

/-- `lzd_ZdDiagramSums` is `ltb_ZdSumsAt` under the one-sided bootstrap hypothesis. -/
theorem ltb_zdDiagramSums_iff {K A : ℝ} :
    lzd_ZdDiagramSums d K A ↔ ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 →
      htc_bootF d p ≤ 8 → lsb_f3 d p ≤ K → ltb_ZdSumsAt d p A :=
  Iff.rfl

/-- **Named `Prop`: the `ℤ^d` diagram sums under the two-sided bootstrap hypothesis.**
P37-E3's `lzd_ZdDiagramSums d K A` with `f₂ ≤ 8` replaced by `f₂^{abs} ≤ 8`: for every
`0 ≤ p < p_c` with `2dp ≤ 2`, `sup_k |τ̂_p(k)| (1 - D̂(k)) ≤ 8` and `f₃(p) ≤ K`, the box
diagram sums satisfy `ltb_ZdSumsAt d p A`. Deterministic; discharged by P37-G3b. -/
def lzd_ZdDiagramSums_abs (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ltb_ZdSumsAt d p A

/-- **The two-sided `Prop` is weaker**: P37-E3's `lzd_ZdDiagramSums` implies it. -/
theorem lzd_ZdDiagramSums_abs_of (hd : 0 < d) {K A : ℝ} (h : lzd_ZdDiagramSums d K A) :
    lzd_ZdDiagramSums_abs d K A := fun p hp0 hp h1 h2 h3 =>
  h p hp0 hp h1 ((ltb_bootF_le_f2_abs hd hp0 hp).trans h2) h3

/-- The diagram bounds under the two-sided bootstrap hypothesis. -/
def ltb_DiagramBoundsAbs (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ltb_DiagAt d p A

/-- Unweighted box bound from the diagram sums at `p`. -/
theorem ltb_boxBound (hT : lzd_BoxTauLe d) {p A : ℝ} (hS : ltb_ZdSumsAt d p A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n N : ℕ) (S : Finset (Site d)) :
    ∑ x ∈ S, |lbc_PiBox d p n N x| ≤ (A * lbc_beta d) ^ max N 1 := by
  have hS' := hS n
  have hA := lzd_sum_PiBox_le p n N (fun _ => 1) (fun _ => zero_le_one) S
  have hB := lzd_box_weighted_le hT hp0 hp1 n N (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hA hB
  refine hA.trans (hB.trans ?_)
  rcases N with _ | N
  · simpa using hS'.1
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show max (N + 1) 1 = N + 1 by omega]
    exact (hS'.2.2 N).1

/-- Weighted box bound from the diagram sums at `p`. -/
theorem ltb_boxBound_cos (hT : lzd_BoxTauLe d) {p A : ℝ} (hS : ltb_ZdSumsAt d p A)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n N : ℕ) (k : Fin d → ℝ) (S : Finset (Site d)) :
    ∑ x ∈ S, (1 - Real.cos (htc_dot k x)) * |lbc_PiBox d p n N x| ≤
      (A * lbc_beta d) ^ max (N - 1) 1 * (1 - htc_Dhat k) := by
  have hS' := hS n
  have hw := lzd_one_sub_cos_nonneg (d := d) k
  refine (lzd_sum_PiBox_le p n N _ hw S).trans
    ((lzd_box_weighted_le hT hp0 hp1 n N _ hw).trans ?_)
  rcases N with _ | N
  · simpa using hS'.2.1 k
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact (hS'.2.2 N).2 k

/-- **The diagram bounds at `p`** from box convergence at `p`, `lzd_BoxTauLe` and the diagram
sums at `p`. -/
theorem ltb_diagAt (hT : lzd_BoxTauLe d) {p A : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hconv : ∀ N x, Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 (lbc_Pi d p N x)))
    (hS : ltb_ZdSumsAt d p A) : ltb_DiagAt d p A := by
  intro N
  refine ⟨fun S => ?_, fun k S => ?_⟩
  · have := lzd_le_of_tendsto (fun _ => 1) (hconv N) S
      (fun n => by simpa using ltb_boxBound hT hS hp0 hp1 n N S)
    simpa using this
  · exact lzd_le_of_tendsto (fun x => 1 - Real.cos (htc_dot k x)) (hconv N) S
      (fun n => ltb_boxBound_cos hT hS hp0 hp1 n N k S)

/-- **Two-sided diagram bounds** from `lbc_BoxLimit`, `lzd_BoxTauLe` and
`lzd_ZdDiagramSums_abs`. -/
theorem ltb_diagramBoundsAbs {K A : ℝ} (hL : lbc_BoxLimit d) (hT : lzd_BoxTauLe d)
    (hS : lzd_ZdDiagramSums_abs d K A) : ltb_DiagramBoundsAbs d K A :=
  fun p hp0 hp h1 h2 h3 => ltb_diagAt hT hp0 (hp.le.trans (tri_pc_le_one d))
    ((hL p hp0 hp).1) (hS p hp0 hp h1 h2 h3)

/-! ## F. The lace input and the bootstrap, two-sided -/

/-- **The lace-expansion input under the two-sided bootstrap hypothesis**: `lsb_LaceInput d K`
with `f₂ ≤ 8` replaced by `f₂^{abs} ≤ 8`. -/
def ltb_LaceInputAbs (d : ℕ) (K : ℝ) : Prop :=
  ∃ Pi : ℝ → (Fin d → ℝ) → ℝ, ∀ p : ℝ, 0 ≤ p → p < pc d →
    lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
      (∀ k, (htc_tauHat d p k).re * (1 - 2 * d * p * htc_Dhat k * (1 + Pi p k)) = 1 + Pi p k) ∧
      (∀ k, |Pi p k| ≤ 1 / 4 ∧ |Pi p 0 - Pi p k| ≤ 1 / 4 * (1 - htc_Dhat k)) ∧
      lsb_f3 d p ≤ K / 2

/-- **The two-sided three-function bootstrap closes.** Under `ltb_LaceInputAbs d K`
(`K > 0`), for every `0 ≤ p < p_c`: `2dp ≤ 4/3`, `|τ̂_p(k)| (1 - D̂(k)) ≤ 7` for all `k`, and
`f₃(p) ≤ K/2`. -/
theorem ltb_bootstrap_closes (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputAbs d K) :
    ∀ p : ℝ, 0 ≤ p → p < pc d →
      lsb_f1 d p ≤ 4 / 3 ∧ lsb_f2_abs d p ≤ 7 ∧ lsb_f3 d p ≤ K / 2 := by
  obtain ⟨Pi, hPi⟩ := h
  refine lsb_bootstrap3 (b₁ := 2) (b₂ := 8) (b₃ := K) (by norm_num) (by norm_num) (by linarith)
    (fun r hr => ⟨lsb_continuousOn_f1 r, ltb_continuousOn_f2_abs hd hr,
      lsb_continuousOn_f3 hd hr⟩)
    ⟨by norm_num [lsb_f1], (ltb_f2_abs_zero hd).trans (by norm_num),
      by rw [lsb_f3_zero]; linarith⟩ ?_
  intro p hp0 hp h1 h2 h3
  obtain ⟨hid, hb, hf3⟩ := hPi p hp0 hp h1 h2 h3
  have h0 := hb 0
  have hA0 : |(1 + Pi p 0) - 1| ≤ 1 / 4 := by simpa using h0.1
  have hA0pos : 3 / 4 ≤ 1 + Pi p 0 := by have := (abs_le.mp h0.1).1; linarith
  have hμ : 0 ≤ 2 * (d : ℝ) * p := by positivity
  have hμA0 : 2 * (d : ℝ) * p * (1 + Pi p 0) < 1 := by
    have hid0 := hid 0
    rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at hid0
    have hchi := tri_chi_pos hd hp0 hp
    by_contra hc
    push Not at hc
    have : tri_chi d p * (1 - 2 * d * p * (1 + Pi p 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hchi.le (by linarith)
    linarith
  refine ⟨?_, ?_, hf3⟩
  · unfold lsb_f1
    nlinarith
  · refine ciSup_le fun k => ?_
    have hk := hb k
    have hAk : |(1 + Pi p k) - 1| ≤ 1 / 4 := by simpa using hk.1
    have hdiff : |(1 + Pi p 0) - (1 + Pi p k)| ≤ 1 / 4 * (1 - htc_Dhat k) := by
      simpa using hk.2
    exact ltb_improve_abs hμ (by norm_num) le_rfl (htc_Dhat_le_one hd k)
      (htc_neg_one_le_Dhat hd k) hAk hA0 hdiff hμA0 (hid k)

/-- **Two-sided lace input ⇒ Fourier infrared bound** (constant `7`), via `f₂ ≤ f₂^{abs}`. -/
theorem ltb_fourierIR (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputAbs d K) :
    htc_FourierIRBound d :=
  ⟨7, by norm_num, fun p hp0 hp k => (htc_bootG_le_bootF hd hp0 hp k).trans
    ((ltb_bootF_le_f2_abs hd hp0 hp).trans (ltb_bootstrap_closes hd hK h p hp0 hp).2.1)⟩

/-- **Two-sided infrared bound**: `|τ̂_p(k)| ≤ 7 / (1 - D̂(k))` in product form, for every
`0 ≤ p < p_c`. -/
theorem ltb_abs_tauHat_IR (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : ltb_LaceInputAbs d K)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : Fin d → ℝ) :
    |(htc_tauHat d p k).re| * (1 - htc_Dhat k) ≤ 7 :=
  (ltb_absG_le_f2_abs hd hp0 hp k).trans (ltb_bootstrap_closes hd hK h p hp0 hp).2.1

/-- **The two-sided lace input** from `lbc_BoxLimit` and the two-sided diagram bounds, once
`A β_d ≤ 1/64` and `K ≥ 1000` (the `f₃` improvement is `ltb_f3_le`). -/
theorem ltb_laceInputAbs (hd : 0 < d) {K A : ℝ} (hA : 0 ≤ A) (hsmall : A * lbc_beta d ≤ 1 / 64)
    (hK : 1000 ≤ K) (hL : lbc_BoxLimit d) (hD : ltb_DiagramBoundsAbs d K A) :
    ltb_LaceInputAbs d K := by
  have hx0 : 0 ≤ A * lbc_beta d := mul_nonneg hA (lbc_beta_nonneg hd)
  have hx : A * lbc_beta d ≤ 1 / 2 := hsmall.trans (by norm_num)
  refine ⟨lbc_PiHat d, fun p hp0 hp h1 h2 h3 => ?_⟩
  have hDp := hD p hp0 hp h1 h2 h3
  refine ⟨?_, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact (hL p hp0 hp).2 (fun N => (ltb_PiHatN_bounds hDp N).1) (ltb_summable_PiN hDp hx0 hx)
  · exact (ltb_abs_PiHat_le hDp hx0 hx k).trans (by linarith)
  · refine (ltb_abs_PiHat_sub_le hd hDp hx0 hx k).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (ltb_one_sub_Dhat_nonneg hd k)
  · exact (ltb_f3_le hd hA hsmall hL hDp hp0 hp h1).trans (by linarith)

/-! ## G. Assembly -/

/-- **The P37 target from the two-sided `Prop`s.** If, for one `K ≥ 1000` and one `A ≥ 0`,
`lbc_BoxLimit d`, `lzd_BoxTauLe d` and `lzd_ZdDiagramSums_abs d K A` hold for all `d ≥ d₀`,
then `∃ d₁, ∀ d ≥ d₁, tri_TriangleCondition d`. -/
theorem ltb_triangleCondition {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbc_BoxLimit d ∧ lzd_BoxTauLe d ∧ lzd_ZdDiagramSums_abs d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  set C := lsb_C 1 2 + lsb_C 1 3
  refine ⟨max d₀ (max 24 ⌈64 * A * C⌉₊), fun d hd => ?_⟩
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have h24 : 24 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hceil : ⌈64 * A * C⌉₊ ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAC : 64 * A * C ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  obtain ⟨hL, hT, hS⟩ := h d hd₀
  have hsmall : A * lbc_beta d ≤ 1 / 64 := by
    have hb := lbc_beta_le h24
    calc A * lbc_beta d ≤ A * (C / d) := mul_le_mul_of_nonneg_left hb hA
      _ = A * C / d := by ring
      _ ≤ 1 / 64 := by rw [div_le_iff₀ hdpos]; linarith
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  exact htc_triangleCondition_of_fourierIR (by omega)
    (ltb_fourierIR (by omega) hK0
      (ltb_laceInputAbs (by omega) hA hsmall hK hL (ltb_diagramBoundsAbs hL hT hS)))

/-- **The four lace `Prop`s, two-sided**: `hdp_LaceProps` with `lzd_ZdDiagramSums` replaced by
the weaker `lzd_ZdDiagramSums_abs`. -/
def ltb_LacePropsAbs (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_BoxTauLe d ∧ lzd_ZdDiagramSums_abs d K A

/-- `hdp_LaceProps` implies its two-sided version. -/
theorem ltb_lacePropsAbs_of (hd : 0 < d) {K A : ℝ} (h : hdp_LaceProps d K A) :
    ltb_LacePropsAbs d K A :=
  ⟨h.1, h.2.1, h.2.2.1, lzd_ZdDiagramSums_abs_of hd h.2.2.2⟩

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`, from
the two-sided lace `Prop`s.** The P37-F capstone `hdp_highDimPercolation` with
`lzd_ZdDiagramSums` replaced by `lzd_ZdDiagramSums_abs`: `γ = 1`, `β = 1`, `δ = 2`,
`θ(p_c) = 0` and `Δ = 2`. -/
theorem ltb_highDimPercolation {K A : ℝ} (hK : 1000 ≤ K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, ltb_LacePropsAbs d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d := by
  obtain ⟨d₁, h₁⟩ := ltb_triangleCondition hK hA (d₀ := max d₀ 1) fun d hd => by
    obtain ⟨hC, hX, hT, hS⟩ := h d (le_trans (le_max_left _ _) hd)
    exact ⟨lbx_boxLimit (by omega) hC hX, hT, hS⟩
  refine ⟨max d₁ 2, fun d hd => ?_⟩
  exact hdp_meanFieldExponents_of_triangle (le_trans (le_max_right _ _) hd)
    (h₁ d (le_trans (le_max_left _ _) hd))

end StatMech.Percolation
