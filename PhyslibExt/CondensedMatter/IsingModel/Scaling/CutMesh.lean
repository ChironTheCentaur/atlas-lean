/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutSuffix

/-!
# Decay of `H` at one configuration, in exponential form (Qiu, `sec:raw`, piece 3e-4b)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`. With `ψ = psiCut k q r' n'`:

* `norm_Hcut_le_suffB`: `|H_ψ(Y)| ≤ suffB` (the zeroth difference across an empty cut);
* `norm_Hcut_le_exp`: with all coordinate differences of distinct labels `≥ G`, and
  `2^{3k}·2q/n' + q/2ℓ ≤ c q / n`, `|H_ψ(Y)| ≤ suffB · e^{−M}`, `M = q log max(1, ‖ξ‖/(πcq))`;
* `suffB_le`: `suffB ≤ 2^{k+2} (27 · 8 (8K+2)^3 · 2k)^{k/2}` once `2S + 1 ≤ 3n`, uniformly in `n`.
-/

@[expose] public section

open MeasureTheory Finset

namespace StatMech.Ising.Scaling.CutMesh

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.CutPlanes StatMech.Ising.Scaling.CutBound
open StatMech.Ising.Scaling.HcutSmeared StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.CutSuffix
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.CutoffCalculus

theorem psiCut_eq_prodCut_zero (k q r' n' : ℕ) :
    psiCut k q r' n' =
      prodCut fun a => (bdiff ^ (fun _ : Fin (k * 3) => 0) a) (cutoffFs q r' n') := by
  simp only [psiCut, pow_zero, one_apply_eq_self]

/-- **The direct bound** `|H_ψ(Y)| ≤ suffB`. -/
theorem norm_Hcut_le_suffB {k n : ℕ} (hn : 2 ≤ n) {q r' n' : ℕ} (hq : 1 ≤ q) (hqn : 2 * q ≤ n')
    (ξ : Fin (k * 3) → ℝ) (Y : Fin k → Site 3) {K R : ℕ} (hR : R ≤ K * n)
    (hY : ∀ i (z : Site 3), (∀ l, |z l| ≤ suppS r' n' q) → Y i + z ∈ symBox 3 R) :
    ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ ≤ suffB k K n r' n' q := by
  have h := norm_term_le hn hq hqn ξ Y 0 ∅ 1 le_rfl (4 * 1 + 4 * suppS r' n' q) le_rfl
    (fun i hi => absurd hi (notMem_empty i)) hR hY (p := 0) (Nat.zero_le q)
    (m := fun _ => 0) (fun _ => Nat.zero_le q) (T := 1) (by simp)
  rw [pow_zero, one_apply_eq_self, ← psiCut_eq_prodCut_zero, pow_zero, mul_one,
    mul_one] at h
  exact h

/-- `min(1, (A/x)^q)` in exponential form. -/
theorem le_mul_exp_of_le {H B x A : ℝ} {q : ℕ} (hA : 0 < A)
    (h1 : H ≤ B) (h2 : H * x ^ q ≤ B * A ^ q) :
    H ≤ B * Real.exp (-(q * Real.log (max 1 (x / A)))) := by
  rcases le_total x A with hxA | hxA
  · rw [max_eq_left ((div_le_one hA).2 hxA), Real.log_one, mul_zero, neg_zero, Real.exp_zero,
      mul_one]
    exact h1
  · have hxA1 : 1 ≤ x / A := (one_le_div hA).2 hxA
    have hx0 : 0 < x := hA.trans_le hxA
    rw [max_eq_right hxA1, ← Real.log_rpow (by positivity), Real.rpow_natCast,
      Real.exp_neg, Real.exp_log (by positivity), div_pow, inv_div]
    rw [mul_div_assoc']
    rw [le_div_iff₀ (by positivity)]
    exact h2

/-- **The decay of `H` at one configuration with separated coordinates.** -/
theorem norm_Hcut_le_exp {k n : ℕ} (hn : 2 ≤ n) {q r' n' : ℕ} (hq : 1 ≤ q)
    (hqn : 2 * q ≤ n') (ξ : Fin (k * 3) → ℝ) (hξ : ∀ a, |ξ a| ≤ Real.pi * n)
    (Y : Fin k → Site 3) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (G : ℤ) (hG : 4 * (ℓ : ℤ) + 4 * suppS r' n' q ≤ G)
    (hsep : ∀ l, ∀ i i', i ≠ i' → G ≤ |Y i l - Y i' l|) {K R : ℕ} (hR : R ≤ K * n)
    (hY : ∀ i (z : Site 3), (∀ l, |z l| ≤ suppS r' n' q) → Y i + z ∈ symBox 3 R)
    {c : ℝ} (hc0 : 0 < c) (hc : (2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓ) ≤ c * q / n) :
    ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ ≤
      suffB k K n r' n' q * Real.exp (-(q * Real.log (max 1 (‖ξ‖ / (Real.pi * c * q))))) := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by positivity
  have hB := suffB_nonneg k K n r' n' q
  refine le_mul_exp_of_le (by positivity)
    (norm_Hcut_le_suffB hn hq hqn ξ Y hR hY) ?_
  have hm := norm_Hcut_le_of_margin hn hq hqn ξ hξ Y ℓ hℓ G hG hsep hR hY
  have hc' : ((2 : ℝ) ^ (k * 3) * (2 * q / n') + q / (2 * ℓ)) ^ q ≤ (c * q / n) ^ q :=
    pow_le_pow_left₀ (by positivity) hc q
  have key := hm.trans (mul_le_mul_of_nonneg_left hc' hB)
  rw [div_pow, div_pow, mul_pow] at key
  have hpn : (0 : ℝ) < Real.pi ^ q * (n : ℝ) ^ q := by positivity
  have hnq : (0 : ℝ) < (n : ℝ) ^ q := by positivity
  have e1 : ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ *
      (‖ξ‖ ^ q / (Real.pi ^ q * (n : ℝ) ^ q)) * (Real.pi ^ q * (n : ℝ) ^ q) =
      ‖Hcut n ξ (flatCorr n k) (psiCut k q r' n') (flatSite k Y)‖ * ‖ξ‖ ^ q := by
    field_simp
  have e2 : suffB k K n r' n' q * (c ^ q * (q : ℝ) ^ q / (n : ℝ) ^ q) *
      (Real.pi ^ q * (n : ℝ) ^ q) = suffB k K n r' n' q * (Real.pi * c * q) ^ q := by
    rw [mul_pow, mul_pow]; field_simp
  rw [← e1, ← e2]
  rw [mul_pow] at key
  exact mul_le_mul_of_nonneg_right key hpn.le

/-- **The constant is uniform in `n`.** -/
theorem suffB_le (k K n r' n' q : ℕ) (hn : 0 < n) (hS : 2 * suppS r' n' q + 1 ≤ 3 * n) :
    suffB k K n r' n' q ≤
      2 ^ (k + 2) *
        Real.sqrt (27 * (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ 3 * ((2 * k : ℕ) : ℝ))) ^ k := by
  set a : ℝ := 8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ 3 * ((2 * k : ℕ) : ℝ)
  have ha : 0 ≤ a := by positivity
  set χ := boxSum (critG 3) n
  have hχ : 0 < χ := critical_boxSum_pos (by norm_num) n
  have hN : fieldNorm 3 n = Real.sqrt ((n : ℝ) ^ 3 * χ) := rfl
  have hNpos : 0 < fieldNorm 3 n := (fieldNorm_pos n).2 hn
  have hR : fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 = Real.sqrt (a * χ) := by
    unfold fixedRoot; congr 1; ring
  have hS' : (2 * (suppS r' n' q : ℝ) + 1) ^ 3 ≤ 27 * (n : ℝ) ^ 3 := by
    have h0 : (0 : ℝ) ≤ 2 * (suppS r' n' q : ℝ) + 1 := by unfold suppS; push_cast; positivity
    have : (2 * (suppS r' n' q : ℝ) + 1) ≤ 3 * n := by exact_mod_cast hS
    calc _ ≤ (3 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ h0 this 3
      _ = _ := by ring
  have hfac : fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 * Real.sqrt ((2 * suppS r' n' q + 1) ^ 3) ≤
      Real.sqrt (27 * a) * fieldNorm 3 n := by
    rw [hR, hN, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc a * χ * (2 * (suppS r' n' q : ℝ) + 1) ^ 3 ≤ a * χ * (27 * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hS' (by positivity)
      _ = _ := by ring
  unfold suffB
  rw [show (fieldNorm 3 n ^ k)⁻¹ * (2 ^ (k + 2) * fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 ^ k) *
      Real.sqrt ((2 * suppS r' n' q + 1) ^ 3) ^ k = 2 ^ (k + 2) *
      ((fixedRoot 3 K n ((2 * k : ℕ) : ℝ) 1 * Real.sqrt ((2 * suppS r' n' q + 1) ^ 3)) ^ k /
        fieldNorm 3 n ^ k) by rw [mul_pow]; field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (pow_pos hNpos k), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hfac k

theorem norm_cutoffFs_le (q r' n' : ℕ) (z : ℤ) : ‖cutoffFs q r' n' z‖ ≤ 1 := by
  rw [cutoffFs_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cutoff_mem_unit q r' n' z).1]
  exact (cutoff_mem_unit q r' n' z).2

/-- **The slice constant** of `CutPlanes.exists_Hcut_slice_of_gap` for `ψ` is at most `suffB`. -/
theorem slice_const_le {k : ℕ} (K n q r' n' : ℕ) (U : Finset (Fin k)) :
    (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card *
      ∏ i, l2 (ptProd k (fun _ => cutoffFs q r' n') i)) ≤ suffB k K n r' n' q := by
  have hS0 : 0 ≤ suppS r' n' q := by unfold suppS; positivity
  have hl2 := prod_l2_ptProd_le (k := k) (fun _ => cutoffFs q r' n') (suppS r' n' q) hS0
    (fun _ => 1)
    (fun _ z => norm_cutoffFs_le q r' n' z) (fun _ z hz => by
      have := support_cutoffFs q r' n' z hz; unfold suppS; linarith)
  rw [prod_const_one, mul_one] at hl2
  have hFB := fixedB_mul_le K n Uᶜ.card U.card
  rw [card_compl_add_card, Fintype.card_fin] at hFB
  have hN : 0 ≤ (fieldNorm 3 n ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg (Real.sqrt_nonneg _) _)
  unfold suffB
  rw [mul_assoc (fieldNorm 3 n ^ k)⁻¹ (2 ^ (k + 2) * _)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul hFB hl2 (prod_nonneg fun _ _ => l2_nonneg _)
    (mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _))) hN

end StatMech.Ising.Scaling.CutMesh
