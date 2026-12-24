/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutSlice

/-!
# Weighted `L²` bounds for smeared products (Qiu, `sec:raw`, piece 3e-3d)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: "the two norms are bounded by ordinary `L²` norms and hence by Hölder and
`eq:fixed`". `CutSlice.norm_toLp_prod_smAt_sq_le` needs one bound `C` for every factor; here the
product is multilinear in the coefficients, so each factor carries its own `ℓ²` norm:

* `norm_toLp_prod_smAt_le`: `‖∏_{i ∈ s} smAt (Y_i) φ_i‖ ≤ fixedB K n s · ∏_{i ∈ s} ‖φ_i‖_{ℓ²}`
  (sites in `symBox R`, `R ≤ K n`), with `fixedB = 2^{|s|+1} fixedRoot(K, n, 2|s|, 1)^{|s|}`;
* `norm_toLp_prod_star_smAt_le`: the same for the conjugated product.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BoundedContinuousFunction

namespace StatMech.Ising.Scaling.CutBound

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.SmearedCorrelation StatMech.Ising.Scaling.SmearedObservables
open StatMech.Ising.Scaling.CutSlice

variable {d : ℕ}

/-- The `ℓ²` norm of a coefficient function. -/
noncomputable def l2 (φ : Site d →₀ ℂ) : ℝ := Real.sqrt (∑ z ∈ φ.support, ‖φ z‖ ^ 2)

theorem l2_nonneg (φ : Site d →₀ ℂ) : 0 ≤ l2 φ := Real.sqrt_nonneg _

theorem eq_zero_of_l2_eq_zero {φ : Site d →₀ ℂ} (h : l2 φ = 0) : φ = 0 := by
  rw [l2, Real.sqrt_eq_zero (sum_nonneg fun _ _ => by positivity)] at h
  ext z
  by_cases hz : z ∈ φ.support
  · have := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h z hz
    simpa using this
  · exact Finsupp.notMem_support_iff.1 hz

theorem smAt_zero (Y : Site d) : smAt Y (0 : Site d →₀ ℂ) = 0 := by
  ext ω; simp [smAt_apply]

theorem smAt_smul (Y : Site d) (c : ℂ) (φ : Site d →₀ ℂ) : smAt Y (c • φ) = c • smAt Y φ := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_smul, smAt_zero]
  ext ω
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smAt_apply,
    Finsupp.support_smul_eq hc, Finsupp.smul_apply, mul_sum, mul_assoc]

theorem l2_smul_inv {φ : Site d →₀ ℂ} (h : l2 φ ≠ 0) :
    ∑ z ∈ (((l2 φ : ℂ)⁻¹) • φ).support, ‖((((l2 φ : ℝ) : ℂ)⁻¹) • φ) z‖ ^ 2 = 1 := by
  have hpos : 0 < l2 φ := lt_of_le_of_ne (l2_nonneg φ) (Ne.symm h)
  rw [Finsupp.support_smul_eq (inv_ne_zero (by exact_mod_cast h))]
  simp only [Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos, mul_pow, ← mul_sum]
  have hs : ∑ z ∈ φ.support, ‖φ z‖ ^ 2 = l2 φ ^ 2 := by
    rw [l2, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
  rw [hs, inv_pow, inv_mul_cancel₀ (by positivity)]

/-- The constant of the weighted bound. -/
noncomputable def fixedB (d K n : ℕ) (m : ℕ) : ℝ :=
  2 ^ (m + 1) * fixedRoot d K n ((2 * m : ℕ) : ℝ) 1 ^ m

theorem fixedB_nonneg (d K n m : ℕ) : 0 ≤ fixedB d K n m := by
  unfold fixedB; have := Real.sqrt_nonneg (8 * ((4 * (2 * K) + 2 : ℕ) : ℝ) ^ d *
    ((2 * m : ℕ) : ℝ) * boxSum (critG d) n * 1)
  unfold fixedRoot; positivity

theorem norm_toLp_one :
    ‖(1 : ConfigSpace (Site d) →ᵇ ℂ).toLp 2 (critFree d) ℂ‖ = 1 := by
  have h := norm_toLp_sq (critFree d) (1 : ConfigSpace (Site d) →ᵇ ℂ)
  have h1 : ∫ ω, ‖(1 : ConfigSpace (Site d) →ᵇ ℂ) ω‖ ^ 2 ∂(critFree d) = 1 := by simp
  rw [h1] at h
  have h0 := norm_nonneg ((1 : ConfigSpace (Site d) →ᵇ ℂ).toLp 2 (critFree d) ℂ)
  nlinarith [h]

/-- Rescaling every factor to unit `ℓ²` norm. -/
theorem prod_smAt_eq_smul {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (h : ∀ i ∈ s, l2 (φ i) ≠ 0) :
    ∏ i ∈ s, smAt (Y i) (φ i) =
      ((∏ i ∈ s, l2 (φ i) : ℝ) : ℂ) • ∏ i ∈ s, smAt (Y i) ((((l2 (φ i) : ℝ) : ℂ)⁻¹) • φ i) := by
  ext ω
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, prod_apply',
    smAt_smul, prod_mul_distrib]
  rw [← mul_assoc, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [prod_congr rfl fun i hi => mul_inv_cancel₀ (by exact_mod_cast h i hi), prod_const_one,
    one_mul]

/-- **Weighted `eq:fixed` bound**: each factor carries its own `ℓ²` norm. -/
theorem norm_toLp_prod_smAt_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (hY : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ symBox d R) :
    ‖(∏ i ∈ s, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ‖ ≤
      fixedB d K n s.card * ∏ i ∈ s, l2 (φ i) := by
  classical
  by_cases h0 : ∃ i ∈ s, l2 (φ i) = 0
  · obtain ⟨i, hi, h⟩ := h0
    rw [prod_eq_zero hi (by rw [eq_zero_of_l2_eq_zero h, smAt_zero]), map_zero, norm_zero]
    exact mul_nonneg (fixedB_nonneg _ _ _ _) (prod_nonneg fun _ _ => l2_nonneg _)
  push Not at h0
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp only [prod_empty, card_empty, fixedB, zero_add, pow_one, pow_zero, mul_one]
    rw [norm_toLp_one]; norm_num
  rw [prod_smAt_eq_smul s Y φ h0, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (prod_nonneg fun _ _ => l2_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => l2_nonneg _)
  have hsq := norm_toLp_prod_smAt_sq_le hd hn hR s hs Y (fun i => (((l2 (φ i) : ℝ) : ℂ)⁻¹) • φ i)
    (fun i hi z hz => hY i hi z (Finsupp.support_smul hz)) (C := 1)
    (fun i hi => (l2_smul_inv (h0 i hi)).le)
  simp only [Real.rpow_natCast] at hsq
  have hB : 2 ^ (2 * s.card) * 4 * fixedRoot d K n ((2 * s.card : ℕ) : ℝ) 1 ^ (2 * s.card) =
      fixedB d K n s.card ^ 2 := by
    rw [fixedB]; ring
  rw [hB] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (fixedB_nonneg _ _ _ _) two_ne_zero).1 hsq

theorem norm_toLp_prod_star {ι : Type*} (s : Finset ι) (F : ι → ConfigSpace (Site d) →ᵇ ℂ) :
    ‖(∏ i ∈ s, star (F i)).toLp 2 (critFree d) ℂ‖ = ‖(∏ i ∈ s, F i).toLp 2 (critFree d) ℂ‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_toLp_sq, norm_toLp_sq]
  congr 1; funext ω
  rw [prod_apply', prod_apply']
  simp only [BoundedContinuousFunction.star_apply]
  rw [norm_prod, norm_prod]
  simp only [norm_star]

/-- The weighted bound for the conjugated product. -/
theorem norm_toLp_prod_star_smAt_le (hd : 2 < d) {K n R : ℕ} (hn : 2 ≤ n) (hR : R ≤ K * n)
    {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ)
    (hY : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ symBox d R) :
    ‖(∏ i ∈ s, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ‖ ≤
      fixedB d K n s.card * ∏ i ∈ s, l2 (φ i) := by
  rw [norm_toLp_prod_star]
  exact norm_toLp_prod_smAt_le hd hn hR s Y φ hY

end StatMech.Ising.Scaling.CutBound
