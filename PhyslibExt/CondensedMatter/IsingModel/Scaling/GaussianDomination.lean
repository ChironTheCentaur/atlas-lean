/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.GaussianMomentBound

/-!
# Gaussian Domination of the Moments of the Critical Field

Take the critical free state in any dimension, finitely many sites `x i` (repetitions allowed)
and weights `w i`, and let `Φ = ∑ w i σ_{x i}` and `Φ⁺ = ∑ |w i| σ_{x i}`. Then

  `𝔼[Φ^(2m)] ≤ (2m - 1)!! (𝔼[(Φ⁺)²])^m`   (`integral_even_pow_le`).

This is C. M. Newman's Gaussian inequality (Comm. Math. Phys. 41 (1975)). It follows from the
recursion `⟨σ_A⟩ ≤ ∑_b ⟨σ_a σ_b⟩ ⟨σ_{A ∖ {a, b}}⟩` of `GaussianMomentBound`, here in a form for
sites with repetitions (`spinCorr_newman`). The bound of `GaussianMomentBound` has the supremum of
the two-point function in place of the variance.
-/

@[expose] public section

open Finset MeasureTheory
open scoped symmDiff

namespace StatMech.Ising.Scaling.Transfer

open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

lemma spinCorr_nonneg {k : ℕ} (X : Fin k → Site d) : 0 ≤ spinCorr d k X := by
  rw [spinCorr_eq_critCorr]; exact critCorr_nonneg _

/-- Newman's recursion for sites with repetitions. -/
theorem spinCorr_newman {k : ℕ} (X : Fin (k + 2) → Site d) :
    spinCorr d (k + 2) X ≤ ∑ j : Fin (k + 1), spinCorr d 2 ![X 0, X j.succ] *
      spinCorr d k fun i => X (j.succAbove i).succ := by
  classical
  have hsq : ∀ (ω : ConfigSpace (Site d)) x, spin ω x * spin ω x = 1 := fun ω x =>
    spin_sq_eq_one ω x
  -- the remaining product
  have hrest : ∀ (j : Fin (k + 1)) (ω : ConfigSpace (Site d)),
      ∏ i, spin ω (X (j.succAbove i).succ) = (∏ i, spin ω (X i)) *
        (spin ω (X 0) * spin ω (X j.succ)) := fun j ω => by
    rw [Fin.prod_univ_succ (fun i => spin ω (X i)),
      Fin.prod_univ_succAbove (fun i : Fin (k + 1) => spin ω (X i.succ)) j]
    linear_combination (-(∏ i, spin ω (X (j.succAbove i).succ)) *
      (spin ω (X j.succ) * spin ω (X j.succ))) * hsq ω (X 0) -
      (∏ i, spin ω (X (j.succAbove i).succ)) * hsq ω (X j.succ)
  have h0 : ∀ j ∈ (univ : Finset (Fin (k + 1))), 0 ≤ spinCorr d 2 ![X 0, X j.succ] *
      spinCorr d k fun i => X (j.succAbove i).succ := fun j _ =>
    mul_nonneg (spinCorr_nonneg _) (spinCorr_nonneg _)
  by_cases hrep : ∃ j : Fin (k + 1), X j.succ = X 0
  · obtain ⟨j, hj⟩ := hrep
    refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_univ j))
    rw [spinCorr_two_eq_critCorr, hj, pairSrc_self, critCorr_empty, one_mul]
    unfold spinCorr
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [hrest j ω, hj, hsq, mul_one]
  · push Not at hrep
    -- the first site has multiplicity one
    have ha : X 0 ∈ oddSites X := by
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
      have : (univ.filter fun i => X i = X 0) = {0} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hi => ?_, fun hi => hi ▸ rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rfl
        · exact absurd hi (hrep j)
      rw [this, card_singleton]; exact odd_one
    have hex : ∀ b ∈ (oddSites X).erase (X 0), ∃ j : Fin (k + 1), X j.succ = b := fun b hb => by
      obtain ⟨hne, hb⟩ := mem_erase.mp hb
      obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd rfl hne
      · exact ⟨j, rfl⟩
    choose! J hJ using hex
    rw [spinCorr_eq_critCorr]
    refine (newman_critFree_le _ ha).trans ?_
    have hterm : ∀ b ∈ (oddSites X).erase (X 0),
        critCorr d (oddSites X ∆ pairSrc (X 0) b) * critCorr d (pairSrc (X 0) b) =
          spinCorr d 2 ![X 0, X (J b).succ] *
            spinCorr d k fun i => X ((J b).succAbove i).succ := fun b hb => by
      rw [spinCorr_two_eq_critCorr, hJ b hb, mul_comm]
      congr 1
      unfold critCorr spinCorr
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [hrest, hJ b hb, ← spinProd_mul_spinProd, ← prod_spin_eq_spinProd_oddSites,
        spinProd_pairSrc]
    rw [sum_congr rfl hterm, ← sum_image (f := fun j => spinCorr d 2 ![X 0, X j.succ] *
      spinCorr d k fun i => X (j.succAbove i).succ) (g := J) fun b hb c hc hbc => by
        rw [← hJ b hb, ← hJ c hc, hbc]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j hj _ => h0 j hj

section Moments

variable {ι : Type*} [Fintype ι]

/-- The moments of a weighted sum of spins. -/
lemma integral_sum_pow (w : ι → ℝ) (x : ι → Site d) (k : ℕ) :
    ∫ ω, (∑ i, w i * spin ω (x i)) ^ k ∂(critFree d) =
      ∑ Y : Fin k → ι, (∏ a, w (Y a)) * spinCorr d k fun a => x (Y a) := by
  classical
  have e : ∀ ω : ConfigSpace (Site d), (∑ i, w i * spin ω (x i)) ^ k =
      ∑ Y : Fin k → ι, (∏ a, w (Y a)) * ∏ a, spin ω (x (Y a)) := fun ω => by
    rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun Y _ => prod_mul_distrib
  have hc : ∀ Y : Fin k → ι, Continuous fun ω : ConfigSpace (Site d) =>
      ∏ a, spin ω (x (Y a)) := fun Y => by
    simp only [prod_spin_eq_spinProd_oddSites]; exact continuous_spinProd _
  simp only [e]
  rw [integral_finsetSum _ fun Y _ => (freeState_integrable_of_continuous (hc Y)).const_mul _]
  exact sum_congr rfl fun Y _ => integral_const_mul _ _

lemma sum_fin_cons {k : ℕ} (F : (Fin (k + 1) → ι) → ℝ) :
    ∑ Y, F Y = ∑ a, ∑ Y : Fin k → ι, F (Fin.cons a Y) := by
  classical
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_fin_insertNth {k : ℕ} (j : Fin (k + 1)) (F : (Fin (k + 1) → ι) → ℝ) :
    ∑ Y, F Y = ∑ a, ∑ Y : Fin k → ι, F (j.insertNth a Y) := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ : Fin (k + 1) => ι) j).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_fin_two (F : (Fin 2 → ι) → ℝ) : ∑ Y, F Y = ∑ a, ∑ b, F ![a, b] := by
  classical
  have h := (finTwoArrowEquiv ι).symm.sum_comp F
  rw [← h, Fintype.sum_prod_type]
  rfl

/-- **Newman's Gaussian recursion for the moments** of a sum with nonnegative weights:
`𝔼 Φ^(k+2) ≤ (k + 1) 𝔼 Φ² 𝔼 Φ^k`. -/
theorem integral_pow_add_two_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → Site d) (k : ℕ) :
    ∫ ω, (∑ i, w i * spin ω (x i)) ^ (k + 2) ∂(critFree d) ≤
      (k + 1) * (∫ ω, (∑ i, w i * spin ω (x i)) ^ 2 ∂(critFree d)) *
        ∫ ω, (∑ i, w i * spin ω (x i)) ^ k ∂(critFree d) := by
  classical
  simp only [integral_sum_pow]
  calc _ ≤ ∑ Y : Fin (k + 2) → ι, (∏ a, w (Y a)) * ∑ j : Fin (k + 1),
        spinCorr d 2 ![x (Y 0), x (Y j.succ)] *
          spinCorr d k fun i => x (Y (j.succAbove i).succ) :=
        sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
          (spinCorr_newman fun a => x (Y a))
          (prod_nonneg fun a _ => hw _)
    _ = ∑ j : Fin (k + 1), ∑ Y : Fin (k + 2) → ι, (∏ a, w (Y a)) *
        (spinCorr d 2 ![x (Y 0), x (Y j.succ)] *
          spinCorr d k fun i => x (Y (j.succAbove i).succ)) := by
        simp only [mul_sum]; exact sum_comm
    _ = ∑ _j : Fin (k + 1), (∑ Y : Fin 2 → ι, (∏ a, w (Y a)) * spinCorr d 2 fun a => x (Y a)) *
        ∑ Y : Fin k → ι, (∏ a, w (Y a)) * spinCorr d k fun a => x (Y a) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_fin_cons, sum_fin_two, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_fin_insertNth j, sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun Y _ => ?_
        have h2 : (fun c => x ((![a, b] : Fin 2 → ι) c)) = ![x a, x b] := by
          funext c; fin_cases c <;> rfl
        rw [h2, Fin.prod_univ_succ, Fin.prod_univ_succAbove _ j, Fin.prod_univ_two]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Even moments with nonnegative weights. -/
lemma integral_even_pow_le_of_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → Site d) (m : ℕ) :
    ∫ ω, (∑ i, w i * spin ω (x i)) ^ (2 * m) ∂(critFree d) ≤ ((2 * m - 1).doubleFactorial : ℝ) *
      (∫ ω, (∑ i, w i * spin ω (x i)) ^ 2 ∂(critFree d)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 0 ≤ ∫ ω, (∑ i, w i * spin ω (x i)) ^ 2 ∂(critFree d) :=
      integral_nonneg fun _ => sq_nonneg _
    refine (integral_pow_add_two_le hw x (2 * m)).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, doubleFactorial_succ_eq]
    push_cast; ring

/-- **Gaussian domination**: the even moments of `∑ w i σ_{x i}` are at most the Gaussian ones for
the variance of `∑ |w i| σ_{x i}`. -/
theorem integral_even_pow_le (w : ι → ℝ) (x : ι → Site d) (m : ℕ) :
    ∫ ω, (∑ i, w i * spin ω (x i)) ^ (2 * m) ∂(critFree d) ≤ ((2 * m - 1).doubleFactorial : ℝ) *
      (∫ ω, (∑ i, |w i| * spin ω (x i)) ^ 2 ∂(critFree d)) ^ m := by
  refine le_trans ?_ (integral_even_pow_le_of_nonneg (fun i => abs_nonneg (w i)) x m)
  simp only [integral_sum_pow]
  refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right ?_ (spinCorr_nonneg _)
  rw [← abs_prod]; exact le_abs_self _

end Moments

end StatMech.Ising.Scaling.Transfer
