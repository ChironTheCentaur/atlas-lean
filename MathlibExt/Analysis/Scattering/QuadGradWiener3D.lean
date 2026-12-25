/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Forward problem, part 3: Wiener bounds (Lemma W)

Rung R1 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3, Lemma W). Work in progress: the lattice sum
`Σ_{k ∈ ℤ³} (1 + |k|²)⁻² < ∞` used in the Cauchy–Schwarz step.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- Products of a summable nonnegative sequence over `Fin n → ℤ` are summable. -/
theorem summable_prod_fin (g : ℤ → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    ∀ n : ℕ, Summable fun k : Fin n → ℤ => ∏ j, g (k j)
  | 0 => Summable.of_finite
  | n + 1 => by
      have h := Summable.mul_of_nonneg hg (summable_prod_fin g hg hg0 n) (fun x => hg0 x)
        (fun k => Finset.prod_nonneg fun j _ => hg0 _)
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff]
      convert h using 2 with p
      simp [Fin.consEquiv, Fin.prod_univ_succ]

lemma summable_one_add_sq_rpow : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
  refine (Real.summable_abs_int_rpow (b := 4 / 3) (by norm_num)).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  calc (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) ≤ ((n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by norm_num)
    _ = |(n : ℝ)| ^ (-(4 / 3 : ℝ)) := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        norm_num

/-- `Σ_{k ∈ ℤ³} (1 + |k|²)⁻² < ∞`. -/
theorem summable_one_add_kn_sq_inv_sq : Summable fun k : Z3 => ((1 + kn k ^ 2) ^ 2)⁻¹ := by
  have hP := summable_prod_fin _ summable_one_add_sq_rpow (fun n => by positivity) 3
  refine hP.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hkn : kn k ^ 2 = ∑ j, ((k j : ℝ)) ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : ∏ j, (1 + ((k j : ℝ)) ^ 2) ≤ (1 + kn k ^ 2) ^ 3 := by
    have : (1 + kn k ^ 2) ^ 3 = ∏ _j : Fin 3, (1 + kn k ^ 2) := by simp
    rw [this]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => by
      have := Finset.single_le_sum (f := fun i => ((k i : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
      linarith
  have hpos : 0 < ∏ j, (1 + ((k j : ℝ)) ^ 2) := Finset.prod_pos fun j _ => by positivity
  rw [Real.finsetProd_rpow _ _ (fun j _ => by positivity)]
  have hb : 0 < 1 + kn k ^ 2 := by positivity
  calc ((1 + kn k ^ 2) ^ 2)⁻¹ = ((1 + kn k ^ 2) ^ 3) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + kn k ^ 2) 3, ← Real.rpow_mul hb.le,
          show ((3 : ℕ) : ℝ) * (-(2 / 3)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le,
          Real.rpow_natCast]
    _ ≤ (∏ j, (1 + ((k j : ℝ)) ^ 2)) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hprod (by norm_num)

end MathlibExt.Analysis.Scattering.QuadGradForward3D
