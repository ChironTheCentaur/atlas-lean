/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The derivative of a sheet product on the near-axis cone: the product rule with sizes
(rung K2B-4c, step 3, item 5, region A, first part)

On the near-axis cone the derivative of each six-factor product is bounded by itself, as its value
is (`LaunchConeSheet3D`): `‖(∏ f_k)′‖ ≤ Σ_k ‖f_k′‖ ∏_{j ≠ k} |f_j|`. One factor (the weight)
carries the Gaussian `e^{−cλ²}` in its value AND in its derivative, and every other factor and
derivative is polynomial in `λ`; so every term of the sum carries the Gaussian once.

* `norm_fderiv_prod_le`: the product rule with sizes, for any finite family.
* `norm_fderiv_prod_gauss_le` (headline of this part): if the factors other than `k₀` have
  `|f_j| ≤ P l^{2N}`-type sizes `b_j`, derivative sizes `b′_j`, and the factor `k₀` has
  `|f_{k₀}| ≤ G` and `‖f_{k₀}′‖ ≤ G′`, then
  `‖(∏ f)′‖ ≤ G′ ∏_{j≠k₀} b_j + G Σ_{k≠k₀} b′_k ∏_{j≠k, k₀} b_j`: every term has `G` or `G′`.

What this does NOT do: the per-factor derivative sizes at the true launch on the cone (the joint
derivative of `λ`, `s`, the directions, `κ`, the weight and the density), which are the content
of the cone derivative; they are hypotheses here.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.Scattering.LaunchConeDeriv3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [DecidableEq ι]

/-- **The product rule with sizes.** -/
theorem norm_fderiv_prod_le {u : Finset ι} {g : ι → X → ℝ} {g' : ι → X →L[ℝ] ℝ} {x : X}
    {b b' : ι → ℝ} (hg : ∀ i ∈ u, HasFDerivAt (g i) (g' i) x)
    (hb : ∀ i ∈ u, |g i x| ≤ b i) (hb' : ∀ i ∈ u, ‖g' i‖ ≤ b' i) :
    HasFDerivAt (∏ i ∈ u, g i ·) (∑ i ∈ u, (∏ j ∈ u.erase i, g j x) • g' i) x ∧
      ‖∑ i ∈ u, (∏ j ∈ u.erase i, g j x) • g' i‖ ≤
        ∑ i ∈ u, (∏ j ∈ u.erase i, b j) * b' i := by
  refine ⟨HasFDerivAt.finsetProd hg, ?_⟩
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_prod]
  have hb0 : ∀ j ∈ u.erase i, 0 ≤ |g j x| := fun j _ => abs_nonneg _
  exact mul_le_mul (Finset.prod_le_prod₀ hb0 fun j hj => hb j (mem_of_mem_erase hj)) (hb' i hi)
    (norm_nonneg _) (prod_nonneg fun j hj => (abs_nonneg _).trans (hb j (mem_of_mem_erase hj)))

/-- **Every term carries the distinguished factor.** Splitting the product-rule sum at `k₀`:
the `k₀` term has `b′_{k₀}`, every other term has `b_{k₀}` in its product. -/
theorem sum_prod_erase_split {u : Finset ι} {k₀ : ι} (hk : k₀ ∈ u) (b b' : ι → ℝ) :
    ∑ i ∈ u, (∏ j ∈ u.erase i, b j) * b' i =
      (∏ j ∈ u.erase k₀, b j) * b' k₀ +
        b k₀ * ∑ i ∈ u.erase k₀, (∏ j ∈ (u.erase k₀).erase i, b j) * b' i := by
  rw [← add_sum_erase u _ hk, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hik : k₀ ∈ u.erase i := mem_erase.2 ⟨fun h => (ne_of_mem_erase hi) h.symm, hk⟩
  rw [← mul_prod_erase (u.erase i) b hik, Finset.erase_right_comm]
  ring

/-- **Headline (this part): the derivative of a product with one small factor.** -/
theorem norm_fderiv_prod_gauss_le {u : Finset ι} {g : ι → X → ℝ} {g' : ι → X →L[ℝ] ℝ} {x : X}
    {b b' : ι → ℝ} {k₀ : ι} (hk : k₀ ∈ u) (hg : ∀ i ∈ u, HasFDerivAt (g i) (g' i) x)
    (hb : ∀ i ∈ u, |g i x| ≤ b i) (hb' : ∀ i ∈ u, ‖g' i‖ ≤ b' i) :
    ‖∑ i ∈ u, (∏ j ∈ u.erase i, g j x) • g' i‖ ≤
      (∏ j ∈ u.erase k₀, b j) * b' k₀ +
        b k₀ * ∑ i ∈ u.erase k₀, (∏ j ∈ (u.erase k₀).erase i, b j) * b' i := by
  rw [← sum_prod_erase_split hk]
  exact (norm_fderiv_prod_le hg hb hb').2

end MathlibExt.Analysis.Scattering.LaunchConeDeriv3D
