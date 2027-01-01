/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchFactorFeed3D

/-!
# `factor_bounds` with per-factor constants (K2B-4c, step 3, part k)

`LaunchFactorFeed3D.factor_bounds_of_rel` asks for ONE `η, η′, L` shared by every factor and by
the envelope `Γ`. The factors of the box kernel (`W′ ·` conjugation from
`LaunchWeightConj3D.rel_weightConj`, the tensor entries from `rel_tensor`, the density from
`LaunchDensRel3D.rel_det3`) come with their own constants. `factor_bounds_of_rels` takes them as
they come and uses the sums
  `η = Σ ηᵢ`, `η′ = Σ η′ᵢ`, `L = L_Γ + Σ Lᵢ`,
so the consumer's three smallness conditions read `Σ ηᵢ ≤ C₀ x d`, `(Σ ηᵢ)(L_Γ + Σ Lᵢ) ≤ C₁ x`,
`Σ η′ᵢ ≤ C₂ x`, and `Γ` keeps its own log-derivative bound `L_Γ`.

Audit G11 applies unchanged: at large `μ` the `ηᵢ` grow polynomially, so `C₀, C₁` are stated
pointwise and absorbed by `Γ`'s Gaussian after this theorem, not before.
-/

@[expose] public section

noncomputable section

open Real Finset

open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D (factorConst)
open MathlibExt.Analysis.Scattering.LaunchFactorFeed3D (factor_bounds_of_rel)

namespace MathlibExt.Analysis.Scattering.LaunchFactorSum3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}

/-- **`factor_bounds` with per-factor constants**, summed. -/
theorem factor_bounds_of_rels (s : Finset ι) {f g : ι → X → ℝ} {f' g' : ι → X →L[ℝ] ℝ}
    {Γ : X → ℝ} {Γ' : X →L[ℝ] ℝ} {p : X} {G η η' L : ι → ℝ} {LΓ B C₀ C₁ C₂ x d w : ℝ}
    (hη : ∀ i ∈ s, 0 ≤ η i) (hη' : ∀ i ∈ s, 0 ≤ η' i) (hL : ∀ i ∈ s, 0 ≤ L i) (hLΓ : 0 ≤ LΓ)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hw : 0 ≤ w)
    (hR : ∀ i ∈ s, Rel (f i) (g i) (f' i) (g' i) p (G i) (η i) (η' i) (L i))
    (hΓ : HasFDerivAt Γ Γ' p) (hΓp : 0 < Γ p) (hΓ' : ‖Γ'‖ ≤ LΓ * Γ p)
    (hη0 : ∑ i ∈ s, η i ≤ C₀ * x * d) (hη1 : (∑ i ∈ s, η i) * (LΓ + ∑ i ∈ s, L i) ≤ C₁ * x)
    (hη2 : ∑ i ∈ s, η' i ≤ C₂ * x)
    (henv : ∏ i ∈ s, G i ≤ B * Γ p * w) :
    |(∏ i ∈ s, f i p - ∏ i ∈ s, g i p) / Γ p| ≤
        factorConst s.card B C₀ C₁ C₂ * x * d * w ∧
    ∃ E' : X →L[ℝ] ℝ,
      HasFDerivAt (fun y => (∏ i ∈ s, f i y - ∏ i ∈ s, g i y) / Γ y) E' p ∧
      ‖E'‖ ≤ factorConst s.card B C₀ C₁ C₂ * x * w := by
  have sη : 0 ≤ ∑ i ∈ s, η i := sum_nonneg hη
  have sη' : 0 ≤ ∑ i ∈ s, η' i := sum_nonneg hη'
  have sL : 0 ≤ ∑ i ∈ s, L i := sum_nonneg hL
  refine factor_bounds_of_rel (f' := f') (g' := g') s sη hB hC₀ hC₁ hC₂ hx hd hw
    (fun i hi => ?_) hΓ hΓp ?_ hη0 hη1 hη2 henv
  · exact (hR i hi).mono le_rfl (single_le_sum hη hi) (single_le_sum hη' hi)
      ((single_le_sum hL hi).trans (le_add_of_nonneg_left hLΓ)) sη sη' (by positivity)
  · exact hΓ'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right sL) hΓp.le)

end MathlibExt.Analysis.Scattering.LaunchFactorSum3D
