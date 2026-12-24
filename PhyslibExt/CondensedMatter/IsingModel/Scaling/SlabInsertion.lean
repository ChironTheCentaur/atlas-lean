/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSpace
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Slab Operators of Bounded Insertions (rung S-slab)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Lemma `lem:slab` (`reflection.tex`): a bounded variable `B` measurable in the open slab between two
reflection planes, with its reflected conjugate `B'`, defines a bounded operator `D_l(B)` of the
reflection space with `𝓑([A], D_l(B)[C]) = 𝔼[(Θ Ā) B (τ_l C)]` and `‖D_l(B)‖ ≤ ‖B‖_∞`.

In the route of `HANDOFF_R6b4.md` (section VERDICT) `B` is the *truncated* continuum block
`B_{j,n} 1{|h² B_{j,n}| ≤ L}` of `angle.tex` eq.(block), on the limit field as a law; it is bounded
by `L h⁻²`. The norm bound is used only qualitatively there; the quantitative bound comes from
moments (rung S-cost), through `norm_truncSlab_coe_le`.

Main results:
* `insertion b τ hτ`: the `L²(μ)` operator `C ↦ b · (C ∘ τ)` for `b ∈ L^∞(μ)` and a
  measure-preserving `τ`, with `‖insertion b τ hτ C‖ ≤ ‖b‖_∞ ‖C‖₂` (`norm_insertion_le`);
* `slabK`: an insertion `D` with reflected formal adjoint `D'`, both of `L²` norm `≤ K`, preserving
  `V`, gives an operator of the reflection space of norm `≤ K` (`norm_slabK_le`; `slabOS` is the
  case `K = 1`), acting on local vectors by `D` (`slabK_coe`), with the form
  `⟪[A], D [C]⟫ = ⟪R A, D C⟫` (`inner_slabK`), and composing as the insertions do (`slabK_comp`);
* `truncSlab`: the case `D = insertion b τ`, `D' = insertion b' τ'` on `L²(μ)` with the reflection
  `A ↦ A ∘ Θ` (`reflL2`); `norm_truncSlab_le`, `truncSlab_coe`, the form
  `inner_truncSlab : ⟪[A], D_l(B)[C]⟫ = ∫ conj (A (Θ ω)) * (b ω * C (τ ω)) dμ`, and the moment
  bound `norm_truncSlab_coe_le : ‖D_l(B)[C]‖ ≤ ‖b · (C ∘ τ)‖₂`.

What is *not* here: that the truncated block is measurable in the slab and that the insertion maps
`V` into `V` and has `D'` as reflected adjoint are hypotheses (`hV`, `hV'`, `hadj`), discharged by
the limit-law thread's slab σ-algebras and the measure-preserving `Θ`, shifts.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SlabInsertion

open Filter Topology UniformSpace MeasureTheory ENNReal
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open scoped NNReal ComplexConjugate

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ## The insertion `C ↦ b · (C ∘ τ)` on `L²` -/

section Insertion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The insertion `C ↦ b · (C ∘ τ)` on `L²(μ)`, for `b ∈ L^∞(μ)` and a measure-preserving `τ`. -/
noncomputable def insertion (b : Lp ℂ ∞ μ) (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).holderL μ ∞ 2 2 b).comp
    (Lp.compMeasurePreservingₗᵢ ℂ τ hτ).toContinuousLinearMap

theorem coeFn_insertion (b : Lp ℂ ∞ μ) (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (C : Lp ℂ 2 μ) : (insertion b τ hτ C : Ω → ℂ) =ᵐ[μ] fun ω => b ω * C (τ ω) := by
  have h1 := (ContinuousLinearMap.lsmul ℂ ℂ).coeFn_holder (r := 2) b
    (Lp.compMeasurePreserving τ hτ C)
  have h2 := Lp.coeFn_compMeasurePreserving C hτ
  change (ContinuousLinearMap.lsmul ℂ ℂ).holder 2 b (Lp.compMeasurePreserving τ hτ C) =ᵐ[μ] _
  filter_upwards [h1, h2] with ω h1 h2
  rw [h1, h2]
  simp

theorem norm_insertion_le (b : Lp ℂ ∞ μ) (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (C : Lp ℂ 2 μ) : ‖insertion b τ hτ C‖ ≤ ‖b‖ * ‖C‖ := by
  change ‖(ContinuousLinearMap.lsmul ℂ ℂ).holder 2 b (Lp.compMeasurePreserving τ hτ C)‖ ≤ _
  refine ((ContinuousLinearMap.lsmul ℂ ℂ).norm_holder_apply_apply_le _ _).trans ?_
  rw [Lp.norm_compMeasurePreserving]
  have h0 := ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℂ) (R := ℂ) (E := ℂ)
  have := mul_nonneg (norm_nonneg b) (norm_nonneg C)
  nlinarith [norm_nonneg (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)]

/-- The insertion is linear in the inserted variable (used for truncation differences). -/
theorem insertion_sub (b₁ b₂ : Lp ℂ ∞ μ) (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) :
    insertion (b₁ - b₂) τ hτ = insertion b₁ τ hτ - insertion b₂ τ hτ := by
  simp only [insertion, map_sub, ContinuousLinearMap.sub_comp]

end Insertion

/-! ## Slab operators of norm `≤ K` -/

section Scaled

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F} [Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

omit [Fact ((∀ x, R (R x) = x) ∧ IsRP R V)] in
theorem scale_mem {D : F →ₗ[ℂ] F} (hD : ∀ a ∈ V, D a ∈ V) (K : ℝ) :
    ∀ a ∈ V, (((K⁻¹ : ℝ) : ℂ) • D) a ∈ V :=
  fun a ha => V.smul_mem _ (hD a ha)

omit [Fact ((∀ x, R (R x) = x) ∧ IsRP R V)] in
theorem scale_adj {D D' : F →ₗ[ℂ] F}
    (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫) (K : ℝ) :
    ∀ a ∈ V, ∀ c ∈ V,
      ⟪R ((((K⁻¹ : ℝ) : ℂ) • D) a), c⟫ = ⟪R a, (((K⁻¹ : ℝ) : ℂ) • D') c⟫ := by
  intro a ha c hc
  simp only [LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hadj a ha c hc]

omit [Fact ((∀ x, R (R x) = x) ∧ IsRP R V)] in
theorem scale_norm {D : F →ₗ[ℂ] F} {K : ℝ} (hK : 0 < K) (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) :
    ∀ a, ‖(((K⁻¹ : ℝ) : ℂ) • D) a‖ ≤ ‖a‖ := by
  intro a
  rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hK.le),
    inv_mul_le_iff₀ hK]
  exact hDc a

/-- **Slab operator of norm `≤ K`** (Qiu, Lemma `lem:slab`, with `K = ‖B‖_∞`): an insertion `D`
with reflected formal adjoint `D'`, both of `L²` norm `≤ K` and preserving `V`, extends to an
operator of the reflection space. It is `K • slabOS (K⁻¹ D) (K⁻¹ D')` for `K > 0`, and `0` (where
`D = 0` is forced) otherwise. -/
noncomputable def slabK (K : ℝ) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) :
    Completion (OSVec R V) →L[ℂ] Completion (OSVec R V) :=
  if hK : 0 < K then
    (K : ℂ) • slabOS (R := R) _ _ (scale_mem hD K) (scale_mem hD' K) (scale_adj hadj K)
      (scale_norm hK hDc) (scale_norm hK hD'c)
  else 0

/-- `‖D_l(B)‖ ≤ K`. -/
theorem norm_slabK_le {K : ℝ} (hK : 0 ≤ K) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) :
    ‖slabK (R := R) K D D' hD hD' hadj hDc hD'c‖ ≤ K := by
  unfold slabK
  split_ifs with h
  · refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]
    refine mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_slabOS_le _ _ _ _ _ _ _) (norm_nonneg _))).trans_eq
      (one_mul _)) hK
  · refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
    simp only [zero_apply, norm_zero]
    positivity

/-- On local vectors the slab operator is the insertion: `D_l(B) [C] = [D C]`. -/
@[simp]
theorem slabK_coe (K : ℝ) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) (c : OSVec R V) :
    slabK (R := R) K D D' hD hD' hadj hDc hD'c c =
      ((lift (R := R) D hD c : OSVec R V) : Completion (OSVec R V)) := by
  unfold slabK
  split_ifs with h
  · rw [smul_apply, slabOS, slab_coe, ← Completion.coe_smul]
    congr 1
    refine ext' ?_
    simp only [vec_smul, vec_lift, LinearMap.smul_apply, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul]
  · have h0 : D c.vec = 0 := by
      have := hDc c.vec
      have : K * ‖c.vec‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (norm_nonneg _)
      exact norm_le_zero_iff.1 (by linarith)
    have : lift (R := R) D hD c = 0 := ext' (by simp [h0]; rfl)
    rw [this]
    simp

/-- The form of the slab operator on local vectors: `⟪[A], D_l(B) [C]⟫ = ⟪R A, D C⟫`. -/
theorem inner_slabK (K : ℝ) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) (a c : OSVec R V) :
    ⟪(a : Completion (OSVec R V)), slabK (R := R) K D D' hD hD' hadj hDc hD'c c⟫ =
      ⟪R a.vec, D c.vec⟫ := by
  rw [slabK_coe, Completion.inner_coe, inner_def, vec_lift]

/-- On local vectors `‖D_l(B) [C]‖ ≤ ‖D C‖₂` (Qiu: `‖[A]‖ ≤ ‖A‖₂`); with Hölder this is the
moment bound `‖D_l(B)[C]‖ ≤ ‖B‖_4 ‖C‖_4` that rung S-cost uses. -/
theorem norm_slabK_coe_le (K : ℝ) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) (c : OSVec R V) :
    ‖slabK (R := R) K D D' hD hD' hadj hDc hD'c c‖ ≤ ‖D c.vec‖ := by
  rw [slabK_coe, Completion.norm_coe]
  exact (norm_le _).trans_eq (by rw [vec_lift])

/-- **Concatenation of adjacent slabs**: the slab operator of `D₁ ∘ D₂` (reflected adjoint
`D₂' ∘ D₁'`) is the product of the two slab operators. -/
theorem slabK_comp (K₁ K₂ K : ℝ) (D₁ D₁' D₂ D₂' : F →ₗ[ℂ] F)
    (hD₁ : ∀ a ∈ V, D₁ a ∈ V) (hD₁' : ∀ a ∈ V, D₁' a ∈ V)
    (hadj₁ : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D₁ a), c⟫ = ⟪R a, D₁' c⟫)
    (hD₁c : ∀ a, ‖D₁ a‖ ≤ K₁ * ‖a‖) (hD₁'c : ∀ a, ‖D₁' a‖ ≤ K₁ * ‖a‖)
    (hD₂ : ∀ a ∈ V, D₂ a ∈ V) (hD₂' : ∀ a ∈ V, D₂' a ∈ V)
    (hadj₂ : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D₂ a), c⟫ = ⟪R a, D₂' c⟫)
    (hD₂c : ∀ a, ‖D₂ a‖ ≤ K₂ * ‖a‖) (hD₂'c : ∀ a, ‖D₂' a‖ ≤ K₂ * ‖a‖)
    (hD : ∀ a ∈ V, (D₁ ∘ₗ D₂) a ∈ V) (hD' : ∀ a ∈ V, (D₂' ∘ₗ D₁') a ∈ V)
    (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R ((D₁ ∘ₗ D₂) a), c⟫ = ⟪R a, (D₂' ∘ₗ D₁') c⟫)
    (hDc : ∀ a, ‖(D₁ ∘ₗ D₂) a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖(D₂' ∘ₗ D₁') a‖ ≤ K * ‖a‖) :
    (slabK (R := R) K₁ D₁ D₁' hD₁ hD₁' hadj₁ hD₁c hD₁'c).comp
        (slabK (R := R) K₂ D₂ D₂' hD₂ hD₂' hadj₂ hD₂c hD₂'c) =
      slabK (R := R) K (D₁ ∘ₗ D₂) (D₂' ∘ₗ D₁') hD hD' hadj hDc hD'c := by
  ext x
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun c => ?_)
  rw [ContinuousLinearMap.comp_apply, slabK_coe, slabK_coe, slabK_coe]
  congr 1

end Scaled

/-! ## The truncated slab on `L²` of the law -/

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem coeFn_reflL2 (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (A : Lp ℂ 2 μ) :
    (reflL2 Θ hΘ A : Ω → ℂ) =ᵐ[μ] fun ω => A (Θ ω) :=
  Lp.coeFn_compMeasurePreserving A hΘ

/-- The reflection form against an insertion, as an expectation:
`⟪R A, b · (C ∘ τ)⟫ = 𝔼[conj (A ∘ Θ) · b · (C ∘ τ)]`. -/
theorem inner_reflL2_insertion (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (b : Lp ℂ ∞ μ)
    (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) (A C : Lp ℂ 2 μ) :
    ⟪reflL2 Θ hΘ A, insertion b τ hτ C⟫ = ∫ ω, conj (A (Θ ω)) * (b ω * C (τ ω)) ∂μ := by
  rw [inner_reflL2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reflL2 Θ hΘ A, coeFn_insertion b τ hτ C] with ω h1 h2
  rw [h1, h2]

/-- The reflected insertion as an expectation:
`⟪R (b · (A ∘ τ)), C⟫ = 𝔼[conj ((b · (A ∘ τ)) ∘ Θ) · C]`. -/
theorem inner_reflL2_insertion_left (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (b : Lp ℂ ∞ μ)
    (τ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) (A C : Lp ℂ 2 μ) :
    ⟪reflL2 Θ hΘ (insertion b τ hτ A), C⟫ =
      ∫ ω, conj (b (Θ ω) * A (τ (Θ ω))) * C ω ∂μ := by
  rw [inner_reflL2]
  refine integral_congr_ae ?_
  have h2 := hΘ.quasiMeasurePreserving.ae_eq_comp (coeFn_insertion b τ hτ A)
  filter_upwards [coeFn_reflL2 Θ hΘ (insertion b τ hτ A), h2] with ω h1 h2
  rw [h1]
  simp only [Function.comp_apply] at h2
  rw [h2]

variable (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **Qiu, Lemma `lem:slab`, for a bounded (truncated) insertion.** On `L²(μ)` of the law with
reflection `A ↦ A ∘ Θ` and local variables `V` (reflection positive), a bounded `b`
(in the route: the truncated block `B_{j,n} 1{|h² B_{j,n}| ≤ L}`) with shift `τ`, whose insertion
`C ↦ b · (C ∘ τ)` preserves `V` and has the insertion of `b'`, `τ'` (the reflected conjugate) as
reflected adjoint, defines the slab operator `D_l(B)` of the reflection space. -/
noncomputable def truncSlab (b b' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (hV : ∀ C ∈ V, insertion b τ hτ C ∈ V)
    (hV' : ∀ C ∈ V, insertion b' τ' hτ' C ∈ V)
    (hadj : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b' τ' hτ' C⟫) :
    Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V) :=
  slabK (‖b‖ ⊔ ‖b'‖) (insertion b τ hτ).toLinearMap (insertion b' τ' hτ').toLinearMap hV hV' hadj
    (fun C => (norm_insertion_le b τ hτ C).trans
      (mul_le_mul_of_nonneg_right le_sup_left (norm_nonneg _)))
    (fun C => (norm_insertion_le b' τ' hτ' C).trans
      (mul_le_mul_of_nonneg_right le_sup_right (norm_nonneg _)))

variable (b b' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
  (hτ' : MeasurePreserving τ' μ μ) (hV : ∀ C ∈ V, insertion b τ hτ C ∈ V)
  (hV' : ∀ C ∈ V, insertion b' τ' hτ' C ∈ V)
  (hadj : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b τ hτ A), C⟫ =
    ⟪reflL2 Θ hΘ A, insertion b' τ' hτ' C⟫)

/-- `‖D_l(B)‖ ≤ max ‖b‖_∞ ‖b'‖_∞` (Qiu: `≤ ‖B‖_∞`; for the reflected conjugate `‖b'‖ = ‖b‖`). -/
theorem norm_truncSlab_le :
    ‖truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj‖ ≤ ‖b‖ ⊔ ‖b'‖ :=
  norm_slabK_le (le_sup_of_le_left (norm_nonneg _)) _ _ _ _ _ _ _

/-- `D_l(B) [C] = [b · (C ∘ τ)]`. -/
theorem truncSlab_coe (C : OSVec (reflL2 Θ hΘ) V) :
    truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj C =
      ((mk (insertion b τ hτ C.vec) (hV _ C.vec_mem) : OSVec (reflL2 Θ hΘ) V) :
        Completion (OSVec (reflL2 Θ hΘ) V)) :=
  slabK_coe _ _ _ _ _ _ _ _ C

/-- **The form of `lem:slab`**: `𝓑([A], D_l(B)[C]) = 𝔼[(Θ Ā) B (τ_l C)]`. -/
theorem inner_truncSlab (A C : OSVec (reflL2 Θ hΘ) V) :
    ⟪(A : Completion (OSVec (reflL2 Θ hΘ) V)), truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj C⟫ =
      ∫ ω, conj (A.vec (Θ ω)) * (b ω * C.vec (τ ω)) ∂μ := by
  rw [truncSlab, inner_slabK]
  exact inner_reflL2_insertion Θ hΘ b τ hτ A.vec C.vec

/-- **The moment bound for rung S-cost**: `‖D_l(B)[C]‖ ≤ ‖b · (C ∘ τ)‖₂`, uniform in the
truncation (no `‖b‖_∞`). -/
theorem norm_truncSlab_coe_le (C : OSVec (reflL2 Θ hΘ) V) :
    ‖truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj C‖ ≤ ‖insertion b τ hτ C.vec‖ :=
  norm_slabK_coe_le _ _ _ _ _ _ _ _ C

/-- **Truncation differences**: the slab operator of `b₁ - b₂` (reflected conjugate `b₁' - b₂'`)
is the difference of the slab operators, `D_{L'} - D_L` in the route. -/
theorem truncSlab_sub (b₁ b₁' b₂ b₂' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (hV₁ : ∀ C ∈ V, insertion b₁ τ hτ C ∈ V)
    (hV₁' : ∀ C ∈ V, insertion b₁' τ' hτ' C ∈ V)
    (hadj₁ : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b₁ τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b₁' τ' hτ' C⟫)
    (hV₂ : ∀ C ∈ V, insertion b₂ τ hτ C ∈ V) (hV₂' : ∀ C ∈ V, insertion b₂' τ' hτ' C ∈ V)
    (hadj₂ : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b₂ τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b₂' τ' hτ' C⟫)
    (hV : ∀ C ∈ V, insertion (b₁ - b₂) τ hτ C ∈ V)
    (hV' : ∀ C ∈ V, insertion (b₁' - b₂') τ' hτ' C ∈ V)
    (hadj : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion (b₁ - b₂) τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (b₁' - b₂') τ' hτ' C⟫) :
    truncSlab Θ hΘ (b₁ - b₂) (b₁' - b₂') τ τ' hτ hτ' hV hV' hadj =
      truncSlab Θ hΘ b₁ b₁' τ τ' hτ hτ' hV₁ hV₁' hadj₁ -
        truncSlab Θ hΘ b₂ b₂' τ τ' hτ hτ' hV₂ hV₂' hadj₂ := by
  ext x
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun c => ?_)
  rw [sub_apply, truncSlab_coe, truncSlab_coe, truncSlab_coe,
    ← Completion.coe_sub]
  congr 1
  refine ext' ?_
  simp [insertion_sub]

end L2

end StatMech.Ising.Scaling.SlabInsertion
