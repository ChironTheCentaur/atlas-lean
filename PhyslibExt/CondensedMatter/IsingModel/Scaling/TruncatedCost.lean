/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SlabInsertion
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrder

/-!
# The Real-Axis Cost of a Truncated Central Label (rung S-cost)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
proof of Lemma `lem:cost` (`angle.tex`), real-axis step: for the slab operator `D` of the bounded
truncation of the block `B_{j,n}` and `Q = (D^*D)^{1/2}`, "expand `‖Q^N W_i(x)‖²` as the form of
`(D^*D)^N`. By Lemma `lem:slab` this puts `J` copies between the two outer representatives …
Take absolute values and drop the truncation indicators. Hölder's inequality and eq.(polar) give
`‖Q^N W_i(x)‖² ≤ C_r²(1+|i|)^{-2r} ‖∏_{ℓ=1}^J X_j(b_ℓ)‖₂ ≤ C_r²(1+|i|)^{-2r} M^{2N}`."

Main results:
* `star_slabK`: the adjoint of a slab operator is the slab operator of the reflected adjoint;
* `starMulPow_slabK_coe`: `(D^*D)^N [c] = [(D' ∘ D)^N c]`;
* `norm_slabAbs_pow_sq`: `‖Q^N w‖² = Re ⟪w, (D^*D)^N w⟫` for `Q = slabAbs D`;
* `chainProd`, `coeFn_chain`: `(I' ∘ I)^N C = chain · (C ∘ (τ ∘ τ')^[N])` a.e.;
* `cost_of_polar`: **the real-axis cost** `‖Q^N [W]‖ ≤ C_W M^N` from `‖W‖₄ ≤ C_W`, domination of
  the truncated insertions by untruncated `β, β'`, and the eq.(polar) hypothesis
  `‖chainProd β β' τ τ' N‖₂ ≤ M^{2N}`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SlabInsertion

open Filter Topology UniformSpace MeasureTheory ENNReal
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.OddOrder (slabAbs)
open scoped NNReal ComplexConjugate

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ## `‖Q^N w‖² = ⟪w, (D^*D)^N w⟫` -/

section Abs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `‖Q^N w‖² = Re ⟪w, (D^*D)^N w⟫` for `Q = (D^*D)^{1/2}`. -/
theorem norm_slabAbs_pow_sq (A : E →L[ℂ] E) (N : ℕ) (w : E) :
    ‖((slabAbs A) ^ N : E →L[ℂ] E) w‖ ^ 2 = (⟪w, ((star A * A) ^ N : E →L[ℂ] E) w⟫).re := by
  have hT : 0 ≤ star A * A := star_mul_self_nonneg A
  set Q := CFC.sqrt (star A * A) with hQdef
  have hQ : IsSelfAdjoint Q := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hQQ : Q * Q = star A * A := CFC.sqrt_mul_sqrt_self _ hT
  have hsa : star (Q ^ N) = Q ^ N := (hQ.pow N).star_eq
  have h2 : Q ^ N * Q ^ N = (star A * A) ^ N := by
    rw [← pow_add, ← two_mul, pow_mul, sq, hQQ]
  change ‖(Q ^ N) w‖ ^ 2 = _
  have hadj : ContinuousLinearMap.adjoint (Q ^ N) = Q ^ N := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hsa]
  rw [← h2, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hadj,
    inner_self_eq_norm_sq_to_K]
  norm_cast

end Abs

/-! ## The adjoint and the powers of a slab operator -/

section Scaled

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F} [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

/-- The reflected adjoint relation is symmetric. -/
theorem adj_swap {D D' : F →ₗ[ℂ] F} (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫) :
    ∀ a ∈ V, ∀ c ∈ V, ⟪R (D' a), c⟫ = ⟪R a, D c⟫ := by
  intro a ha c hc
  have h1 := hadj c hc a ha
  rw [inner_refl_left R hF.out.1, ← inner_conj_symm, ← h1, inner_refl_left R hF.out.1,
    inner_conj_symm]

/-- **The adjoint of a slab operator** is the slab operator of the reflected adjoint. -/
theorem star_slabK (K : ℝ) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) :
    star (slabK (R := R) K D D' hD hD' hadj hDc hD'c) =
      slabK (R := R) K D' D hD' hD (adj_swap hadj) hD'c hDc := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) (fun a c => ?_)
  rw [slabK_coe, slabK_coe, Completion.inner_coe, Completion.inner_coe, inner_def, inner_def,
    vec_lift, vec_lift]
  exact adj_swap hadj _ a.vec_mem _ c.vec_mem

/-- `(D^*D)^N [c] = [(D' ∘ D)^N c]` on local vectors. -/
theorem starMulPow_slabK_coe (K : ℝ) (D D' : F →ₗ[ℂ] F) (hD : ∀ a ∈ V, D a ∈ V)
    (hD' : ∀ a ∈ V, D' a ∈ V) (hadj : ∀ a ∈ V, ∀ c ∈ V, ⟪R (D a), c⟫ = ⟪R a, D' c⟫)
    (hDc : ∀ a, ‖D a‖ ≤ K * ‖a‖) (hD'c : ∀ a, ‖D' a‖ ≤ K * ‖a‖) (N : ℕ) (c : OSVec R V) :
    ((star (slabK (R := R) K D D' hD hD' hadj hDc hD'c) *
        slabK (R := R) K D D' hD hD' hadj hDc hD'c) ^ N) (c : Completion (OSVec R V)) =
      (((lift (R := R) (D' ∘ₗ D) (fun a ha => hD' _ (hD a ha))) ^ N) c : OSVec R V) := by
  induction N generalizing c with
  | zero => simp
  | succ n ih =>
    rw [star_slabK] at ih ⊢
    rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, slabK_coe, slabK_coe,
      show lift (R := R) D' hD' (lift (R := R) D hD c) =
        lift (R := R) (D' ∘ₗ D) (fun a ha => hD' _ (hD a ha)) c from rfl, ih, pow_succ,
      mul_apply_eq_comp]

end Scaled

/-! ## The chain of insertions and Hölder -/

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The multiplier of the chain `(I' ∘ I)^N`, `I = insertion b τ`, `I' = insertion b' τ'`, written
with functions `β, β'`: `∏_{k<N} β'(s^k ω) β(τ' (s^k ω))`, `s = τ ∘ τ'`. With `β, β'` the
untruncated block and its reflected conjugate this is Qiu's `∏_{ℓ=1}^J X_j(b_ℓ)`, `J = 2N`. -/
noncomputable def chainProd (β β' : Ω → ℂ) (τ τ' : Ω → Ω) (N : ℕ) (ω : Ω) : ℂ :=
  ∏ k ∈ Finset.range N, (β' ((τ ∘ τ')^[k] ω) * β (τ' ((τ ∘ τ')^[k] ω)))

/-- `(I' ∘ I)^N C = chain · (C ∘ (τ ∘ τ')^[N])` a.e. -/
theorem coeFn_chain (b b' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (N : ℕ) (C : Lp ℂ 2 μ) :
    (((((insertion b' τ' hτ').toLinearMap ∘ₗ (insertion b τ hτ).toLinearMap) ^ N) C :
        Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ]
      fun ω => chainProd b b' τ τ' N ω * C ((τ ∘ τ')^[N] ω) := by
  have hs : MeasurePreserving (τ ∘ τ') μ μ := hτ.comp hτ'
  have hG : ∀ C : Lp ℂ 2 μ, ((((insertion b' τ' hτ').toLinearMap ∘ₗ
      (insertion b τ hτ).toLinearMap) C : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ]
      fun ω => b' ω * (b (τ' ω) * C (τ (τ' ω))) := by
    intro C
    have h1 := coeFn_insertion b' τ' hτ' (insertion b τ hτ C)
    have h2 := hτ'.quasiMeasurePreserving.ae_eq_comp (coeFn_insertion b τ hτ C)
    filter_upwards [h1, h2] with ω h1 h2
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, h1]
    simp only [Function.comp_apply] at h2
    rw [h2]
  induction N generalizing C with
  | zero => exact ae_of_all _ fun ω => by simp [chainProd]
  | succ n ih =>
    have h3 := ih ((((insertion b' τ' hτ').toLinearMap ∘ₗ (insertion b τ hτ).toLinearMap) C))
    have h4 := (hs.iterate n).quasiMeasurePreserving.ae_eq_comp (hG C)
    filter_upwards [h3, h4] with ω h3 h4
    rw [pow_succ, mul_apply_eq_comp, h3]
    simp only [Function.comp_apply] at h4
    rw [h4, chainProd, chainProd, Finset.prod_range_succ, Function.iterate_succ_apply']
    simp only [Function.comp_apply]
    ring

theorem holderTriple_four_four_two : HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- Pointwise domination of the chain: dropping the truncation indicators. -/
theorem chainProd_le (b b' β β' : Ω → ℂ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (hb : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ ‖β ω‖)
    (hb' : ∀ᵐ ω ∂μ, ‖b' ω‖ ≤ ‖β' ω‖) (N : ℕ) :
    ∀ᵐ ω ∂μ, ‖chainProd b b' τ τ' N ω‖ ≤ ‖chainProd β β' τ τ' N ω‖ := by
  have hs : MeasurePreserving (τ ∘ τ') μ μ := hτ.comp hτ'
  have h1 : ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖b' ((τ ∘ τ')^[k] ω)‖ ≤ ‖β' ((τ ∘ τ')^[k] ω)‖ ∧
      ‖b (τ' ((τ ∘ τ')^[k] ω))‖ ≤ ‖β (τ' ((τ ∘ τ')^[k] ω))‖ := fun k =>
    ((hs.iterate k).quasiMeasurePreserving.ae hb').and
      ((hs.iterate k).quasiMeasurePreserving.ae (hτ'.quasiMeasurePreserving.ae hb))
  filter_upwards [ae_all_iff.2 h1] with ω hω
  rw [chainProd, chainProd, norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (hω k).1 (hω k).2 (norm_nonneg _) (norm_nonneg _)

theorem aestronglyMeasurable_chainProd (b b' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω)
    (hτ : MeasurePreserving τ μ μ) (hτ' : MeasurePreserving τ' μ μ) (N : ℕ) :
    AEStronglyMeasurable (chainProd b b' τ τ' N) μ := by
  have hs : MeasurePreserving (τ ∘ τ') μ μ := hτ.comp hτ'
  unfold chainProd
  refine Finset.aestronglyMeasurable_fun_prod _ (fun k _ => ?_)
  exact ((Lp.aestronglyMeasurable b').comp_measurePreserving (hs.iterate k)).mul
    ((Lp.aestronglyMeasurable b).comp_measurePreserving (hτ'.comp (hs.iterate k)))

/-- **Rung S-cost** (Qiu, `lem:cost`, real-axis step): for the slab operator `D` of a bounded
insertion `b` (reflected conjugate `b'`) dominated by `β` (resp. `β'`), and `Q = (D^*D)^{1/2}`,
`‖Q^N [W]‖ ≤ C_W M^N`, from `‖W‖₄ ≤ C_W` and the eq.(polar) hypothesis
`‖chainProd β β' τ τ' N‖₂ ≤ M^{2N}` (`J = 2N` untruncated copies between the outer vectors).
Applied to `b_{L'} - b_L` dominated by `β 1{|β| > L}` (via `truncSlab_sub`) it is the difference
cost of the truncation route. -/
theorem cost_of_polar (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
    [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
    (b b' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (hV : ∀ C ∈ V, insertion b τ hτ C ∈ V)
    (hV' : ∀ C ∈ V, insertion b' τ' hτ' C ∈ V)
    (hadj : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b' τ' hτ' C⟫)
    (β β' : Ω → ℂ) (hb : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ ‖β ω‖) (hb' : ∀ᵐ ω ∂μ, ‖b' ω‖ ≤ ‖β' ω‖)
    (N : ℕ) {M CW : ℝ} (hM : 0 ≤ M) (hCW : 0 ≤ CW)
    (hpolar : MemLp (chainProd β β' τ τ' N) 2 μ ∧
      eLpNorm (chainProd β β' τ τ' N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N)))
    (W : OSVec (reflL2 Θ hΘ) V) (hW : MemLp (W.vec : Ω → ℂ) 4 μ ∧
      eLpNorm (W.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal CW) :
    ‖((slabAbs (truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj)) ^ N :
        Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V))
      (W : Completion (OSVec (reflL2 Θ hΘ) V))‖ ≤ CW * M ^ N := by
  have hs : MeasurePreserving (τ ∘ τ') μ μ := hτ.comp hτ'
  set w := W.vec with hw
  -- the form of `(D^*D)^N` on the local vector
  have hform : ⟪(W : Completion (OSVec (reflL2 Θ hΘ) V)),
      ((star (truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj) *
        truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj) ^ N) W⟫ =
      ∫ ω, conj (w (Θ ω)) * (chainProd b b' τ τ' N ω * w ((τ ∘ τ')^[N] ω)) ∂μ := by
    rw [truncSlab, starMulPow_slabK_coe, Completion.inner_coe, inner_def, vec_lift_pow,
      inner_reflL2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_reflL2 Θ hΘ w, coeFn_chain b b' τ τ' hτ hτ' N w] with ω h1 h2
    rw [h1, ← hw, h2]
  -- Hölder 4, 4, 2
  have hWΘ : AEStronglyMeasurable (fun ω => conj (w (Θ ω))) μ :=
    ((Lp.aestronglyMeasurable w).comp_measurePreserving hΘ).star
  have hWs : AEStronglyMeasurable (fun ω => w ((τ ∘ τ')^[N] ω)) μ :=
    (Lp.aestronglyMeasurable w).comp_measurePreserving (hs.iterate N)
  have hc := aestronglyMeasurable_chainProd b b' τ τ' hτ hτ' N
  have hn4Θ : eLpNorm (fun ω => conj (w (Θ ω))) 4 μ ≤ ENNReal.ofReal CW := by
    have hwΘ : AEStronglyMeasurable (fun ω => w (Θ ω)) μ :=
      (Lp.aestronglyMeasurable w).comp_measurePreserving hΘ
    rw [eLpNorm_congr_norm_ae hWΘ hwΘ (ae_of_all _ fun ω => by simp),
      show (fun ω => w (Θ ω)) = w ∘ Θ from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable w) hΘ]
    exact hW.2
  have hn4s : eLpNorm (fun ω => w ((τ ∘ τ')^[N] ω)) 4 μ ≤ ENNReal.ofReal CW := by
    rw [show (fun ω => w ((τ ∘ τ')^[N] ω)) = w ∘ (τ ∘ τ')^[N] from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable w) (hs.iterate N)]
    exact hW.2
  have hn2c : eLpNorm (chainProd b b' τ τ' N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N)) :=
    (eLpNorm_mono_ae hc (chainProd_le b b' β β' τ τ' hτ hτ' hb hb' N)).trans hpolar.2
  have hmul : ∀ (f g : Ω → ℂ), ∀ᵐ ω ∂μ, ‖f ω * g ω‖ ≤ (1 : ℝ≥0) * ‖f ω‖ * ‖g ω‖ := fun f g =>
    ae_of_all _ fun ω => by simp
  have := holderTriple_four_four_two
  have h42 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun x y : ℂ => x * y) 1 continuous_mul hWΘ hWs (hmul _ _)
  have h21 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
    (fun x y : ℂ => x * y) 1 continuous_mul (hWΘ.mul hWs) hc (hmul _ _)
  have hint : ‖∫ ω, conj (w (Θ ω)) * (chainProd b b' τ τ' N ω * w ((τ ∘ τ')^[N] ω)) ∂μ‖ₑ ≤
      ENNReal.ofReal CW * ENNReal.ofReal CW * ENNReal.ofReal (M ^ (2 * N)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ a, ‖conj (w (Θ a)) * (chainProd b b' τ τ' N a * w ((τ ∘ τ')^[N] a))‖ₑ ∂μ
        = eLpNorm (fun x => ((fun ω => conj (w (Θ ω))) * fun ω => w ((τ ∘ τ')^[N] ω)) x *
            chainProd b b' τ τ' N x) 1 μ := by
          refine Eq.trans ?_ (eLpNorm_one_eq_lintegral_eNorm ((hWΘ.mul hWs).mul hc)).symm
          refine lintegral_congr fun a => ?_
          congr 1
          simp only [Pi.mul_apply]
          ring
      _ ≤ _ := h21.trans ?_
    simp only [ENNReal.coe_one, one_mul] at h42 ⊢
    exact mul_le_mul' (h42.trans (mul_le_mul' hn4Θ hn4s)) hn2c
  -- conclude
  have hsq := norm_slabAbs_pow_sq (truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj) N
    (W : Completion (OSVec (reflL2 Θ hΘ) V))
  rw [hform] at hsq
  have hre : ‖((slabAbs (truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj)) ^ N :
        Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V))
      (W : Completion (OSVec (reflL2 Θ hΘ) V))‖ ^ 2 ≤ (CW * M ^ N) ^ 2 := by
    rw [hsq]
    refine (Complex.re_le_norm _).trans ?_
    have := (ENNReal.toReal_le_toReal (by simp)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top) ofReal_ne_top)).2 hint
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCW,
      ENNReal.toReal_ofReal (by positivity)] at this
    refine this.trans_eq ?_
    rw [pow_mul]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hre

end L2

end StatMech.Ising.Scaling.SlabInsertion
