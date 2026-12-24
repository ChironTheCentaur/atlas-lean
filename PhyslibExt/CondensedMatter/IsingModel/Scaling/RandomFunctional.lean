/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Random Vectors from Square Integrable Kernels

A linear map `h ↦ Z h` from a Hilbert space `H` to the square integrable random variables gives for
each `h` a random variable, defined up to null sets that depend on `h`. If the map factors through
a square integrable kernel, there is **one** random vector `a` with `Z h = ⟪a, h⟫` almost surely,
for every `h`: this is `exists_randomVector`. Here `Z h = S F_h` with `F_h x = ⟪κ x, h⟫`,
`∫ ‖κ x‖² < ∞`, and `S` a bounded operator between `L²` spaces.

The proof expands in a Hilbert basis `b_j`, for which `∑ 𝔼 (Z b_j)² ≤ ‖S‖² ∫ ‖κ x‖²`, and puts
`a = ∑_j (Z b_j) b_j`.
-/

@[expose] public section

namespace StatMech.RandomFunctional

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {ν : Measure E} {μ : Measure Ω}

/-- A Hilbert basis of a separable space is countable. -/
lemma countable_of_hilbertBasis [SecondCountableTopology H] {w : Set H} (b : HilbertBasis w ℝ H)
    (hb : ⇑b = ((↑) : w → H)) : Countable w := by
  have : DiscreteTopology w := DiscreteTopology.of_forall_le_dist (r := 1) one_pos fun x y hxy => by
    have ho := b.orthonormal
    have h1 : ‖(x : H)‖ = 1 := by have := ho.1 x; rwa [hb] at this
    have h2 : ‖(y : H)‖ = 1 := by have := ho.1 y; rwa [hb] at this
    have h3 : ⟪(x : H), y⟫_ℝ = 0 := by have := ho.2 hxy; rwa [hb] at this
    change 1 ≤ dist (x : H) y
    rw [dist_eq_norm]
    have h4 := norm_sub_sq_real (x : H) y
    rw [h1, h2, h3] at h4
    nlinarith [norm_nonneg ((x : H) - y)]
  exact countable_of_Lindelof_of_discrete

lemma memLp_inner {κ : E → H} (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν)
    (hκ : MemLp (fun x => ‖κ x‖) 2 ν) (h : H) : MemLp (fun x => ⟪κ x, h⟫_ℝ) 2 ν :=
  (hκ.const_mul ‖h‖).mono (hm h) (Eventually.of_forall fun x => by
    rw [norm_mul, norm_norm, norm_norm, mul_comm]; exact norm_inner_le_norm _ _)

/-- The operator `h ↦ (x ↦ ⟪κ x, h⟫)` into `L²`. -/
noncomputable def kernelOp (κ : E → H) (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν)
    (hκ : MemLp (fun x => ‖κ x‖) 2 ν) : H →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun h => (memLp_inner hm hκ h).toLp _
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        congr 1; funext x; exact inner_add_right _ _ _
      map_smul' := fun r h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1; funext x; exact real_inner_smul_right _ _ _ }
    ‖hκ.toLp _‖ fun h => by
      rw [mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_inner hm hκ h).coeFn_toLp, hκ.coeFn_toLp] with x h1 h2
      change ‖((memLp_inner hm hκ h).toLp _) x‖ ≤ _
      rw [h1, h2, norm_norm, mul_comm]
      exact norm_inner_le_norm _ _

lemma coeFn_kernelOp {κ : E → H} (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν)
    (hκ : MemLp (fun x => ‖κ x‖) 2 ν) (h : H) :
    kernelOp κ hm hκ h =ᵐ[ν] fun x => ⟪κ x, h⟫_ℝ :=
  (memLp_inner hm hκ h).coeFn_toLp

lemma sq_norm_eq_integral (F : Lp ℝ 2 ν) : ‖F‖ ^ 2 = ∫ x, F x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [sq]

/-- Bessel's inequality, integrated. -/
lemma summable_sq_kernelOp {κ : E → H} (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν)
    (hκ : MemLp (fun x => ‖κ x‖) 2 ν) {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b) :
    Summable fun j => ‖kernelOp κ hm hκ (b j)‖ ^ 2 := by
  have hi : ∀ h, Integrable (fun x => ⟪κ x, h⟫_ℝ ^ 2) ν := fun h =>
    ((memLp_two_iff_integrable_sq (hm h)).mp ((memLp_congr_ae (coeFn_kernelOp hm hκ h)).mp
      (Lp.memLp _)))
  refine summable_of_sum_le (c := ∫ x, ‖κ x‖ ^ 2 ∂ν) (fun _ => sq_nonneg _) fun s => ?_
  calc ∑ j ∈ s, ‖kernelOp κ hm hκ (b j)‖ ^ 2 = ∑ j ∈ s, ∫ x, ⟪κ x, b j⟫_ℝ ^ 2 ∂ν :=
        sum_congr rfl fun j _ => by
          rw [sq_norm_eq_integral]
          exact integral_congr_ae ((coeFn_kernelOp hm hκ (b j)).mono fun x hx => by
            simp only [hx])
    _ = ∫ x, ∑ j ∈ s, ⟪κ x, b j⟫_ℝ ^ 2 ∂ν := (integral_finsetSum _ fun j _ => hi _).symm
    _ ≤ ∫ x, ‖κ x‖ ^ 2 ∂ν := by
        refine integral_mono (integrable_finsetSum _ fun j _ => hi _) hκ.integrable_sq fun x => ?_
        have := hb.sum_inner_products_le (κ x) (s := s)
        refine le_trans (sum_le_sum fun j _ => ?_) this
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

/-- **Random vectors from square integrable kernels.** Let `κ : E → H` be weakly measurable with
`∫ ‖κ x‖² < ∞` and let `S` be a bounded operator from `L²(ν)` to `L²(μ)`. Then there is one
measurable random vector `a : Ω → H` such that, for every `h`, `⟪a, h⟫` is almost surely equal to
`S` applied to the function `x ↦ ⟪κ x, h⟫`. -/
theorem exists_randomVector [CompleteSpace H] [SecondCountableTopology H] {κ : E → H}
    (hm : ∀ h, AEStronglyMeasurable (fun x => ⟪κ x, h⟫_ℝ) ν) (hκ : MemLp (fun x => ‖κ x‖) 2 ν)
    (S : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) :
    ∃ a : Ω → H, (∀ h, Measurable fun ω => ⟪a ω, h⟫_ℝ) ∧
      ∀ h, (fun ω => ⟪a ω, h⟫_ℝ) =ᵐ[μ] S (kernelOp κ hm hκ h) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have hw : Countable w := countable_of_hilbertBasis b hb
  let Z : w → Ω → ℝ := fun j => S (kernelOp κ hm hκ (b j))
  have hZm : ∀ j, Measurable (Z j) := fun j => (Lp.stronglyMeasurable _).measurable
  have hZs : Summable fun j => ‖S (kernelOp κ hm hκ (b j))‖ ^ 2 := by
    refine ((summable_sq_kernelOp hm hκ b.orthonormal).mul_left (‖S‖ ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) fun j => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
  -- almost surely the coefficients are square summable
  let q : Ω → ℝ≥0∞ := fun ω => ∑' j, ENNReal.ofReal (Z j ω ^ 2)
  have hqm : Measurable q := Measurable.tsum fun j => ((hZm j).pow_const 2).ennreal_ofReal
  have hq : ∀ᵐ ω ∂μ, q ω < ∞ := by
    refine ae_lt_top hqm ?_
    rw [lintegral_tsum fun j => ((hZm j).pow_const 2).ennreal_ofReal.aemeasurable]
    have e : ∀ j, ∫⁻ ω, ENNReal.ofReal (Z j ω ^ 2) ∂μ =
        ENNReal.ofReal (‖S (kernelOp κ hm hκ (b j))‖ ^ 2) := fun j => by
      rw [sq_norm_eq_integral, ofReal_integral_eq_lintegral_ofReal (Lp.memLp _).integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
    simp only [e]
    exact hZs.tsum_ofReal_ne_top
  have hsum : ∀ ω, q ω < ∞ → Summable fun j => Z j ω ^ 2 := fun ω hω => by
    refine (ENNReal.summable_toReal hω.ne).congr fun j => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have hmem : ∀ ω, q ω < ∞ → Memℓp (fun j => Z j ω) 2 := fun ω hω => by
    refine memℓp_gen ?_
    simpa using hsum ω hω
  let a : Ω → H := fun ω => if hω : q ω < ∞ then b.repr.symm ⟨fun j => Z j ω, hmem ω hω⟩ else 0
  have ha : ∀ ω, q ω < ∞ → ∀ h, HasSum (fun j => Z j ω * ⟪b j, h⟫_ℝ) ⟪a ω, h⟫_ℝ := fun ω hω h => by
    have h1 := b.hasSum_repr_symm ⟨fun j => Z j ω, hmem ω hω⟩
    have h2 := h1.mapL (innerSL ℝ h)
    simp only [innerSL_apply_apply, real_inner_smul_right] at h2
    have e : a ω = b.repr.symm ⟨fun j => Z j ω, hmem ω hω⟩ := dite_eq_left hω
    rw [e, real_inner_comm]
    refine h2.congr_fun fun j => ?_
    rw [real_inner_comm]
  refine ⟨a, fun h => ?_, fun h => ?_⟩
  · have hset : MeasurableSet {ω | q ω < ∞} := measurableSet_lt hqm measurable_const
    refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset w))
      (f := fun s ω => if q ω < ∞ then ∑ j ∈ s, Z j ω * ⟪b j, h⟫_ℝ else 0)
      (fun s => Measurable.ite hset (Finset.measurable_fun_sum _ fun j _ =>
        (hZm j).mul_const _) measurable_const) (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases hω : q ω < ∞
    · simp only [hω, ite_true]
      exact ha ω hω h
    · simp only [hω, ite_false]
      have : a ω = 0 := dite_eq_right hω
      rw [this, inner_zero_left]
      exact tendsto_const_nhds
  · -- the expansion of `h`, seen in `L²(μ)`
    have h1 : HasSum (fun j => ⟪b j, h⟫_ℝ • S (kernelOp κ hm hκ (b j)))
        (S (kernelOp κ hm hκ h)) := by
      have := (b.hasSum_repr h).mapL (S.comp (kernelOp κ hm hκ))
      simp only [map_smul, b.repr_apply_apply] at this
      exact this
    obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset w))
    have h2 := tendstoInMeasure_of_tendsto_Lp (h1.comp hs)
    obtain ⟨θ, hθ, h3⟩ := h2.exists_seq_tendsto_ae
    have h4 : ∀ᵐ ω ∂μ, ∀ n, (∑ j ∈ s (θ n), ⟪b j, h⟫_ℝ • S (kernelOp κ hm hκ (b j)) : Lp ℝ 2 μ) ω =
        ∑ j ∈ s (θ n), Z j ω * ⟪b j, h⟫_ℝ := ae_all_iff.mpr fun n => by
      have h5 : ∀ᵐ ω ∂μ, ∀ j : w, (⟪b j, h⟫_ℝ • S (kernelOp κ hm hκ (b j)) : Lp ℝ 2 μ) ω =
          ⟪b j, h⟫_ℝ • Z j ω := ae_all_iff.mpr fun j => Lp.coeFn_smul _ _
      filter_upwards [Lp.coeFn_finsetSum (s (θ n))
        fun j => ⟪b j, h⟫_ℝ • S (kernelOp κ hm hκ (b j)), h5] with ω h6 h7
      rw [h6, Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [h7, smul_eq_mul, mul_comm]
    filter_upwards [h3, h4, hq] with ω h5 h6 h7
    refine tendsto_nhds_unique ((ha ω h7 h).comp (hs.comp hθ.tendsto_atTop)) (h5.congr fun n => ?_)
    exact h6 n

end StatMech.RandomFunctional
