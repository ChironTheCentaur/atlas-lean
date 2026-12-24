/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCost
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors

/-!
# The Chart Pairing on a Law (rung SR1 of S-real)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`, eq. `(block)`, and `reflection.tex`, Lemma `lem:slab`: the paired quantity
of eq. `(one)` is `𝓑(W⁻, D W⁺) = 𝔼[(Θ W⁻) · B · (τ W⁺)]`, bilinear in the two outer vectors (no
complex conjugate on `W⁻`), so that it is holomorphic in the chart variable `z` when both outer
vectors are.

On `L²(μ)` with a measure-preserving reflection `Θ` and reflection-positive local variables `V`
closed under complex conjugation, this file builds:

* `conjOS`: complex conjugation `A ↦ Ā` of the reflection space `Completion (OSVec (reflL2 Θ) V)`,
  an antilinear isometry (`conjOS_coe`, `inner_conjOS`);
* `lawB = ⟪conjOS ·, ·⟫`: the bilinear pairing `𝓑` of `OddOrder.ChartPairing`, with `‖lawB‖ ≤ 1`
  (`norm_pairOf_le`) and the expectation form `lawB [A] [C] = 𝔼[A(Θω) C(ω)]` (`lawB_coe`);
* `offsetCoeff_map`: the offset Fourier coefficients commute with every linear isometry, so outer
  vectors built in another model space (the moment OS space of #1114/#1127) transport into the law's
  reflection space through D1's isometry; `transport_decay` carries the chart hypotheses along;
* `lawChartPairing`: an `OddOrder.ChartPairing` on the law with pairing `lawB`, outer coefficients
  `Wm`, `Wp`, and slab actions `D n = truncSlab` of bounded insertions `b n` (the truncated blocks);
* `cost_real_of_polar`: its real-axis cost input from `SlabInsertion.cost_of_polar`, given an `L⁴`
  representative of each real-axis right coefficient and the eq. `(polar)` bound per block.

The constructor keeps `lawB`, `Wm` and `Wp` independent of the slab actions, so a family of
truncations `L ↦ lawChartPairing (b L)` has literally the same pairing and outer coefficients, as
`TruncatedCharts.uniformCauchySeqOn_of_truncations` requires (`lawChartPairing_B` etc. are `rfl`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawPairing

open Filter Topology UniformSpace MeasureTheory ENNReal Complex Set
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open scoped NNReal ComplexConjugate Real

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ## Complex conjugation on `L²` -/

section Star

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem star_add_Lp (f g : Lp ℂ 2 μ) : star (f + g) = star f + star g := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
    Lp.coeFn_star f, Lp.coeFn_star g] with ω h1 h2 h3 h4 h5
  rw [h1, h3, Pi.star_apply, h2, Pi.add_apply, Pi.add_apply, h4, h5, Pi.star_apply,
    Pi.star_apply, star_add]

theorem star_smul_Lp (c : ℂ) (f : Lp ℂ 2 μ) : star (c • f) = conj c • star f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (conj c) (star f),
    Lp.coeFn_star f] with ω h1 h2 h3 h4
  rw [h1, h3, Pi.star_apply, h2, Pi.smul_apply, Pi.smul_apply, h4, Pi.star_apply, smul_eq_mul,
    smul_eq_mul, star_mul', RCLike.star_def]

/-- The reflection form of conjugates is the conjugate reflection form:
`⟪R Ā, C̄⟫ = conj ⟪R A, C⟫`. -/
theorem inner_reflL2_star (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (a c : Lp ℂ 2 μ) :
    ⟪reflL2 Θ hΘ (star a), star c⟫ = conj ⟪reflL2 Θ hΘ a, c⟫ := by
  rw [inner_reflL2, inner_reflL2, ← integral_conj]
  refine integral_congr_ae ?_
  have h2 := hΘ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star a)
  filter_upwards [coeFn_reflL2 Θ hΘ (star a), coeFn_reflL2 Θ hΘ a, h2, Lp.coeFn_star c]
    with ω h1 h1' h2 h3
  rw [h1, h1', h3]
  simp only [Function.comp_apply] at h2
  rw [h2]
  simp [map_mul]

end Star

/-! ## The bilinear pairing of an antilinear isometry -/

section PairOf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The bilinear form `(u, v) ↦ ⟪J u, v⟫` of an antilinear isometry `J`. -/
noncomputable def pairOf (J : E →ₗᵢ⋆[ℂ] E) : E →L[ℂ] E →L[ℂ] ℂ :=
  (innerSL ℂ).comp J.toContinuousLinearMap

theorem pairOf_apply (J : E →ₗᵢ⋆[ℂ] E) (u v : E) : pairOf J u v = ⟪J u, v⟫ := rfl

theorem norm_pairOf_le (J : E →ₗᵢ⋆[ℂ] E) : ‖pairOf J‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [pairOf_apply, one_mul]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometry.norm_map]

end PairOf

/-! ## Conjugation of the reflection space and the bilinear pairing -/

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
  (hVs : ∀ a ∈ V, star a ∈ V)

/-- Complex conjugation of the local vectors (antilinear). -/
noncomputable def conjLoc : OSVec (reflL2 Θ hΘ) V →ₗ⋆[ℂ] OSVec (reflL2 Θ hΘ) V where
  toFun a := mk (star a.vec) (hVs _ a.vec_mem)
  map_add' a b := ext' (by simp [star_add_Lp])
  map_smul' c a := ext' (by simp [star_smul_Lp])

theorem inner_conjLoc (a c : OSVec (reflL2 Θ hΘ) V) :
    ⟪conjLoc Θ hΘ hVs a, conjLoc Θ hΘ hVs c⟫ = ⟪c, a⟫ := by
  change ⟪reflL2 Θ hΘ (star a.vec), star c.vec⟫ = ⟪reflL2 Θ hΘ c.vec, a.vec⟫
  rw [inner_reflL2_star, inner_refl_left _ (Fact.out (p := (∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧
      IsRP (reflL2 Θ hΘ) V)).1, inner_conj_symm]

theorem norm_conjLoc (a : OSVec (reflL2 Θ hΘ) V) : ‖conjLoc Θ hΘ hVs a‖ = ‖a‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) a, inner_conjLoc]

theorem uniformContinuous_conjLoc : UniformContinuous (conjLoc Θ hΘ hVs) :=
  (AddMonoidHomClass.lipschitz_of_bound (conjLoc Θ hΘ hVs) 1 fun x => by
    rw [norm_conjLoc, one_mul]).uniformContinuous

/-- **Complex conjugation of the reflection space**, an antilinear isometry. -/
noncomputable def conjOS :
    Completion (OSVec (reflL2 Θ hΘ) V) →ₗᵢ⋆[ℂ] Completion (OSVec (reflL2 Θ hΘ) V) where
  toFun := Completion.map (conjLoc Θ hΘ hVs)
  map_add' x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      have h1 : Continuous fun p : Completion (OSVec (reflL2 Θ hΘ) V) ×
          Completion (OSVec (reflL2 Θ hΘ) V) => Completion.map (conjLoc Θ hΘ hVs) (p.1 + p.2) :=
        Completion.continuous_map.comp continuous_add
      have h2 : Continuous fun p : Completion (OSVec (reflL2 Θ hΘ) V) ×
          Completion (OSVec (reflL2 Θ hΘ) V) =>
          Completion.map (conjLoc Θ hΘ hVs) p.1 + Completion.map (conjLoc Θ hΘ hVs) p.2 :=
        ((Completion.continuous_map (f := (conjLoc Θ hΘ hVs : _ → _))).comp continuous_fst).add
          ((Completion.continuous_map (f := (conjLoc Θ hΘ hVs : _ → _))).comp continuous_snd)
      exact isClosed_eq h1 h2
    | ih a b =>
      rw [← Completion.coe_add, Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs),
        Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs),
        Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs), map_add, Completion.coe_add]
  map_smul' c x := by
    induction x using Completion.induction_on with
    | hp =>
      have h1 : Continuous fun p : Completion (OSVec (reflL2 Θ hΘ) V) =>
          Completion.map (conjLoc Θ hΘ hVs) (c • p) :=
        Completion.continuous_map.comp (continuous_const_smul c)
      have h2 : Continuous fun p : Completion (OSVec (reflL2 Θ hΘ) V) =>
          (starRingEnd ℂ) c • Completion.map (conjLoc Θ hΘ hVs) p :=
        (continuous_const_smul ((starRingEnd ℂ) c)).comp
          (Completion.continuous_map (f := (conjLoc Θ hΘ hVs : _ → _)))
      exact isClosed_eq h1 h2
    | ih a =>
      rw [← Completion.coe_smul, Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs),
        Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs), map_smulₛₗ, Completion.coe_smul]
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (Completion.continuous_map.norm) continuous_norm
    | ih a =>
      change ‖Completion.map (conjLoc Θ hΘ hVs) a‖ = _
      rw [Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs), Completion.norm_coe,
        Completion.norm_coe, norm_conjLoc]

theorem conjOS_coe (a : OSVec (reflL2 Θ hΘ) V) :
    conjOS Θ hΘ hVs a = ((mk (star a.vec) (hVs _ a.vec_mem) : OSVec (reflL2 Θ hΘ) V) :
      Completion (OSVec (reflL2 Θ hΘ) V)) :=
  Completion.map_coe (uniformContinuous_conjLoc Θ hΘ hVs) a

/-- **The bilinear pairing across the slab** (Qiu's `𝓑`): `𝓑(u, v) = ⟪ū, v⟫`. -/
noncomputable def lawB :
    Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] ℂ :=
  pairOf (conjOS Θ hΘ hVs)

theorem lawB_apply (u v : Completion (OSVec (reflL2 Θ hΘ) V)) :
    lawB Θ hΘ hVs u v = ⟪conjOS Θ hΘ hVs u, v⟫ := rfl

/-- **The expectation form of `𝓑`** (Qiu, `lem:slab`): `𝓑([A], [C]) = 𝔼[A(Θω) C(ω)]`. -/
theorem lawB_coe (a c : OSVec (reflL2 Θ hΘ) V) :
    lawB Θ hΘ hVs a c = ∫ ω, a.vec (Θ ω) * c.vec ω ∂μ := by
  rw [lawB_apply, conjOS_coe, Completion.inner_coe, inner_def, vec_mk, inner_reflL2]
  refine integral_congr_ae ?_
  have h2 := hΘ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star a.vec)
  filter_upwards [coeFn_reflL2 Θ hΘ (star a.vec), h2] with ω h1 h2
  rw [h1]
  simp only [Function.comp_apply] at h2
  rw [h2]
  simp

/-- With a slab action in the middle: `𝓑([A], D_l(B)[C]) = 𝔼[A(Θω) b(ω) C(τω)]`. -/
theorem lawB_truncSlab (b b' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (hV : ∀ C ∈ V, insertion b τ hτ C ∈ V)
    (hV' : ∀ C ∈ V, insertion b' τ' hτ' C ∈ V)
    (hadj : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b' τ' hτ' C⟫) (a c : OSVec (reflL2 Θ hΘ) V) :
    lawB Θ hΘ hVs a (truncSlab Θ hΘ b b' τ τ' hτ hτ' hV hV' hadj c) =
      ∫ ω, a.vec (Θ ω) * (b ω * c.vec (τ ω)) ∂μ := by
  rw [truncSlab_coe, lawB_coe]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_insertion b τ hτ c.vec] with ω h
  rw [vec_mk, h]

end Pairing

/-! ## Transport of the outer vectors through an isometry -/

section Transport

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The offset Fourier coefficients commute with a linear isometry** (no integrability needed). -/
theorem offsetCoeff_map (ι : H →ₗᵢ[ℂ] E) (χ : ℝ × ℝ → ℝ) (W : ℝ × ℝ → ℂ → H) (i : ℤ × ℤ)
    (z : ℂ) : offsetCoeff χ (fun A z => ι (W A z)) i z = ι (offsetCoeff χ W i z) := by
  simp only [offsetCoeff, map_smul]
  rw [← LinearIsometry.integral_comp_comm]
  simp only [map_smul]

omit [CompleteSpace H] [CompleteSpace E] in
/-- **The chart hypotheses transport through a linear isometry**: holomorphy, continuity on the
closure and the weighted bounds of a family of coefficients. -/
theorem transport_decay (ι : H →ₗᵢ[ℂ] E) {W : ℤ × ℤ → ℂ → H} {s : Set ℂ} {a Y C : ℝ}
    (h : ∀ i, DiffContOnCl ℂ (W i) s ∧ ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ Y →
      ‖W i z‖ ≤ C * fourierWeight i) :
    ∀ i, DiffContOnCl ℂ (fun z => ι (W i z)) s ∧ ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ Y →
      ‖ι (W i z)‖ ≤ C * fourierWeight i := by
  intro i
  refine ⟨⟨?_, ?_⟩, fun z hre him => ?_⟩
  · exact ι.toContinuousLinearMap.differentiable.comp_differentiableOn (h i).1.differentiableOn
  · exact ι.continuous.comp_continuousOn (h i).1.continuousOn
  · rw [LinearIsometry.norm_map]; exact (h i).2 z hre him

/-- `OffsetFourierDecay` transports through a linear isometry. -/
theorem offsetFourierDecay_map (ι : H →ₗᵢ[ℂ] E) {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → H} {a Y C : ℝ}
    (h : OffsetFourierDecay χ W a Y C) :
    OffsetFourierDecay χ (fun A z => ι (W A z)) a Y C := by
  intro i
  have e : offsetCoeff χ (fun A z => ι (W A z)) i = fun z => ι (offsetCoeff χ W i z) :=
    funext fun z => offsetCoeff_map ι χ W i z
  rw [e]
  exact transport_decay ι (fun i => h i) i

end Transport

/-! ## The chart pairing on the law -/

section Chart

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
  (hVs : ∀ a ∈ V, star a ∈ V)

/-- The slab data of the middle blocks: per block index `n`, a bounded insertion `b n` with shift
`τ n` and reflected conjugate `b' n`, `τ' n`, preserving `V`. -/
structure SlabData (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (V : Submodule ℂ (Lp ℂ 2 μ)) where
  b : ℤ × ℤ → Lp ℂ ∞ μ
  b' : ℤ × ℤ → Lp ℂ ∞ μ
  τ : ℤ × ℤ → Ω → Ω
  τ' : ℤ × ℤ → Ω → Ω
  hτ : ∀ n, MeasurePreserving (τ n) μ μ
  hτ' : ∀ n, MeasurePreserving (τ' n) μ μ
  hV : ∀ n, ∀ C ∈ V, insertion (b n) (τ n) (hτ n) C ∈ V
  hV' : ∀ n, ∀ C ∈ V, insertion (b' n) (τ' n) (hτ' n) C ∈ V
  hadj : ∀ n, ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion (b n) (τ n) (hτ n) A), C⟫ =
    ⟪reflL2 Θ hΘ A, insertion (b' n) (τ' n) (hτ' n) C⟫

variable {Θ hΘ}

/-- The slab action of block `n`. -/
noncomputable def SlabData.D (S : SlabData Θ hΘ V) (n : ℤ × ℤ) :
    Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V) :=
  truncSlab Θ hΘ (S.b n) (S.b' n) (S.τ n) (S.τ' n) (S.hτ n) (S.hτ' n) (S.hV n) (S.hV' n)
    (S.hadj n)

variable (Θ hΘ)

/-- **The chart pairing on the law** (`OddOrder.ChartPairing`): pairing `lawB`, outer coefficients
`Wm`, `Wp` (holomorphic, Fourier-weighted bounds), slab actions `D n = truncSlab (b n)`, with the
real-axis cost input `hcost` of `lem:cost`. -/
noncomputable def lawChartPairing {μc a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (ha₀ : a₀ ≤ π / (2 * μc)) (S : SlabData Θ hΘ V)
    (Wm Wp : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs (S.D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N) :
    ChartPairing (Completion (OSVec (reflL2 Θ hΘ) V)) μc a₀ K₀ Y N M Cm C₀ C₁ where
  B := lawB Θ hΘ hVs
  norm_B := norm_pairOf_le _
  D := S.D
  Wm := Wm
  Wp := Wp
  hWm i := (hm i).1.differentiableOn.mono (ChartPairing.rect_subset ha₀)
  norm_Wm i z hz := by
    obtain ⟨hre, him⟩ := ChartPairing.abs_le_of_mem_rect hz
    exact (hm i).2 z (hre.trans ha₀) (by linarith)
  hWp i := (hp i).1
  norm_Wp i z hre him := (hp i).2 z hre him
  cost_real := hcost

section Fields

variable {μc a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ} (ha₀ : a₀ ≤ π / (2 * μc))
  (S : SlabData Θ hΘ V) (Wm Wp : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
  (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
  (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
  (hcost : ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs (S.D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N)

@[simp] theorem lawChartPairing_B :
    (lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ S Wm Wp hm hp hcost).B = lawB Θ hΘ hVs := rfl

@[simp] theorem lawChartPairing_D :
    (lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ S Wm Wp hm hp hcost).D = S.D := rfl

@[simp] theorem lawChartPairing_Wm :
    (lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ S Wm Wp hm hp hcost).Wm = Wm := rfl

@[simp] theorem lawChartPairing_Wp :
    (lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ S Wm Wp hm hp hcost).Wp = Wp := rfl

end Fields

/-- **The real-axis cost input from eq. `(polar)`** (Qiu, `lem:cost`): if every real-axis right
coefficient `Wp q x` is the class of a local vector with `L⁴` norm `≤ C₁ w(q)`, and every block
`b n` (reflected conjugate `b' n`) is dominated by `β n` (`β' n`) whose chain obeys eq. `(polar)`
at cost `M`, then `hcost` of `lawChartPairing` holds. -/
theorem cost_real_of_polar {μc C₁ M : ℝ} {N : ℕ} (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    (S : SlabData Θ hΘ V) (Wp : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
    (hrep : ∀ q, ∀ x : ℝ, |x| ≤ π / (2 * μc) → ∃ W : OSVec (reflL2 Θ hΘ) V,
      (W : Completion (OSVec (reflL2 Θ hΘ) V)) = Wp q x ∧ MemLp (W.vec : Ω → ℂ) 4 μ ∧
        eLpNorm (W.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁ * fourierWeight q))
    (β β' : ℤ × ℤ → Ω → ℂ) (hb : ∀ n, ∀ᵐ ω ∂μ, ‖S.b n ω‖ ≤ ‖β n ω‖)
    (hb' : ∀ n, ∀ᵐ ω ∂μ, ‖S.b' n ω‖ ≤ ‖β' n ω‖)
    (hpolar : ∀ n, MemLp (chainProd (β n) (β' n) (S.τ n) (S.τ' n) N) 2 μ ∧
      eLpNorm (chainProd (β n) (β' n) (S.τ n) (S.τ' n) N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N))) :
    ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs (S.D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N := by
  intro n q x hx
  obtain ⟨W, hW, hW4⟩ := hrep q x hx
  rw [← hW]
  exact cost_of_polar Θ hΘ (S.b n) (S.b' n) (S.τ n) (S.τ' n) (S.hτ n) (S.hτ' n) (S.hV n)
    (S.hV' n) (S.hadj n) (β n) (β' n) (hb n) (hb' n) N hM
    (mul_nonneg hC₁ (fourierWeight_nonneg q)) (hpolar n) W hW4

end Chart

end StatMech.Ising.Scaling.LawPairing
