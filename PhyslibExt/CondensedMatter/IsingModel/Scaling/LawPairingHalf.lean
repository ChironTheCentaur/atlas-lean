/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSlab
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawDense
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedWiring

/-!
# The Chart Pairing on the Limit Law: Half-Space Instance (rung SR1 of S-real)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`, and `reflection.tex`, `lem:slab`. This file instantiates
`LawPairing.lawChartPairing` on the 3D Ising limit law (`isingLaw T hd`, PR #1148):

* `posIdx T ρ`: the indices whose tests are supported in the half-space `{ρ.L ≥ 0}`; its
  half-space variables `halfV (posIdx T ρ)` carry the `Fact` of `truncSlab` (`factPosHalfV`);
* `star_mem_halfV`: the half-space variables are closed under complex conjugation, so the pairing
  `lawB` exists on their reflection space `lawE F`;
* `monoL2_mem_halfV`: every family monomial is a half-space variable (`L²` limit of its clipped
  cylinder versions, by `abs_prod_sub_prod_clip_le` and the law's moments); hence
  `lawSpan ≤ halfV (posIdx)` and the inclusion `inclₗᵢ` of reflection spaces;
* `toLawEₗᵢ F hT : isingOS d c →ₗᵢ lawE F`: D1's isometry `isingOSLawₗᵢₑ` followed by the inclusion.
  The outer vectors of the moment OS model (#1127: chart vectors, strip vectors) transport along it
  (`LawPairing.offsetCoeff_map`, `transport_decay`), and on family monomials it is
  `[a] ↦ [∏ X(f (j i))]` (`toLawEₗᵢ_isingVec`);
* `slabDataLaw`: the slab data of bounded continuous cylinder blocks `φ n` with index shifts
  `σ n`, `π n` (`hV`, `hV'` from `insertion_mem_halfV`, `hadj` from `hadj_law`), and its truncation
  `truncBlocks L` of continuous unbounded blocks `blk n` by `truncC L` (Qiu's `D_L`), with the
  domination `‖b_L‖ ≤ ‖blk‖` that `cost_real_of_polar` needs (`norm_truncBlocks_le`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology UniformSpace
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ} {Rs : SiteReflection d} {T : TestFamily d} {ρ : RealReflection Rs}

/-! ## Conjugation of `L²` functions is an isometry -/

section Star

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem norm_star_Lp (f : Lp ℂ 2 μ) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_star f] with ω h
  rw [h, Pi.star_apply, RCLike.star_def, Complex.norm_conj]

/-- Conjugation as an additive map of `L²`. -/
noncomputable def starAdd : Lp ℂ 2 μ →+ Lp ℂ 2 μ where
  toFun := star
  map_zero' := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (0 : Lp ℂ 2 μ), Lp.coeFn_zero ℂ 2 μ] with ω h1 h2
    rw [h1, Pi.star_apply, h2]
    simp
  map_add' := star_add_Lp

theorem continuous_star_Lp : Continuous (star : Lp ℂ 2 μ → Lp ℂ 2 μ) :=
  (AddMonoidHomClass.lipschitz_of_bound (starAdd (μ := μ)) 1 fun x => by
    change ‖star x‖ ≤ 1 * ‖x‖
    rw [norm_star_Lp, one_mul]).continuous

end Star

/-! ## The half-space indices and their variables -/

variable (T ρ) in
/-- The indices whose tests are supported in the half-space `{ρ.L ≥ 0}`. -/
def posIdx : Set ℕ := {j | ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z}

theorem posIdx_supp : ∀ j ∈ posIdx T ρ, ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z := fun _ hj => hj

variable {hd : 2 < d} {P : Set ℕ}

/-- `star (cyl g) = cyl (star g)`. -/
theorem star_cylL2 [MomentScales d] (g : (↥P → ℝ) →ᵇ ℂ) :
    star (cylL2 (T := T) P hd g) = cylL2 (T := T) P hd (star g) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (cylL2 (T := T) P hd g), coeFn_cylL2 (T := T) P hd g,
    coeFn_cylL2 (T := T) P hd (star g)] with x h1 h2 h3
  rw [h1, h3, Pi.star_apply, h2]
  rfl

/-- **The half-space variables are closed under complex conjugation.** -/
theorem star_mem_halfV [MomentScales d]
    : ∀ a ∈ halfV (T := T) P hd, star a ∈ halfV (T := T) P hd := by
  have hcl : IsClosed ((fun a : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) => star a) ⁻¹'
      (halfV (T := T) P hd : Set _)) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_star_Lp
  have hsub : (LinearMap.range (cylL2 (T := T) P hd) : Set _) ⊆
      (fun a : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) => star a) ⁻¹'
        (halfV (T := T) P hd : Set _) := by
    rintro _ ⟨g, rfl⟩
    simp only [Set.mem_preimage, star_cylL2]
    exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  intro a ha
  have : a ∈ closure (LinearMap.range (cylL2 (T := T) P hd) : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  exact closure_minimal hsub hcl this

/-! ## Family monomials are half-space variables -/

/-- The clipped monomial as a complex bounded continuous cylinder function of the coordinates in
`P` (for indices `j i ∈ P`). -/
noncomputable def clipCyl {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ P) (R : ℝ) :
    (↥P → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ((∏ i, clip R (y ⟨j i, hj i⟩) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      (continuous_clip R).comp (continuous_apply _)))
    (|R| ^ k) fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ i, |clip R (y ⟨j i, hj i⟩)| ≤ ∏ _i : Fin k, |R| :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_clip_le R _
        _ = |R| ^ k := by simp

/-- The truncation error of the clipped monomial is dominated by `(2/R) Σ_i |x_{j i}|^{k+1}`, an
`L²` function of the law. -/
theorem memLp_clipErrBound [MomentScales d] {k : ℕ} (j : Fin k → ℕ) :
    MemLp (fun x : ℕ → ℝ => ∑ i, |x (j i)| ^ (k + 1)) 2 (isingLaw T hd : Measure (ℕ → ℝ)) := by
  refine memLp_finsetSum _ (f := fun i (x : ℕ → ℝ) => |x (j i)| ^ (k + 1)) fun i _ => ?_
  have hc : Continuous fun x : ℕ → ℝ => |x (j i)| ^ (k + 1) :=
    ((continuous_apply (j i)).abs).pow _
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hp : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := by positivity
  refine (integrable_abs_rpow T hd (j i) hp).congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_pow, abs_abs]
  rw [Real.rpow_natCast, ← pow_mul, mul_comm]

/-- **Every family monomial with indices in `P` is a half-space variable.** -/
theorem monoFun_mem_halfV [MomentScales d] {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ P) :
    (memLp_monoFun (T := T) hd j).toLp _ ∈ halfV (T := T) P hd := by
  set μ : Measure (ℕ → ℝ) := (isingLaw T hd : Measure (ℕ → ℝ))
  set m := (memLp_monoFun (T := T) hd j).toLp _
  set S : (ℕ → ℝ) → ℝ := fun x => ∑ i, |x (j i)| ^ (k + 1)
  have hS := memLp_clipErrBound (T := T) (hd := hd) j
  have hlim : Tendsto (fun n : ℕ => cylL2 (T := T) P hd (clipCyl j hj ((n : ℝ) + 1))) atTop
      (𝓝 m) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hb : ∀ n : ℕ, eLpNorm (⇑(cylL2 (T := T) P hd (clipCyl j hj ((n : ℝ) + 1))) - ⇑m) 2 μ ≤
        ENNReal.ofReal (2 / ((n : ℝ) + 1)) * eLpNorm S 2 μ := by
      intro n
      have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hS' : eLpNorm (fun x => 2 / ((n : ℝ) + 1) * S x) 2 μ =
          ENNReal.ofReal (2 / ((n : ℝ) + 1)) * eLpNorm S 2 μ := by
        have := eLpNorm_const_smul (2 / ((n : ℝ) + 1)) S 2 μ
        rw [Real.eNorm_eq_ofReal (by positivity)] at this
        exact this
      rw [← hS']
      refine eLpNorm_mono_ae (g := fun x => 2 / ((n : ℝ) + 1) * S x)
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [coeFn_cylL2 (T := T) P hd (clipCyl j hj ((n : ℝ) + 1)),
        MemLp.coeFn_toLp (memLp_monoFun (T := T) hd j)] with x h1 h2
      rw [Pi.sub_apply, h1, h2, Real.norm_eq_abs, abs_of_nonneg (by
        have : 0 ≤ S x := Finset.sum_nonneg fun i _ => by positivity
        positivity)]
      change ‖(((∏ i, clip ((n : ℝ) + 1) (x (j i)) : ℝ) : ℂ)) - ((∏ i, x (j i) : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact abs_prod_sub_prod_clip_le (fun i => x (j i)) hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hS.eLpNorm_ne_top)
  have hmem : ∀ n : ℕ, cylL2 (T := T) P hd (clipCyl j hj ((n : ℝ) + 1)) ∈ halfV (T := T) P hd :=
    fun n => Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
    (Eventually.of_forall hmem)

/-! ## The reflection space of the half-space variables -/

section Space

variable [hd' : Fact (2 < d)] {c : ChartMirror d} (F : FamilyReflection T c.real)

instance factPosHalfV [MomentScales d]
    : Fact ((∀ x, reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
      (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F) x) = x) ∧
    IsRP (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
      (halfV (T := T) (posIdx T c.real) hd'.out)) :=
  fact_halfV F posIdx_supp

/-- **The reflection space of the half-space variables of the limit law.** -/
abbrev lawE [MomentScales d] : Type :=
  Completion (OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
    (halfV (T := T) (posIdx T c.real) hd'.out))

/-- The pairing `𝓑` on `lawE F`. -/
noncomputable def lawPair [MomentScales d] : lawE F →L[ℂ] lawE F →L[ℂ] ℂ :=
  lawB (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F) star_mem_halfV

/-- **The span of the family monomials lies in the half-space variables.** -/
theorem lawSpan_le_halfV [MomentScales d] :
    lawSpan (T := T) (c := c) ≤ halfV (T := T) (posIdx T c.real) hd'.out := by
  change LinearMap.range (Finsupp.linearCombination ℂ (lawVec (T := T) (c := c))) ≤ _
  rw [Finsupp.range_linearCombination, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact monoFun_mem_halfV a.j fun i z hz => a.supp i z hz

/-- The inclusion of local vectors `lawSpan → halfV` (same reflection), linear. -/
noncomputable def inclLoc [MomentScales d] :
    OSVec (lawReflL2 hd'.out F) (lawSpan (T := T) (c := c)) →ₗ[ℂ]
      OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
        (halfV (T := T) (posIdx T c.real) hd'.out) where
  toFun a := mk a.vec (lawSpan_le_halfV a.vec_mem)
  map_add' _ _ := ext' rfl
  map_smul' _ _ := ext' rfl

theorem inner_inclLoc [MomentScales d]
    (a b : OSVec (lawReflL2 hd'.out F) (lawSpan (T := T) (c := c))) :
    ⟪inclLoc F a, inclLoc F b⟫ = ⟪a, b⟫ := by
  rw [inner_def, inner_def]
  rfl

/-- **The inclusion of reflection spaces** `lawSpan → halfV`, a linear isometry. -/
noncomputable def inclₗᵢ [MomentScales d] :
    Completion (OSVec (lawReflL2 hd'.out F) (lawSpan (T := T) (c := c))) →ₗᵢ[ℂ] lawE F :=
  completionₗᵢ (inclLoc F) (inner_inclLoc F)

/-- **The moment OS space of #1114/#1127 embeds isometrically into the law's half-space
reflection space** (D1's isomorphism, then the inclusion). -/
noncomputable def toLawEₗᵢ [MomentScales d]
    (hT : T.IsBoxDense c.real) : isingOS d c →ₗᵢ[ℂ] lawE F :=
  (inclₗᵢ F).comp (isingOSLawₗᵢₑ F hT).toLinearIsometry

/-- On family monomials: `[a] ↦ [∏ X(f (j i))]`. -/
theorem toLawEₗᵢ_isingVec [MomentScales d] (hT : T.IsBoxDense c.real) (a : FamMono T c.real) :
    toLawEₗᵢ F hT (isingVec c a.toPos) =
      ((mk (monoL2 hd'.out a) (lawSpan_le_halfV ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩) :
        OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
          (halfV (T := T) (posIdx T c.real) hd'.out)) : lawE F) := by
  change inclₗᵢ F (isingOSLawₗᵢₑ F hT (isingVec c a.toPos)) = _
  rw [isingOSLawₗᵢₑ_isingVec, inclₗᵢ, completionₗᵢ_coe]
  rfl

end Space

/-! ## Slab data of cylinder blocks and their truncations -/

section Blocks

variable [hd' : Fact (2 < d)] {c : ChartMirror d} (F : FamilyReflection T c.real)

/-- The `L^∞` class of a bounded continuous cylinder function of the half-space coordinates. -/
noncomputable def cylLinf [MomentScales d] (φ : (↥(posIdx T c.real) → ℝ) →ᵇ ℂ) :
    Lp ℂ ∞ (isingLaw T hd'.out : Measure (ℕ → ℝ)) :=
  BoundedContinuousFunction.toLp ∞ (isingLaw T hd'.out : Measure (ℕ → ℝ)) ℂ
    (cylBCF (posIdx T c.real) φ)

theorem coeFn_cylLinf [MomentScales d] (φ : (↥(posIdx T c.real) → ℝ) →ᵇ ℂ) :
    (cylLinf (T := T) (c := c) φ : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun x => φ (restr (posIdx T c.real) x) :=
  (BoundedContinuousFunction.coeFn_toLp _ _ _ _).trans (Eventually.of_forall fun _ => rfl)

/-- The geometric data of the middle blocks: per block index `n` a bounded continuous cylinder
function `φ n` of the half-space coordinates, its reflected conjugate `φ' n`, and index shifts
`σ n`, `π n` mapping the half-space indices into themselves, measure-preserving, with
`π (θ (σ j)) = θ j` (Qiu, `lem:slab`: the slab sits between the mirror and its shift). -/
structure CylBlocks [MomentScales d] where
  φ : ℤ × ℤ → (↥(posIdx T c.real) → ℝ) →ᵇ ℂ
  φ' : ℤ × ℤ → (↥(posIdx T c.real) → ℝ) →ᵇ ℂ
  σ : ℤ × ℤ → ℕ → ℕ
  π : ℤ × ℤ → ℕ → ℕ
  hσP : ∀ n, ∀ j ∈ posIdx T c.real, σ n j ∈ posIdx T c.real
  hπP : ∀ n, ∀ j ∈ posIdx T c.real, π n j ∈ posIdx T c.real
  hσ : ∀ n, MeasurePreserving (lawRefl (σ n)) (isingLaw T hd'.out : Measure (ℕ → ℝ))
    (isingLaw T hd'.out : Measure (ℕ → ℝ))
  hπ : ∀ n, MeasurePreserving (lawRefl (π n)) (isingLaw T hd'.out : Measure (ℕ → ℝ))
    (isingLaw T hd'.out : Measure (ℕ → ℝ))
  hrel : ∀ n j, π n (F.θ (σ n j)) = F.θ j
  hφ' : ∀ n x, φ' n (restr (posIdx T c.real) x) =
    conj (φ n (restr (posIdx T c.real) (lawRefl F.θ (lawRefl (π n) x))))

/-- **The slab data of cylinder blocks** (`LawPairing.SlabData` on the law): `b n = [φ n]`,
`τ n = x ↦ x ∘ σ n`, `b' n = [φ' n]`, `τ' n = x ↦ x ∘ π n`. -/
noncomputable def slabDataLaw [MomentScales d] (G : CylBlocks F) :
    SlabData (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
      (halfV (T := T) (posIdx T c.real) hd'.out) where
  b n := cylLinf (G.φ n)
  b' n := cylLinf (G.φ' n)
  τ n := lawRefl (G.σ n)
  τ' n := lawRefl (G.π n)
  hτ := G.hσ
  hτ' := G.hπ
  hV n := insertion_mem_halfV (G.φ n) _ (coeFn_cylLinf (G.φ n)) (G.σ n) (G.hσP n) (G.hσ n)
  hV' n := insertion_mem_halfV (G.φ' n) _ (coeFn_cylLinf (G.φ' n)) (G.π n) (G.hπP n) (G.hπ n)
  hadj n A _ C _ := hadj_law F _ _ (G.σ n) (G.π n) (G.hσ n) (G.hπ n) (G.hrel n) (by
    have h2 := ((measurePreserving_lawRefl hd'.out F).comp
      (G.hπ n)).quasiMeasurePreserving.ae_eq_comp (coeFn_cylLinf (T := T) (c := c) (G.φ n))
    filter_upwards [coeFn_cylLinf (T := T) (c := c) (G.φ' n), h2] with x h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, G.hφ', h2]) A C

/-! ### Truncation of continuous blocks (Qiu's `D_L`) -/

/-- `truncC` commutes with conjugation (its factor is real). -/
theorem truncC_conj (L : ℝ) (z : ℂ) : truncC L (conj z) = conj (truncC L z) := by
  simp [truncC, map_mul, Complex.conj_ofReal]

/-- The truncation `truncC L ∘ g` of a continuous block, as a bounded continuous function. -/
noncomputable def truncBCF {L : ℝ} (hL : 0 < L) (g : (↥(posIdx T c.real) → ℝ) → ℂ)
    (hg : Continuous g) : (↥(posIdx T c.real) → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => truncC L (g y))
    ((continuous_truncC hL).comp hg) L fun _ => norm_truncC_le_level hL _

/-- The continuous (unbounded) middle blocks with their reflected conjugates and index shifts. -/
structure ContBlocks [MomentScales d] where
  blk : ℤ × ℤ → (↥(posIdx T c.real) → ℝ) → ℂ
  blk' : ℤ × ℤ → (↥(posIdx T c.real) → ℝ) → ℂ
  hblk : ∀ n, Continuous (blk n)
  hblk' : ∀ n, Continuous (blk' n)
  σ : ℤ × ℤ → ℕ → ℕ
  π : ℤ × ℤ → ℕ → ℕ
  hσP : ∀ n, ∀ j ∈ posIdx T c.real, σ n j ∈ posIdx T c.real
  hπP : ∀ n, ∀ j ∈ posIdx T c.real, π n j ∈ posIdx T c.real
  hσ : ∀ n, MeasurePreserving (lawRefl (σ n)) (isingLaw T hd'.out : Measure (ℕ → ℝ))
    (isingLaw T hd'.out : Measure (ℕ → ℝ))
  hπ : ∀ n, MeasurePreserving (lawRefl (π n)) (isingLaw T hd'.out : Measure (ℕ → ℝ))
    (isingLaw T hd'.out : Measure (ℕ → ℝ))
  hrel : ∀ n j, π n (F.θ (σ n j)) = F.θ j
  hblk_rel : ∀ n x, blk' n (restr (posIdx T c.real) x) =
    conj (blk n (restr (posIdx T c.real) (lawRefl F.θ (lawRefl (π n) x))))

/-- **The truncated blocks at level `L`** (`b_L = truncC L ∘ B`, Qiu's `B 1{|h²B| ≤ L}` made
continuous). -/
noncomputable def truncBlocks [MomentScales d]
    (B : ContBlocks F) {L : ℝ} (hL : 0 < L) : CylBlocks F where
  φ n := truncBCF hL (B.blk n) (B.hblk n)
  φ' n := truncBCF hL (B.blk' n) (B.hblk' n)
  σ := B.σ
  π := B.π
  hσP := B.hσP
  hπP := B.hπP
  hσ := B.hσ
  hπ := B.hπ
  hrel := B.hrel
  hφ' n x := by
    change truncC L (B.blk' n _) = conj (truncC L (B.blk n _))
    rw [B.hblk_rel, truncC_conj]

/-- **Domination by the untruncated block**: `‖b_L(ω)‖ ≤ ‖B(ω)‖` a.e. (the `hb` of
`cost_real_of_polar` with `β = B`). -/
theorem norm_truncBlocks_le [MomentScales d] (B : ContBlocks F) {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ) :
    ∀ᵐ x ∂(isingLaw T hd'.out : Measure (ℕ → ℝ)),
      ‖(slabDataLaw F (truncBlocks F B hL)).b n x‖ ≤ ‖B.blk n (restr (posIdx T c.real) x)‖ := by
  filter_upwards [coeFn_cylLinf (T := T) (c := c) ((truncBlocks F B hL).φ n)] with x h
  change ‖(cylLinf ((truncBlocks F B hL).φ n) : (ℕ → ℝ) → ℂ) x‖ ≤ _
  rw [h]
  exact norm_truncC_le hL _

/-- The same for the reflected conjugates. -/
theorem norm_truncBlocks_le' [MomentScales d] (B : ContBlocks F) {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ) :
    ∀ᵐ x ∂(isingLaw T hd'.out : Measure (ℕ → ℝ)),
      ‖(slabDataLaw F (truncBlocks F B hL)).b' n x‖ ≤ ‖B.blk' n (restr (posIdx T c.real) x)‖ := by
  filter_upwards [coeFn_cylLinf (T := T) (c := c) ((truncBlocks F B hL).φ' n)] with x h
  change ‖(cylLinf ((truncBlocks F B hL).φ' n) : (ℕ → ℝ) → ℂ) x‖ ≤ _
  rw [h]
  exact norm_truncC_le hL _

end Blocks

end StatMech.Ising.Scaling.Law
