/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SlabInsertion

/-!
# Half-Space Variables, Reflection Positivity of the Law, and Slab Insertions (piece D3)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`reflection.tex`, Section `sec:rp`: "For a plane reflection `Θ`, reflection positivity here means
`𝔼[(Θ Ā) A] ≥ 0` for bounded cylinder functions of tests supported in the open positive
half-space. Approximation … extends this to bounded local random variables measurable in that
half-space." and the hypotheses of Lemma `lem:slab` (`SlabInsertion.truncSlab`).

Setting: the limit law `isingLaw T hd` on `ℕ → ℝ` (PR #1148) with a family reflection
`F : FamilyReflection T ρ` (index involution `θ`, law reflection `x ↦ x ∘ θ`), and a set `P ⊆ ℕ`
of indices whose tests are supported in the half-space `{ρ.L ≥ 0}`.

Main results:
* `lawRefl_nonneg_real`: **reflection positivity of the law** for every bounded continuous real
  function `h` of the half-space coordinates `(x j)_{j ∈ P}`:
  `0 ≤ ∫ h(x ∘ θ |_P) h(x |_P) d(law)`, from the lattice (`freeState_refl_nonneg`, rung 3a) through
  the weak limit;
* `halfV P`: the closed span in `L²(law)` of the bounded continuous cylinder functions of the
  half-space coordinates; `isRP_halfV` and the instance `factHalfV` (the `Fact` that
  `SlabInsertion.truncSlab` needs);
* `insertion_mem_halfV` (`hV` of `truncSlab`): the insertion of a bounded continuous cylinder
  function `φ` of the half-space coordinates, with an index shift `x ↦ x ∘ σ` that is
  measure-preserving and maps `P` into `P`, preserves `halfV P`;
* `hadj_of_measurePreserving` (`hadj` of `truncSlab`, any `Ω`): if `τ ∘ Θ ∘ ψ = Θ` with `ψ`
  measure-preserving, the reflected adjoint of the insertion of `b` with shift `τ` is the insertion
  of `b' = conj (b ∘ Θ ∘ ψ)` with shift `ψ`.

The truncation used with these is continuous (`clip`-type), not Qiu's indicator `1{|h²B| ≤ L}`:
this keeps the insertion a bounded continuous cylinder function, and the two bounds the route needs
(`|b_L| ≤ |B|`, `|b_{L'} - b_L| ≤ |B| 1{|B| > L}`) hold for it as well.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawSlab

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.SlabInsertion

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ## The reflected adjoint of an insertion (any measure space) -/

section Adjoint

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **`hadj` of `truncSlab`**: if `τ ∘ Θ ∘ ψ = Θ` for a measure-preserving `ψ`, the reflected
adjoint of the insertion `C ↦ b · (C ∘ τ)` is the insertion of `b' = conj (b ∘ Θ ∘ ψ)` with shift
`ψ` (for a slab of width `l`, `τ` the shift by `l`, `Θ` the reflection at `0`: `ψ = Θ τ⁻¹ Θ = τ` and
`b'` is `b` reflected in the mid-plane and conjugated). -/
theorem hadj_of_measurePreserving (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (b : Lp ℂ ∞ μ)
    (τ ψ : Ω → Ω) (hτ : MeasurePreserving τ μ μ) (hψ : MeasurePreserving ψ μ μ)
    (hrel : ∀ ω, τ (Θ (ψ ω)) = Θ ω) (b' : Lp ℂ ∞ μ)
    (hb' : (b' : Ω → ℂ) =ᵐ[μ] fun ω => conj (b (Θ (ψ ω)))) (A C : Lp ℂ 2 μ) :
    ⟪reflL2 Θ hΘ (insertion b τ hτ A), C⟫ = ⟪reflL2 Θ hΘ A, insertion b' ψ hψ C⟫ := by
  rw [inner_reflL2_insertion_left, inner_reflL2_insertion]
  set g : Ω → ℂ := fun ω => conj (b (Θ ω) * A (τ (Θ ω))) * C ω with hg
  have hgm : AEStronglyMeasurable g μ :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable b).comp_measurePreserving hΘ).mul
        ((Lp.aestronglyMeasurable A).comp_measurePreserving (hτ.comp hΘ)))).mul
      (Lp.aestronglyMeasurable C)
  have hcomp : ∫ ω, g ω ∂μ = ∫ ω, g (ψ ω) ∂μ := by
    rw [← integral_map hψ.aemeasurable (hψ.map_eq.symm ▸ hgm), hψ.map_eq]
  change ∫ ω, g ω ∂μ = _
  rw [hcomp]
  refine integral_congr_ae ?_
  filter_upwards [hb'] with ω hω
  simp only [hg, hrel, hω, map_mul]
  ring

end Adjoint

/-! ## Reflection positivity of the law on the half-space coordinates -/

variable {d : ℕ} {Rs : SiteReflection d} {T : TestFamily d} {ρ : RealReflection Rs}

/-- The half-space coordinates `(x j)_{j ∈ P}`. -/
def restr (P : Set ℕ) (x : ℕ → ℝ) : ↥P → ℝ := fun j => x j

theorem continuous_restr (P : Set ℕ) : Continuous (restr P) :=
  continuous_pi fun j => continuous_apply (j : ℕ)

/-- The reflected lattice vector: `latticeVec n (Θ ω) = latticeVec n ω ∘ θ`. -/
theorem latticeVec_act (F : FamilyReflection T ρ) (n : ℕ) (ω : ConfigSpace (Site d)) :
    latticeVec T n (Rs.act ω) = lawRefl F.θ (latticeVec T n ω) := by
  funext j
  simp only [latticeVec, lawRefl, latticeField_act ρ, F.A_eq, F.f_eq]

variable (P : Set ℕ)

/-- **Lattice reflection positivity** for bounded continuous functions of the half-space
coordinates, every scale `n ≥ 1`. -/
theorem latticeLaw_refl_nonneg (F : FamilyReflection T ρ)
    (hP : ∀ j ∈ P, ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) (h : (↥P → ℝ) → ℝ) (hc : Continuous h)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ∫ x, h (restr P (lawRefl F.θ x)) * h (restr P x) ∂(latticeLaw T n : Measure (ℕ → ℝ)) := by
  have hH : Continuous fun x => h (restr P (lawRefl F.θ x)) * h (restr P x) :=
    (hc.comp ((continuous_restr P).comp (continuous_lawRefl F.θ))).mul
      (hc.comp (continuous_restr P))
  rw [integral_latticeLaw T n hH]
  set Pf : ConfigSpace (Site d) → ℝ := fun ω => h (restr P (latticeVec T n ω)) with hPf
  have hPc : Continuous Pf := hc.comp ((continuous_restr P).comp (continuous_latticeVec T n))
  have hPh : Rs.DependsOnHalf Pf := by
    intro ω ω' hω
    simp only [hPf]
    congr 1
    funext j
    exact latticeField_dependsOnHalf ρ (T.A j) hn (hP j j.2) ω ω' hω
  have := Rs.freeState_refl_nonneg (Ising.betaC d) 0
    (BoundedContinuousFunction.mkOfCompact ⟨Pf, hPc⟩) hPh
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at this
  refine this.trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hPf, latticeVec_act F]

variable {P}

/-- **Reflection positivity of the limit law** for bounded continuous real functions of the
half-space coordinates. -/
theorem lawRefl_nonneg_real [MomentScales d] (hd : 2 < d) (F : FamilyReflection T ρ)
    (hP : ∀ j ∈ P, ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) (h : (↥P → ℝ) → ℝ) (hc : Continuous h)
    {C : ℝ} (hC : ∀ y, |h y| ≤ C) :
    0 ≤ ∫ x, h (restr P (lawRefl F.θ x)) * h (restr P x) ∂(isingLaw T hd : Measure (ℕ → ℝ)) := by
  have hH : Continuous fun x => h (restr P (lawRefl F.θ x)) * h (restr P x) :=
    (hc.comp ((continuous_restr P).comp (continuous_lawRefl F.θ))).mul
      (hc.comp (continuous_restr P))
  let Hb : (ℕ → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨_, hH⟩ (2 * (C * C)) (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := hC (restr P (lawRefl F.θ x))
    have h2 := hC (restr P x)
    have h3 := hC (restr P (lawRefl F.θ y))
    have h4 := hC (restr P y)
    have e1 : |h (restr P (lawRefl F.θ x)) * h (restr P x)| ≤ C * C := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have e2 : |h (restr P (lawRefl F.θ y)) * h (restr P y)| ≤ C * C := by
      rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
    calc _ ≤ |h (restr P (lawRefl F.θ x)) * h (restr P x)| +
          |h (restr P (lawRefl F.θ y)) * h (restr P y)| := abs_sub _ _
      _ ≤ _ := by linarith)
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_lawSubseq T hd)) Hb
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  exact latticeLaw_refl_nonneg P F hP h hc (le_trans (by norm_num) (two_le_lawSubseq T hd n))

/-! ## The half-space variables `V` and reflection positivity on them -/

variable (hd : 2 < d) (P)

/-- Cylinder functions of the half-space coordinates as bounded continuous functions. -/
noncomputable def cylBCF : ((↥P → ℝ) →ᵇ ℂ) →ₗ[ℂ] ((ℕ → ℝ) →ᵇ ℂ) where
  toFun g := g.compContinuous ⟨restr P, continuous_restr P⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Cylinder functions of the half-space coordinates in `L²(law)`. -/
noncomputable def cylL2 [MomentScales d]
    : ((↥P → ℝ) →ᵇ ℂ) →ₗ[ℂ] Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  (BoundedContinuousFunction.toLp 2 (isingLaw T hd : Measure (ℕ → ℝ)) ℂ).toLinearMap ∘ₗ cylBCF P

theorem coeFn_cylL2 [MomentScales d] (g : (↥P → ℝ) →ᵇ ℂ) :
    (cylL2 (T := T) P hd g : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      fun x => g (restr P x) :=
  BoundedContinuousFunction.coeFn_toLp _ _ _ _

/-- **The half-space variables**: the closed span in `L²(law)` of the bounded continuous functions
of the coordinates `(x j)_{j ∈ P}`. -/
noncomputable def halfV [MomentScales d] : Submodule ℂ (Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))) :=
  (LinearMap.range (cylL2 (T := T) P hd)).topologicalClosure

variable {hd P}

/-- **Reflection positivity on cylinder functions** (complex: real and imaginary parts). -/
theorem refl_cylL2_nonneg [MomentScales d] (F : FamilyReflection T ρ)
    (hP : ∀ j ∈ P, ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) (g : (↥P → ℝ) →ᵇ ℂ) :
    0 ≤ (⟪reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F) (cylL2 (T := T) P hd g),
      cylL2 (T := T) P hd g⟫).re := by
  set μ : Measure (ℕ → ℝ) := (isingLaw T hd : Measure (ℕ → ℝ))
  have hΘ := measurePreserving_lawRefl hd F
  rw [inner_reflL2]
  have h1 := coeFn_reflL2 (lawRefl F.θ) hΘ (cylL2 (T := T) P hd g)
  have h2 := hΘ.quasiMeasurePreserving.ae_eq_comp (coeFn_cylL2 (T := T) P hd g)
  have h3 := coeFn_cylL2 (T := T) P hd g
  have heq : ∫ x, conj ((reflL2 (lawRefl F.θ) hΘ (cylL2 (T := T) P hd g) : (ℕ → ℝ) → ℂ) x) *
      (cylL2 (T := T) P hd g : (ℕ → ℝ) → ℂ) x ∂μ =
      ∫ x, conj (g (restr P (lawRefl F.θ x))) * g (restr P x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2, h3] with x h1 h2 h3
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h3]
  rw [heq]
  have hre : ∀ u v : ℂ, (conj u * v).re = u.re * v.re + u.im * v.im := by
    intro u v; simp [Complex.mul_re]
  have hgc : Continuous fun x => conj (g (restr P (lawRefl F.θ x))) * g (restr P x) :=
    (Complex.continuous_conj.comp (g.continuous.comp
      ((continuous_restr P).comp (continuous_lawRefl F.θ)))).mul
      (g.continuous.comp (continuous_restr P))
  have hgi : Integrable (fun x => conj (g (restr P (lawRefl F.θ x))) * g (restr P x)) μ := by
    refine Integrable.of_bound hgc.aestronglyMeasurable (‖g‖ * ‖g‖)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (g.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _)
      (norm_nonneg _)
  have hir := integral_re hgi
  simp only [RCLike.re_to_complex] at hir
  rw [← hir]
  simp only [hre]
  have hcr : Continuous fun y : ↥P → ℝ => (g y).re := Complex.continuous_re.comp g.continuous
  have hci : Continuous fun y : ↥P → ℝ => (g y).im := Complex.continuous_im.comp g.continuous
  have hbr : ∀ y, |(g y).re| ≤ ‖g‖ := fun y =>
    (Complex.abs_re_le_norm _).trans (g.norm_coe_le_norm y)
  have hbi : ∀ y, |(g y).im| ≤ ‖g‖ := fun y =>
    (Complex.abs_im_le_norm _).trans (g.norm_coe_le_norm y)
  have hint : ∀ (h : (↥P → ℝ) → ℝ), Continuous h → (∀ y, |h y| ≤ ‖g‖) →
      Integrable (fun x => h (restr P (lawRefl F.θ x)) * h (restr P x)) μ := by
    intro h hc hb
    refine Integrable.of_bound ((hc.comp ((continuous_restr P).comp
      (continuous_lawRefl F.θ))).mul (hc.comp (continuous_restr P))).aestronglyMeasurable
      (‖g‖ * ‖g‖) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _)
      ((abs_nonneg _).trans (hb (restr P (lawRefl F.θ x))))
  rw [integral_add (hint _ hcr hbr) (hint _ hci hbi)]
  exact add_nonneg (lawRefl_nonneg_real hd F hP _ hcr hbr) (lawRefl_nonneg_real hd F hP _ hci hbi)

/-- **Reflection positivity of the law on the half-space variables.** -/
theorem isRP_halfV [MomentScales d]
    (F : FamilyReflection T ρ) (hP : ∀ j ∈ P, ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) :
    IsRP (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F)) (halfV (T := T) P hd) := by
  intro a ha
  have hcl : IsClosed {a : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) |
      0 ≤ (⟪reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F) a, a⟫).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_inner.comp ((LinearIsometry.continuous _).prodMk continuous_id)))
  have hsub : (LinearMap.range (cylL2 (T := T) P hd) : Set _) ⊆ {a | 0 ≤
      (⟪reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F) a, a⟫).re} := by
    rintro _ ⟨g, rfl⟩
    exact refl_cylL2_nonneg F hP g
  have : a ∈ closure (LinearMap.range (cylL2 (T := T) P hd) : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  exact closure_minimal hsub hcl this

/-- The `Fact` that `SlabInsertion.truncSlab` needs, for the half-space variables of the law. -/
theorem fact_halfV [MomentScales d]
    (F : FamilyReflection T ρ) (hP : ∀ j ∈ P, ∀ z, T.f j z ≠ 0 → 0 ≤ ρ.L z) :
    Fact ((∀ x, reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F)
      (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F) x) = x) ∧
      IsRP (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F)) (halfV (T := T) P hd)) :=
  ⟨⟨fun x => lawReflL2_lawReflL2 hd F x, isRP_halfV F hP⟩⟩

/-! ## Slab insertions preserve the half-space variables -/

/-- An index map `σ` with `σ(P) ⊆ P` acts on the half-space coordinates. -/
def shiftP (σ : ℕ → ℕ) (hσP : ∀ j ∈ P, σ j ∈ P) (y : ↥P → ℝ) : ↥P → ℝ :=
  fun j => y ⟨σ j, hσP j j.2⟩

theorem continuous_shiftP (σ : ℕ → ℕ) (hσP : ∀ j ∈ P, σ j ∈ P) : Continuous (shiftP σ hσP) :=
  continuous_pi fun _ => continuous_apply _

theorem restr_lawRefl (σ : ℕ → ℕ) (hσP : ∀ j ∈ P, σ j ∈ P) (x : ℕ → ℝ) :
    restr P (lawRefl σ x) = shiftP σ hσP (restr P x) := rfl

/-- **`hV` of `truncSlab`**: the insertion of a bounded continuous cylinder function `φ` of the
half-space coordinates, with the index shift `x ↦ x ∘ σ` (`σ(P) ⊆ P`, measure-preserving), maps
the half-space variables into themselves. -/
theorem insertion_mem_halfV [MomentScales d]
    (φ : (↥P → ℝ) →ᵇ ℂ) (b : Lp ℂ ∞ (isingLaw T hd : Measure (ℕ → ℝ)))
    (hb : (b : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] fun x => φ (restr P x))
    (σ : ℕ → ℕ) (hσP : ∀ j ∈ P, σ j ∈ P)
    (hσ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ))
      (isingLaw T hd : Measure (ℕ → ℝ))) :
    ∀ C ∈ halfV (T := T) P hd, insertion b (lawRefl σ) hσ C ∈ halfV (T := T) P hd := by
  have hgen : ∀ g : (↥P → ℝ) →ᵇ ℂ, insertion b (lawRefl σ) hσ (cylL2 (T := T) P hd g) =
      cylL2 (T := T) P hd (φ * g.compContinuous ⟨shiftP σ hσP, continuous_shiftP σ hσP⟩) := by
    intro g
    refine Lp.ext ?_
    have h1 := coeFn_insertion b (lawRefl σ) hσ (cylL2 (T := T) P hd g)
    have h2 := hσ.quasiMeasurePreserving.ae_eq_comp (coeFn_cylL2 (T := T) P hd g)
    filter_upwards [h1, h2, hb, coeFn_cylL2 (T := T) P hd
      (φ * g.compContinuous ⟨shiftP σ hσP, continuous_shiftP σ hσP⟩)] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h3, h4]
    rfl
  have hcl : IsClosed ((insertion b (lawRefl σ) hσ) ⁻¹' (halfV (T := T) P hd : Set _)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (insertion b (lawRefl σ) hσ).continuous
  have hsub : (LinearMap.range (cylL2 (T := T) P hd) : Set _) ⊆
      (insertion b (lawRefl σ) hσ) ⁻¹' (halfV (T := T) P hd : Set _) := by
    rintro _ ⟨g, rfl⟩
    simp only [Set.mem_preimage, hgen]
    exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  intro C hC
  have : C ∈ closure (LinearMap.range (cylL2 (T := T) P hd) : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  exact closure_minimal hsub hcl this

/-- **`hadj` of `truncSlab` for the law**: index maps `σ` (the shift) and `π` with
`π ∘ θ ∘ σ = θ`; the reflected adjoint insertion is that of `b' = conj (b ∘ Θ ∘ ψ)`. -/
theorem hadj_law [MomentScales d]
    (F : FamilyReflection T ρ) (b b' : Lp ℂ ∞ (isingLaw T hd : Measure (ℕ → ℝ)))
    (σ π : ℕ → ℕ)
    (hσ : MeasurePreserving (lawRefl σ) (isingLaw T hd : Measure (ℕ → ℝ))
      (isingLaw T hd : Measure (ℕ → ℝ)))
    (hπ : MeasurePreserving (lawRefl π) (isingLaw T hd : Measure (ℕ → ℝ))
      (isingLaw T hd : Measure (ℕ → ℝ)))
    (hrel : ∀ j, π (F.θ (σ j)) = F.θ j)
    (hb' : (b' : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))]
      fun x => conj (b (lawRefl F.θ (lawRefl π x))))
    (A C : Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ))) :
    ⟪reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F) (insertion b (lawRefl σ) hσ A), C⟫ =
      ⟪reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F) A, insertion b' (lawRefl π) hπ C⟫ :=
  hadj_of_measurePreserving _ _ b _ _ hσ hπ (fun x => by funext j; simp [lawRefl, hrel]) b' hb' A C

end StatMech.Ising.Scaling.LawSlab
