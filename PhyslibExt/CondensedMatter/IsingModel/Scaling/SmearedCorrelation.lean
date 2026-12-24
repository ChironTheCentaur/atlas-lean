/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SmearedObservables

/-!
# Smeared correlations as matrix elements of the step (Qiu, `sec:raw`, piece 3e-3b)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`: "a product cutoff gives exactly the smeared form of `eq:mesh`, with coefficient
phases moving with the centers". For per-label coefficients `φ_i` (finitely supported, phases
included) and centres `Y_i`,

* `smAt Y φ = Σ_z φ(z) σ_{Y+z}` and `integral_prod_smAt`: `𝔼 ∏_i smAt (Y_i) φ_i =
  Σ_Z (∏_i φ_i(Z_i)) 𝔼 ∏_i σ_{Y_i + Z_i}`;
* `stepL2_toLp_prod_smAt`: the step `τ_b` moves every centre by `b`;
* `integral_prod_smAt_eq_inner`: for a split of the labels into `U` and its complement,
  `𝔼 ∏_i smAt = ⟪[∏_{i ∉ U} conj smAt], [∏_{i ∈ U} smAt]⟫`;
* `integral_prod_smAt_shift`: moving only the labels in `U` by `j b` gives
  `⟪a, τ_{jb} c⟫` (the shift correlation of `TransferSlice`).
-/

@[expose] public section

open MeasureTheory Finset
open scoped BoundedContinuousFunction ComplexConjugate

namespace StatMech.Ising.Scaling.SmearedCorrelation

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Ising.Scaling.ReflectionSemigroup

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {d : ℕ}

/-- The smeared spin `Σ_z φ(z) σ_{Y+z}` about the centre `Y`. -/
noncomputable def smAt (Y : Site d) (φ : Site d →₀ ℂ) : ConfigSpace (Site d) →ᵇ ℂ :=
  smeared (φ.support.image (Y + ·)) (fun x => φ (x - Y))

theorem smAt_apply (Y : Site d) (φ : Site d →₀ ℂ) (ω : ConfigSpace (Site d)) :
    smAt Y φ ω = ∑ z ∈ φ.support, φ z * ((spin ω (Y + z) : ℝ) : ℂ) := by
  rw [smAt, smeared_apply, sum_image (fun x _ y _ h => add_left_cancel h)]
  simp

/-- The step moves the centre: `smAt Y φ ∘ τ_b = smAt (Y + b) φ`. -/
theorem smAt_comp_stepMap (Y b : Site d) (φ : Site d →₀ ℂ) (ω : ConfigSpace (Site d)) :
    smAt Y φ (stepMap b ω) = smAt (Y + b) φ ω := by
  rw [smAt_apply, smAt_apply]
  refine sum_congr rfl fun z _ => ?_
  have : Y + z + b = Y + b + z := add_right_comm _ _ _
  simp only [spin, stepMap, this]

theorem prod_apply' {ι : Type*} (s : Finset ι) (F : ι → ConfigSpace (Site d) →ᵇ ℂ)
    (ω : ConfigSpace (Site d)) : (∏ i ∈ s, F i) ω = ∏ i ∈ s, F i ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [prod_cons, prod_cons, ← ih]; rfl

/-- `reflL2` of a bounded continuous function is the composed function. -/
theorem reflL2_toLp (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    {Θ : ConfigSpace (Site d) → ConfigSpace (Site d)} (hΘc : Continuous Θ)
    (hΘ : MeasurePreserving Θ μ μ) (F : ConfigSpace (Site d) →ᵇ ℂ) :
    reflL2 Θ hΘ (F.toLp 2 μ ℂ) = (F.compContinuous ⟨Θ, hΘc⟩).toLp 2 μ ℂ := by
  refine Lp.ext ?_
  have h1 := BoundedContinuousFunction.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) ℂ F
  have h2 := Lp.coeFn_compMeasurePreserving (F.toLp 2 μ ℂ) hΘ
  have h1' := hΘ.quasiMeasurePreserving.ae_eq_comp h1
  have h3 := BoundedContinuousFunction.coeFn_toLp (E := ℂ) (p := 2) (μ := μ) ℂ
    (F.compContinuous ⟨Θ, hΘc⟩)
  change (Lp.compMeasurePreserving Θ hΘ (F.toLp 2 μ ℂ) : ConfigSpace (Site d) → ℂ) =ᵐ[μ] _
  filter_upwards [h2, h1', h3] with ω e2 e1 e3
  rw [e2, e3]
  exact e1

/-- **The step moves every centre**:
`τ_b [∏_{i ∈ s} smAt (Y i) (φ i)] = [∏ smAt (Y i + b) (φ i)]`. -/
theorem stepL2_toLp_prod_smAt (hd : 2 < d) {ι : Type*} (s : Finset ι) (Y : ι → Site d)
    (φ : ι → Site d →₀ ℂ) (b : Site d) :
    stepL2 hd b ((∏ i ∈ s, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ) =
      (∏ i ∈ s, smAt (Y i + b) (φ i)).toLp 2 (critFree d) ℂ := by
  rw [stepL2, reflL2_toLp _ (continuous_stepMap b)]
  congr 1
  ext ω
  rw [BoundedContinuousFunction.compContinuous_apply, prod_apply', prod_apply']
  exact prod_congr rfl fun i _ => smAt_comp_stepMap _ _ _ _

variable {k : ℕ}

/-- **Expansion of a smeared correlation**: `𝔼 ∏_i smAt (Y_i) φ_i =
Σ_Z (∏_i φ_i(Z_i)) 𝔼 ∏_i σ_{Y_i + Z_i}`. -/
theorem integral_prod_smAt (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    (Y : Fin k → Site d) (φ : Fin k → Site d →₀ ℂ) :
    ∫ ω, (∏ i, smAt (Y i) (φ i)) ω ∂μ =
      ∑ Z ∈ Fintype.piFinset (fun i => (φ i).support),
        (∏ i, φ i (Z i)) * ∫ ω, (∏ i, spinC (Y i + Z i)) ω ∂μ := by
  simp_rw [prod_apply', smAt_apply]
  simp_rw [prod_univ_sum]
  rw [integral_finsetSum _ fun Z _ => ?_]
  · refine sum_congr rfl fun Z _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [spinC_apply, prod_mul_distrib]
  · have : (fun ω => ∏ i, φ i (Z i) * ((spin ω (Y i + Z i) : ℝ) : ℂ)) =
        fun ω => (∏ i, φ i (Z i)) * (∏ i, spinC (Y i + Z i)) ω := by
      funext ω; simp only [prod_apply', spinC_apply, prod_mul_distrib]
    rw [this]
    exact (BoundedContinuousFunction.integrable μ _).const_mul _

/-- **A smeared correlation as a matrix element**: for a split of the labels into `U` and its
complement, `𝔼 ∏_i smAt = ⟪[∏_{i ∉ U} conj smAt], [∏_{i ∈ U} smAt]⟫`. -/
theorem integral_prod_smAt_eq_inner (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    (Y : Fin k → Site d) (φ : Fin k → Site d →₀ ℂ) (U : Finset (Fin k)) :
    ∫ ω, (∏ i, smAt (Y i) (φ i)) ω ∂μ =
      ⟪(∏ i ∈ Uᶜ, star (smAt (Y i) (φ i))).toLp 2 μ ℂ,
        (∏ i ∈ U, smAt (Y i) (φ i)).toLp 2 μ ℂ⟫ := by
  rw [BoundedContinuousFunction.inner_toLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [prod_apply', BoundedContinuousFunction.star_apply, map_prod, Complex.star_def,
    Complex.conj_conj]
  rw [prod_mul_prod_compl]

/-- **Moving the labels of `U` by `j b`** is the shift correlation `⟪a, τ_{jb} c⟫` of the base
configuration. -/
theorem integral_prod_smAt_shift (hd : 2 < d) (Y : Fin k → Site d) (φ : Fin k → Site d →₀ ℂ)
    (U : Finset (Fin k)) (w : Site d) :
    ∫ ω, (∏ i, smAt (Y i + if i ∈ U then w else 0) (φ i)) ω ∂(critFree d) =
      ⟪(∏ i ∈ Uᶜ, star (smAt (Y i) (φ i))).toLp 2 (critFree d) ℂ,
        stepL2 hd w ((∏ i ∈ U, smAt (Y i) (φ i)).toLp 2 (critFree d) ℂ)⟫ := by
  have h1 : ∏ i ∈ Uᶜ, star (smAt (Y i + if i ∈ U then w else 0) (φ i)) =
      ∏ i ∈ Uᶜ, star (smAt (Y i) (φ i)) :=
    prod_congr rfl fun i hi => by simp [mem_compl.1 hi]
  have h2 : ∏ i ∈ U, smAt (Y i + if i ∈ U then w else 0) (φ i) = ∏ i ∈ U, smAt (Y i + w) (φ i) :=
    prod_congr rfl fun i hi => by simp [hi]
  rw [integral_prod_smAt_eq_inner _ _ _ U, stepL2_toLp_prod_smAt, h1, h2]

/-! ### Membership in the half space of a transfer step -/

open StatMech.Ising.Scaling.TransferStep

/-- A product of smeared spins with all sites in `S` lies in `halfL2 μ S`. -/
theorem toLp_prod_smAt_mem (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ) {S : Set (Site d)}
    (hS : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ S) :
    (∏ i ∈ s, smAt (Y i) (φ i)).toLp 2 μ ℂ ∈ halfL2 μ S :=
  prod_smeared_mem_halfL2 μ s _ _ fun i hi x hx => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact hS i hi z hz

theorem dependsOn_star {S : Set (Site d)} {F : ConfigSpace (Site d) →ᵇ ℂ}
    (hF : LatticeReflection.DependsOn S (F : ConfigSpace (Site d) → ℂ)) :
    LatticeReflection.DependsOn S
      ((star F : ConfigSpace (Site d) →ᵇ ℂ) : ConfigSpace (Site d) → ℂ) :=
  fun ω ω' h => by simp only [BoundedContinuousFunction.star_apply, hF ω ω' h]

/-- The conjugated version. -/
theorem toLp_prod_star_smAt_mem (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (Y : ι → Site d) (φ : ι → Site d →₀ ℂ) {S : Set (Site d)}
    (hS : ∀ i ∈ s, ∀ z ∈ (φ i).support, Y i + z ∈ S) :
    (∏ i ∈ s, star (smAt (Y i) (φ i))).toLp 2 μ ℂ ∈ halfL2 μ S :=
  toLp_mem_halfL2 μ (dependsOn_prod s _ fun i hi => dependsOn_star (dependsOn_smeared
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact hS i hi z hz) _))

variable (R₀ : SiteReflection d)

/-- **The upper observable `ℓ` steps inside**: if every site `y` of `f` has `y - ℓβ` in the
closed half `ℓ_R(· - A) ≥ 0`, then `τ_{-ℓβ} f` is a local variable of the step. -/
theorem iterate_U'_mem (hd : 2 < d) (A β : Site d)
    {R : Lp ℂ 2 (critFree d) →ₗᵢ[ℂ] Lp ℂ 2 (critFree d)}
    (D : StepData R (halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)}))
    (hU' : ∀ x, D.U' x = stepL2 hd (-β) x) {S : Set (Site d)} {f : Lp ℂ 2 (critFree d)}
    (hf : f ∈ halfL2 (critFree d) S) (ℓ : ℕ)
    (hS : ∀ y ∈ S, 0 ≤ R₀.ℓ (y - (ℓ : ℤ) • β - A)) :
    (⇑D.U')^[ℓ] f ∈ halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)} := by
  have e : (⇑D.U') = ⇑(stepL2 hd (-β)) := funext hU'
  rw [e, iterate_stepL2, stepL2]
  refine reflL2_mem_halfL2 _ (continuous_stepMap _) _ (fun ω ω' h y hy => ?_) hf
  refine h _ ?_
  change 0 ≤ R₀.ℓ (y + (ℓ : ℤ) • -β - A)
  have := hS y hy
  rwa [smul_neg, ← sub_eq_add_neg]

/-- **The lower observable `ℓ` steps inside after reflection**: if every site `y` of `f` has
`θ(y - A) - ℓβ` in the closed half `ℓ_R ≥ 0`, then `τ_{-ℓβ} Θ_A f` is a local variable. -/
theorem iterate_U'_refl_mem (hd : 2 < d) (A β : Site d)
    (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A))
      (halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)}))
    (hU' : ∀ x, D.U' x = stepL2 hd (-β) x) {S : Set (Site d)} {f : Lp ℂ 2 (critFree d)}
    (hf : f ∈ halfL2 (critFree d) S) (ℓ : ℕ)
    (hS : ∀ y ∈ S, 0 ≤ R₀.ℓ (R₀.θ (y - A) - (ℓ : ℤ) • β)) :
    (⇑D.U')^[ℓ] (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A) f) ∈
      halfL2 (critFree d) {x | 0 ≤ R₀.ℓ (x - A)} := by
  have h1 : reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt hd A) f ∈
      halfL2 (critFree d) {p | ∃ y ∈ S, p = R₀.θ (y - A) + A} :=
    reflL2_mem_halfL2 _ (R₀.continuous_actAt A) _
      (fun ω ω' h y hy => h _ (Set.mem_ofPred.2 ⟨y, hy, rfl⟩)) hf
  refine iterate_U'_mem R₀ hd A β D hU' h1 ℓ ?_
  rintro _ ⟨y, hy, rfl⟩
  have := hS y hy
  rwa [show R₀.θ (y - A) + A - (ℓ : ℤ) • β - A = R₀.θ (y - A) - (ℓ : ℤ) • β by abel]

end StatMech.Ising.Scaling.SmearedCorrelation
