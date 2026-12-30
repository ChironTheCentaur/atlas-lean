/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLaw
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOS
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSpace

/-!
# The Moment OS Space Inside `L²` of the Limit Law

Rung L3 of the probability-law side of the 3D Ising limit (Z. Qiu, arXiv:2612.26587, Section
`sec:rp`: "Form the Hilbert space `𝓗` by quotient and completion for `(A, B) = 𝔼[(Θ Ā) B]`"). The
OS space `isingOS` of `ContinuumOS` (draft PR #1114) is built from the limit moments only. Here the
same inner products are realised by `L²` variables of the limit law `isingLaw` (`ContinuumLaw`), so
everything built on `isingOS` transports to the reflection space of the law, where truncations
`1{|X| ≤ L}` exist.

Abstract part (no Ising):
* `completionₗᵢ`: an inner-product-preserving linear map between pre-inner-product spaces extends to
  a linear isometry of the completions.
* `gramMap v`, `inner_refl_gramMap`, `isRP_gramSpan`: a family `v : ι → F` whose reflection Gram
  matrix `⟪R (v a), v b⟫` is a positive semidefinite kernel `K` makes `KernelSpace K → F` preserve
  the forms; its range is reflection positive, and `gramOSₗᵢ : KernelHilbert K →ₗᵢ Completion
  (OSVec R (gramSpan v))` is a linear isometry.

Ising part, for a test family `T` and a mirror `ρ`:
* `FamilyReflection T ρ`: an index involution `θ` with `f (θ j) = f j ∘ τ`, `A (θ j) = A j`, `τ` a
  signed permutation; `measurePreserving_lawRefl`: `x ↦ x ∘ θ` preserves the limit law (exact
  lattice invariance passed through the weak limit).
* `FamMono T ρ`: monomials `∏_i X(f (j i))` of family tests supported in `{L ≥ 0}`, `toPos` their
  `PosMono`, `monoL2` their `L²` vectors, `inner_reflL2_monoL2`:
  `⟪Θ [a], [b]⟫_{L²} = osKernel isingMoment ρ (toPos a) (toPos b)`.
* `toIsingOSₗᵢ : KernelHilbert (famKernel) →ₗᵢ KernelHilbert (osKernel …)` (the family part of
  `isingOS`) and `toLawOSₗᵢ : KernelHilbert (famKernel) →ₗᵢ Completion (OSVec (reflL2 Θ) V)` (the
  reflection space of the law): two isometries out of one space, so the closed span of the family
  monomials in `isingOS` is isometric to their span in the law's reflection space
  (`inner_toLawOS_eq_inner_toIsingOS`).

Not here: every test of `isingOS` (not only those of a countable family) as an `L²` limit, i.e. that
the family part is all of `isingOS` for a dense family (Lipschitz bound `latticeMoment_sub_le`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Finset UniformSpace
open scoped ENNReal NNReal ComplexConjugate
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.ReflectionSemigroup

/-! ## Completions of inner-product-preserving maps -/

section Completion

variable {E G : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
  [SeminormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem norm_map_of_inner {f : E →ₗ[ℂ] G}
    (hf : ∀ x y, @inner ℂ _ _ (f x) (f y) = @inner ℂ _ _ x y) (x : E) : ‖f x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hf]

theorem uniformContinuous_of_inner {f : E →ₗ[ℂ] G}
    (hf : ∀ x y, @inner ℂ _ _ (f x) (f y) = @inner ℂ _ _ x y) : UniformContinuous f :=
  (AddMonoidHomClass.lipschitz_of_bound f 1 fun x => by
    rw [norm_map_of_inner hf, one_mul]).uniformContinuous

/-- **An inner-product-preserving linear map extends to the completions**, as a linear isometry. -/
noncomputable def completionₗᵢ (f : E →ₗ[ℂ] G)
    (hf : ∀ x y, @inner ℂ _ _ (f x) (f y) = @inner ℂ _ _ x y) :
    Completion E →ₗᵢ[ℂ] Completion G where
  toFun := Completion.map f
  map_add' x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      have h1 : Continuous fun p : Completion E × Completion E => Completion.map f (p.1 + p.2) :=
        Completion.continuous_map.comp continuous_add
      have h2 : Continuous fun p : Completion E × Completion E =>
          Completion.map f p.1 + Completion.map f p.2 :=
        have hm := Completion.continuous_map (f := (f : E → G))
        by fun_prop
      exact isClosed_eq h1 h2
    | ih a b =>
      rw [← Completion.coe_add, Completion.map_coe (uniformContinuous_of_inner hf),
        Completion.map_coe (uniformContinuous_of_inner hf),
        Completion.map_coe (uniformContinuous_of_inner hf), map_add, Completion.coe_add]
  map_smul' c x := by
    induction x using Completion.induction_on with
    | hp =>
      have h1 : Continuous fun p : Completion E => Completion.map f (c • p) :=
        Completion.continuous_map.comp (continuous_const_smul c)
      have h2 : Continuous fun p : Completion E => (RingHom.id ℂ) c • Completion.map f p :=
        have hm := Completion.continuous_map (f := (f : E → G))
        by fun_prop
      exact isClosed_eq h1 h2
    | ih a =>
      rw [← Completion.coe_smul, Completion.map_coe (uniformContinuous_of_inner hf),
        Completion.map_coe (uniformContinuous_of_inner hf), map_smul, RingHom.id_apply,
        Completion.coe_smul]
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (Completion.continuous_map.norm) continuous_norm
    | ih a =>
      change ‖Completion.map f a‖ = _
      rw [Completion.map_coe (uniformContinuous_of_inner hf), Completion.norm_coe,
        Completion.norm_coe, norm_map_of_inner hf]

theorem completionₗᵢ_coe (f : E →ₗ[ℂ] G)
    (hf : ∀ x y, @inner ℂ _ _ (f x) (f y) = @inner ℂ _ _ x y) (a : E) :
    completionₗᵢ f hf a = (f a : Completion G) :=
  Completion.map_coe (uniformContinuous_of_inner hf) a

/-- **An inner-product-preserving linear map into a Hilbert space extends to the completion.** -/
noncomputable def extendₗᵢ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : E →ₗ[ℂ] H)
    (hf : ∀ x y, @inner ℂ _ _ (f x) (f y) = @inner ℂ _ _ x y) : Completion E →ₗᵢ[ℂ] H where
  toFun := Completion.extension f
  map_add' x y := by
    induction x, y using Completion.induction_on₂ with
    | hp =>
      have hm := Completion.continuous_extension (f := (f : E → H))
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← Completion.coe_add, Completion.extension_coe (uniformContinuous_of_inner hf),
        Completion.extension_coe (uniformContinuous_of_inner hf),
        Completion.extension_coe (uniformContinuous_of_inner hf), map_add]
  map_smul' c x := by
    induction x using Completion.induction_on with
    | hp =>
      have hm := Completion.continuous_extension (f := (f : E → H))
      exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      rw [← Completion.coe_smul, Completion.extension_coe (uniformContinuous_of_inner hf),
        Completion.extension_coe (uniformContinuous_of_inner hf), map_smul, RingHom.id_apply]
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp =>
      have hm := Completion.continuous_extension (f := (f : E → H))
      exact isClosed_eq hm.norm continuous_norm
    | ih a =>
      change ‖Completion.extension f a‖ = _
      rw [Completion.extension_coe (uniformContinuous_of_inner hf), Completion.norm_coe,
        norm_map_of_inner hf]

theorem extendₗᵢ_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : E →ₗ[ℂ] H)
    (hf : ∀ x y, @inner ℂ _ _ (f x) (f y) = @inner ℂ _ _ x y) (a : E) :
    extendₗᵢ f hf a = f a :=
  Completion.extension_coe (uniformContinuous_of_inner hf) a

end Completion

/-! ## Gram realisations of a kernel -/

section Gram

variable {ι : Type*} {K : ι → ι → ℝ} [Fact (IsPSDKernel K)]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The linear map `x ↦ Σ_a x_a v_a` of finitely supported combinations. -/
noncomputable def gramMap (v : ι → F) : KernelSpace K →ₗ[ℂ] F :=
  Finsupp.linearCombination ℂ v

/-- The reflection form of `Σ x_a v_a` and `Σ y_b v_b` is the kernel form of `x, y`. -/
theorem inner_refl_gramMap (R : F →ₗᵢ[ℂ] F) (v : ι → F)
    (hv : ∀ a b, @inner ℂ _ _ (R (v a)) (v b) = (K a b : ℂ)) (x y : KernelSpace K) :
    @inner ℂ _ _ (R (gramMap (K := K) v x)) (gramMap (K := K) v y) = @inner ℂ _ _ x y := by
  rw [KernelSpace.inner_def]
  change @inner ℂ _ _ (R (Finsupp.linearCombination ℂ v x.coeff))
    (Finsupp.linearCombination ℂ v y.coeff) = _
  simp only [Finsupp.linearCombination_apply, KernelSpace.form, Finsupp.sum, map_sum,
    LinearIsometry.map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hv]
  simp only [mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-- The plain Gram form: `⟪Σ x_a v_a, Σ y_b v_b⟫` is the kernel form when `⟪v a, v b⟫ = K a b`. -/
theorem inner_gramMap (v : ι → F) (hv : ∀ a b, @inner ℂ _ _ (v a) (v b) = (K a b : ℂ))
    (x y : KernelSpace K) :
    @inner ℂ _ _ (gramMap (K := K) v x) (gramMap (K := K) v y) = @inner ℂ _ _ x y := by
  simpa using inner_refl_gramMap (LinearIsometry.id) v (by simpa using hv) x y

/-- The span of a Gram realisation. -/
noncomputable def gramSpan (v : ι → F) : Submodule ℂ F := LinearMap.range (gramMap (K := K) v)

/-- **The span of a Gram realisation of a positive semidefinite kernel is reflection positive.** -/
theorem isRP_gramSpan (R : F →ₗᵢ[ℂ] F) (v : ι → F)
    (hv : ∀ a b, @inner ℂ _ _ (R (v a)) (v b) = (K a b : ℂ)) : IsRP R (gramSpan (K := K) v) := by
  rintro _ ⟨x, rfl⟩
  rw [inner_refl_gramMap R v hv]
  exact inner_self_nonneg (𝕜 := ℂ)

section OS

variable (R : F →ₗᵢ[ℂ] F) (v : ι → F)

theorem fact_gramSpan (hR : ∀ x, R (R x) = x)
    (hv : ∀ a b, @inner ℂ _ _ (R (v a)) (v b) = (K a b : ℂ)) :
    Fact ((∀ x, R (R x) = x) ∧ IsRP R (gramSpan (K := K) v)) :=
  ⟨⟨hR, isRP_gramSpan R v hv⟩⟩

/-- The Gram map into the reflection space of its span. -/
noncomputable def gramOS : KernelSpace K →ₗ[ℂ] OSVec R (gramSpan (K := K) v) where
  toFun x := OSVec.mk (gramMap (K := K) v x) ⟨x, rfl⟩
  map_add' x y := OSVec.ext' (map_add (gramMap (K := K) v) x y)
  map_smul' c x := OSVec.ext' (map_smul (gramMap (K := K) v) c x)

variable (hR : ∀ x, R (R x) = x) (hv : ∀ a b, @inner ℂ _ _ (R (v a)) (v b) = (K a b : ℂ))

theorem inner_gramOS (x y : KernelSpace K) :
    letI := fact_gramSpan R v hR hv
    @inner ℂ _ _ (gramOS R v x) (gramOS R v y) = @inner ℂ _ _ x y := by
  let := fact_gramSpan R v hR hv
  rw [OSVec.inner_def]
  exact inner_refl_gramMap R v hv x y

/-- **The kernel Hilbert space embeds isometrically into the reflection space of a Gram
realisation.** -/
noncomputable def gramOSₗᵢ :
    letI := fact_gramSpan R v hR hv
    KernelHilbert K →ₗᵢ[ℂ] Completion (OSVec R (gramSpan (K := K) v)) :=
  letI := fact_gramSpan R v hR hv
  completionₗᵢ (gramOS R v) (inner_gramOS R v hR hv)

theorem gramOSₗᵢ_hvec (a : ι) :
    letI := fact_gramSpan R v hR hv
    gramOSₗᵢ R v hR hv (hvec a) = ((gramOS R v (KernelSpace.kvec a) :
      OSVec R (gramSpan (K := K) v)) : Completion _) := by
  let := fact_gramSpan R v hR hv
  rw [gramOSₗᵢ, hvec, completionₗᵢ_coe]

omit [Fact (IsPSDKernel K)] in
theorem gramMap_kvec (a : ι) : gramMap (K := K) v (KernelSpace.kvec a) = v a := by
  change Finsupp.linearCombination ℂ v (Finsupp.single a 1) = v a
  simp

end OS

end Gram

/-! ## The reflection of the limit law -/

variable {d : ℕ} {Rs : SiteReflection d}

/-- **A mirror reflection of a test family**: an index involution `θ` with `f (θ j) = f j ∘ τ` and
`A (θ j) = A j`, where the real reflection `τ` is a signed permutation of coordinates. -/
structure FamilyReflection (T : TestFamily d) (ρ : RealReflection Rs) where
  /-- The index involution. -/
  θ : ℕ → ℕ
  invol : ∀ j, θ (θ j) = j
  A_eq : ∀ j, T.A (θ j) = T.A j
  f_eq : ∀ j, T.f (θ j) = T.f j ∘ ρ.τ
  /-- The coordinate permutation of `τ`. -/
  σ : Equiv.Perm (Fin d)
  /-- The coordinate signs of `τ`. -/
  s : Fin d → ℤˣ
  tau_eq : ρ.τ = signedPermR σ s

/-- The reflection `x ↦ x ∘ θ` of the field configurations. -/
def lawRefl (θ : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun j => x (θ j)

theorem continuous_lawRefl (θ : ℕ → ℕ) : Continuous (lawRefl θ) :=
  continuous_pi fun j => continuous_apply (θ j)

theorem lawRefl_lawRefl {θ : ℕ → ℕ} (hθ : ∀ j, θ (θ j) = j) (x : ℕ → ℝ) :
    lawRefl θ (lawRefl θ x) = x := by
  funext j; simp [lawRefl, hθ]

variable {T : TestFamily d} {ρ : RealReflection Rs}

/-- The reflection preserves every lattice law (exact lattice invariance). -/
theorem latticeLaw_map_lawRefl (F : FamilyReflection T ρ) (n : ℕ) :
    (latticeLaw T n).map (lawRefl F.θ) = latticeLaw T n := by
  apply Subtype.ext
  change ((critFree d).map (latticeVec T n)).map (lawRefl F.θ) = (critFree d).map (latticeVec T n)
  rw [Measure.map_map (continuous_lawRefl F.θ).measurable (measurable_latticeVec T n)]
  have hmp := mpSite_signedPerm (d := d) F.σ F.s
  have key : (lawRefl F.θ ∘ latticeVec T n) ∘ pull (signedPerm F.σ F.s) = latticeVec T n := by
    funext ω j
    simp only [Function.comp_apply, lawRefl, latticeVec, F.A_eq, F.f_eq, F.tau_eq]
    exact latticeField_signedPerm _ _ _ _ _ _
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map ((continuous_lawRefl F.θ).comp (continuous_latticeVec T n)).measurable
    hmp.measurable, key]

/-- **The mirror reflection preserves the limit law.** -/
theorem measurePreserving_lawRefl [MomentScales d] (hd : 2 < d) (F : FamilyReflection T ρ) :
    MeasurePreserving (lawRefl F.θ) (isingLaw T hd : Measure (ℕ → ℝ))
      (isingLaw T hd : Measure (ℕ → ℝ)) :=
  measurePreserving_of_latticeLaw T hd (continuous_lawRefl F.θ)
    fun n _ => latticeLaw_map_lawRefl F n

/-- The reflection `A ↦ A ∘ Θ` of `L²` of the limit law. -/
noncomputable def lawReflL2 [MomentScales d] (hd : 2 < d) (F : FamilyReflection T ρ) :
    Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd F)

theorem lawReflL2_lawReflL2 [MomentScales d] (hd : 2 < d) (F : FamilyReflection T ρ) (x) :
    lawReflL2 hd F (lawReflL2 hd F x) = x :=
  reflL2_reflL2 _ _ (lawRefl_lawRefl F.invol) x

/-! ## Family monomials and their `L²` vectors -/

variable (T ρ) in
/-- A monomial `∏_{i<k} X(f (j i))` of family tests supported in the closed positive half. -/
structure FamMono where
  /-- Number of factors. -/
  k : ℕ
  /-- The family indices of the factors. -/
  j : Fin k → ℕ
  supp : ∀ i z, T.f (j i) z ≠ 0 → 0 ≤ ρ.L z

/-- The `PosMono` of `isingOS` of a family monomial. -/
def FamMono.toPos (a : FamMono T ρ) : PosMono ρ where
  k := a.k
  A i := T.A (a.j i)
  f i := T.f (a.j i)
  one_le _ := T.one_le _
  cont _ := T.cont _
  supp := a.supp

variable (T ρ) in
/-- The reflection kernel `M(Θ a · b)` on family monomials. -/
noncomputable def famKernel [MomentScales d] (hd : 2 < d) (a b : FamMono T ρ) : ℝ :=
  osKernel (isingMoment hd) ρ a.toPos b.toPos

theorem isPSDKernel_famKernel [MomentScales d]
    (hd : 2 < d) (h : IsPSDKernel (osKernel (isingMoment hd) ρ)) :
    IsPSDKernel (famKernel T ρ hd) :=
  ⟨fun _ _ => h.1 _ _, fun m g c => h.2 m (fun l => (g l).toPos) c⟩

instance [MomentScales d] [hd : Fact (2 < d)] (c : ChartMirror d) :
    Fact (IsPSDKernel (famKernel T c.real hd.out)) :=
  ⟨isPSDKernel_famKernel hd.out (isPSDKernel_isingKernel hd.out c)⟩

/-- The complex monomial `∏_i x (j i)` on field configurations. -/
noncomputable def monoFun {k : ℕ} (j : Fin k → ℕ) (x : ℕ → ℝ) : ℂ := ((∏ i, x (j i) : ℝ) : ℂ)

theorem continuous_monoFun {k : ℕ} (j : Fin k → ℕ) : Continuous (monoFun j) :=
  Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => continuous_apply (j i))

theorem memLp_monoFun [MomentScales d] (hd : 2 < d) {k : ℕ} (j : Fin k → ℕ) :
    MemLp (monoFun j) 2 (isingLaw T hd : Measure (ℕ → ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_monoFun j).aestronglyMeasurable]
  refine (integrable_prod_eval T hd (Fin.append j j)).congr (Eventually.of_forall fun x => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, monoFun, Complex.norm_real,
    Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- The `L²` vector of a family monomial. -/
noncomputable def monoL2 [MomentScales d] (hd : 2 < d) (a : FamMono T ρ) :
    Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)) :=
  (memLp_monoFun hd a.j).toLp _

lemma append_comp {α β : Type*} {m n : ℕ} (g : α → β) (x : Fin m → α) (y : Fin n → α) :
    (fun i => g (Fin.append x y i)) = Fin.append (fun i => g (x i)) (fun i => g (y i)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **The reflection Gram matrix of the family monomials is the moment OS kernel**:
`⟪Θ [a], [b]⟫_{L²(law)} = M(Θ a · b)`. -/
theorem inner_reflL2_monoL2 [MomentScales d]
    (hd : 2 < d) (F : FamilyReflection T ρ) (a b : FamMono T ρ) :
    @inner ℂ _ _ (lawReflL2 hd F (monoL2 hd a)) (monoL2 hd b) = (famKernel T ρ hd a b : ℂ) := by
  set μ : Measure (ℕ → ℝ) := (isingLaw T hd : Measure (ℕ → ℝ))
  have hmp := measurePreserving_lawRefl hd F
  rw [lawReflL2, inner_reflL2]
  have h1 : (reflL2 (lawRefl F.θ) hmp (monoL2 hd a) : (ℕ → ℝ) → ℂ) =ᵐ[μ]
      monoFun a.j ∘ lawRefl F.θ :=
    (Lp.coeFn_compMeasurePreserving _ hmp).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp _))
  have h2 : (monoL2 hd b : (ℕ → ℝ) → ℂ) =ᵐ[μ] monoFun b.j := MemLp.coeFn_toLp _
  have h3 : (fun ω => conj ((reflL2 (lawRefl F.θ) hmp (monoL2 hd a) : (ℕ → ℝ) → ℂ) ω) *
      (monoL2 hd b : (ℕ → ℝ) → ℂ) ω) =ᵐ[μ]
      fun ω => (((∏ i, ω (F.θ (a.j i))) * ∏ i, ω (b.j i) : ℝ) : ℂ) := by
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, hω2]
    simp [monoFun, lawRefl, Complex.conj_ofReal]
  rw [integral_congr_ae h3, integral_complex_ofReal]
  congr 1
  have := integral_prod_eval T hd (Fin.append (fun i => F.θ (a.j i)) b.j)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] at this
  rw [this, famKernel, osKernel, append_comp T.A, append_comp T.f]
  simp only [F.A_eq, F.f_eq]
  rfl

/-! ## The two isometries out of the family OS space -/

section Assembly

variable [hd : Fact (2 < d)] {c : ChartMirror d} (F : FamilyReflection T c.real)

/-- The `L²` vectors of the family monomials (the Gram realisation in `L²` of the law). -/
noncomputable abbrev lawVec [MomentScales d]
    : FamMono T c.real → Lp ℂ 2 (isingLaw T hd.out : Measure (ℕ → ℝ)) :=
  monoL2 hd.out

/-- The span `V` of the family monomials in `L²` of the law. -/
noncomputable abbrev lawSpan [MomentScales d]
    : Submodule ℂ (Lp ℂ 2 (isingLaw T hd.out : Measure (ℕ → ℝ))) :=
  gramSpan (K := famKernel T c.real hd.out) (lawVec (T := T) (c := c))

theorem lawVec_gram [MomentScales d] (a b : FamMono T c.real) :
    @inner ℂ _ _ (lawReflL2 hd.out F (lawVec a)) (lawVec b) =
      (famKernel T c.real hd.out a b : ℂ) :=
  inner_reflL2_monoL2 hd.out F a b

instance factLawSpan [MomentScales d] : Fact ((∀ x, lawReflL2 hd.out F (lawReflL2 hd.out F x) = x) ∧
    IsRP (lawReflL2 hd.out F) (lawSpan (T := T) (c := c))) :=
  fact_gramSpan _ _ (lawReflL2_lawReflL2 hd.out F) (lawVec_gram F)

/-- **The family OS space inside the reflection space of the limit law**: a linear isometry
`[a] ↦ [∏ X(f (j i))]` into the completion of `OSVec (L² reflection) (span of the monomials)`. -/
noncomputable def toLawOSₗᵢ [MomentScales d] :
    KernelHilbert (famKernel T c.real hd.out) →ₗᵢ[ℂ]
      Completion (OSVec (lawReflL2 hd.out F) (lawSpan (T := T) (c := c))) :=
  gramOSₗᵢ _ _ (lawReflL2_lawReflL2 hd.out F) (lawVec_gram F)

theorem toLawOSₗᵢ_hvec [MomentScales d] (a : FamMono T c.real) :
    toLawOSₗᵢ F (hvec a) =
      ((OSVec.mk (monoL2 hd.out a) ⟨KernelSpace.kvec a, gramMap_kvec _ a⟩ :
        OSVec (lawReflL2 hd.out F) (lawSpan (T := T) (c := c))) : Completion _) := by
  rw [toLawOSₗᵢ, gramOSₗᵢ_hvec]
  congr 1
  exact OSVec.ext' (gramMap_kvec _ a)

theorem inner_hvec_toPos [MomentScales d] (a b : FamMono T c.real) :
    @inner ℂ _ _ (isingVec c a.toPos) (isingVec c b.toPos) = (famKernel T c.real hd.out a b : ℂ) :=
  inner_isingVec c a.toPos b.toPos

variable (T c) in
/-- **The family OS space inside the moment OS space `isingOS` of #1114**: `[a] ↦ isingVec a`. -/
noncomputable def toIsingOSₗᵢ [MomentScales d]
    : KernelHilbert (famKernel T c.real hd.out) →ₗᵢ[ℂ] isingOS d c :=
  extendₗᵢ (gramMap (K := famKernel T c.real hd.out) fun a => isingVec c a.toPos)
    (inner_gramMap _ inner_hvec_toPos)

theorem toIsingOSₗᵢ_hvec [MomentScales d] (a : FamMono T c.real) :
    toIsingOSₗᵢ T c (hvec a) = isingVec c a.toPos := by
  rw [toIsingOSₗᵢ, hvec, extendₗᵢ_coe, gramMap_kvec]

/-- **The moment OS space and the law's reflection space agree on the family part**: for all
vectors `x, y` of the family OS space, the reflection form of their images in `L²` of the law
equals the `isingOS` inner product of their images in #1114's space. -/
theorem inner_toLawOS_eq_inner_toIsingOS [MomentScales d]
    (x y : KernelHilbert (famKernel T c.real hd.out)) :
    @inner ℂ _ _ (toLawOSₗᵢ F x) (toLawOSₗᵢ F y) =
      @inner ℂ _ _ (toIsingOSₗᵢ T c x) (toIsingOSₗᵢ T c y) := by
  rw [LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]

/-- On monomials: `⟪[Θ ∏ X(f_a)], [∏ X(f_b)]⟫_{law} = ⟪isingVec a, isingVec b⟫_{#1114}`. -/
theorem inner_lawOS_monomial [MomentScales d] (a b : FamMono T c.real) :
    @inner ℂ _ _ (toLawOSₗᵢ F (hvec a)) (toLawOSₗᵢ F (hvec b)) =
      @inner ℂ _ _ (isingVec c a.toPos) (isingVec c b.toPos) := by
  rw [inner_toLawOS_eq_inner_toIsingOS, toIsingOSₗᵢ_hvec, toIsingOSₗᵢ_hvec]

end Assembly

end StatMech.Ising.Scaling.Law
