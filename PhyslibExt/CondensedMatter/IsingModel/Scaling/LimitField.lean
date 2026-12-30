/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactLaw
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# The Limit Field of the Critical Ising Model on All Compactly Supported Tests

`isingLaw` is the limit law of the smeared fields of a fixed countable family of tests. Here the
limit is one random field `X`, indexed by every continuous compactly supported `f : ℝ^d → ℝ`: a
probability measure `μ` on `Test d → ℝ`, with `X f` the coordinate `f`.

* `smeared n f = (∑_x f(x/n) σ_x) / √(n^d χ_n)`, the sum over all of `ℤ^d`;
* `IsFieldLimit φ μ`: along the scales `φ n`, the joint law of any finite number of smeared fields
  `Φ(f₁), …, Φ(f_k)` converges weakly to the joint law of `X f₁, …, X f_k` under `μ`;
* `IsFieldLimit.unique`: along given scales there is at most one limit field;
* `exists_isFieldLimit`: **inside every sequence of scales there are scales with a limit field**
  (Prokhorov for finitely many tests, the moments to get one sequence of scales for all tests, and
  the Kolmogorov extension theorem).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Contact

variable {d : ℕ}

/-- The tests: continuous functions `ℝ^d → ℝ` with compact support. -/
abbrev Test (d : ℕ) : Type := C_c(Fin d → ℝ, ℝ)

/-- The smeared rescaled spin field at scale `n`, `(∑_x f(x/n) σ_x) / √(n^d χ_n)`. -/
noncomputable def smeared (n : ℕ) (f : Test d) (ω : ConfigSpace (Site d)) : ℝ :=
  (∑' x : Site d, f (scalePt n x) * spin ω x) / fieldNorm d n

/-- **`μ` is the limit field along the scales `φ`**: all finite-dimensional laws converge. -/
def IsFieldLimit (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Test d → ℝ)) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Test d) (G : (Fin k → ℝ) →ᵇ ℝ),
    Tendsto (fun n => ∫ ω, G (fun i => smeared (φ n) (f i) ω) ∂(critFree d)) atTop
      (𝓝 (∫ X, G (fun i => X (f i)) ∂(μ : Measure (Test d → ℝ))))

/-! ## The smeared field and the lattice field -/

lemma exists_box (f : Test d) : ∃ A : ℕ, 1 ≤ A ∧ SupportedIn (A : ℝ) f := by
  obtain ⟨A, h1, h⟩ := exists_supportedIn (ι := Unit) (f := fun _ => ⇑f) fun _ =>
    f.hasCompactSupport
  exact ⟨A, h1, h ()⟩

/-- A box radius of a test. -/
noncomputable def tbox (f : Test d) : ℕ := (exists_box f).choose

lemma one_le_tbox (f : Test d) : 1 ≤ tbox f := (exists_box f).choose_spec.1

lemma supportedIn_tbox (f : Test d) : SupportedIn (tbox f : ℝ) f := (exists_box f).choose_spec.2

lemma exists_bound (f : Test d) : ∃ M, ∀ y, |f y| ≤ M :=
  f.continuous.bounded_above_of_compact_support f.hasCompactSupport

lemma smeared_eq {n A : ℕ} (hn : 1 ≤ n) {f : Test d} (hs : SupportedIn (A : ℝ) f)
    (ω : ConfigSpace (Site d)) : smeared n f ω = latticeField d A n f ω := by
  unfold smeared latticeField rescaledSum latticeWeighted testWeights
  congr 1
  refine tsum_eq_sum fun x hx => ?_
  by_contra h
  exact hx (mem_box_of_ne_zero hn (hs _ (left_ne_zero_of_mul h)))

lemma smeared_eq' {n : ℕ} (hn : 1 ≤ n) (f : Test d) (ω : ConfigSpace (Site d)) :
    smeared n f ω = latticeField d (tbox f) n f ω := smeared_eq hn (supportedIn_tbox f) ω

lemma continuous_smeared {n : ℕ} (hn : 1 ≤ n) (f : Test d) : Continuous (smeared n f) := by
  rw [show smeared n f = latticeField d (tbox f) n f from funext (smeared_eq' hn f)]
  exact continuous_latticeField _ _ _

/-- The characteristic functional of the lattice field, `⟨e^{i Φ_n(f)}⟩`. -/
noncomputable def latChar (n : ℕ) (f : Test d) : ℂ :=
  ∫ ω, Complex.exp (smeared n f ω * Complex.I) ∂(critFree d)

lemma latChar_eq {n A : ℕ} (hn : 1 ≤ n) {f : Test d} (hs : SupportedIn (A : ℝ) f) :
    latChar n f = charFn d A n f := by simp only [latChar, charFn, smeared_eq hn hs]

lemma smeared_smul_add {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (g h : Test d) (ω : ConfigSpace (Site d)) :
    smeared n (a • g + h) ω = a * smeared n g ω + smeared n h ω := by
  have hg : SupportedIn ((tbox g + tbox h : ℕ) : ℝ) g :=
    (supportedIn_tbox g).mono (by push_cast; linarith [(tbox h).cast_nonneg (α := ℝ)])
  have hh : SupportedIn ((tbox g + tbox h : ℕ) : ℝ) h :=
    (supportedIn_tbox h).mono (by push_cast; linarith [(tbox g).cast_nonneg (α := ℝ)])
  have hgh : SupportedIn ((tbox g + tbox h : ℕ) : ℝ) (a • g + h : Test d) := fun y hy => by
    by_cases h0 : g y = 0
    · refine hh y fun h1 => hy ?_
      simp [h0, h1]
    · exact hg y h0
  rw [smeared_eq hn hg, smeared_eq hn hh, smeared_eq hn hgh,
    show ((a • g + h : Test d) : (Fin d → ℝ) → ℝ) = a • ⇑g + ⇑h from rfl, latticeField_add,
    latticeField_smul]

lemma smeared_sum {n : ℕ} (hn : 1 ≤ n) {κ : Type*} (I : Finset κ) (c : κ → ℝ) (f : κ → Test d)
    (ω : ConfigSpace (Site d)) :
    smeared n (∑ j ∈ I, c j • f j) ω = ∑ j ∈ I, c j * smeared n (f j) ω := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [smeared]
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, smeared_smul_add hn, ih]

/-! ## Complex test functions of the limit -/

lemma IsFieldLimit.tendsto_complex {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}
    (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {k : ℕ} (f : Fin k → Test d)
    (G : (Fin k → ℝ) →ᵇ ℂ) :
    Tendsto (fun n => ∫ ω, G (fun i => smeared (φ n) (f i) ω) ∂(critFree d)) atTop
      (𝓝 (∫ X, G (fun i => X (f i)) ∂(μ : Measure (Test d → ℝ)))) := by
  let Gr : (Fin k → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => (G v).re) (Complex.continuous_re.comp G.continuous) ‖G‖
    fun v => (Complex.abs_re_le_norm _).trans (G.norm_coe_le_norm v)
  let Gi : (Fin k → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => (G v).im) (Complex.continuous_im.comp G.continuous) ‖G‖
    fun v => (Complex.abs_im_le_norm _).trans (G.norm_coe_le_norm v)
  have e : ∀ {Ω : Type _} [MeasurableSpace Ω] (ν : Measure Ω) (g : Ω → ℂ), Integrable g ν →
      ∫ x, g x ∂ν = ((∫ x, (g x).re ∂ν : ℝ) : ℂ) + ((∫ x, (g x).im ∂ν : ℝ) : ℂ) * Complex.I :=
    fun ν g hg => (integral_re_add_im hg).symm
  have hi1 : ∀ᶠ n in atTop, Integrable (fun ω => G fun i => smeared (φ n) (f i) ω) (critFree d) :=
    (hφ.eventually_ge_atTop 1).mono fun n hn => integrable_cont
      (G.continuous.comp (continuous_pi fun i => continuous_smeared hn (f i)))
  have hi2 : Integrable (fun X : Test d → ℝ => G fun i => X (f i))
      (μ : Measure (Test d → ℝ)) :=
    Integrable.of_bound (G.continuous.measurable.comp (Measurable.of_eval fun i =>
      measurable_pi_apply (f i))).aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun X => G.norm_coe_le_norm _)
  rw [e _ _ hi2]
  refine ((Complex.continuous_ofReal.tendsto _).comp (h k f Gr) |>.add
    (((Complex.continuous_ofReal.tendsto _).comp (h k f Gi)).mul_const Complex.I)).congr' ?_
  filter_upwards [hi1] with n hn
  exact (e _ _ hn).symm

/-- The function `v ↦ exp(i ∑_j c_j v_j)`. -/
noncomputable def expSum {k : ℕ} (c : Fin k → ℝ) : (Fin k → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => Complex.exp (((∑ j, c j * v j : ℝ) : ℂ) * Complex.I))
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).mul
        continuous_const)) 1 fun _ => (Complex.norm_exp_ofReal_mul_I _).le

lemma expSum_apply {k : ℕ} (c v : Fin k → ℝ) :
    expSum c v = Complex.exp (((∑ j, c j * v j : ℝ) : ℂ) * Complex.I) := rfl

/-- The lattice characteristic functional of a linear combination converges to the joint
characteristic function of the limit field. -/
lemma IsFieldLimit.tendsto_latChar {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test d → ℝ)}
    (h : IsFieldLimit φ μ) (hφ : Tendsto φ atTop atTop) {k : ℕ} (f : Fin k → Test d)
    (c : Fin k → ℝ) :
    Tendsto (fun n => latChar (φ n) (∑ j, c j • f j)) atTop
      (𝓝 (∫ X, expSum c (fun i => X (f i)) ∂(μ : Measure (Test d → ℝ)))) := by
  refine (h.tendsto_complex hφ f (expSum c)).congr' ?_
  filter_upwards [hφ.eventually_ge_atTop 1] with n hn
  simp only [expSum_apply, latChar, smeared_sum hn]

/-! ## Joint characteristic functions determine the field -/

/-- Probability measures on `Π_{i ∈ κ} ℝ` with equal joint characteristic functions of finitely many
coordinates are equal. -/
theorem eq_of_expSum {κ : Type*} {μ ν : ProbabilityMeasure (κ → ℝ)}
    (h : ∀ (k : ℕ) (f : Fin k → κ) (c : Fin k → ℝ),
      ∫ X, expSum c (fun i => X (f i)) ∂(μ : Measure (κ → ℝ)) =
        ∫ X, expSum c (fun i => X (f i)) ∂(ν : Measure (κ → ℝ))) : μ = ν := by
  classical
  refine Subtype.ext ?_
  let P : (I : Finset κ) → Measure (∀ _ : I, ℝ) := fun I =>
    (ν : Measure (κ → ℝ)).map (I.restrict (π := fun _ : κ => ℝ))
  have hmeas : ∀ I : Finset κ, Measurable (I.restrict (π := fun _ : κ => ℝ)) := fun I =>
    Finset.measurable_restrict I
  have hfin : ∀ (ρ : ProbabilityMeasure (κ → ℝ)) (I : Finset κ), IsFiniteMeasure
      ((ρ : Measure (κ → ℝ)).map (I.restrict (π := fun _ : κ => ℝ))) := fun ρ I =>
    Measure.isFiniteMeasure_map _ _
  have hP : ∀ I, IsFiniteMeasure (P I) := hfin ν
  refine IsProjectiveLimit.unique (P := P) (fun I => ?_) fun I => rfl
  have := hfin μ I
  have := hP I
  change (μ : Measure (κ → ℝ)).map (I.restrict (π := fun _ : κ => ℝ)) = P I
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have key : ∀ ρ : ProbabilityMeasure (κ → ℝ),
      charFunDual ((ρ : Measure (κ → ℝ)).map (I.restrict (π := fun _ : κ => ℝ))) L =
        ∫ X, expSum (fun j => L (Pi.single (I.equivFin.symm j) 1))
          (fun j => X (I.equivFin.symm j)) ∂(ρ : Measure (κ → ℝ)) := fun ρ => by
    have hcL : Continuous fun v : I → ℝ => Complex.exp (L v * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
        continuous_const)
    rw [charFunDual_apply, integral_map (hmeas I).aemeasurable hcL.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [expSum_apply]
    congr 3
    conv_lhs => rw [← Finset.univ_sum_single (I.restrict (π := fun _ : κ => ℝ) X), map_sum]
    rw [← Equiv.sum_comp I.equivFin.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single (I.equivFin.symm j) (I.restrict (π := fun _ : κ => ℝ) X
        (I.equivFin.symm j)) : I → ℝ) =
        X (I.equivFin.symm j) • Pi.single (I.equivFin.symm j) 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]; rfl
    rw [this, map_smul, smul_eq_mul, mul_comm]
  exact (key μ).trans ((h _ _ _).trans (key ν).symm)

/-- **Along given scales there is at most one limit field.** -/
theorem IsFieldLimit.unique {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ ν : ProbabilityMeasure (Test d → ℝ)} (hμ : IsFieldLimit φ μ) (hν : IsFieldLimit φ ν) :
    μ = ν :=
  eq_of_expSum fun _ f c =>
    tendsto_nhds_unique (hμ.tendsto_latChar hφ f c) (hν.tendsto_latChar hφ f c)

/-! ## Existence -/

/-- A sequence of tests as a test family. -/
noncomputable def fam (g : ℕ → Test d) : TestFamily d where
  A j := tbox (g j)
  f j := g j
  one_le _ := one_le_tbox _
  cont j := (g j).continuous
  bdd _ := exists_bound _

/-- Along moment scales the joint law of every sequence of tests converges. -/
theorem exists_tendsto_fam [MomentScales d] (hd : 2 < d) (g : ℕ → Test d) :
    ∃ μ, Tendsto (fun n => latticeLaw (fam g) (isingSubseq hd n)) atTop (𝓝 μ) := by
  have hs : ∀ j, SupportedIn ((fam g).A j : ℝ) ((fam g).f j) := fun j => supportedIn_tbox (g j)
  obtain ⟨μ, θ, hθ, hμ⟩ := exists_subseq_latticeLaw hd (fam g) (tendsto_isingSubseq hd)
  refine ⟨μ, tendsto_of_subseq_tendsto fun ψ hψ => ?_⟩
  obtain ⟨μ', θ', hθ', hμ'⟩ := exists_subseq_latticeLaw hd (fam g)
    ((tendsto_isingSubseq hd).comp hψ)
  refine ⟨θ', ?_⟩
  have h1 := hθ.tendsto_atTop
  have h2 := hψ.comp hθ'.tendsto_atTop
  have e : μ' = μ := limit_law_eq hs hs ((tendsto_isingSubseq hd).comp h1)
    ((tendsto_isingSubseq hd).comp h2) hμ hμ' fun I c => by
      have hc := continuous_combo (fam g) I c
      obtain ⟨M, hM⟩ := exists_abs_le hc (supportedIn_combo hs I c)
      refine tendsto_charFn_sub hd hM hM ((tendsto_isingSubseq hd).comp h1)
        ((tendsto_isingSubseq hd).comp h2) fun k => ?_
      have t := tendsto_isingMoment hd (k := k) (A := fun _ => comboBox (fam g) I)
        (fun _ => hc) fun _ => Nat.le_add_left _ _
      have := (t.comp h2).sub (t.comp h1)
      rwa [sub_self] at this
  exact e ▸ hμ'

/-- The joint law at scale `n` of the smeared fields of the tests in `I`. -/
noncomputable def finLaw (I : Finset (Test d)) (n : ℕ) : ProbabilityMeasure (I → ℝ) :=
  (freeState d (Ising.betaC d) 0).map fun ω i => latticeField d (tbox i.1) n i.1 ω

lemma continuous_finVec (I : Finset (Test d)) (n : ℕ) :
    Continuous fun (ω : ConfigSpace (Site d)) (i : I) => latticeField d (tbox i.1) n i.1 ω :=
  continuous_pi fun _ => continuous_latticeField _ _ _

theorem exists_tendsto_finLaw [MomentScales d] (hd : 2 < d) (I : Finset (Test d)) :
    ∃ μ, Tendsto (fun n => finLaw I (isingSubseq hd n)) atTop (𝓝 μ) := by
  classical
  let g : ℕ → Test d := fun m => if h : m < I.card then (I.equivFin.symm ⟨m, h⟩).1 else 0
  have hg : ∀ i : I, g (I.equivFin i) = i := fun i => by simp [g]
  obtain ⟨μ, hμ⟩ := exists_tendsto_fam hd g
  let π : (ℕ → ℝ) → I → ℝ := fun x i => x (I.equivFin i)
  have hπ : Continuous π := continuous_pi fun i => continuous_apply _
  refine ⟨μ.map π, (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hπ).congr
    fun n => Subtype.ext ?_⟩
  change ((critFree d).map (latticeVec (fam g) _)).map π = (critFree d).map _
  rw [Measure.map_map hπ.measurable (measurable_latticeVec _ _)]
  congr 1
  funext ω i
  simp only [Function.comp_apply, π, latticeVec, fam, hg]

/-- **Existence of the limit field.** Along moment scales there is a limit field, that is, a
probability measure on `Test d → ℝ` to which all finite-dimensional laws converge. -/
theorem exists_isFieldLimit_momentScales [MomentScales d] (hd : 2 < d) :
    ∃ μ : ProbabilityMeasure (Test d → ℝ), IsFieldLimit (isingSubseq hd) μ := by
  classical
  choose P hP using exists_tendsto_finLaw (d := d) hd
  have hproj : IsProjectiveMeasureFamily (α := fun _ : Test d => ℝ)
      fun I => (P I : Measure (I → ℝ)) := by
    intro I J hJI
    have hc : Continuous (Finset.restrict₂ (π := fun _ : Test d => ℝ) hJI) :=
      continuous_pi fun i => continuous_apply _
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hP I) hc
    have h2 : (P I).map (Finset.restrict₂ (π := fun _ : Test d => ℝ) hJI) = P J := by
      refine tendsto_nhds_unique (h1.congr fun n => Subtype.ext ?_) (hP J)
      change ((critFree d).map _).map _ = (critFree d).map _
      rw [Measure.map_map hc.measurable (continuous_finVec I _).measurable]
      rfl
    exact (congrArg (fun ν : ProbabilityMeasure (J → ℝ) => (ν : Measure (J → ℝ))) h2).symm
  have hlim := isProjectiveLimit_projectiveLimit hproj
  refine ⟨⟨projectiveLimit _ hproj, inferInstance⟩, fun k f G => ?_⟩
  let I : Finset (Test d) := Finset.univ.image f
  let r : (I → ℝ) → Fin k → ℝ := fun v i => v ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hr : Continuous r := continuous_pi fun i => continuous_apply _
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hP I))
    (G.compContinuous ⟨r, hr⟩)
  have e : ∫ X, G (fun i => X (f i)) ∂(projectiveLimit _ hproj) =
      ∫ v, G.compContinuous ⟨r, hr⟩ v ∂(P I : Measure (I → ℝ)) := by
    have hI : (projectiveLimit _ hproj).map I.restrict = (P I : Measure (I → ℝ)) := hlim I
    rw [← hI, integral_map (Finset.measurable_restrict I).aemeasurable
      (G.compContinuous ⟨r, hr⟩).continuous.aestronglyMeasurable]
    rfl
  change Tendsto _ _ (𝓝 (∫ X, G (fun i => X (f i)) ∂(projectiveLimit _ hproj)))
  rw [e]
  refine h.congr' ?_
  filter_upwards [(tendsto_isingSubseq hd).eventually_ge_atTop 1] with n hn
  change ∫ v, _ ∂((critFree d).map _) = _
  rw [integral_map (continuous_finVec I _).measurable.aemeasurable
    (G.compContinuous ⟨r, hr⟩).continuous.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change G _ = G _
  exact congrArg G (funext fun i => (smeared_eq' hn (f i) ω).symm)

/-- **Inside every sequence of scales there are scales with a limit field.** -/
theorem exists_isFieldLimit (hd : 2 < d) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ (θ : ℕ → ℕ) (μ : ProbabilityMeasure (Test d → ℝ)), Tendsto θ atTop atTop ∧
      IsFieldLimit (fun n => ψ (θ n)) μ := by
  obtain ⟨s, θ, hθ, h⟩ := exists_momentScales_comp hd hψ
  let := s
  obtain ⟨μ, hμ⟩ := exists_isFieldLimit_momentScales (d := d) hd
  refine ⟨θ, μ, hθ, ?_⟩
  have e : isingSubseq hd = fun n => ψ (θ n) := funext h
  rwa [e] at hμ

end StatMech.Ising.Scaling.Field
