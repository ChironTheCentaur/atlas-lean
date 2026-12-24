/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ProductFourier
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Tensor Powers of a Tempered Distribution, on Joint Test Functions

By `SchwartzKernel` a tempered distribution on `ℝ^d` can be written `T f = ⟪a, J f⟫` with `a` in a
Hilbert space. Here `T ⊗ ⋯ ⊗ T` is applied to a Schwartz function `F` on `(ℝ^d)^k` which need not
be a product.

* `density a` is an integrable function with `T f = ∫ density a * oneTransform f`
  (`integral_density_mul`).
* `prodPairing F u = ∫ (∏ i, u i (ξ i)) * prodTransform F ξ` is multilinear and continuous in the
  integrable functions `u i`, linear in `F`, equal to `∏ i, ∫ u i * oneTransform (f i)` for
  products (`prodPairing_prod`), and bounded by `growthConst d k` times the Schwartz norm of `F` of
  order `6 (d + 1) k` (`norm_prodPairing_le`).
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open MeasureTheory Filter Topology SchwartzMap FourierTransform Finset Module
open scoped InnerProductSpace ENNReal ContDiff ComplexConjugate

variable {k d : ℕ}

/-! ## Products of tests -/

/-- The one-point transform `ρ² 𝓕(ρ² f)`. -/
noncomputable def oneTransform (f : (Fin d → ℝ) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((wt _ ξ ^ 2 : ℝ) : ℂ) * ∫ y : Fin d → ℝ, 𝐞 (-∑ a, y a * ξ a) •
    (((wt (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)) ^ 2 * f y : ℝ) : ℂ)

lemma fourierChar_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ((𝐞 (∑ i ∈ s, c i) : Circle) : ℂ) = ∏ i ∈ s, ((𝐞 (c i) : Circle) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

/-- On a product the transform is the product of the one-point transforms. -/
theorem prodTransform_prod {F : 𝓢(Fin k → Fin d → ℝ, ℝ)} {f : Fin k → (Fin d → ℝ) → ℝ}
    (hF : ∀ x, F x = ∏ i, f i (x i)) (ξ : Fin k → EuclideanSpace ℝ (Fin d)) :
    prodTransform F ξ = ∏ i, oneTransform (f i) (ξ i) := by
  simp only [oneTransform, prod_mul_distrib]
  rw [prodTransform, Complex.ofReal_prod]
  congr 1
  rw [← integral_fintype_prod_volume_eq_prod, prodFourier, VectorFourier.fourierIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have h1 : (phase k d).toLinearMap₁₂ x ξ = ∑ i, ∑ a, x i a * ξ i a := phase_apply x ξ
  rw [h1, ← sum_neg_distrib]
  simp only [Circle.smul_def, smul_eq_mul, prod_mul_distrib]
  rw [weighted, hF, ← prod_mul_distrib, Complex.ofReal_prod, fourierChar_sum]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    rw [mul_comm 2, pow_mul, bracket_pow]

lemma oneTransform_neg (f : (Fin d → ℝ) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    oneTransform f (-ξ) = conj (oneTransform f ξ) := by
  have h1 : wt _ (-ξ) = wt _ ξ := by simp only [wt, norm_neg]
  rw [oneTransform, oneTransform, map_mul, Complex.conj_ofReal, h1, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  have h2 : ∑ a, y a * (-ξ) a = -∑ a, y a * ξ a := by simp
  rw [h2, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- The one-point transform is the weight times the map `J` of `SchwartzKernel`. -/
lemma coeFn_jmap (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    (jmap g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun ξ =>
      ((wt _ ξ)⁻¹ : ℝ) * oneTransform (fun y => g (WithLp.toLp 2 y)) ξ := by
  set V := EuclideanSpace ℝ (Fin d)
  set h : 𝓢(V, ℂ) := postcompCLM Complex.ofRealCLM (smulLeftCLM ℝ (fun x => wt V x ^ 2) g)
  have hh : ∀ y, h y = ((wt V y ^ 2 * g y : ℝ) : ℂ) := fun y => by
    change ((smulLeftCLM ℝ (fun x => wt V x ^ 2) g y : ℝ) : ℂ) = _
    rw [smulLeftCLM_apply_apply (g := fun x => wt V x ^ 2)
      (hasTemperateGrowth_wt.pow 2), smul_eq_mul]
  refine (coeFn_toLp (smulLeftCLM ℂ (wt V) (𝓕 h)) 2 volume).trans
    (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [smulLeftCLM_apply_apply hasTemperateGrowth_wt, Complex.real_smul, fourier_coe,
    Real.fourier_eq, oneTransform]
  have h1 : ∫ v, 𝐞 (-⟪v, ξ⟫_ℝ) • h v = ∫ y : Fin d → ℝ, 𝐞 (-∑ a, y a * ξ a) •
      (((wt V (WithLp.toLp 2 y)) ^ 2 * g (WithLp.toLp 2 y) : ℝ) : ℂ) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hh, PiLp.inner_apply]
    congr 3
    simp [mul_comm]
  rw [h1, ← mul_assoc]
  congr 1
  have := (wt_pos ξ).ne'
  rw [← Complex.ofReal_mul]
  congr 1
  change wt V ξ = (wt V ξ)⁻¹ * wt V ξ ^ 2
  field_simp

/-! ## The integrable density -/

/-- `(conj a(ξ) + a(-ξ)) / (2 ρ(ξ))`. -/
noncomputable def densityFun (a : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ℂ := ((wt _ ξ)⁻¹ : ℝ) * ((conj (a ξ) + a (-ξ)) / 2)

lemma memLp_symm (a : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun ξ => conj (a ξ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
    MemLp (fun ξ => a (-ξ)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ⟨(Lp.memLp a).star, (Lp.memLp a).comp_measurePreserving (Measure.measurePreserving_neg _)⟩

lemma memLp_inv_wt_complex : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => (((wt _ ξ)⁻¹ : ℝ) : ℂ)) 2 :=
  memLp_inv_wt.ofReal

lemma memLp_densityFun (a : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (densityFun a) 1 ∧ eLpNorm (densityFun a) 1 volume ≤
      eLpNorm (fun ξ : EuclideanSpace ℝ (Fin d) => (((wt _ ξ)⁻¹ : ℝ) : ℂ)) 2 volume *
        eLpNorm a 2 volume := by
  obtain ⟨h1, h2⟩ := memLp_symm a
  have h3 := (h1.add h2).const_smul (2⁻¹ : ℂ)
  have e : densityFun a = (fun ξ : EuclideanSpace ℝ (Fin d) => (((wt _ ξ)⁻¹ : ℝ) : ℂ)) •
      ((2⁻¹ : ℂ) • ((fun ξ => conj (a ξ)) + fun ξ => a (-ξ))) := by
    funext ξ
    change ((wt _ ξ)⁻¹ : ℝ) * ((conj (a ξ) + a (-ξ)) / 2) =
      ((wt _ ξ)⁻¹ : ℝ) * ((2⁻¹ : ℂ) * (conj (a ξ) + a (-ξ)))
    ring
  rw [e]
  refine ⟨memLp_inv_wt_complex.smul (r := 1) h3, ?_⟩
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    memLp_inv_wt_complex.aestronglyMeasurable h3.aestronglyMeasurable).trans (mul_le_mul_right ?_ _)
  have n1 : eLpNorm (fun ξ => conj (a ξ)) 2 volume = eLpNorm a 2 volume :=
    eLpNorm_congr_norm_ae h1.aestronglyMeasurable (Lp.aestronglyMeasurable a)
      (Eventually.of_forall fun ξ => RCLike.norm_conj _)
  have n2 : eLpNorm (fun ξ => a (-ξ)) 2 volume = eLpNorm a 2 volume :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable a) (Measure.measurePreserving_neg _)
  have n3 := eLpNorm_add_le (f := fun ξ => conj (a ξ)) (g := fun ξ => a (-ξ))
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) one_le_two
  rw [n1, n2, ← two_mul] at n3
  rw [eLpNorm_const_smul]
  refine (mul_le_mul_right n3 _).trans_eq ?_
  rw [← mul_assoc]
  have : ‖(2⁻¹ : ℂ)‖ₑ * 2 = 1 := by
    rw [eNorm_inv two_ne_zero, show ‖(2 : ℂ)‖ₑ = 2 by simp [← ofReal_norm]]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [this, one_mul]

/-- The density as a bounded operator from `L²` to `L¹`, linear over the reals. -/
noncomputable def density : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
    Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun a => (memLp_densityFun a).1.toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        have h := Lp.coeFn_add a b
        filter_upwards [h, (Measure.measurePreserving_neg _).quasiMeasurePreserving.ae h]
          with ξ h1 h2
        simp only [densityFun, Pi.add_apply] at h1 h2 ⊢
        rw [h1, h2, map_add]; ring
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        have h := Lp.coeFn_smul r a
        filter_upwards [h, (Measure.measurePreserving_neg _).quasiMeasurePreserving.ae h]
          with ξ h1 h2
        simp only [densityFun, Pi.smul_apply, Complex.real_smul] at h1 h2 ⊢
        rw [h1, h2, map_mul, Complex.conj_ofReal]; ring }
    ‖memLp_inv_wt_complex.toLp (fun ξ : EuclideanSpace ℝ (Fin d) => (((wt _ ξ)⁻¹ : ℝ) : ℂ))‖
    fun a => by
      change ‖(memLp_densityFun a).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top memLp_inv_wt_complex.eLpNorm_ne_top
        (Lp.eLpNorm_ne_top a)) (memLp_densityFun a).2

lemma coeFn_density (a : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    density a =ᵐ[volume] densityFun a := (memLp_densityFun a).1.coeFn_toLp

/-- **The distribution as an integral against the density.** -/
theorem integral_density_mul (a : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ ξ, density a ξ * oneTransform (fun y => g (WithLp.toLp 2 y)) ξ =
      (⟪a, jmap g⟫_ℝ : ℂ) := by
  set G := oneTransform fun y => g (WithLp.toLp 2 y)
  have hJ := coeFn_jmap g
  have hneg : MeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) => -ξ) volume volume :=
    Measure.measurePreserving_neg _
  have hJ' : ∀ᵐ ξ, jmap g (-ξ) = conj (jmap g ξ) := by
    filter_upwards [hJ, hneg.quasiMeasurePreserving.ae hJ] with ξ h1 h2
    rw [h1, h2, oneTransform_neg, map_mul, Complex.conj_ofReal]
    simp only [wt, norm_neg]
  obtain ⟨h1, h2⟩ := memLp_symm a
  have i1 : Integrable fun ξ => conj (a ξ) * jmap g ξ := h1.integrable_mul (Lp.memLp _)
  have i2 : Integrable fun ξ => a (-ξ) * jmap g ξ := h2.integrable_mul (Lp.memLp _)
  have e1 : ∫ ξ, density a ξ * G ξ =
      ∫ ξ, 2⁻¹ * (conj (a ξ) * jmap g ξ + a (-ξ) * jmap g ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [hJ, coeFn_density a] with ξ h3 h4
    rw [h3, h4, densityFun]; ring
  have e2 : ∫ ξ, a (-ξ) * jmap g ξ = conj (∫ ξ, conj (a ξ) * jmap g ξ) := by
    rw [← integral_conj, ← integral_neg_eq_self fun ξ => a (-ξ) * jmap g ξ]
    refine integral_congr_ae (hJ'.mono fun ξ h3 => ?_)
    beta_reduce
    rw [h3, neg_neg, map_mul, Complex.conj_conj]
  rw [e1, integral_const_mul, integral_add i1 i2, e2, Complex.add_conj, L2.inner_def]
  have e3 : ∫ ξ, ⟪a ξ, jmap g ξ⟫_ℝ = (∫ ξ, conj (a ξ) * jmap g ξ).re := by
    have := integral_re i1
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [Complex.inner, mul_comm]
  rw [e3]; push_cast; ring

/-! ## The pairing -/

section Pairing

variable {V : Type*} [MeasureSpace V] [SigmaFinite (volume : Measure V)]

lemma integrable_prod_mul (u : Fin k → Lp ℂ 1 (volume : Measure V)) {G : (Fin k → V) → ℂ} {M : ℝ}
    (hG : AEStronglyMeasurable G volume) (hM : ∀ ξ, ‖G ξ‖ ≤ M) :
    Integrable fun ξ => (∏ i, u i (ξ i)) * G ξ :=
  (Integrable.fintype_prod fun i => memLp_one_iff_integrable.mp (Lp.memLp (u i))).mul_bdd hG
    (Eventually.of_forall hM)

lemma norm_integral_prod_mul_le {G : (Fin k → V) → ℂ} {M : ℝ} (hM : ∀ ξ, ‖G ξ‖ ≤ M)
    (u : Fin k → Lp ℂ 1 (volume : Measure V)) :
    ‖∫ ξ, (∏ i, u i (ξ i)) * G ξ‖ ≤ M * ∏ i, ‖u i‖ := by
  have h1 : ∏ i, ‖u i‖ = ∫ ξ : Fin k → V, ∏ i, ‖u i (ξ i)‖ := by
    rw [integral_fintype_prod_volume_eq_prod fun i v => ‖u i v‖]
    exact prod_congr rfl fun i _ => L1.norm_eq_integral_norm _
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((Integrable.fintype_prod fun i =>
    (memLp_one_iff_integrable.mp (Lp.memLp (u i))).norm).const_mul _)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM ξ) (prod_nonneg fun _ _ => norm_nonneg _)

/-- `∫ (∏ i, u i (ξ i)) G ξ`, for a bounded function `G`, as a multilinear map of the integrable
functions `u i`. -/
noncomputable def pairing (G : (Fin k → V) → ℂ) (M : ℝ)
    (hG : AEStronglyMeasurable G volume) (hM : ∀ ξ, ‖G ξ‖ ≤ M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => Lp ℂ 1 (volume : Measure V)) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun u => ∫ ξ, (∏ i, u i (ξ i)) * G ξ
      map_update_add' := fun {inst} u i x y => by
        obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
        rw [← integral_add (integrable_prod_mul _ hG hM) (integrable_prod_mul _ hG hM)]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.quasiMeasurePreserving_eval
          (fun _ : Fin k => (volume : Measure V)) i).ae (Lp.coeFn_add x y)] with ξ h
        have h' : (x + y : Lp ℂ 1 (volume : Measure V)) (ξ i) = x (ξ i) + y (ξ i) := h
        have e : ∀ z : Lp ℂ 1 (volume : Measure V), ∏ j, Function.update u i z j (ξ j) =
            z (ξ i) * ∏ j ∈ univ.erase i, u j (ξ j) := fun z => by
          rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
          congr 1
          exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
        rw [e, e, e, h']; ring
      map_update_smul' := fun {inst} u i r x => by
        obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.quasiMeasurePreserving_eval
          (fun _ : Fin k => (volume : Measure V)) i).ae (Lp.coeFn_smul r x)] with ξ h
        have h' : (r • x : Lp ℂ 1 (volume : Measure V)) (ξ i) = r • x (ξ i) := h
        have e : ∀ z : Lp ℂ 1 (volume : Measure V), ∏ j, Function.update u i z j (ξ j) =
            z (ξ i) * ∏ j ∈ univ.erase i, u j (ξ j) := fun z => by
          rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
          congr 1
          exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
        rw [e, e, h', Complex.real_smul, Complex.real_smul, RingHom.id_apply]; ring }
    M (norm_integral_prod_mul_le hM)

lemma pairing_apply {G : (Fin k → V) → ℂ} {M : ℝ} (hG : AEStronglyMeasurable G volume)
    (hM : ∀ ξ, ‖G ξ‖ ≤ M) (u : Fin k → Lp ℂ 1 (volume : Measure V)) :
    pairing G M hG hM u = ∫ ξ, (∏ i, u i (ξ i)) * G ξ := rfl

end Pairing

/-- **The tensor product of `k` distributions with densities `u i`, on a joint test function.** -/
noncomputable def prodPairing (F : 𝓢(Fin k → Fin d → ℝ, ℝ)) : ContinuousMultilinearMap ℝ
    (fun _ : Fin k => Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ℂ :=
  pairing (prodTransform F) _ (continuous_prodTransform F).aestronglyMeasurable
    (norm_prodTransform_le F)

lemma prodPairing_apply (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (u : Fin k → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    prodPairing F u = ∫ ξ, (∏ i, u i (ξ i)) * prodTransform F ξ := rfl

/-- The bound by a Schwartz norm. -/
theorem norm_prodPairing_le (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (u : Fin k → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖prodPairing F u‖ ≤ growthConst d k * schwartzNorm (6 * (d + 1) * k) F * ∏ i, ‖u i‖ :=
  norm_integral_prod_mul_le (norm_prodTransform_le F) u

/-- The value on products. -/
theorem prodPairing_prod {F : 𝓢(Fin k → Fin d → ℝ, ℝ)} {f : Fin k → (Fin d → ℝ) → ℝ}
    (hF : ∀ x, F x = ∏ i, f i (x i))
    (u : Fin k → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    prodPairing F u = ∏ i, ∫ ξ, u i ξ * oneTransform (f i) ξ := by
  rw [← integral_fintype_prod_volume_eq_prod, prodPairing_apply]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [prodTransform_prod hF, prod_mul_distrib]

lemma prodTransform_add (F G : 𝓢(Fin k → Fin d → ℝ, ℝ)) (ξ : Fin k → EuclideanSpace ℝ (Fin d)) :
    prodTransform (F + G) ξ = prodTransform F ξ + prodTransform G ξ := by
  have h1 : weighted (F + G) = weighted F + weighted G := by
    funext x
    change ((_ * (F x + G x) : ℝ) : ℂ) = ((_ * F x : ℝ) : ℂ) + ((_ * G x : ℝ) : ℂ)
    rw [← Complex.ofReal_add, mul_add]
  rw [prodTransform, prodFourier, h1, VectorFourier.fourierIntegral_add
    Real.continuous_fourierChar continuous_phase (integrable_weighted F) (integrable_weighted G),
    Pi.add_apply, mul_add]
  rfl

lemma prodTransform_smul (r : ℝ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (ξ : Fin k → EuclideanSpace ℝ (Fin d)) : prodTransform (r • F) ξ = r * prodTransform F ξ := by
  have h1 : weighted (r • F) = (r : ℂ) • weighted F := by
    funext x
    change ((_ * (r * F x) : ℝ) : ℂ) = (r : ℂ) * ((_ * F x : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, mul_left_comm]
  rw [prodTransform, prodFourier, h1, VectorFourier.fourierIntegral_const_smul, Pi.smul_apply,
    smul_eq_mul, mul_left_comm]
  rfl

lemma prodPairing_add (F G : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (u : Fin k → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    prodPairing (F + G) u = prodPairing F u + prodPairing G u := by
  simp only [prodPairing_apply, prodTransform_add, mul_add]
  exact integral_add (integrable_prod_mul u (continuous_prodTransform F).aestronglyMeasurable
    (norm_prodTransform_le F)) (integrable_prod_mul u
    (continuous_prodTransform G).aestronglyMeasurable (norm_prodTransform_le G))

lemma prodPairing_smul (r : ℝ) (F : 𝓢(Fin k → Fin d → ℝ, ℝ))
    (u : Fin k → Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    prodPairing (r • F) u = r * prodPairing F u := by
  simp only [prodPairing_apply, prodTransform_smul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)

end StatMech.SchwartzKernel
