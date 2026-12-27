/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradNonvac3D

/-!
# Uniqueness of small solutions (review follow-up F5)

* Pointwise bounds: for `w` continuous on `Q̄`, zero on `∂Q`, with `Σ_k |k| |ŵ_k| ≤ r` (sine
  coefficients), the odd `2π`-periodic extension of `w` has torus Fourier coefficients `i ŵ_k`,
  so it equals its Fourier series; hence `|w| ≤ r` and, where differentiable, `|∂ⱼ w| ≤ r`
  (`abs_le_of_xNormLe`, `abs_pd_le_of_xNormLe`).
* Poincaré `∫_Q w² ≤ π² ∫_Q (∂ᵢw)²`, integration by parts, first Green identity
  (`poincare_cube`, `integral_mul_pdW_eq`, `integral_grad_sq_eq`). These use no equation, so
  they serve divergence-form equations too.
* Energy uniqueness `isSmallSol_unique` under `C_W |M| (ρ₀ + r₀)(3 + 11π²) < 1`, which holds for
  `ρ₀, r₀ ≤ uniqRad M` (explicit in `M`).
* Corollary `quadGradStab_neumannClose`: with δ-close Neumann maps (`QGNeumannClose`, one pair
  of small solutions per datum) the log bound of `quadGradStabThmQ` holds; the frozen statement
  is unchanged. Existence still needs `ρ₀ ≤ ρ₁` with `ρ₁` from `exists_isSmallSol_C3`
  (not explicit), see `existsUnique_smallSol`.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology MeasureTheory

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-! ### Octants -/

lemma measurePreserving_flipPt (s : Fin 3 → Bool) :
    MeasurePreserving (flipPt s) (volume : Measure R3) volume := by
  have h : ∀ i, MeasurePreserving (fun t : ℝ => (sg (s i) : ℝ) * t) volume volume := fun i => by
    cases s i
    · simp only [sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul]
      exact MeasurePreserving.id (volume : Measure ℝ)
    · simpa [sg, neg_one_mul] using (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact volume_preserving_pi h

lemma flipPt_flipPt (s : Fin 3 → Bool) (x : R3) : flipPt s (flipPt s x) = x := by
  funext i; simp only [flipPt, ← mul_assoc]
  have : ((sg (s i) : ℤ) : ℝ) * (sg (s i) : ℝ) = 1 := by exact_mod_cast sg_mul_self (s i)
  rw [this, one_mul]

lemma continuous_flipPt (s : Fin 3 → Bool) : Continuous (flipPt s) := by
  unfold flipPt; fun_prop

lemma measurableEmbedding_flipPt (s : Fin 3 → Bool) : MeasurableEmbedding (flipPt s) := by
  have hm : Measurable (flipPt s) := by
    unfold flipPt; fun_prop
  exact (MeasurableEquiv.mk ⟨flipPt s, flipPt s, flipPt_flipPt s, flipPt_flipPt s⟩ hm hm)
    |>.measurableEmbedding

lemma volume_coord_eq (i : Fin 3) (c : ℝ) : volume {x : R3 | x i = c} = 0 := by
  rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c

lemma flipPt_mem_iff (s : Fin 3 → Bool) (x : R3) :
    flipPt s x ∈ flipPt s '' cubeQ ↔ x ∈ cubeQ := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have := congrArg (flipPt s) hxy
    rw [flipPt_flipPt, flipPt_flipPt] at this
    exact this ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

lemma disjoint_flipPt_image {s t : Fin 3 → Bool} (hst : s ≠ t) :
    Disjoint (flipPt s '' cubeQ) (flipPt t '' cubeQ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra h; push Not at h; exact hst (funext h)
  have e := congrFun hxy i
  have hx0 := (hx i (mem_univ i)).1
  have hy0 := (hy i (mem_univ i)).1
  simp only [flipPt] at e
  cases hs : s i <;> cases ht : t i <;> simp_all [sg] <;> linarith

lemma boxB_ae_eq_iUnion :
    boxB =ᵐ[volume] ⋃ s : Fin 3 → Bool, flipPt s '' cubeQ := by
  have hsub : (⋃ s : Fin 3 → Bool, flipPt s '' cubeQ) ⊆ boxB := by
    refine iUnion_subset fun s => ?_
    rintro _ ⟨x, hx, rfl⟩; exact flipPt_mem_boxB s hx
  set N : Set R3 := ⋃ i : Fin 3, ({x | x i = 0} ∪ {x | x i = π} ∪ {x | x i = -π})
  have hN : volume N = 0 := by
    refine measure_iUnion_null fun i => ?_
    simp only [measure_union_null_iff]
    exact ⟨⟨volume_coord_eq i 0, volume_coord_eq i π⟩, volume_coord_eq i (-π)⟩
  have hdiff : boxB \ (⋃ s : Fin 3 → Bool, flipPt s '' cubeQ) ⊆ N := by
    rintro x ⟨hxB, hxU⟩
    by_contra hxN
    simp only [N, mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or] at hxN
    apply hxU
    refine mem_iUnion.2 ⟨fun i => decide (x i < 0), flipPt (fun i => decide (x i < 0)) x, ?_,
      flipPt_flipPt _ x⟩
    intro i _
    have hb := hxB i (mem_univ i)
    obtain ⟨⟨h0, hp⟩, hm⟩ := hxN i
    simp only [flipPt]
    by_cases hneg : x i < 0
    · simp only [hneg, decide_true, sg, ite_true, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact ⟨by linarith, by
        have : -π < x i := lt_of_le_of_ne hb.1 (Ne.symm hm)
        linarith⟩
    · simp only [hneg, decide_false, sg, Bool.false_eq_true, ite_false, Int.cast_one, one_mul]
      push Not at hneg
      exact ⟨lt_of_le_of_ne hneg (Ne.symm h0), lt_of_le_of_ne hb.2 hp⟩
  refine ae_eq_set.2 ⟨measure_mono_null hdiff hN, ?_⟩
  rw [sdiff_eq_empty.2 hsub, measure_empty]

/-- **Octant decomposition.** `∫_{[−π,π]³} g = Σ_σ ∫_Q g(σx)`. -/
theorem integral_boxB_eq_sum {g : R3 → ℂ} (hg : IntegrableOn g boxB) :
    ∫ x in boxB, g x = ∑ s : Fin 3 → Bool, ∫ x in cubeQ, g (flipPt s x) := by
  rw [setIntegral_congr_set boxB_ae_eq_iUnion]
  have hU : (⋃ s : Fin 3 → Bool, flipPt s '' cubeQ) =
      ⋃ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), flipPt s '' cubeQ := by simp
  rw [hU, integral_biUnion_finset]
  · refine Finset.sum_congr rfl fun s _ => ?_
    exact (measurePreserving_flipPt s).setIntegral_image_emb (measurableEmbedding_flipPt s) g
      cubeQ
  · exact fun s _ => (measurableEmbedding_flipPt s).measurableSet_image.2
      isOpen_cubeQ.measurableSet
  · exact fun s _ t _ hst => disjoint_flipPt_image hst
  · intro s _
    refine hg.mono_set ?_
    rintro _ ⟨x, hx, rfl⟩; exact flipPt_mem_boxB s hx

/-! ### The odd `2π`-periodic extension -/

/-- `F(x) = Π sgn(sin xᵢ) · w(arccos(cos x₁), …)`: odd in each coordinate, `2π`-periodic, `= w`
on `Q`. -/
def oddP (w : R3 → ℝ) (x : R3) : ℝ :=
  (∏ i, Real.sign (Real.sin (x i))) * w (fun i => Real.arccos (Real.cos (x i)))

lemma abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

lemma oddP_eq_of_mem (w : R3 → ℝ) {x : R3} (hx : x ∈ cubeQ) : oddP w x = w x := by
  have hx' : ∀ i, 0 < x i ∧ x i < π := fun i => hx i (mem_univ i)
  have h1 : ∀ i, Real.sign (Real.sin (x i)) = 1 := fun i =>
    Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi (hx' i).1 (hx' i).2)
  have h2 : (fun i => Real.arccos (Real.cos (x i))) = x := funext fun i =>
    Real.arccos_cos (hx' i).1.le (hx' i).2.le
  simp [oddP, h1, h2]

lemma oddP_periodic (w : R3 → ℝ) (x : R3) (n : Fin 3 → ℤ) :
    oddP w (fun i => x i + n i * (2 * π)) = oddP w x := by
  simp only [oddP, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

lemma oddP_flipPt (w : R3 → ℝ) (s : Fin 3 → Bool) (x : R3) :
    oddP w (flipPt s x) = sgR s * oddP w x := by
  have hs : ∀ i, (sg (s i) : ℝ) = 1 ∨ (sg (s i) : ℝ) = -1 := fun i => by
    cases s i <;> simp [sg]
  have hc : (fun i => Real.arccos (Real.cos (flipPt s x i))) =
      fun i => Real.arccos (Real.cos (x i)) := funext fun i => by
    simp only [flipPt]
    rcases hs i with h | h <;> rw [h] <;> simp [Real.cos_neg]
  have hsn : ∀ i, Real.sign (Real.sin (flipPt s x i)) =
      (sg (s i) : ℝ) * Real.sign (Real.sin (x i)) := fun i => by
    simp only [flipPt]
    rcases hs i with h | h <;> rw [h] <;> simp [Real.sin_neg, Real.sign_neg]
  simp only [oddP, hc, hsn, Finset.prod_mul_distrib, sgR]
  ring

lemma arccos_cos_mem (t : ℝ) : Real.arccos (Real.cos t) ∈ Icc 0 π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma fold_mem_cubeQc (x : R3) : (fun i => Real.arccos (Real.cos (x i))) ∈ cubeQc :=
  fun i _ => arccos_cos_mem (x i)

lemma fold_not_mem_cubeQ {x : R3} {i : Fin 3} (h : Real.sin (x i) = 0) :
    (fun i => Real.arccos (Real.cos (x i))) ∉ cubeQ := by
  intro hQ
  have hi := hQ i (mem_univ i)
  have hc : Real.cos (x i) = 1 ∨ Real.cos (x i) = -1 := by
    have := Real.sin_sq_add_cos_sq (x i)
    rw [h] at this
    have : (Real.cos (x i) - 1) * (Real.cos (x i) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hc with hc | hc
  · simp only [hc, Real.arccos_one] at hi; exact lt_irrefl _ hi.1
  · simp only [hc, Real.arccos_neg_one] at hi; exact lt_irrefl _ hi.2

/-- The extension is continuous when `w` is continuous on `Q̄` and zero on `∂Q`. -/
theorem continuous_oddP {w : R3 → ℝ} (hw : ContinuousOn w cubeQc)
    (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) : Continuous (oddP w) := by
  set G : R3 → ℝ := fun x => w (fun i => Real.arccos (Real.cos (x i)))
  have hfold : Continuous fun x : R3 => fun i => Real.arccos (Real.cos (x i)) := by fun_prop
  have hG : Continuous G :=
    hw.comp_continuous hfold fold_mem_cubeQc
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hz : ∀ i, Real.sin (x₀ i) ≠ 0
  · have hsg : ∀ i, ContinuousAt (fun x : R3 => Real.sign (Real.sin (x i))) x₀ := fun i => by
      have hc : ContinuousAt (fun x : R3 => Real.sin (x i)) x₀ :=
        (Real.continuous_sin.comp (continuous_apply i)).continuousAt
      rcases lt_or_gt_of_ne (hz i) with h | h
      · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
        filter_upwards [hc.eventually (gt_mem_nhds h)] with x hx
        exact (Real.sign_of_neg hx).symm
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [hc.eventually (lt_mem_nhds h)] with x hx
        exact (Real.sign_of_pos hx).symm
    have hp : ContinuousAt (fun x : R3 => ∏ i, Real.sign (Real.sin (x i))) x₀ :=
      tendsto_finsetProd _ fun i _ => hsg i
    exact hp.mul hG.continuousAt
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hG0 : G x₀ = 0 := hb _ ⟨fold_mem_cubeQc x₀, fold_not_mem_cubeQ hi⟩
    have hval : oddP w x₀ = 0 := by simp only [oddP]; rw [show w _ = G x₀ from rfl, hG0, mul_zero]
    rw [ContinuousAt, hval]
    refine squeeze_zero_norm (fun x => ?_) (by simpa [hG0] using hG.norm.tendsto x₀)
    rw [oddP, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod]
    have : ∏ i, |Real.sign (Real.sin (x i))| ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_sign_le _
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans le_rfl

/-! ### The extension on the torus and its Fourier coefficients -/

lemma perT_oddP_comp (w : R3 → ℝ) (y : R3) :
    perT (oddP w) (fun i => ((y i : ℝ) : UnitAddCircle)) = (oddP w ((2 * π) • y) : ℂ) := by
  rw [perT_coe]
  congr 1
  have : (fun i => 2 * π * toIocMod one_pos (-1 / 2) (y i)) =
      fun i => ((2 * π) • y) i + ((-(toIocDiv one_pos (-1 / 2) (y i)) : ℤ) : ℝ) * (2 * π) := by
    funext i
    rw [toIocMod, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast; ring
  rw [this]
  exact oddP_periodic w _ (fun i => -(toIocDiv one_pos (-1 / 2) (y i)))

theorem continuous_perT_oddP {w : R3 → ℝ} (hw : ContinuousOn w cubeQc)
    (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) : Continuous (perT (oddP w)) := by
  rw [← (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ)))).continuous_comp_iff]
  have : (perT (oddP w) ∘ Pi.map fun _ => QuotientAddGroup.mk) =
      fun y : R3 => (oddP w ((2 * π) • y) : ℂ) := funext fun y => perT_oddP_comp w y
  rw [this]
  exact Complex.continuous_ofReal.comp ((continuous_oddP hw hb).comp (continuous_const_smul _))

/-- The half-open box `(−π, π]³`. -/
def boxBo : Set R3 := {y | ∀ i, y i ∈ Ioc (-π) π}

lemma mem_boxS_iff (x : R3) : x ∈ boxS ↔ (2 * π) • x ∈ boxBo := by
  have hpi : 0 < 2 * π := by positivity
  simp only [boxS, boxBo, mem_ofPred_eq, mem_Ioc, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

lemma boxBo_ae_eq : boxBo =ᵐ[volume] boxB := by
  have hsub : boxBo ⊆ boxB := fun y hy i _ => ⟨(hy i).1.le, (hy i).2⟩
  refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], ?_⟩
  refine measure_mono_null (t := ⋃ i : Fin 3, {x : R3 | x i = -π}) ?_
    (measure_iUnion_null fun i => volume_coord_eq i (-π))
  rintro y ⟨hyB, hyo⟩
  simp only [boxBo, mem_ofPred_eq, not_forall, mem_Ioc, not_and_or, not_lt, not_le] at hyo
  obtain ⟨i, hi⟩ := hyo
  have hb := hyB i (mem_univ i)
  refine mem_iUnion.2 ⟨i, ?_⟩
  rcases hi with hi | hi
  · exact le_antisymm hi hb.1
  · exact absurd hb.2 (not_le.2 hi)

lemma measurableSet_boxBo : MeasurableSet boxBo := by
  have : boxBo = Set.pi univ fun _ => Ioc (-π) π := by ext y; simp [boxBo]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma sinProd_neg (l : Z3) (x : R3) : sinProd (-l) x = -sinProd l x := by
  simp only [sinProd, Pi.neg_apply, Int.cast_neg, neg_mul, Real.sin_neg, Fin.prod_univ_three]
  ring

/-- **The torus coefficients of the odd extension are `i ŵ_k`.** -/
theorem mFourierCoeff_perT_oddP {w : R3 → ℝ} (hw : ContinuousOn w cubeQc)
    (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) (n : Z3) :
    UnitAddTorus.mFourierCoeff (perT (oddP w)) n = Complex.I * sineCoeff w n := by
  set g : R3 → ℂ := fun y => (oddP w y : ℂ) * ex (-n) y
  have hgc : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_oddP hw hb)).mul (continuous_ex _)
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n (fun _ => -1 / 2)]
  change ∫ x in boxS, _ = _
  have h1 : ∫ x in boxS, UnitAddTorus.mFourier (-n) (fun i => ((x i : ℝ) : UnitAddCircle)) •
      perT (oddP w) (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∫ x, (boxBo.indicator g) ((2 * π) • x) := by
    rw [← integral_indicator measurableSet_boxS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change _ = boxBo.indicator g ((2 * π) • x)
    by_cases hx : x ∈ boxS
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_boxS_iff x).1 hx), perT_oddP_comp,
        mFourier_coe, smul_eq_mul]
      simp only [g]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((mem_boxS_iff x).2 h))]
  rw [h1, integral_comp_two_pi_smul, integral_indicator measurableSet_boxBo,
    setIntegral_congr_set boxBo_ae_eq,
    integral_boxB_eq_sum (hgc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc))]
  have hterm : ∀ s : Fin 3 → Bool, ∀ x ∈ cubeQ, g (flipPt s x) =
      (w x : ℂ) * (sgnProd s * ex (-n) (flipPt s x)) := fun s x hx => by
    simp only [g, oddP_flipPt, oddP_eq_of_mem w hx, sgnProd_eq_sgR]
    push_cast; ring
  have hint : ∀ s : Fin 3 → Bool,
      IntegrableOn (fun x => (w x : ℂ) * (sgnProd s * ex (-n) (flipPt s x))) cubeQ := fun s =>
    (((Complex.continuous_ofReal.comp_continuousOn hw).mul
      (continuous_const.mul ((continuous_ex _).comp (continuous_flipPt s))).continuousOn)
      |>.integrableOn_compact isCompact_cubeQc).mono_set cubeQ_subset_cubeQc
  have hS : ∑ s : Fin 3 → Bool, ∫ x in cubeQ, g (flipPt s x) =
      ∫ x in cubeQ, (w x : ℂ) * ((2 * Complex.I) ^ 3 * (-(sinProd n x : ℂ))) := by
    rw [Finset.sum_congr rfl fun s _ => setIntegral_congr_fun isOpen_cubeQ.measurableSet
      (hterm s), ← integral_finsetSum _ fun s _ => hint s]
    refine setIntegral_congr_fun isOpen_cubeQ.measurableSet fun x _ => ?_
    rw [← Finset.mul_sum, sum_sgnProd_ex_flipPt, sinProd_neg]
    push_cast; ring
  have hJ : ∫ x in cubeQ, (w x : ℂ) * ((2 * Complex.I) ^ 3 * (-(sinProd n x : ℂ))) =
      -(2 * Complex.I) ^ 3 * ((∫ x in cubeQ, w x * sinProd n x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only; push_cast; ring
  rw [hS, hJ, sineCoeff]
  have hI3 : (2 * Complex.I) ^ 3 = -8 * Complex.I := by
    rw [mul_pow, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  rw [hI3, Complex.real_smul]
  simp only [sinProd]
  push_cast
  field_simp
  ring

/-! ### Inversion and the pointwise bounds -/

lemma sineCoeff_eq_zero_of_zero (w : R3 → ℝ) {k : Z3} {i : Fin 3} (hi : k i = 0) :
    sineCoeff w k = 0 := by
  have : ∀ x : R3, ∏ j, Real.sin (k j * x j) = 0 := fun x =>
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp [sineCoeff, this]

lemma abs_sineCoeff_le (w : R3 → ℝ) (k : Z3) : |sineCoeff w k| ≤ kNorm k * |sineCoeff w k| := by
  by_cases hk : k = 0
  · rw [sineCoeff_eq_zero_of_zero w (i := 0) (by simp [hk])]; simp
  · exact le_mul_of_one_le_left (abs_nonneg _) (one_le_kn hk)

/-- The coefficient sequence `b_k = i ŵ_k` of the odd extension. -/
def bOdd (w : R3 → ℝ) (k : Z3) : ℂ := Complex.I * sineCoeff w k

lemma norm_bOdd (w : R3 → ℝ) (k : Z3) : ‖bOdd w k‖ = |sineCoeff w k| := by
  rw [bOdd, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

variable {w : R3 → ℝ} {r : ℝ}

lemma summable_bOdd (hX : XNormLe w r) : Summable fun k => ‖bOdd w k‖ := by
  simp only [norm_bOdd]
  exact hX.1.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_sineCoeff_le w)

lemma summable_k1_bOdd (hX : XNormLe w r) : Summable fun k => k1 k * ‖bOdd w k‖ := by
  simp only [norm_bOdd]
  refine (hX.1.mul_left 3).of_nonneg_of_le (fun k => mul_nonneg (k1_nonneg k) (abs_nonneg _))
    fun k => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (k1_le_three_kn k) (abs_nonneg _)

/-- **Inversion.** The odd extension equals its Fourier series everywhere. -/
theorem oddP_eq_serF (hw : ContinuousOn w cubeQc) (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0)
    (hX : XNormLe w r) (x : R3) : (oddP w x : ℂ) = serF (bOdd w) x := by
  set f : C(UnitAddTorus (Fin 3), ℂ) := ⟨perT (oddP w), continuous_perT_oddP hw hb⟩
  have hcoef : UnitAddTorus.mFourierCoeff f = bOdd w :=
    funext fun n => mFourierCoeff_perT_oddP hw hb n
  set z : UnitAddTorus (Fin 3) := fun i => ((x i / (2 * π) : ℝ) : UnitAddCircle)
  have H := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := f)
    (by rw [hcoef]; exact (summable_bOdd hX).of_norm) z
  rw [hcoef] at H
  have hx2 : (2 * π) • (fun i => x i / (2 * π)) = x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have hm : ∀ n, UnitAddTorus.mFourier n z = ex n x := fun n => by
    rw [show z = fun i => (((fun i => x i / (2 * π)) i : ℝ) : UnitAddCircle) from rfl,
      mFourier_coe, hx2]
  simp only [hm] at H
  have hfz : f z = (oddP w x : ℂ) := by
    change perT (oddP w) (fun i => (((fun i => x i / (2 * π)) i : ℝ) : UnitAddCircle)) = _
    rw [perT_oddP_comp, hx2]
  rw [← hfz, serF, ← H.tsum_eq]
  exact tsum_congr fun k => by rw [smul_eq_mul, smul_eq_mul, mul_comm]

lemma tsum_norm_bOdd_le (hX : XNormLe w r) : ∑' k, ‖bOdd w k‖ ≤ r := by
  simp only [norm_bOdd]
  exact (hX.1.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_sineCoeff_le w) |>.tsum_le_tsum
    (abs_sineCoeff_le w) hX.1).trans hX.2

lemma abs_le_of_xNormLe_aux (hX : XNormLe w r) : |(0 : ℝ)| ≤ r := by
  rw [abs_zero]
  exact (tsum_nonneg fun k => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans hX.2

/-- **Pointwise bound** `|w| ≤ ‖w‖_X` on `Q̄`. -/
theorem abs_le_of_xNormLe (hw : ContinuousOn w cubeQc) (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0)
    (hX : XNormLe w r) {x : R3} (hx : x ∈ cubeQc) : |w x| ≤ r := by
  by_cases hQ : x ∈ cubeQ
  · rw [← oddP_eq_of_mem w hQ, ← Real.norm_eq_abs, ← Complex.norm_real,
      oddP_eq_serF hw hb hX x, serF]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact (summable_bOdd hX).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun k => by rw [norm_smul, norm_ex, one_mul]
    · refine le_trans (le_of_eq (tsum_congr fun k => by rw [norm_smul, norm_ex, one_mul]))
        (tsum_norm_bOdd_le hX)
  · rw [hb x ⟨hx, hQ⟩, abs_zero]
    simpa using abs_le_of_xNormLe_aux hX

/-- **Pointwise gradient bound** `|∂ⱼ w| ≤ ‖w‖_X` in `Q`. -/
theorem abs_pd_le_of_xNormLe (hw : ContinuousOn w cubeQc) (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0)
    (hX : XNormLe w r) {x : R3} (hx : x ∈ cubeQ) (j : Fin 3) : |pd j w x| ≤ r := by
  set b := bOdd w
  have hb0 := summable_bOdd hX
  have hb1 := summable_k1_bOdd hX
  have hev : w =ᶠ[𝓝 x] fun y => (serF b y).re := by
    filter_upwards [isOpen_cubeQ.mem_nhds hx] with y hy
    rw [← oddP_eq_serF hw hb hX y, Complex.ofReal_re, oddP_eq_of_mem w hy]
  have hd : DifferentiableAt ℝ (serF b) x := (hasFDerivAt_serF b hb0 hb1 x).differentiableAt
  have hpd : pd j w x = (serF (fun k => Lk k (Pi.single j 1) • b k) x).re := by
    simp only [pd]
    rw [hev.fderiv_eq, fderiv_re_apply hd, fderiv_serF_apply b hb0 hb1]
  rw [hpd]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hterm : ∀ k, ‖ex k x • (Lk k (Pi.single j 1) • b k)‖ ≤ kNorm k * |sineCoeff w k| :=
    fun k => by
      rw [norm_smul, norm_ex, one_mul, norm_smul, Lk_single, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast, norm_bOdd]
      exact mul_le_mul_of_nonneg_right (abs_le_kn k j) (abs_nonneg _)
  rw [serF]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact hX.1.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  · exact (Summable.tsum_le_tsum hterm (hX.1.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)
      hX.1).trans hX.2

/-! ### One-component divergence theorem on the cube -/

/-- `∫_Q ∂ᵢ f = ∫_{xᵢ=π} f − ∫_{xᵢ=0} f` for `f` continuous on `Q̄`, differentiable in `Q`. -/
theorem integral_pd_cube {f : R3 → ℝ} (hc : ContinuousOn f cubeQc)
    (hd : ∀ x ∈ cubeQ, DifferentiableAt ℝ f x) (i : Fin 3)
    (hi : IntegrableOn (pd i f) cubeQ) :
    ∫ x in cubeQ, pd i f x =
      (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), f (Fin.insertNth i π y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), f (Fin.insertNth i 0 y) := by
  classical
  set F : Fin 3 → R3 → ℝ := fun j => if j = i then f else fun _ => 0
  set F' : Fin 3 → R3 → R3 →L[ℝ] ℝ := fun j x => if j = i then fderiv ℝ f x else 0
  have hsum : ∀ x, ∑ j, F' j x (Pi.single j 1) = pd i f x := fun x => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [F', hj]) (by simp)]
    simp [F', pd]
  have hpi : (Set.pi univ fun j => Ioo ((0 : R3) j) ((fun _ => π : R3) j)) = cubeQ := rfl
  have hae : cubeQ =ᵐ[volume] Icc (0 : R3) (fun _ => π) := by
    rw [← hpi]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  have key := integral_divergence_of_hasFDerivAt_off_countable' (0 : R3)
    (fun _ => π) (fun _ => Real.pi_pos.le) F F' ∅ Set.countable_empty
    (fun j => by
      rw [← cubeQc_eq_Icc]
      by_cases hj : j = i
      · simp only [F, hj, ite_true]; exact hc
      · simp only [F, hj, ite_false]; exact continuousOn_const)
    (fun x hx j => by
      rw [Set.sdiff_empty, hpi] at hx
      by_cases hj : j = i
      · simp only [F, F', hj, ite_true]; exact (hd x hx).hasFDerivAt
      · simp only [F, F', hj, ite_false]; exact hasFDerivAt_const 0 x)
    (by
      rw [← integrableOn_congr_set_ae hae]
      exact hi.congr_fun (fun x _ => (hsum x).symm) isOpen_cubeQ.measurableSet)
  simp only [hsum] at key
  rw [setIntegral_congr_set hae, key, Finset.sum_eq_single i]
  · simp only [F, ite_true]; rfl
  · intro j _ hj; simp [F, hj]
  · simp

lemma face_mem_boundary (i : Fin 3) {c : ℝ} (hc : c = 0 ∨ c = π) {y : Fin 2 → ℝ}
    (hy : y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π)) : Fin.insertNth i c y ∈ cubeQc \ cubeQ := by
  have hcI : c ∈ Icc 0 π := by
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, Real.pi_pos.le⟩
    · exact ⟨Real.pi_pos.le, le_rfl⟩
  exact ⟨insertNth_mem_cubeQc i hcI hy, insertNth_not_mem_cubeQ i hc y⟩

/-- `∫_Q ∂ᵢ f = 0` when `f` vanishes on `∂Q`. -/
lemma integral_pd_eq_zero {f : R3 → ℝ} (hc : ContinuousOn f cubeQc)
    (hd : ∀ x ∈ cubeQ, DifferentiableAt ℝ f x) (i : Fin 3) (hi : IntegrableOn (pd i f) cubeQ)
    (hb : ∀ x ∈ cubeQc \ cubeQ, f x = 0) : ∫ x in cubeQ, pd i f x = 0 := by
  rw [integral_pd_cube hc hd i hi,
    setIntegral_congr_fun measurableSet_Icc fun y hy => hb _ (face_mem_boundary i (Or.inr rfl) hy),
    setIntegral_congr_fun measurableSet_Icc fun y hy => hb _ (face_mem_boundary i (Or.inl rfl) hy)]
  simp

/-- **Poincaré on the cube.** `∫_Q w² ≤ π² ∫_Q (∂ᵢw)²` for `w ∈ C¹(Q̄)` zero on `∂Q`. -/
theorem poincare_cube {w : R3 → ℝ} (hw : ContDiffOn ℝ 1 w cubeQc)
    (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) (i : Fin 3) :
    ∫ x in cubeQ, w x ^ 2 ≤ π ^ 2 * ∫ x in cubeQ, pdW i w x ^ 2 := by
  set f : R3 → ℝ := fun x => (x i - π / 2) * w x ^ 2
  have hwc : ContinuousOn w cubeQc := hw.continuousOn
  have hpc : ContinuousOn (pdW i w) cubeQc :=
    (contDiffOn_pdW (n := 0) (by simpa using hw) i).continuousOn
  have hdx : ∀ x ∈ cubeQ, DifferentiableAt ℝ w x := fun x hx =>
    (hw.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
  have hpdf : ∀ x ∈ cubeQ, pd i f x = w x ^ 2 + 2 * (x i - π / 2) * w x * pdW i w x := by
    intro x hx
    have h1 : HasFDerivAt (fun y : R3 => y i - π / 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
      (hasFDerivAt_apply i x).sub_const _
    have h2 := (hdx x hx).hasFDerivAt.pow 2
    have H : HasFDerivAt f ((x i - π / 2) • (2 • w x ^ (2 - 1)) • fderiv ℝ w x +
        w x ^ 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := h1.mul h2
    simp only [pd]
    rw [H.fderiv, pdW_eq_pd _ _ hx]
    simp only [pd, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    push_cast; ring
  have hG : ContinuousOn (fun x : R3 => w x ^ 2 + 2 * (x i - π / 2) * w x * pdW i w x) cubeQc :=
    (hwc.pow 2).add (((continuousOn_const.mul ((continuous_apply i).continuousOn.sub
      continuousOn_const)).mul hwc).mul hpc)
  have hint : IntegrableOn (pd i f) cubeQ :=
    (integrableOn_cubeQ_of_continuousOn hG).congr_fun (fun x hx => (hpdf x hx).symm)
      isOpen_cubeQ.measurableSet
  have h0 := integral_pd_eq_zero (f := f)
    (((continuous_apply i).continuousOn.sub continuousOn_const).mul (hwc.pow 2))
    (fun x hx => ((differentiableAt_apply i x).sub_const _).mul ((hdx x hx).pow 2)) i hint
    (fun x hx => by simp [f, hb x hx])
  have hlin : ContinuousOn (fun x : R3 => 2 * (x i - π / 2)) cubeQc :=
    continuousOn_const.mul ((continuous_apply i).continuousOn.sub continuousOn_const)
  have hA : IntegrableOn (fun x => w x ^ 2) cubeQ :=
    integrableOn_cubeQ_of_continuousOn (hwc.pow 2)
  have hB : IntegrableOn (fun x : R3 => 2 * (x i - π / 2) * w x * pdW i w x) cubeQ :=
    integrableOn_cubeQ_of_continuousOn ((hlin.mul hwc).mul hpc)
  have hC : IntegrableOn (fun x => w x ^ 2 / 2) cubeQ :=
    integrableOn_cubeQ_of_continuousOn ((hwc.pow 2).div_const 2)
  have hD : IntegrableOn (fun x => π ^ 2 / 2 * pdW i w x ^ 2) cubeQ :=
    integrableOn_cubeQ_of_continuousOn (continuousOn_const.mul (hpc.pow 2))
  rw [setIntegral_congr_fun isOpen_cubeQ.measurableSet hpdf, integral_add hA hB] at h0
  have hle : ∫ x in cubeQ, -(2 * (x i - π / 2) * w x * pdW i w x) ≤
      ∫ x in cubeQ, (w x ^ 2 / 2 + π ^ 2 / 2 * pdW i w x ^ 2) := by
    refine setIntegral_mono_on hB.neg (hC.add hD) isOpen_cubeQ.measurableSet fun x hx => ?_
    have hx' := hx i (mem_univ i)
    have ht : |x i - π / 2| ≤ π / 2 := abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have h1 : -(2 * (x i - π / 2) * w x * pdW i w x) ≤ π * |w x| * |pdW i w x| := by
      have : -(2 * (x i - π / 2) * w x * pdW i w x) ≤ |2 * (x i - π / 2) * w x * pdW i w x| :=
        neg_le_abs _
      refine this.trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg (w x)) (abs_nonneg (pdW i w x)))
      nlinarith [abs_nonneg (w x), abs_nonneg (pdW i w x)]
    have h2 : π * |w x| * |pdW i w x| ≤ w x ^ 2 / 2 + π ^ 2 / 2 * pdW i w x ^ 2 := by
      have := sq_nonneg (|w x| - π * |pdW i w x|)
      nlinarith [sq_abs (w x), sq_abs (pdW i w x)]
    linarith
  rw [integral_neg, integral_add hC hD, integral_div, integral_const_mul] at hle
  linarith

/-! ### Integration by parts, first Green identity -/

/-- **Integration by parts on the cube.** For `w, g ∈ C¹(Q̄)` with `w = 0` on `∂Q`:
`∫_Q w ∂ᵢg = −∫_Q ∂ᵢw g`. (Usable for divergence-form fluxes `g = (A∇u)ᵢ`.) -/
theorem integral_mul_pdW_eq {w g : R3 → ℝ} (hw : ContDiffOn ℝ 1 w cubeQc)
    (hg : ContDiffOn ℝ 1 g cubeQc) (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) (i : Fin 3) :
    ∫ x in cubeQ, w x * pdW i g x = -∫ x in cubeQ, pdW i w x * g x := by
  have hpw : ContinuousOn (pdW i w) cubeQc :=
    (contDiffOn_pdW (n := 0) (by simpa using hw) i).continuousOn
  have hpg : ContinuousOn (pdW i g) cubeQc :=
    (contDiffOn_pdW (n := 0) (by simpa using hg) i).continuousOn
  have hdw : ∀ x ∈ cubeQ, DifferentiableAt ℝ w x := fun x hx =>
    (hw.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
  have hdg : ∀ x ∈ cubeQ, DifferentiableAt ℝ g x := fun x hx =>
    (hg.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
  have hpd : ∀ x ∈ cubeQ, pd i (fun y => w y * g y) x = pdW i w x * g x + w x * pdW i g x := by
    intro x hx
    simp only [pd]
    rw [fderiv_fun_mul (hdw x hx) (hdg x hx), pdW_eq_pd _ _ hx, pdW_eq_pd _ _ hx]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, pd]
    ring
  have hA : IntegrableOn (fun x => pdW i w x * g x) cubeQ :=
    integrableOn_cubeQ_of_continuousOn (hpw.mul hg.continuousOn)
  have hB : IntegrableOn (fun x => w x * pdW i g x) cubeQ :=
    integrableOn_cubeQ_of_continuousOn (hw.continuousOn.mul hpg)
  have h0 := integral_pd_eq_zero (f := fun y => w y * g y) (hw.continuousOn.mul hg.continuousOn)
    (fun x hx => (hdw x hx).mul (hdg x hx)) i
    ((hA.add hB).congr_fun (fun x hx => (hpd x hx).symm) isOpen_cubeQ.measurableSet)
    (fun x hx => by simp [hb x hx])
  rw [setIntegral_congr_fun isOpen_cubeQ.measurableSet hpd, integral_add hA hB] at h0
  linarith

/-- **First Green identity.** `∫_Q |∇w|² = −∫_Q w Δw` for `w ∈ C²(Q̄)` zero on `∂Q`. -/
theorem integral_grad_sq_eq {w : R3 → ℝ} (hw : ContDiffOn ℝ 2 w cubeQc)
    (hb : ∀ x ∈ cubeQc \ cubeQ, w x = 0) :
    ∫ x in cubeQ, ∑ i, pdW i w x ^ 2 = -∫ x in cubeQ, w x * lapW w x := by
  have hw1 : ContDiffOn ℝ 1 w cubeQc := hw.of_le (by norm_num)
  have hg : ∀ i, ContDiffOn ℝ 1 (pdW i w) cubeQc := fun i => contDiffOn_pdW (n := 1) hw i
  have hI : ∀ i, ∫ x in cubeQ, w x * pdW i (pdW i w) x = -∫ x in cubeQ, pdW i w x ^ 2 :=
    fun i => by
      rw [integral_mul_pdW_eq hw1 (hg i) hb i]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); simp; ring
  have hint : ∀ i, IntegrableOn (fun x => w x * pdW i (pdW i w) x) cubeQ := fun i =>
    integrableOn_cubeQ_of_continuousOn (hw.continuousOn.mul
      (contDiffOn_pdW (n := 0) (hg i) i).continuousOn)
  have hint2 : ∀ i, IntegrableOn (fun x => pdW i w x ^ 2) cubeQ := fun i =>
    integrableOn_cubeQ_of_continuousOn ((hg i).continuousOn.pow 2)
  have e : (fun x => w x * lapW w x) = fun x => ∑ i, w x * pdW i (pdW i w) x := by
    funext x; simp [lapW, Finset.mul_sum]
  rw [e, integral_finsetSum _ fun i _ => hint i, integral_finsetSum _ fun i _ => hint2 i]
  simp only [hI, Finset.sum_neg_distrib, neg_neg]

/-- A continuous function, nonnegative on `Q`, with zero integral over `Q`, vanishes on `Q`. -/
theorem eq_zero_of_setIntegral_cubeQ {F : R3 → ℝ} (hFc : ContinuousOn F cubeQc)
    (hnn : ∀ x ∈ cubeQ, 0 ≤ F x) (hI : ∫ x in cubeQ, F x = 0) : ∀ x ∈ cubeQ, F x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < F x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hne)
  have hint : IntegrableOn F cubeQ := integrableOn_cubeQ_of_continuousOn hFc
  have hU : IsOpen (cubeQ ∩ F ⁻¹' Ioi 0) :=
    (hFc.mono cubeQ_subset_cubeQc).isOpen_inter_preimage isOpen_cubeQ isOpen_Ioi
  have hμ : 0 < volume (cubeQ ∩ F ⁻¹' Ioi 0) := hU.measure_pos volume ⟨x₀, hx₀, hpos⟩
  have := (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' isOpen_cubeQ.measurableSet).2 (Filter.Eventually.of_forall hnn)) hint).mpr
    (hμ.trans_le (measure_mono fun x hx => ⟨ne_of_gt hx.2, hx.1⟩))
  linarith

/-! ### The nonlinearity estimate and uniqueness -/

lemma alg_bound (A : Fin 3 → Fin 3 → ℝ) (q U U' : ℝ) (a b : Fin 3 → ℝ) {a₀ m : ℝ}
    (hA : ∀ i j, |A i j| ≤ a₀) (hq : |q| ≤ a₀) (ha : ∀ i, |a i| ≤ m) (hb : ∀ i, |b i| ≤ m)
    (hU : |U| ≤ m) (hU' : |U'| ≤ m) :
    |(U - U') * (((∑ i, ∑ j, A i j * a i * a j) + q * U ^ 2) -
        ((∑ i, ∑ j, A i j * b i * b j) + q * U' ^ 2))| ≤
      a₀ * m * (3 * ∑ i, (a i - b i) ^ 2 + 11 * (U - U') ^ 2) := by
  have ha0 : 0 ≤ a₀ := (abs_nonneg _).trans hq
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hU
  set W := U - U'
  set d : Fin 3 → ℝ := fun i => a i - b i
  have e : (U - U') * (((∑ i, ∑ j, A i j * a i * a j) + q * U ^ 2) -
      ((∑ i, ∑ j, A i j * b i * b j) + q * U' ^ 2)) =
      (∑ i, ∑ j, W * (A i j * (d i * a j + b i * d j))) + W * q * W * (U + U') := by
    simp only [W, d, Fin.sum_univ_three]
    ring
  have hterm : ∀ i j, |W * (A i j * (d i * a j + b i * d j))| ≤
      a₀ * m * (W ^ 2 + (d i ^ 2 + d j ^ 2) / 2) := fun i j => by
    have h1 : |d i * a j + b i * d j| ≤ m * (|d i| + |d j|) := by
      calc |d i * a j + b i * d j| ≤ |d i| * |a j| + |b i| * |d j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |d i| * m + m * |d j| := by
            gcongr
            · exact ha j
            · exact hb i
        _ = m * (|d i| + |d j|) := by ring
    have h2 : |W| * (|d i| + |d j|) ≤ W ^ 2 + (d i ^ 2 + d j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|W| - |d i|), sq_nonneg (|W| - |d j|), sq_abs W, sq_abs (d i),
        sq_abs (d j)]
    rw [abs_mul, abs_mul]
    calc |W| * (|A i j| * |d i * a j + b i * d j|) ≤ |W| * (a₀ * (m * (|d i| + |d j|))) := by
          gcongr
          · exact hA i j
      _ = a₀ * m * (|W| * (|d i| + |d j|)) := by ring
      _ ≤ a₀ * m * (W ^ 2 + (d i ^ 2 + d j ^ 2) / 2) := by gcongr
  have hq' : |W * q * W * (U + U')| ≤ a₀ * m * (2 * W ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul]
    have : |U + U'| ≤ 2 * m := (abs_add_le _ _).trans (by linarith)
    calc |W| * |q| * |W| * |U + U'| ≤ |W| * a₀ * |W| * (2 * m) := by gcongr
      _ = a₀ * m * (2 * W ^ 2) := by rw [← sq_abs W]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hs : |∑ i, ∑ j, W * (A i j * (d i * a j + b i * d j))| ≤
      ∑ i : Fin 3, ∑ j : Fin 3, a₀ * m * (W ^ 2 + (d i ^ 2 + d j ^ 2) / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j))
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, a₀ * m * (W ^ 2 + (d i ^ 2 + d j ^ 2) / 2) =
      a₀ * m * (9 * W ^ 2 + 3 * ∑ i, d i ^ 2) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hsum] at hs
  have : ∑ i, (a i - b i) ^ 2 = ∑ i, d i ^ 2 := rfl
  rw [this]
  nlinarith [mul_nonneg ha0 hm0]

/-- A small solution and its gradient are bounded by `ρ₀ + r₀` in `Q`. -/
theorem small_sol_bounds {P : QGCoeff} {ρ₀ r₀ : ℝ} {v u : R3 → ℝ} (hv : IsEntireHarmonic v)
    (hvρ : C3Le v ρ₀) (hu : IsSmallSol P r₀ v u) {x : R3} (hx : x ∈ cubeQ) :
    |u x| ≤ ρ₀ + r₀ ∧ ∀ i, |pdW i u x| ≤ ρ₀ + r₀ := by
  set z : R3 → ℝ := fun y => u y - v y
  have hzc : ContinuousOn z cubeQc := hu.1.continuousOn.sub hv.1.continuous.continuousOn
  have hzb : ∀ y ∈ cubeQc \ cubeQ, z y = 0 := fun y hy => by simp [z, hu.2.2.1 y hy]
  have hxc := cubeQ_subset_cubeQc hx
  refine ⟨?_, fun i => ?_⟩
  · have h1 := abs_le_of_C3Le hvρ hxc
    have h2 := abs_le_of_xNormLe hzc hzb hu.2.2.2 hxc
    have : u x = v x + z x := by simp [z]
    rw [this]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hdu : DifferentiableAt ℝ u x :=
      (hu.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ v x := hv.1.differentiable (by norm_num) x
    have h1 := abs_pd_le_of_C3Le hvρ hxc i
    have h2 := abs_pd_le_of_xNormLe hzc hzb hu.2.2.2 hx i
    have e : pd i z x = pd i u x - pd i v x := by
      simp only [pd, z]; rw [fderiv_fun_sub hdu hdv]; rfl
    have : pdW i u x = pd i v x + pd i z x := by rw [pdW_eq_pd _ _ hx, e]; ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Uniqueness of small solutions** (review follow-up F5). If
`C_W |M| (ρ₀ + r₀)(3 + 11π²) < 1`, two small solutions for the same coefficients and the same
data `v` (`‖v‖_{C³(Q̄)} ≤ ρ₀`) agree on `Q̄`. -/
theorem isSmallSol_unique {a M : ℝ} (ha : 0 < a) {P : QGCoeff} (hP : QGClass a M P)
    {ρ₀ r₀ : ℝ} (hsmall : CW * |M| * (ρ₀ + r₀) * (3 + 11 * π ^ 2) < 1) {v u u' : R3 → ℝ}
    (hv : IsEntireHarmonic v) (hvρ : C3Le v ρ₀) (hu : IsSmallSol P r₀ v u)
    (hu' : IsSmallSol P r₀ v u') : ∀ x ∈ cubeQc, u x = u' x := by
  set a₀ := CW * |M|
  set m := ρ₀ + r₀
  set w : R3 → ℝ := fun x => u x - u' x
  have hw : ContDiffOn ℝ 2 w cubeQc := hu.1.sub hu'.1
  have hwb : ∀ x ∈ cubeQc \ cubeQ, w x = 0 := fun x hx => by
    simp [w, hu.2.2.1 x hx, hu'.2.2.1 x hx]
  have hpw : ∀ i, ContinuousOn (pdW i w) cubeQc := fun i => continuousOn_pdW hw i
  have hlap : ∀ x ∈ cubeQ, lapW w x = bForm P u x - bForm P u' x := fun x hx => by
    rw [lapW_sub hu.1 hu'.1 hx]; linarith [hu.2.1 x hx, hu'.2.1 x hx]
  have hpt : ∀ x ∈ cubeQ, |w x * lapW w x| ≤ a₀ * m * (3 * ∑ i, pdW i w x ^ 2 + 11 * w x ^ 2) := by
    intro x hx
    obtain ⟨hU, hDu⟩ := small_sol_bounds hv hvρ hu hx
    obtain ⟨hU', hDu'⟩ := small_sol_bounds hv hvρ hu' hx
    have hdw : ∀ i, pdW i w x = pdW i u x - pdW i u' x := fun i => by
      have hdu : DifferentiableAt ℝ u x :=
        (hu.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
      have hdu' : DifferentiableAt ℝ u' x :=
        (hu'.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
      rw [pdW_eq_pd _ _ hx, pdW_eq_pd _ _ hx, pdW_eq_pd _ _ hx]
      simp only [pd, w]; rw [fderiv_fun_sub hdu hdu']; rfl
    have H := alg_bound (fun i j => P.A i j x) (P.q x) (u x) (u' x) (fun i => pdW i u x)
      (fun i => pdW i u' x) (fun i j => abs_entry_le ha (hP.2.1 i j) x) (abs_entry_le ha hP.2.2 x)
      hDu hDu' hU hU'
    rw [hlap x hx]
    simp only [hdw]
    simpa [bForm] using H
  set E := ∫ x in cubeQ, ∑ i, pdW i w x ^ 2
  set Z := ∫ x in cubeQ, w x ^ 2
  have hEc : ContinuousOn (fun x => ∑ i, pdW i w x ^ 2) cubeQc :=
    continuousOn_finsetSum _ fun i _ => (hpw i).pow 2
  have hZc : ContinuousOn (fun x => w x ^ 2) cubeQc := hw.continuousOn.pow 2
  have hE0 : 0 ≤ E := setIntegral_nonneg isOpen_cubeQ.measurableSet fun x _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ0 : 0 ≤ Z := setIntegral_nonneg isOpen_cubeQ.measurableSet fun x _ => sq_nonneg _
  have hm0 : 0 ≤ a₀ * m := by
    have h1 : 0 ≤ m := by
      obtain ⟨hU, -⟩ := small_sol_bounds hv hvρ hu (x := fun _ => π / 2)
        (fun i _ => ⟨by positivity, by linarith [Real.pi_pos]⟩)
      exact (abs_nonneg _).trans hU
    exact mul_nonneg (mul_nonneg CW_nonneg (abs_nonneg _)) h1
  have hG := integral_grad_sq_eq hw hwb
  have hwl : ContinuousOn (fun x => w x * lapW w x) cubeQc :=
    hw.continuousOn.mul (continuousOn_lapW hw)
  have hEle : E ≤ a₀ * m * (3 * E + 11 * Z) := by
    calc E = -∫ x in cubeQ, w x * lapW w x := hG
      _ ≤ ∫ x in cubeQ, |w x * lapW w x| := by
          rw [← integral_neg]
          exact setIntegral_mono_on (integrableOn_cubeQ_of_continuousOn hwl.neg)
            (integrableOn_cubeQ_of_continuousOn hwl.abs) isOpen_cubeQ.measurableSet
            fun x _ => neg_le_abs _
      _ ≤ ∫ x in cubeQ, a₀ * m * (3 * ∑ i, pdW i w x ^ 2 + 11 * w x ^ 2) :=
          setIntegral_mono_on (integrableOn_cubeQ_of_continuousOn hwl.abs)
            (integrableOn_cubeQ_of_continuousOn (continuousOn_const.mul
              ((continuousOn_const.mul hEc).add (continuousOn_const.mul hZc))))
            isOpen_cubeQ.measurableSet hpt
      _ = a₀ * m * (3 * E + 11 * Z) := by
          rw [integral_const_mul, integral_add
            ((integrableOn_cubeQ_of_continuousOn hEc).const_mul 3)
            ((integrableOn_cubeQ_of_continuousOn hZc).const_mul 11), integral_const_mul,
            integral_const_mul]
  have hP0 := poincare_cube (hw.of_le (by norm_num)) hwb 0
  have hZE : Z ≤ π ^ 2 * E := by
    refine hP0.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_cubeQ_of_continuousOn ((hpw 0).pow 2))
      (integrableOn_cubeQ_of_continuousOn hEc) isOpen_cubeQ.measurableSet fun x _ => ?_)
      (by positivity))
    exact Finset.single_le_sum (f := fun i => pdW i w x ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0)
  have hE : E = 0 := by
    have h1 : E ≤ a₀ * m * (3 + 11 * π ^ 2) * E := by
      calc E ≤ a₀ * m * (3 * E + 11 * Z) := hEle
        _ ≤ a₀ * m * (3 * E + 11 * (π ^ 2 * E)) := by gcongr
        _ = a₀ * m * (3 + 11 * π ^ 2) * E := by ring
    have h2 : a₀ * m * (3 + 11 * π ^ 2) < 1 := hsmall
    nlinarith
  have hZ : Z = 0 := le_antisymm (by nlinarith) hZ0
  have hw0 := eq_zero_of_setIntegral_cubeQ hZc (fun x _ => sq_nonneg _) hZ
  intro x hx
  by_cases hQ : x ∈ cubeQ
  · have := hw0 x hQ
    have : w x = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
    simpa [w, sub_eq_zero] using this
  · have := hwb x ⟨hx, hQ⟩
    simpa [w, sub_eq_zero] using this

/-! ### The Neumann maps and the corollary -/

/-- The explicit smallness threshold `1 / (4 (C_W |M| + 1)(3 + 11π²))`. -/
noncomputable def uniqRad (M : ℝ) : ℝ := 1 / (4 * (CW * |M| + 1) * (3 + 11 * π ^ 2))

lemma uniqRad_pos (M : ℝ) : 0 < uniqRad M := by
  have := CW_nonneg; unfold uniqRad; positivity

/-- Below the explicit threshold (`ρ₀, r₀ ≤ uniqRad M`) the uniqueness condition holds. -/
lemma small_of_le_uniqRad {M ρ₀ r₀ : ℝ} (hρ : ρ₀ ≤ uniqRad M) (hr : r₀ ≤ uniqRad M) :
    CW * |M| * (ρ₀ + r₀) * (3 + 11 * π ^ 2) < 1 := by
  have hc : 0 ≤ CW * |M| := mul_nonneg CW_nonneg (abs_nonneg _)
  have hK : 0 < 3 + 11 * π ^ 2 := by positivity
  have hsum : ρ₀ + r₀ ≤ 2 * uniqRad M := by linarith
  have e : CW * |M| * (2 * uniqRad M) * (3 + 11 * π ^ 2) = CW * |M| / (2 * (CW * |M| + 1)) := by
    unfold uniqRad; field_simp; ring
  calc CW * |M| * (ρ₀ + r₀) * (3 + 11 * π ^ 2) ≤ CW * |M| * (2 * uniqRad M) * (3 + 11 * π ^ 2) := by
        gcongr
    _ = CW * |M| / (2 * (CW * |M| + 1)) := e
    _ < 1 := by rw [div_lt_one (by positivity)]; linarith

/-- `faceSq` only sees `f` on `Q̄`. -/
lemma faceSq_congr {f g : R3 → ℝ} (h : ∀ x ∈ cubeQc, f x = g x) : faceSq f = faceSq g := by
  have hp : ∀ i, ∀ x ∈ cubeQc, pdW i f x = pdW i g x := fun i x hx => by
    simp only [pdW]; rw [fderivWithin_congr (fun y hy => h y hy) (h x hx)]
  unfold faceSq
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [hp i _ (insertNth_mem_cubeQc i ⟨le_rfl, Real.pi_pos.le⟩ hy)]
  · refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [hp i _ (insertNth_mem_cubeQc i ⟨Real.pi_pos.le, le_rfl⟩ hy)]

/-- **The Neumann maps are δ-close** (existential form): for every admissible datum `v` there
are small solutions `u₁` (for `P₁`) and `u₂` (for `P₂`) with `‖∂_ν(u₁ − u₂)‖²_{L²(∂Q)} ≤ δ²`. -/
def QGNeumannClose (ρ₀ r₀ δ : ℝ) (P₁ P₂ : QGCoeff) : Prop :=
  ∀ v, IsEntireHarmonic v → C3Le v ρ₀ → ∃ u₁ u₂, IsSmallSol P₁ r₀ v u₁ ∧ IsSmallSol P₂ r₀ v u₂ ∧
    faceSq (fun x => u₁ x - u₂ x) ≤ δ ^ 2

/-- Under the uniqueness condition, δ-close Neumann maps give the frozen data hypothesis. -/
theorem qgDataClose_of_neumannClose {a M : ℝ} (ha : 0 < a) {P₁ P₂ : QGCoeff}
    (h₁ : QGClass a M P₁) (h₂ : QGClass a M P₂) {ρ₀ r₀ δ : ℝ}
    (hsmall : CW * |M| * (ρ₀ + r₀) * (3 + 11 * π ^ 2) < 1)
    (hN : QGNeumannClose ρ₀ r₀ δ P₁ P₂) : QGDataClose ρ₀ r₀ δ P₁ P₂ := by
  intro v hv hvρ u₁ u₂ hu₁ hu₂
  obtain ⟨w₁, w₂, hw₁, hw₂, hle⟩ := hN v hv hvρ
  have e₁ := isSmallSol_unique ha h₁ hsmall hv hvρ hu₁ hw₁
  have e₂ := isSmallSol_unique ha h₂ hsmall hv hvρ hu₂ hw₂
  rw [faceSq_congr (g := fun x => w₁ x - w₂ x) fun x hx => by simp [e₁ x hx, e₂ x hx]]
  exact hle

/-- **The Neumann map is well defined.** For `ρ₀, r₀ ≤ uniqRad M` and `ρ₀ ≤ ρ₁` (the existence
radius of `exists_isSmallSol_C3`, which depends on `a`, `M`, `r₀` and is not explicit), every
admissible datum has a small solution, unique on `Q̄`. -/
theorem existsUnique_smallSol {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ ≤ uniqRad M) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀, ρ₀ ≤ ρ₁ → ρ₀ ≤ uniqRad M → ∀ P : QGCoeff, QGClass a M P →
      ∀ v, IsEntireHarmonic v → C3Le v ρ₀ →
        (∃ u, IsSmallSol P r₀ v u) ∧
        ∀ u u', IsSmallSol P r₀ v u → IsSmallSol P r₀ v u' → ∀ x ∈ cubeQc, u x = u' x := by
  obtain ⟨ρ₁, hρ₁, hex⟩ := exists_isSmallSol_C3 ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, fun ρ₀ h1 h2 P hP v hv hvρ => ⟨hex P hP v hv (c3Le_mono hvρ h1), ?_⟩⟩
  exact fun u u' hu hu' => isSmallSol_unique ha hP (small_of_le_uniqRad h2 hr) hv hvρ hu hu'

/-- **Theorem Q with δ-close Neumann maps** (F5 corollary). For `ρ₀, r₀ ≤ uniqRad M`
(explicit in `M`), δ-close Neumann maps give the same log bound as `quadGradStabThmQ`. -/
theorem quadGradStab_neumannClose (a : ℝ) (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) (hM : 0 < M)
    (ρ₀ r₀ : ℝ) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) (hρ : ρ₀ ≤ uniqRad M) (hr : r₀ ≤ uniqRad M) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → QGNeumannClose ρ₀ r₀ δ P₁ P₂ →
        coeffL2Diff P₁ P₂ ≤ C * Real.log (1 / δ) ^ (-2 : ℝ) := by
  obtain ⟨C, δ₀, hC, hδ₀, hδ₁, H⟩ := quadGradStabThmQ a ha ha2 M hM ρ₀ r₀ hρ₀ hr₀
  exact ⟨C, δ₀, hC, hδ₀, hδ₁, fun P₁ P₂ h₁ h₂ δ hδ hδle hN =>
    H P₁ P₂ h₁ h₂ δ hδ hδle (qgDataClose_of_neumannClose ha h₁ h₂ (small_of_le_uniqRad hρ hr) hN)⟩

end MathlibExt.Analysis.Scattering.QuadGradForward3D
