/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.CapKornFeed3D
public import MathlibExt.Analysis.Scattering.CapToEuclid3D
public import MathlibExt.Analysis.Scattering.CollarAssembly3D
public import MathlibExt.Analysis.Scattering.WeakGradExtend3D

/-!
# A cap's potential as a field of the shell's boundary class (end theorem, `fromCap`)

Bookkeeping for `CapSplit.fromCap`: the `L²_loc` parts of `shellBdry` for the Euclidean field of
a cap potential.

* `L2Loc.of_memLp_measureF`: an `L²(μ_r)` field is `L²_loc` on the chart's region (the density
  is continuous and positive there).
* `L2Loc.of_sq`, `L2Loc.sq`: `L²_loc(U) = L¹_loc(U)` with `‖f‖² ∈ L¹_loc(U)`, on open `U`.
* `L2Loc.comp_inv`: `L²_loc` under a `C¹` change of variables with continuous inverse.

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (L2Loc)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (Vec3C Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ polarCapChart Form3D)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D (HasWeakGradOn)

namespace MathlibExt.Analysis.Scattering.CapFieldBdry3D

variable {W : Type*} [NormedAddCommGroup W]

/-- **An `L²(μ_r)` field is `L²_loc` on the region.** -/
theorem L2Loc.of_memLp_measureF (ch : ScatChart) (r : ℝ) {f : E3 → W}
    (hf : MemLp f 2 (ch.measureF r)) : L2Loc ch.region f := by
  intro K hK hKr
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hwc : ContinuousOn (ch.weight r) K := (ch.contDiffOn_weight r).continuousOn.mono hKr
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hwc
  have hc : 0 < ch.weight r z₀ := Real.rpow_pos_of_pos (ch.x_pos z₀ (hKr hz₀)) _
  set c := ch.weight r z₀
  refine hf.of_measure_le_smul (c := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top ?_
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, smul_apply, ScatChart.measureF, withDensity_apply _ hs,
    smul_eq_mul]
  have hKm := hK.measurableSet
  calc volume (s ∩ K) = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * volume (s ∩ K)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ _ in s ∩ K, ENNReal.ofReal c := by
        rw [setLIntegral_const, mul_comm (ENNReal.ofReal c)]
    _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ z in s ∩ K, (ch.dens r z : ℝ≥0∞) := by
        gcongr 1
        refine setLIntegral_mono' (hs.inter hKm) fun z hz => ?_
        simp only [ScatChart.dens, indicator_of_mem (hKr hz.2)]
        exact ENNReal.ofReal_le_ofReal (hmin hz.2)
    _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ z in s, (ch.dens r z : ℝ≥0∞) := by
        gcongr
        exact inter_subset_left

/-- `L²_loc(U)` from `L¹_loc(U)` and `‖f‖² ∈ L¹_loc(U)`. -/
theorem L2Loc.of_sq {U : Set E3} {f : E3 → W} (hf : LocallyIntegrableOn f U)
    (hf2 : LocallyIntegrableOn (fun z => ‖f z‖ ^ 2) U) : L2Loc U f := fun _ hK hKU =>
  (memLp_two_iff_integrable_sq_norm (hf.integrableOn_compact_subset hKU hK).aestronglyMeasurable).2
    (hf2.integrableOn_compact_subset hKU hK)

/-- `‖f‖² ∈ L¹_loc(U)` for `f ∈ L²_loc(U)`, `U` open. -/
theorem L2Loc.sq {U : Set E3} (hU : IsOpen U) {f : E3 → W} (hf : L2Loc U f) :
    LocallyIntegrableOn (fun z => ‖f z‖ ^ 2) U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  exact (hf K hK hKU).integrable_norm_pow two_ne_zero

/-- `L²_loc(U)` gives `L¹_loc(U)`, `U` open. -/
theorem L2Loc.locallyIntegrableOn {U : Set E3} (hU : IsOpen U) {f : E3 → W} (hf : L2Loc U f) :
    LocallyIntegrableOn f U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf K hK hKU).integrable one_le_two

/-- **`L²_loc` from a pointwise bound** by two `L²_loc` fields with a continuous factor. -/
theorem L2Loc.of_bound {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedAddCommGroup W₂]
    {U : Set E3} {g : E3 → W} (hg : LocallyIntegrableOn g U) {f₁ : E3 → W₁} {f₂ : E3 → W₂}
    (h₁ : L2Loc U f₁) (h₂ : L2Loc U f₂) {c : E3 → ℝ} (hc : ContinuousOn c U)
    (h : ∀ z ∈ U, ‖g z‖ ≤ c z * (‖f₁ z‖ + ‖f₂ z‖)) : L2Loc U g := by
  intro K hK hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  have hs : MemLp (fun z => ‖f₁ z‖ + ‖f₂ z‖) 2 (volume.restrict K) :=
    (h₁ K hK hKU).norm.add (h₂ K hK hKU).norm
  refine hs.of_le_mul (c := C) (hg.integrableOn_compact_subset hKU hK).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hcz : c z ≤ C := (le_abs_self _).trans (by simpa using hC z hz)
  have h0 : 0 ≤ ‖f₁ z‖ + ‖f₂ z‖ := by positivity
  calc ‖g z‖ ≤ c z * (‖f₁ z‖ + ‖f₂ z‖) := h z (hKU hz)
    _ ≤ C * (‖f₁ z‖ + ‖f₂ z‖) := mul_le_mul_of_nonneg_right hcz h0
    _ = C * ‖‖f₁ z‖ + ‖f₂ z‖‖ := by rw [Real.norm_of_nonneg h0]

/-- `L²_loc` from a pointwise bound by a field and a triple of fields. -/
theorem L2Loc.of_bound3 {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedAddCommGroup W₂]
    {U : Set E3} {g : E3 → W} (hg : LocallyIntegrableOn g U) {f : E3 → W₁}
    {D : Fin 3 → E3 → W₂} (hf : L2Loc U f) (hD : ∀ j, L2Loc U (D j)) {c : E3 → ℝ}
    (hc : ContinuousOn c U)
    (h : ∀ z ∈ U, ‖g z‖ ≤ c z * (‖f z‖ + ∑ j, ‖D j z‖)) : L2Loc U g := by
  intro K hK hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  have hs : MemLp (fun z => ‖f z‖ + (‖D 0 z‖ + ‖D 1 z‖ + ‖D 2 z‖)) 2 (volume.restrict K) :=
    (hf K hK hKU).norm.add ((((hD 0) K hK hKU).norm.add ((hD 1) K hK hKU).norm).add
      ((hD 2) K hK hKU).norm)
  refine hs.of_le_mul (c := C) (hg.integrableOn_compact_subset hKU hK).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hcz : c z ≤ C := (le_abs_self _).trans (by simpa using hC z hz)
  have h0 : 0 ≤ ‖f z‖ + (‖D 0 z‖ + ‖D 1 z‖ + ‖D 2 z‖) := by positivity
  calc ‖g z‖ ≤ c z * (‖f z‖ + ∑ j, ‖D j z‖) := h z (hKU hz)
    _ = c z * (‖f z‖ + (‖D 0 z‖ + ‖D 1 z‖ + ‖D 2 z‖)) := by rw [Fin.sum_univ_three]
    _ ≤ C * (‖f z‖ + (‖D 0 z‖ + ‖D 1 z‖ + ‖D 2 z‖)) := mul_le_mul_of_nonneg_right hcz h0
    _ = C * ‖‖f z‖ + (‖D 0 z‖ + ‖D 1 z‖ + ‖D 2 z‖)‖ := by rw [Real.norm_of_nonneg h0]

/-- **`L²_loc` under a change of variables.** -/
theorem L2Loc.comp_inv [NormedSpace ℝ W] {U : Set E3} {Ψ Φ : E3 → E3} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ 1 Ψ U) (hΦΨ : ∀ w ∈ U, Φ (Ψ w) = w) (hΦc : ContinuousOn Φ (Ψ '' U))
    (hUo : IsOpen (Ψ '' U)) {f : E3 → W} (hf : L2Loc U f) :
    L2Loc (Ψ '' U) (fun z => f (Φ z)) :=
  L2Loc.of_sq
    (CapToEuclid3D.locallyIntegrableOn_comp_inv hU hΨ hΦΨ hΦc hUo (L2Loc.locallyIntegrableOn hU hf))
    (CapToEuclid3D.locallyIntegrableOn_comp_inv (f := fun z => ‖f z‖ ^ 2) hU hΨ hΦΨ hΦc hUo
      (L2Loc.sq hU hf))

section Bounds

set_option maxSynthPendingDepth 3

open KillingWeakScatBridge3D (ex conjGrad weakGradCov cf)
open KillingScatFrameBridge3D (covOf)

variable {ch : ScatChart} {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {F : ℝ} {v : E3 → Vec3C}
  {Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ}

theorem norm_covOf_cf_le (z : E3) :
    ‖covOf θ (cf ch F v) z‖ ≤ (∑ j, ‖θ z j‖) * Real.exp (F / ch.x z) * ‖v z‖ := by
  unfold covOf
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, mul_assoc]
  gcongr
  calc ‖cf ch F v z j‖ = Real.exp (F / ch.x z) * ‖v z j‖ := by
        rw [show cf ch F v z j = ((Real.exp (F / ch.x z) : ℝ) : ℂ) * v z j from rfl, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (F / ch.x z) * ‖v z‖ := by gcongr; exact PiLp.norm_apply_le _ _

theorem norm_conjGrad_le (j : Fin 3) (z : E3) :
    ‖conjGrad ch F v Dv j z‖ ≤ (ex ch F z + ‖fderiv ℝ (ex ch F) z‖) * (‖v z‖ + ‖Dv j z‖) := by
  unfold conjGrad
  have he : 0 ≤ ex ch F z := (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg he]
  have h1 : ‖v z j‖ ≤ ‖v z‖ := PiLp.norm_apply_le _ _
  have := norm_nonneg (Dv j z)
  have := norm_nonneg (v z)
  have := norm_nonneg (fderiv ℝ (ex ch F) z)
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (fderiv ℝ (ex ch F) z))]

/-- The factor in `norm_weakGradCov_le`. -/
def gcFactor (ch : ScatChart) (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (F : ℝ) (z : E3) : ℝ :=
  ∑ j, (‖ContinuousLinearMap.smulRightL ℝ E3 ℂ‖ * ‖θ z j‖ *
      (ex ch F z + ‖fderiv ℝ (ex ch F) z‖) +
    ‖(ContinuousLinearMap.smulRightL ℝ E3 ℂ).flip‖ * ex ch F z * ‖fderiv ℝ (fun y => θ y j) z‖)

theorem norm_weakGradCov_le (z : E3) :
    ‖weakGradCov ch θ F v Dv z‖ ≤ gcFactor ch θ F z * (‖v z‖ + ∑ j, ‖Dv j z‖) := by
  unfold weakGradCov gcFactor
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : 0 ≤ ex ch F z := (Real.exp_pos _).le
  have hS : ‖Dv j z‖ ≤ ∑ i, ‖Dv i z‖ :=
    Finset.single_le_sum (f := fun i => ‖Dv i z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hvj : ‖v z j‖ ≤ ‖v z‖ := PiLp.norm_apply_le _ _
  set A := ‖ContinuousLinearMap.smulRightL ℝ E3 ℂ‖
  set B := ‖(ContinuousLinearMap.smulRightL ℝ E3 ℂ).flip‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have t1 : ‖(ContinuousLinearMap.smulRightL ℝ E3 ℂ (θ z j)).comp (conjGrad ch F v Dv j z)‖ ≤
      A * ‖θ z j‖ * ((ex ch F z + ‖fderiv ℝ (ex ch F) z‖) * (‖v z‖ + ∑ i, ‖Dv i z‖)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).le_opNorm _) ?_ (norm_nonneg _)
      (by positivity)
    refine (norm_conjGrad_le j z).trans ?_
    gcongr
  have t2 : ‖((ContinuousLinearMap.smulRightL ℝ E3 ℂ).flip (ex ch F z • v z j)).comp
      (fderiv ℝ (fun y => θ y j) z)‖ ≤
      B * ex ch F z * ‖fderiv ℝ (fun y => θ y j) z‖ * (‖v z‖ + ∑ i, ‖Dv i z‖) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := (ContinuousLinearMap.smulRightL ℝ E3 ℂ).flip.le_opNorm (ex ch F z • v z j)
    rw [norm_smul, Real.norm_of_nonneg he] at h1
    have hS0 : 0 ≤ ∑ i, ‖Dv i z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ B * (ex ch F z * ‖v z j‖) * ‖fderiv ℝ (fun y => θ y j) z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ B * (ex ch F z * (‖v z‖ + ∑ i, ‖Dv i z‖)) * ‖fderiv ℝ (fun y => θ y j) z‖ := by
          gcongr; linarith
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ A * ‖θ z j‖ * ((ex ch F z + ‖fderiv ℝ (ex ch F) z‖) * (‖v z‖ + ∑ i, ‖Dv i z‖)) +
        B * ex ch F z * ‖fderiv ℝ (fun y => θ y j) z‖ * (‖v z‖ + ∑ i, ‖Dv i z‖) :=
        add_le_add t1 t2
    _ = _ := by ring

theorem continuousOn_ex {U : Set E3} (hUr : U ⊆ ch.region) : ContinuousOn (ex ch F) U :=
  (KillingWeakScatBridge3D.contDiffOn_ex F).continuousOn.mono hUr

theorem continuousOn_fderiv_ex {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region) :
    ContinuousOn (fun z => fderiv ℝ (ex ch F) z) U :=
  ((KillingWeakScatBridge3D.contDiffOn_ex F).mono hUr).continuousOn_fderiv_of_isOpen hU
    (by norm_num)

variable {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region)
  (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)

include hU hUr hθc in
/-- **The cap covector `ω = covOf θ (e^{F/x} v)` is `L²_loc`** when `v` is. -/
theorem L2Loc.covOf_cf (hv : L2Loc U v) : L2Loc U (covOf θ (cf ch F v)) := by
  have hvj : ∀ j, LocallyIntegrableOn (fun z => v z j) U := fun j =>
    L2Loc.locallyIntegrableOn hU (GlobalTensorRigidity3D.L2Loc.clm (M := fun _ =>
      ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ : Vec3C →L[ℝ] ℂ))
      continuousOn_const hv)
  have hc : ContinuousOn (fun z => (∑ j, ‖θ z j‖) * Real.exp (F / ch.x z)) U :=
    (continuousOn_finsetSum _ fun j _ => (hθc j).continuousOn.norm).mul (continuousOn_ex hUr)
  refine L2Loc.of_bound (KillingWeakScatBridge3D.locallyIntegrableOn_covOf hU hUr hθc hvj) hv hv
    hc fun z _ => (norm_covOf_cf_le z).trans ?_
  have : 0 ≤ (∑ j, ‖θ z j‖) * Real.exp (F / ch.x z) := by positivity
  nlinarith [norm_nonneg (v z)]

include hU hUr hθc in
/-- **Its weak gradient is `L²_loc`** when `v` and `Dv` are. -/
theorem L2Loc.weakGradCov (hv : L2Loc U v) (hD : ∀ j, L2Loc U (Dv j)) :
    L2Loc U (weakGradCov ch θ F v Dv) := by
  have hvj : ∀ j, LocallyIntegrableOn (fun z => v z j) U := fun j =>
    L2Loc.locallyIntegrableOn hU (GlobalTensorRigidity3D.L2Loc.clm (M := fun _ =>
      ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ : Vec3C →L[ℝ] ℂ))
      continuousOn_const hv)
  have hDl : ∀ j, LocallyIntegrableOn (Dv j) U := fun j => L2Loc.locallyIntegrableOn hU (hD j)
  have hDθ : ∀ j, ContinuousOn (fun z => fderiv ℝ (fun y => θ y j) z) U := fun j =>
    (hθc j).continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hc : ContinuousOn (gcFactor ch θ F) U := by
    unfold gcFactor
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact ((continuousOn_const.mul (hθc j).continuousOn.norm).mul
      ((continuousOn_ex hUr).add (continuousOn_fderiv_ex hU hUr).norm)).add
      ((continuousOn_const.mul (continuousOn_ex hUr)).mul (hDθ j).norm)
  exact L2Loc.of_bound3 (KillingWeakScatBridge3D.locallyIntegrableOn_weakGradCov hU hUr hθc hvj
    hDl) hv hD hc fun z _ => norm_weakGradCov_le z

end Bounds

section Euclid

set_option maxSynthPendingDepth 3

open CapToEuclid3D (eField gradComp IsInvPair)

variable {Ψ Φ : E3 → E3} {H U : Set E3} {ω : E3 → E3 →L[ℝ] ℂ}
  {Gw : E3 → E3 →L[ℝ] E3 →L[ℝ] ℂ}

/-- **The Euclidean field of an `L²_loc` cap covector is `L²_loc`**, both parts. -/
theorem L2Loc.eField (h : IsInvPair Ψ Φ H) (hU : IsOpen U) (hω : L2Loc U ω) (hG : L2Loc U Gw)
    (hadm : UCOnTau3D.AdmE (Ψ '' U) (eField Φ ω Gw)) :
    L2Loc (Ψ '' U) (fun z => (eField Φ ω Gw z).1) ∧
      L2Loc (Ψ '' U) (fun z => (eField Φ ω Gw z).2) := by
  have hUo := h.isOpen_image hU
  have hsub := h.image_subset U
  have hΦc : ContinuousOn Φ (Ψ '' U) := h.smooth_inv.continuousOn.mono hsub
  have hΨU : ContDiffOn ℝ 1 Ψ U := h.smooth.contDiffOn.of_le (by norm_num)
  have hDΦ : ContinuousOn (fderiv ℝ Φ) (Ψ '' U) :=
    (h.smooth_inv.continuousOn_fderiv_of_isOpen h.isOpen (by norm_num)).mono hsub
  have hD2Φ : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ Φ) z) (Ψ '' U) :=
    ((h.smooth_inv.fderiv_of_isOpen h.isOpen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      ).continuousOn_fderiv_of_isOpen h.isOpen le_rfl).mono hsub
  have hω1 := L2Loc.comp_inv hU hΨU (fun w _ => h.left w) hΦc hUo hω
  have hG1 := L2Loc.comp_inv hU hΨU (fun w _ => h.left w) hΦc hUo hG
  refine ⟨L2Loc.of_bound hadm.1 hω1 hω1 hDΦ.norm fun z _ => ?_,
    L2Loc.of_bound hadm.2.1 hG1 hω1 (c := fun z => ‖(ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip‖ *
      ‖fderiv ℝ Φ z‖ * ‖fderiv ℝ Φ z‖ + ‖ContinuousLinearMap.compL ℝ E3 E3 ℂ‖ *
        ‖fderiv ℝ (fderiv ℝ Φ) z‖)
      ((continuousOn_const.mul hDΦ.norm |>.mul hDΦ.norm).add
        (continuousOn_const.mul hD2Φ.norm)) fun z _ => ?_⟩
  · calc ‖(ω (Φ z)).comp (fderiv ℝ Φ z)‖ ≤ ‖ω (Φ z)‖ * ‖fderiv ℝ Φ z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Φ z‖ * (‖ω (Φ z)‖ + ‖ω (Φ z)‖) := by
          nlinarith [norm_nonneg (ω (Φ z)), norm_nonneg (fderiv ℝ Φ z)]
  · set A := ‖(ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip‖
    set B := ‖ContinuousLinearMap.compL ℝ E3 E3 ℂ‖
    set P := fderiv ℝ Φ z
    set Q := fderiv ℝ (fderiv ℝ Φ) z
    have t1 : ‖((ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip P).comp ((Gw (Φ z)).comp P)‖ ≤
        A * ‖P‖ * ‖P‖ * ‖Gw (Φ z)‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := (ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip.le_opNorm P
      have h2 := ContinuousLinearMap.opNorm_comp_le (Gw (Φ z)) P
      calc _ ≤ (A * ‖P‖) * (‖Gw (Φ z)‖ * ‖P‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have t2 : ‖((ContinuousLinearMap.compL ℝ E3 E3 ℂ) (ω (Φ z))).comp Q‖ ≤
        B * ‖ω (Φ z)‖ * ‖Q‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.compL ℝ E3 E3 ℂ).le_opNorm _)
        (norm_nonneg _)
    change ‖gradComp (fun y => ω (Φ y)) (fun y => (Gw (Φ y)).comp (fderiv ℝ Φ y))
      (fderiv ℝ Φ) z‖ ≤ _
    unfold gradComp
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have := norm_nonneg (Gw (Φ z))
    have := norm_nonneg (ω (Φ z))
    have hA : 0 ≤ A * ‖P‖ * ‖P‖ := by positivity
    have hB : 0 ≤ B * ‖Q‖ := by positivity
    nlinarith

end Euclid

section Cap

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- A test field is `L²(μ_q)`, and so is its `dsF`. -/
theorem memLp_testField (ch : ScatChart) (q : ℝ) {w : E3 → Vec3C} (hw : ch.IsTestField w) :
    MemLp w 2 (ch.measureF q) := by
  have hi := ScatKornGlobal3D.integrable_norm ch q hw.1.continuous hw.2.1 hw.2.2
  have h2 := CapKornFeed3D.eLpNorm_measureF_sq ch q hw.1.continuous.aestronglyMeasurable
    (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hw.2.2 h)) hi
  have hlt : eLpNorm w 2 (ch.measureF q) ^ 2 < ∞ := h2 ▸ ENNReal.ofReal_lt_top
  exact (ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero

theorem memLp_dsF_testField (ch : ScatChart) (F q : ℝ) {w : E3 → Vec3C}
    (hw : ch.IsTestField w) : MemLp (ch.dsF F w) 2 (ch.measureF q) := by
  have hw1 : ContDiff ℝ 1 w := hw.1.of_le (by norm_num)
  have hi := ScatKornGlobal3D.integrable_dsF ch F q hw1 hw.2.1 hw.2.2
  have h2 := CapKornFeed3D.eLpNorm_measureF_sq ch q
    (PotentialsDensity3D.continuous_dsF ch F hw1 hw.2.1 hw.2.2).aestronglyMeasurable
    (fun z hz => ch.dsF_eq_zero_of_notMem F fun h => hz (hw.2.2 h)) hi
  have hlt : eLpNorm (ch.dsF F w) 2 (ch.measureF q) ^ 2 < ∞ := h2 ▸ ENNReal.ofReal_lt_top
  exact (ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero

/-- A field with an `L²` distance `< ∞` to a test field is `L²(μ)`. -/
theorem memLp_of_tendsto (ch : ScatChart) (q : ℝ) {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C}
    (hw : ∀ n, ch.IsTestField (w n))
    (ht : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF q)) atTop (𝓝 0)) :
    MemLp v 2 (ch.measureF q) := by
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hwn : MemLp (w n) 2 (ch.measureF q) := memLp_testField ch q (hw n)
  have e : v = w n - (w n - v) := by abel
  rw [memLp_iff, e]
  exact (eLpNorm_sub_le (by norm_num)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hwn, hn.trans ENNReal.one_lt_top⟩)

open PolarChartFrameFacts3D (polarCoframe) in
/-- **The cap potential is weakly differentiable with an `L²_loc` gradient** (fromCap step 2).
On #1686's polar cap chart, inside Korn's collar (`136 (r + η₂ + d r − s₀) ≤ 1`): if test fields
`w n → v₂` and `dsF (w n) → p` in `L²(μ_q)`, then `v₂` has a weak gradient `Dv` on the region, `v₂`
and `Dv` are `L²_loc` there, and `wdsF v₂ Dv = p` a.e. on the region. -/
theorem capPot_weak (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2)
    (hcol : 136 * (rr + η₂ + d * rr - s₀ rr d η) ≤ 1) (F q : ℝ) {w : ℕ → E3 → Vec3C}
    {v₂ : E3 → Vec3C} {p : E3 → Sym6}
    (hw : ∀ n, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField (w n))
    (hvm : AEStronglyMeasurable v₂ volume) (hpm : AEStronglyMeasurable p volume)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).dsF F (w n) - p) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0)) :
    ∃ Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ,
      (∀ j, HasWeakGradOn (fun z => v₂ z j) (Dv j) (polarCapChart O rr d η η₂ Gm hs hGm).region) ∧
      (∀ j, L2Loc (polarCapChart O rr d η η₂ Gm hs hGm).region (Dv j)) ∧
      L2Loc (polarCapChart O rr d η η₂ Gm hs hGm).region v₂ ∧
      ∀ᵐ z ∂volume.restrict (polarCapChart O rr d η η₂ Gm hs hGm).region,
        KillingWeakScatBridge3D.wdsF (polarCapChart O rr d η η₂ Gm hs hGm) F v₂ Dv z = p z := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨C, hC, hK⟩ := CapKornFeed3D.polar_korn_L2 (O := O) (Gm := Gm) (hs := hs) (hGm := hGm)
    hd hr hη₂ hc hcol F q
  have hw2 : ∀ n, ContDiff ℝ 2 (w n) := fun n => (hw n).1.of_le (by norm_num)
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hw n).1.of_le (by norm_num)
  have hθ := PolarChartFrameFacts3D.isCoframe_polarCapChart (O := O) (r := rr) (d := d) (η := η)
    (η₂ := η₂) (G := Gm) (hs := hs) (hG := hGm)
  have hθc : ∀ i, ContinuousOn (fun z => polarCoframe rr d η z i) P.region := fun i =>
    (PolarChartFrameFacts3D.contDiffOn_polarCoframe (n := 1) i).continuousOn
  have hsub : ∀ n m, P.frameD (w n) - P.frameD (w m) = P.frameD (w n - w m) := fun n m =>
    funext fun z => (CollarAssembly3D.frameD_sub (hw1 n) (hw1 m) z).symm
  have hmD : ∀ n, MemLp (P.frameD (w n)) 2 ((P.measureF q).restrict univ) := fun n => by
    rw [Measure.restrict_univ, memLp_iff]
    exact (hK (w n) (hw2 n) (hw n).2.1 (hw n).2.2).trans_lt (ENNReal.mul_lt_top hC.lt_top
      (ENNReal.add_lt_top.2 ⟨memLp_dsF_testField P F q (hw n), memLp_testField P q (hw n)⟩))
  have hKd : ∀ n m, eLpNorm (P.frameD (w n) - P.frameD (w m)) 2 ((P.measureF q).restrict univ) ≤
      C * (eLpNorm (P.dsF F (w n) - P.dsF F (w m)) 2 ((P.measureF q).restrict univ) +
        eLpNorm (w n - w m) 2 ((P.measureF q).restrict univ)) := fun n m => by
    rw [Measure.restrict_univ, hsub, ← CollarAssembly3D.dsF_sub F (hw1 n) (hw1 m) (hw n).2.2
      (hw m).2.2]
    exact hK _ ((hw2 n).sub (hw2 m)) ((hw n).2.1.sub (hw m).2.1)
      ((tsupport_sub _ _).trans (union_subset (hw n).2.2 (hw m).2.2))
  obtain ⟨Dv, G, hG, hDv, hwg, hds⟩ := CapKornFeed3D.korn_closure_L2 (S := univ) (U := P.region)
    P.isOpen_region (subset_univ _) subset_rfl F hθ hθc hw1 hvm hpm hC hmD hKd
    (by simpa using htv) (by simpa using htp)
  rw [Measure.restrict_univ] at hG
  have hGl := L2Loc.of_memLp_measureF P q hG
  refine ⟨Dv, hwg, fun j => ?_, L2Loc.of_memLp_measureF P q (memLp_of_tendsto P q hw htv), hds⟩
  have hGij : ∀ i, L2Loc P.region (fun z => G z i j) := fun i => by
    set L : (Fin 3 → Fin 3 → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℂ) i)
    have h := GlobalTensorRigidity3D.L2Loc.clm (M := fun _ => L) continuousOn_const hGl
    exact h
  have hterm : ∀ i, L2Loc P.region (fun z => (polarCoframe rr d η z i).smulRight (G z i j)) :=
    fun i => GlobalTensorRigidity3D.L2Loc.clm
      (M := fun z => ContinuousLinearMap.smulRightL ℝ E3 ℂ (polarCoframe rr d η z i))
      ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn (hθc i)) (hGij i)
  have e : Dv j = fun z => (polarCoframe rr d η z 0).smulRight (G z 0 j) +
      (polarCoframe rr d η z 1).smulRight (G z 1 j) +
      (polarCoframe rr d η z 2).smulRight (G z 2 j) := funext fun z => by
    rw [hDv j z, Fin.sum_univ_three]
  rw [e]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

open PolarChartFrameFacts3D (polarCoframe) in
open PolarCapScatChart3D (Ψ) in
set_option maxSynthPendingDepth 3 in
/-- **The Euclidean cap field is in the class on the cap image** (fromCap step 3, assembled):
for `w = (v, Dv)` admissible on an open `U` in the region with `v` and `Dv` in `L²_loc(U)`, the
field `capField` is admissible on `Ψ '' U` and both its parts are `L²_loc(Ψ '' U)`. -/
theorem capField_class {U : Set E3} (hU : IsOpen U)
    (hUr : U ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region) {w : E3 → UCOnTau3D.WField}
    (hw : UCOnTau3D.AdmOn U w) (hv : L2Loc U fun z => (w z).1)
    (hD : ∀ j, L2Loc U fun z => (w z).2 j) (F : ℝ) :
    UCOnTau3D.AdmE (Ψ O rr d η '' U) (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w) ∧
      L2Loc (Ψ O rr d η '' U) (fun z => (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w z).1) ∧
      L2Loc (Ψ O rr d η '' U) (fun z => (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w z).2) :=
  by
  have hθc : ∀ i, ContDiffOn ℝ 2 (fun z => polarCoframe rr d η z i) U := fun i =>
    (PolarChartFrameFacts3D.contDiffOn_polarCoframe (O := O) (η₂ := η₂) (G := Gm) (hs := hs)
      (hG := hGm) i).mono hUr
  have hadm := CapToEuclid3D.admE_capField hU hUr hw F
  exact ⟨hadm, L2Loc.eField (CapToEuclid3D.isInvPair_cap hs) hU
    (L2Loc.covOf_cf hU hUr hθc hv) (L2Loc.weakGradCov hU hUr hθc hv hD) hadm⟩

open PolarCapScatChart3D (Ψ) in
set_option maxSynthPendingDepth 3 in
/-- **A cap potential gives a Euclidean field of the class on the cap image** (fromCap steps 2-3):
under `capPot_weak`'s hypotheses, with `Dv` its weak gradient and `w = (v₂, Dv)`, `w` is admissible
on the region, `wdsF v₂ Dv = p` a.e. there, and `capField w` is admissible with `L²_loc` parts on
`Ψ '' region`. -/
theorem capPot_class (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2)
    (hcol : 136 * (rr + η₂ + d * rr - s₀ rr d η) ≤ 1) (F q : ℝ) {w : ℕ → E3 → Vec3C}
    {v₂ : E3 → Vec3C} {p : E3 → Sym6}
    (hw : ∀ n, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField (w n))
    (hvm : AEStronglyMeasurable v₂ volume) (hpm : AEStronglyMeasurable p volume)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).dsF F (w n) - p) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0)) :
    ∃ Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ,
      UCOnTau3D.AdmOn (polarCapChart O rr d η η₂ Gm hs hGm).region
        (fun z => (v₂ z, fun j => Dv j z)) ∧
      (∀ᵐ z ∂volume.restrict (polarCapChart O rr d η η₂ Gm hs hGm).region,
        KillingWeakScatBridge3D.wdsF (polarCapChart O rr d η η₂ Gm hs hGm) F v₂ Dv z = p z) ∧
      UCOnTau3D.AdmE (Ψ O rr d η '' (polarCapChart O rr d η η₂ Gm hs hGm).region)
        (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F fun z => (v₂ z, fun j => Dv j z)) ∧
      L2Loc (Ψ O rr d η '' (polarCapChart O rr d η η₂ Gm hs hGm).region) (fun z =>
        (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F (fun y => (v₂ y, fun j => Dv j y)) z).1) ∧
      L2Loc (Ψ O rr d η '' (polarCapChart O rr d η η₂ Gm hs hGm).region) (fun z =>
        (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F (fun y => (v₂ y, fun j => Dv j y)) z).2) :=
  by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨Dv, hvD, hDL, hvL, hp⟩ :=
    capPot_weak hd hr hη₂ hc hcol F q hw hvm hpm htv htp
  have hU := P.isOpen_region
  have hadm : UCOnTau3D.AdmOn P.region (fun z => (v₂ z, fun j => Dv j z)) := fun j =>
    ⟨L2Loc.locallyIntegrableOn hU (GlobalTensorRigidity3D.L2Loc.clm (M := fun _ =>
      ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ : Vec3C →L[ℝ] ℂ))
      continuousOn_const hvL), L2Loc.locallyIntegrableOn hU (hDL j), hvD j⟩
  exact ⟨Dv, hadm, hp, capField_class hU subset_rfl hadm hvL hDL F⟩

end Cap

section Extend

set_option maxSynthPendingDepth 3

/-! ## Extension by zero of a cut-off field (fromCap step 3b)

A field of the class on an open `V`, cut off by a smooth `χ` with compact support in `V`, is a
field of the class on any `B` (the ball), vanishing off `tsupport χ`. -/

open GlobalTensorRigidity3D (shellBdry cutE shellBdry_cutoff)
open UCOnTau3D (AdmE EField)

/-- A locally integrable field on `V` vanishing off a compact `K ⊆ V` is locally integrable on
every set. -/
theorem locallyIntegrableOn_of_vanish_off {V K : Set E3} (hK : IsCompact K) (hKV : K ⊆ V)
    {f : E3 → W} (hf : LocallyIntegrableOn f V) (h0 : ∀ z ∉ K, f z = 0) (B : Set E3) :
    LocallyIntegrableOn f B :=
  ((hf.integrableOn_compact_subset hKV hK).integrable_of_forall_notMem_eq_zero
    h0).locallyIntegrable.locallyIntegrableOn B

/-- An `L²_loc(V)` field vanishing off a compact `K ⊆ V` is `L²_loc` on every set. -/
theorem L2Loc.of_vanish_off {V K : Set E3} (hK : IsCompact K) (hKV : K ⊆ V) {f : E3 → W}
    (hf : L2Loc V f) (h0 : ∀ z ∉ K, f z = 0) (B : Set E3) : L2Loc B f := by
  intro K' _ _
  have hi : K.indicator f = f := by
    funext z; by_cases hz : z ∈ K
    · exact indicator_of_mem hz f
    · rw [indicator_of_notMem hz, h0 z hz]
  have h : MemLp f 2 volume := by
    have e := hf K hK hKV
    rwa [MemLp, ← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet, hi] at e
  exact h.restrict K'

/-- **The class from a field vanishing off a compact.** -/
theorem shellBdry_of_vanish_off {M V K : Set E3} (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) (hKM : K ⊆ M) {u : E3 → EField} (h0 : ∀ z ∉ K, u z = 0) (hu : AdmE V u)
    (l1 : L2Loc V fun z => (u z).1) (l2 : L2Loc V fun z => (u z).2) (B : Set E3) :
    shellBdry M B u := by
  have h1 : ∀ z ∉ K, (u z).1 = 0 := fun z hz => by simp [h0 z hz]
  have h2 : ∀ z ∉ K, (u z).2 = 0 := fun z hz => by simp [h0 z hz]
  refine ⟨ae_of_all _ fun z hz => h0 z fun h => hz (hKM h), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact locallyIntegrableOn_of_vanish_off hK hKV hu.1 h1 B
  · exact locallyIntegrableOn_of_vanish_off hK hKV hu.2.1 h2 B
  · exact WeakGradExtend3D.HasWeakGradOn.of_vanish_off hV hK hKV h1 h2 hu.2.2 B
  · exact L2Loc.of_vanish_off hK hKV l1 h1 B
  · exact L2Loc.of_vanish_off hK hKV l2 h2 B

/-- **The cut-off field, extended by zero, is in the class on any `B`.** `χ` is `C¹` with
compact support inside the open `V` and inside `M`; `u` is in the class on `V`. -/
theorem shellBdry_cutE_extend {M V : Set E3} (hV : IsOpen V) {χ : E3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V) (hχM : tsupport χ ⊆ M)
    {u : E3 → EField} (hu : AdmE V u) (l1 : L2Loc V fun z => (u z).1)
    (l2 : L2Loc V fun z => (u z).2) (B : Set E3) : shellBdry M B (cutE χ u) := by
  obtain ⟨-, hc, c1, c2⟩ :=
    shellBdry_cutoff (M := univ) hV hχ.contDiffOn ⟨ae_of_all _ fun z hz => absurd trivial hz,
      hu, l1, l2⟩
  refine shellBdry_of_vanish_off hV hχc hχV hχM (fun z hz => ?_) hc c1 c2 B
  have h1 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h2 : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  simp [cutE, h1, h2]

end Extend

section Read

/-! ## Reading a Euclidean tensor in the cap's pushed frame (fromCap step 3c)

`frameRead g p` is the symmetric tensor `g` at `Ψ p` read on the pushed frame `DΨ Vᵢ`. If the
cap's weak `d^s` of `w` equals `e^{-F/x}` times this reading at `p`, then `g = d^s` of the
Euclidean cap field at `Ψ p`, in the standard basis (`dsE`). This is the identity `fromCap` needs
on its piece, once `toCap` is the frame reading cut to `M ∩ region`. -/

set_option maxSynthPendingDepth 3

open PolarCapScatChart3D (Ψ frame e)
open UCOnTau3D (WField wds edsE)
open ScatTensorDefs3D (toSym6 unsym)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- The real-bilinear, complex-valued form of a symmetric tensor `s`:
`(a, b) ↦ Σₖₗ aₖ bₗ unsym s k l`. -/
def symBil (s : Sym6) : E3 →L[ℝ] E3 →L[ℝ] ℂ :=
  ∑ k, ∑ l, (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).smulRight
    ((EuclideanSpace.proj l : E3 →L[ℝ] ℝ).smulRight (unsym s k l))

theorem symBil_apply (s : Sym6) (a b : E3) :
    symBil s a b = ∑ k, ∑ l, (a k * b l) • unsym s k l := by
  simp only [symBil]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_apply, Complex.real_smul,
    Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem symBil_symm (s : Sym6) (a b : E3) : symBil s a b = symBil s b a := by
  rw [symBil_apply, symBil_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ScatTensorDefs3D.unsym_symm s k l, mul_comm]

theorem symBil_e (s : Sym6) (k l : Fin 3) : symBil s (e k) (e l) = unsym s k l := by
  rw [symBil_apply]
  simp [PolarCapScatChart3D.e_apply]

/-- `toSym6 ∘ unsym = id`. -/
theorem toSym6_unsym (s : Sym6) : toSym6 (unsym s) = s := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext k
  fin_cases k <;> simp [toSym6, unsym, ScatTensorDefs3D.symIdx, ScatTensorDefs3D.symCoef, h2,
    mul_div_cancel₀]

/-- **The frame reading** of a tensor field `g` at `p`: `g(Ψ p)` on `(DΨ Vᵢ, DΨ Vⱼ)`. -/
def frameRead (O : E3 ≃ₗᵢ[ℝ] E3) (rr d η : ℝ) (g : E3 → Sym6) (p : E3) : Sym6 :=
  toSym6 fun i j => symBil (g (Ψ O rr d η p)) (fderiv ℝ (Ψ O rr d η) p (frame rr d η p i))
    (fderiv ℝ (Ψ O rr d η) p (frame rr d η p j))

/-- **`g = d^s u` at `Ψ p` from the frame identity at `p`.** -/
theorem ds_of_frameRead (F : ℝ) (w : E3 → WField) (g : E3 → Sym6) {p : E3}
    (hp : p ∈ (polarCapChart O rr d η η₂ Gm hs hGm).region)
    (h : wds (polarCapChart O rr d η η₂ Gm hs hGm) F w p =
      LocalInjectivity3D.conjDown (polarCapChart O rr d η η₂ Gm hs hGm) F
        (frameRead O rr d η g) p) :
    g (Ψ O rr d η p) =
      GlobalTensorRigidity3D.dsE Gm (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w)
        (Ψ O rr d η p) := by
  set ch := polarCapChart O rr d η η₂ Gm hs hGm
  set E := CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w
  set z := Ψ O rr d η p
  set P := fderiv ℝ (Ψ O rr d η) p
  set S := symBil (g z)
  -- the two readings agree on the pushed frame
  have hfr : ∀ i j, edsE (CapToEuclid3D.chrMap Gm) E z (P (frame rr d η p i))
      (P (frame rr d η p j)) = (2 : ℝ) • S (P (frame rr d η p i)) (P (frame rr d η p j)) := by
    rw [CapToEuclid3D.wds_eq_edsE F w hp, LocalInjectivity3D.conjDown, frameRead] at h
    have hx : ((Real.exp (-F / ch.x p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have h' := smul_right_injective _ hx h
    intro i j
    have hT1 : ∀ a b : Fin 3, edsE (CapToEuclid3D.chrMap Gm) E z (P (frame rr d η p a))
        (P (frame rr d η p b)) / 2 = edsE (CapToEuclid3D.chrMap Gm) E z (P (frame rr d η p b))
        (P (frame rr d η p a)) / 2 := fun a b => by
      rw [CapToEuclid3D.edsE_capField_frame F w hp, CapToEuclid3D.edsE_capField_frame F w hp,
        KillingWeakScatBridge3D.wdsym_symm]
    have hT2 : ∀ a b : Fin 3, S (P (frame rr d η p a)) (P (frame rr d η p b)) =
        S (P (frame rr d η p b)) (P (frame rr d η p a)) := fun a b => symBil_symm _ _ _
    have e1 := ScatTensorDefs3D.unsym_toSym6 hT1 i j
    have e2 := ScatTensorDefs3D.unsym_toSym6 hT2 i j
    rw [h', e2] at e1
    rw [Complex.real_smul, e1]; push_cast; ring
  -- spread to every pair of directions (the pushed frame spans)
  have hinv := CapToEuclid3D.isInvPair_cap (O := O) (η := η) hs
  set Q := fderiv ℝ (PolarCapScatChart3D.Φ O rr d η) z
  have hPQ : ∀ u, P (Q u) = u := fun u => by
    have := hinv.fderiv_comp_inv (hinv.mapsTo p) u
    rwa [hinv.left p] at this
  set Kb : E3 →L[ℝ] E3 →L[ℝ] ℂ := (E z).2 + (E z).2.flip -
    (2 : ℝ) • ((ContinuousLinearMap.compL ℝ E3 E3 ℂ (E z).1).comp (CapToEuclid3D.chrMap Gm z))
  have hK : ∀ a b, Kb a b = edsE (CapToEuclid3D.chrMap Gm) E z a b := fun a b => by
    simp only [Kb, edsE, sub_apply, add_apply,
      ContinuousLinearMap.flip_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, Complex.real_smul]
    push_cast; ring
  set Dm : E3 →L[ℝ] E3 →L[ℝ] ℂ := Kb - (2 : ℝ) • S
  have hD0 : ∀ i j, Dm (P (frame rr d η p i)) (P (frame rr d η p j)) = 0 := fun i j => by
    simp only [Dm, sub_apply, smul_apply, hK, hfr i j,
      sub_self]
  set B : E3 →L[ℝ] E3 →L[ℝ] ℂ := ((ContinuousLinearMap.compL ℝ E3 E3 ℂ).flip P).comp (Dm.comp P)
  have hB : ∀ a b, B a b = Dm (P a) (P b) := fun a b => rfl
  have hall : ∀ a b, edsE (CapToEuclid3D.chrMap Gm) E z a b = (2 : ℝ) • S a b := by
    intro a b
    have h := PolarChartFrameFacts3D.isCoframe_polarCapChart.bilin_expand hp B (Q a) (Q b)
    rw [hB, hPQ, hPQ] at h
    have h0 : Dm a b = 0 := by
      rw [h]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hB]
      change _ • Dm (P (frame rr d η p i)) (P (frame rr d η p j)) = _
      rw [hD0 i j, smul_zero]
    have := h0
    simp only [Dm, sub_apply, smul_apply, hK,
      sub_eq_zero] at this
    exact this
  -- read off the standard components
  have hc : (fun i j => edsE (ShellGlobalChart3D.chrBil Gm) E z (e i) (e j) / 2) = unsym (g z) := by
    funext i j
    change edsE (CapToEuclid3D.chrMap Gm) E z (e i) (e j) / 2 = _
    rw [hall, symBil_e, Complex.real_smul]; push_cast; ring
  rw [GlobalTensorRigidity3D.dsE, hc, toSym6_unsym]

/-- **`g = d^s u` almost everywhere on the cap image**, from the frame identity a.e. on `U`. -/
theorem ds_of_frameRead_ae {U : Set E3}
    (hUr : U ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region) (F : ℝ) (w : E3 → WField)
    (g : E3 → Sym6)
    (h : ∀ᵐ p, p ∈ U → wds (polarCapChart O rr d η η₂ Gm hs hGm) F w p =
      LocalInjectivity3D.conjDown (polarCapChart O rr d η η₂ Gm hs hGm) F
        (frameRead O rr d η g) p) :
    ∀ᵐ z, z ∈ Ψ O rr d η '' U → g z =
      GlobalTensorRigidity3D.dsE Gm (CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w) z := by
  rw [ae_iff] at h ⊢
  have hN := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((PolarCapScatChart3D.contDiff_Ψ (O := O) (r := rr) (d := d) (η := η)
      (n := 1)).differentiable one_ne_zero).differentiableOn h
  refine measure_mono_null (fun z hz => ?_) hN
  simp only [Set.mem_ofPred_eq, not_imp] at hz
  obtain ⟨⟨p, hpU, rfl⟩, hne⟩ := hz
  refine ⟨p, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, not_imp]
  exact ⟨hpU, fun h0 => hne (ds_of_frameRead F w g (hUr hpU) h0)⟩

/-- **The ray integrand of a frame reading** (A10 per cap, frame algebra): pairing `symPair a`
with `frameRead g p` is `g(Ψ p)` on the pushed velocity `DΨ(Σ aᵢ Vᵢ)`, twice. -/
theorem inner_symPair_frameRead (g : E3 → Sym6) (p a : E3) :
    inner ℂ (ScatTensorDefs3D.symPair a) (frameRead O rr d η g p) =
      symBil (g (Ψ O rr d η p)) (fderiv ℝ (Ψ O rr d η) p (∑ i, a i • frame rr d η p i))
        (fderiv ℝ (Ψ O rr d η) p (∑ i, a i • frame rr d η p i)) := by
  have hsym : ∀ i j, symBil (g (Ψ O rr d η p)) (fderiv ℝ (Ψ O rr d η) p (frame rr d η p i))
      (fderiv ℝ (Ψ O rr d η) p (frame rr d η p j)) = symBil (g (Ψ O rr d η p))
      (fderiv ℝ (Ψ O rr d η) p (frame rr d η p j)) (fderiv ℝ (Ψ O rr d η) p (frame rr d η p i)) :=
    fun i j => symBil_symm _ _ _
  rw [ScatTensorDefs3D.symPair, ScatTensorDefs3D.inner_toSym6 _ (fun i j => by rw [mul_comm]),
    frameRead]
  simp only [ScatTensorDefs3D.unsym_toSym6 hsym, map_sum, map_smul,
    sum_apply, smul_apply, Complex.real_smul,
    Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  ring

end Read

section FromCap

/-! ## Assembling `fromCap` for one cap (fromCap step 4)

`capRead c g` is the frame reading of `g` cut to `c.M ∩ region` (the proposed `toCap`). From
`CapPot c F (capRead c g)` and a `C¹` cutoff `χ` with compact support in the cap image, `u = χ ·
capField (v₂, Dv)` is a field of the ball's class, `g = d^s u` a.e. on a piece where `χ = 1`, and
`u = 0` a.e. on the part of the piece in the image of the cap's collar (`v₂ = 0` there, so its
weak gradient is `0` there too). -/

set_option maxSynthPendingDepth 3

open PolarCapScatChart3D (Ψ Φ)
open UCOnTau3D (WField wds edsE AdmE EField)
open GlobalTensorRigidity3D (shellBdry cutE)
open KillingWeakScatBridge3D (weakGradCov conjGrad)
open KillingScatFrameBridge3D (covOf)

/-- An a.e. statement on the region for `μ_r` holds a.e. on the region for Lebesgue measure
(the density is positive there). -/
theorem ae_volume_of_ae_measureF (ch : ScatChart) (r : ℝ) {Q : E3 → Prop}
    (h : ∀ᵐ z ∂(ch.measureF r).restrict ch.region, Q z) :
    ∀ᵐ z ∂volume.restrict ch.region, Q z := by
  have hreg := ch.isOpen_region.measurableSet
  have hac : volume.restrict ch.region ≪ (ch.measureF r).restrict ch.region := by
    rw [ScatChart.measureF, restrict_withDensity hreg]
    refine withDensity_absolutelyContinuous'
      (ch.measurable_dens r).coe_nnreal_ennreal.aemeasurable ?_
    filter_upwards [ae_restrict_mem hreg] with z hz
    simp only [ScatChart.dens, indicator_of_mem hz, ne_eq, ENNReal.coe_eq_zero,
      Real.toNNReal_eq_zero, not_le]
    exact ch.weight_pos r hz
  exact hac.ae_le h

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- The Euclidean cap field vanishes at `z` when the cap field and its gradient vanish at
`Φ z`. -/
theorem capField_eq_zero (F : ℝ) (w : E3 → WField) {z : E3} (hv : (w (Φ O rr d η z)).1 = 0)
    (hD : ∀ j, (w (Φ O rr d η z)).2 j = 0) :
    CapToEuclid3D.capField O rr d η η₂ Gm hs hGm F w z = 0 := by
  have h1 : covOf (PolarChartFrameFacts3D.polarCoframe rr d η)
      (KillingWeakScatBridge3D.cf (polarCapChart O rr d η η₂ Gm hs hGm) F fun y => (w y).1)
      (Φ O rr d η z) = 0 := by
    simp [covOf, hv]
  have h2 : weakGradCov (polarCapChart O rr d η η₂ Gm hs hGm)
      (PolarChartFrameFacts3D.polarCoframe rr d η) F (fun y => (w y).1)
      (fun j y => (w y).2 j) (Φ O rr d η z) = 0 := by
    simp [weakGradCov, conjGrad, hv, hD]
  simp only [CapToEuclid3D.capField, CapToEuclid3D.eField, CapToEuclid3D.gradComp, h1, h2]
  ext <;> simp

/-- **The proposed `toCap`**: the frame reading of `g` on the cap, cut to `c.M ∩ region`. -/
def capRead {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K)
    (g : E3 → Sym6) : E3 → Sym6 :=
  (c.M ∩ c.ch.region).indicator (frameRead c.O c.rr c.d c.η g)

theorem capRead_supp {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K)
    (g : E3 → Sym6) {z : E3} (hz : z ∉ c.M ∩ c.ch.region) : capRead c g z = 0 :=
  indicator_of_notMem hz _

/-- **`fromCap` for one cap.** Korn's collar conditions on the chart, a cap potential of the
frame reading `capRead c g`, and a `C¹` cutoff `χ` with compact support in the cap image give a
field `u` of the class `shellBdry Mset B`, with `g = d^s u` a.e. on a `piece` (inside the image
of the region, `χ = 1` near it) and `u = 0` a.e. on `Col ∩ piece`, when `Col ∩ piece` and
`supp χ \ Mset` lie in the image of the cap's collar. The piece may reach into the collar image
(above the level, REVIEW_REMAINING_INPUTS R1) where `g = 0`: there `u = 0` too, so `g = d^s u`. -/
theorem fromCap_cap {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K)
    (F : ℝ) (g : E3 → Sym6) (hd : 0 < c.d) (hr : 0 < c.rr) (hη₂ : 0 ≤ K.l₂ * c.η)
    (hc : (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2)
    (hcol : 136 * (c.rr + K.l₂ * c.η + c.d * c.rr - s₀ c.rr c.d c.η) ≤ 1)
    (hpot : GlobalTensorRigidity3D.CapPot c F (capRead c g))
    {Mset B piece Col : Set E3} {χ : E3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ Ψ c.O c.rr c.d c.η '' c.ch.region)
    (hoffM : ∀ᵐ z ∂volume, z ∈ tsupport χ \ Mset → z ∈ Ψ c.O c.rr c.d c.η '' c.collar)
    (hpiece : piece ⊆ Ψ c.O c.rr c.d c.η '' c.ch.region)
    (hχ1 : ∀ z ∈ piece, χ =ᶠ[𝓝 z] fun _ => 1)
    (hColP : Col ∩ piece ⊆ Ψ c.O c.rr c.d c.η '' c.collar)
    (hg0 : ∀ᵐ z ∂volume, z ∈ Ψ c.O c.rr c.d c.η '' c.collar → g z = 0) :
    ∃ u, shellBdry Mset B u ∧ (∀ᵐ z ∂volume, z ∈ piece → g z = GlobalTensorRigidity3D.dsE c.G u z)
      ∧ ∀ᵐ z ∂volume, z ∈ Col ∩ piece → u z = 0 := by
  obtain ⟨w, v₂, p, hw, hvm, hpm, htv, htp, hp, hcz⟩ := hpot
  obtain ⟨Dv, hadm, hwds, hA, hL1, hL2⟩ := capPot_class (O := c.O) (Gm := c.G) (hs := c.s₀_pos)
    (hGm := c.mem.metric) hd hr hη₂ hc hcol F K.r hw hvm hpm htv htp
  have hinv := CapToEuclid3D.isInvPair_cap (O := c.O) (r := c.rr) (d := c.d) (η := c.η) c.s₀_pos
  have hreg : IsOpen c.ch.region := c.ch.isOpen_region
  have hV : IsOpen (Ψ c.O c.rr c.d c.η '' c.ch.region) := hinv.isOpen_image hreg
  set E := CapToEuclid3D.capField c.O c.rr c.d c.η (K.l₂ * c.η) c.G c.s₀_pos c.mem.metric F
    fun z => (v₂ z, fun j => Dv j z) with hEdef
  -- the collar: open, in the region; `v₂ = 0` and so `Dv = 0` there
  have hMc : IsClosed c.M := isClosed_le (continuous_norm.comp
    (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous) continuous_const
  have hcolO : IsOpen c.collar := hreg.sdiff hMc
  have hcolsub : c.collar ⊆ c.ch.region := sdiff_subset
  have hv0 : ∀ᵐ z ∂volume, z ∈ c.collar → v₂ z = 0 :=
    (ae_restrict_iff' hcolO.measurableSet).1 hcz
  have hD0 : ∀ j, ∀ᵐ z ∂volume, z ∈ c.collar → Dv j z = 0 := fun j =>
    WeakGradExtend3D.HasWeakGradOn.ae_zero_of_ae_zero (hadm j).2.2 hcolO hcolsub
      ((hadm j).2.1.mono_set hcolsub) (hv0.mono fun z hz hzc => by simp [hz hzc])
  have hE0 : ∀ᵐ z ∂volume, z ∈ Ψ c.O c.rr c.d c.η '' c.collar → E z = 0 := by
    have hgood : ∀ᵐ q ∂volume, q ∈ c.collar → v₂ q = 0 ∧ ∀ j, Dv j q = 0 := by
      filter_upwards [hv0, ae_all_iff.2 hD0] with q h1 h2 hq
      exact ⟨h1 hq, fun j => h2 j hq⟩
    rw [ae_iff] at hgood ⊢
    have hN := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((PolarCapScatChart3D.contDiff_Ψ (O := c.O) (r := c.rr) (d := c.d) (η := c.η)
        (n := 1)).differentiable one_ne_zero).differentiableOn hgood
    refine measure_mono_null (fun z hz => ?_) hN
    simp only [Set.mem_ofPred_eq, not_imp] at hz
    obtain ⟨⟨q, hq, rfl⟩, hne⟩ := hz
    refine ⟨q, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, not_imp]
    refine ⟨hq, fun h => hne ?_⟩
    obtain ⟨h1, h2⟩ := h
    exact capField_eq_zero F _ (by simp only [hinv.left q]; exact h1)
      (fun j => by simp only [hinv.left q]; exact h2 j)
  -- the cut field
  have hzero_off : ∀ z ∉ tsupport χ, cutE χ E z = 0 := fun z hz => by
    have h1 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have h2 : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport ℝ hz
    simp [cutE, h1, h2]
  refine ⟨cutE χ E, ?_, ?_, ?_⟩
  · obtain ⟨-, hc', c1, c2⟩ := GlobalTensorRigidity3D.shellBdry_cutoff (M := univ) hV
      hχ.contDiffOn ⟨ae_of_all _ fun z hz => absurd trivial hz, hA, hL1, hL2⟩
    have hb := shellBdry_of_vanish_off (M := univ) hV hχc hχV (subset_univ _) hzero_off hc' c1 c2 B
    refine ⟨?_, hb.2⟩
    filter_upwards [hE0, hoffM] with z hz ho hzM
    by_cases ht : z ∈ tsupport χ
    · simp [cutE, hz (ho ⟨ht, hzM⟩)]
    · exact hzero_off z ht
  · have hfr : ∀ᵐ q ∂volume, q ∈ c.M ∩ c.ch.region →
        wds c.ch F (fun z => (v₂ z, fun j => Dv j z)) q =
          LocalInjectivity3D.conjDown c.ch F (frameRead c.O c.rr c.d c.η g) q := by
      filter_upwards [(ae_restrict_iff' hreg.measurableSet).1 hwds,
        (ae_restrict_iff' hreg.measurableSet).1 (ae_volume_of_ae_measureF c.ch K.r hp)]
        with q h1 h2 hq
      change KillingWeakScatBridge3D.wdsF (polarCapChart c.O c.rr c.d c.η (K.l₂ * c.η) c.G
        c.s₀_pos c.mem.metric) F v₂ Dv q = _
      rw [h1 hq.2, h2 hq.2]
      simp only [LocalInjectivity3D.conjDown, capRead, indicator_of_mem hq]
    have hds := ds_of_frameRead_ae (O := c.O) (Gm := c.G) (hs := c.s₀_pos) (hGm := c.mem.metric)
      (η₂ := K.l₂ * c.η) inter_subset_right F _ g hfr
    filter_upwards [hds, hg0, hE0] with z hz hg hE hzp
    by_cases hm : z ∈ Ψ c.O c.rr c.d c.η '' (c.M ∩ c.ch.region)
    swap
    · -- the collar part of the piece: `g = 0` and the cut field vanishes at `z`
      have hcol : z ∈ Ψ c.O c.rr c.d c.η '' c.collar := by
        obtain ⟨q, hq, rfl⟩ := hpiece hzp
        refine ⟨q, ⟨hq, fun hqM => hm ⟨q, ⟨hqM, hq⟩, rfl⟩⟩, rfl⟩
      have hu0 : cutE χ E z = (fun _ => (0 : EField)) z := by simp [cutE, hE hcol]
      rw [hg hcol, GlobalTensorRigidity3D.dsE_congr_pt (w := fun _ => (0 : EField)) _ hu0]
      simp [GlobalTensorRigidity3D.dsE, UCOnTau3D.edsE, ScatTensorDefs3D.toSym6]
      rfl
    rw [hz hm]
    refine GlobalTensorRigidity3D.dsE_congr_pt _ ?_
    have h1 : χ z = 1 := (hχ1 z hzp).self_of_nhds
    have h2 : fderiv ℝ χ z = 0 := by rw [(hχ1 z hzp).fderiv_eq]; exact fderiv_const_apply _
    simp only [cutE, h1, h2, one_smul, ContinuousLinearMap.zero_smulRight, add_zero]
    rfl
  · filter_upwards [hE0] with z hz hzC
    simp [cutE, hz (hColP hzC)]

/-- **The geometric facts of one cap** that `fromCap` needs, beyond the cap potential: Korn's
collar conditions on the chart, the chart's metric is the shell's `G`, and a `C¹` cutoff with
compact support in the cap image, equal to `1` near the `piece`, whose support leaves `Mset` only
inside the image of the collar; the piece lies in the image of the region, its part in the
level set `Col` lies in the image of the cap's collar, and the collar image lies in `Col` (with
`Col := Ω_σ` the layer step gives `g = 0` there; REVIEW_REMAINING_INPUTS R1), or off `Mset`
(where `g = 0` too: caps at the top level `R₀` serve the levels `σ > R₀`). The support condition
is a.e., so the sphere `‖z‖ = R₀`, which `Mset` may miss, costs nothing. -/
def CapGeom {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K) (G : Form3D)
    (Mset piece Col : Set E3) : Prop :=
  0 < c.d ∧ 0 < c.rr ∧ 0 ≤ K.l₂ * c.η ∧
    (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2 ∧
    136 * (c.rr + K.l₂ * c.η + c.d * c.rr - s₀ c.rr c.d c.η) ≤ 1 ∧ c.G = G ∧
    ∃ χ : E3 → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ψ c.O c.rr c.d c.η '' c.ch.region ∧
      (∀ᵐ z ∂volume, z ∈ tsupport χ \ Mset → z ∈ Ψ c.O c.rr c.d c.η '' c.collar) ∧
      piece ⊆ Ψ c.O c.rr c.d c.η '' c.ch.region ∧ (∀ z ∈ piece, χ =ᶠ[𝓝 z] fun _ => 1) ∧
      Col ∩ piece ⊆ Ψ c.O c.rr c.d c.η '' c.collar ∧ Ψ c.O c.rr c.d c.η '' c.collar ⊆ Col ∪ Msetᶜ

/-- **`CapSplit.fromCap` from the caps' geometry**, with `toCap := capRead`: the field's exact
statement (anchor `Ω_σ ∩ piece`, REVIEW_REMAINING_INPUTS R1), for any caps and pieces satisfying
`CapGeom` with the level set `Col := Ω_σ`. -/
theorem fromCap_of_geom {ι : Type*} {R : ℝ} {G : Form3D} (D : GlobalTensorRigidity3D.ShellData R G)
    {Kof : (ι → ℝ) → LocalInjectivity3D.ChartClass}
    (caps : ∀ m, ℝ → ℝ → Set (LocalInjectivity3D.ChartAt (Kof m)))
    (piece : ∀ m, LocalInjectivity3D.ChartAt (Kof m) → Set E3)
    (hgeom : ∀ m η σ, ∀ c ∈ caps m η σ, CapGeom c G D.Mset (piece m c)
      (TensorLayerStripping3D.Omega (UCOnTau3D.shellXt R) σ)) :
    ∀ m η σ (g : E3 → Sym6), (∀ᵐ z ∂volume, z ∉ D.Mset → g z = 0) →
      (∀ᵐ z ∂volume, z ∈ TensorLayerStripping3D.Omega (UCOnTau3D.shellXt R) σ → g z = 0) →
      ∀ c ∈ caps m η σ, ∀ F, GlobalTensorRigidity3D.CapPot c F (capRead c g) →
      ∃ u, D.bdry u ∧ (∀ᵐ z ∂volume, z ∈ piece m c → g z = D.ds u z) ∧
        ∀ᵐ z ∂volume, z ∈ TensorLayerStripping3D.Omega (UCOnTau3D.shellXt R) σ ∩ piece m c →
          u z = 0 := by
  intro m η σ g hMz hΩ c hc F hpot
  obtain ⟨hd, hr, hη₂, hcc, hcol, hG, χ, hχ, hχc, hχV, hoffM, hpiece, hχ1, hColP, hcolΩ⟩ :=
    hgeom m η σ c hc
  obtain ⟨u, hu, hds, hz⟩ := fromCap_cap c F g hd hr hη₂ hcc hcol hpot (B := Metric.ball 0 R)
    hχ hχc hχV hoffM hpiece hχ1 hColP (by
      filter_upwards [hMz, hΩ] with z h1 h2 hz
      rcases hcolΩ hz with h | h
      · exact h2 h
      · exact h1 h)
  refine ⟨u, hu, ?_, hz⟩
  change ∀ᵐ z ∂volume, z ∈ piece m c → g z = GlobalTensorRigidity3D.dsE G u z
  rw [← hG]
  exact hds

/-- **The cap height below which Korn's collar conditions hold for every chart of the class**:
`η ≤ 1`, `136 (1 + l₂) η ≤ 1`, and `(2 (l₂ + 2) r_hi + l₂² + 1) η ≤ m₄`. -/
def ηKorn (K : LocalInjectivity3D.ChartClass) : ℝ :=
  min 1 (min (1 / (136 * (1 + K.l₂))) (K.m₄ / (2 * (K.l₂ + 2) * K.rhi + K.l₂ ^ 2 + 1)))

theorem ηKorn_pos (K : LocalInjectivity3D.ChartClass) : 0 < ηKorn K := by
  have hl := K.l₂_pos
  have hr : 0 < K.rhi := K.rlo_pos.trans_le K.rlo_le
  refine lt_min one_pos (lt_min (by positivity) (div_pos K.m₄_pos (by positivity)))

/-- **Korn's collar conditions for a chart of the class at height `η ≤ ηKorn K`** (the chart part
of `CapGeom`): `s₀ = (1 + d) r − η`, so `136 (r + l₂ η + d r − s₀) = 136 (1 + l₂) η`, and the
`hc` margin is `hcLim r d − 2 (1 + d + l₂) r η + (1 − l₂²) η² ≥ m₄ − (A − 1) η > 0`. -/
theorem chartAt_korn {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K)
    (hη : c.η ≤ ηKorn K) :
    0 < c.d ∧ 0 < c.rr ∧ 0 ≤ K.l₂ * c.η ∧
      (c.rr + K.l₂ * c.η) ^ 2 < s₀ c.rr c.d c.η ^ 2 + c.d ^ 2 * c.rr ^ 2 ∧
      136 * (c.rr + K.l₂ * c.η + c.d * c.rr - s₀ c.rr c.d c.η) ≤ 1 := by
  have hd := c.mem.d_pos
  have hd1 := c.mem.d_le_one
  have hr := c.mem.rr_pos
  have hrh : c.rr ≤ K.rhi := c.mem.rr_mem.2
  have hl := K.l₂_pos
  have he := c.η_pos
  have hm := c.mem.hc_margin
  have hm4 := K.m₄_pos
  have h1 : c.η ≤ 1 := hη.trans (min_le_left _ _)
  have h2 : c.η ≤ 1 / (136 * (1 + K.l₂)) := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : c.η ≤ K.m₄ / (2 * (K.l₂ + 2) * K.rhi + K.l₂ ^ 2 + 1) :=
    hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrhi : 0 < K.rhi := hr.trans_le hrh
  have hA : 0 < 2 * (K.l₂ + 2) * K.rhi + K.l₂ ^ 2 + 1 := by positivity
  have h3' : (2 * (K.l₂ + 2) * K.rhi + K.l₂ ^ 2 + 1) * c.η ≤ K.m₄ := by
    rw [le_div_iff₀ hA] at h3; linarith
  have h2' : 136 * (1 + K.l₂) * c.η ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  refine ⟨hd, hr, by positivity, ?_, ?_⟩
  · simp only [s₀]
    simp only [TensorChartClass3D.ChartClass.hcLim] at hm
    have e1 : (1 + c.d + K.l₂) * c.rr * c.η ≤ (2 + K.l₂) * K.rhi * c.η := by
      apply mul_le_mul_of_nonneg_right _ he.le
      exact mul_le_mul (by linarith) hrh hr.le (by linarith)
    have e2 : K.l₂ ^ 2 * c.η ^ 2 ≤ K.l₂ ^ 2 * c.η := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    nlinarith [sq_nonneg c.η]
  · simp only [s₀]
    nlinarith

end FromCap

end MathlibExt.Analysis.Scattering.CapFieldBdry3D
