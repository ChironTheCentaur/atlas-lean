/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeOpTrue3D

/-!
# Affine changes of coordinates and Fourier multipliers on `L²(ℝ³)` (rung 4f-A, overlap, step 1)

Box `k`'s scattering coordinates are an affine image `x ↦ A x + b` of box `j`'s. To compare the
box-`k` multiplier `⟨D_k⟩⁻³` with the box-`j` one, both have to act in the same coordinates. This
file proves, on all of `L²(ℝ³)`, the conjugation identity

  `m(D) (f ∘ T) = (m(Aᵀ D) f) ∘ T`,   `T x = A x + b`,   i.e.   `U⁻¹ m(D) U = m(Aᵀ D)`,

for every bounded measurable symbol `m`, where `U f = f ∘ T` and `Aᵀ` is the adjoint of `A`.
Translations only contribute a unimodular phase on the Fourier side, which cancels.

## Main results

* `compAff A b hA`: `U f = f ∘ (A · + b)` as a continuous linear map on `L²` (`det A ≠ 0`), with
  `compAff_ae` and the exact norm `norm_compAff` (`‖U f‖ = |det A|^{-1/2} ‖f‖`).
* `fourier_comp_aff`: for `f ∈ L¹`, `𝓕 (f ∘ T)(ν) = |det A|⁻¹ e(⟨A⁻¹ b, ν⟩) 𝓕 f ((A⁻¹)ᵀ ν)`.
* `fourier_compAff`: the same identity for the `L²` Fourier transform, on all of `L²` (by density
  of Schwartz functions; both sides are continuous).
* `mOp m`: the Fourier multiplier `𝓕⁻¹ m 𝓕` on `L²` (`GaugeOpTrue3D.pOp F K = mOp (msym F K)`).
* `mOp_compAff` (**the conjugation identity**): `mOp m (U f) = U (mOp (m ∘ Aᵀ) f)`.

As far as we know nothing here is new: it is the classical behaviour of Fourier multipliers under
affine maps, written for Mathlib's `L²` Fourier transform.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (IsBdd mulF mulF_ae norm_mulF_le pOp)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (fourier_toLp_ae_eq)
open MeasureTheory Real Filter FourierTransform
open scoped ENNReal RealInnerProductSpace

local notation "L2" => Lp (α := E3) ℂ 2 (volume : Measure E3)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## The affine map and its image measure -/

/-- `T x = A x + b`. -/
def aff (A : E3 →L[ℝ] E3) (b : E3) : E3 → E3 := fun x => A x + b

/-- `|det A|⁻¹` as a measure factor. -/
def jac (A : E3 →L[ℝ] E3) : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (A : E3 →ₗ[ℝ] E3))⁻¹|

theorem jac_ne_top (A : E3 →L[ℝ] E3) : jac A ≠ ∞ := ENNReal.ofReal_ne_top

theorem measurable_aff (A : E3 →L[ℝ] E3) (b : E3) : Measurable (aff A b) :=
  (A.continuous.add continuous_const).measurable

theorem map_aff {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3) :
    Measure.map (aff A b) volume = jac A • (volume : Measure E3) := by
  have e : aff A b = (fun y => y + b) ∘ (A : E3 → E3) := rfl
  rw [e, ← Measure.map_map (measurable_add_const b) A.continuous.measurable]
  have h1 : Measure.map (A : E3 → E3) volume = jac A • (volume : Measure E3) :=
    MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume hA
  rw [h1, Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const b).aemeasurable

theorem qmp_aff {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3) :
    QuasiMeasurePreserving (aff A b) volume volume :=
  ⟨(measurable_aff A b).aemeasurable, by rw [map_aff hA b]; exact Measure.smul_absolutelyContinuous⟩

theorem memLp_comp_aff {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    {g : E3 → ℂ} (hg : MemLp g 2 volume) : MemLp (fun x => g (aff A b x)) 2 volume := by
  have : MemLp g 2 (Measure.map (aff A b) volume) := by
    rw [map_aff hA b]; exact hg.smul_measure (jac_ne_top A)
  exact this.comp_of_map (measurable_aff A b).aemeasurable

theorem eLpNorm_comp_aff {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    {g : E3 → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => g (aff A b x)) 2 volume = jac A ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  have hm : AEStronglyMeasurable g (Measure.map (aff A b) volume) := by
    rw [map_aff hA b]; exact hg.smul_measure _
  have := eLpNorm_map_measure hm (measurable_aff A b).aemeasurable (p := 2)
  rw [show (fun x => g (aff A b x)) = g ∘ aff A b from rfl, ← this, map_aff hA b,
    eLpNorm_smul_measure_of_ne_top (by norm_num)]
  · simp [smul_eq_mul]
  exact hg

/-! ## `U f = f ∘ T` on `L²` -/

/-- `U f = f ∘ T` on `L²`, as a linear map. -/
def compAffₗ {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3) :
    L2 →ₗ[ℂ] L2 where
  toFun f := (memLp_comp_aff hA b (Lp.memLp f)).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_comp_aff hA b (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_comp_aff hA b (Lp.memLp f)).toLp _)
        ((memLp_comp_aff hA b (Lp.memLp g)).toLp _),
      (memLp_comp_aff hA b (Lp.memLp f)).coeFn_toLp,
      (memLp_comp_aff hA b (Lp.memLp g)).coeFn_toLp,
      QuasiMeasurePreserving.ae_eq_comp (qmp_aff hA b) (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    exact h5
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_comp_aff hA b (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_comp_aff hA b (Lp.memLp f)).toLp _),
      (memLp_comp_aff hA b (Lp.memLp f)).coeFn_toLp,
      QuasiMeasurePreserving.ae_eq_comp (qmp_aff hA b) (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    exact h4

theorem compAffₗ_ae {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    (f : L2) : (compAffₗ hA b f : E3 → ℂ) =ᵐ[volume] fun x => f (A x + b) :=
  (memLp_comp_aff hA b (Lp.memLp f)).coeFn_toLp

theorem norm_compAffₗ {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    (f : L2) : ‖compAffₗ hA b f‖ = (jac A).toReal ^ (1 / 2 : ℝ) * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm (((memLp_comp_aff hA b (Lp.memLp f)).toLp _ : L2) : E3 → ℂ) 2 volume).toReal = _
  rw [eLpNorm_congr_ae (memLp_comp_aff hA b (Lp.memLp f)).coeFn_toLp,
    eLpNorm_comp_aff hA b (Lp.aestronglyMeasurable f), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow]

/-- `U f = f ∘ T` on `L²`, as a continuous linear map. -/
def compAff {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3) :
    L2 →L[ℂ] L2 :=
  (compAffₗ hA b).mkContinuous ((jac A).toReal ^ (1 / 2 : ℝ)) fun f =>
    (norm_compAffₗ hA b f).le

theorem compAff_ae {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    (f : L2) : (compAff hA b f : E3 → ℂ) =ᵐ[volume] fun x => f (A x + b) :=
  compAffₗ_ae hA b f

/-- **`U` scales the `L²` norm by `|det A|^{-1/2}`.** -/
theorem norm_compAff {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    (f : L2) : ‖compAff hA b f‖ = (jac A).toReal ^ (1 / 2 : ℝ) * ‖f‖ :=
  norm_compAffₗ hA b f

/-- `U` is determined by its a.e. representative. -/
theorem compAff_eq_of_ae {A : E3 →L[ℝ] E3} (hA : LinearMap.det (A : E3 →ₗ[ℝ] E3) ≠ 0) (b : E3)
    {f : L2} {g : E3 → ℂ} (hg : MemLp g 2 volume) (hfg : (f : E3 → ℂ) =ᵐ[volume] g) :
    compAff hA b f = (memLp_comp_aff hA b hg).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [compAff_ae hA b f, (memLp_comp_aff hA b hg).coeFn_toLp,
    QuasiMeasurePreserving.ae_eq_comp (qmp_aff hA b) hfg] with x h1 h2 h3
  rw [h1, h2]; exact h3

/-! ## The Fourier integral of `f ∘ T` -/

/-- The inverse-transpose `(A⁻¹)ᵀ`. -/
def invT (A : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3 := ContinuousLinearMap.adjoint (A.symm : E3 →L[ℝ] E3)

theorem adjoint_comp_invT (A : E3 ≃L[ℝ] E3) :
    (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3)).comp (invT A) =
      ContinuousLinearMap.id ℝ E3 := by
  rw [invT, ← ContinuousLinearMap.adjoint_comp]
  have : (A.symm : E3 →L[ℝ] E3).comp (A : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 := by
    ext x; simp
  rw [this]; exact ContinuousLinearMap.adjoint_id

theorem invT_comp_adjoint (A : E3 ≃L[ℝ] E3) :
    (invT A).comp (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3)) =
      ContinuousLinearMap.id ℝ E3 := by
  rw [invT, ← ContinuousLinearMap.adjoint_comp]
  have : (A : E3 →L[ℝ] E3).comp (A.symm : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 := by
    ext x; simp
  rw [this]; exact ContinuousLinearMap.adjoint_id

theorem det_ne_zero_equiv (A : E3 ≃L[ℝ] E3) :
    LinearMap.det ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ≠ 0 := by
  have h : ((A.symm : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3).comp ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
      LinearMap.id := by ext x; simp
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, mul_zero, LinearMap.det_id] at this
  exact zero_ne_one this

theorem det_invT_ne_zero (A : E3 ≃L[ℝ] E3) :
    LinearMap.det ((invT A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ≠ 0 := by
  have h := congrArg (fun T : E3 →L[ℝ] E3 => LinearMap.det (T : E3 →ₗ[ℝ] E3)) (invT_comp_adjoint A)
  simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h
  have hc : (((invT A).comp (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3)) : E3 →L[ℝ] E3) :
      E3 →ₗ[ℝ] E3) = ((invT A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3).comp
        ((ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := rfl
  rw [hc, LinearMap.det_comp] at h
  intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h

/-- The phase `e(⟨A⁻¹ b, ν⟩)` produced by the translation. -/
def phase (A : E3 ≃L[ℝ] E3) (b : E3) (ν : E3) : ℂ := (𝐞 (⟪A.symm b, ν⟫) : ℂ)

theorem continuous_phase (A : E3 ≃L[ℝ] E3) (b : E3) : Continuous (phase A b) := by
  unfold phase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

theorem norm_phase (A : E3 ≃L[ℝ] E3) (b : E3) (ν : E3) : ‖phase A b ν‖ = 1 := by
  simp [phase]

theorem isBdd_phase (A : E3 ≃L[ℝ] E3) (b : E3) : IsBdd (phase A b) :=
  ⟨(continuous_phase A b).aestronglyMeasurable, 1, fun ν => (norm_phase A b ν).le⟩

/-- **Fourier transform of `f ∘ T`.** For integrable `f`,
`𝓕 (f ∘ T)(ν) = |det A|⁻¹ e(⟨A⁻¹ b, ν⟩) 𝓕 f ((A⁻¹)ᵀ ν)`. -/
theorem fourier_comp_aff (A : E3 ≃L[ℝ] E3) (b : E3) {f : E3 → ℂ} (hf : Integrable f)
    (ν : E3) :
    𝓕 (fun x => f (A x + b)) ν =
      ((jac (A : E3 →L[ℝ] E3)).toReal : ℂ) * phase A b ν * 𝓕 f (invT A ν) := by
  have hA := det_ne_zero_equiv A
  set h : E3 → ℂ := fun y => (𝐞 (-⟪A.symm (y - b), ν⟫) : ℂ) * f y with hh
  have hcomp : (fun x => (𝐞 (-⟪x, ν⟫) : ℂ) * f (A x + b)) = h ∘ aff (A : E3 →L[ℝ] E3) b := by
    ext x; simp [hh, aff]
  have hm : AEStronglyMeasurable h (Measure.map (aff (A : E3 →L[ℝ] E3) b) volume) := by
    rw [map_aff hA b]
    refine (AEStronglyMeasurable.mul ?_ hf.aestronglyMeasurable).smul_measure _
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (by fun_prop))).aestronglyMeasurable
  have key : ∀ y, h y = phase A b ν * ((𝐞 (-⟪y, invT A ν⟫) : ℂ) * f y) := by
    intro y
    have hi : ⟪A.symm (y - b), ν⟫ = ⟪y, invT A ν⟫ - ⟪A.symm b, ν⟫ := by
      rw [invT, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left]
      rfl
    rw [hh]
    simp only [hi, phase]
    rw [show -(⟪y, invT A ν⟫ - ⟪A.symm b, ν⟫) = ⟪A.symm b, ν⟫ + -⟪y, invT A ν⟫ by ring,
      AddChar.map_add_eq_mul]
    push_cast; ring
  have hL : 𝓕 (fun x => f (A x + b)) ν = ∫ x, (𝐞 (-⟪x, ν⟫) : ℂ) * f (A x + b) := by
    rw [Real.fourier_eq]; congr 1
  have hR : 𝓕 f (invT A ν) = ∫ y, (𝐞 (-⟪y, invT A ν⟫) : ℂ) * f y := by
    rw [Real.fourier_eq]; congr 1
  rw [hL, hR, hcomp]
  have hI : ∫ x, (h ∘ aff (A : E3 →L[ℝ] E3) b) x =
      ∫ y, h y ∂(Measure.map (aff (A : E3 →L[ℝ] E3) b) volume) :=
    (integral_map (measurable_aff _ b).aemeasurable hm).symm
  rw [hI, map_aff hA b, integral_smul_measure, Complex.real_smul]
  simp only [key]
  rw [integral_const_mul]
  ring

/-! ## On all of `L²` -/

/-- The Fourier-side operator `V g = |det A|⁻¹ e(⟨A⁻¹b, ·⟩) g((A⁻¹)ᵀ ·)`. -/
def fourierSide (A : E3 ≃L[ℝ] E3) (b : E3) : L2 →L[ℂ] L2 :=
  ((jac (A : E3 →L[ℝ] E3)).toReal : ℂ) • ((mulF (phase A b)).comp (compAff (det_invT_ne_zero A) 0))

theorem fourierSide_ae (A : E3 ≃L[ℝ] E3) (b : E3) (g : L2) :
    (fourierSide A b g : E3 → ℂ) =ᵐ[volume]
      fun ν => ((jac (A : E3 →L[ℝ] E3)).toReal : ℂ) * phase A b ν * g (invT A ν) := by
  rw [fourierSide, smul_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_smul ((jac (A : E3 →L[ℝ] E3)).toReal : ℂ)
      (mulF (phase A b) (compAff (det_invT_ne_zero A) 0 g)),
    mulF_ae (isBdd_phase A b) (compAff (det_invT_ne_zero A) 0 g),
    compAff_ae (det_invT_ne_zero A) 0 g] with ν h1 h2 h3
  rw [h1, Pi.smul_apply, h2, h3, add_zero, smul_eq_mul]; ring

/-- **The `L²` Fourier transform of `f ∘ T`**, on all of `L²`:
`𝓕₂ (U f) = |det A|⁻¹ e(⟨A⁻¹b, ·⟩) (𝓕₂ f)((A⁻¹)ᵀ ·)`. -/
theorem fourier_compAff (A : E3 ≃L[ℝ] E3) (b : E3) (f : L2) :
    𝓕₂ (compAff (det_ne_zero_equiv A) b f) = fourierSide A b (𝓕₂ f) := by
  have hA := det_ne_zero_equiv A
  set P : L2 → Prop := fun f => 𝓕₂ (compAff hA b f) = fourierSide A b (𝓕₂ f) with hP
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (E := E3) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) f ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (𝓕₂).continuous.comp (compAff hA b).continuous
    · exact (fourierSide A b).continuous.comp (𝓕₂).continuous
  · intro φ
    simp only [hP, SchwartzMap.toLpCLM_apply]
    have hφ2 : MemLp (φ : E3 → ℂ) 2 volume := φ.memLp 2 volume
    have hg2 := memLp_comp_aff hA b hφ2
    have hg1 : Integrable (fun x => (φ : E3 → ℂ) (aff (A : E3 →L[ℝ] E3) b x)) := by
      have : Integrable (φ : E3 → ℂ) (Measure.map (aff (A : E3 →L[ℝ] E3) b) volume) := by
        rw [map_aff hA b]; exact φ.integrable.smul_measure (jac_ne_top _)
      exact this.comp_measurable (measurable_aff _ b)
    have e1 : compAff hA b (φ.toLp 2) = hg2.toLp _ :=
      compAff_eq_of_ae hA b hφ2 (φ.coeFn_toLp 2 volume)
    rw [e1]
    refine Lp.ext ?_
    have l1 := fourier_toLp_ae_eq hg1 hg2
    have hFφ : 𝓕₂ (φ.toLp 2) = (𝓕 φ).toLp 2 := SchwartzMap.toLp_fourier_eq φ
    filter_upwards [l1, fourierSide_ae A b (𝓕₂ (φ.toLp 2)),
      QuasiMeasurePreserving.ae_eq_comp (qmp_aff (det_invT_ne_zero A) 0)
        (show ((𝓕₂ (φ.toLp 2) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 (φ : E3 → ℂ) by
          rw [hFφ]
          filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with ν hν
          rw [hν, SchwartzMap.fourier_coe])] with ν h1 h2 h3
    have h1' : ((𝓕₂ (hg2.toLp _) : L2) : E3 → ℂ) ν = _ := h1
    rw [h1', h2]
    have h3' : ((𝓕₂ (φ.toLp 2) : L2) : E3 → ℂ) (invT A ν) = 𝓕 (φ : E3 → ℂ) (invT A ν) := by
      simpa [aff] using h3
    rw [h3']
    exact fourier_comp_aff A b φ.integrable ν

/-! ## Fourier multipliers and the conjugation identity -/

/-- The Fourier multiplier `𝓕⁻¹ m 𝓕` on `L²`. -/
def mOp (m : E3 → ℂ) : L2 →L[ℂ] L2 :=
  (((𝓕₂).symm.toContinuousLinearEquiv : L2 ≃L[ℂ] L2) : L2 →L[ℂ] L2).comp
    ((mulF m).comp (((𝓕₂).toContinuousLinearEquiv : L2 ≃L[ℂ] L2) : L2 →L[ℂ] L2))

theorem mOp_apply (m : E3 → ℂ) (v : L2) : mOp m v = (𝓕₂).symm (mulF m (𝓕₂ v)) := rfl

/-- `GaugeOpTrue3D.pOp` is the multiplier with symbol `msym`. -/
theorem pOp_eq_mOp (F : ℝ) (K : List (Fin 3)) :
    pOp F K = mOp (MathlibExt.Analysis.Scattering.GaugeOpTrue3D.msym F K) := rfl

theorem fourier_mOp_ae {m : E3 → ℂ} (hm : IsBdd m) (v : L2) :
    (𝓕₂ (mOp m v) : E3 → ℂ) =ᵐ[volume] fun ν => m ν * (𝓕₂ v : E3 → ℂ) ν := by
  rw [mOp_apply, LinearIsometryEquiv.apply_symm_apply]; exact mulF_ae hm _

/-- The symbol `m ∘ Aᵀ` is bounded and measurable when `m` is. -/
theorem isBdd_comp_adjoint {m : E3 → ℂ} (hm : IsBdd m) (A : E3 ≃L[ℝ] E3) :
    IsBdd fun ν => m (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) ν) := by
  obtain ⟨hm1, K, hK⟩ := hm
  refine ⟨?_, K, fun ν => hK _⟩
  have hd : LinearMap.det ((ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) : E3 →L[ℝ] E3) :
      E3 →ₗ[ℝ] E3) ≠ 0 := by
    have h := congrArg (fun T : E3 →L[ℝ] E3 => LinearMap.det (T : E3 →ₗ[ℝ] E3))
      (adjoint_comp_invT A)
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h
    have hc : (((ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3)).comp (invT A) : E3 →L[ℝ] E3) :
        E3 →ₗ[ℝ] E3) = ((ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) : E3 →L[ℝ] E3) :
          E3 →ₗ[ℝ] E3).comp ((invT A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := rfl
    rw [hc, LinearMap.det_comp] at h
    intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  have := hm1.comp_quasiMeasurePreserving (qmp_aff hd 0)
  have e : (fun ν => m (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) ν)) =
      m ∘ aff (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3)) 0 := by
    funext ν; simp [aff]
  rw [e]; exact this

/-- **The conjugation identity** `U⁻¹ m(D) U = m(Aᵀ D)` on `L²`: for every bounded measurable
symbol `m` and every `f ∈ L²`, `m(D)(f ∘ T) = (m(Aᵀ D) f) ∘ T`, `T x = A x + b`. -/
theorem mOp_compAff {m : E3 → ℂ} (hm : IsBdd m) (A : E3 ≃L[ℝ] E3) (b : E3) (f : L2) :
    mOp m (compAff (det_ne_zero_equiv A) b f) =
      compAff (det_ne_zero_equiv A) b
        (mOp (fun ν => m (ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) ν)) f) := by
  have hm' := isBdd_comp_adjoint hm A
  apply (𝓕₂).injective
  refine Lp.ext ?_
  have hU := fourier_compAff A b f
  have h1 := fourier_mOp_ae hm (compAff (det_ne_zero_equiv A) b f)
  rw [hU] at h1
  rw [fourier_compAff A b]
  filter_upwards [h1,
    fourierSide_ae A b (𝓕₂ (mOp (fun ν => m (ContinuousLinearMap.adjoint
      (A : E3 →L[ℝ] E3) ν)) f)),
    fourierSide_ae A b (𝓕₂ f),
    QuasiMeasurePreserving.ae_eq_comp (qmp_aff (det_invT_ne_zero A) 0)
      (fourier_mOp_ae hm' f)] with ν h1 h2 h3 h4
  rw [h1, h2, h3]
  have h4' := h4
  simp only [Function.comp_apply, aff, add_zero] at h4'
  rw [h4']
  have hid : ContinuousLinearMap.adjoint (A : E3 →L[ℝ] E3) (invT A ν) = ν := by
    have := congrArg (fun T : E3 →L[ℝ] E3 => T ν) (adjoint_comp_invT A)
    simpa using this
  rw [hid]; ring

end MathlibExt.Analysis.Scattering.ScatBoxCoordChange3D
