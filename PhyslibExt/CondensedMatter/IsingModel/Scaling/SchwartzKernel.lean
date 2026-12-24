/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Schwartz Functions through a Square Integrable Kernel

Let `V` be a finite-dimensional real inner product space and `ρ x = (1 + ‖x‖²)^(dim V + 1)`. There
are a continuous linear map `J` from the Schwartz space `𝓢(V, ℝ)` to the Hilbert space
`H = L²(V, ℂ)` and a square integrable `κ : V → H` with

  `⟪κ x, J f⟫ = ρ x * f x`   for all `f` and `x` (`inner_kernel_jmap`).

So evaluation at a point factors through a Hilbert space with a kernel that is square integrable in
the point, even after multiplication by a polynomial weight: a concrete form of the nuclearity of
the Schwartz space. Explicitly `J f = ρ 𝓕(ρ² f)` and `κ x (ξ) = ρ(x)⁻¹ ρ(ξ)⁻¹ e^{-2πi⟨ξ, x⟩}`; the
identity is Fourier inversion.
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open MeasureTheory Filter Topology SchwartzMap FourierTransform Module
open scoped InnerProductSpace ENNReal

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The weight `(1 + ‖x‖²)^(dim V + 1)`. -/
noncomputable def wt (x : V) : ℝ := (1 + ‖x‖ ^ 2) ^ (finrank ℝ V + 1)

variable {V}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma one_le_wt (x : V) : 1 ≤ wt V x := one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma wt_pos (x : V) : 0 < wt V x := one_pos.trans_le (one_le_wt x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_wt : Continuous (wt V) := by unfold wt; fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma hasTemperateGrowth_wt : (wt V).HasTemperateGrowth :=
  ((Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq V)).pow _

lemma integrable_inv_wt : Integrable fun x : V => (wt V x)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume)
    (r := 2 * (finrank ℝ V + 1 : ℕ)) (by push_cast; linarith [(finrank ℝ V).cast_nonneg (α := ℝ)])
  refine h.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [neg_div, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_neg (by positivity),
    Real.rpow_natCast, wt]

lemma memLp_inv_wt : MemLp (fun x : V => (wt V x)⁻¹) 2 := by
  refine (memLp_two_iff_integrable_sq (continuous_wt.inv₀
    fun x => (wt_pos x).ne').aestronglyMeasurable).mpr (integrable_inv_wt.mono'
      ((continuous_wt.inv₀ fun x => (wt_pos x).ne').pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_))
  have h0 : 0 < (wt V x)⁻¹ := inv_pos.mpr (wt_pos x)
  have h1 : (wt V x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_wt x)
  change ‖(wt V x)⁻¹ ^ 2‖ ≤ (wt V x)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

/-- The plane wave damped by the weight, `ξ ↦ ρ(ξ)⁻¹ e^{-2πi⟨ξ, x⟩}`. -/
noncomputable def wave (x ξ : V) : ℂ :=
  ((wt V ξ)⁻¹ : ℝ) * Complex.exp (((-(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_wave (x ξ : V) : ‖wave x ξ‖ = (wt V ξ)⁻¹ := by
  rw [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (wt_pos ξ).le)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_wave : Continuous fun p : V × V => wave p.1 p.2 := by
  unfold wave
  refine (Complex.continuous_ofReal.comp ((continuous_wt.comp continuous_snd).inv₀
    fun p => (wt_pos _).ne')).mul ?_
  fun_prop

lemma memLp_wave (x : V) : MemLp (wave x) 2 :=
  memLp_inv_wt.mono (continuous_wave.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [norm_wave, Real.norm_of_nonneg (inv_nonneg.mpr (wt_pos ξ).le)])

/-- The kernel `κ x (ξ) = ρ(x)⁻¹ ρ(ξ)⁻¹ e^{-2πi⟨ξ, x⟩}`. -/
noncomputable def kernel (x : V) : Lp ℂ 2 (volume : Measure V) :=
  (wt V x)⁻¹ • (memLp_wave x).toLp _

lemma inner_kernel (x : V) (h : Lp ℂ 2 (volume : Measure V)) :
    ⟪kernel x, h⟫_ℝ = (wt V x)⁻¹ * ∫ ξ, ⟪wave x ξ, h ξ⟫_ℝ := by
  rw [kernel, real_inner_smul_left, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_wave x).coeFn_toLp] with ξ hξ
  rw [hξ]

lemma aestronglyMeasurable_kernel (h : Lp ℂ 2 (volume : Measure V)) :
    AEStronglyMeasurable (fun x : V => ⟪kernel x, h⟫_ℝ) volume := by
  simp only [inner_kernel]
  refine (continuous_wt.inv₀ fun x => (wt_pos x).ne').aestronglyMeasurable.mul ?_
  have : StronglyMeasurable fun p : V × V => ⟪wave p.1 p.2, h p.2⟫_ℝ :=
    continuous_wave.stronglyMeasurable.inner
      ((Lp.stronglyMeasurable h).comp_measurable measurable_snd)
  exact this.integral_prod_right'.aestronglyMeasurable

lemma norm_kernel (x : V) : ‖kernel x‖ = (wt V x)⁻¹ * ‖(memLp_inv_wt (V := V)).toLp _‖ := by
  rw [kernel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (wt_pos x).le), Lp.norm_toLp,
    Lp.norm_toLp]
  congr 2
  refine eLpNorm_congr_norm_ae (memLp_wave x).aestronglyMeasurable
    memLp_inv_wt.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [norm_wave, Real.norm_of_nonneg (inv_nonneg.mpr (wt_pos ξ).le)]

/-- The kernel is square integrable. -/
lemma memLp_kernel : MemLp (fun x : V => ‖kernel x‖) 2 := by
  simp only [norm_kernel]
  exact memLp_inv_wt.mul_const _

/-- `J f = ρ 𝓕(ρ² f)`. -/
noncomputable def jmap : 𝓢(V, ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure V) :=
  (toLpCLM ℝ ℂ 2 volume).comp ((smulLeftCLM ℂ (wt V)).comp
    ((fourierCLM ℝ 𝓢(V, ℂ)).comp ((postcompCLM Complex.ofRealCLM).comp
      (smulLeftCLM ℝ fun x => wt V x ^ 2))))

/-- **Schwartz functions factor through a square integrable kernel**:
`⟪κ x, J f⟫ = ρ x * f x`. -/
theorem inner_kernel_jmap (f : 𝓢(V, ℝ)) (x : V) : ⟪kernel x, jmap f⟫_ℝ = wt V x * f x := by
  set g : 𝓢(V, ℂ) := postcompCLM Complex.ofRealCLM (smulLeftCLM ℝ (fun x => wt V x ^ 2) f)
  have hg : ∀ y, g y = ((wt V y ^ 2 * f y : ℝ) : ℂ) := fun y => by
    change ((smulLeftCLM ℝ (fun x => wt V x ^ 2) f y : ℝ) : ℂ) = _
    rw [smulLeftCLM_apply_apply (g := fun x => wt V x ^ 2)
      (hasTemperateGrowth_wt.pow 2), smul_eq_mul]
  have hJ : (jmap f : V → ℂ) =ᵐ[volume] fun ξ => ((wt V ξ : ℝ) : ℂ) * 𝓕 g ξ := by
    refine (coeFn_toLp (smulLeftCLM ℂ (wt V) (𝓕 g)) 2 volume).trans
      (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [smulLeftCLM_apply_apply hasTemperateGrowth_wt, Complex.real_smul]
  have hinv : 𝓕⁻ (𝓕 g) x = g x := by rw [fourierInv_fourier_eq]
  rw [fourierInv_coe, Real.fourierInv_eq'] at hinv
  have hi : Integrable fun ξ => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      𝓕 g ξ := by
    refine (𝓕 g).integrable.mono ((by fun_prop : Continuous _).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [inner_kernel]
  have h1 : ∫ ξ, ⟪wave x ξ, jmap f ξ⟫_ℝ = ∫ ξ, (Complex.exp
      (((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 g ξ).re := by
    refine integral_congr_ae ?_
    filter_upwards [hJ] with ξ hξ
    rw [hξ, Complex.inner, wave, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, smul_eq_mul]
    congr 1
    have hne : ((wt V ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (wt_pos ξ).ne'
    rw [show (((-(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℝ) : ℂ)) * -Complex.I =
      ((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    push_cast
    field_simp
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex] at h2
  rw [h1, h2]
  simp only [smul_eq_mul] at hinv ⊢
  rw [hinv, hg, Complex.ofReal_re]
  have := (wt_pos x).ne'
  field_simp

end StatMech.SchwartzKernel
