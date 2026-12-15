/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Paraxial Fresnel beam tomography

The paraxial wave equation `(2ik ∂_z + Δ_⊥) ψ = -k² η ψ` on `V × ℝ` (`V` the transverse space, `z`
the beam axis; `V = ℝ²` gives the 3D problem). Everything here is about the paraxial equation
itself: paraxial is an approximation of the Helmholtz equation, and no statement below compares
the two. Fourier convention is Mathlib's, `𝓕 f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`, so `Δ_⊥ ↦ -(2π)²‖ξ‖²`
and the free propagator is the multiplier `fresnelPhase k z ξ = exp(-2π² i ‖ξ‖² z / k)`.

## Main results

* Propagator: `fresnelS` (Schwartz space) and `fresnelL2` (unitary on `L²(V)`), with the group law
  `fresnelL2_add`, `fresnelL2_zero`, `fresnelL2_neg_apply`, agreement `fresnelL2_toLp`, the
  Fourier-side description `fourier_fresnelL2_coeFn` and `L²` stability `norm_fresnelL2_sub`.
* Free paraxial equation: `paraxial_free_fresnelS` (pointwise, Schwartz data) and the mode-wise
  uniqueness `eq_fresnelPhase_of_paraxial`; `fourier_laplacian_apply` is the Fourier rule used.
* First Born: `bornSpec_paraxial` (the Duhamel spectrum solves the transverse-Fourier form of
  `(2ik ∂_z + Δ_⊥) ψ₁ = -k² η ψ₀` for the tilted incident wave, zero at the entrance plane) and
  `bornSpec_exit` (behind the slab it is `(ik/2)·fresnelPhase·𝓕₃η` on the paraboloid
  `(ξ - α, π(‖α‖² - ‖ξ‖²)/k)`).
* Tomography: `paraboloid_tiltFor`, `fourier3_eq_backprop` (closed-form recovery of `𝓕₃η(p, ζ)`
  for every `p ≠ 0`), `eq_of_bornSpec_eq` (uniqueness), `paraboloidRecon_coeFn` and
  `paraboloidRecon_stable` (`L²` reconstruction with error exactly `2/k` times the data error).
* Multi-slice: `norm_multiSlice_sub` (split-step operator is unitary for real screens) and
  `bornMultiSlice_eq` (discrete Fourier slice theorem).
* 3D: `paraxialFresnelBeamTomography3D` collects recovery and uniqueness for `V = ℝ²`.

The 3D transform `fourier3` is the iterated transform (transverse, then axial). The Born field is
handled in transverse-Fourier variables; its real-space counterpart is not constructed here.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D

open MeasureTheory Complex Real SchwartzMap FourierTransform
open scoped RealInnerProductSpace SchwartzMap Laplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def fresnelAngle (k z : ℝ) (ξ : V) : ℝ := -(2 * π ^ 2 * ‖ξ‖ ^ 2 * z / k)

def fresnelPhase (k z : ℝ) (ξ : V) : ℂ := Complex.exp (fresnelAngle k z ξ * Complex.I)

theorem norm_fresnelPhase (k z : ℝ) (ξ : V) : ‖fresnelPhase k z ξ‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem fresnelPhase_add (k z w : ℝ) (ξ : V) :
    fresnelPhase k (z + w) ξ = fresnelPhase k z ξ * fresnelPhase k w ξ := by
  simp only [fresnelPhase, fresnelAngle, ← Complex.exp_add]; congr 1; push_cast; ring

theorem fresnelPhase_zero (k : ℝ) (ξ : V) : fresnelPhase k 0 ξ = 1 := by
  simp [fresnelPhase, fresnelAngle]

theorem hasTemperateGrowth_fresnelPhase (k z : ℝ) :
    (fresnelPhase (V := V) k z).HasTemperateGrowth := by
  have h : fresnelPhase (V := V) k z =
      (fun x : ℝ ↦ Complex.exp (x * Complex.I)) ∘ (fun ξ : V ↦ -(2 * π ^ 2 * z / k) * ‖ξ‖ ^ 2) := by
    ext ξ; simp only [fresnelPhase, fresnelAngle, Function.comp]; congr 2; push_cast; ring
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

theorem hasDerivAt_fresnelPhase (k z : ℝ) (ξ : V) :
    HasDerivAt (fun z ↦ fresnelPhase k z ξ)
      (((-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k) : ℝ) : ℂ) * Complex.I * fresnelPhase k z ξ) z := by
  have h1 : HasDerivAt (fun z : ℝ ↦ ((fresnelAngle k z ξ : ℝ) : ℂ) * Complex.I)
      (((-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k) : ℝ) : ℂ) * Complex.I) z := by
    have h0 : HasDerivAt (fun z : ℝ ↦ fresnelAngle k z ξ) (-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k)) z := by
      have := (hasDerivAt_id z).const_mul (-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k))
      convert this using 1
      · ext w; simp [fresnelAngle]; ring
      · simp
    exact h0.ofReal_comp.mul_const Complex.I
  have := h1.cexp
  simpa [fresnelPhase, mul_comm, mul_left_comm, mul_assoc] using this

variable (V) in
/-- The Fresnel propagator on Schwartz space: the Fourier multiplier `fresnelPhase k z`. -/
def fresnelS (k z : ℝ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  fourierMultiplierCLM ℂ (fresnelPhase (V := V) k z)

theorem fresnelS_apply (k z : ℝ) (φ : 𝓢(V, ℂ)) (x : V) :
    fresnelS V k z φ x =
      ∫ v, Complex.exp (↑(2 * π * ⟪v, x⟫) * Complex.I) *
        (fresnelPhase k z v * 𝓕 (φ : V → ℂ) v) := by
  rw [fresnelS, fourierMultiplierCLM_apply, fourierInv_coe, Real.fourierInv_eq']
  congr 1; ext v
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_fresnelPhase k z)]
  rfl

theorem fresnelS_add (k z w : ℝ) (φ : 𝓢(V, ℂ)) :
    fresnelS V k (z + w) φ = fresnelS V k z (fresnelS V k w φ) := by
  rw [fresnelS, fresnelS, fresnelS, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (hasTemperateGrowth_fresnelPhase k z) (hasTemperateGrowth_fresnelPhase k w)]
  congr 2; ext ξ; simp [fresnelPhase_add]

theorem fresnelS_zero (k : ℝ) (φ : 𝓢(V, ℂ)) : fresnelS V k 0 φ = φ := by
  have : fresnelPhase (V := V) k 0 = fun _ ↦ (1 : ℂ) := by ext ξ; exact fresnelPhase_zero k ξ
  rw [fresnelS, this, fourierMultiplierCLM_const]; simp

/-- The auxiliary multiplier `‖ξ‖² · fresnelPhase k z ξ`. -/
def fresnelSq (k z : ℝ) (ξ : V) : ℂ := ((‖ξ‖ ^ 2 : ℝ) : ℂ) * fresnelPhase k z ξ

theorem hasTemperateGrowth_fresnelSq (k z : ℝ) : (fresnelSq (V := V) k z).HasTemperateGrowth := by
  have h1 : (fun ξ : V ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (by fun_prop)
  exact h1.mul (hasTemperateGrowth_fresnelPhase k z)

theorem fresnelSq_apply (k z : ℝ) (φ : 𝓢(V, ℂ)) (x : V) :
    fourierMultiplierCLM ℂ (fresnelSq (V := V) k z) φ x =
      ∫ v, Complex.exp (↑(2 * π * ⟪v, x⟫) * Complex.I) * (fresnelSq k z v * 𝓕 (φ : V → ℂ) v) := by
  rw [fourierMultiplierCLM_apply, fourierInv_coe, Real.fourierInv_eq']
  congr 1; ext v
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_fresnelSq k z)]
  rfl

theorem laplacian_fresnelS (k z : ℝ) (φ : 𝓢(V, ℂ)) :
    Δ (fresnelS V k z φ) = -(2 * π) ^ 2 • fourierMultiplierCLM ℂ (fresnelSq (V := V) k z) φ := by
  have hsq : (fun x : V ↦ ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have h1 := fourierMultiplierCLM_ofReal ℂ hsq (F := ℂ) (fresnelS V k z φ)
  rw [laplacian_eq_fourierMultiplierCLM, ← h1, fresnelS,
    fourierMultiplierCLM_fourierMultiplierCLM_apply _ (hasTemperateGrowth_fresnelPhase k z)]
  · rfl
  · exact Complex.hasTemperateGrowth_ofReal.comp hsq

theorem hasDerivAt_fresnelS (k z : ℝ) (φ : 𝓢(V, ℂ)) (x : V) :
    HasDerivAt (fun z ↦ fresnelS V k z φ x)
      ((((-(2 * π ^ 2 / k)) : ℝ) : ℂ) * Complex.I *
        fourierMultiplierCLM ℂ (fresnelSq (V := V) k z) φ x) z := by
  set c : ℂ := (((-(2 * π ^ 2 / k)) : ℝ) : ℂ) * Complex.I
  let e : V → ℂ := fun v ↦ Complex.exp (↑(2 * π * ⟪v, x⟫) * Complex.I)
  let g : V → ℂ := 𝓕 (φ : V → ℂ)
  have hg : Integrable (fun v : V ↦ ‖v‖ ^ 2 * ‖g v‖) := by
    simpa [g, fourier_coe] using (𝓕 φ).integrable_pow_mul volume 2
  have he : ∀ v, ‖e v‖ = 1 := fun v ↦ Complex.norm_exp_ofReal_mul_I _
  have hgc : Continuous g := by simpa [g, fourier_coe] using (𝓕 φ).continuous
  have hcont : ∀ w : ℝ, Continuous (fun v : V ↦ e v * (fresnelPhase k w v * g v)) := by
    intro w
    refine Continuous.mul (by fun_prop) (Continuous.mul ?_ hgc)
    unfold fresnelPhase fresnelAngle; fun_prop
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z)
    (F := fun w v ↦ e v * (fresnelPhase k w v * g v))
    (F' := fun w v ↦ e v * (c * fresnelSq k w v * g v))
    (bound := fun v ↦ ‖c‖ * (‖v‖ ^ 2 * ‖g v‖)) Filter.univ_mem
    (Filter.Eventually.of_forall fun w ↦ (hcont w).aestronglyMeasurable) ?_ ?_ ?_
    (hg.const_mul _) ?_
  · have h2 := key.2
    rw [fresnelSq_apply, ← integral_const_mul]
    convert h2 using 1
    · ext w; rw [fresnelS_apply]
    · congr 1; ext v; ring
  · have hgi : Integrable g := by simpa [g, fourier_coe] using (𝓕 φ).integrable (μ := volume)
    refine hgi.norm.mono' (hcont z).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul, he, one_mul, norm_mul, norm_fresnelPhase, one_mul]
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul (by fun_prop) (Continuous.mul (Continuous.mul continuous_const ?_) hgc)
    unfold fresnelSq fresnelPhase fresnelAngle; fun_prop
  · filter_upwards with v w _
    simp only [c, norm_mul, he, one_mul, fresnelSq, norm_fresnelPhase, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖v‖ ^ 2)]
    ring_nf; rfl
  · filter_upwards with v w _
    have := ((hasDerivAt_fresnelPhase k w v).mul_const (g v)).const_mul (e v)
    convert this using 1
    simp only [fresnelSq, c]; push_cast; ring

/-- **Free paraxial equation.** For Schwartz initial data `φ`, the Fresnel-propagated field
`ψ(x, z) = (fresnelS k z φ)(x)` solves `(2ik ∂_z + Δ_⊥) ψ = 0` pointwise, with `ψ(·, 0) = φ`. -/
theorem paraxial_free_fresnelS {k : ℝ} (hk : k ≠ 0) (φ : 𝓢(V, ℂ)) (x : V) (z : ℝ) :
    2 * Complex.I * k * deriv (fun z ↦ fresnelS V k z φ x) z +
      Δ (fresnelS V k z φ : V → ℂ) x = 0 := by
  rw [(hasDerivAt_fresnelS k z φ x).deriv, ← SchwartzMap.laplacian_apply, laplacian_fresnelS]
  simp only [smul_apply, Complex.real_smul]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

/-- **Uniqueness of free paraxial evolution (spectral form).** A differentiable `Ψ : ℝ → ℂ` with
`2ik Ψ' - (2π)²‖ξ‖² Ψ = 0` is `Ψ z = fresnelPhase k z ξ · Ψ 0`: the Fresnel propagator is the
only free paraxial evolution, mode by mode. -/
theorem eq_fresnelPhase_of_paraxial {k : ℝ} (hk : k ≠ 0) (ξ : V) {Ψ : ℝ → ℂ}
    (hΨ : ∀ z, HasDerivAt Ψ (deriv Ψ z) z)
    (hode : ∀ z, 2 * Complex.I * k * deriv Ψ z - (2 * π) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * Ψ z = 0)
    (z : ℝ) : Ψ z = fresnelPhase k z ξ * Ψ 0 := by
  set c : ℂ := (((-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k)) : ℝ) : ℂ) * Complex.I
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hck : c * k = -(2 * π ^ 2 * ‖ξ‖ ^ 2) * Complex.I := by
    simp only [c]; push_cast; field_simp
  have hd : ∀ z, deriv Ψ z = c * Ψ z := by
    intro z
    have h := hode z
    push_cast at h
    have hI : (2 * Complex.I * k) ≠ 0 := by simp [hk', Complex.I_ne_zero]
    refine mul_left_cancel₀ hI ?_
    linear_combination h - 2 * Complex.I * Ψ z * hck + 4 * π ^ 2 * ‖ξ‖ ^ 2 * Ψ z * Complex.I_sq
  let F : ℝ → ℂ := fun z ↦ fresnelPhase k (-z) ξ * Ψ z
  have hF : ∀ z, HasDerivAt F 0 z := by
    intro z
    have hP : HasDerivAt (fun w : ℝ ↦ fresnelPhase k (-w) ξ)
        ((-1 : ℝ) • ((((-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k)) : ℝ) : ℂ) * Complex.I *
          fresnelPhase k (-z) ξ)) z :=
      HasDerivAt.scomp (g₁ := fun w : ℝ ↦ fresnelPhase k w ξ) z (hasDerivAt_fresnelPhase k (-z) ξ)
        (hasDerivAt_neg' (x := z))
    rw [Complex.real_smul] at hP
    have := hP.mul (hΨ z)
    convert this using 1
    rw [hd]; simp only [c]; push_cast; ring
  have hconst : F z = F 0 := is_const_of_deriv_eq_zero
    (fun z ↦ (hF z).differentiableAt) (fun z ↦ (hF z).deriv) z 0
  simp only [F, neg_zero, fresnelPhase_zero, one_mul] at hconst
  calc Ψ z = fresnelPhase k z ξ * (fresnelPhase k (-z) ξ * Ψ z) := by
        rw [← mul_assoc, ← fresnelPhase_add, add_neg_cancel, fresnelPhase_zero, one_mul]
    _ = fresnelPhase k z ξ * Ψ 0 := by rw [hconst]

/-! ### Unitary multiplication operators and the Fresnel propagator on `L²` -/

section L2

/-- Hypothesis bundle: `g` is a measurable unimodular function. -/
structure IsUnimodular (g : V → ℂ) : Prop where
  measurable : Measurable g
  norm_eq : ∀ ξ, ‖g ξ‖ = 1

theorem IsUnimodular.conj {g : V → ℂ} (hg : IsUnimodular g) :
    IsUnimodular (fun ξ ↦ starRingEnd ℂ (g ξ)) :=
  ⟨Complex.continuous_conj.measurable.comp hg.measurable, fun ξ ↦ by simp [hg.norm_eq ξ]⟩

theorem IsUnimodular.conj_mul {g : V → ℂ} (hg : IsUnimodular g) (ξ : V) :
    starRingEnd ℂ (g ξ) * g ξ = 1 := by
  rw [Complex.conj_mul', hg.norm_eq ξ]; simp

theorem memLp_unimodular_mul {g : V → ℂ} (hg : IsUnimodular g) (f : Lp (α := V) ℂ 2 volume) :
    MemLp (fun ξ ↦ g ξ * (f : V → ℂ) ξ) 2 volume := by
  refine (Lp.memLp f).mono (hg.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with ξ
  rw [norm_mul, hg.norm_eq, one_mul]

/-- Multiplication by a unimodular function, as an `L²` function. -/
def mulL2 {g : V → ℂ} (hg : IsUnimodular g) (f : Lp (α := V) ℂ 2 volume) : Lp (α := V) ℂ 2 volume :=
  (memLp_unimodular_mul hg f).toLp _

theorem mulL2_coeFn {g : V → ℂ} (hg : IsUnimodular g) (f : Lp (α := V) ℂ 2 volume) :
    (mulL2 hg f : V → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * (f : V → ℂ) ξ :=
  (memLp_unimodular_mul hg f).coeFn_toLp

theorem mulL2_mulL2 {g h : V → ℂ} (hg : IsUnimodular g) (hh : IsUnimodular h)
    (f : Lp (α := V) ℂ 2 volume) {m : V → ℂ} (hm : IsUnimodular m) (hgh : ∀ ξ, m ξ = g ξ * h ξ) :
    mulL2 hg (mulL2 hh f) = mulL2 hm f := by
  apply Lp.ext
  filter_upwards [mulL2_coeFn hg (mulL2 hh f), mulL2_coeFn hh f, mulL2_coeFn hm f] with ξ h1 h2 h3
  rw [h1, h2, h3, hgh, mul_assoc]

theorem mulL2_one {g : V → ℂ} (hg : IsUnimodular g) (h1 : ∀ ξ, g ξ = 1)
    (f : Lp (α := V) ℂ 2 volume) :
    mulL2 hg f = f := by
  apply Lp.ext
  filter_upwards [mulL2_coeFn hg f] with ξ h
  rw [h, h1, one_mul]

/-- Multiplication by a unimodular function is a unitary operator on `L²`. -/
def mulUnitary {g : V → ℂ} (hg : IsUnimodular g) :
    Lp (α := V) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := V) ℂ 2 volume where
  toFun := mulL2 hg
  invFun := mulL2 hg.conj
  map_add' f f' := by
    apply Lp.ext
    filter_upwards [mulL2_coeFn hg (f + f'), mulL2_coeFn hg f, mulL2_coeFn hg f',
      Lp.coeFn_add f f', Lp.coeFn_add (mulL2 hg f) (mulL2 hg f')] with ξ h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5 ⊢
    rw [h1, h4, h5, h2, h3, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mulL2_coeFn hg (c • f), mulL2_coeFn hg f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (mulL2 hg f)] with ξ h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢
    rw [h1, h3, h4, h2]; ring
  left_inv f := by
    apply Lp.ext
    filter_upwards [mulL2_coeFn hg.conj (mulL2 hg f), mulL2_coeFn hg f] with ξ h1 h2
    rw [h1, h2, ← mul_assoc, hg.conj_mul, one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [mulL2_coeFn hg (mulL2 hg.conj f), mulL2_coeFn hg.conj f] with ξ h1 h2
    rw [h1, h2, ← mul_assoc, mul_comm (g ξ), hg.conj_mul, one_mul]
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [mulL2_coeFn hg f] with ξ hξ
    change ‖(mulL2 hg f : V → ℂ) ξ‖ = ‖(f : V → ℂ) ξ‖
    rw [hξ, norm_mul, hg.norm_eq, one_mul]

theorem continuous_fresnelPhase (k z : ℝ) : Continuous (fresnelPhase (V := V) k z) := by
  unfold fresnelPhase fresnelAngle; fun_prop

theorem isUnimodular_fresnelPhase (k z : ℝ) : IsUnimodular (fresnelPhase (V := V) k z) :=
  ⟨(continuous_fresnelPhase k z).measurable, norm_fresnelPhase k z⟩

variable (V) in
/-- **Unitary Fresnel propagator** on `L²(V)`: `U_z = 𝓕⁻¹ ∘ (fresnelPhase k z ·) ∘ 𝓕`. -/
def fresnelL2 (k z : ℝ) : Lp (α := V) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := V) ℂ 2 volume :=
  (Lp.fourierTransformₗᵢ V ℂ).trans
    ((mulUnitary (isUnimodular_fresnelPhase k z)).trans (Lp.fourierTransformₗᵢ V ℂ).symm)

theorem fourier_fresnelL2 (k z : ℝ) (f : Lp (α := V) ℂ 2 volume) :
    𝓕 (fresnelL2 V k z f) = mulL2 (isUnimodular_fresnelPhase k z) (𝓕 f) :=
  (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _

/-- On the Fourier side, `U_z` multiplies by the Fresnel phase. -/
theorem fourier_fresnelL2_coeFn (k z : ℝ) (f : Lp (α := V) ℂ 2 volume) :
    ((𝓕 (fresnelL2 V k z f) : Lp (α := V) ℂ 2 volume) : V → ℂ) =ᵐ[volume]
      fun ξ ↦ fresnelPhase k z ξ * ((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ) ξ := by
  rw [fourier_fresnelL2]; exact mulL2_coeFn _ _

/-- Group law `U_{z+w} = U_z U_w`. -/
theorem fresnelL2_add (k z w : ℝ) (f : Lp (α := V) ℂ 2 volume) :
    fresnelL2 V k (z + w) f = fresnelL2 V k z (fresnelL2 V k w f) := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (fresnelL2 V k (z + w) f) = 𝓕 (fresnelL2 V k z (fresnelL2 V k w f))
  rw [fourier_fresnelL2, fourier_fresnelL2, fourier_fresnelL2,
    mulL2_mulL2 _ _ _ (isUnimodular_fresnelPhase k (z + w)) (fun ξ ↦ fresnelPhase_add k z w ξ)]

theorem fresnelL2_zero (k : ℝ) (f : Lp (α := V) ℂ 2 volume) : fresnelL2 V k 0 f = f := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (fresnelL2 V k 0 f) = 𝓕 f
  rw [fourier_fresnelL2, mulL2_one _ (fresnelPhase_zero k)]

/-- `U_{-z}` inverts `U_z`. -/
theorem fresnelL2_neg_apply (k z : ℝ) (f : Lp (α := V) ℂ 2 volume) :
    fresnelL2 V k (-z) (fresnelL2 V k z f) = f := by
  rw [← fresnelL2_add, neg_add_cancel, fresnelL2_zero]

/-- **`L²` stability** (energy conservation): `‖U_z f - U_z g‖ = ‖f - g‖`. -/
theorem norm_fresnelL2_sub (k z : ℝ) (f g : Lp (α := V) ℂ 2 volume) :
    ‖fresnelL2 V k z f - fresnelL2 V k z g‖ = ‖f - g‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- The `L²` propagator agrees with the Schwartz propagator on Schwartz data. -/
theorem fresnelL2_toLp (k z : ℝ) (φ : 𝓢(V, ℂ)) :
    fresnelL2 V k z (φ.toLp 2) = (fresnelS V k z φ).toLp 2 := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (fresnelL2 V k z (φ.toLp 2)) = 𝓕 ((fresnelS V k z φ).toLp 2)
  rw [fourier_fresnelL2, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, fresnelS,
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [mulL2_coeFn (isUnimodular_fresnelPhase k z) ((𝓕 φ).toLp 2),
    (𝓕 φ).coeFn_toLp 2 volume,
    (smulLeftCLM ℂ (fresnelPhase k z) (𝓕 φ)).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply (hasTemperateGrowth_fresnelPhase k z)]
  rfl

end L2

/-- Transverse Fourier side of the Laplacian: `𝓕(Δ f)(ξ) = -(2π)² ‖ξ‖² 𝓕 f(ξ)` (Schwartz `f`).
This is what turns `(2ik ∂_z + Δ_⊥)ψ = s` into the spectral equation used below. -/
theorem fourier_laplacian_apply (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (Δ (f : V → ℂ)) ξ = -(2 * π) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (f : V → ℂ) ξ := by
  have h1 : (Δ (f : V → ℂ)) = ((Δ f : 𝓢(V, ℂ)) : V → ℂ) := by
    ext x; exact (SchwartzMap.laplacian_apply f x).symm
  have hsq : (fun x : V ↦ ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [h1, ← fourier_coe, laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply,
    FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  rw [smul_apply, smulLeftCLM_apply_apply hsq, fourier_coe, Complex.real_smul]
  rw [Complex.real_smul]; push_cast; ring

/-! ### First-Born paraxial field and the Fourier paraboloid -/

section Born

/-- A contrast `η(x, z)` (`x` transverse, `z` along the beam): continuous, compactly supported,
and vanishing outside the slab `a ≤ z ≤ b`. -/
structure IsSlabContrast (η : V → ℝ → ℂ) (a b : ℝ) : Prop where
  continuous : Continuous (Function.uncurry η)
  hasCompactSupport : HasCompactSupport (Function.uncurry η)
  slab : ∀ x z, z ∉ Set.Icc a b → η x z = 0

/-- Transverse spectrum of the slice at depth `z`: `η̂(p, z) = 𝓕_x η(·, z) (p)`. -/
def sliceSpec (η : V → ℝ → ℂ) (p : V) (z : ℝ) : ℂ := 𝓕 (fun x ↦ η x z) p

/-- The 3D Fourier transform of `η` (Mathlib convention `e^{-2πi⟨·,·⟩}`), taken as the iterated
transform: transverse first, then along the beam axis. -/
def fourier3 (η : V → ℝ → ℂ) (p : V) (ζ : ℝ) : ℂ := 𝓕 (fun z ↦ sliceSpec η p z) ζ

/-- Incident tilted paraxial plane wave `ψ₀(x, z) = e^{2πi⟨x,α⟩} · fresnelPhase k z α`. -/
def incident (k : ℝ) (α : V) (x : V) (z : ℝ) : ℂ :=
  Complex.exp (↑(2 * π * ⟪x, α⟫) * Complex.I) * fresnelPhase k z α

variable {η : V → ℝ → ℂ} {a b : ℝ}

theorem IsSlabContrast.exists_compact (hη : IsSlabContrast η a b) :
    ∃ K : Set V, IsCompact K ∧ ∀ x z, x ∉ K → η x z = 0 := by
  refine ⟨Prod.fst '' tsupport (Function.uncurry η),
    hη.hasCompactSupport.isCompact.image continuous_fst, fun x z hx ↦ ?_⟩
  by_contra h
  exact hx ⟨(x, z), subset_tsupport _ h, rfl⟩

theorem IsSlabContrast.integrable_slice (hη : IsSlabContrast η a b) (z : ℝ) :
    Integrable (fun x ↦ η x z) := by
  obtain ⟨K, hK, hKz⟩ := hη.exists_compact
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK ?_)
  · exact hη.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  · exact fun x hx ↦ hKz x z hx

theorem IsSlabContrast.continuous_sliceSpec (hη : IsSlabContrast η a b) (p : V) :
    Continuous (sliceSpec η p) := by
  obtain ⟨K, hK, hKz⟩ := hη.exists_compact
  have h : sliceSpec η p = fun z ↦ ∫ x in K,
      Complex.exp (↑(-2 * π * ⟪x, p⟫) * Complex.I) • η x z := by
    ext z
    rw [sliceSpec, Real.fourier_eq', setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [hKz x z hx, smul_zero]
  rw [h]
  refine continuous_parametric_integral_of_continuous ?_ hK
  have : Continuous fun q : ℝ × V ↦ η q.2 q.1 :=
    hη.continuous.comp (Continuous.prodMk continuous_snd continuous_fst)
  have he : Continuous fun q : ℝ × V ↦ Complex.exp (↑(-2 * π * ⟪q.2, p⟫) * Complex.I) := by
    fun_prop
  exact he.smul this

theorem IsSlabContrast.sliceSpec_eq_zero (hη : IsSlabContrast η a b) (p : V) {z : ℝ}
    (hz : z ∉ Set.Icc a b) : sliceSpec η p z = 0 := by
  rw [sliceSpec]
  have : (fun x ↦ η x z) = 0 := by ext x; exact hη.slab x z hz
  rw [this]; simp [Real.fourier_eq]

theorem IsSlabContrast.integrable_sliceSpec (hη : IsSlabContrast η a b) (p : V) :
    Integrable (sliceSpec η p) :=
  (hη.continuous_sliceSpec p).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ hz ↦ hη.sliceSpec_eq_zero p hz)

/-- Fourier side of the Born source:
`𝓕_x[η(·,z) ψ₀(·,z)](ξ) = fresnelPhase k z α · η̂(ξ - α, z)`. -/
theorem fourier_source (k : ℝ) (α : V) (η : V → ℝ → ℂ) (z : ℝ) (ξ : V) :
    𝓕 (fun x ↦ η x z * incident k α x z) ξ = fresnelPhase k z α * sliceSpec η (ξ - α) z := by
  rw [sliceSpec, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  congr 1; ext x
  simp only [incident, smul_eq_mul, inner_sub_right]
  have : Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) *
      Complex.exp (↑(2 * π * ⟪x, α⟫) * Complex.I) =
      Complex.exp (↑(-2 * π * (⟪x, ξ⟫ - ⟪x, α⟫)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← this]; ring

/-- The paraxial Ewald paraboloid: the axial frequency read off at transverse frequency `ξ`
under tilt `α`, `ζ = π (‖α‖² - ‖ξ‖²) / k`. -/
def paraboloid (k : ℝ) (ξ α : V) : ℝ := π * (‖α‖ ^ 2 - ‖ξ‖ ^ 2) / k

theorem fresnelPhase_tilt (k z z' : ℝ) (ξ α : V) :
    fresnelPhase k (z - z') ξ * fresnelPhase k z' α =
      fresnelPhase k z ξ * Complex.exp (↑(-2 * π * z' * paraboloid k ξ α) * Complex.I) := by
  simp only [fresnelPhase, fresnelAngle, paraboloid, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- First-Born (Duhamel) solution of the paraxial equation, in transverse Fourier variables,
for the slab `a ≤ z ≤ b` lit by the tilted wave `incident k α`. -/
def bornSpec (k : ℝ) (α : V) (η : V → ℝ → ℂ) (a : ℝ) (ξ : V) (z : ℝ) : ℂ :=
  Complex.I * k / 2 *
    ∫ z' in a..z, fresnelPhase k (z - z') ξ * (fresnelPhase k z' α * sliceSpec η (ξ - α) z')

/-- The Born integrand after pulling out `fresnelPhase k z ξ`. -/
def bornKernel (k : ℝ) (α : V) (η : V → ℝ → ℂ) (ξ : V) (z' : ℝ) : ℂ :=
  Complex.exp (↑(-2 * π * z' * paraboloid k ξ α) * Complex.I) * sliceSpec η (ξ - α) z'

theorem bornSpec_eq (k : ℝ) (α : V) (η : V → ℝ → ℂ) (a : ℝ) (ξ : V) (z : ℝ) :
    bornSpec k α η a ξ z =
      Complex.I * k / 2 * fresnelPhase k z ξ * ∫ z' in a..z, bornKernel k α η ξ z' := by
  rw [bornSpec, mul_assoc (Complex.I * k / 2),
    ← intervalIntegral.integral_const_mul (fresnelPhase k z ξ)]
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro z' _
  simp only [bornKernel]
  rw [← mul_assoc, fresnelPhase_tilt]; ring

theorem IsSlabContrast.continuous_bornKernel (hη : IsSlabContrast η a b) (k : ℝ) (α ξ : V) :
    Continuous (bornKernel k α η ξ) := by
  have : Continuous fun z' : ℝ ↦ Complex.exp (↑(-2 * π * z' * paraboloid k ξ α) * Complex.I) := by
    fun_prop
  exact this.mul (hη.continuous_sliceSpec _)

/-- **The Born field solves the paraxial equation** (transverse Fourier form of
`(2ik ∂_z + Δ_⊥) ψ₁ = -k² η ψ₀`, with `Δ_⊥ ↦ -(2π)²‖ξ‖²` by `fourier_laplacian_apply`), and
vanishes at the entrance plane `z = a`. -/
theorem bornSpec_paraxial {k : ℝ} (hk : k ≠ 0) (hη : IsSlabContrast η a b) (α ξ : V) (z : ℝ) :
    HasDerivAt (bornSpec k α η a ξ) (deriv (bornSpec k α η a ξ) z) z ∧
    2 * Complex.I * k * deriv (bornSpec k α η a ξ) z
        - (2 * π) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * bornSpec k α η a ξ z =
      -(k : ℂ) ^ 2 * 𝓕 (fun x ↦ η x z * incident k α x z) ξ ∧
    bornSpec k α η a ξ a = 0 := by
  have hG := ((hη.continuous_bornKernel k α ξ).integral_hasStrictDerivAt a z).hasDerivAt
  have hP := hasDerivAt_fresnelPhase k z ξ
  have hB : HasDerivAt (bornSpec k α η a ξ)
      (Complex.I * k / 2 * ((((-(2 * π ^ 2 * ‖ξ‖ ^ 2 / k)) : ℝ) : ℂ) * Complex.I *
        fresnelPhase k z ξ * ∫ z' in a..z, bornKernel k α η ξ z') +
       Complex.I * k / 2 * fresnelPhase k z ξ * bornKernel k α η ξ z) z := by
    have := (hP.mul hG).const_mul (Complex.I * k / 2)
    have he : bornSpec k α η a ξ =
        fun z ↦ Complex.I * k / 2 * (fresnelPhase k z ξ * ∫ z' in a..z, bornKernel k α η ξ z') := by
      ext w; rw [bornSpec_eq]; ring
    rw [he]; convert this using 1; ring
  refine ⟨hB.differentiableAt.hasDerivAt, ?_, ?_⟩
  · rw [hB.deriv, fourier_source, bornSpec_eq]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have ht := fresnelPhase_tilt k z z ξ α
    rw [sub_self, fresnelPhase_zero, one_mul] at ht
    rw [ht]; simp only [bornKernel]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
    push_cast; field_simp; ring_nf; rw [hI3, Complex.I_sq]; ring_nf
  · rw [bornSpec, intervalIntegral.integral_same, mul_zero]

/-- **Fourier paraboloid theorem (paraxial Fourier diffraction).** Behind the slab (`z ≥ b`),
the Born exit spectrum is the 3D Fourier transform of `η` on the paraboloid
`(ξ - α, π(‖α‖² - ‖ξ‖²)/k)`, times the free propagation phase. -/
theorem bornSpec_exit (hη : IsSlabContrast η a b) (hab : a ≤ b) (k : ℝ) (α ξ : V) {z : ℝ}
    (hz : b ≤ z) :
    bornSpec k α η a ξ z =
      Complex.I * k / 2 * fresnelPhase k z ξ * fourier3 η (ξ - α) (paraboloid k ξ α) := by
  rw [bornSpec_eq, intervalIntegral.integral_of_le (hab.trans hz), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero, fourier3,
    Real.fourier_real_eq_integral_exp_smul]
  · rfl
  · intro z' hz'
    rw [bornKernel, hη.sliceSpec_eq_zero _ (fun h ↦ hz' ⟨h.1, h.2.trans hz⟩), mul_zero]

/-! ### Tilted illumination covers every off-axis frequency: closed-form recovery, uniqueness -/

/-- The tilt that puts the paraboloid through `(p, ζ)`: `α = -((kζ/π + ‖p‖²) / (2‖p‖²)) • p`. -/
def tiltFor (k : ℝ) (p : V) (ζ : ℝ) : V := (-((k * ζ / π + ‖p‖ ^ 2) / (2 * ‖p‖ ^ 2))) • p

theorem paraboloid_tiltFor {k : ℝ} (hk : k ≠ 0) {p : V} (hp : p ≠ 0) (ζ : ℝ) :
    paraboloid k (p + tiltFor k p ζ) (tiltFor k p ζ) = ζ := by
  have hp2 : ‖p‖ ^ 2 ≠ 0 := by positivity
  rw [paraboloid, add_comm p, norm_add_sq_real, tiltFor, inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp
  ring

/-- **Closed-form recovery.** For `p ≠ 0` and any `ζ`, the 3D Fourier transform of the contrast at
`(p, ζ)` is the back-propagated Born exit spectrum under the tilt `tiltFor k p ζ`, at the
transverse frequency `p + tiltFor k p ζ`. -/
theorem fourier3_eq_backprop (hη : IsSlabContrast η a b) (hab : a ≤ b) {k : ℝ} (hk : k ≠ 0)
    {p : V} (hp : p ≠ 0) (ζ : ℝ) {z : ℝ} (hz : b ≤ z) :
    fourier3 η p ζ = 2 / (Complex.I * k) * starRingEnd ℂ (fresnelPhase k z (p + tiltFor k p ζ)) *
      bornSpec k (tiltFor k p ζ) η a (p + tiltFor k p ζ) z := by
  rw [bornSpec_exit hη hab k _ _ hz, add_sub_cancel_right, paraboloid_tiltFor hk hp]
  have hc := (isUnimodular_fresnelPhase k z).conj_mul (p + tiltFor k p ζ)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  calc fourier3 η p ζ
      = 2 / (Complex.I * k) * (Complex.I * k / 2) *
          (starRingEnd ℂ (fresnelPhase k z (p + tiltFor k p ζ)) *
            fresnelPhase k z (p + tiltFor k p ζ)) * fourier3 η p ζ := by
        rw [hc]; field_simp
    _ = _ := by ring

end Born

section Uniqueness

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem fourier_sub_apply {f g : W → ℂ} (hf : Integrable f) (hg : Integrable g) (w : W) :
    𝓕 (f - g) w = 𝓕 f w - 𝓕 g w := by
  simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff w).2 hf)
    ((Real.fourierIntegral_convergent_iff w).2 hg)

/-- A continuous integrable function with vanishing Fourier transform is zero. -/
theorem eq_zero_of_fourier_eq_zero {f : W → ℂ} (hc : Continuous f) (hf : Integrable f)
    (h : 𝓕 f = 0) : f = 0 := by
  have hi : Integrable (𝓕 f) := by rw [h]; exact integrable_zero _ _ _
  have := hc.fourierInv_fourier_eq hf hi
  rw [h] at this
  rw [← this]; ext v; simp [Real.fourierInv_eq]

theorem eq_of_fourier_eq {f g : W → ℂ} (hfc : Continuous f) (hf : Integrable f)
    (hgc : Continuous g) (hg : Integrable g) (h : ∀ w, 𝓕 f w = 𝓕 g w) : f = g := by
  have := eq_zero_of_fourier_eq_zero (hfc.sub hgc) (hf.sub hg)
    (by ext w; rw [fourier_sub_apply hf hg, h, sub_self]; rfl)
  exact sub_eq_zero.mp this

end Uniqueness

section UniquenessBorn

variable {η₁ η₂ : V → ℝ → ℂ} {a b : ℝ}

theorem continuous_fourier_of_integrable {f : V → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

/-- **Uniqueness.** Two slab contrasts whose Born exit spectra agree behind the slab for every tilt
`α` and every transverse frequency `ξ` are equal (pointwise). -/
theorem eq_of_bornSpec_eq [Nontrivial V] (hη₁ : IsSlabContrast η₁ a b)
    (hη₂ : IsSlabContrast η₂ a b) (hab : a ≤ b) {k : ℝ} (hk : k ≠ 0) {z : ℝ} (hz : b ≤ z)
    (h : ∀ α ξ : V, bornSpec k α η₁ a ξ z = bornSpec k α η₂ a ξ z) : η₁ = η₂ := by
  -- off-axis: the 1D transforms along the beam agree
  have hoff : ∀ p : V, p ≠ 0 → sliceSpec η₁ p = sliceSpec η₂ p := fun p hp ↦
    eq_of_fourier_eq (hη₁.continuous_sliceSpec p) (hη₁.integrable_sliceSpec p)
      (hη₂.continuous_sliceSpec p) (hη₂.integrable_sliceSpec p) fun ζ ↦ by
        change fourier3 η₁ p ζ = fourier3 η₂ p ζ
        rw [fourier3_eq_backprop hη₁ hab hk hp ζ hz, fourier3_eq_backprop hη₂ hab hk hp ζ hz, h]
  -- on-axis by continuity in `p`, then invert the transverse transform slice by slice
  funext x z'
  have hslice : (fun x ↦ η₁ x z') = fun x ↦ η₂ x z' := by
    refine eq_of_fourier_eq ?_ (hη₁.integrable_slice z') ?_ (hη₂.integrable_slice z') ?_
    · exact hη₁.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    · exact hη₂.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    · intro p
      have := (continuous_fourier_of_integrable (hη₁.integrable_slice z')).ext_on
        (dense_compl_singleton (0 : V)) (continuous_fourier_of_integrable (hη₂.integrable_slice z'))
        (fun q hq ↦ congrFun (hoff q hq) z')
      exact congrFun this p
  exact congrFun hslice x

end UniquenessBorn

/-! ### `L²` stability of the paraboloid reconstruction -/

section Stability

variable {η : V → ℝ → ℂ} {a b : ℝ}

/-- Back-propagate measured exit data `d ∈ L²` by `U_{-z}` and read its spectrum, scaled by
`2/(ik)`: the reconstructed trace of `𝓕₃ η` on the paraboloid. -/
def paraboloidRecon (k z : ℝ) (d : Lp (α := V) ℂ 2 volume) : Lp (α := V) ℂ 2 volume :=
  (2 / (Complex.I * k)) • 𝓕 (fresnelL2 V k (-z) d)

/-- Exact Lipschitz constant: the reconstruction amplifies `L²` data error by exactly `2/k`. -/
theorem norm_paraboloidRecon_sub {k : ℝ} (hk : 0 < k) (z : ℝ) (d u : Lp (α := V) ℂ 2 volume) :
    ‖paraboloidRecon k z d - paraboloidRecon k z u‖ = 2 / k * ‖d - u‖ := by
  rw [paraboloidRecon, paraboloidRecon, ← smul_sub, ← FourierTransform.fourier_sub, ← map_sub,
    norm_smul, Lp.norm_fourier_eq, LinearIsometryEquiv.norm_map]
  congr 1
  rw [norm_div, Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hk, one_mul]
  norm_num

/-- **Noisy `L²` stability.** Data within `δ` of the exact exit wave in `L²` gives a paraboloid
trace within `2δ/k` of the exact one in `L²`. -/
theorem paraboloidRecon_stable {k : ℝ} (hk : 0 < k) (z : ℝ) {d u : Lp (α := V) ℂ 2 volume}
    {δ : ℝ} (hδ : ‖d - u‖ ≤ δ) :
    ‖paraboloidRecon k z d - paraboloidRecon k z u‖ ≤ 2 * δ / k := by
  rw [norm_paraboloidRecon_sub hk, mul_comm, ← mul_div_assoc, mul_comm]
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- **Exactness.** If `u ∈ L²` is the Born exit wave at `z ≥ b` (its spectrum is `bornSpec`), the
reconstruction is a.e. the 3D Fourier transform of `η` on the paraboloid. -/
theorem paraboloidRecon_coeFn (hη : IsSlabContrast η a b) (hab : a ≤ b) {k : ℝ} (hk : k ≠ 0)
    (α : V) {z : ℝ} (hz : b ≤ z) (u : Lp (α := V) ℂ 2 volume)
    (hu : ((𝓕 u : Lp (α := V) ℂ 2 volume) : V → ℂ) =ᵐ[volume] fun ξ ↦ bornSpec k α η a ξ z) :
    (paraboloidRecon k z u : V → ℂ) =ᵐ[volume]
      fun ξ ↦ fourier3 η (ξ - α) (paraboloid k ξ α) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  filter_upwards [Lp.coeFn_smul (2 / (Complex.I * k)) (𝓕 (fresnelL2 V k (-z) u)),
    fourier_fresnelL2_coeFn k (-z) u, hu] with ξ h1 h2 h3
  rw [paraboloidRecon, h1, Pi.smul_apply, h2, h3, bornSpec_exit hη hab k α ξ hz, smul_eq_mul]
  have hp : fresnelPhase k (-z) ξ * fresnelPhase k z ξ = 1 := by
    rw [← fresnelPhase_add, neg_add_cancel, fresnelPhase_zero]
  calc 2 / (Complex.I * k) * (fresnelPhase k (-z) ξ *
        (Complex.I * k / 2 * fresnelPhase k z ξ * fourier3 η (ξ - α) (paraboloid k ξ α)))
      = 2 / (Complex.I * k) * (Complex.I * k / 2) * (fresnelPhase k (-z) ξ * fresnelPhase k z ξ) *
          fourier3 η (ξ - α) (paraboloid k ξ α) := by ring
    _ = _ := by rw [hp]; field_simp

end Stability

/-! ### Multi-slice (split-step) propagation and the discrete Fourier slice -/

section MultiSlice

/-- A real phase screen `x ↦ e^{i s(x)}`; for a thin slice of thickness `dz` and real contrast
`ηⱼ`, the paraxial screen is `s = (kdz/2) ηⱼ`. -/
def phaseScreen (s : V → ℝ) (x : V) : ℂ := Complex.exp (↑(s x) * Complex.I)

theorem isUnimodular_phaseScreen {s : V → ℝ} (hs : Measurable s) :
    IsUnimodular (phaseScreen s) :=
  ⟨(Complex.measurable_ofReal.comp hs).mul_const _ |>.cexp,
    fun _ ↦ Complex.norm_exp_ofReal_mul_I _⟩

variable (V) in
/-- One split step: apply the screen, then propagate freely over the slice thickness `dz`. -/
def splitStep (k dz : ℝ) (s : {s : V → ℝ // Measurable s}) :
    Lp (α := V) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := V) ℂ 2 volume :=
  (mulUnitary (isUnimodular_phaseScreen s.2)).trans (fresnelL2 V k dz)

variable (V) in
/-- The multi-slice operator for a stack of real screens (first screen applied first). -/
def multiSlice (k dz : ℝ) :
    List {s : V → ℝ // Measurable s} → (Lp (α := V) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := V) ℂ 2 volume)
  | [] => LinearIsometryEquiv.refl ℂ _
  | s :: l => (splitStep V k dz s).trans (multiSlice k dz l)

theorem multiSlice_cons (k dz : ℝ) (s : {s : V → ℝ // Measurable s}) (l) (f) :
    multiSlice V k dz (s :: l) f =
      multiSlice V k dz l (fresnelL2 V k dz (mulL2 (isUnimodular_phaseScreen s.2) f)) :=
  rfl

/-- **Energy conservation and `L²` stability of multi-slice** for real (non-absorbing) contrast. -/
theorem norm_multiSlice_sub (k dz : ℝ) (l : List {s : V → ℝ // Measurable s})
    (f g : Lp (α := V) ℂ 2 volume) :
    ‖multiSlice V k dz l f - multiSlice V k dz l g‖ = ‖f - g‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- Born (first-order) multi-slice exit spectrum: slices `ηⱼ` at depths `zⱼ`, thickness `dz`. -/
def bornMultiSlice {N : ℕ} (k dz : ℝ) (α : V) (zs : Fin N → ℝ) (ηs : Fin N → V → ℂ) (ξ : V)
    (z : ℝ) : ℂ :=
  Complex.I * k / 2 * dz *
    ∑ j, fresnelPhase k (z - zs j) ξ * (fresnelPhase k (zs j) α * 𝓕 (ηs j) (ξ - α))

/-- **Discrete Fourier slice theorem.** The Born multi-slice exit spectrum is the free phase times
the discrete transform along the beam, `∑ⱼ e^{-2πi zⱼ ζ} η̂ⱼ(ξ - α)`, at the paraboloid
frequency `ζ = π(‖α‖² - ‖ξ‖²)/k`. -/
theorem bornMultiSlice_eq {N : ℕ} (k dz : ℝ) (α : V) (zs : Fin N → ℝ) (ηs : Fin N → V → ℂ)
    (ξ : V) (z : ℝ) :
    bornMultiSlice k dz α zs ηs ξ z = Complex.I * k / 2 * dz * fresnelPhase k z ξ *
      ∑ j, Complex.exp (↑(-2 * π * zs j * paraboloid k ξ α) * Complex.I) * 𝓕 (ηs j) (ξ - α) := by
  rw [bornMultiSlice, mul_assoc (Complex.I * k / 2 * dz) (fresnelPhase k z ξ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := fresnelPhase_tilt k z (zs j) ξ α
  linear_combination (Complex.I * k / 2 * dz * 𝓕 (ηs j) (ξ - α)) * this

end MultiSlice

/-! ### The 3D statement -/

/-- **Paraxial Fresnel beam tomography in 3D** (`V = ℝ²`). For a slab contrast and every plane
`z` behind it: (1) for every `(p, ζ)` with `p ≠ 0`, `𝓕₃η(p, ζ)` is given in closed form by the
back-propagated first-Born exit spectrum under the tilt `tiltFor k p ζ`; (2) the exit spectra over
all tilts determine `η`. -/
theorem paraxialFresnelBeamTomography3D {η η' : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ} {a b : ℝ}
    (hη : IsSlabContrast η a b) (hη' : IsSlabContrast η' a b) (hab : a ≤ b) {k : ℝ}
    (hk : 0 < k) {z : ℝ} (hz : b ≤ z) :
    (∀ p, p ≠ 0 → ∀ ζ, fourier3 η p ζ =
      2 / (Complex.I * k) * starRingEnd ℂ (fresnelPhase k z (p + tiltFor k p ζ)) *
        bornSpec k (tiltFor k p ζ) η a (p + tiltFor k p ζ) z) ∧
    ((∀ α ξ, bornSpec k α η a ξ z = bornSpec k α η' a ξ z) → η = η') :=
  ⟨fun _ hp ζ ↦ fourier3_eq_backprop hη hab hk.ne' hp ζ hz,
    eq_of_bornSpec_eq hη hη' hab hk.ne' hz⟩

end MathlibExt.Analysis.Scattering.ParaxialFresnelBeamTomography3D
