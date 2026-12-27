/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical-Mean Thermoacoustic Tomography

Track I, rung I1. The spherical mean operator on `ℝᵈ = EuclideanSpace ℝ (Fin d)`,
`(M f)(x, r) = ⨍_{S^{d-1}} f(x + r ω) dσ(ω)`, with `σ` Mathlib's surface measure
`(volume).toSphere`.

## Main results

1. **Spherical means, every `d ≥ 1`** (`sphericalMean`, `sphericalMean_zero_radius`,
   `sphericalMean_const`, `norm_sphericalMean_le`): `M f(x,0) = f(x)`, constants are fixed,
   sup bound.
2. **Fourier multiplier, every `d`** (`fourier_sphericalMean`): for integrable `f`,
   `𝓕(M_r f)(ξ) = m_d(r ξ) 𝓕 f(ξ)` with `m_d(v) = ⨍_{S^{d-1}} e^{2πi⟨ω,v⟩} dσ`, `m_d(0) = 1`,
   `|m_d| ≤ 1`. Proved by a measure-preserving shear `(ω, x) ↦ (ω, x + r ω)` and Fubini.
3. **Polar coordinates** (`integral_polar`): `∫ g = ∫_{S^{d-1}} ∫₀^∞ r^{d-1} g(r ω) dr dσ`.
4. **Radial sinc link in `ℝ³`** (`sphereExp_eq`, `sphereArea_three`, `sphereChar_three`,
   `fourier_sphericalMean_three`): `∫_{S²} e^{-i⟨Rω, ζ⟩} dσ = 4π sinc(‖ζ‖R)`, `|S²| = 4π`,
   `m₃(v) = sinc(2π‖v‖)`, so `𝓕(M_r f)(ξ) = sinc(2π r‖ξ‖) 𝓕 f(ξ)`. Route: polar form of the ball
   integral, the exact ball Fourier transform, and differentiation in the radius.
5. **Kirchhoff link** (`hasDerivAt_mul_sinc`, `hasDerivAt_kirchhoff`, `pressureHat_wave`): the
   thermoacoustic pressure `p(x,t) = ∂ₜ(t M_t f(x))` has `𝓕 p(·,t)(ξ) = cos(2π‖ξ‖t) 𝓕 f(ξ)`, which
   solves the Fourier-side wave equation `p̂'' = -(2π‖ξ‖)² p̂`, `p̂(0) = 𝓕 f`, `p̂'(0) = 0`.
6. **Closed-form inversion** (`trRecon_exact`, `fourier_eq_trRecon`, `thermoacoustic_inversion`):
   for every `T > 0`, `𝓕 f(ξ) = (∫₀^T cos(2π‖ξ‖t) P(t) dt) / D(‖ξ‖,T)` with
   `P(t) = ∂ₜ(t 𝓕(M_t f)(ξ))` and `D(ρ,T) = T/2 (1 + sinc(4πρT)) ≥ T/4` (`trDenom_ge`); with
   Fourier inversion, `f = 𝓕⁻(ξ ↦ that quotient)` for continuous integrable `f` with integrable
   `𝓕 f`.
7. **Noise stability** (`norm_trRecon_sub_le`): data perturbed by at most `δ` on `[0, T]` moves
   each reconstructed Fourier mode by at most `4δ`, uniformly in `ξ` and `T`.
   **`L²` stability of the forward map** (`integral_norm_sphericalMean_sq_le`, every `d ≥ 1`):
   `∫ ‖M_r f‖² ≤ ∫ ‖f‖²`.
8. **Nonzero witness** (`fourier_sphericalMean_gaussian_zero`, `sphericalMean_gaussian_ne_zero`):
   for every `d ≥ 1` and `r`, the Gaussian `e^{-π‖x‖²}` has `𝓕(M_r g)(0) = 1`, so `M_r g ≠ 0`.

## Scope (stated plainly)

* **Centers.** The inversion (items 6-7) uses spherical means centred at **every** `x ∈ ℝ³`
  (equivalently, the full-space pressure field `p(x,t)`, `0 ≤ t ≤ T`). Inversion from centres
  restricted to a sphere or a plane (Finch-Patch-Rakesh / Kunyansky formulas) is **NOT proved**.
* **Dimension.** Items 1-3, the `L²` bound and the witness hold for every `d ≥ 1` (in particular
  every `d ≥ 3`). The explicit multiplier (`sinc`), Kirchhoff link and inversion are for `d = 3`
  only. For general `d` the multiplier is the Bessel function
  `Γ(d/2)(π|v|)^{1-d/2} J_{d/2-1}(2π|v|)`;
  Mathlib has no Bessel functions, and this identification is **NOT proved**. The odd/even `d`
  distinction for exact backprojection formulas is therefore not reached.
* **Backprojection.** The closed form is a time-reversal filter on each Fourier mode followed by
  `𝓕⁻`; a spatial-domain filtered-backprojection kernel is **NOT derived**.
* Section 3 duplicates the radial-sinc lemmas of the Track G2 module (PR #590) because that module
  is not on `main` and this rung adds new files only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric Complex FourierTransform
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND

/-! ### Section 1: The spherical mean operator in every dimension -/

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean `ℝᵈ`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Surface measure on the unit sphere `S^{d-1}` (Mathlib's `toSphere` of Lebesgue measure). -/
abbrev σ (d : ℕ) : Measure (sphere (0 : E d) 1) := (volume : Measure (E d)).toSphere

/-- Total surface area `|S^{d-1}| = d · |B^d|`. -/
def sphereArea (d : ℕ) : ℝ := (σ d).real univ

/-- `|S^{d-1}| = d · |B^d|`. -/
theorem sphereArea_eq (d : ℕ) : sphereArea d = d * (volume : Measure (E d)).real (ball 0 1) := by
  simp [sphereArea, Measure.toSphere_real_apply_univ, finrank_euclideanSpace]

/-- The sphere has positive area for `d ≥ 1`. -/
theorem sphereArea_pos {d : ℕ} (hd : 0 < d) : 0 < sphereArea d := by
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  rw [sphereArea_eq]
  have : 0 < (volume : Measure (E d)).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- **Spherical mean operator** `(M f)(x, r) = ⨍_{S^{d-1}} f(x + r ω) dσ(ω)`. -/
def sphericalMean {d : ℕ} (f : E d → ℂ) (x : E d) (r : ℝ) : ℂ :=
  (sphereArea d)⁻¹ • ∫ ω, f (x + r • (ω : E d)) ∂(σ d)

/-- Sphere character `m_d(v) = ⨍_{S^{d-1}} e^{2π i ⟨ω, v⟩} dσ(ω)` (the Fourier multiplier). -/
def sphereChar {d : ℕ} (v : E d) : ℂ :=
  (sphereArea d)⁻¹ • ∫ ω, ((𝐞 ⟪(ω : E d), v⟫ : Circle) : ℂ) ∂(σ d)

/-- `M f(x, 0) = f(x)`. -/
theorem sphericalMean_zero_radius {d : ℕ} (hd : 0 < d) (f : E d → ℂ) (x : E d) :
    sphericalMean f x 0 = f x := by
  have h := (sphereArea_pos hd).ne'
  simp only [sphericalMean, zero_smul, add_zero, integral_const]
  rw [← sphereArea, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Spherical means of constants are constant. -/
theorem sphericalMean_const {d : ℕ} (hd : 0 < d) (c : ℂ) (x : E d) (r : ℝ) :
    sphericalMean (fun _ => c) x r = c := by
  have h := (sphereArea_pos hd).ne'
  simp only [sphericalMean, integral_const]
  rw [← sphereArea, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Sup bound: `‖f‖ ≤ C` everywhere gives `‖M f‖ ≤ C`. -/
theorem norm_sphericalMean_le {d : ℕ} (hd : 0 < d) {f : E d → ℂ} {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (x : E d) (r : ℝ) : ‖sphericalMean f x r‖ ≤ C := by
  have hA := sphereArea_pos hd
  rw [sphericalMean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hA]
  have h1 : ‖∫ ω, f (x + r • (ω : E d)) ∂(σ d)‖ ≤ C * sphereArea d := by
    have := norm_integral_le_of_norm_le_const (μ := σ d) (f := fun ω => f (x + r • (ω : E d)))
      (C := C) (Filter.Eventually.of_forall fun ω => hC _)
    simpa [sphereArea, mul_comm] using this
  rw [inv_mul_le_iff₀ hA]; linarith

/-- `m_d(0) = 1`. -/
theorem sphereChar_zero {d : ℕ} (hd : 0 < d) : sphereChar (0 : E d) = 1 := by
  have h := (sphereArea_pos hd).ne'
  simp only [sphereChar, inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one,
    integral_const]
  rw [← sphereArea, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- `|m_d(v)| ≤ 1`. -/
theorem norm_sphereChar_le {d : ℕ} (hd : 0 < d) (v : E d) : ‖sphereChar v‖ ≤ 1 := by
  have := norm_sphericalMean_le hd (f := fun y : E d => ((𝐞 ⟪y, v⟫ : Circle) : ℂ)) (C := 1)
    (fun y => by simp) 0 1
  simpa [sphericalMean, sphereChar] using this

/-- The shear `(ω, x) ↦ (ω, x + r ω)` preserves `σ × Lebesgue`. -/
theorem measurePreserving_shear {d : ℕ} (r : ℝ) :
    MeasurePreserving (fun p : sphere (0 : E d) 1 × E d => (p.1, p.2 + r • (p.1 : E d)))
      ((σ d).prod volume) ((σ d).prod volume) :=
  (MeasurePreserving.id (σ d)).skew_product (g := fun ω x => x + r • (ω : E d))
    (by fun_prop) (Filter.Eventually.of_forall fun ω => map_add_right_eq_self _ _)

/-- `(ω, x) ↦ g(x + r ω)` is integrable on `σ × Lebesgue` when `g` is integrable. -/
theorem integrable_shear {d : ℕ} {F : Type*} [NormedAddCommGroup F] {g : E d → F}
    (hg : Integrable g) (r : ℝ) :
    Integrable (fun p : sphere (0 : E d) 1 × E d => g (p.2 + r • (p.1 : E d)))
      ((σ d).prod volume) := by
  have h0 : Integrable (fun p : sphere (0 : E d) 1 × E d => g p.2) ((σ d).prod volume) :=
    hg.comp_snd (σ d)
  exact ((measurePreserving_shear r).integrable_comp h0.aestronglyMeasurable).mpr h0

/-- **Fourier multiplier identity** (every `d`): `𝓕(M_r f)(ξ) = m_d(r ξ) · 𝓕 f(ξ)`. -/
theorem fourier_sphericalMean {d : ℕ} {f : E d → ℂ} (hf : Integrable f) (r : ℝ) (ξ : E d) :
    𝓕 (fun x => sphericalMean f x r) ξ = sphereChar (r • ξ) * 𝓕 f ξ := by
  set F : sphere (0 : E d) 1 × E d → ℂ :=
    fun p => ((𝐞 (-⟪p.2, ξ⟫) : Circle) : ℂ) * f (p.2 + r • (p.1 : E d)) with hF
  have hFi : Integrable F ((σ d).prod volume) := by
    refine (integrable_shear hf r).bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (by fun_prop : Continuous fun p : sphere (0 : E d) 1 × E d =>
        ((𝐞 (-⟪p.2, ξ⟫) : Circle) : ℂ)).aestronglyMeasurable
    · simp
  rw [Real.fourier_eq]
  simp only [sphericalMean, Circle.smul_def, smul_eq_mul]
  have h1 : ∀ x : E d, ((𝐞 (-⟪x, ξ⟫) : Circle) : ℂ) * ((sphereArea d)⁻¹ •
      ∫ ω, f (x + r • (ω : E d)) ∂(σ d)) =
      (sphereArea d)⁻¹ • ∫ ω, F (ω, x) ∂(σ d) := by
    intro x
    rw [mul_smul_comm, ← integral_const_mul]
  simp_rw [h1]
  rw [integral_smul, integral_integral_swap (f := fun x ω => F (ω, x)) ?_]
  · have h2 : ∀ ω : sphere (0 : E d) 1, ∫ x, F (ω, x) =
        ((𝐞 ⟪(ω : E d), r • ξ⟫ : Circle) : ℂ) * ∫ x, ((𝐞 (-⟪x, ξ⟫) : Circle) : ℂ) * f x := by
      intro ω
      simp only [hF]
      rw [← integral_const_mul]
      have := integral_add_right_eq_self (μ := (volume : Measure (E d)))
        (fun y => ((𝐞 (-⟪y - r • (ω : E d), ξ⟫) : Circle) : ℂ) * f y) (r • (ω : E d))
      simp only [add_sub_cancel_right] at this
      rw [this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm ξ]
      congr 3
      ring
    simp_rw [h2]
    rw [integral_mul_const, sphereChar, smul_mul_assoc, Real.fourier_eq]
    simp only [Circle.smul_def, smul_eq_mul]
  · exact hFi.swap


/-! ### Section 2: Polar coordinates -/

/-- Integral against `volumeIoiPow n` as a weighted integral over `(0, ∞)`. -/
theorem integral_volumeIoiPow (n : ℕ) (h : ℝ → ℂ) :
    ∫ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), (r ^ n : ℝ) • h r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ n) • h a]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **Polar coordinates** on `ℝᵈ`: `∫ g = ∫_{S^{d-1}} ∫₀^∞ r^{d-1} g(r ω) dr dσ(ω)`. -/
theorem integral_polar {d : ℕ} (hd : 0 < d) {g : E d → ℂ} (hg : Integrable g) :
    ∫ x, g x = ∫ ω, (∫ r in Ioi (0 : ℝ), (r ^ (d - 1) : ℝ) • g (r • (ω : E d))) ∂(σ d) := by
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hdim : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  set G : sphere (0 : E d) 1 × Ioi (0 : ℝ) → ℂ := fun p => g ((p.2 : ℝ) • (p.1 : E d)) with hG
  have hcomp : ∀ x : ({(0 : E d)}ᶜ : Set (E d)), G (homeomorphUnitSphereProd (E d) x) = g x := by
    intro x
    simp only [hG, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
  have hGi : Integrable G ((σ d).prod (Measure.volumeIoiPow (d - 1))) := by
    have h1 := hmp.integrable_comp_emb (g := G) (Homeomorph.measurableEmbedding _)
    rw [← h1]
    have : G ∘ homeomorphUnitSphereProd (E d) = fun x : ({(0 : E d)}ᶜ : Set (E d)) => g x :=
      funext hcomp
    rw [this, show (fun x : ({(0 : E d)}ᶜ : Set (E d)) => g x) = g ∘ Subtype.val from rfl,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  calc ∫ x, g x = ∫ x : ({(0 : E d)}ᶜ : Set (E d)), g x ∂((volume : Measure (E d)).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, G p ∂((σ d).prod (Measure.volumeIoiPow (d - 1))) := by
        rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) G]
        simp_rw [hcomp]
    _ = _ := by
        rw [integral_prod G hGi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        exact integral_volumeIoiPow (d - 1) (fun r => g (r • (ω : E d)))

/-! ### Section 3: Radial sinc Fourier transform in `ℝ³`

Duplicated verbatim from the Track G2 module `ExactMieSphericalScatterer3D` (atlas-lean PR #590,
not yet on `main`; this rung adds new files only). -/

section RadialFourier

/-- The plane `ℝ² = EuclideanSpace ℝ (Fin 2)` (slices of `ℝ³`). -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Slicing `ℝ³ ≃ ℝ × ℝ²`, `x ↦ (x₀, (x₁, x₂))`. -/
def sliceEquiv : R3 ≃ᵐ ℝ × R2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

/-- The slicing equivalence is volume preserving. -/
theorem measurePreserving_sliceEquiv : MeasurePreserving sliceEquiv volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h3.comp h2).comp h1

/-- The first slice coordinate is `x₀`. -/
theorem sliceEquiv_fst (x : R3) : (sliceEquiv x).1 = x 0 := rfl

/-- `‖x‖² = x₀² + ‖(x₁, x₂)‖²`. -/
theorem norm_sq_eq_slice (x : R3) : ‖x‖ ^ 2 = (sliceEquiv x).1 ^ 2 + ‖(sliceEquiv x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, sliceEquiv_fst]
  simp [sliceEquiv, Fin.sum_univ_succ]
  rfl

/-- The unit disc has area `π`. -/
theorem volume_real_ball_R2 : (volume : Measure R2).real (ball 0 1) = Real.pi := by
  simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]

/-- 2D radial integration. -/
theorem integral_R2_radial (g : ℝ → ℂ) :
    ∫ y : R2, g ‖y‖ = (2 * Real.pi : ℝ) • ∫ s in Ioi (0 : ℝ), s • g s := by
  rw [integral_fun_norm_addHaar (volume : Measure R2) g, volume_real_ball_R2]
  simp [finrank_euclideanSpace]
  ring

/-- `s ↦ √(t² + s²)` maps `(0, ∞)` onto `(|t|, ∞)`. -/
theorem image_sqrt_Ioi (t : ℝ) :
    (fun s : ℝ => Real.sqrt (t ^ 2 + s ^ 2)) '' Ioi 0 = Ioi |t| := by
  ext r
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  · intro hr
    have hr0 : 0 ≤ r := (abs_nonneg t).trans hr.le
    have ht2 : t ^ 2 < r ^ 2 := by
      rw [← sq_abs t]; exact pow_lt_pow_left₀ hr (abs_nonneg t) two_ne_zero
    refine ⟨Real.sqrt (r ^ 2 - t ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith), show t ^ 2 + (r ^ 2 - t ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hr0]

/-- The substitution `r = √(t² + s²)`. -/
theorem integral_Ioi_sqrt_subst (t : ℝ) (g : ℝ → ℂ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) * g (Real.sqrt (t ^ 2 + s ^ 2)) =
      ∫ r in Ioi |t|, (r : ℂ) * g r := by
  set φ : ℝ → ℝ := fun s => Real.sqrt (t ^ 2 + s ^ 2) with hφ
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < t ^ 2 + s ^ 2 := fun s hs => by
    have : 0 < s := hs; positivity
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (s / φ s) (Ioi 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => t ^ 2 + s ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add (t ^ 2))
    have h2 := (Real.hasDerivAt_sqrt (hpos s hs).ne').comp s h1
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [φ]
    field_simp
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    simp only [φ] at hab
    have := Real.sqrt_inj (hpos a ha).le (hpos b hb).le |>.mp hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun r => (r : ℂ) * g r)
  rw [image_sqrt_Ioi] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hφpos : 0 < φ s := Real.sqrt_pos.mpr (hpos s hs)
  have hs0 : 0 < s := hs
  rw [abs_of_pos (div_pos hs0 hφpos), Complex.real_smul]
  simp only [φ] at hφpos ⊢
  have hne : ((Real.sqrt (t ^ 2 + s ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
  push_cast
  field_simp

/-- `∫_{-r}^{r} e^{-iqt} dt = 2 r sinc(q r)` for `r > 0`. -/
theorem integral_window_exp (q : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (if |t| < r then exp (-(I * q * t)) else 0) = 2 * r * Real.sinc (q * r) := by
  have hset : {t : ℝ | |t| < r} = Ioo (-r) r := by ext t; simp [abs_lt]
  have h1 : (fun t : ℝ => if |t| < r then exp (-(I * q * t)) else 0) =
      (Ioo (-r) r).indicator (fun t : ℝ => exp (-(I * q * t))) := by
    ext t; rw [← hset]; simp [Set.indicator_apply]
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hq : q = 0
  · subst hq; simp; ring
  have hc : (-(I * q) : ℂ) ≠ 0 := by simp [hq, I_ne_zero]
  have h2 : (fun t : ℝ => exp (-(I * q * t))) = fun t : ℝ => exp ((-(I * q)) * t) := by
    ext t; ring_nf
  rw [h2, integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hq hr.ne')]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : exp (-(I * q) * r) = Complex.cos (q * r) - Complex.sin (q * r) * I := by
    rw [show -(I * q) * r = ((-(q * r) : ℂ)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; ring
  have e2 : exp (-(I * q) * (-r : ℝ)) = Complex.cos (q * r) + Complex.sin (q * r) * I := by
    rw [show -(I * q) * ((-r : ℝ) : ℂ) = ((q * r : ℂ)) * I by push_cast; ring, Complex.exp_mul_I]
  rw [e1, e2]
  push_cast
  field_simp
  ring_nf

/-- `∫_{-r}^{r} c dt = 2 r c` for `r > 0`. -/
theorem integral_window_const (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (if |t| < r then c else 0) = 2 * r * c := by
  have h1 : (fun t : ℝ => if |t| < r then c else 0) = (Ioo (-r) r).indicator (fun _ => c) := by
    ext t; simp [Set.indicator_apply, abs_lt]
  rw [h1, integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

/-- Radial Fourier integral along the first axis. -/
theorem integral_radial_exp_axis (f : ℝ → ℂ) (hf : Measurable f)
    (hint : Integrable (fun x : R3 => f ‖x‖)) (q : ℝ) :
    ∫ x : R3, f ‖x‖ * exp (-(I * q * x 0)) =
      (4 * Real.pi : ℝ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r * Real.sinc (q * r) := by
  set G : ℝ × R2 → ℂ := fun p => f (Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) * exp (-(I * q * p.1))
    with hG
  have hGe : ∀ x : R3, f ‖x‖ * exp (-(I * q * x 0)) = G (sliceEquiv x) := by
    intro x
    simp only [hG]
    rw [← sliceEquiv_fst x, ← norm_sq_eq_slice, Real.sqrt_sq (norm_nonneg _)]
  have hF : Integrable (fun x : R3 => f ‖x‖ * exp (-(I * q * x 0))) := by
    refine hint.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [show -(I * q * (x 0 : ℂ)) = ((-(q * x 0) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hGint : Integrable G (volume.prod volume) := by
    have hmp := measurePreserving_sliceEquiv
    refine (hmp.integrable_comp_emb sliceEquiv.measurableEmbedding).mp ?_
    have : G ∘ sliceEquiv = fun x : R3 => f ‖x‖ * exp (-(I * q * x 0)) := by
      funext x; exact (hGe x).symm
    rw [this]; exact hF
  simp_rw [hGe]
  rw [measurePreserving_sliceEquiv.integral_comp' (g := G)]
  change ∫ p, G p ∂(volume.prod volume) = _
  rw [integral_prod G hGint]
  -- inner 2D integral
  set H : ℝ → ℝ → ℂ := fun t r =>
    if |t| < r then ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) * exp (-(I * q * t)) else 0
    with hH
  have hinner : ∀ t : ℝ, ∫ y : R2, G (t, y) = ∫ r : ℝ, H t r := by
    intro t
    simp only [hG]
    rw [integral_mul_const]
    have h2 := integral_R2_radial (fun ρ => f (Real.sqrt (t ^ 2 + ρ ^ 2)))
    rw [h2]
    simp_rw [Complex.real_smul]
    rw [integral_Ioi_sqrt_subst t f]
    have h3 : (fun r : ℝ => H t r) = (Ioi |t|).indicator
        (fun r => ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) * exp (-(I * q * t))) := by
      funext r; simp [hH, Set.indicator_apply]
    rw [h3, integral_indicator measurableSet_Ioi, integral_mul_const, integral_const_mul]
  simp_rw [hinner]
  -- swap
  have hHmeas : Measurable (Function.uncurry H) := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) ?_ measurable_const
    have : Measurable fun p : ℝ × ℝ => f p.2 := hf.comp measurable_snd
    fun_prop
  have hHint : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [integrable_prod_iff' hHmeas.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun r => ?_
      have heq : (fun t => Function.uncurry H (t, r)) = (Ioo (-r) r).indicator
          (fun t : ℝ => ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) * exp (-(I * q * t))) := by
        funext t; simp [hH, Set.indicator_apply, abs_lt]
      rw [heq]
      exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
        |>.integrable_indicator measurableSet_Ioo
    · have hrad : IntegrableOn (fun y : ℝ => y ^ 2 • f y) (Ioi 0) := by
        have := (integrable_fun_norm_addHaar (volume : Measure R3) (f := f)).mp hint
        simpa [finrank_euclideanSpace] using this
      have heq : (fun r => ∫ t, ‖Function.uncurry H (t, r)‖) = (Ioi 0).indicator
          (fun r => (4 * Real.pi) * ‖r ^ 2 • f r‖) := by
        funext r
        have hn : ∀ t, ‖Function.uncurry H (t, r)‖ =
            if |t| < r then 2 * Real.pi * (|r| * ‖f r‖) else 0 := by
          intro t
          simp only [Function.uncurry_apply_pair, hH]
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul,
              show -(I * q * (t : ℂ)) = ((-(q * t) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
            ring
          · simp
        simp_rw [hn]
        by_cases hr : 0 < r
        · rw [integral_window_const _ hr, Set.indicator_of_mem (show r ∈ Ioi 0 from hr),
            norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (pow_pos hr 2)]
          ring
        · rw [Set.indicator_of_notMem (show r ∉ Ioi 0 from hr)]
          have : ∀ t : ℝ, ¬ |t| < r := fun t h => hr ((abs_nonneg t).trans_lt h)
          simp [this]
      rw [heq]
      exact IntegrableOn.integrable_indicator (hrad.norm.const_mul _) measurableSet_Ioi
  rw [integral_integral_swap hHint]
  have hcol : ∀ r : ℝ, ∫ t, H t r = (Ioi 0).indicator (fun r : ℝ =>
      ((4 * Real.pi : ℝ) : ℂ) * ((r : ℂ) ^ 2 * f r * Real.sinc (q * r))) r := by
    intro r
    by_cases hr : 0 < r
    · have hfac : (fun t => H t r) = fun t => ((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) * f r) *
          (if |t| < r then exp (-(I * q * t)) else 0) := by
        funext t; simp only [hH, mul_ite, mul_zero]
      rw [hfac, integral_const_mul, integral_window_exp q hr,
        Set.indicator_of_mem (show r ∈ Ioi 0 from hr)]
      push_cast; ring
    · rw [Set.indicator_of_notMem (show r ∉ Ioi 0 from hr)]
      have : ∀ t : ℝ, ¬ |t| < r := fun t h => hr ((abs_nonneg t).trans_lt h)
      simp [hH, this]
  simp_rw [hcol]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]

/-- **Spherical-sinc radial Fourier transform** in `ℝ³`. -/
theorem integral_radial_exp (f : ℝ → ℂ) (hf : Measurable f)
    (hint : Integrable (fun x : R3 => f ‖x‖)) (ξ : R3) :
    ∫ x : R3, f ‖x‖ * exp (-(I * (⟪x, ξ⟫ : ℝ))) =
      (4 * Real.pi : ℝ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r * Real.sinc (‖ξ‖ * r) := by
  set w : R3 := EuclideanSpace.single 0 ‖ξ‖ with hw
  have hnw : ‖ξ‖ = ‖w‖ := by simp [hw]
  set ρ : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (ξ - w))ᗮ with hρ
  have hρξ : ρ ξ = w := Submodule.reflection_sub hnw
  have hint' : ∀ y : R3, ⟪ρ y, ξ⟫ = ‖ξ‖ * y 0 := by
    intro y
    have : ξ = ρ w := by rw [← hρξ, hρ, Submodule.reflection_reflection]
    rw [this, LinearIsometryEquiv.inner_map_map, hw, EuclideanSpace.inner_single_right]
    simp
  rw [← integral_radial_exp_axis f hf hint ‖ξ‖]
  rw [← (ρ.measurePreserving).integral_comp ρ.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [LinearIsometryEquiv.norm_map, hint']
  push_cast; ring_nf
end RadialFourier

section UniformSphere

/-- Uniform-sphere (Rayleigh–Gans) form factor
`Φ_R(q) = 4π (sin qR − qR cos qR) / q³`, with the limit `4πR³/3` at `q = 0`. -/
def sphereFormFactor (R q : ℝ) : ℝ :=
  if q = 0 then 4 * Real.pi / 3 * R ^ 3
  else 4 * Real.pi * (Real.sin (q * R) - q * R * Real.cos (q * R)) / q ^ 3

/-- `∫₀^R r² sinc(q r) dr = Φ_R(q) / (4π)`. -/
theorem integral_sq_sinc (R q : ℝ) :
    ∫ r in (0 : ℝ)..R, r ^ 2 * Real.sinc (q * r) = sphereFormFactor R q / (4 * Real.pi) := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  by_cases hq : q = 0
  · subst hq
    have h0 : (fun r : ℝ => r ^ 2 * Real.sinc (0 * r)) = fun r => r ^ 2 := by
      funext r; simp
    rw [h0, integral_pow]
    simp [sphereFormFactor]
    field_simp
    ring
  have hcongr : ∀ r : ℝ, r ^ 2 * Real.sinc (q * r) = r * Real.sin (q * r) / q := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    rw [Real.sinc_of_ne_zero (mul_ne_zero hq hr)]
    field_simp
  simp_rw [hcongr]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun r => (Real.sin (q * r) - q * r * Real.cos (q * r)) / q ^ 3)
      (r * Real.sin (q * r) / q) r := by
    intro r _
    have h1 : HasDerivAt (fun r => q * r) q r := by simpa using (hasDerivAt_id r).const_mul q
    have hs := h1.sin
    have hc := h1.cos
    have := ((hs.sub (h1.mul hc)).div_const (q ^ 3))
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sphereFormFactor, hq, ite_false, mul_zero, zero_mul, Real.sin_zero, sub_zero,
    zero_div]
  field_simp

/-- **Exact uniform-sphere Fourier transform**:
`∫_{B(0,R)} e^{-i⟨x,ξ⟩} dx = 4π (sin qR − qR cos qR)/q³`, `q = ‖ξ‖`. -/
theorem integral_ball_exp {R : ℝ} (hR : 0 ≤ R) (ξ : R3) :
    ∫ x in ball (0 : R3) R, exp (-(I * (⟪x, ξ⟫ : ℝ))) = sphereFormFactor R ‖ξ‖ := by
  set f₀ : ℝ → ℂ := (Iio R).indicator fun _ => 1 with hf₀
  have hmeas : Measurable f₀ := measurable_const.indicator measurableSet_Iio
  have hball : ∀ x : R3, f₀ ‖x‖ = (ball (0 : R3) R).indicator (fun _ => (1 : ℂ)) x := by
    intro x
    by_cases h : ‖x‖ < R
    · rw [Set.indicator_of_mem (show x ∈ ball (0 : R3) R from mem_ball_zero_iff.mpr h), hf₀,
        Set.indicator_of_mem (show ‖x‖ ∈ Iio R from h)]
    · rw [Set.indicator_of_notMem (show x ∉ ball (0 : R3) R from fun h' =>
        h (mem_ball_zero_iff.mp h')), hf₀, Set.indicator_of_notMem (show ‖x‖ ∉ Iio R from h)]
  have hint : Integrable (fun x : R3 => f₀ ‖x‖) := by
    rw [show (fun x : R3 => f₀ ‖x‖) = (ball (0 : R3) R).indicator (fun _ => (1 : ℂ)) from
      funext hball]
    exact (integrableOn_const (measure_ball_lt_top).ne).integrable_indicator measurableSet_ball
  have key := integral_radial_exp f₀ hmeas hint ξ
  rw [← integral_indicator measurableSet_ball]
  have hl : (fun x : R3 => f₀ ‖x‖ * exp (-(I * (⟪x, ξ⟫ : ℝ)))) =
      (ball (0 : R3) R).indicator (fun x => exp (-(I * (⟪x, ξ⟫ : ℝ)))) := by
    funext x; rw [hball]
    by_cases h : x ∈ ball (0 : R3) R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [← hl, key]
  have hr : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f₀ r * Real.sinc (‖ξ‖ * r) =
      ((∫ r in (0 : ℝ)..R, r ^ 2 * Real.sinc (‖ξ‖ * r) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases h0 : 0 < r <;> by_cases h1 : r < R <;>
      simp [Set.indicator_apply, hf₀, h0, h1]
  rw [hr, integral_sq_sinc]
  push_cast
  field_simp

end UniformSphere

/-! ### Section 4: Archimedes / Kirchhoff sinc law on `S²` -/

/-- The sphere integral `S_ζ(r) = ∫_{S²} e^{-i⟨r ω, ζ⟩} dσ(ω)`. -/
def sphereExp (ζ : R3) (r : ℝ) : ℂ := ∫ ω, exp (-(I * (⟪r • (ω : R3), ζ⟫ : ℝ))) ∂(σ 3)

/-- `(r, ω) ↦ r ω` is continuous. -/
theorem continuous_smul_sphere {α : Type*} [TopologicalSpace α] {a : α → ℝ}
    {b : α → sphere (0 : R3) 1} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => a p • (b p : R3) :=
  ha.smul (continuous_subtype_val.comp hb)

/-- `x ↦ e^{-i⟨x,ζ⟩}` is continuous. -/
theorem continuous_exp_inner (ζ : R3) : Continuous fun x : R3 => exp (-(I * (⟪x, ζ⟫ : ℝ))) := by
  fun_prop

/-- `r ↦ S_ζ(r)` is continuous (compact sphere, continuous integrand). -/
theorem continuous_sphereExp (ζ : R3) : Continuous (sphereExp ζ) := by
  have h := continuous_parametric_integral_of_continuous (μ := σ 3) (s := univ)
    (f := fun r (ω : sphere (0 : R3) 1) => exp (-(I * (⟪r • (ω : R3), ζ⟫ : ℝ))))
    ((continuous_exp_inner ζ).comp (continuous_smul_sphere continuous_fst continuous_snd))
    isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

/-- `|e^{-i⟨x,ζ⟩}| = 1`. -/
theorem norm_exp_inner (x ζ : R3) : ‖exp (-(I * (⟪x, ζ⟫ : ℝ)))‖ = 1 := by
  rw [show -(I * ((⟪x, ζ⟫ : ℝ) : ℂ)) = ((-⟪x, ζ⟫ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Polar form of the ball integral: `∫_{B(0,R)} e^{-i⟨x,ζ⟩} = ∫₀^R r² S_ζ(r) dr`. -/
theorem integral_ball_exp_polar (ζ : R3) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in ball (0 : R3) R, exp (-(I * (⟪x, ζ⟫ : ℝ))) =
      ∫ r in (0 : ℝ)..R, (r ^ 2 : ℂ) * sphereExp ζ r := by
  set e : R3 → ℂ := fun x => exp (-(I * (⟪x, ζ⟫ : ℝ))) with he
  have hint : Integrable ((ball (0 : R3) R).indicator e) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    have : IsFiniteMeasure ((volume : Measure R3).restrict (ball 0 R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact Integrable.of_bound (μ := (volume : Measure R3).restrict (ball 0 R))
      (continuous_exp_inner ζ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_exp_inner x ζ).le)
  rw [← integral_indicator measurableSet_ball, integral_polar (by norm_num) hint]
  have hinner : ∀ ω : sphere (0 : R3) 1, ∫ r in Ioi (0 : ℝ), (r ^ (3 - 1) : ℝ) •
      (ball (0 : R3) R).indicator e (r • (ω : R3)) =
      ∫ r in (0 : ℝ)..R, (r ^ 2 : ℂ) * e (r • (ω : R3)) := by
    intro ω
    rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have hω : ‖(ω : R3)‖ = 1 := by simp
    by_cases h0 : 0 < r
    · have hn : ‖r • (ω : R3)‖ = r := by
        rw [norm_smul, hω, Real.norm_eq_abs, abs_of_pos h0, mul_one]
      by_cases h1 : r < R
      · simp [h0, h1, hn, Complex.real_smul]
      · simp [h0, h1, hn]
    · simp [h0]
  simp_rw [hinner]
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc 0 R)) :=
    isFiniteMeasure_restrict.mpr (by simp [Set.uIoc_of_le hR])
  rw [← intervalIntegral_integral_swap]
  · refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [sphereExp, he]
    rw [integral_const_mul]
  · have hc : Continuous (Function.uncurry
        fun (r : ℝ) (ω : sphere (0 : R3) 1) => (r ^ 2 : ℂ) * e (r • (ω : R3))) :=
      (by fun_prop : Continuous fun p : ℝ × sphere (0 : R3) 1 => ((p.1 : ℂ) ^ 2)).mul
        ((continuous_exp_inner ζ).comp (continuous_smul_sphere continuous_fst continuous_snd))
    have h1 := (hc.continuousOn (s := Icc 0 R ×ˢ univ)).integrableOn_compact
      (μ := (volume : Measure ℝ).prod (σ 3)) (isCompact_Icc.prod isCompact_univ)
    rw [Set.uIoc_of_le hR, ← Measure.restrict_univ (μ := σ 3), Measure.prod_restrict]
    exact h1.mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)

/-- **Archimedes / Kirchhoff sinc law on `S²`**: `∫_{S²} e^{-i⟨R ω, ζ⟩} dσ = 4π sinc(‖ζ‖ R)`. -/
theorem sphereExp_eq (ζ : R3) {R : ℝ} (hR : 0 < R) :
    sphereExp ζ R = (4 * Real.pi : ℝ) * Real.sinc (‖ζ‖ * R) := by
  set g : ℝ → ℂ := fun r => (r ^ 2 : ℂ) * sphereExp ζ r with hg
  set h : ℝ → ℂ := fun r => (r ^ 2 : ℂ) * ((4 * Real.pi : ℝ) * Real.sinc (‖ζ‖ * r)) with hh
  have hgc : Continuous g := by
    have := continuous_sphereExp ζ
    fun_prop
  have hhc : Continuous h := by
    have := Real.continuous_sinc
    fun_prop
  have heq : ∀ u : ℝ, 0 ≤ u → ∫ r in (0 : ℝ)..u, g r = ∫ r in (0 : ℝ)..u, h r := by
    intro u hu
    rw [← integral_ball_exp_polar ζ hu, integral_ball_exp hu]
    have h4 := integral_sq_sinc u ‖ζ‖
    have h5 : ∫ r in (0 : ℝ)..u, h r =
        ((4 * Real.pi : ℝ) : ℂ) * ((∫ r in (0 : ℝ)..u, r ^ 2 * Real.sinc (‖ζ‖ * r) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hh]; push_cast; ring
    rw [h5, h4]
    have : (4 * Real.pi) ≠ 0 := by positivity
    push_cast
    field_simp
  have d1 := (hgc.integral_hasStrictDerivAt 0 R).hasDerivAt
  have d2 := (hhc.integral_hasStrictDerivAt 0 R).hasDerivAt
  have hev : (fun u => ∫ r in (0 : ℝ)..u, g r) =ᶠ[nhds R] fun u => ∫ r in (0 : ℝ)..u, h r := by
    filter_upwards [Ioi_mem_nhds hR] with u hu using heq u (le_of_lt hu)
  have hgh : g R = h R := (d1.congr_of_eventuallyEq hev.symm).unique d2
  simp only [hg, hh] at hgh
  have hR2 : ((R : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  exact mul_left_cancel₀ hR2 hgh

/-! ### Section 5: `ℝ³` sinc multiplier, Kirchhoff pressure, closed-form inversion -/

/-- `S_0(R) = |S²|`. -/
theorem sphereExp_zero_vec (R : ℝ) : sphereExp 0 R = (sphereArea 3 : ℂ) := by
  simp [sphereExp, sphereArea, integral_const]

/-- `|S²| = 4π`. -/
theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  have h := sphereExp_eq (0 : R3) one_pos
  rw [sphereExp_zero_vec] at h
  simp only [norm_zero, zero_mul, Real.sinc_zero] at h
  have h2 : ((sphereArea 3 : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by rw [h]; push_cast; ring
  exact_mod_cast h2

/-- **Radial sinc link in `ℝ³`**: `m₃(v) = ⨍_{S²} e^{2πi⟨ω,v⟩} dσ = sinc(2π‖v‖)`. -/
theorem sphereChar_three (v : R3) : sphereChar v = Real.sinc (2 * Real.pi * ‖v‖) := by
  have h := sphereExp_eq (-((2 * Real.pi) • v)) one_pos
  have h1 : sphereExp (-((2 * Real.pi) • v)) 1 =
      ∫ ω, ((𝐞 ⟪(ω : R3), v⟫ : Circle) : ℂ) ∂(σ 3) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.fourierChar_apply, one_smul, inner_neg_right, real_inner_smul_right]
    congr 1
    push_cast; ring
  rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos, mul_one] at h
  rw [sphereChar, h, sphereArea_three]
  have : (4 * Real.pi) ≠ 0 := by positivity
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- **Fourier multiplier of `M_r` in `ℝ³`**: `𝓕(M_r f)(ξ) = sinc(2π r ‖ξ‖) 𝓕 f(ξ)`. -/
theorem fourier_sphericalMean_three {f : R3 → ℂ} (hf : Integrable f) (r : ℝ) (ξ : R3) :
    𝓕 (fun x => sphericalMean f x r) ξ = Real.sinc (2 * Real.pi * ‖ξ‖ * r) * 𝓕 f ξ := by
  rw [fourier_sphericalMean hf, sphereChar_three, norm_smul, Real.norm_eq_abs]
  congr 2
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h]; ring_nf
  · rw [abs_of_neg h, ← Real.sinc_neg]; ring_nf

/-- `t · sinc(c t)` has derivative `cos(c t)` (the Kirchhoff `∂ₜ(t M_t)` symbol). -/
theorem hasDerivAt_mul_sinc (c t : ℝ) :
    HasDerivAt (fun s => s * Real.sinc (c * s)) (Real.cos (c * t)) t := by
  by_cases hc : c = 0
  · subst hc
    simpa using hasDerivAt_id' t
  · have heq : (fun s => s * Real.sinc (c * s)) = fun s => Real.sin (c * s) / c := by
      funext s
      by_cases hs : s = 0
      · subst hs; simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hc hs)]; field_simp
    rw [heq]
    have h1 : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    convert h1.sin.div_const c using 1
    field_simp

/-- **Kirchhoff link (Fourier side)**: for `d = 3` the thermoacoustic pressure
`p(x,t) = ∂ₜ (t · M_t f(x))` has `𝓕 p(·,t)(ξ) = cos(2π‖ξ‖t) 𝓕 f(ξ)`. -/
theorem hasDerivAt_kirchhoff {f : R3 → ℂ} (hf : Integrable f) (ξ : R3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * 𝓕 (fun x => sphericalMean f x s) ξ)
      (Real.cos (2 * Real.pi * ‖ξ‖ * t) * 𝓕 f ξ) t := by
  have h := (hasDerivAt_mul_sinc (2 * Real.pi * ‖ξ‖) t).ofReal_comp.mul_const (𝓕 f ξ)
  convert h using 1
  funext s
  rw [fourier_sphericalMean_three hf]
  push_cast; ring

/-- The Fourier-side thermoacoustic pressure `p̂(t) = cos(2πρt) F` solves the wave ODE
`p̂'' = -(2πρ)² p̂` with `p̂(0) = F`, `p̂'(0) = 0` (the Fourier form of `∂ₜ²p = Δp`). -/
theorem pressureHat_wave (ρ : ℝ) (F : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.cos (2 * Real.pi * ρ * s) : ℂ) * F)
        ((-(2 * Real.pi * ρ) * Real.sin (2 * Real.pi * ρ * t) : ℝ) * F) t ∧
      HasDerivAt (fun s : ℝ => ((-(2 * Real.pi * ρ) * Real.sin (2 * Real.pi * ρ * s) : ℝ) : ℂ) * F)
        (-((2 * Real.pi * ρ) ^ 2 : ℝ) * ((Real.cos (2 * Real.pi * ρ * t) : ℂ) * F)) t := by
  have h1 : HasDerivAt (fun s => 2 * Real.pi * ρ * s) (2 * Real.pi * ρ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * ρ)
  constructor
  · have := (h1.cos.ofReal_comp).mul_const F
    convert this using 1
    push_cast; ring
  · have := ((h1.sin.const_mul (-(2 * Real.pi * ρ))).ofReal_comp).mul_const F
    convert this using 1
    push_cast; ring

/-- Time-reversal normalizer `D(ρ,T) = ∫₀^T cos²(2πρt) dt = T/2 (1 + sinc(4πρT))`. -/
def trDenom (ρ T : ℝ) : ℝ := T / 2 * (1 + Real.sinc (4 * Real.pi * ρ * T))

/-- `∫₀^T cos²(c t) dt = T/2 (1 + sinc(2cT))`. -/
theorem integral_cos_sq_mul (c T : ℝ) (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, Real.cos (c * t) ^ 2 = T / 2 * (1 + Real.sinc (2 * c * T)) := by
  by_cases hc : c = 0
  · subst hc; simp; ring
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t => t / 2 + Real.sin (2 * c * t) / (4 * c))
      (Real.cos (c * t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun t => 2 * c * t) (2 * c) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * c)
    have := ((hasDerivAt_id t).div_const 2).add (h1.sin.div_const (4 * c))
    refine this.congr_deriv ?_
    rw [show 2 * c * t = 2 * (c * t) by ring, Real.cos_two_mul]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hT.ne')]
  simp
  field_simp
  ring

/-- `sinc ≥ -1/2` everywhere. -/
theorem neg_half_le_sinc (x : ℝ) : -(1 / 2) ≤ Real.sinc x := by
  rcases lt_or_ge |x| Real.pi with h | h
  · linarith [Real.sinc_pos h]
  · have hx : x ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h; linarith [Real.pi_pos]
    have hax : 0 < |x| := abs_pos.mpr hx
    have h3 : |Real.sinc x| ≤ 1 / |x| := by
      rw [Real.sinc_of_ne_zero hx, abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)
    have h4 : 1 / |x| ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hax two_pos]; linarith [Real.pi_gt_three]
    linarith [neg_abs_le (Real.sinc x)]

/-- `D(ρ,T) ≥ T/4`. -/
theorem trDenom_ge (ρ : ℝ) {T : ℝ} (hT : 0 < T) : T / 4 ≤ trDenom ρ T := by
  have := neg_half_le_sinc (4 * Real.pi * ρ * T)
  unfold trDenom; nlinarith

/-- `D(ρ,T) > 0`. -/
theorem trDenom_pos (ρ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < trDenom ρ T :=
  lt_of_lt_of_le (by positivity) (trDenom_ge ρ hT)

/-- Time-reversal (filtered backprojection in time) reconstruction of one Fourier mode from
pressure data `P` on `[0, T]`: `(∫₀^T cos(2πρt) P(t) dt) / D(ρ,T)`. -/
def trRecon (ρ T : ℝ) (P : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..T, (Real.cos (2 * Real.pi * ρ * t) : ℂ) * P t) / (trDenom ρ T : ℂ)


/-- `∫₀^T cos(2πρt) · cos(2πρt) F dt = D(ρ,T) F`. -/
theorem integral_cos_mul_cos (ρ T : ℝ) (hT : 0 < T) (F : ℂ) :
    ∫ t in (0 : ℝ)..T, (Real.cos (2 * Real.pi * ρ * t) : ℂ) *
      ((Real.cos (2 * Real.pi * ρ * t) : ℂ) * F) = (trDenom ρ T : ℂ) * F := by
  have h : ∀ t : ℝ, (Real.cos (2 * Real.pi * ρ * t) : ℂ) *
      ((Real.cos (2 * Real.pi * ρ * t) : ℂ) * F) =
      ((Real.cos (2 * Real.pi * ρ * t) ^ 2 : ℝ) : ℂ) * F := by
    intro t; push_cast; ring
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_cos_sq_mul _ _ hT, trDenom]
  congr 4
  ring_nf

/-- **Exact time-reversal inversion of one mode**: clean data `cos(2πρt) F` gives back `F`. -/
theorem trRecon_exact (ρ : ℝ) {T : ℝ} (hT : 0 < T) (F : ℂ) :
    trRecon ρ T (fun t => (Real.cos (2 * Real.pi * ρ * t) : ℂ) * F) = F := by
  rw [trRecon, integral_cos_mul_cos ρ T hT]
  have : (trDenom ρ T : ℂ) ≠ 0 := by exact_mod_cast (trDenom_pos ρ hT).ne'
  field_simp

/-- **Closed-form inversion from Kirchhoff data (Fourier side, `d = 3`)**: from the pressure
data `P(t) = ∂ₜ (t 𝓕(M_t f)(ξ))` on `[0, T]`, `𝓕 f(ξ) = (∫₀^T cos(2π‖ξ‖t) P(t) dt) / D`. -/
theorem fourier_eq_trRecon {f : R3 → ℂ} (hf : Integrable f) (ξ : R3) {T : ℝ} (hT : 0 < T) :
    𝓕 f ξ = trRecon ‖ξ‖ T
      (fun t => deriv (fun s : ℝ => (s : ℂ) * 𝓕 (fun x => sphericalMean f x s) ξ) t) := by
  have h : (fun t => deriv (fun s : ℝ => (s : ℂ) * 𝓕 (fun x => sphericalMean f x s) ξ) t) =
      fun t => (Real.cos (2 * Real.pi * ‖ξ‖ * t) : ℂ) * 𝓕 f ξ :=
    funext fun t => (hasDerivAt_kirchhoff hf ξ t).deriv
  rw [h, trRecon_exact _ hT]

/-- **Closed-form thermoacoustic inversion in `ℝ³`** (full-space centers): the initial pressure is
the inverse Fourier transform of the time-reversed, normalized Kirchhoff data. -/
theorem thermoacoustic_inversion {f : R3 → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) {T : ℝ} (hT : 0 < T) :
    f = 𝓕⁻ (fun ξ => trRecon ‖ξ‖ T
      (fun t => deriv (fun s : ℝ => (s : ℂ) * 𝓕 (fun x => sphericalMean f x s) ξ) t)) := by
  have h : (fun ξ => trRecon ‖ξ‖ T
      (fun t => deriv (fun s : ℝ => (s : ℂ) * 𝓕 (fun x => sphericalMean f x s) ξ) t)) = 𝓕 f :=
    funext fun ξ => (fourier_eq_trRecon hf ξ hT).symm
  rw [h, hc.fourierInv_fourier_eq hf hF]

/-- **Noise stability**: if the pressure data is perturbed by at most `δ` on `[0, T]`, the
reconstructed Fourier mode is off by at most `4δ` (uniformly in the frequency). -/
theorem norm_trRecon_sub_le (ρ : ℝ) {T : ℝ} (hT : 0 < T) (F : ℂ) {P : ℝ → ℂ}
    (hP : IntervalIntegrable P volume 0 T) {δ : ℝ}
    (hδ : ∀ t ∈ Set.uIoc 0 T, ‖P t - (Real.cos (2 * Real.pi * ρ * t) : ℂ) * F‖ ≤ δ) :
    ‖trRecon ρ T P - F‖ ≤ 4 * δ := by
  have hD := trDenom_pos ρ hT
  have hc : IntervalIntegrable (fun t : ℝ => (Real.cos (2 * Real.pi * ρ * t) : ℂ)) volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ =>
      (Real.cos (2 * Real.pi * ρ * t) : ℂ)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t : ℝ => (Real.cos (2 * Real.pi * ρ * t) : ℂ) *
      ((Real.cos (2 * Real.pi * ρ * t) : ℂ) * F)) volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ => (Real.cos (2 * Real.pi * ρ * t) : ℂ) *
      ((Real.cos (2 * Real.pi * ρ * t) : ℂ) * F)).intervalIntegrable _ _
  have hcP : IntervalIntegrable (fun t => (Real.cos (2 * Real.pi * ρ * t) : ℂ) * P t) volume 0 T :=
    hP.continuousOn_mul (by fun_prop)
  have hsplit : trRecon ρ T P - F = (∫ t in (0 : ℝ)..T, (Real.cos (2 * Real.pi * ρ * t) : ℂ) *
      (P t - (Real.cos (2 * Real.pi * ρ * t) : ℂ) * F)) / (trDenom ρ T : ℂ) := by
    conv_lhs => rw [← trRecon_exact ρ hT F]
    simp only [trRecon]
    rw [← sub_div, ← intervalIntegral.integral_sub hcP hc2]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hb : ‖∫ t in (0 : ℝ)..T, (Real.cos (2 * Real.pi * ρ * t) : ℂ) *
      (P t - (Real.cos (2 * Real.pi * ρ * t) : ℂ) * F)‖ ≤ δ * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.cos (2 * Real.pi * ρ * t)| * ‖P t - (Real.cos (2 * Real.pi * ρ * t) : ℂ) * F‖
        ≤ 1 * δ := mul_le_mul (Real.abs_cos_le_one _) (hδ t ht) (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  rw [hsplit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_le_iff₀ hD]
  rw [sub_zero, abs_of_pos hT] at hb
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ T (by simp [Set.uIoc_of_le hT.le, hT]))
  nlinarith [trDenom_ge ρ hT]

/-! ### Section 6: Nonzero witness (every `d ≥ 1`) -/

/-- The Gaussian `g(x) = e^{-π‖x‖²}`. -/
def gaussian (d : ℕ) (x : E d) : ℂ := cexp (-(Real.pi : ℂ) * ‖x‖ ^ 2)

/-- The Gaussian is integrable. -/
theorem integrable_gaussian (d : ℕ) : Integrable (gaussian d) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d)
    (b := (Real.pi : ℂ)) (by simp [Real.pi_pos]) 0 0
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussian, zero_mul, add_zero, neg_mul]

/-- **Nonzero witness**: for every `d ≥ 1` and every radius `r`, the spherical mean of the
Gaussian has `𝓕(M_r g)(0) = 1`; in particular `M_r g ≠ 0`. -/
theorem fourier_sphericalMean_gaussian_zero {d : ℕ} (hd : 0 < d) (r : ℝ) :
    𝓕 (fun x => sphericalMean (gaussian d) x r) 0 = 1 := by
  rw [fourier_sphericalMean (integrable_gaussian d), smul_zero, sphereChar_zero hd, one_mul,
    Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, gaussian]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm (by simp [Real.pi_pos])]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self this, Complex.one_cpow]

/-- The spherical mean of the Gaussian is not the zero function. -/
theorem sphericalMean_gaussian_ne_zero {d : ℕ} (hd : 0 < d) (r : ℝ) :
    (fun x => sphericalMean (gaussian d) x r) ≠ 0 := by
  intro h
  have := fourier_sphericalMean_gaussian_zero hd r
  rw [h] at this
  simp [Real.fourier_eq] at this

/-! ### Section 7: `L²` stability of the spherical mean (every `d ≥ 1`) -/

/-- Cauchy–Schwarz on the sphere: `(∫ ‖g‖)² ≤ |S^{d-1}| ∫ ‖g‖²`. -/
theorem sq_integral_norm_le {d : ℕ} (hd : 0 < d) {g : sphere (0 : E d) 1 → ℂ}
    (hg : AEStronglyMeasurable g (σ d)) (h2 : Integrable (fun ω => ‖g ω‖ ^ 2) (σ d)) :
    (∫ ω, ‖g ω‖ ∂(σ d)) ^ 2 ≤ sphereArea d * ∫ ω, ‖g ω‖ ^ 2 ∂(σ d) := by
  have h1 : Integrable (fun ω => ‖g ω‖) (σ d) := by
    refine Integrable.mono' ((integrable_const (1 / 2 : ℝ)).add (h2.div_const 2)) hg.norm
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_norm]
    change ‖g ω‖ ≤ 1 / 2 + ‖g ω‖ ^ 2 / 2
    nlinarith [sq_nonneg (‖g ω‖ - 1)]
  set a := ∫ ω, ‖g ω‖ ∂(σ d)
  set b := ∫ ω, ‖g ω‖ ^ 2 ∂(σ d)
  set A := sphereArea d
  have hA : 0 < A := sphereArea_pos hd
  have hnn : 0 ≤ ∫ ω, (‖g ω‖ - a / A) ^ 2 ∂(σ d) := integral_nonneg fun ω => sq_nonneg _
  have hexp : ∫ ω, (‖g ω‖ - a / A) ^ 2 ∂(σ d) = b - 2 * (a / A) * a + (a / A) ^ 2 * A := by
    have e : ∀ ω, (‖g ω‖ - a / A) ^ 2 = ‖g ω‖ ^ 2 - (2 * (a / A)) * ‖g ω‖ + (a / A) ^ 2 := by
      intro ω; ring
    simp_rw [e]
    rw [integral_add (f := fun ω => ‖g ω‖ ^ 2 - 2 * (a / A) * ‖g ω‖)
      (h2.sub (h1.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => ‖g ω‖ ^ 2) h2 (h1.const_mul _), integral_const_mul,
      integral_const, smul_eq_mul]
    simp only [A, sphereArea]; ring
  rw [hexp] at hnn
  have : b - 2 * (a / A) * a + (a / A) ^ 2 * A = b - a ^ 2 / A := by field_simp; ring
  rw [this, sub_nonneg, div_le_iff₀ hA] at hnn
  linarith

/-- Pointwise: `‖M_r f(x)‖² ≤ ⨍_{S^{d-1}} ‖f(x + rω)‖² dσ(ω)`. -/
theorem norm_sphericalMean_sq_le {d : ℕ} (hd : 0 < d) {f : E d → ℂ} (x : E d) (r : ℝ)
    (hm : AEStronglyMeasurable (fun ω : sphere (0 : E d) 1 => f (x + r • (ω : E d))) (σ d))
    (h2 : Integrable (fun ω : sphere (0 : E d) 1 => ‖f (x + r • (ω : E d))‖ ^ 2) (σ d)) :
    ‖sphericalMean f x r‖ ^ 2 ≤
      (sphereArea d)⁻¹ * ∫ ω, ‖f (x + r • (ω : E d))‖ ^ 2 ∂(σ d) := by
  have hA := sphereArea_pos hd
  have hcs := sq_integral_norm_le hd hm h2
  rw [sphericalMean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hA, mul_pow]
  have hn := norm_integral_le_integral_norm (μ := σ d) (fun ω => f (x + r • (ω : E d)))
  have h3 : ‖∫ ω, f (x + r • (ω : E d)) ∂(σ d)‖ ^ 2 ≤
      sphereArea d * ∫ ω, ‖f (x + r • (ω : E d))‖ ^ 2 ∂(σ d) :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs
  calc (sphereArea d)⁻¹ ^ 2 * ‖∫ ω, f (x + r • (ω : E d)) ∂(σ d)‖ ^ 2
      ≤ (sphereArea d)⁻¹ ^ 2 * (sphereArea d * ∫ ω, ‖f (x + r • (ω : E d))‖ ^ 2 ∂(σ d)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp

/-- **`L²` stability of the forward operator** (every `d ≥ 1`, every radius):
`∫ ‖M_r f‖² ≤ ∫ ‖f‖²`. By linearity this is the noise bound `‖M_r f − M_r g‖₂ ≤ ‖f − g‖₂`. -/
theorem integral_norm_sphericalMean_sq_le {d : ℕ} (hd : 0 < d) {f : E d → ℂ}
    (hm : AEStronglyMeasurable f) (h2 : Integrable (fun x => ‖f x‖ ^ 2)) (r : ℝ) :
    ∫ x, ‖sphericalMean f x r‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hA := sphereArea_pos hd
  have hG := integrable_shear h2 r
  have hmp := measurePreserving_shear (d := d) r
  have hF : AEStronglyMeasurable (fun p : sphere (0 : E d) 1 × E d => f (p.2 + r • (p.1 : E d)))
      ((σ d).prod volume) :=
    (hm.comp_snd (μ := σ d)).comp_measurePreserving hmp
  have hae := hG.prod_left_ae
  have hmae := hF.prodMk_right
  have hpt : ∀ᵐ x, ‖sphericalMean f x r‖ ^ 2 ≤
      (sphereArea d)⁻¹ * ∫ ω, ‖f (x + r • (ω : E d))‖ ^ 2 ∂(σ d) := by
    filter_upwards [hae, hmae] with x hx hmx
    exact norm_sphericalMean_sq_le hd x r hmx hx
  have hRi : Integrable (fun x => (sphereArea d)⁻¹ *
      ∫ ω, ‖f (x + r • (ω : E d))‖ ^ 2 ∂(σ d)) := (hG.integral_prod_right.const_mul _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hRi hpt).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_integral_swap (f := fun (x : E d) (ω : sphere (0 : E d) 1) =>
    ‖f (x + r • (ω : E d))‖ ^ 2) hG.swap]
  have h3 : ∀ ω : sphere (0 : E d) 1, ∫ x, ‖f (x + r • (ω : E d))‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
    fun ω => integral_add_right_eq_self (fun x => ‖f x‖ ^ 2) _
  simp_rw [h3]
  rw [integral_const, smul_eq_mul, ← sphereArea, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

end MathlibExt.Analysis.Scattering.SphericalMeanThermoacousticTomographyND
