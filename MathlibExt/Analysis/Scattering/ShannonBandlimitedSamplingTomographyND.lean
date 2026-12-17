/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

/-!
# Shannon Bandlimited Sampling in `d` Dimensions: Cardinal Sinc Series, Oversampled Tight
Frames, Noise Stability, Nyquist Sharpness and Fourier-Data Tomography

Track V rung **V4**. An object `η` supported in the box `Q_L = (-L/2, L/2]^d` has a Fourier
transform `𝓕 η` that is *bandlimited in the dual sense* (Paley–Wiener): its spectrum lives on
`Q_L`. The Whittaker–Kotelnikov–Shannon theorem in this setting says that `𝓕 η` is determined by
its samples on the Nyquist lattice `ℤᵈ / L` and is rebuilt everywhere by the cardinal series
`𝓕 η (ξ) = ∑_m 𝓕 η (m / L) ∏_i sinc (π (L ξ_i - m_i))`.

## Model (the honest core named in the dispatch)

A Paley–Wiener spectrum is an element `G ∈ L²(UnitAddTorus (Fin d))` (the box `Q_L` is charted
onto the torus by `torusToBoxND (canonBasis d) L`, normalised Haar probability measure). Its
synthesised function is `pwFun L G ξ = ⟪e_ξ, G⟫` with the box plane wave
`e_ξ(τ) = exp (2 π i ⟪ξ, torusToBoxND L τ⟫)`. For an object `η` this is `L⁻ᵈ 𝓕 η (ξ)`
(`pwFun_toLp_torusContinuousOfCompactSupp`), so every statement about `pwFun` is a statement about
Fourier (Born) data of a box-limited object.

## Main results

* `pwFun_latticeFreqND`: Nyquist samples are exactly the torus Fourier coefficients.
* `inner_mFourierLp_planeWaveLp`: the `d`-dimensional cardinal kernel is the product of sincs
  `sincKernelND L ξ m = ∏_i sinc (π (L ξ_i - m_i))` (explicit integral, no hypothesis).
* `hasSum_pwFun_mul_sincKernelND`: **exact Shannon cardinal series** (unconditional `HasSum`).
* `hasSum_normSq_pwFun_latticeFreqND`, `eq_of_pwFun_latticeFreqND_eq`: Parseval (tight frame,
  bound 1) and uniqueness from Nyquist samples.
* `hasSum_normSq_sincKernelND`: `∑_m |sincKernelND L ξ m|² = 1` for every `ξ`.
* `pwFun_noisy_reconstruction`: `ℓ²` noise `δ` on the samples moves the reconstruction by at most
  `‖δ‖`, uniformly in `ξ`, and the noisy series is itself an exact Paley–Wiener function.
* `pwFun_modulateLp`, `hasSum_pwFun_shift_mul_sincKernelND`: every shifted lattice `ℤᵈ/L + s` is
  also a Shannon sampling set (shifted cardinal series, shifted Parseval).
* `hasSum_normSq_pwFun_overNode`, `overNode_bijective`: **oversampling** by an integer factor `M`
  gives a tight frame with bound `Mᵈ` on the fine lattice `ℤᵈ / (M L)`, and
  `oversampled_average_noise_le`: averaging the `Mᵈ` coset reconstructions cuts the error to
  `√(∑_r ‖δ_r‖²) / √(Mᵈ)`.
* `exists_pwFun_coarse_samples_eq_zero`: **Nyquist sharpness** — on the coarser lattice
  `q ℤᵈ / L` (`q ≥ 2`) a nonzero Paley–Wiener function has all samples zero (aliasing).
* `pwFun_toLp_torusContinuousOfCompactSupp` and the capstone
  `shannon_bandlimited_sampling_tomography_ND`: for every continuous object supported in
  `closedBall 0 R`, `2 R < L`, the full Fourier (Born) data `𝓕 η` is recovered from its Nyquist
  samples by the sinc series, uniquely, stably under `ℓ²` noise, with oversampled tight frame.

Prior rungs cited, not re-proved: Track A Step 29 (`SpatialSensorArrayDFTTomographyND`, spatial
sampling DFT and periodic Poisson aliasing — the lift `torusContinuousOfCompactSupp` is imported
from there); G3 (non-uniform Fourier sampling frames for trigonometric polynomials); K5 (Prony);
T2 (compressed sensing).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND

open MeasureTheory Set Filter Topology FourierTransform Metric
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

/-!
## Section 1: The 1D Sinc Integral
-/

section SincIntegral

/-- `∫_{(-1/2, 1/2]} exp (2 π i c t) dt = sinc (π c)`. -/
theorem integral_exp_eq_sinc (c : ℝ) :
    ∫ t in Ioc (-1 / 2 : ℝ) (1 / 2), Complex.exp (2 * Real.pi * Complex.I * c * t) =
      (Real.sinc (Real.pi * c) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hc : c = 0
  · subst hc; norm_num
  have hk : (2 * Real.pi * Complex.I * c : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    simp_all [Complex.I_ne_zero]
  rw [integral_exp_mul_complex hk, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hc)]
  push_cast
  rw [Complex.sin, div_eq_div_iff hk (by exact_mod_cast mul_ne_zero Real.pi_ne_zero hc)]
  have e1 : 2 * Real.pi * Complex.I * c * (1 / 2) = Real.pi * c * Complex.I := by ring
  have e2 : 2 * Real.pi * Complex.I * c * (-1 / 2) = -(Real.pi * c) * Complex.I := by ring
  rw [e1, e2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `sinc` vanishes at every nonzero integer multiple of `π`. -/
theorem sinc_int_mul_pi {k : ℤ} (hk : k ≠ 0) : Real.sinc (Real.pi * k) = 0 := by
  have hne : Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hk)
  rw [Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div]

end SincIntegral

/-!
## Section 2: Box Plane Waves on the Torus and Paley–Wiener Functions
-/

section PlaneWaves

/-- Box plane wave `e_ξ(τ) = exp (2 π i ⟪ξ, x_L(τ)⟫)`, `x_L = torusToBoxND (canonBasis d) L`. -/
def planeWaveTorus {d : ℕ} (L : ℝ) (ξ : Rd d) (τ : UnitAddTorus (Fin d)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, torusToBoxND (canonBasis d) L τ⟫ : ℂ))

theorem measurable_planeWaveTorus {d : ℕ} (L : ℝ) (ξ : Rd d) :
    Measurable (planeWaveTorus (d := d) L ξ) := by
  unfold planeWaveTorus
  refine Complex.measurable_exp.comp (measurable_const.mul ?_)
  exact Complex.measurable_ofReal.comp
    ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBoxND _ L))

theorem norm_planeWaveTorus {d : ℕ} (L : ℝ) (ξ : Rd d) (τ : UnitAddTorus (Fin d)) :
    ‖planeWaveTorus L ξ τ‖ = 1 := by
  unfold planeWaveTorus
  have h : 2 * Real.pi * Complex.I * (⟪ξ, torusToBoxND (canonBasis d) L τ⟫ : ℂ) =
      ((2 * Real.pi * ⟪ξ, torusToBoxND (canonBasis d) L τ⟫ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem planeWaveTorus_add {d : ℕ} (L : ℝ) (ξ s : Rd d) (τ : UnitAddTorus (Fin d)) :
    planeWaveTorus L (ξ + s) τ = planeWaveTorus L ξ τ * planeWaveTorus L s τ := by
  unfold planeWaveTorus
  rw [← Complex.exp_add, inner_add_left]
  push_cast
  ring_nf

theorem planeWaveTorus_latticeFreqND {d : ℕ} {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) :
    planeWaveTorus L (latticeFreqND L m) = UnitAddTorus.mFourier m := by
  funext τ
  rw [mFourier_eq_exp_inner_torusToBoxND hL m τ]
  rfl

theorem memLp_planeWaveTorus {d : ℕ} (L : ℝ) (ξ : Rd d) :
    MemLp (planeWaveTorus L ξ) 2 (torusMeasureND d) :=
  MemLp.of_bound (measurable_planeWaveTorus L ξ).aestronglyMeasurable 1
    (Eventually.of_forall fun τ => (norm_planeWaveTorus L ξ τ).le)

/-- The box plane wave as an element of `L²(UnitAddTorus (Fin d))`. -/
def planeWaveLp {d : ℕ} (L : ℝ) (ξ : Rd d) : L2TorusND d :=
  (memLp_planeWaveTorus L ξ).toLp _

theorem coeFn_planeWaveLp {d : ℕ} (L : ℝ) (ξ : Rd d) :
    planeWaveLp L ξ =ᵐ[torusMeasureND d] planeWaveTorus L ξ :=
  (memLp_planeWaveTorus L ξ).coeFn_toLp

theorem norm_planeWaveLp {d : ℕ} (L : ℝ) (ξ : Rd d) : ‖planeWaveLp L ξ‖ = 1 := by
  rw [planeWaveLp, Lp.norm_toLp]
  have h : eLpNorm (planeWaveTorus L ξ) 2 (torusMeasureND d) =
      eLpNorm (fun _ => (1 : ℂ)) 2 (torusMeasureND d) :=
    eLpNorm_congr_norm_ae (measurable_planeWaveTorus L ξ).aestronglyMeasurable
      aestronglyMeasurable_const
      (Eventually.of_forall fun τ => by rw [norm_planeWaveTorus, norm_one])
  rw [h, eLpNorm_const _ (by norm_num) (NeZero.ne _)]
  simp

theorem planeWaveLp_latticeFreqND {d : ℕ} {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) :
    planeWaveLp L (latticeFreqND L m) = UnitAddTorus.mFourierLp (d := Fin d) 2 m := by
  apply Lp.ext
  refine (coeFn_planeWaveLp L _).trans ?_
  refine EventuallyEq.trans ?_ (UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 m).symm
  rw [planeWaveTorus_latticeFreqND hL m]

/-- **Paley–Wiener synthesis** `pwFun L G ξ = ⟪e_ξ, G⟫ = ∫ conj (e_ξ) G` of a spectrum
`G ∈ L²(Q_L)` (charted onto the torus); for an object `η` it is `L⁻ᵈ 𝓕 η (ξ)`. -/
def pwFun {d : ℕ} (L : ℝ) (G : L2TorusND d) (ξ : Rd d) : ℂ :=
  inner ℂ (planeWaveLp L ξ) G

theorem pwFun_add {d : ℕ} (L : ℝ) (G H : L2TorusND d) (ξ : Rd d) :
    pwFun L (G + H) ξ = pwFun L G ξ + pwFun L H ξ :=
  inner_add_right _ _ _

theorem norm_pwFun_le {d : ℕ} (L : ℝ) (G : L2TorusND d) (ξ : Rd d) :
    ‖pwFun L G ξ‖ ≤ ‖G‖ := by
  unfold pwFun
  calc ‖inner ℂ (planeWaveLp L ξ) G‖ ≤ ‖planeWaveLp L ξ‖ * ‖G‖ := norm_inner_le_norm _ _
    _ = ‖G‖ := by rw [norm_planeWaveLp, one_mul]

end PlaneWaves

/-!
## Section 3: Nyquist Samples, Parseval and Uniqueness
-/

section NyquistSamples

/-- **Nyquist samples are Fourier coefficients:** `pwFun L G (m / L) = Ĝ m`. -/
theorem pwFun_latticeFreqND {d : ℕ} {L : ℝ} (hL : 0 < L) (G : L2TorusND d) (m : Fin d → ℤ) :
    pwFun L G (latticeFreqND L m) = (UnitAddTorus.mFourierBasis (d := Fin d)).repr G m := by
  rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis, pwFun,
    planeWaveLp_latticeFreqND hL]

/-- **Parseval / tight frame (bound 1):** `∑_m |pwFun L G (m / L)|² = ‖G‖²`. -/
theorem hasSum_normSq_pwFun_latticeFreqND {d : ℕ} {L : ℝ} (hL : 0 < L) (G : L2TorusND d) :
    HasSum (fun m : Fin d → ℤ => ‖pwFun L G (latticeFreqND L m)‖ ^ 2) (‖G‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num)
    ((UnitAddTorus.mFourierBasis (d := Fin d)).repr G)
  simp only [LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat, Real.rpow_two] at h
  simpa only [pwFun_latticeFreqND hL] using h

/-- **Uniqueness from Nyquist samples:** equal samples on `ℤᵈ / L` force equal spectra. -/
theorem eq_of_pwFun_latticeFreqND_eq {d : ℕ} {L : ℝ} (hL : 0 < L) {G H : L2TorusND d}
    (h : ∀ m : Fin d → ℤ, pwFun L G (latticeFreqND L m) = pwFun L H (latticeFreqND L m)) :
    G = H := by
  apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
  ext m
  rw [← pwFun_latticeFreqND hL, ← pwFun_latticeFreqND hL, h m]

/-- Equal Nyquist samples give equal Paley–Wiener functions everywhere. -/
theorem pwFun_eq_of_samples_eq {d : ℕ} {L : ℝ} (hL : 0 < L) {G H : L2TorusND d}
    (h : ∀ m : Fin d → ℤ, pwFun L G (latticeFreqND L m) = pwFun L H (latticeFreqND L m))
    (ξ : Rd d) : pwFun L G ξ = pwFun L H ξ := by
  rw [eq_of_pwFun_latticeFreqND_eq hL h]

end NyquistSamples

/-!
## Section 4: The `d`-Dimensional Cardinal Sinc Kernel
-/

section CardinalKernel

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Cardinal kernel `∏_i sinc (π (L ξ_i - m_i))`. -/
def sincKernelND {d : ℕ} (L : ℝ) (ξ : Rd d) (m : Fin d → ℤ) : ℂ :=
  ∏ i : Fin d, (Real.sinc (Real.pi * (L * ξ i - m i)) : ℂ)

theorem conj_sincKernelND {d : ℕ} (L : ℝ) (ξ : Rd d) (m : Fin d → ℤ) :
    conj (sincKernelND L ξ m) = sincKernelND L ξ m := by
  unfold sincKernelND
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => Complex.conj_ofReal _

theorem torusToBoxND_coe_apply {d : ℕ} (L : ℝ) {x : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) (j : Fin d) :
    torusToBoxND (canonBasis d) L (fun i => (x i : UnitAddCircle)) j = L * x j := by
  rw [torusToBoxND_canonBasis_apply]
  have hsym : (fun i => (x i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ))).symm ⟨x, hx⟩ := rfl
  rw [hsym, MeasurableEquiv.apply_symm_apply]

/-- **Explicit cardinal kernel:** `⟪e_m, e_ξ⟫ = ∏_i sinc (π (L ξ_i - m_i))`. -/
theorem inner_mFourierLp_planeWaveLp {d : ℕ} {L : ℝ} (hL : 0 < L) (ξ : Rd d)
    (m : Fin d → ℤ) :
    inner ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 m) (planeWaveLp L ξ) =
      sincKernelND L ξ m := by
  rw [← planeWaveLp_latticeFreqND hL, MeasureTheory.L2.inner_def]
  have h1 : ∫ τ, inner ℂ (planeWaveLp L (latticeFreqND L m) τ) (planeWaveLp L ξ τ)
        ∂(torusMeasureND d) =
      ∫ τ, conj (planeWaveTorus L (latticeFreqND L m) τ) * planeWaveTorus L ξ τ
        ∂(torusMeasureND d) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_planeWaveLp L (latticeFreqND L m), coeFn_planeWaveLp L ξ]
      with τ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [h1]
  have h2 := UnitAddTorus.integral_preimage (d := Fin d)
    (fun τ => conj (planeWaveTorus L (latticeFreqND L m) τ) * planeWaveTorus L ξ τ)
    (fun _ => (-1 / 2 : ℝ))
  refine h2.trans ?_
  have hset : {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
      Set.univ.pi (fun _ : Fin d => Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; norm_num [Set.mem_pi]
  have h3 : ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        conj (planeWaveTorus L (latticeFreqND L m) (fun i => (x i : UnitAddCircle))) *
          planeWaveTorus L ξ (fun i => (x i : UnitAddCircle)) =
      ∫ x in Set.univ.pi (fun _ : Fin d => Ioc (-1 / 2 : ℝ) (1 / 2)),
        ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((L * ξ i - m i : ℝ) : ℂ) * x i) := by
    rw [hset]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) ?_
    intro x hx
    have hx' : ∀ i, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := fun i => by
      have := hx i (Set.mem_univ i); norm_num at this ⊢; exact this
    simp only [planeWaveTorus]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, torusToBoxND_coe_apply L hx', latticeFreqND_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  rw [h3, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun (i : Fin d) (t : ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * ((L * ξ i - m i : ℝ) : ℂ) * t))]
  unfold sincKernelND
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← integral_exp_eq_sinc]

/-- `⟪e_ξ, e_m⟫ = sincKernelND L ξ m` (the kernel is real). -/
theorem inner_planeWaveLp_mFourierLp {d : ℕ} {L : ℝ} (hL : 0 < L) (ξ : Rd d)
    (m : Fin d → ℤ) :
    inner ℂ (planeWaveLp L ξ) (UnitAddTorus.mFourierLp (d := Fin d) 2 m) =
      sincKernelND L ξ m := by
  rw [← inner_conj_symm, inner_mFourierLp_planeWaveLp hL, conj_sincKernelND]

/-- **Kernel energy identity:** `∑_m |sincKernelND L ξ m|² = 1` for every `ξ`. -/
theorem hasSum_normSq_sincKernelND {d : ℕ} {L : ℝ} (hL : 0 < L) (ξ : Rd d) :
    HasSum (fun m : Fin d → ℤ => ‖sincKernelND L ξ m‖ ^ 2) 1 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num)
    ((UnitAddTorus.mFourierBasis (d := Fin d)).repr (planeWaveLp L ξ))
  simp only [LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat, Real.rpow_two,
    HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis,
    inner_mFourierLp_planeWaveLp hL] at h
  convert h using 1
  rw [norm_planeWaveLp, one_pow]

end CardinalKernel

/-!
## Section 5: The Shannon Cardinal Series and Noise Stability
-/

section ShannonSeries

/-- **Whittaker–Kotelnikov–Shannon cardinal series in `d` dimensions:**
`pwFun L G ξ = ∑_m pwFun L G (m / L) · ∏_i sinc (π (L ξ_i - m_i))`, for every `ξ`. -/
theorem hasSum_pwFun_mul_sincKernelND {d : ℕ} {L : ℝ} (hL : 0 < L) (G : L2TorusND d)
    (ξ : Rd d) :
    HasSum (fun m : Fin d → ℤ => pwFun L G (latticeFreqND L m) * sincKernelND L ξ m)
      (pwFun L G ξ) := by
  have h := (UnitAddTorus.mFourierBasis (d := Fin d)).hasSum_inner_mul_inner
    (planeWaveLp L ξ) G
  simp only [UnitAddTorus.coe_mFourierBasis, inner_planeWaveLp_mFourierLp hL] at h
  refine HasSum.congr_fun h fun m => ?_
  rw [pwFun_latticeFreqND hL, HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis,
    mul_comm]

/-- **Noise stability:** `ℓ²` noise `δ` on the Nyquist samples. The noisy cardinal series
converges, its sum is the exact Paley–Wiener function of the spectrum `G + Ĝ⁻¹ δ`, and it lies
within `‖δ‖` of `pwFun L G ξ`, uniformly in `ξ`. -/
theorem pwFun_noisy_reconstruction {d : ℕ} {L : ℝ} (hL : 0 < L) (G : L2TorusND d)
    (δ : l2Zd d) (ξ : Rd d) :
    HasSum (fun m : Fin d → ℤ =>
        (pwFun L G (latticeFreqND L m) + δ m) * sincKernelND L ξ m)
      (pwFun L (G + (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm δ) ξ) ∧
    ‖pwFun L (G + (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm δ) ξ - pwFun L G ξ‖ ≤
      ‖δ‖ := by
  refine ⟨?_, ?_⟩
  · refine HasSum.congr_fun (hasSum_pwFun_mul_sincKernelND hL _ ξ) fun m => ?_
    rw [pwFun_latticeFreqND hL, pwFun_latticeFreqND hL, map_add,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  · rw [pwFun_add, add_sub_cancel_left]
    refine (norm_pwFun_le L _ ξ).trans ?_
    rw [LinearIsometryEquiv.norm_map]

end ShannonSeries

/-!
## Section 6: Shifted Lattices (Modulation)
-/

section Modulation

theorem memLp_modulate {d : ℕ} (L : ℝ) (s : Rd d) (G : L2TorusND d) :
    MemLp (fun τ => conj (planeWaveTorus L s τ) * G τ) 2 (torusMeasureND d) := by
  refine (Lp.memLp G).of_le ?_ (Eventually.of_forall fun τ => ?_)
  · exact ((Complex.continuous_conj.measurable.comp
      (measurable_planeWaveTorus L s)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable G)
  · rw [norm_mul, Complex.norm_conj, norm_planeWaveTorus, one_mul]

/-- Modulated spectrum `conj (e_s) · G`: shifts the Paley–Wiener function by `s`. -/
def modulateLp {d : ℕ} (L : ℝ) (s : Rd d) (G : L2TorusND d) : L2TorusND d :=
  (memLp_modulate L s G).toLp _

theorem norm_modulateLp {d : ℕ} (L : ℝ) (s : Rd d) (G : L2TorusND d) :
    ‖modulateLp L s G‖ = ‖G‖ := by
  rw [modulateLp, Lp.norm_toLp, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (memLp_modulate L s G).aestronglyMeasurable
    (Lp.aestronglyMeasurable G)
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Complex.norm_conj, norm_planeWaveTorus, one_mul]

/-- `pwFun L (conj (e_s) · G) ξ = pwFun L G (ξ + s)`. -/
theorem pwFun_modulateLp {d : ℕ} (L : ℝ) (s : Rd d) (G : L2TorusND d) (ξ : Rd d) :
    pwFun L (modulateLp L s G) ξ = pwFun L G (ξ + s) := by
  unfold pwFun
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_planeWaveLp L ξ, coeFn_planeWaveLp L (ξ + s),
    (memLp_modulate L s G).coeFn_toLp] with τ h1 h2 h3
  rw [h1, h2, modulateLp, h3, RCLike.inner_apply, RCLike.inner_apply, planeWaveTorus_add,
    map_mul]
  ring

/-- **Shifted Shannon series:** every shifted lattice `ℤᵈ / L + s` is a sampling set,
`pwFun L G ξ = ∑_m pwFun L G (m / L + s) · sincKernelND L (ξ - s) m`. -/
theorem hasSum_pwFun_shift_mul_sincKernelND {d : ℕ} {L : ℝ} (hL : 0 < L) (G : L2TorusND d)
    (s ξ : Rd d) :
    HasSum (fun m : Fin d → ℤ => pwFun L G (latticeFreqND L m + s) * sincKernelND L (ξ - s) m)
      (pwFun L G ξ) := by
  have h := hasSum_pwFun_mul_sincKernelND hL (modulateLp L s G) (ξ - s)
  simp only [pwFun_modulateLp, sub_add_cancel] at h
  exact h

/-- **Shifted Parseval:** `∑_m |pwFun L G (m / L + s)|² = ‖G‖²`. -/
theorem hasSum_normSq_pwFun_shift {d : ℕ} {L : ℝ} (hL : 0 < L) (G : L2TorusND d) (s : Rd d) :
    HasSum (fun m : Fin d → ℤ => ‖pwFun L G (latticeFreqND L m + s)‖ ^ 2) (‖G‖ ^ 2) := by
  have h := hasSum_normSq_pwFun_latticeFreqND hL (modulateLp L s G)
  simpa only [pwFun_modulateLp, norm_modulateLp] using h

end Modulation

/-!
## Section 7: Oversampling by an Integer Factor `M`: Tight Frame `Mᵈ` and Noise Averaging
-/

section Oversampling

/-- `HasSum` over `α × β`, `β` finite, from `HasSum` on every fibre. -/
theorem hasSum_prod_of_fintype {α β : Type*} [Fintype β] {f : α × β → ℝ}
    {a : β → ℝ} (h : ∀ b, HasSum (fun x => f (x, b)) (a b)) : HasSum f (∑ b, a b) := by
  classical
  have hf : f = fun p => ∑ b, if p.2 = b then f p else 0 := by
    funext p; simp
  rw [hf]
  refine hasSum_sum fun b _ => ?_
  have hinj : Function.Injective (fun x : α => (x, b)) := fun x y hxy => by
    simpa using hxy
  refine (hinj.hasSum_iff fun p hp => ?_).mp ?_
  · have : p.2 ≠ b := fun h' => hp ⟨p.1, by ext <;> simp [h']⟩
    simp [this]
  · simpa [Function.comp_def] using h b

/-- Coset shift `r / (M L)` of the fine lattice, `r ∈ {0, …, M - 1}ᵈ`. -/
def overShift {d : ℕ} (L : ℝ) (M : ℕ) (r : Fin d → Fin M) : Rd d :=
  latticeFreqND ((M : ℝ) * L) (fun i => ((r i : ℕ) : ℤ))

/-- Fine-lattice node `m / L + r / (M L)`. -/
def overNode {d : ℕ} (L : ℝ) (M : ℕ) (p : (Fin d → ℤ) × (Fin d → Fin M)) : Rd d :=
  latticeFreqND L p.1 + overShift L M p.2

/-- The nodes are exactly the fine lattice: `m / L + r / (M L) = (M m + r) / (M L)`. -/
theorem overNode_eq_latticeFreqND {d : ℕ} {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    (p : (Fin d → ℤ) × (Fin d → Fin M)) :
    overNode L M p =
      latticeFreqND ((M : ℝ) * L) (fun i => (M : ℤ) * p.1 i + ((p.2 i : ℕ) : ℤ)) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  ext i
  simp only [overNode, overShift, PiLp.add_apply, latticeFreqND_apply]
  push_cast
  field_simp

/-- The index map `(m, r) ↦ M m + r` is a bijection `ℤᵈ × {0, …, M - 1}ᵈ ≃ ℤᵈ`. -/
theorem overNode_index_bijective (d : ℕ) {M : ℕ} (hM : 0 < M) :
    Function.Bijective (fun p : (Fin d → ℤ) × (Fin d → Fin M) =>
      fun i => (M : ℤ) * p.1 i + ((p.2 i : ℕ) : ℤ)) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun p q hpq => ?_, fun n => ?_⟩
  · have key : ∀ i, p.1 i = q.1 i ∧ (p.2 i : ℕ) = q.2 i := fun i => by
      have h := congrFun hpq i
      simp only at h
      have hr : ((p.2 i : ℕ) : ℤ) = ((q.2 i : ℕ) : ℤ) := by
        have h1 := congrArg (· % (M : ℤ)) h
        simp only [Int.mul_add_emod_self_left] at h1
        rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (p.2 i).isLt),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (q.2 i).isLt)] at h1
      refine ⟨?_, by exact_mod_cast hr⟩
      rw [hr] at h
      exact (mul_right_inj' hM'.ne').mp (add_right_cancel h)
    exact Prod.ext (funext fun i => (key i).1) (funext fun i => Fin.ext (key i).2)
  · refine ⟨(fun i => n i / M, fun i => ⟨(n i % M).toNat, ?_⟩), ?_⟩
    · have h1 := Int.emod_nonneg (n i) hM'.ne'
      have h2 := Int.emod_lt_of_pos (n i) hM'
      omega
    · funext i
      simp only
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne'), Int.mul_ediv_add_emod]

/-- **Oversampled tight frame:** on the fine lattice `ℤᵈ / (M L)`,
`∑_{(m, r)} |pwFun L G (m / L + r / (M L))|² = Mᵈ ‖G‖²`. -/
theorem hasSum_normSq_pwFun_overNode {d : ℕ} {L : ℝ} (hL : 0 < L) (M : ℕ) (G : L2TorusND d) :
    HasSum (fun p : (Fin d → ℤ) × (Fin d → Fin M) => ‖pwFun L G (overNode L M p)‖ ^ 2)
      ((M : ℝ) ^ d * ‖G‖ ^ 2) := by
  classical
  have h := hasSum_prod_of_fintype (f := fun p : (Fin d → ℤ) × (Fin d → Fin M) =>
    ‖pwFun L G (overNode L M p)‖ ^ 2) (a := fun _ => ‖G‖ ^ 2)
    (fun r => hasSum_normSq_pwFun_shift hL G (overShift L M r))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul] using h

/-- Noisy coset reconstruction: the cardinal series on coset `r` with `ℓ²` noise `δ`. -/
def overCosetRecon {d : ℕ} (L : ℝ) (M : ℕ) (G : L2TorusND d) (r : Fin d → Fin M)
    (δ : l2Zd d) (ξ : Rd d) : ℂ :=
  pwFun L (modulateLp L (overShift L M r) G +
    (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm δ) (ξ - overShift L M r)

/-- **Oversampling noise averaging:** each noisy coset series converges to `overCosetRecon`, and
the average of the `Mᵈ` coset reconstructions is within `√(∑_r ‖δ_r‖²) / √(Mᵈ)` of the truth. -/
theorem oversampled_average_noise_le {d : ℕ} {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    (G : L2TorusND d) (δ : (Fin d → Fin M) → l2Zd d) (ξ : Rd d) :
    (∀ r : Fin d → Fin M, HasSum (fun m : Fin d → ℤ =>
        (pwFun L G (overNode L M (m, r)) + δ r m) * sincKernelND L (ξ - overShift L M r) m)
      (overCosetRecon L M G r (δ r) ξ)) ∧
    ‖((M : ℂ) ^ d)⁻¹ * ∑ r, overCosetRecon L M G r (δ r) ξ - pwFun L G ξ‖ ≤
      Real.sqrt (∑ r, ‖δ r‖ ^ 2) / Real.sqrt ((M : ℝ) ^ d) := by
  refine ⟨fun r => ?_, ?_⟩
  · have h := (pwFun_noisy_reconstruction hL (modulateLp L (overShift L M r) G) (δ r)
      (ξ - overShift L M r)).1
    simpa only [pwFun_modulateLp, overNode, overCosetRecon] using h
  have herr : ∀ r, overCosetRecon L M G r (δ r) ξ - pwFun L G ξ =
      pwFun L ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm (δ r))
        (ξ - overShift L M r) := fun r => by
    rw [overCosetRecon, pwFun_add, pwFun_modulateLp, sub_add_cancel, add_sub_cancel_left]
  have hMd : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  have hcard : (Finset.univ : Finset (Fin d → Fin M)).card = M ^ d := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hsplit : ((M : ℂ) ^ d)⁻¹ * ∑ r, overCosetRecon L M G r (δ r) ξ - pwFun L G ξ =
      ((M : ℂ) ^ d)⁻¹ * ∑ r, (overCosetRecon L M G r (δ r) ξ - pwFun L G ξ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_sub]
    push_cast
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hMd.ne')]
  rw [hsplit, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ r, (overCosetRecon L M G r (δ r) ξ - pwFun L G ξ)‖ ≤ ∑ r, ‖δ r‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [herr]
    exact (norm_pwFun_le L _ _).trans (by rw [LinearIsometryEquiv.norm_map])
  have hcs : ∑ r, ‖δ r‖ ≤ Real.sqrt (∑ r, ‖δ r‖ ^ 2) * Real.sqrt ((M : ℝ) ^ d) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r => ‖δ r‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, hcard, nsmul_eq_mul] at h
    simpa using h
  have hsq : Real.sqrt ((M : ℝ) ^ d) ^ 2 = (M : ℝ) ^ d := Real.sq_sqrt hMd.le
  have hspos : 0 < Real.sqrt ((M : ℝ) ^ d) := Real.sqrt_pos.mpr hMd
  calc ((M : ℝ) ^ d)⁻¹ * ‖∑ r, (overCosetRecon L M G r (δ r) ξ - pwFun L G ξ)‖
      ≤ ((M : ℝ) ^ d)⁻¹ * (Real.sqrt (∑ r, ‖δ r‖ ^ 2) * Real.sqrt ((M : ℝ) ^ d)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcs) (by positivity)
    _ = Real.sqrt (∑ r, ‖δ r‖ ^ 2) / Real.sqrt ((M : ℝ) ^ d) := by
        field_simp
        linear_combination Real.sqrt (∑ r, ‖δ r‖ ^ 2) * hsq

end Oversampling

/-!
## Section 8: Cardinal Interpolation and Nyquist Sharpness (Aliasing)
-/

section NyquistSharpness

/-- **Cardinal interpolation property:** `sincKernelND L (n / L) m = [n = m]`. -/
theorem sincKernelND_latticeFreqND {d : ℕ} {L : ℝ} (hL : 0 < L) (n m : Fin d → ℤ) :
    sincKernelND L (latticeFreqND L n) m = if n = m then 1 else 0 := by
  have hcoord : ∀ i, Real.pi * (L * latticeFreqND L n i - m i) = Real.pi * ((n i - m i : ℤ) : ℝ) :=
    fun i => by
      rw [latticeFreqND_apply]
      push_cast
      field_simp
  unfold sincKernelND
  simp_rw [hcoord]
  split_ifs with hnm
  · subst hnm
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hnm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [sinc_int_mul_pi (sub_ne_zero.mpr hi)]
    simp

/-- **Nyquist sharpness (aliasing):** on the coarser lattice `q ℤᵈ / L`, `q ≥ 2`, there is a unit
spectrum whose Paley–Wiener function has every coarse sample zero but is `1` at `e_{i₀} / L`. -/
theorem exists_pwFun_coarse_samples_eq_zero {d : ℕ} {L : ℝ} (hL : 0 < L) (i₀ : Fin d)
    {q : ℤ} (hq : 2 ≤ q) :
    ∃ G : L2TorusND d, ‖G‖ = 1 ∧
      (∀ n : Fin d → ℤ, pwFun L G (latticeFreqND L (q • n)) = 0) ∧
      pwFun L G (latticeFreqND L (Pi.single i₀ 1)) = 1 := by
  classical
  refine ⟨UnitAddTorus.mFourierLp (d := Fin d) 2 (Pi.single i₀ 1), ?_, fun n => ?_, ?_⟩
  · have h := (UnitAddTorus.mFourierBasis (d := Fin d)).orthonormal.1 (Pi.single i₀ 1)
    simpa only [UnitAddTorus.coe_mFourierBasis] using h
  · rw [pwFun, inner_planeWaveLp_mFourierLp hL, sincKernelND_latticeFreqND hL,
      ite_eq_right_iff]
    intro h
    have h1 := congrFun h i₀
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h1
    have : q ≤ 1 := Int.le_of_dvd one_pos ⟨n i₀, h1.symm⟩
    omega
  · rw [pwFun, inner_planeWaveLp_mFourierLp hL, sincKernelND_latticeFreqND hL, ite_eq_left_iff]
    exact fun h => absurd rfl h

end NyquistSharpness

/-!
## Section 9: Fourier-Data Tomography of Box-Limited Objects
-/

section Tomography

/-- Torus spectrum of a continuous object supported in `closedBall 0 R`, `2 R < L`, via the
Step 29 lift `torusContinuousOfCompactSupp`. -/
def objectSpectrum {d : ℕ} {R L : ℝ} (hR : 0 < R) (hRL : 2 * R < L) {η : Rd d → ℂ}
    (hη : Continuous η) (hsupp : ∀ x : Rd d, R < ‖x‖ → η x = 0) : L2TorusND d :=
  ContinuousMap.toLp (E := ℂ) 2 (torusMeasureND d) ℂ
    (torusContinuousOfCompactSupp hR hRL hη hsupp)

/-- **The Paley–Wiener function of an object's spectrum is its Fourier transform:**
`pwFun L (objectSpectrum η) ξ = L⁻ᵈ 𝓕 η (ξ)` for every `ξ ∈ ℝᵈ`. -/
theorem pwFun_objectSpectrum {d : ℕ} {R L : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    {η : Rd d → ℂ} (hη : Continuous η) (hsupp : ∀ x : Rd d, R < ‖x‖ → η x = 0) (ξ : Rd d) :
    pwFun L (objectSpectrum hR hRL hη hsupp) ξ = ((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 η ξ := by
  have hL : 0 < L := by linarith only [hR, hRL]
  unfold pwFun objectSpectrum
  rw [MeasureTheory.L2.inner_def]
  let f_box : Rd d → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) * η x
  have h1 : ∫ τ, inner ℂ (planeWaveLp L ξ τ)
        ((ContinuousMap.toLp (E := ℂ) 2 (torusMeasureND d) ℂ
          (torusContinuousOfCompactSupp hR hRL hη hsupp)) τ) ∂(torusMeasureND d) =
      ∫ τ, f_box (torusToBoxND (canonBasis d) L τ) ∂(torusMeasureND d) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_planeWaveLp L ξ, ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) (p := 2)
      (torusMeasureND d) (torusContinuousOfCompactSupp hR hRL hη hsupp)] with τ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    simp only [planeWaveTorus, f_box, torusContinuousOfCompactSupp, ContinuousMap.coe_mk]
    rw [← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [real_inner_comm]
    push_cast
    ring
  rw [h1]
  have hf_cont : Continuous f_box :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
      hη
  rw [integral_torusToBoxND (canonBasis d) hL hf_cont.aestronglyMeasurable.restrict,
    Complex.real_smul, Complex.ofReal_inv]
  congr 1
  rw [Real.fourier_eq]
  have hsub : closedBall (0 : Rd d) R ⊆ boxSetND (canonBasis d) L :=
    closedBall_subset_boxSetND hRL (canonBasis d)
  have hzero_out : ∀ x : Rd d, x ∉ boxSetND (canonBasis d) L → f_box x = 0 := fun x hx => by
    have hR_lt : R < ‖x‖ := by
      by_contra hle
      push Not at hle
      exact hx (hsub (by simpa [Metric.mem_closedBall, dist_zero_right] using hle))
    simp only [f_box]
    rw [hsupp x hR_lt, mul_zero]
  have hset_eq : ∫ x in boxSetND (canonBasis d) L, f_box x = ∫ x, f_box x := by
    rw [← integral_indicator (measurableSet_boxSetND (canonBasis d) L)]
    congr 1; ext x
    by_cases hx : x ∈ boxSetND (canonBasis d) L
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_out x hx]
  rw [hset_eq]
  congr 1; ext x
  simp only [f_box]
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

/-- **Shannon bandlimited sampling tomography in `d` dimensions.** For a continuous object `η`
supported in `closedBall 0 R` with `2 R < L`, with Fourier (Born) data `𝓕 η`:
1. cardinal series: `𝓕 η (ξ) = ∑_m 𝓕 η (m / L) ∏_i sinc (π (L ξ_i - m_i))` for every `ξ`;
2. Parseval on the Nyquist lattice: `∑_m |𝓕 η (m / L)|² = L²ᵈ ‖Ĝ_η‖²`;
3. uniqueness: two such objects with equal Nyquist samples have equal `𝓕` everywhere;
4. stability: data `𝓕 η (m / L) + δ_m`, `δ ∈ ℓ²`, give a convergent series within `‖δ‖`;
5. oversampling by `M ≥ 1`: tight frame `∑ |𝓕 η|² = Mᵈ L²ᵈ ‖Ĝ_η‖²` on `ℤᵈ / (M L)`. -/
theorem shannon_bandlimited_sampling_tomography_ND {d : ℕ} {R L : ℝ} (hR : 0 < R)
    (hRL : 2 * R < L) {η : Rd d → ℂ} (hη : Continuous η)
    (hsupp : ∀ x : Rd d, R < ‖x‖ → η x = 0) :
    (∀ ξ : Rd d, HasSum (fun m : Fin d → ℤ => 𝓕 η (latticeFreqND L m) * sincKernelND L ξ m)
      (𝓕 η ξ)) ∧
    HasSum (fun m : Fin d → ℤ => ‖𝓕 η (latticeFreqND L m)‖ ^ 2)
      ((L ^ d) ^ 2 * ‖objectSpectrum hR hRL hη hsupp‖ ^ 2) ∧
    (∀ {R' : ℝ}, 0 < R' → 2 * R' < L → ∀ {η' : Rd d → ℂ}, Continuous η' →
      (∀ x : Rd d, R' < ‖x‖ → η' x = 0) →
      (∀ m : Fin d → ℤ, 𝓕 η (latticeFreqND L m) = 𝓕 η' (latticeFreqND L m)) →
        ∀ ξ : Rd d, 𝓕 η ξ = 𝓕 η' ξ) ∧
    (∀ (δ : l2Zd d) (ξ : Rd d), ∃ rec : ℂ,
      HasSum (fun m : Fin d → ℤ => (𝓕 η (latticeFreqND L m) + δ m) * sincKernelND L ξ m) rec ∧
        ‖rec - 𝓕 η ξ‖ ≤ ‖δ‖) ∧
    (∀ M : ℕ, HasSum (fun p : (Fin d → ℤ) × (Fin d → Fin M) => ‖𝓕 η (overNode L M p)‖ ^ 2)
      ((M : ℝ) ^ d * (L ^ d) ^ 2 * ‖objectSpectrum hR hRL hη hsupp‖ ^ 2)) := by
  have hL : 0 < L := by linarith only [hR, hRL]
  set G := objectSpectrum hR hRL hη hsupp
  set c : ℂ := ((L ^ d : ℝ) : ℂ) with hc_def
  have hc : c ≠ 0 := by rw [hc_def]; exact_mod_cast (pow_pos hL d).ne'
  have hnc : ‖c‖ = L ^ d := by
    rw [hc_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d)]
  have hF : ∀ ξ, 𝓕 η ξ = c * pwFun L G ξ := fun ξ => by
    rw [pwFun_objectSpectrum, mul_inv_cancel_left₀ hc]
  refine ⟨fun ξ => ?_, ?_, ?_, fun δ ξ => ?_, fun M => ?_⟩
  · have h := (hasSum_pwFun_mul_sincKernelND hL G ξ).mul_left c
    rw [← hF] at h
    refine h.congr_fun fun m => ?_
    rw [hF]; ring
  · have h := (hasSum_normSq_pwFun_latticeFreqND hL G).mul_left ((L ^ d) ^ 2)
    refine h.congr_fun fun m => ?_
    rw [hF, norm_mul, hnc]; ring
  · intro R' hR' hRL' η' hη' hsupp' hsamp ξ
    have hF' : ∀ ξ, 𝓕 η' ξ = c * pwFun L (objectSpectrum hR' hRL' hη' hsupp') ξ := fun ξ => by
      rw [pwFun_objectSpectrum, mul_inv_cancel_left₀ hc]
    rw [hF, hF', pwFun_eq_of_samples_eq hL (fun m => ?_) ξ]
    have := hsamp m
    rw [hF, hF'] at this
    exact mul_left_cancel₀ hc this
  · have hnr := pwFun_noisy_reconstruction hL G (c⁻¹ • δ : l2Zd d) ξ
    refine ⟨c * pwFun L (G + (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
      (c⁻¹ • δ : l2Zd d)) ξ,
      ?_, ?_⟩
    · refine (hnr.1.mul_left c).congr_fun fun m => ?_
      rw [hF, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
    · rw [hF, ← mul_sub, norm_mul, hnc]
      calc L ^ d * ‖pwFun L (G + (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
            (c⁻¹ • δ : l2Zd d)) ξ - pwFun L G ξ‖ ≤ L ^ d * ‖(c⁻¹ • δ : l2Zd d)‖ :=
            mul_le_mul_of_nonneg_left hnr.2 (pow_pos hL d).le
        _ = ‖δ‖ := by
            rw [norm_smul, norm_inv, hnc]
            field_simp
  · have h := (hasSum_normSq_pwFun_overNode hL M G).mul_left ((L ^ d) ^ 2)
    convert h using 1
    · funext p
      rw [hF, norm_mul, hnc]
      ring
    · ring

end Tomography

end MathlibExt.Analysis.Scattering.ShannonBandlimitedSamplingTomographyND
