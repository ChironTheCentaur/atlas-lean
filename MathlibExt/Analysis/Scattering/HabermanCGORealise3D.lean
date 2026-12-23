/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
public import MathlibExt.Analysis.Distribution.GaussianSchwartz

/-!
# `H¹_loc` realisation of `Ẋ^{1/2}_ζ` (AH93, CGO step 3b, part 1)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Sections 2 and 6. An element `ψ` of the
completion `Ẋ^{1/2}_ζ` (here `Lp ℂ 2 (habMuDot τ F)`, on the Fourier side) is realised as ONE
function `Φ ψ : ℝ³ → ℂ` with weak directional derivatives `DΦ m ψ`, both in `L²_loc`, depending
continuously and linearly on `ψ`, and agreeing with `u, ∂_m u` when `ψ = ι u` is Schwartz.

Two observations make this short:

* `X^{1/2}_ζ ⊂ H¹` with a `τ`-dependent constant: the weight `|p_ζ(k)| + τ` dominates
  `‖k‖² / (16 τ)` (`norm_sq_le_habSym`), so Lemma 6.1 (`habermanLemma61`, `‖φu‖_{X^{1/2}} ≲
  ‖u‖_{Ẋ^{1/2}}`) also bounds `∂_m (φu)` in `L²` (`exists_habRealiseGrad`).
* A NOWHERE-ZERO Schwartz cut-off `G = e^{-|x|²}` (`habGauss`) gives a single function
  `Φ ψ = R_G ψ / G` with no gluing of local pieces; `χ Φ ψ = (χ/G) R_G ψ` is a bounded
  multiplier of an `L²` function for compactly supported `χ`.

## Main results

* `norm_sq_le_habSym`: `‖k‖² ≤ 16 τ (|p_ζ(k)| + τ)` for `τ ≥ 1`.
* `lintegral_fourier_lineDeriv_sq_le`: `‖∂_m v‖²_{L²} ≤ 16 τ ‖m‖² ‖v‖²_{X^{1/2}_ζ}`.
* `exists_habRealiseGrad`: `u ↦ ∂_m(φu)` extends to a bounded `Ẋ^{1/2}_ζ → L²(ℝ³)`.
* `habGauss`: the complex Gaussian as a Schwartz function, nowhere zero.
* `exists_habH1Realise`: the realisation `(Φ, DΦ)` with the five properties above
  (Schwartz agreement, `L²_loc` with continuous dependence, weak derivative identity).

## Status

PARTIAL for the CGO step 3b. Not yet done: the weak equation `Δv = q v` for
`v = e^{x·ζ}(1 + Φ ψ)` from the fixed-point equation, and `v • a ∈ L²_loc` (Sobolev
`H¹ ⊂ L⁶`), i.e. `HabWeakSolL2` for the real and imaginary parts.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCGORealise3D

open MeasureTheory Real Set SchwartzMap FourierTransform LineDeriv
open scoped ENNReal SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: `X^{1/2}_ζ ⊂ H¹` -/

section GradBound

/-- The `X^{1/2}_ζ` weight dominates `‖k‖²/(16τ)`: `‖k‖² ≤ 16 τ (|p_ζ(k)| + τ)` for `τ ≥ 1`. -/
theorem norm_sq_le_habSym {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) (k : R3) :
    ‖k‖ ^ 2 ≤ 16 * τ * (‖habSym τ F k‖ + τ) := by
  have hp := norm_nonneg (habSym τ F k)
  by_cases hk : 4 * τ ≤ ‖k‖
  · have h := half_norm_sq_le_norm_habSym (by linarith) F hk
    nlinarith
  · push Not at hk
    have hk0 := norm_nonneg k
    nlinarith

/-- `𝓕 (∂_m v)(ξ) = 2πi ⟨ξ, m⟩ 𝓕 v (ξ)`. -/
theorem fourier_lineDeriv_apply (v : 𝓢(R3, ℂ)) (m ξ : R3) :
    (𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ =
      (2 * π * Complex.I) * (((inner ℝ ξ m : ℝ) : ℂ) * (𝓕 v : 𝓢(R3, ℂ)) ξ) := by
  have ht : (fun x : R3 => (inner ℝ x m : ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply ht]
  simp [smul_eq_mul, Complex.real_smul]

/-- `|𝓕 (∂_m v)(ξ)| ≤ ‖2πξ‖ ‖m‖ |𝓕 v(ξ)|`. -/
theorem norm_fourier_lineDeriv_le (v : 𝓢(R3, ℂ)) (m ξ : R3) :
    ‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ ≤ ‖freq ξ‖ * ‖m‖ * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ := by
  rw [fourier_lineDeriv_apply, norm_freq]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]
  have hcs := abs_real_inner_le_norm ξ m
  have hF := norm_nonneg ((𝓕 v : 𝓢(R3, ℂ)) ξ)
  have hpi := Real.pi_pos
  calc 2 * π * (|inner ℝ ξ m| * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖)
      ≤ 2 * π * (‖ξ‖ * ‖m‖ * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖) := by gcongr
    _ = 2 * π * ‖ξ‖ * ‖m‖ * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ := by ring

/-- **`X^{1/2}_ζ ⊂ H¹`.** `‖∂_m v‖²_{L²} ≤ 16 τ ‖m‖² ‖v‖²_{X^{1/2}_ζ}` (Fourier side), `τ ≥ 1`. -/
theorem lintegral_fourier_lineDeriv_sq_le {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame)
    (v : 𝓢(R3, ℂ)) (m : R3) :
    ∫⁻ ξ, ‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (16 * τ * ‖m‖ ^ 2) * habX τ F (1 / 2) v := by
  rw [habX, habXHat_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  have hA := norm_nonneg ((𝓕 v : 𝓢(R3, ℂ)) ξ)
  have hP := norm_nonneg (habSym τ F (freq ξ))
  have h1 := norm_fourier_lineDeriv_le v m ξ
  have h2 := norm_sq_le_habSym hτ F (freq ξ)
  have hm := norm_nonneg m
  have hD := norm_nonneg ((𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ)
  have hreal : ‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ ^ 2 ≤
      16 * τ * ‖m‖ ^ 2 * ((‖habSym τ F (freq ξ)‖ + τ) * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ ^ 2) := by
    calc ‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ ^ 2 ≤ (‖freq ξ‖ * ‖m‖ * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖) ^ 2 := by gcongr
      _ = ‖freq ξ‖ ^ 2 * (‖m‖ ^ 2 * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ ^ 2) := by ring
      _ ≤ (16 * τ * (‖habSym τ F (freq ξ)‖ + τ)) * (‖m‖ ^ 2 * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hτ0 : 0 ≤ τ := by linarith
  calc ‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2
      = ENNReal.ofReal (‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow hD]
    _ ≤ ENNReal.ofReal (16 * τ * ‖m‖ ^ 2 *
        ((‖habSym τ F (freq ξ)‖ + τ) * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ ^ 2)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 * τ * ‖m‖ ^ 2),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖habSym τ F (freq ξ)‖ + τ),
        ENNReal.ofReal_add hP hτ0, ENNReal.ofReal_pow hA, ofReal_norm,
        ofReal_norm]

/-- **Localized gradient realisation.** For a Schwartz `φ`, every `τ ≥ 1`, frame and direction
`m`, `u ↦ ∂_m (φu) ∈ L²(ℝ³)` extends to a bounded map `Ẋ^{1/2}_ζ → L²(ℝ³)`. The bound depends on
`τ` (through `X^{1/2}_ζ ⊂ H¹`), which the CGO step does not need uniformly. -/
theorem exists_habRealiseGrad (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (m : R3),
      ∃ D : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
        ‖D‖ ≤ Real.sqrt (16 * τ * ‖m‖ ^ 2 * C) ∧
        ∀ u, D (habEmbedDot τ F u) = (∂_{m} (schwartzMul φ u)).toLp 2 := by
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨C, hC0, fun τ hτ F m => ?_⟩
  set K : ℝ := 16 * τ * ‖m‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set l : 𝓢(R3, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure R3) :=
    ((toLpCLM ℂ ℂ 2 (volume : Measure R3)).comp
      ((lineDerivOpCLM ℂ 𝓢(R3, ℂ) m).comp (smulLeftCLM ℂ (⇑φ)))).toLinearMap with hl
  have hlu : ∀ u, l u = (∂_{m} (schwartzMul φ u)).toLp 2 := fun u => rfl
  have hb : ∀ u, ‖l u‖ ≤ Real.sqrt (K * C) * ‖habEmbedDotL τ F u‖ := by
    intro u
    rw [hlu, habEmbedDotL_apply]
    set v := schwartzMul φ u
    have hfin := (habX_half_lt_top (by linarith : (0 : ℝ) ≤ τ) F v).ne
    have h1 : ‖(∂_{m} v).toLp 2 (volume : Measure R3)‖ ^ 2 ≤ K * C * ‖habEmbedDot τ F u‖ ^ 2 := by
      rw [← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq, sq_norm_toLp_volume,
        sq_norm_habEmbedDot]
      have h2 := hC τ hτ F u v (schwartzMul_apply φ u)
      have hfin1 : ENNReal.ofReal K * habX τ F (1 / 2) v ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      have hfin2 : ENNReal.ofReal K * (ENNReal.ofReal C * habXdot τ F (1 / 2) u) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (habXdot_half_lt_top τ F u).ne)
      calc (∫⁻ ξ, ‖(𝓕 (∂_{m} v) : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2).toReal
          ≤ (ENNReal.ofReal K * habX τ F (1 / 2) v).toReal :=
            ENNReal.toReal_mono hfin1 (lintegral_fourier_lineDeriv_sq_le hτ F v m)
        _ ≤ (ENNReal.ofReal K * (ENNReal.ofReal C * habXdot τ F (1 / 2) u)).toReal :=
            ENNReal.toReal_mono hfin2 (by gcongr)
        _ = K * C * (habXdot τ F (1 / 2) u).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0,
            ENNReal.toReal_ofReal hC0, hK]
          ring
    have h3 : ‖(∂_{m} v).toLp 2 (volume : Measure R3)‖ ^ 2 ≤
        (Real.sqrt (K * C) * ‖habEmbedDot τ F u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  refine ⟨l.extendOfNorm (habEmbedDotL τ F),
    LinearMap.opNorm_extendOfNorm_le (denseRange_habEmbedDotL τ F) (Real.sqrt_nonneg _) hb,
    fun u => ?_⟩
  exact LinearMap.extendOfNorm_eq (denseRange_habEmbedDotL τ F) ⟨_, hb⟩ u

end GradBound

/-! ## Section 2: a nowhere-zero Schwartz cut-off -/

section Gauss

/-- The real Gaussian `e^{-|x|²}` as a Schwartz function (`gaussian_mem_schwartz`). -/
def habGaussR : 𝓢(R3, ℝ) :=
  Classical.choose
    (MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz (E := R3))

theorem habGaussR_apply (x : R3) : habGaussR x = Real.exp (-‖x‖ ^ 2) :=
  Classical.choose_spec
    (MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz (E := R3)) x

/-- The complex Gaussian `G(x) = e^{-|x|²}` as a Schwartz function. -/
def habGauss : 𝓢(R3, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM habGaussR

theorem habGauss_apply (x : R3) : habGauss x = ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [habGauss, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, habGaussR_apply]

theorem habGauss_ne_zero (x : R3) : habGauss x ≠ 0 := by
  rw [habGauss_apply, Complex.ofReal_ne_zero]; exact (Real.exp_pos _).ne'

end Gauss

/-! ## Section 3: bounded multipliers and pairings on `L²` -/

section Mult

/-- Multiplication by a continuous compactly supported `h` as a bounded operator on `L²`. -/
def habMulL {h : R3 → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((hc.memLp_of_hasCompactSupport (p := ∞) hs).toLp h)

theorem coeFn_habMulL {h : R3 → ℂ} (hc : Continuous h) (hs : HasCompactSupport h)
    (f : Lp ℂ 2 (volume : Measure R3)) :
    habMulL hc hs f =ᵐ[volume] fun x => h x * f x := by
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (μ := volume) (p := ∞) (q := 2) (r := 2)
    ((hc.memLp_of_hasCompactSupport (p := ∞) hs).toLp h) f
  have h2 := (hc.memLp_of_hasCompactSupport (p := ∞) (μ := volume) hs).coeFn_toLp
  filter_upwards [h1, h2] with x hx1 hx2
  rw [habMulL, ContinuousLinearMap.holderL_apply_apply, hx1, ContinuousLinearMap.mul_apply',
    hx2]

/-- Pairing with a continuous compactly supported `h`, `f ↦ ∫ f h`, as a bounded functional. -/
def habPairL {h : R3 → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) :
    StrongDual ℂ (Lp ℂ 2 (volume : Measure R3)) :=
  ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip
    ((hc.memLp_of_hasCompactSupport (p := 2) hs).toLp h)

theorem habPairL_apply {h : R3 → ℂ} (hc : Continuous h) (hs : HasCompactSupport h)
    (f : Lp ℂ 2 (volume : Measure R3)) :
    habPairL hc hs f = ∫ x, f x * h x := by
  rw [habPairL, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hs).coeFn_toLp]
    with x hx
  rw [ContinuousLinearMap.mul_apply', hx]

theorem integrable_mul_of_L2 {h : R3 → ℂ} (hc : Continuous h) (hs : HasCompactSupport h)
    (f : Lp ℂ 2 (volume : Measure R3)) : Integrable (fun x => f x * h x) := by
  have := (Lp.memLp f).integrable_mul (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hs)
  exact this

end Mult

/-! ## Section 4: the `H¹_loc` realisation -/

section Realise

/-- `x ↦ χ x * (G x)⁻¹` is continuous with compact support when `χ` is. -/
theorem continuous_div_habGauss {χ : R3 → ℂ} (hχ : Continuous χ) :
    Continuous fun x => χ x * (habGauss x)⁻¹ :=
  hχ.mul (habGauss.continuous.inv₀ habGauss_ne_zero)

theorem hasCompactSupport_div_habGauss {χ : R3 → ℂ} (hχ : HasCompactSupport χ) :
    HasCompactSupport fun x => χ x * (habGauss x)⁻¹ :=
  hχ.mul_right

/-- **`H¹_loc` realisation of `Ẋ^{1/2}_ζ`.** For `τ ≥ 1` and a frame there are `Φ ψ : ℝ³ → ℂ`
and `DΦ m ψ : ℝ³ → ℂ` (`ψ ∈ Ẋ^{1/2}_ζ`, `m ∈ ℝ³`) such that
1. `Φ (ι u) = u` and `DΦ m (ι u) = ∂_m u` a.e. for Schwartz `u`;
2. for every continuous compactly supported `χ`, `ψ ↦ χ Φ ψ` and `ψ ↦ χ DΦ m ψ` are bounded
   linear maps `Ẋ^{1/2}_ζ → L²(ℝ³)` (so `Φ ψ, DΦ m ψ ∈ L²_loc`, continuously in `ψ`);
3. `DΦ m ψ` is the weak derivative of `Φ ψ` in direction `m`: for smooth compactly supported
   `θ`, `∫ Φψ ∂_m θ = -∫ DΦ m ψ θ`. -/
theorem exists_habH1Realise {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) :
    ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
      (∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u) ∧
      (∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ))) ∧
      (∀ χ : R3 → ℂ, Continuous χ → HasCompactSupport χ →
        ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
          ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * Φ ψ x) ∧
      (∀ (m : R3) (χ : R3 → ℂ), Continuous χ → HasCompactSupport χ →
        ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
          ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * DΦ m ψ x) ∧
      (∀ (ψ : HabXDotSp τ F) (m : R3) (θ : R3 → ℂ),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ → HasCompactSupport θ →
          ∫ x, Φ ψ x * fderiv ℝ θ x m = -∫ x, DΦ m ψ x * θ x) := by
  have hG : ∀ x, habGauss x ≠ 0 := habGauss_ne_zero
  obtain ⟨C₀, -, hR⟩ := exists_habRealise habGauss
  obtain ⟨R, -, hRu⟩ := hR τ hτ F
  obtain ⟨C₁, -, hD⟩ := exists_habRealiseGrad habGauss
  choose D _ hDu using hD τ hτ F
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : HabXDotSp τ F → R3 → ℂ, Φ = fun ψ x => R ψ x / habGauss x := ⟨_, rfl⟩
  obtain ⟨DΦ, hDΦ⟩ : ∃ DΦ : R3 → HabXDotSp τ F → R3 → ℂ,
      DΦ = fun m ψ x => (D m ψ x - Φ ψ x * (∂_{m} habGauss : 𝓢(R3, ℂ)) x) / habGauss x := ⟨_, rfl⟩
  have hdG : ∀ m : R3, Continuous fun x => (∂_{m} habGauss : 𝓢(R3, ℂ)) x :=
    fun m => (∂_{m} habGauss : 𝓢(R3, ℂ)).continuous
  -- Schwartz agreement
  have hΦu : ∀ u : 𝓢(R3, ℂ), Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u := by
    intro u
    filter_upwards [(hRu u).symm ▸ SchwartzMap.coeFn_toLp (schwartzMul habGauss u) 2 volume]
      with x hx
    simp only [hΦ, hx, schwartzMul_apply]
    field_simp [hG x]
  have hDu' : ∀ (m : R3) (u : 𝓢(R3, ℂ)),
      D m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} (schwartzMul habGauss u) : 𝓢(R3, ℂ)) := by
    intro m u
    rw [hDu m u]; exact SchwartzMap.coeFn_toLp _ 2 volume
  have hprod : ∀ (m : R3) (u : 𝓢(R3, ℂ)) (x : R3), (∂_{m} (schwartzMul habGauss u) : 𝓢(R3, ℂ)) x =
      habGauss x * (∂_{m} u : 𝓢(R3, ℂ)) x + u x * (∂_{m} habGauss : 𝓢(R3, ℂ)) x := by
    intro m u x
    have hfun : (⇑(schwartzMul habGauss u)) = fun y => habGauss y * u y :=
      funext (schwartzMul_apply habGauss u)
    rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv,
      hfun, fderiv_fun_mul (habGauss.differentiableAt) (u.differentiableAt)]
    simp [smul_eq_mul]
  have hDΦu : ∀ (m : R3) (u : 𝓢(R3, ℂ)),
      DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)) := by
    intro m u
    filter_upwards [hΦu u, hDu' m u] with x hx1 hx2
    simp only [hDΦ, hx1, hx2, hprod]
    field_simp [hG x]
    ring
  refine ⟨Φ, DΦ, hΦu, hDΦu, ?_, ?_, ?_⟩
  · -- `χ Φ ψ = (χ / habGauss) R ψ`
    intro χ hχc hχs
    refine ⟨(habMulL (continuous_div_habGauss hχc) (hasCompactSupport_div_habGauss hχs)).comp R,
      fun ψ => ?_⟩
    filter_upwards [coeFn_habMulL (continuous_div_habGauss hχc)
      (hasCompactSupport_div_habGauss hχs) (R ψ)] with x hx
    rw [ContinuousLinearMap.comp_apply, hx]
    simp only [hΦ]
    ring
  · -- `χ DΦ ψ = (χ / habGauss) D ψ - (χ ∂habGauss / G²) R ψ`
    intro m χ hχc hχs
    have hc2 : Continuous fun x => χ x * (∂_{m} habGauss : 𝓢(R3, ℂ)) x * (habGauss x)⁻¹ :=
      (hχc.mul (hdG m)).mul
      (habGauss.continuous.inv₀ hG)
    have hs2 : HasCompactSupport fun x => χ x * (∂_{m} habGauss : 𝓢(R3, ℂ)) x * (habGauss x)⁻¹ :=
      (hχs.mul_right).mul_right
    set L₁ := (habMulL (continuous_div_habGauss hχc) (hasCompactSupport_div_habGauss hχs)).comp
      (D m)
    set L₂ := (habMulL (continuous_div_habGauss hc2) (hasCompactSupport_div_habGauss hs2)).comp R
    refine ⟨L₁ - L₂, fun ψ => ?_⟩
    filter_upwards [Lp.coeFn_sub (L₁ ψ) (L₂ ψ),
      coeFn_habMulL (continuous_div_habGauss hχc) (hasCompactSupport_div_habGauss hχs) (D m ψ),
      coeFn_habMulL (continuous_div_habGauss hc2) (hasCompactSupport_div_habGauss hs2) (R ψ)]
      with x hx hx1 hx2
    rw [show (L₁ - L₂) ψ = L₁ ψ - L₂ ψ from rfl, hx, Pi.sub_apply]
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, hx1, hx2, hDΦ, hΦ]
    field_simp [hG x]
  · -- weak derivative, by density from Schwartz functions
    intro ψ m θ hθ hθs
    have hθc : Continuous θ := hθ.continuous
    have hθ'c : Continuous fun x => fderiv ℝ θ x m :=
      (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hθ's : HasCompactSupport fun x => fderiv ℝ θ x m := hθs.fderiv_apply (𝕜 := ℝ) m
    -- the three coefficient functions
    obtain ⟨h₁, hh₁⟩ : ∃ h : R3 → ℂ, h = fun x => fderiv ℝ θ x m * (habGauss x)⁻¹ := ⟨_, rfl⟩
    obtain ⟨h₂, hh₂⟩ : ∃ h : R3 → ℂ, h = fun x => θ x * (habGauss x)⁻¹ := ⟨_, rfl⟩
    obtain ⟨h₃, hh₃⟩ : ∃ h : R3 → ℂ, h = fun x =>
        θ x * (∂_{m} habGauss : 𝓢(R3, ℂ)) x * (habGauss x)⁻¹ * (habGauss x)⁻¹ := ⟨_, rfl⟩
    have hc₁ : Continuous h₁ := hh₁ ▸ continuous_div_habGauss hθ'c
    have hs₁ : HasCompactSupport h₁ := hh₁ ▸ hasCompactSupport_div_habGauss hθ's
    have hc₂ : Continuous h₂ := hh₂ ▸ continuous_div_habGauss hθc
    have hs₂ : HasCompactSupport h₂ := hh₂ ▸ hasCompactSupport_div_habGauss hθs
    have hc₃ : Continuous h₃ :=
      hh₃ ▸ continuous_div_habGauss (continuous_div_habGauss (hθc.mul (hdG m)))
    have hs₃ : HasCompactSupport h₃ :=
      hh₃ ▸ hasCompactSupport_div_habGauss (hasCompactSupport_div_habGauss hθs.mul_right)
    obtain ⟨g₁, hg₁⟩ : ∃ g : HabXDotSp τ F → ℂ, g = fun ψ => habPairL hc₁ hs₁ (R ψ) := ⟨_, rfl⟩
    obtain ⟨g₂, hg₂⟩ : ∃ g : HabXDotSp τ F → ℂ, g = fun ψ =>
        -(habPairL hc₂ hs₂ (D m ψ) - habPairL hc₃ hs₃ (R ψ)) := ⟨_, rfl⟩
    have hL : ∀ ψ, ∫ x, Φ ψ x * fderiv ℝ θ x m = g₁ ψ := by
      intro ψ
      simp only [hg₁, habPairL_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hΦ, hh₁]
      ring
    have hR' : ∀ ψ, -∫ x, DΦ m ψ x * θ x = g₂ ψ := by
      intro ψ
      simp only [hg₂, habPairL_apply]
      rw [← integral_sub (integrable_mul_of_L2 hc₂ hs₂ _) (integrable_mul_of_L2 hc₃ hs₃ _)]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hDΦ, hΦ, hh₂, hh₃]
      field_simp [hG x]
    have hcont₁ : Continuous g₁ := hg₁ ▸ ((habPairL hc₁ hs₁).comp R).continuous
    have hcont₂ : Continuous g₂ :=
      hg₂ ▸ (((habPairL hc₂ hs₂).comp (D m)).continuous.sub
        ((habPairL hc₃ hs₃).comp R).continuous).neg
    have heq : g₁ ∘ habEmbedDot τ F = g₂ ∘ habEmbedDot τ F := by
      funext u
      simp only [Function.comp_apply]
      rw [← hL, ← hR']
      have e1 : ∫ x, Φ (habEmbedDot τ F u) x * fderiv ℝ θ x m = ∫ x, u x * fderiv ℝ θ x m :=
        integral_congr_ae (by filter_upwards [hΦu u] with x hx; rw [hx])
      have e2 : ∫ x, DΦ m (habEmbedDot τ F u) x * θ x = ∫ x, fderiv ℝ u x m * θ x :=
        integral_congr_ae (by
          filter_upwards [hDΦu m u] with x hx; rw [hx, lineDerivOp_apply_eq_fderiv])
      rw [e1, e2]
      have hu'c : Continuous fun x => fderiv ℝ u x m :=
        ((u.smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const
      have hi1 : Integrable fun x => fderiv ℝ u x m * θ x :=
        (hu'c.mul hθc).integrable_of_hasCompactSupport hθs.mul_left
      have hi2 : Integrable fun x => u x * fderiv ℝ θ x m :=
        (u.continuous.mul hθ'c).integrable_of_hasCompactSupport hθ's.mul_left
      have hi3 : Integrable fun x => u x * θ x :=
        (u.continuous.mul hθc).integrable_of_hasCompactSupport hθs.mul_left
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
        (fun x _ => u.differentiableAt) (fun x _ => (hθ.differentiable (by simp)) x)
    rw [hL, hR']
    exact congrFun ((denseRange_habEmbedDot τ F).equalizer hcont₁ hcont₂ heq) ψ

end Realise

/-! ## Section 5: the plane-wave shift on Schwartz functions (CGO step 4b, part 1) -/

section PlaneShift

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

/-- The plane wave `e_k(x) = e^{-2πi⟨x,k⟩}` has temperate growth. -/
theorem hasTemperateGrowth_planeWave (k : R3) : (planeWave k).HasTemperateGrowth := by
  have hlin : (fun x : R3 => (-(2 * π) * inner ℝ x k : ℝ)).HasTemperateGrowth :=
    ((-(2 * π)) • (innerSL ℝ).flip k).hasTemperateGrowth
  have h := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
  convert h using 1
  funext x
  simp only [planeWave, Function.comp_apply]
  congr 1
  push_cast
  ring

/-- Multiplication by the plane wave `e_k` on Schwartz functions. -/
def planeMul (k : R3) : 𝓢(R3, ℂ) →L[ℂ] 𝓢(R3, ℂ) := smulLeftCLM ℂ (planeWave k)

theorem planeMul_apply (k : R3) (u : 𝓢(R3, ℂ)) (x : R3) :
    planeMul k u x = planeWave k x * u x := by
  rw [planeMul, smulLeftCLM_apply_apply (hasTemperateGrowth_planeWave k), smul_eq_mul]

theorem planeWave_mul_planeWave (y ξ k : R3) :
    planeWave y ξ * planeWave k y = planeWave y (ξ + k) := by
  simp only [planeWave, ← Complex.exp_add, inner_add_left, real_inner_comm y k]
  congr 1
  push_cast
  ring

/-- **Modulation is translation on the Fourier side**: `𝓕(e_k u)(ξ) = 𝓕u(ξ + k)`. -/
theorem fourier_planeMul (k : R3) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    (𝓕 (planeMul k u) : 𝓢(R3, ℂ)) ξ = (𝓕 u : 𝓢(R3, ℂ)) (ξ + k) := by
  rw [fourier_coe, fourier_coe, fourier_eq_planeWave, fourier_eq_planeWave]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [planeMul_apply, ← mul_assoc, planeWave_mul_planeWave]

variable (T : HabTriple) {τ r : ℝ}

/-- **The plane-wave shift on the embedded Schwartz functions.** `habTildeShift` (translation
by `(r/π) e₃` on the Fourier side) sends `ι_{-ζ̃₁} u` to `ι_{ζ̃₂} (e_{(r/π) e₃} u)`: on the
`x` side it is multiplication by `e^{-2ir⟨x, e₃⟩}`. -/
theorem habTildeShift_habEmbedDot (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (u : 𝓢(R3, ℂ)) :
    habTildeShift T hτ hr hr0 (habEmbedDot τ (tildeFrame₁ T hτ hr hr0).neg u) =
      habEmbedDot τ (tildeFrame₂ T hτ hr hr0) (planeMul ((r / π) • T.e3) u) := by
  have hmp := measurePreserving_add_habWMeasure ((r / π) • T.e3)
    (habWDot_tildeFrame₂ T hτ hr hr0)
  refine Lp.ext ?_
  have h1 := coeFn_habTildeShift T hτ hr hr0
    (habEmbedDot τ (tildeFrame₁ T hτ hr hr0).neg u)
  have h2 : (fun ξ => (habEmbedDot τ (tildeFrame₁ T hτ hr hr0).neg u : R3 → ℂ)
      (ξ + (r / π) • T.e3)) =ᵐ[habMuDot τ (tildeFrame₂ T hτ hr hr0)]
      fun ξ => (𝓕 u : 𝓢(R3, ℂ)) (ξ + (r / π) • T.e3) :=
    hmp.quasiMeasurePreserving.ae_eq_comp
      ((𝓕 u : 𝓢(R3, ℂ)).coeFn_toLp 2 (habMuDot τ (tildeFrame₁ T hτ hr hr0).neg))
  have h3 := (𝓕 (planeMul ((r / π) • T.e3) u) : 𝓢(R3, ℂ)).coeFn_toLp 2
    (habMuDot τ (tildeFrame₂ T hτ hr hr0))
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  rw [e1, e2]
  change _ = ((𝓕 (planeMul ((r / π) • T.e3) u) : 𝓢(R3, ℂ)).toLp 2 _ : R3 → ℂ) ξ
  rw [e3, fourier_planeMul]

end PlaneShift

end MathlibExt.Analysis.Scattering.HabermanCGORealise3D
