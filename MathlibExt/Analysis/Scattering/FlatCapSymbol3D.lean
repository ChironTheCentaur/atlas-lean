/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The convolution symbols of the flat lens cap are elliptic (BR-11g-6, part 1)

In scaled coordinates the Euclidean cap form with launch weight `e^{-l²} ψ(l)` has the kernel
`wK ψ ρ X` of `FlatCapRescalingToLaunchOp3D`: a function of the distance `ρ` and of the depth
difference `X = ρ l + ρ² / 2` only. Its Fourier transform in `X`, at frequency `τ`, is
`2 Re M_τ(ρ) / ρ` with

  `M_τ(ρ) = ∫ ψ(l) e^{-l²} e^{-(1 + iτ)(ρ l + ρ² / 2)} dl`.

This file bounds the Fourier transform on `ℝ³` of the convolution kernel `Re M_τ(|v|) / |v|` from
below by `c / (1 + τ² + |ξ|²)`, for every `τ`, with one compactly supported cut-off `ψ`.

## Main results

* `norm_fourier_radK_le`: `|𝓕(M(|v|)/|v|)(ξ)| ≤ (4π / (2π|ξ|)²) (|M(0)| + ∫₀^∞ |M'|)`.
* `GaussProfile.norm_symbol_le`: a weight whose first three derivatives are at most
  `ε e^{-3l²/4} / (1 + |l|)` has a symbol of size at most `40 C ε / (1 + τ² + |ξ|²)`.
* `mixSym_integral_lower`: for `ψ = 1` the kernel is `√π e^{-(1+τ²)|v|²/4} / |v|`, a superposition
  of Gaussians, and its symbol is at least `e^{-π²}/2 / ((1 + τ²)/4 + |ξ|²)`.
* `exists_cutoff_symbol`: the two together, with a wide even cut-off.

## What is not proved

* This is the flat model only. The cap form itself is treated in `FlatCapCoercivity3D`.
* The constants are not optimised, and the radius `S` of the cut-off is not given a value.

## References

No mathematical novelty is claimed. A. Vasy, *A semiclassical approach to geometric X-ray
transforms in the presence of convexity*, arXiv:2012.14307, Section 3; G. Uhlmann, A. Vasy,
*The inverse problem for the local geodesic ray transform*, Invent. Math. 205 (2016), 83–120.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatCapSymbol3D

/-- The plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ## The profile of a slope weight along a line -/

/-- `M g τ ρ = ∫ g(l) e^{-(1 + iτ)(ρ l + ρ² / 2)} dl`: the Fourier transform in the depth difference
`X = ρ l + ρ² / 2` of the weight `g(l) e^{-X}`, at frequency `τ`. -/
def profM (g : ℝ → ℝ) (τ ρ : ℝ) : ℂ :=
  ∫ l : ℝ, (g l : ℂ) * Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2))

/-- Three derivatives with Gaussian bounds of size `ε`. -/
structure GaussProfile (ε : ℝ) (g g₁ g₂ g₃ : ℝ → ℝ) : Prop where
  d₁ : ∀ l, HasDerivAt g (g₁ l) l
  d₂ : ∀ l, HasDerivAt g₁ (g₂ l) l
  d₃ : ∀ l, HasDerivAt g₂ (g₃ l) l
  cont : Continuous g₃
  b₀ : ∀ l, (1 + |l|) * |g l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)
  b₁ : ∀ l, (1 + |l|) * |g₁ l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)
  b₂ : ∀ l, (1 + |l|) * |g₂ l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)
  b₃ : ∀ l, (1 + |l|) * |g₃ l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)

/-- The constant of the decay estimate. -/
def decayC : ℝ := 1200 * √(π / (1 / 8))

theorem decayC_pos : 0 < decayC := by unfold decayC; positivity

theorem profM_eq (g : ℝ → ℝ) (τ ρ : ℝ) : profM g τ ρ =
    Complex.exp ((-(τ * ρ ^ 2 / 2) : ℝ) * Complex.I) *
      ∫ l : ℝ, ((g l * Real.exp (-(ρ * l + ρ ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (l * (-(τ * ρ) / (2 * π) : ℝ))) := by
  rw [profM, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only
  push_cast
  rw [mul_left_comm, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  field_simp
  ring

theorem poly_exp_le (ρ : ℝ) :
    (2 + 2 * ρ + ρ ^ 2) * Real.exp (-(ρ ^ 2 / 10)) ≤ 1200 / (1 + ρ ^ 2) := by
  have h1 : 1 + ρ ^ 2 ≤ 20 * Real.exp (ρ ^ 2 / 20) := by
    have := Real.add_one_le_exp (ρ ^ 2 / 20); linarith [sq_nonneg ρ]
  have h2 : (1 + ρ ^ 2) ^ 2 ≤ 400 * Real.exp (ρ ^ 2 / 10) := by
    calc (1 + ρ ^ 2) ^ 2 ≤ (20 * Real.exp (ρ ^ 2 / 20)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 400 * Real.exp (ρ ^ 2 / 10) := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  rw [le_div_iff₀ (by positivity)]
  have h3 : 2 + 2 * ρ + ρ ^ 2 ≤ 3 * (1 + ρ ^ 2) := by nlinarith [sq_nonneg (ρ - 1), sq_nonneg ρ]
  calc (2 + 2 * ρ + ρ ^ 2) * Real.exp (-(ρ ^ 2 / 10)) * (1 + ρ ^ 2)
      ≤ 3 * (1 + ρ ^ 2) * Real.exp (-(ρ ^ 2 / 10)) * (1 + ρ ^ 2) := by gcongr
    _ = 3 * (1 + ρ ^ 2) ^ 2 * Real.exp (-(ρ ^ 2 / 10)) := by ring
    _ ≤ 3 * (400 * Real.exp (ρ ^ 2 / 10)) * Real.exp (-(ρ ^ 2 / 10)) := by gcongr
    _ = 1200 := by
        have : Real.exp (ρ ^ 2 / 10) * Real.exp (-(ρ ^ 2 / 10)) = 1 := by
          rw [← Real.exp_add]; simp
        linear_combination 1200 * this

/-- **Decay of the profile**, from two derivatives with Gaussian bounds. -/
theorem norm_profM_le {ε : ℝ} {g g₁ g₂ : ℝ → ℝ} (d₁ : ∀ l, HasDerivAt g (g₁ l) l)
    (d₂ : ∀ l, HasDerivAt g₁ (g₂ l) l) (hc : Continuous g₂)
    (b₀ : ∀ l, |g l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2))
    (b₁ : ∀ l, |g₁ l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2))
    (b₂ : ∀ l, |g₂ l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)) (τ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖profM g τ ρ‖ ≤ decayC * ε / (1 + (1 + τ ^ 2) * ρ ^ 2) := by
  have hε : 0 ≤ ε := by simpa using (abs_nonneg _).trans (b₀ 0)
  set E : ℝ → ℝ := fun l => Real.exp (-(ρ * l + ρ ^ 2 / 2)) with hE
  have hEd : ∀ l, HasDerivAt E (E l * (-ρ)) l := fun l => by
    have : HasDerivAt (fun l : ℝ => -(ρ * l + ρ ^ 2 / 2)) (-ρ) l := by
      have h : HasDerivAt (fun l : ℝ => ρ * l + ρ ^ 2 / 2) (ρ * 1) l :=
        ((hasDerivAt_id l).const_mul ρ).add_const (ρ ^ 2 / 2)
      rw [mul_one] at h
      exact h.neg
    exact this.exp
  have hEc : Continuous E := by fun_prop
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun l => (d₁ l).continuousAt
  have hg1c : Continuous g₁ := continuous_iff_continuousAt.2 fun l => (d₂ l).continuousAt
  set B : ℝ → ℝ := fun l => ε * (1200 / (1 + ρ ^ 2)) * Real.exp (-(1 / 8) * l ^ 2) with hB
  have hBi : Integrable B := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have key : ∀ l (c₀ c₁ c₂ : ℝ), |c₀| + |c₁| + |c₂| ≤ 2 + 2 * ρ + ρ ^ 2 →
      |c₀ * g l + c₁ * g₁ l + c₂ * g₂ l| * E l ≤ B l := by
    intro l c₀ c₁ c₂ h
    set e := ε * Real.exp (-(3 / 4) * l ^ 2) with he
    have he0 : 0 ≤ e := by positivity
    have h1 : |c₀ * g l + c₁ * g₁ l + c₂ * g₂ l| ≤ (2 + 2 * ρ + ρ ^ 2) * e := by
      calc _ ≤ |c₀ * g l| + |c₁ * g₁ l| + |c₂ * g₂ l| := abs_add_three _ _ _
        _ ≤ |c₀| * e + |c₁| * e + |c₂| * e := by
            simp only [abs_mul]
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (b₀ l) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (b₁ l) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left (b₂ l) (abs_nonneg _))
        _ = (|c₀| + |c₁| + |c₂|) * e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h he0
    have h2 : Real.exp (-(3 / 4) * l ^ 2) * E l ≤
        Real.exp (-(ρ ^ 2 / 10)) * Real.exp (-(1 / 8) * l ^ 2) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg (l + 4 / 5 * ρ)]
    calc _ ≤ (2 + 2 * ρ + ρ ^ 2) * e * E l := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 + 2 * ρ + ρ ^ 2) * ε * (Real.exp (-(3 / 4) * l ^ 2) * E l) := by rw [he]; ring
      _ ≤ (2 + 2 * ρ + ρ ^ 2) * ε *
          (Real.exp (-(ρ ^ 2 / 10)) * Real.exp (-(1 / 8) * l ^ 2)) := by gcongr
      _ = ε * ((2 + 2 * ρ + ρ ^ 2) * Real.exp (-(ρ ^ 2 / 10))) *
          Real.exp (-(1 / 8) * l ^ 2) := by ring
      _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (poly_exp_le ρ) hε)
            (Real.exp_pos _).le
  have hE0 : ∀ l, |E l| = E l := fun l => abs_of_pos (Real.exp_pos _)
  set G : ℝ → ℝ := fun l => g l * E l with hG
  set G' : ℝ → ℝ := fun l => (-ρ * g l + 1 * g₁ l + 0 * g₂ l) * E l with hG'
  set G'' : ℝ → ℝ := fun l => (ρ ^ 2 * g l + (-(2 * ρ)) * g₁ l + 1 * g₂ l) * E l with hG''
  have hd1 : ∀ l, HasDerivAt G (G' l) l := fun l =>
    ((d₁ l).mul (hEd l)).congr_deriv (by simp only [hG']; ring)
  have hd2 : ∀ l, HasDerivAt G' (G'' l) l := by
    intro l
    have h0 : HasDerivAt (fun l => -ρ * g l + g₁ l) (-ρ * g₁ l + g₂ l) l :=
      ((d₁ l).const_mul (-ρ)).add (d₂ l)
    have h := h0.mul (hEd l)
    have e : G' = fun l => (-ρ * g l + g₁ l) * E l := by funext x; simp only [hG']; ring
    rw [e]
    exact h.congr_deriv (by simp only [hG'']; ring)
  have dom : ∀ {H : ℝ → ℝ}, Continuous H → (∀ l, |H l| ≤ B l) → Integrable H := fun hH h =>
    hBi.mono' hH.aestronglyMeasurable (Eventually.of_forall h)
  have hle0 : ∀ l, |G l| ≤ B l := fun l => by
    have := key l 1 0 0 (by simp; nlinarith [sq_nonneg ρ])
    simpa [hG, abs_mul, hE0] using this
  have hle1 : ∀ l, |G' l| ≤ B l := fun l => by
    have := key l (-ρ) 1 0 (by simp [abs_of_nonneg hρ]; nlinarith [sq_nonneg ρ])
    simpa only [hG', abs_mul, hE0] using this
  have hle2 : ∀ l, |G l| + |G'' l| ≤ B l := fun l => by
    set e := ε * Real.exp (-(3 / 4) * l ^ 2) with he
    rcases abs_cases (G l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases (G'' l) with ⟨h2, -⟩ | ⟨h2, -⟩
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.exp_pos _).le).trans (key l (1 + ρ ^ 2) (-(2 * ρ)) 1 ?_))
      · rw [h1, h2]; simp only [hG, hG'']; ring
      · rw [abs_of_nonneg (by positivity : 0 ≤ 1 + ρ ^ 2), abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ 2 * ρ), abs_one]; linarith
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.exp_pos _).le).trans (key l (1 - ρ ^ 2) (2 * ρ) (-1) ?_))
      · rw [h1, h2]; simp only [hG, hG'']; ring
      · have : |1 - ρ ^ 2| ≤ 1 + ρ ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg ρ],
          by nlinarith [sq_nonneg ρ]⟩
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ρ), abs_neg, abs_one]; linarith
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.exp_pos _).le).trans (key l (-1 + ρ ^ 2) (-(2 * ρ)) 1 ?_))
      · rw [h1, h2]; simp only [hG, hG'']; ring
      · have : |-1 + ρ ^ 2| ≤ 1 + ρ ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg ρ],
          by nlinarith [sq_nonneg ρ]⟩
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * ρ), abs_one]; linarith
    · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.exp_pos _).le).trans (key l (-1 - ρ ^ 2) (2 * ρ) (-1) ?_))
      · rw [h1, h2]; simp only [hG, hG'']; ring
      · have : |-1 - ρ ^ 2| = 1 + ρ ^ 2 := by
          rw [show -1 - ρ ^ 2 = -(1 + ρ ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
        rw [this, abs_of_nonneg (by positivity : 0 ≤ 2 * ρ), abs_neg, abs_one]; linarith
  have hle2' : ∀ l, |G'' l| ≤ B l := fun l => (le_add_of_nonneg_left (abs_nonneg _)).trans (hle2 l)
  have hmain := norm_fourier_integral_le hd1 hd2 (dom (hgc.mul hEc) hle0)
    (dom (by simp only [hG']; fun_prop) hle1) (dom (by simp only [hG'']; fun_prop) hle2') hBi hle2
    (-(τ * ρ) / (2 * π))
  have e1 : (2 * π * (-(τ * ρ) / (2 * π))) ^ 2 = τ ^ 2 * ρ ^ 2 := by field_simp
  have e2 : ∫ l, B l = decayC * ε / (1 + ρ ^ 2) := by
    simp only [hB]; rw [integral_const_mul, integral_gaussian, decayC]; ring
  rw [e1, e2, div_div] at hmain
  rw [profM_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine hmain.trans ?_
  have := decayC_pos
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [mul_nonneg (sq_nonneg ρ) (mul_nonneg (sq_nonneg τ) (sq_nonneg ρ))]

/-! ## The Fourier transform of `M(|v|) / |v|` on `ℝ³` -/

/-- An isometry `ℝ³ ≃ ℝ × ℝ²` that puts `ξ` on the first axis. -/
theorem exists_isometry_axis (ξ : E3) :
    ∃ T : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E2), T ξ = WithLp.toLp 2 (‖ξ‖, (0 : E2)) := by
  have hd : Module.finrank ℝ E3 = Module.finrank ℝ (WithLp 2 (ℝ × E2)) := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (ℝ × E2))]; simp
  let A : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E2) := (stdOrthonormalBasis ℝ E3).equiv
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E2))) (finCongr hd)
  let w : WithLp 2 (ℝ × E2) := WithLp.toLp 2 (‖ξ‖, (0 : E2))
  have hn : ‖A ξ‖ = ‖w‖ := by
    rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]; simp [w]
  exact ⟨A.trans (Submodule.reflection (ℝ ∙ (A ξ - w))ᗮ), Submodule.reflection_sub hn⟩

/-- The kernel `M(|v|) / |v|`. -/
def radK (M : ℝ → ℂ) (v : E3) : ℂ := M ‖v‖ / ‖v‖

theorem slice_eq {M : ℝ → ℂ} {N : ℝ → ℂ} (hN : ∀ x, HasDerivAt N (-M x) x)
    (hN0 : Tendsto N atTop (𝓝 0)) {x : ℝ} (hx : x ≠ 0)
    (hi : Integrable fun p : E2 => M √(x ^ 2 + ‖p‖ ^ 2) / (√(x ^ 2 + ‖p‖ ^ 2) : ℝ)) :
    ∫ p : E2, M √(x ^ 2 + ‖p‖ ^ 2) / (√(x ^ 2 + ‖p‖ ^ 2) : ℝ) = 2 * π * N |x| := by
  set f : ℝ → ℂ := fun r => M √(x ^ 2 + r ^ 2) / (√(x ^ 2 + r ^ 2) : ℝ) with hf
  have hi' := (integrable_fun_norm_addHaar (μ := (volume : Measure E2)) (f := f)).1 hi
  have h := integral_fun_norm_addHaar (volume : Measure E2) f
  have hd : Module.finrank ℝ E2 = 2 := by simp
  have hv : (volume : Measure E2).real (Metric.ball 0 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]; simp [Real.pi_pos.le]
  rw [hd] at hi' h
  simp only [Nat.add_one_sub_one, pow_one] at hi' h
  have hder : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -N √(x ^ 2 + r ^ 2)) (r • f r) r := by
    intro r _
    have hp : 0 < x ^ 2 + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun r : ℝ => √(x ^ 2 + r ^ 2)) (r / √(x ^ 2 + r ^ 2)) r := by
      have := (((hasDerivAt_pow 2 r).const_add (x ^ 2)).sqrt hp.ne')
      refine this.congr_deriv ?_
      have := (Real.sqrt_pos.2 hp).ne'
      push_cast; field_simp
    have h2 := ((hN √(x ^ 2 + r ^ 2)).scomp r h1).neg
    refine h2.congr_deriv ?_
    simp only [hf, Complex.real_smul]
    push_cast; ring
  have hlim : Tendsto (fun r => -N √(x ^ 2 + r ^ 2)) atTop (𝓝 (-0)) := by
    refine (hN0.comp ?_).neg
    refine tendsto_atTop_mono (fun r => ?_) tendsto_id
    exact Real.le_sqrt_of_sq_le (by simp only [id]; nlinarith [sq_nonneg x])
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi' hlim
  have e : (fun p : E2 => M √(x ^ 2 + ‖p‖ ^ 2) / (√(x ^ 2 + ‖p‖ ^ 2) : ℝ)) =
      fun p => f ‖p‖ := rfl
  rw [e, h, hI, hv]
  simp [Real.sqrt_sq_eq_abs, mul_assoc]

theorem integral_cos_mul_eq {M M' N : ℝ → ℂ} (hN : ∀ x, HasDerivAt N (-M x) x)
    (hM : ∀ x, HasDerivAt M (M' x) x)
    (hN0 : Tendsto N atTop (𝓝 0)) (hM0 : Tendsto M atTop (𝓝 0))
    (hNi : IntegrableOn N (Ioi 0)) (hMi : IntegrableOn M' (Ioi 0)) {β : ℝ} (hβ : β ≠ 0) :
    ∫ x in Ioi (0 : ℝ), (Real.cos (β * x) : ℂ) * N x =
      (M 0 + ∫ x in Ioi (0 : ℝ), (Real.cos (β * x) : ℂ) * M' x) / β ^ 2 := by
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ
  have bd : ∀ {F : ℝ → ℂ}, IntegrableOn F (Ioi 0) →
      IntegrableOn (fun x => (Real.cos (β * x) : ℂ) * F x) (Ioi 0) := fun hF =>
    hF.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => by
      rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
  set G : ℝ → ℂ := fun x => (Real.sin (β * x) : ℂ) * N x / β -
    (Real.cos (β * x) : ℂ) * M x / β ^ 2
  have hs : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (Real.sin (β * x) : ℂ))
      (Real.cos (β * x) * β : ℝ) x :=
    fun x => (by simpa using ((hasDerivAt_id x).const_mul β).sin :
      HasDerivAt (fun x : ℝ => Real.sin (β * x)) (Real.cos (β * x) * β) x).ofReal_comp
  have hc : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => (Real.cos (β * x) : ℂ)) (-Real.sin (β * x) * β : ℝ) x :=
    fun x => (by simpa using ((hasDerivAt_id x).const_mul β).cos :
      HasDerivAt (fun x : ℝ => Real.cos (β * x)) (-Real.sin (β * x) * β) x).ofReal_comp
  have hG : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G
      ((Real.cos (β * x) : ℂ) * N x - (Real.cos (β * x) : ℂ) * M' x / β ^ 2) x := by
    intro x _
    refine ((((hs x).mul (hN x)).div_const (β : ℂ)).sub
      (((hc x).mul (hM x)).div_const ((β : ℂ) ^ 2))).congr_deriv ?_
    push_cast; field_simp; ring
  have small : ∀ {F : ℝ → ℂ} {t : ℝ → ℝ}, (∀ x, |t x| ≤ 1) → Tendsto F atTop (𝓝 0) →
      Tendsto (fun x => (t x : ℂ) * F x) atTop (𝓝 0) := by
    intro F t ht hF
    refine squeeze_zero_norm (fun x => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hF)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht x)
  have hlim : Tendsto G atTop (𝓝 (0 / β - 0 / β ^ 2)) :=
    ((small (fun x => Real.abs_sin_le_one _) hN0).div_const _).sub
      ((small (fun x => Real.abs_cos_le_one _) hM0).div_const _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hG ((bd hNi).sub ((bd hMi).div_const _)) hlim
  rw [integral_sub (bd hNi) ((bd hMi).div_const _), integral_div] at h
  rw [sub_eq_iff_eq_add.1 h]
  simp only [G, mul_zero, Real.sin_zero, Real.cos_zero]
  push_cast; field_simp; ring

/-- **Decay of the Fourier transform of a radial kernel**: with `β = 2π|ξ|`,
`|𝓕(M(|v|)/|v|)(ξ)| ≤ (4π / β²) (|M(0)| + ∫₀^∞ |M'|)`. -/
theorem norm_fourier_radK_le {M M' : ℝ → ℂ} (hM : ∀ x, HasDerivAt M (M' x) x)
    (hM0 : Tendsto M atTop (𝓝 0)) (hMi : IntegrableOn M (Ioi 0)) (hMi' : IntegrableOn M' (Ioi 0))
    (hk : Integrable (radK M)) {ξ : E3} (hξ : ξ ≠ 0) :
    ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * radK M v‖ ≤
      4 * π / (2 * π * ‖ξ‖) ^ 2 * (‖M 0‖ + ∫ x in Ioi (0 : ℝ), ‖M' x‖) := by
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun l => (hM l).continuousAt
  set N : ℝ → ℂ := fun x => (∫ y in Ioi (0 : ℝ), M y) - ∫ y in (0 : ℝ)..x, M y with hNdef
  have hN : ∀ x, HasDerivAt N (-M x) x := fun x => by
    have h := (hasDerivAt_const x (∫ y in Ioi (0 : ℝ), M y)).sub
      (intervalIntegral.integral_hasDerivAt_right (hMc.intervalIntegrable 0 x)
        (hMc.stronglyMeasurableAtFilter _ _) hMc.continuousAt)
    rw [zero_sub] at h
    exact h
  have hN0 : Tendsto N atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∫ y in Ioi (0 : ℝ), M y)).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hMi tendsto_id)
  obtain ⟨T, hT⟩ := exists_isometry_axis ξ
  set b := ‖ξ‖ with hb
  have hb0 : 0 < b := norm_pos_iff.2 hξ
  have hmp : MeasurePreserving (fun v : E3 => WithLp.ofLp (T v)) volume
      (volume : Measure (ℝ × E2)) :=
    (WithLp.volume_preserving_ofLp ℝ E2).comp T.measurePreserving
  have hme : MeasurableEmbedding (fun v : E3 => WithLp.ofLp (T v)) :=
    (T.toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (ℝ × E2)).symm).measurableEmbedding
  have hnorm : ∀ v : E3, ‖v‖ = √((WithLp.ofLp (T v)).1 ^ 2 + ‖(WithLp.ofLp (T v)).2‖ ^ 2) := by
    intro v
    rw [← T.norm_map v, WithLp.prod_norm_eq_of_L2]; simp
  have hinner : ∀ v : E3, inner ℝ v ξ = (WithLp.ofLp (T v)).1 * b := by
    intro v
    rw [← T.inner_map_map v ξ, hT, WithLp.prod_inner_apply]; simp [mul_comm]
  set K : ℝ × E2 → ℂ := fun q => M √(q.1 ^ 2 + ‖q.2‖ ^ 2) / (√(q.1 ^ 2 + ‖q.2‖ ^ 2) : ℝ) with hK
  have hKe : ∀ v, radK M v = K (WithLp.ofLp (T v)) := fun v => by rw [radK, hnorm v]
  have hKi : Integrable K (volume.prod volume) := by
    have : Integrable (K ∘ fun v : E3 => WithLp.ofLp (T v)) := by
      refine hk.congr (Eventually.of_forall fun v => hKe v)
    exact (hmp.integrable_comp_emb hme).1 this
  set P : ℝ × E2 → ℂ := fun q => Complex.exp (2 * π * Complex.I * (q.1 * b : ℝ)) * K q with hP
  have hPi : Integrable P (volume.prod volume) := by
    refine hKi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
    rw [show (2 * π * Complex.I * (q.1 * b : ℝ) : ℂ) = (2 * π * (q.1 * b) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 : ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * radK M v = ∫ q, P q := by
    rw [← hmp.integral_comp hme]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [hP, hinner v, hKe v])
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hsl : ∀ᵐ x : ℝ, ∫ p : E2, K (x, p) = 2 * π * N |x| := by
    filter_upwards [hKi.prod_right_ae, hne] with x hx hx0
    exact slice_eq hN hN0 hx0 hx
  have hNi : Integrable fun x : ℝ => N |x| := by
    have h : Integrable fun x : ℝ => (2 * π * N |x|) :=
      hKi.integral_prod_left.congr hsl
    have := h.const_mul (2 * π : ℂ)⁻¹
    refine this.congr (Eventually.of_forall fun x => ?_)
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    simp only; field_simp
  have hNi' : IntegrableOn N (Ioi 0) :=
    hNi.integrableOn.congr_fun (fun x hx => by simp only [abs_of_pos (show (0 : ℝ) < x from hx)])
      measurableSet_Ioi
  have h2 : ∫ q, P q = 4 * π * ∫ x in Ioi (0 : ℝ), (Real.cos (2 * π * b * x) : ℂ) * N x := by
    have hstep : ∫ q, P q = ∫ x : ℝ, 2 * π * ((Real.cos (2 * π * b * |x|) : ℂ) * N |x| +
        Complex.I * ((Real.sin (2 * π * b * x) : ℂ) * N |x|)) := by
      rw [show (volume : Measure (ℝ × E2)) = volume.prod volume from rfl, integral_prod _ hPi]
      refine integral_congr_ae ?_
      filter_upwards [hsl] with x hx
      simp only [hP]
      rw [integral_const_mul, hx,
        show (2 * π * Complex.I * (x * b : ℝ) : ℂ) = (2 * π * b * x : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Real.cos_abs (2 * π * b * x), abs_mul, abs_of_pos (by positivity : 0 < 2 * π * b)]
      ring
    have ic : Integrable fun x : ℝ => (Real.cos (2 * π * b * |x|) : ℂ) * N |x| :=
      hNi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => by
        rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
    have is : Integrable fun x : ℝ => (Real.sin (2 * π * b * x) : ℂ) * N |x| :=
      hNi.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun x => by
        rw [Complex.norm_real]; exact Real.abs_sin_le_one _)
    have hodd : ∫ x : ℝ, (Real.sin (2 * π * b * x) : ℂ) * N |x| = 0 := by
      have h := integral_neg_eq_self (fun x : ℝ => (Real.sin (2 * π * b * x) : ℂ) * N |x|) volume
      have e : ∀ x : ℝ, (Real.sin (2 * π * b * -x) : ℂ) * N |(-x)| =
          -((Real.sin (2 * π * b * x) : ℂ) * N |x|) := fun x => by
        rw [abs_neg, mul_neg, Real.sin_neg]; push_cast; ring
      simp_rw [e] at h
      rw [integral_neg] at h
      exact self_eq_neg.1 h.symm
    have hev : ∫ x : ℝ, (Real.cos (2 * π * b * |x|) : ℂ) * N |x| =
        2 * ∫ x in Ioi (0 : ℝ), (Real.cos (2 * π * b * x) : ℂ) * N x := by
      have h := integral_fun_norm_addHaar (volume : Measure ℝ)
        (fun x : ℝ => (Real.cos (2 * π * b * x) : ℂ) * N x)
      have hv : (volume : Measure ℝ).real (Metric.ball 0 1) = 2 := by
        rw [Measure.real, Real.volume_ball]; norm_num
      rw [hv] at h
      simpa using h
    rw [hstep, integral_const_mul, integral_add ic (is.const_mul _), integral_const_mul, hodd,
      hev, mul_zero, add_zero]
    ring
  have hβ : 2 * π * b ≠ 0 := by positivity
  rw [h1, h2, integral_cos_mul_eq hN hM hN0 hM0 hNi' hMi' hβ]
  have hle : ‖∫ x in Ioi (0 : ℝ), (Real.cos (2 * π * b * x) : ℂ) * M' x‖ ≤
      ∫ x in Ioi (0 : ℝ), ‖M' x‖ :=
    norm_integral_le_of_norm_le hMi'.norm (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e4 : ‖(4 * π : ℂ)‖ = 4 * π := by simp [abs_of_pos Real.pi_pos]
  rw [e4, mul_div_assoc', div_mul_eq_mul_div]
  gcongr
  exact (norm_add_le _ _).trans (by gcongr)

/-! ## Identities and bounds for the profile -/

theorem exp_factor (τ ρ l : ℝ) :
    ‖Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2))‖ ≤ Real.exp (l ^ 2 / 2) := by
  have : (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2) : ℂ) =
      ((-(ρ * l + ρ ^ 2 / 2) : ℝ) : ℂ) + (-τ * (ρ * l + ρ ^ 2 / 2) : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (l + ρ)])

theorem norm_profile_le {ε : ℝ} {g : ℝ → ℝ}
    (b : ∀ l, |g l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)) (τ ρ l : ℝ) :
    ‖(g l : ℂ) * Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2))‖ ≤
      ε * Real.exp (-(1 / 4) * l ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ε * Real.exp (-(3 / 4) * l ^ 2) * Real.exp (l ^ 2 / 2) :=
        mul_le_mul (b l) (exp_factor τ ρ l) (norm_nonneg _) ((abs_nonneg _).trans (b l))
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem integrable_profile {ε : ℝ} {g : ℝ → ℝ} (hc : Continuous g)
    (b : ∀ l, |g l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)) (τ ρ : ℝ) :
    Integrable fun l : ℝ => (g l : ℂ) *
      Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2)) := by
  refine ((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul ε).mono'
    (by fun_prop) (Eventually.of_forall fun l => norm_profile_le b τ ρ l)

theorem continuous_profM_of_bound {ε : ℝ} {g : ℝ → ℝ} (hc : Continuous g)
    (b : ∀ l, |g l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2)) (τ : ℝ) : Continuous (profM g τ) := by
  refine continuous_of_dominated (bound := fun l => ε * Real.exp (-(1 / 4) * l ^ 2))
    (fun ρ => by fun_prop) (fun ρ => Eventually.of_forall fun l => ?_)
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul ε)
    (Eventually.of_forall fun l => by fun_prop)
  exact norm_profile_le b τ ρ l

theorem le_of_weighted {x l B : ℝ} (h : (1 + |l|) * |x| ≤ B) : |x| ≤ B :=
  (le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg l])).trans h

theorem abs_mul_le_of_weighted {x l B : ℝ} (h : (1 + |l|) * |x| ≤ B) : |l * x| ≤ B := by
  rw [abs_mul]; nlinarith [abs_nonneg l, abs_nonneg x]

namespace GaussProfile

variable {ε : ℝ} {g g₁ g₂ g₃ : ℝ → ℝ}

theorem cont₀ (H : GaussProfile ε g g₁ g₂ g₃) : Continuous g :=
  continuous_iff_continuousAt.2 fun l => (H.d₁ l).continuousAt

theorem cont₁ (H : GaussProfile ε g g₁ g₂ g₃) : Continuous g₁ :=
  continuous_iff_continuousAt.2 fun l => (H.d₂ l).continuousAt

theorem cont₂ (H : GaussProfile ε g g₁ g₂ g₃) : Continuous g₂ :=
  continuous_iff_continuousAt.2 fun l => (H.d₃ l).continuousAt

theorem eps_nonneg (H : GaussProfile ε g g₁ g₂ g₃) : 0 ≤ ε := by
  simpa using (abs_nonneg _).trans (le_of_weighted (H.b₀ 0))

/-- Integration by parts in the slope: `(1 + iτ) ρ M_g = M_{g'}`. -/
theorem mul_profM (H : GaussProfile ε g g₁ g₂ g₃) (τ ρ : ℝ) :
    (1 + τ * Complex.I) * ρ * profM g τ ρ = profM g₁ τ ρ := by
  have i0 := integrable_profile H.cont₀ (fun l => le_of_weighted (H.b₀ l)) τ ρ
  have i1 := integrable_profile H.cont₁ (fun l => le_of_weighted (H.b₁ l)) τ ρ
  have hd : ∀ l : ℝ, HasDerivAt (fun l : ℝ => (g l : ℂ) *
      Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2)))
      ((g₁ l : ℂ) * Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2)) -
        (1 + τ * Complex.I) * ρ * ((g l : ℂ) *
          Complex.exp (-(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2)))) l := by
    intro l
    have h1 : HasDerivAt (fun l : ℝ => -(1 + τ * Complex.I) * (ρ * l + ρ ^ 2 / 2))
        (-(1 + τ * Complex.I) * (ρ * 1)) l :=
      (((Complex.ofRealCLM.hasDerivAt (x := l)).const_mul (ρ : ℂ)).add_const _).const_mul _
    refine ((H.d₁ l).ofReal_comp.mul h1.cexp).congr_deriv ?_
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (i1.sub (i0.const_mul _)) i0
  rw [integral_sub i1 (i0.const_mul _), integral_const_mul] at h
  exact (sub_eq_zero.1 h).symm

/-- The derivative of the profile in `ρ`. -/
theorem hasDerivAt_profM (H : GaussProfile ε g g₁ g₂ g₃) (τ ρ : ℝ) :
    HasDerivAt (profM g τ)
      (-(1 + τ * Complex.I) * profM (fun l => l * g l) τ ρ - profM g₁ τ ρ) ρ := by
  have hc0 := H.cont₀
  have i0 := integrable_profile hc0 (fun l => le_of_weighted (H.b₀ l)) τ ρ
  have il := integrable_profile (g := fun l => l * g l) (by fun_prop)
    (fun l => abs_mul_le_of_weighted (H.b₀ l)) τ ρ
  set z : ℂ := 1 + τ * Complex.I with hz
  have hd : ∀ l r : ℝ, HasDerivAt (fun r : ℝ => (g l : ℂ) * Complex.exp (-z * (r * l + r ^ 2 / 2)))
      ((g l : ℂ) * (Complex.exp (-z * (r * l + r ^ 2 / 2)) * (-z * (l + r)))) r := by
    intro l r
    have h0 := Complex.ofRealCLM.hasDerivAt (x := r)
    have h1 : HasDerivAt (fun r : ℝ => -z * ((r : ℂ) * l + (r : ℂ) ^ 2 / 2)) (-z * (l + r)) r := by
      refine (((h0.mul_const (l : ℂ)).add ((h0.pow 2).div_const 2)).const_mul (-z)).congr_deriv ?_
      simp
    exact h1.cexp.const_mul _
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (r l : ℝ) => (g l : ℂ) * Complex.exp (-z * (r * l + r ^ 2 / 2)))
    (F' := fun (r l : ℝ) => (g l : ℂ) *
      (Complex.exp (-z * (r * l + r ^ 2 / 2)) * (-z * (l + r))))
    (bound := fun l => ‖z‖ * (2 + |ρ|) * (ε * Real.exp (-(1 / 4) * l ^ 2)))
    (Metric.ball_mem_nhds ρ one_pos) (Eventually.of_forall fun r => by fun_prop) i0 (by fun_prop)
    (Eventually.of_forall fun l r hr => ?_)
    (((integrable_exp_neg_mul_sq (by norm_num)).const_mul ε).const_mul _)
    (Eventually.of_forall fun l r _ => hd l r)).2
  · refine key.congr_deriv ?_
    have e : profM g₁ τ ρ = z * ρ * profM g τ ρ := (H.mul_profM τ ρ).symm
    rw [e, profM, profM, ← integral_const_mul, ← integral_const_mul, ← integral_sub
      (il.const_mul _) (i0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only
    push_cast; ring
  · have hr' : |r| ≤ 1 + |ρ| := by
      have h1 : |r - ρ| < 1 := by simpa [Real.dist_eq] using hr
      have := abs_add_le (r - ρ) ρ
      rw [sub_add_cancel] at this; linarith
    have h1 : ‖(l + r : ℂ)‖ ≤ (2 + |ρ|) * (1 + |l|) := by
      rw [← Complex.ofReal_add, Complex.norm_real]
      refine (abs_add_le _ _).trans ?_
      nlinarith [abs_nonneg l, abs_nonneg ρ, mul_nonneg (abs_nonneg l) (abs_nonneg ρ)]
    have h2 := exp_factor τ r l
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc |g l| * (‖Complex.exp (-z * (r * l + r ^ 2 / 2))‖ * (‖z‖ * ‖(l + r : ℂ)‖))
        ≤ |g l| * (Real.exp (l ^ 2 / 2) * (‖z‖ * ((2 + |ρ|) * (1 + |l|)))) := by gcongr
      _ = ‖z‖ * (2 + |ρ|) * (((1 + |l|) * |g l|) * Real.exp (l ^ 2 / 2)) := by ring
      _ ≤ ‖z‖ * (2 + |ρ|) * ((ε * Real.exp (-(3 / 4) * l ^ 2)) * Real.exp (l ^ 2 / 2)) := by
          have := H.b₀ l
          gcongr
      _ = _ := by rw [mul_assoc ε, ← Real.exp_add]; congr 4; ring

theorem norm_profM_le' (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖profM g τ ρ‖ ≤ decayC * ε / (1 + (1 + τ ^ 2) * ρ ^ 2) :=
  norm_profM_le H.d₁ H.d₂ H.cont₂ (fun l => le_of_weighted (H.b₀ l))
    (fun l => le_of_weighted (H.b₁ l)) (fun l => le_of_weighted (H.b₂ l)) τ hρ

theorem norm_profM_one_le (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖profM g₁ τ ρ‖ ≤ decayC * ε / (1 + (1 + τ ^ 2) * ρ ^ 2) :=
  norm_profM_le H.d₂ H.d₃ H.cont (fun l => le_of_weighted (H.b₁ l))
    (fun l => le_of_weighted (H.b₂ l)) (fun l => le_of_weighted (H.b₃ l)) τ hρ

theorem norm_profM_mul_le (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖profM (fun l => l * g l) τ ρ‖ ≤ decayC * (3 * ε) / (1 + (1 + τ ^ 2) * ρ ^ 2) := by
  have hε := H.eps_nonneg
  have h0 := H.cont₀
  have h1 := H.cont₁
  have h2 := H.cont₂
  refine norm_profM_le (g := fun l => l * g l) (g₁ := fun l => g l + l * g₁ l)
    (g₂ := fun l => 2 * g₁ l + l * g₂ l) (fun l => ?_) (fun l => ?_) (by fun_prop)
    (fun l => ?_) (fun l => ?_) (fun l => ?_) τ hρ
  · exact ((hasDerivAt_id l).mul (H.d₁ l)).congr_deriv (by simp)
  · exact ((H.d₁ l).add ((hasDerivAt_id l).mul (H.d₂ l))).congr_deriv (by simp; ring)
  · have := abs_mul_le_of_weighted (H.b₀ l)
    have : 0 ≤ ε * Real.exp (-(3 / 4) * l ^ 2) := by positivity
    linarith
  · have a1 := abs_mul_le_of_weighted (H.b₁ l)
    have a2 := le_of_weighted (H.b₀ l)
    have := abs_add_le (g l) (l * g₁ l)
    have : 0 ≤ ε * Real.exp (-(3 / 4) * l ^ 2) := by positivity
    linarith
  · have a1 := abs_mul_le_of_weighted (H.b₂ l)
    have a2 := le_of_weighted (H.b₁ l)
    have := abs_add_le (2 * g₁ l) (l * g₂ l)
    rw [abs_mul 2, abs_two] at this
    linarith

end GaussProfile

theorem lorentz_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ρ : ℝ => (1 + (a * ρ) ^ 2)⁻¹) (Ioi 0) ∧
      ∫ ρ in Ioi (0 : ℝ), (1 + (a * ρ) ^ 2)⁻¹ = π / (2 * a) := by
  constructor
  · exact (integrable_inv_one_add_sq.comp_mul_left' ha.ne').integrableOn
  · rw [integral_comp_mul_left_Ioi (fun x => (1 + x ^ 2)⁻¹) 0 ha, mul_zero,
      integral_Ioi_inv_one_add_sq]
    simp; field_simp

theorem norm_one_add_mul_I (τ : ℝ) : ‖(1 + τ * Complex.I : ℂ)‖ = √(1 + τ ^ 2) := by
  have := Complex.norm_add_mul_I 1 τ
  simpa using this

namespace GaussProfile

variable {ε : ℝ} {g g₁ g₂ g₃ : ℝ → ℝ}

theorem den_eq (τ ρ : ℝ) : 1 + (1 + τ ^ 2) * ρ ^ 2 = 1 + (√(1 + τ ^ 2) * ρ) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem mul_norm_profM_le (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ * ‖profM g τ ρ‖ ≤ decayC * ε / √(1 + τ ^ 2) * (1 + (√(1 + τ ^ 2) * ρ) ^ 2)⁻¹ := by
  have h1 := H.norm_profM_one_le τ hρ
  rw [← H.mul_profM, norm_mul, norm_mul, norm_one_add_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hρ, den_eq] at h1
  have ha : 0 < √(1 + τ ^ 2) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  calc _ = √(1 + τ ^ 2) * ρ * ‖profM g τ ρ‖ := by ring
    _ ≤ _ := h1.trans_eq (div_eq_mul_inv _ _)

theorem continuous_profM (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) : Continuous (profM g τ) :=
  continuous_iff_continuousAt.2 fun ρ => (H.hasDerivAt_profM τ ρ).continuousAt

theorem integrable_radK (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) :
    Integrable (radK (profM g τ)) ∧
      ∫ v, ‖radK (profM g τ) v‖ ≤ 2 * π ^ 2 * decayC * ε / (1 + τ ^ 2) := by
  have hc := H.continuous_profM τ
  have ha : 0 < √(1 + τ ^ 2) := by positivity
  obtain ⟨li, lv⟩ := lorentz_integral ha
  have hd : Module.finrank ℝ E3 = 3 := by simp
  have hb : ∀ y ∈ Ioi (0 : ℝ), ‖y ^ 2 • (profM g τ y / y)‖ = y * ‖profM g τ y‖ := by
    intro y hy
    have hy : 0 < y := hy
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy,
      abs_of_nonneg (by positivity)]
    field_simp
  have hi : IntegrableOn (fun y : ℝ => y ^ 2 • (profM g τ y / y)) (Ioi 0) := by
    refine (li.const_mul (decayC * ε / √(1 + τ ^ 2))).mono' ?_ ?_
    · exact (((measurable_id.pow_const 2).smul
        (hc.measurable.div Complex.measurable_ofReal))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      rw [hb y hy]
      exact H.mul_norm_profM_le τ (le_of_lt hy)
  constructor
  · have := (integrable_fun_norm_addHaar (volume : Measure E3)
      (f := fun y : ℝ => profM g τ y / y)).2 (by rw [hd]; exact hi)
    exact this
  · have h := integral_fun_norm_addHaar (volume : Measure E3) (fun y : ℝ => ‖profM g τ y / y‖)
    have hv : (volume : Measure E3).real (Metric.ball 0 1) = 4 / 3 * π := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [hd, hv] at h
    have h2 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • ‖profM g τ y / y‖ ≤
        ∫ y in Ioi (0 : ℝ), decayC * ε / √(1 + τ ^ 2) * (1 + (√(1 + τ ^ 2) * y) ^ 2)⁻¹ := by
      refine setIntegral_mono_on ?_ (li.const_mul _) measurableSet_Ioi fun y hy => ?_
      · refine IntegrableOn.congr_fun (Integrable.norm hi) (fun y _ => ?_) measurableSet_Ioi
        simp only [norm_smul, norm_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      · refine le_trans (le_of_eq ?_) (H.mul_norm_profM_le τ (le_of_lt hy))
        rw [← hb y hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; rfl
    rw [integral_const_mul, lv] at h2
    calc _ = 3 • (4 / 3 * π) • ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • ‖profM g τ y / y‖ := h
      _ = 4 * π * ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • ‖profM g τ y / y‖ := by
          simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
      _ ≤ 4 * π * (decayC * ε / √(1 + τ ^ 2) * (π / (2 * √(1 + τ ^ 2)))) := by gcongr
      _ = 2 * π ^ 2 * decayC * ε / √(1 + τ ^ 2) ^ 2 := by field_simp; ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]

/-- **The symbol of a profile**: `|𝓕(M(|v|)/|v|)(ξ)| ≤ 40 C ε / (1 + τ² + |ξ|²)`. -/
theorem norm_symbol_le (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) (ξ : E3) :
    ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * radK (profM g τ) v‖ ≤
      40 * decayC * ε / (1 + τ ^ 2 + ‖ξ‖ ^ 2) := by
  have hε := H.eps_nonneg
  have hC := decayC_pos
  have hc := H.continuous_profM τ
  have ha : 0 < √(1 + τ ^ 2) := by positivity
  have ha1 : 1 ≤ √(1 + τ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg τ])
  obtain ⟨li, lv⟩ := lorentz_integral ha
  obtain ⟨hk, hk1⟩ := H.integrable_radK τ
  set X := ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * radK (profM g τ) v‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hA : X * (1 + τ ^ 2) ≤ 20 * decayC * ε := by
    have h1 : X ≤ ∫ v, ‖radK (profM g τ) v‖ :=
      norm_integral_le_of_norm_le hk.norm (Eventually.of_forall fun v => by
        rw [norm_mul, show (2 * π * Complex.I * inner ℝ v ξ : ℂ) =
          (2 * π * inner ℝ v ξ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
    have h2 := h1.trans hk1
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 2 * π ^ 2 ≤ 20 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    refine h2.trans ?_
    gcongr
  have hB : X * ‖ξ‖ ^ 2 ≤ 20 * decayC * ε := by
    by_cases hξ : ξ = 0
    · rw [hξ, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hdom : ∀ ρ ∈ Ioi (0 : ℝ),
        ‖-(1 + τ * Complex.I) * profM (fun l => l * g l) τ ρ - profM g₁ τ ρ‖ ≤
          4 * √(1 + τ ^ 2) * (decayC * ε) * (1 + (√(1 + τ ^ 2) * ρ) ^ 2)⁻¹ := by
      intro ρ hρ
      have a1 := H.norm_profM_mul_le τ (le_of_lt hρ)
      have a2 := H.norm_profM_one_le τ (le_of_lt hρ)
      rw [den_eq, div_eq_mul_inv] at a1 a2
      set q := (1 + (√(1 + τ ^ 2) * ρ) ^ 2)⁻¹
      have hq : 0 ≤ q := by positivity
      calc _ ≤ ‖-(1 + τ * Complex.I) * profM (fun l => l * g l) τ ρ‖ + ‖profM g₁ τ ρ‖ :=
            norm_sub_le _ _
        _ ≤ √(1 + τ ^ 2) * (decayC * (3 * ε) * q) + decayC * ε * q := by
            rw [norm_mul, norm_neg, norm_one_add_mul_I]
            gcongr
        _ ≤ √(1 + τ ^ 2) * (decayC * (3 * ε) * q) + √(1 + τ ^ 2) * (decayC * ε * q) := by
            exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) ha1)
        _ = _ := by ring
    have hcg : Continuous fun ρ =>
        -(1 + τ * Complex.I) * profM (fun l => l * g l) τ ρ - profM g₁ τ ρ := by
      have h0 := H.cont₀
      exact (continuous_const.mul (continuous_profM_of_bound (by fun_prop)
        (fun l => abs_mul_le_of_weighted (H.b₀ l)) τ)).sub
        (continuous_profM_of_bound H.cont₁ (fun l => le_of_weighted (H.b₁ l)) τ)
    have hMi' : IntegrableOn (fun ρ =>
        -(1 + τ * Complex.I) * profM (fun l => l * g l) τ ρ - profM g₁ τ ρ) (Ioi 0) :=
      (li.const_mul _).mono' hcg.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hdom))
    have hb : ∀ ρ ∈ Ioi (0 : ℝ),
        ‖profM g τ ρ‖ ≤ decayC * ε * (1 + (√(1 + τ ^ 2) * ρ) ^ 2)⁻¹ := fun ρ hρ => by
      have := H.norm_profM_le' τ (le_of_lt hρ)
      rwa [den_eq, div_eq_mul_inv] at this
    have hMi : IntegrableOn (profM g τ) (Ioi 0) :=
      (li.const_mul _).mono' hc.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
    have hM0 : Tendsto (profM g τ) atTop (𝓝 0) := by
      have ht : Tendsto (fun ρ : ℝ => decayC * ε * (1 + (√(1 + τ ^ 2) * ρ) ^ 2)⁻¹) atTop
          (𝓝 (decayC * ε * 0)) := by
        refine (tendsto_inv_atTop_zero.comp ?_).const_mul _
        exact tendsto_atTop_add_const_left _ _
          ((tendsto_pow_atTop two_ne_zero).comp (tendsto_id.const_mul_atTop ha))
      rw [mul_zero] at ht
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [eventually_gt_atTop 0] with ρ hρ using hb ρ hρ
    have h1 := norm_fourier_radK_le (H.hasDerivAt_profM τ) hM0 hMi hMi' hk hξ
    have h2 : ∫ ρ in Ioi (0 : ℝ),
        ‖-(1 + τ * Complex.I) * profM (fun l => l * g l) τ ρ - profM g₁ τ ρ‖ ≤
          2 * π * (decayC * ε) := by
      refine (setIntegral_mono_on hMi'.norm (li.const_mul _) measurableSet_Ioi hdom).trans_eq ?_
      rw [integral_const_mul, lv]; field_simp; ring
    have h3 : ‖profM g τ 0‖ ≤ decayC * ε := by simpa using H.norm_profM_le' τ le_rfl
    have h4 : X ≤ 4 * π / (2 * π * ‖ξ‖) ^ 2 * (decayC * ε + 2 * π * (decayC * ε)) :=
      h1.trans (by gcongr)
    calc X * ‖ξ‖ ^ 2 ≤ 4 * π / (2 * π * ‖ξ‖) ^ 2 * (decayC * ε + 2 * π * (decayC * ε)) *
          ‖ξ‖ ^ 2 := by gcongr
      _ = (1 / π + 2) * (decayC * ε) := by field_simp; ring
      _ ≤ (1 + 2) * (decayC * ε) := by
          gcongr
          rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      _ ≤ _ := by nlinarith [mul_nonneg hC.le hε]
  rw [le_div_iff₀ (by positivity)]
  linarith

end GaussProfile

/-! ## Gaussian profiles and the slope cut-off -/

theorem weight_poly_le (x : ℝ) :
    (1 + x) * (7 + 18 * x + 12 * x ^ 2 + 8 * x ^ 3) ≤ 3000 * Real.exp (x ^ 2 / 8) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x ^ 2 / 8) (by positivity)
  nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2 - x),
    sq_nonneg (x ^ 2 - 1), sq_nonneg x, sq_nonneg (x ^ 2)]

/-- `θ(l) e^{-l²}` is a Gaussian profile, small when `θ` lives on `|l| ≥ S`. -/
theorem gaussProfile_mul {θ θ₁ θ₂ θ₃ : ℝ → ℝ} {L S : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (d₁ : ∀ l, HasDerivAt θ (θ₁ l) l) (d₂ : ∀ l, HasDerivAt θ₁ (θ₂ l) l)
    (d₃ : ∀ l, HasDerivAt θ₂ (θ₃ l) l) (hc : Continuous θ₃)
    (hb : ∀ l, |θ l| ≤ L ∧ |θ₁ l| ≤ L ∧ |θ₂ l| ≤ L ∧ |θ₃ l| ≤ L)
    (h0 : ∀ l, |l| < S → θ l = 0 ∧ θ₁ l = 0 ∧ θ₂ l = 0 ∧ θ₃ l = 0) :
    GaussProfile (3000 * L * Real.exp (-(S ^ 2 / 8)))
      (fun l => θ l * Real.exp (-l ^ 2))
      (fun l => (θ₁ l - 2 * l * θ l) * Real.exp (-l ^ 2))
      (fun l => (θ₂ l - 4 * l * θ₁ l + (4 * l ^ 2 - 2) * θ l) * Real.exp (-l ^ 2))
      (fun l => (θ₃ l - 6 * l * θ₂ l + (12 * l ^ 2 - 6) * θ₁ l + (12 * l - 8 * l ^ 3) * θ l) *
        Real.exp (-l ^ 2)) := by
  have he : ∀ l : ℝ, HasDerivAt (fun l : ℝ => Real.exp (-l ^ 2))
      (Real.exp (-l ^ 2) * (-(2 * l))) l :=
    fun l => by
      have h : HasDerivAt (fun l : ℝ => -l ^ 2) (-(2 * l)) l := by
        have h := (hasDerivAt_pow 2 l).neg
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
        exact h
      exact h.exp
  have hid : ∀ l : ℝ, HasDerivAt (fun l : ℝ => l) 1 l := hasDerivAt_id
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun l => (d₁ l).continuousAt
  have cθ₁ : Continuous θ₁ := continuous_iff_continuousAt.2 fun l => (d₂ l).continuousAt
  have cθ₂ : Continuous θ₂ := continuous_iff_continuousAt.2 fun l => (d₃ l).continuousAt
  have main : ∀ l (c₀ c₁ c₂ c₃ : ℝ),
      |c₀| + |c₁| + |c₂| + |c₃| ≤ 7 + 18 * |l| + 12 * |l| ^ 2 + 8 * |l| ^ 3 →
      (1 + |l|) * |(c₀ * θ l + c₁ * θ₁ l + c₂ * θ₂ l + c₃ * θ₃ l) * Real.exp (-l ^ 2)| ≤
        3000 * L * Real.exp (-(S ^ 2 / 8)) * Real.exp (-(3 / 4) * l ^ 2) := by
    intro l c₀ c₁ c₂ c₃ h
    by_cases hl : |l| < S
    · obtain ⟨a, b, c, d⟩ := h0 l hl
      rw [a, b, c, d]
      simp only [mul_zero, add_zero, zero_mul, abs_zero]; positivity
    push Not at hl
    obtain ⟨a, b, c, d⟩ := hb l
    have h1 : |c₀ * θ l + c₁ * θ₁ l + c₂ * θ₂ l + c₃ * θ₃ l| ≤
        (7 + 18 * |l| + 12 * |l| ^ 2 + 8 * |l| ^ 3) * L := by
      calc _ ≤ |c₀ * θ l| + |c₁ * θ₁ l| + |c₂ * θ₂ l| + |c₃ * θ₃ l| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
        _ ≤ |c₀| * L + |c₁| * L + |c₂| * L + |c₃| * L := by
            simp only [abs_mul]
            exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _))
              (mul_le_mul_of_nonneg_left b (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left c (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left d (abs_nonneg _))
        _ = (|c₀| + |c₁| + |c₂| + |c₃|) * L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h hL
    have h2 : S ^ 2 ≤ l ^ 2 := by rw [← sq_abs l]; exact pow_le_pow_left₀ hS hl 2
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (1 + |l|) * ((7 + 18 * |l| + 12 * |l| ^ 2 + 8 * |l| ^ 3) * L * Real.exp (-l ^ 2)) := by
          gcongr
      _ = ((1 + |l|) * (7 + 18 * |l| + 12 * |l| ^ 2 + 8 * |l| ^ 3)) * (L * Real.exp (-l ^ 2)) := by
          ring
      _ ≤ (3000 * Real.exp (|l| ^ 2 / 8)) * (L * Real.exp (-l ^ 2)) := by
          have := weight_poly_le |l|
          gcongr
      _ = 3000 * L * Real.exp (|l| ^ 2 / 8 + -l ^ 2) := by rw [Real.exp_add]; ring
      _ ≤ 3000 * L * Real.exp (-(S ^ 2 / 8) + -(3 / 4) * l ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          rw [sq_abs]; linarith
      _ = _ := by rw [Real.exp_add]; ring
  have p1 : ∀ l : ℝ, 0 ≤ |l| := abs_nonneg
  have a2 : ∀ l : ℝ, |2 * l| = 2 * |l| := fun l => by rw [abs_mul, abs_two]
  have a4 : ∀ l : ℝ, |4 * l| = 4 * |l| := fun l => by rw [abs_mul]; norm_num
  have a6 : ∀ l : ℝ, |6 * l| = 6 * |l| := fun l => by rw [abs_mul]; norm_num
  have q1 : ∀ l : ℝ, |4 * l ^ 2 - 2| ≤ 4 * |l| ^ 2 + 2 := fun l => by
    rw [sq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg l]
  have q2 : ∀ l : ℝ, |12 * l ^ 2 - 6| ≤ 12 * |l| ^ 2 + 6 := fun l => by
    rw [sq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg l]
  have q3 : ∀ l : ℝ, |12 * l - 8 * l ^ 3| ≤ 12 * |l| + 8 * |l| ^ 3 := fun l => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]; norm_num
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, by fun_prop, fun l => ?_, fun l => ?_,
    fun l => ?_, fun l => ?_⟩
  · exact ((d₁ l).mul (he l)).congr_deriv (by ring)
  · have h : HasDerivAt (fun l => θ₁ l - 2 * l * θ l) (θ₂ l - (2 * 1 * θ l + 2 * l * θ₁ l)) l :=
      (d₂ l).sub (((hid l).const_mul 2).mul (d₁ l))
    exact (h.mul (he l)).congr_deriv (by ring)
  · have h : HasDerivAt (fun l => θ₂ l - 4 * l * θ₁ l + (4 * l ^ 2 - 2) * θ l)
        (θ₃ l - (4 * 1 * θ₁ l + 4 * l * θ₂ l) +
          ((4 * (2 * l)) * θ l + (4 * l ^ 2 - 2) * θ₁ l)) l := by
      have hq : HasDerivAt (fun l : ℝ => 4 * l ^ 2 - 2) (4 * (2 * l)) l := by
        simpa using ((hasDerivAt_pow 2 l).const_mul 4).sub_const 2
      exact ((d₃ l).sub (((hid l).const_mul 4).mul (d₂ l))).add (hq.mul (d₁ l))
    exact (h.mul (he l)).congr_deriv (by ring)
  · have := main l 1 0 0 0 (by simp; have := p1 l; nlinarith [pow_nonneg this 2, pow_nonneg this 3])
    simpa only [one_mul, zero_mul, add_zero] using this
  · have := main l (-(2 * l)) 1 0 0 (by
      rw [abs_neg, a2]; simp; have := p1 l; nlinarith [pow_nonneg this 2, pow_nonneg this 3])
    refine le_trans (le_of_eq ?_) this
    congr 3; ring
  · have := main l (4 * l ^ 2 - 2) (-(4 * l)) 1 0 (by
      rw [abs_neg, a4]; simp only [abs_one, abs_zero]; have := p1 l; have := q1 l
      nlinarith [pow_nonneg (p1 l) 2, pow_nonneg (p1 l) 3])
    refine le_trans (le_of_eq ?_) this
    congr 3; ring
  · have := main l (12 * l - 8 * l ^ 3) (12 * l ^ 2 - 6) (-(6 * l)) 1 (by
      rw [abs_neg, a6]; simp only [abs_one]; have := q2 l; have := q3 l
      linarith)
    refine le_trans (le_of_eq ?_) this
    congr 3; ring

/-- One constant serves the complements of the dilates of a fixed even bump, to third order. -/
theorem exists_even_cutoff : ∃ L : ℝ, 0 ≤ L ∧ ∀ S : ℝ, 1 ≤ S → ∃ ψ θ₁ θ₂ θ₃ : ℝ → ℝ,
    Continuous ψ ∧ (∀ l, ψ (-l) = ψ l) ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
    (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
    GaussProfile (3000 * L * Real.exp (-(S ^ 2 / 8)))
      (fun l => (1 - ψ l) * Real.exp (-l ^ 2)) θ₁ θ₂ θ₃ := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  have hB1 : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hB2 : ContDiff ℝ ∞ (deriv (deriv B)) := (contDiff_infty_iff_deriv.1 hB1).2
  have hB3 : ContDiff ℝ ∞ (deriv (deriv (deriv B))) := (contDiff_infty_iff_deriv.1 hB2).2
  obtain ⟨M₁, h1⟩ := B.hasCompactSupport.deriv.exists_bound_of_continuous hB1.continuous
  obtain ⟨M₂, h2⟩ := B.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hB2.continuous
  obtain ⟨M₃, h3⟩ :=
    B.hasCompactSupport.deriv.deriv.deriv.exists_bound_of_continuous hB3.continuous
  set L := max 1 (max M₁ (max M₂ M₃)) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have l1 : M₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have l2 : M₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have l3 : M₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨L, by linarith, fun S hS => ⟨fun l => B (S⁻¹ * l), ?_⟩⟩
  have hS0 : 0 < S := by linarith
  have hi0 : 0 ≤ S⁻¹ := by positivity
  have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
  have hl : ∀ l : ℝ, HasDerivAt (fun l : ℝ => S⁻¹ * l) S⁻¹ l := fun l => by
    simpa using (hasDerivAt_id l).const_mul S⁻¹
  have dB : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ l,
      HasDerivAt (fun l => F (S⁻¹ * l)) (S⁻¹ * deriv F (S⁻¹ * l)) l := fun hF l => by
    have h := ((hF.differentiable (by simp)) (S⁻¹ * l)).hasDerivAt.comp l (hl l)
    exact h.congr_deriv (by ring)
  have habs : ∀ l, |S⁻¹ * l| = S⁻¹ * |l| := fun l => by rw [abs_mul, abs_of_nonneg hi0]
  have hone : ∀ l, |l| ≤ S → B (S⁻¹ * l) = 1 := fun l hl => by
    refine B.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, habs]
    change S⁻¹ * |l| ≤ 1
    rw [inv_mul_le_iff₀ hS0]; linarith
  have shr : ∀ x : ℝ, |S⁻¹ * x| ≤ |x| := fun x => by
    rw [habs]; exact mul_le_of_le_one_left (abs_nonneg _) hi1
  have hev : ∀ l, |l| < S → (fun l => B (S⁻¹ * l)) =ᶠ[𝓝 l] fun _ => 1 := fun l hl => by
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl] with x hx
    exact hone x (le_of_lt hx)
  have D1 := dB hB
  have D2 : ∀ l, HasDerivAt (fun l => S⁻¹ * deriv B (S⁻¹ * l))
      (S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l))) l := fun l => (dB hB1 l).const_mul _
  have D3 : ∀ l, HasDerivAt (fun l => S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l)))
      (S⁻¹ * (S⁻¹ * (S⁻¹ * deriv (deriv (deriv B)) (S⁻¹ * l)))) l :=
    fun l => ((dB hB2 l).const_mul _).const_mul _
  have z1 : ∀ l, |l| < S → S⁻¹ * deriv B (S⁻¹ * l) = 0 := fun l hl => by
    rw [← (D1 l).deriv, (hev l hl).deriv_eq, deriv_const]
  have z2 : ∀ l, |l| < S → S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l)) = 0 := fun l hl => by
    have h : (fun l => S⁻¹ * deriv B (S⁻¹ * l)) =ᶠ[𝓝 l] fun _ => 0 := by
      filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl] with x hx
      exact z1 x hx
    rw [← (D2 l).deriv, h.deriv_eq, deriv_const]
  have z3 : ∀ l, |l| < S → S⁻¹ * (S⁻¹ * (S⁻¹ * deriv (deriv (deriv B)) (S⁻¹ * l))) = 0 :=
    fun l hl => by
      have h : (fun l => S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l))) =ᶠ[𝓝 l] fun _ => 0 := by
        filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl] with x hx
        exact z2 x hx
      rw [← (D3 l).deriv, h.deriv_eq, deriv_const]
  have key := gaussProfile_mul (θ := fun l => 1 - B (S⁻¹ * l))
    (θ₁ := fun l => -(S⁻¹ * deriv B (S⁻¹ * l)))
    (θ₂ := fun l => -(S⁻¹ * (S⁻¹ * deriv (deriv B) (S⁻¹ * l))))
    (θ₃ := fun l => -(S⁻¹ * (S⁻¹ * (S⁻¹ * deriv (deriv (deriv B)) (S⁻¹ * l)))))
    hS0.le (by linarith : 0 ≤ L) (fun l => (D1 l).const_sub 1) (fun l => (D2 l).neg)
    (fun l => (D3 l).neg) (by have := hB3.continuous; fun_prop)
    (fun l => ⟨?_, ?_, ?_, ?_⟩)
    (fun l hl => ⟨by simp only [hone l hl.le, sub_self], by simp only [z1 l hl, neg_zero],
      by simp only [z2 l hl, neg_zero], by simp only [z3 l hl, neg_zero]⟩)
  · refine ⟨_, _, _, (hB.continuous.comp (by fun_prop)), fun l => ?_,
      fun l => ⟨B.nonneg, B.le_one⟩, fun l hl => ?_, key⟩
    · simp only [mul_neg]; exact B.neg _
    · refine B.zero_of_le_dist ?_
      rw [dist_zero_right, Real.norm_eq_abs, habs]
      change 2 ≤ S⁻¹ * |l|
      rw [le_inv_mul_iff₀ hS0]; linarith
  · rw [abs_of_nonneg (sub_nonneg.2 B.le_one)]
    have := B.nonneg (x := S⁻¹ * l)
    linarith
  · rw [abs_neg]; exact (shr _).trans ((h1 _).trans l1)
  · rw [abs_neg]; exact (shr _).trans ((shr _).trans ((h2 _).trans l2))
  · rw [abs_neg]; exact (shr _).trans ((shr _).trans ((shr _).trans ((h3 _).trans l3)))

/-- The Gaussian itself is a profile. -/
theorem gaussProfile_exp : ∃ θ₁ θ₂ θ₃ : ℝ → ℝ,
    GaussProfile 3000 (fun l => Real.exp (-l ^ 2)) θ₁ θ₂ θ₃ := by
  have h := gaussProfile_mul (θ := fun _ => 1) (θ₁ := fun _ => 0) (θ₂ := fun _ => 0)
    (θ₃ := fun _ => 0) (L := 1) (S := 0) le_rfl zero_le_one (fun l => hasDerivAt_const l 1)
    (fun l => hasDerivAt_const l 0) (fun l => hasDerivAt_const l 0) continuous_const
    (fun l => by simp) (fun l hl => absurd hl (not_lt.2 (abs_nonneg l)))
  simp only [one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Real.exp_zero] at h
  exact ⟨_, _, _, h⟩

/-! ## The Gaussian part of the symbol -/

theorem profM_gauss (τ ρ : ℝ) :
    profM (fun l => Real.exp (-l ^ 2)) τ ρ =
      ((√π * Real.exp (-((1 + τ ^ 2) / 4 * ρ ^ 2)) : ℝ) : ℂ) := by
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (by simp) (-(1 + τ * Complex.I) * ρ)
    (-(1 + τ * Complex.I) * ρ ^ 2 / 2)
  have e : profM (fun l => Real.exp (-l ^ 2)) τ ρ = ∫ x : ℝ, Complex.exp ((-1 : ℂ) * x ^ 2 +
      -(1 + τ * Complex.I) * ρ * x + -(1 + τ * Complex.I) * ρ ^ 2 / 2) := by
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e, h, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 1
  · rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
  · congr 1
    push_cast
    have := Complex.I_sq
    linear_combination ((τ : ℂ) ^ 2 * ρ ^ 2 / 4) * this

/-- `√π e^{-a|v|²} / |v|` as a superposition of Gaussians. -/
theorem gauss_mixture (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Real.exp (-((s + a) * r ^ 2)) =
      √π * Real.exp (-(a * r ^ 2)) / r := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := r ^ 2) (by norm_num)
    (by positivity)
  have e : ∀ s : ℝ, s ^ (-(1 / 2) : ℝ) * Real.exp (-((s + a) * r ^ 2)) =
      Real.exp (-(a * r ^ 2)) * (s ^ (1 / 2 - 1 : ℝ) * Real.exp (-(r ^ 2 * s))) := fun s => by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, one_div,
    ← inv_pow, Real.sqrt_sq (by positivity)]
  field_simp

theorem gauss_fourier {b : ℝ} (hb : 0 < b) (ξ : E3) :
    ∫ v : E3, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (Real.exp (-(b * ‖v‖ ^ 2)) : ℂ) =
      (((π / b) ^ (3 / 2 : ℝ) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / b)) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E3) (b := (b : ℂ))
    (by simpa using hb) (2 * π * Complex.I) ξ
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  calc _ = ∫ v : E3, Complex.exp (-b * ‖v‖ ^ 2 + 2 * π * Complex.I * inner ℝ ξ v) := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only
        rw [Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
        congr 1; push_cast; ring
    _ = _ := h
    _ = _ := by
        rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
        congr 2
        · push_cast; rfl
        · simp
        · push_cast
          field_simp
          rw [Complex.I_sq]; ring

/-- The `s`-integrand of the Gaussian symbol. -/
def mixSym (a : ℝ) (ξ : E3) (s : ℝ) : ℝ :=
  s ^ (-(1 / 2) : ℝ) * ((π / (s + a)) ^ (3 / 2 : ℝ) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / (s + a))))

theorem gauss_symbol {a : ℝ} (ha : 0 < a)
    (hk : Integrable fun v : E3 => √π * Real.exp (-(a * ‖v‖ ^ 2)) / ‖v‖) (ξ : E3) :
    IntegrableOn (mixSym a ξ) (Ioi 0) ∧
      ∫ v : E3, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) *
        ((√π * Real.exp (-(a * ‖v‖ ^ 2)) / ‖v‖ : ℝ) : ℂ) =
          ((∫ s in Ioi (0 : ℝ), mixSym a ξ s : ℝ) : ℂ) := by
  set μ := (volume : Measure ℝ).restrict (Ioi 0) with hμ
  set G : E3 × ℝ → ℝ := fun q => q.2 ^ (-(1 / 2) : ℝ) * Real.exp (-((q.2 + a) * ‖q.1‖ ^ 2)) with hG
  have hGm : Measurable G := by
    have h1 : Measurable fun q : E3 × ℝ => q.2 ^ (-(1 / 2) : ℝ) := measurable_snd.pow_const _
    refine h1.mul ?_
    exact Real.measurable_exp.comp (by fun_prop)
  have hne : ∀ᵐ v : E3, v ≠ 0 := by simp [ae_iff]
  have hGi : Integrable G (volume.prod μ) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hne] with v hv
      have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
      by_contra hcon
      have h0 := gauss_mixture a hr
      rw [integral_undef hcon] at h0
      have : 0 < √π * Real.exp (-(a * ‖v‖ ^ 2)) / ‖v‖ := by positivity
      linarith
    · refine hk.congr ?_
      filter_upwards [hne] with v hv
      rw [← gauss_mixture a (norm_pos_iff.2 hv)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs : 0 < s := hs
      simp only [hG]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set P : E3 × ℝ → ℂ := fun q => Complex.exp (2 * π * Complex.I * inner ℝ q.1 ξ) * (G q : ℂ)
    with hP
  have hPi : Integrable P (volume.prod μ) := by
    refine hGi.ofReal.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
    rw [show (2 * π * Complex.I * inner ℝ q.1 ξ : ℂ) = (2 * π * inner ℝ q.1 ξ : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hin : ∀ s ∈ Ioi (0 : ℝ), ∫ v : E3, P (v, s) = (mixSym a ξ s : ℂ) := by
    intro s hs
    have hs : 0 < s := hs
    have h := gauss_fourier (b := s + a) (by positivity) ξ
    simp only [hP, hG, mixSym]
    rw [Complex.ofReal_mul (s ^ _), ← h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    push_cast; ring
  have hsw : ∫ v : E3, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) *
        ((√π * Real.exp (-(a * ‖v‖ ^ 2)) / ‖v‖ : ℝ) : ℂ) = ∫ v : E3, ∫ s, P (v, s) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hne] with v hv
    simp only [hP]
    rw [integral_const_mul, integral_complex_ofReal, ← gauss_mixture a (norm_pos_iff.2 hv)]
  have hmi : IntegrableOn (fun s => (mixSym a ξ s : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun hPi.integral_prod_right hin measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · have := hmi.re
    simpa using this
  · rw [hsw, integral_integral_swap hPi, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi hin

theorem mixSym_lower {a A s : ℝ} (ha : 0 < a) {ξ : E3} (hA : A = a + ‖ξ‖ ^ 2)
    (h1 : A < s) (h2 : s ≤ 2 * A) : Real.exp (-π ^ 2) / 2 * (1 / A) ^ 2 ≤ mixSym a ξ s := by
  have hx := sq_nonneg ‖ξ‖
  have hA0 : 0 < A := by linarith
  have hs : 0 < s := by linarith
  have e1 : √(1 / A) / 2 ≤ s ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt (by positivity), ← one_div, div_div]
    exact one_div_le_one_div_of_le hs (by linarith)
  have e2 : 1 / A * √(1 / A) ≤ (π / (s + a)) ^ (3 / 2 : ℝ) := by
    have h : 1 / A ≤ π / (s + a) := by
      rw [div_le_div_iff₀ hA0 (by positivity)]
      nlinarith [Real.pi_gt_three]
    calc 1 / A * √(1 / A) = (1 / A) ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
            Real.rpow_one, Real.sqrt_eq_rpow]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have e3 : Real.exp (-π ^ 2) ≤ Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / (s + a))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hq : √(1 / A) * √(1 / A) = 1 / A := Real.mul_self_sqrt (by positivity)
  calc _ = √(1 / A) / 2 * (1 / A * √(1 / A) * Real.exp (-π ^ 2)) := by
        linear_combination (-(Real.exp (-π ^ 2) / 2 * (1 / A))) * hq
    _ ≤ _ := by unfold mixSym; gcongr

theorem mixSym_integral_lower {a : ℝ} (ha : 0 < a) (ξ : E3)
    (hi : IntegrableOn (mixSym a ξ) (Ioi 0)) :
    Real.exp (-π ^ 2) / 2 / (a + ‖ξ‖ ^ 2) ≤ ∫ s in Ioi (0 : ℝ), mixSym a ξ s := by
  set A := a + ‖ξ‖ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hsub : Ioc A (2 * A) ⊆ Ioi 0 := fun s hs => hA0.trans hs.1
  calc Real.exp (-π ^ 2) / 2 / A
      = ∫ _s in Ioc A (2 * A), Real.exp (-π ^ 2) / 2 * (1 / A) ^ 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        field_simp; ring
    _ ≤ ∫ s in Ioc A (2 * A), mixSym a ξ s :=
        setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Ioc
          fun s hs => mixSym_lower ha hA hs.1 hs.2
    _ ≤ _ := by
        refine setIntegral_mono_set hi ?_ (Eventually.of_forall hsub)
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
        have hs : 0 < s := hs
        simp only [Pi.zero_apply, mixSym]; positivity

/-! ## The lower bound for the symbol with a compact cut-off -/

/-- The convolution kernel at frequency `τ`: `Re M_τ(|v|) / |v|`. -/
def capKer (ψ : ℝ → ℝ) (τ : ℝ) (v : E3) : ℝ :=
  (profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ‖v‖).re / ‖v‖

theorem radK_re (g : ℝ → ℝ) (τ : ℝ) (v : E3) :
    (radK (profM g τ) v).re = (profM g τ ‖v‖).re / ‖v‖ := by
  rw [radK, Complex.div_ofReal_re]

theorem profM_sub {ε ε' : ℝ} {g g' : ℝ → ℝ} (hc : Continuous g) (hc' : Continuous g')
    (b : ∀ l, |g l| ≤ ε * Real.exp (-(3 / 4) * l ^ 2))
    (b' : ∀ l, |g' l| ≤ ε' * Real.exp (-(3 / 4) * l ^ 2)) (τ ρ : ℝ) :
    profM (fun l => g l - g' l) τ ρ = profM g τ ρ - profM g' τ ρ := by
  rw [profM, profM, profM, ← integral_sub (integrable_profile hc b τ ρ)
    (integrable_profile hc' b' τ ρ)]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only
  push_cast; ring

theorem integrable_char_mul {K : E3 → ℂ} (hK : Integrable K) (ξ : E3) :
    Integrable fun v => Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * K v := by
  refine hK.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [show (2 * π * Complex.I * inner ℝ v ξ : ℂ) = (2 * π * inner ℝ v ξ : ℝ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem integrable_re {K : E3 → ℂ} (hK : Integrable K) : Integrable fun v => (K v).re := hK.re

theorem fourier_real_sub {f g : E3 → ℝ} (hf : Integrable f) (hg : Integrable g) (ξ : E3) :
    ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * ((f v - g v : ℝ) : ℂ) =
      (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (f v : ℂ)) -
        ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (g v : ℂ) := by
  have hf' : Integrable fun v => (f v : ℂ) := hf.ofReal
  have hg' : Integrable fun v => (g v : ℂ) := hg.ofReal
  rw [← integral_sub (integrable_char_mul hf' ξ) (integrable_char_mul hg' ξ)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  push_cast; ring

theorem conj_char_mul (K : E3 → ℂ) (ξ v : E3) :
    conj (Complex.exp (2 * π * Complex.I * inner ℝ v (-ξ)) * K v) =
      Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * conj (K v) := by
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  rw [inner_neg_right]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, map_neg]
  ring

theorem norm_fourier_re_le {K : E3 → ℂ} (hK : Integrable K) {ξ : E3} {B : ℝ}
    (h1 : ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * K v‖ ≤ B)
    (h2 : ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v (-ξ)) * K v‖ ≤ B) :
    ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * ((K v).re : ℂ)‖ ≤ B := by
  have hc : Integrable fun v => conj (Complex.exp (2 * π * Complex.I * inner ℝ v (-ξ)) * K v) :=
    (RCLike.conjLIE (K := ℂ)).integrable_comp_iff.2 (integrable_char_mul hK (-ξ))
  have e : ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * ((K v).re : ℂ) =
      ((∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * K v) +
        conj (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v (-ξ)) * K v)) / 2 := by
    rw [← integral_conj, ← integral_add (integrable_char_mul hK ξ) hc, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [conj_char_mul, Complex.re_eq_add_conj]; ring
  rw [e, norm_div, Complex.norm_ofNat]
  have h3 := norm_add_le (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * K v)
    (conj (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v (-ξ)) * K v))
  rw [Complex.norm_conj] at h3
  linarith

/-- The symbol of the real part of a profile kernel obeys the same bound. -/
theorem GaussProfile.norm_symbol_re_le {ε : ℝ} {g g₁ g₂ g₃ : ℝ → ℝ}
    (H : GaussProfile ε g g₁ g₂ g₃) (τ : ℝ) (ξ : E3) :
    ‖∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * ((radK (profM g τ) v).re : ℂ)‖ ≤
      40 * decayC * ε / (1 + τ ^ 2 + ‖ξ‖ ^ 2) := by
  have h2 := H.norm_symbol_le τ (-ξ)
  rw [norm_neg] at h2
  exact norm_fourier_re_le (H.integrable_radK τ).1 (H.norm_symbol_le τ ξ) h2

/-- **Symbol bound.** For a suitable even compact cut-off `ψ`, every kernel `capKer ψ τ` has a
Fourier transform bounded below by `c / (1 + τ² + |ξ|²)`. -/
theorem exists_cutoff_symbol : ∃ (S c ε : ℝ) (ψ g₁ g₂ g₃ : ℝ → ℝ), 1 ≤ S ∧ 0 < c ∧
    Continuous ψ ∧ (∀ l, ψ (-l) = ψ l) ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
    (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
    GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃ ∧
    ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤
      (∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (capKer ψ τ v : ℂ)).re := by
  obtain ⟨L, hL, hcut⟩ := exists_even_cutoff
  obtain ⟨a₁, a₂, a₃, hG⟩ := gaussProfile_exp
  set c₀ := Real.exp (-π ^ 2) / 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hlim : Tendsto (fun S : ℝ => 40 * decayC * (3000 * L * Real.exp (-(S ^ 2 / 8)))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ => S ^ 2 / 8) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (3000 * L)).const_mul (40 * decayC)
  obtain ⟨S, hS1, hS2⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim.eventually (ge_mem_nhds (half_pos hc₀0)))).exists
  obtain ⟨ψ, t₁, t₂, t₃, hψc, hψe, hψb, hψ0, hT⟩ := hcut S hS1
  have hψG : GaussProfile (3000 + 3000 * L * Real.exp (-(S ^ 2 / 8)))
      (fun l => ψ l * Real.exp (-l ^ 2)) (fun l => a₁ l - t₁ l) (fun l => a₂ l - t₂ l)
      (fun l => a₃ l - t₃ l) := by
    have hsub : ∀ {u v l p q : ℝ}, (1 + |l|) * |u| ≤ p → (1 + |l|) * |v| ≤ q →
        (1 + |l|) * |u - v| ≤ p + q := by
      intro u v l p q h1 h2
      have h3 := abs_sub u v
      have : 0 ≤ 1 + |l| := by positivity
      nlinarith
    have e : (fun l => ψ l * Real.exp (-l ^ 2)) =
        fun l => Real.exp (-l ^ 2) - (1 - ψ l) * Real.exp (-l ^ 2) := by funext l; ring
    rw [e]
    exact ⟨fun l => (hG.d₁ l).sub (hT.d₁ l), fun l => (hG.d₂ l).sub (hT.d₂ l),
      fun l => (hG.d₃ l).sub (hT.d₃ l), hG.cont.sub hT.cont,
      fun l => (hsub (hG.b₀ l) (hT.b₀ l)).trans_eq (by ring),
      fun l => (hsub (hG.b₁ l) (hT.b₁ l)).trans_eq (by ring),
      fun l => (hsub (hG.b₂ l) (hT.b₂ l)).trans_eq (by ring),
      fun l => (hsub (hG.b₃ l) (hT.b₃ l)).trans_eq (by ring)⟩
  refine ⟨S, c₀ / 2, _, ψ, _, _, _, hS1, half_pos hc₀0, hψc, hψe, hψb, hψ0, hψG, fun τ ξ => ?_⟩
  have ha : 0 < (1 + τ ^ 2) / 4 := by positivity
  have hGi := (hG.integrable_radK τ).1
  have hTi := (hT.integrable_radK τ).1
  have hker : ∀ v, capKer ψ τ v = √π * Real.exp (-((1 + τ ^ 2) / 4 * ‖v‖ ^ 2)) / ‖v‖ -
      (radK (profM (fun l => (1 - ψ l) * Real.exp (-l ^ 2)) τ) v).re := by
    intro v
    have e : (fun l => ψ l * Real.exp (-l ^ 2)) =
        fun l => Real.exp (-l ^ 2) - (1 - ψ l) * Real.exp (-l ^ 2) := by funext l; ring
    rw [capKer, radK_re, e, profM_sub hG.cont₀ hT.cont₀ (fun l => le_of_weighted (hG.b₀ l))
      (fun l => le_of_weighted (hT.b₀ l)), profM_gauss, Complex.sub_re, Complex.ofReal_re, sub_div]
  have hKi : Integrable fun v : E3 =>
      √π * Real.exp (-((1 + τ ^ 2) / 4 * ‖v‖ ^ 2)) / ‖v‖ := by
    refine (integrable_re hGi).congr (Eventually.of_forall fun v => ?_)
    simp only
    rw [radK_re, profM_gauss, Complex.ofReal_re]
  obtain ⟨hmi, hms⟩ := gauss_symbol ha hKi ξ
  have hlow := mixSym_integral_lower ha ξ hmi
  have htail := hT.norm_symbol_re_le τ ξ
  have hsplit : ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (capKer ψ τ v : ℂ) =
      ((∫ s in Ioi (0 : ℝ), mixSym ((1 + τ ^ 2) / 4) ξ s : ℝ) : ℂ) -
      ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) *
        ((radK (profM (fun l => (1 - ψ l) * Real.exp (-l ^ 2)) τ) v).re : ℂ) := by
    rw [← hms, ← fourier_real_sub hKi (integrable_re hTi)]
    simp only [hker]
  rw [hsplit, Complex.sub_re, Complex.ofReal_re]
  have hD : 0 < 1 + τ ^ 2 + ‖ξ‖ ^ 2 := by positivity
  have t1 : c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ c₀ / ((1 + τ ^ 2) / 4 + ‖ξ‖ ^ 2) :=
    div_le_div_of_nonneg_left hc₀0.le (by positivity) (by nlinarith [sq_nonneg τ])
  have t2 := (Complex.re_le_norm _).trans (htail.trans
    (div_le_div_of_nonneg_right hS2 hD.le))
  have t3 : c₀ / 2 / (1 + τ ^ 2 + ‖ξ‖ ^ 2) + c₀ / 2 / (1 + τ ^ 2 + ‖ξ‖ ^ 2) =
      c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) := by rw [← add_div, add_halves]
  linarith

end MathlibExt.Analysis.Scattering.FlatCapSymbol3D
