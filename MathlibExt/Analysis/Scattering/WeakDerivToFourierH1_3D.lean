/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D

/-!
# Weak derivative bounds give the Fourier-side `H¹_w` bound on `L²(ℝ³)` (BR-11b-4, first piece)

#1544 (`HalfSobolevDomainWiring3D`) absorbs a symmetric `R` in the `H^{-1/2}_w` form once
`∫ w² |𝓕(R u)|² ≤ (ε ‖u‖)²` (`trunc_bound_of_weighted`). The remainder bounds of #1539 and #1542
are instead weak: they bound `∫ conj(∂_v ψ) · R u` against Schwartz test functions `ψ`. This file
turns such weak bounds into the Fourier-side bound, for any `g ∈ L²(ℝ³)`.

* `fourier_side_of_weak`: `|⟨∂_v ψ, g⟩| ≤ C ‖ψ‖` for all Schwartz `ψ` reads, on the Fourier side,
  `|⟨⟨·, v⟩ χ, 𝓕 g⟩| ≤ C / (2π) ‖χ‖` for all Schwartz `χ` (`SchwartzMap.fourier_lineDerivOp_eq`);
* `norm_inner_mulOp_le`, `integral_cutoff_le`: after a smooth compactly supported cut-off `ρ` the
  functional extends from Schwartz functions to all of `L²` (`SchwartzMap.denseRange_toLpCLM`), and
  testing on `⟨·, v⟩ ρ 𝓕 g` gives `∫ (⟨ξ, v⟩ ρ)² |𝓕 g|² ≤ (C / 2π)²`;
* `integral_inner_sq_le`: with the bumps `bumpN N` (`= 1` on the ball of radius `N + 1`) and
  monotone convergence, `⟨ξ, v⟩ 𝓕 g ∈ L²` and `∫ ⟨ξ, v⟩² |𝓕 g|² ≤ (C / 2π)²`;
* `wSq_le_of_weak`: over the three coordinate directions, with the frozen models' weight
  `w = √(λ + π²|ξ|²)`, `∫ w² |𝓕 g|² ≤ λ ‖g‖² + (C₀² + C₁² + C₂²) / 4`;
* `weak_extend`: a weak bound proved for Schwartz `u` extends to all `u ∈ L²` when `R` is bounded;
* `trunc_bound_of_weak`, `norm_inner_le_halfSobolev_of_weak` (headline): a symmetric `R` on `L²`
  with `‖R u‖ ≤ C₀ ‖u‖` and weak coordinate derivatives of `R u` bounded by `C₁ ‖u‖` for Schwartz
  `u` (the form in which #1542 states its bound) satisfies
  `|⟨R f, f⟩| ≤ √(λ C₀² + 3 C₁² / 4) ∫ |𝓕 f|² / √(λ + π²|ξ|²)` for Schwartz `f`;
* `weak_bound_fmul`: a Fourier multiplier `𝓕⁻¹ m 𝓕` with `|⟨ξ, v⟩ m(ξ)| ≤ B` meets the weak
  hypothesis with constant `2π B`, so the hypotheses are satisfiable (the twin instantiates the
  headline with `m = 1 / w`).

## Scope

First piece of BR-11b-4 only (the open check prices the whole at about 5.75 to 9.5 sessions).
NOT done: extending #1542's `factOp` (symmetrised) to a bounded symmetric `R` on `L²(ℝ³)`, after
which its weak bound plugs into the headline as stated; the same for #1539's kernel operator,
which is tested only on functions supported in a ball (a symmetric `R` defined on all of `L²` is
bounded by Hellinger-Toeplitz; `hR0` records the constant); the pairing of `H^{-1/2}_w` with
`H¹` (built separately, BR-11g); the wiring into #1541's `LensCapCoercivity`. Even with all of
these the statement stays conditional: the curved-minus-frozen identification (B-4 / BR-9b-2b),
the comparison of the front-face models with the cap in scattering variables (#1538, #1541) and
the secant- versus launch-slope step (#1545) are missing. Mathematics classical (Plancherel,
duality, density of Schwartz functions); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-- The Fourier transform on `L²(ℝ³)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

variable {m : E3 → ℝ} {M : ℝ}

theorem norm_mulOp_le (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖mulOp hm hb f‖ ≤ M * ‖f‖ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_mulOp_sq, mul_pow, norm_sq_L2 f, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((integrable_norm_sq_L2 _).const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
  have : m ξ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ) 2
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem continuous_mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) :
    Continuous (mulOp hm hb) :=
  AddMonoidHomClass.continuous_of_bound _ M (norm_mulOp_le hm hb)

/-- A Schwartz multiplication on the `L²` side is `mulOp`. -/
theorem toLp_smulLeft_eq {g : E3 → ℝ} (hg : g.HasTemperateGrowth) (hm : Measurable g)
    (hb : ∀ ξ, |g ξ| ≤ M) (χ : 𝓢(E3, ℂ)) :
    (smulLeftCLM ℂ g χ).toLp 2 = mulOp hm hb (χ.toLp 2) := by
  refine Lp.ext ?_
  filter_upwards [(smulLeftCLM ℂ g χ).coeFn_toLp 2 volume, mulOp_ae hm hb (χ.toLp 2),
    χ.coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply hg]
  simp [Complex.real_smul]


theorem norm_inner_self_L2 (f : L2) : ‖⟪f, f⟫‖ = ‖f‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast; simp

variable {ρ : E3 → ℝ} {v : E3} {B C : ℝ}

/-- The Fourier-side hypothesis, extended from Schwartz functions to all of `L²` after a bounded
cut-off `ρ`. -/
theorem norm_inner_mulOp_le (G : L2) (hρt : ρ.HasTemperateGrowth) (hρm : Measurable ρ)
    (hρ1 : ∀ ξ, |ρ ξ| ≤ 1) (hℓm : Measurable fun ξ => inner ℝ ξ v * ρ ξ)
    (hℓb : ∀ ξ, |inner ℝ ξ v * ρ ξ| ≤ B)
    (hA : ∀ χ : 𝓢(E3, ℂ),
      ‖⟪(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) χ).toLp 2, G⟫‖ ≤ C * ‖χ.toLp 2‖) (k : L2) :
    ‖⟪mulOp hℓm hℓb k, G⟫‖ ≤ C * ‖mulOp hρm hρ1 k‖ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := E3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on k (isClosed_le ?_ ?_) fun χ => ?_
  · exact continuous_norm.comp ((continuous_mulOp hℓm hℓb).inner continuous_const)
  · exact continuous_const.mul (continuous_norm.comp (continuous_mulOp hρm hρ1))
  · rw [SchwartzMap.toLpCLM_apply]
    have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
      Function.hasTemperateGrowth_inner_left v
    have e1 : (smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) (smulLeftCLM ℂ ρ χ)).toLp 2 =
        mulOp hℓm hℓb (χ.toLp 2) := by
      refine Lp.ext ?_
      filter_upwards [(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) (smulLeftCLM ℂ ρ χ)).coeFn_toLp 2
        volume, mulOp_ae hℓm hℓb (χ.toLp 2), χ.coeFn_toLp 2 volume] with ξ h1 h2 h3
      rw [h1, h2, h3, smulLeftCLM_apply_apply hv, smulLeftCLM_apply_apply hρt]
      simp only [Complex.real_smul, Complex.ofReal_mul]; ring
    rw [← e1, ← toLp_smulLeft_eq hρt hρm hρ1]
    exact hA _

/-- The bound with the cut-off: `∫ (⟨ξ, v⟩ ρ)² |G|² ≤ C²`. -/
theorem integral_cutoff_le (G : L2) (hC : 0 ≤ C) (hρt : ρ.HasTemperateGrowth)
    (hρm : Measurable ρ) (hρ1 : ∀ ξ, |ρ ξ| ≤ 1) (hℓm : Measurable fun ξ => inner ℝ ξ v * ρ ξ)
    (hℓb : ∀ ξ, |inner ℝ ξ v * ρ ξ| ≤ B)
    (hA : ∀ χ : 𝓢(E3, ℂ),
      ‖⟪(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) χ).toLp 2, G⟫‖ ≤ C * ‖χ.toLp 2‖) :
    ∫ ξ, (inner ℝ ξ v * ρ ξ) ^ 2 * ‖G ξ‖ ^ 2 ≤ C ^ 2 := by
  set X := mulOp hℓm hℓb G
  have h1 := norm_inner_mulOp_le G hρt hρm hρ1 hℓm hℓb hA X
  rw [inner_mulOp, norm_inner_self_L2] at h1
  have h2 : ‖X‖ ^ 2 ≤ C * ‖X‖ := h1.trans (mul_le_mul_of_nonneg_left
    ((norm_mulOp_le hρm hρ1 X).trans_eq (one_mul _)) hC)
  have h3 : ‖X‖ ≤ C := by
    rcases (norm_nonneg X).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; exact hC
  rw [← norm_mulOp_sq hℓm hℓb G]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2


/-- The bump `ρ_N`: smooth, `= 1` on the closed ball of radius `N + 1`, `0` outside radius
`N + 2`. -/
def bumpN (N : ℕ) : ContDiffBump (0 : E3) :=
  ⟨N + 1, N + 2, by positivity, by linarith⟩

theorem bumpN_temperate (N : ℕ) : (bumpN N : E3 → ℝ).HasTemperateGrowth :=
  (bumpN N).hasCompactSupport.hasTemperateGrowth (bumpN N).contDiff

theorem abs_bumpN_le (N : ℕ) (ξ : E3) : |(bumpN N : E3 → ℝ) ξ| ≤ 1 := by
  rw [abs_of_nonneg (bumpN N).nonneg]; exact (bumpN N).le_one

theorem abs_inner_bumpN_le (N : ℕ) (v ξ : E3) :
    |inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ| ≤ ‖v‖ * (N + 2) := by
  by_cases h : ξ ∈ Metric.ball (0 : E3) (N + 2)
  · rw [abs_mul]
    have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
    have h2 : ‖ξ‖ ≤ N + 2 := by simpa using (Metric.mem_ball.1 h).le
    have := abs_bumpN_le N ξ
    calc |inner ℝ ξ v| * |(bumpN N : E3 → ℝ) ξ| ≤ (‖ξ‖ * ‖v‖) * 1 :=
          mul_le_mul h1 this (abs_nonneg _) (by positivity)
      _ ≤ ‖v‖ * (N + 2) := by nlinarith [norm_nonneg v]
  · have : (bumpN N : E3 → ℝ) ξ = 0 := by
      rw [← Function.notMem_support, (bumpN N).support_eq]; exact h
    rw [this, mul_zero, abs_zero]; positivity

theorem bumpN_eq_one {N : ℕ} {ξ : E3} (h : ‖ξ‖ ≤ N + 1) : (bumpN N : E3 → ℝ) ξ = 1 :=
  (bumpN N).one_of_mem_closedBall (by simpa [bumpN] using h)

/-- **Fourier-side bridge.** If `|⟨⟨·, v⟩ χ, G⟩| ≤ C ‖χ‖` for every Schwartz `χ`, then
`⟨ξ, v⟩ G ∈ L²` with `∫ ⟨ξ, v⟩² |G|² ≤ C²`. -/
theorem integral_inner_sq_le (G : L2) (hC : 0 ≤ C)
    (hA : ∀ χ : 𝓢(E3, ℂ),
      ‖⟪(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) χ).toLp 2, G⟫‖ ≤ C * ‖χ.toLp 2‖) :
    Integrable (fun ξ => inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2) ∧
      ∫ ξ, inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2 ≤ C ^ 2 := by
  set F : E3 → ℝ := fun ξ => inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2 with hF
  have hF0 : ∀ ξ, 0 ≤ F ξ := fun ξ => by positivity
  have hGm : Measurable fun ξ => ‖G ξ‖ ^ 2 :=
    ((Lp.stronglyMeasurable G).measurable.norm).pow_const 2
  have hFm : Measurable F := ((by fun_prop : Measurable fun ξ : E3 => inner ℝ ξ v).pow_const 2).mul
    hGm
  -- each truncated integral is bounded
  have hN : ∀ N : ℕ, ∫⁻ ξ, ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator F ξ) ≤
      ENNReal.ofReal (C ^ 2) := by
    intro N
    have hρm : Measurable (bumpN N : E3 → ℝ) := (bumpN N).continuous.measurable
    have hℓm : Measurable fun ξ => inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ := by fun_prop
    have hb := integral_cutoff_le G hC (bumpN_temperate N) hρm (abs_bumpN_le N) hℓm
      (abs_inner_bumpN_le N v) hA
    have hI : Integrable fun ξ => (inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 * ‖G ξ‖ ^ 2 := by
      refine ((integrable_norm_sq_L2 G).const_mul ((‖v‖ * (N + 2)) ^ 2)).mono'
        ((hℓm.pow_const 2).mul hGm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 ≤ (‖v‖ * (N + 2)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_bumpN_le N v ξ) 2
      exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ∫⁻ ξ, ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator F ξ)
        ≤ ∫⁻ ξ, ENNReal.ofReal ((inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 * ‖G ξ‖ ^ 2) := by
          refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
          by_cases h : ξ ∈ Metric.ball (0 : E3) (N + 1)
          · rw [Set.indicator_of_mem h, bumpN_eq_one (by simpa using (Metric.mem_ball.1 h).le),
              mul_one]
          · rw [Set.indicator_of_notMem h]; positivity
      _ = ENNReal.ofReal (∫ ξ, (inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 * ‖G ξ‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hI
            (Filter.Eventually.of_forall fun ξ => by positivity)).symm
      _ ≤ ENNReal.ofReal (C ^ 2) := ENNReal.ofReal_le_ofReal hb
  -- monotone convergence
  have hmono : Monotone fun N : ℕ => fun ξ =>
      ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator F ξ) := by
    intro N N' hNN' ξ
    have h0 : (N : ℝ) ≤ N' := by exact_mod_cast hNN'
    have h1 : (N : ℝ) + 1 ≤ N' + 1 := by linarith
    exact ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator_of_subset
      (Metric.ball_subset_ball h1) hF0 ξ)
  have hsup : ∀ ξ, ⨆ N : ℕ, ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator F ξ) =
      ENNReal.ofReal (F ξ) := by
    intro ξ
    refine le_antisymm (iSup_le fun N => ENNReal.ofReal_le_ofReal
      (Set.indicator_le_self' (fun _ _ => hF0 _) ξ)) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ‖
    refine le_iSup_of_le N (le_of_eq ?_)
    rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right]; linarith)]
  have hlin : ∫⁻ ξ, ENNReal.ofReal (F ξ) ≤ ENNReal.ofReal (C ^ 2) := by
    rw [← funext hsup, lintegral_iSup (fun N => (hFm.indicator measurableSet_ball).ennreal_ofReal)
      hmono]
    exact iSup_le hN
  have hInt : Integrable F := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0)
    hFm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin


/-- The weak derivative bound, read on the Fourier side. -/
theorem fourier_side_of_weak (g : L2)
    (hW : ∀ ψ : 𝓢(E3, ℂ), ‖⟪(∂_{v} ψ).toLp 2, g⟫‖ ≤ C * ‖ψ.toLp 2‖) (χ : 𝓢(E3, ℂ)) :
    ‖⟪(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) χ).toLp 2, (𝓕₂ g : L2)⟫‖ ≤
      C / (2 * π) * ‖χ.toLp 2‖ := by
  set ψ : 𝓢(E3, ℂ) := 𝓕⁻ χ
  have hχ : 𝓕 ψ = χ := FourierInvPair.fourier_fourierInv_eq χ
  have h := hW ψ
  have e0 : (𝓕₂ ((∂_{v} ψ).toLp 2) : L2) = (𝓕 (∂_{v} ψ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have es : ∀ (c : ℂ) (f : 𝓢(E3, ℂ)), (c • f).toLp 2 = c • f.toLp 2 := fun c f => by
    have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E3)).map_smul c f
    rwa [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at this
  rw [← (𝓕₂).inner_map_map, e0, SchwartzMap.fourier_lineDerivOp_eq,
    hχ, es, inner_smul_left, norm_mul, ← SchwartzMap.norm_fourier_toL2_eq ψ,
    hχ] at h
  have e : ‖(starRingEnd ℂ) (2 * π * Complex.I)‖ = 2 * π := by
    rw [RCLike.norm_conj, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos]; norm_num
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith


/-- The coordinate directions. -/
abbrev ej (j : Fin 3) : E3 := EuclideanSpace.single j 1

theorem sum_inner_ej_sq (ξ : E3) : ‖ξ‖ ^ 2 = ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 := by
  simp [ej, EuclideanSpace.inner_single_right, norm_sq_E3, Fin.sum_univ_three]

theorem wSq_le_aux {lam : ℝ} (hlam : 0 ≤ lam) (G : L2) {c : Fin 3 → ℝ}
    (hj : ∀ j, Integrable (fun ξ => inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2) ∧
      ∫ ξ, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 ≤ c j ^ 2) :
    WInt (halfWeight lam) G ∧ wSq (halfWeight lam) G ≤ lam * ‖G‖ ^ 2 + π ^ 2 * ∑ j, c j ^ 2 := by
  have hw2 : ∀ ξ, halfWeight lam ξ ^ 2 = lam + π ^ 2 * ‖ξ‖ ^ 2 := fun ξ =>
    Real.sq_sqrt (by positivity)
  have e : (fun ξ => halfWeight lam ξ ^ 2 * ‖G ξ‖ ^ 2) = fun ξ =>
      lam * ‖G ξ‖ ^ 2 + π ^ 2 * ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 := by
    funext ξ; rw [hw2, sum_inner_ej_sq, ← Finset.sum_mul]; ring
  have hS : Integrable fun ξ => ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => (hj j).1
  have hI : Integrable fun ξ => lam * ‖G ξ‖ ^ 2 +
      π ^ 2 * ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 :=
    ((integrable_norm_sq_L2 G).const_mul lam).add (hS.const_mul _)
  refine ⟨by unfold WInt; rw [e]; exact hI, ?_⟩
  unfold wSq
  rw [e, integral_add ((integrable_norm_sq_L2 G).const_mul lam) (hS.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (hj j).1,
    ← norm_sq_L2]
  gcongr with j
  exact (hj j).2

/-- **Weak derivatives to the weighted Fourier norm.** If `g ∈ L²` has weak derivatives along
the coordinate directions bounded by `C_j` against Schwartz test functions, then
`∫ (λ + π² |ξ|²) |𝓕 g|² ≤ λ ‖g‖² + (C₀² + C₁² + C₂²) / 4`. -/
theorem wSq_le_of_weak {lam : ℝ} (hlam : 0 ≤ lam) (g : L2) {C : Fin 3 → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hW : ∀ j (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{ej j} ψ).toLp 2, g⟫‖ ≤ C j * ‖ψ.toLp 2‖) :
    WInt (halfWeight lam) (𝓕₂ g) ∧
      wSq (halfWeight lam) (𝓕₂ g) ≤ lam * ‖g‖ ^ 2 + (∑ j, C j ^ 2) / 4 := by
  have h := wSq_le_aux hlam (𝓕₂ g) (c := fun j => C j / (2 * π)) fun j =>
    integral_inner_sq_le (v := ej j) (𝓕₂ g) (div_nonneg (hC j) (by positivity))
      (fourier_side_of_weak g (hW j))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [LinearIsometryEquiv.norm_map, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := pi_pos.ne'
  field_simp; ring


/-- A weak bound proved for Schwartz inputs `u` (as #1542 states its bound) extends to all
`u ∈ L²` once `R` is bounded: for fixed `ψ` both sides are continuous in `u`. -/
theorem weak_extend (R : L2 →ₗ[ℂ] L2) {C₀ C₁ : ℝ} (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖) {v : E3}
    (hS : ∀ u ψ : 𝓢(E3, ℂ),
      ‖⟪(∂_{v} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, R u⟫‖ ≤ C₁ * ‖u‖ * ‖ψ.toLp 2‖ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := E3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hRc : Continuous R := AddMonoidHomClass.continuous_of_bound R C₀ hR0
  refine hd.induction_on u (isClosed_le ?_ ?_) fun χ => ?_
  · exact continuous_norm.comp (continuous_const.inner hRc)
  · exact (continuous_const.mul continuous_norm).mul continuous_const
  · rw [SchwartzMap.toLpCLM_apply]; exact hS χ ψ

/-- **Into #1544.** If `‖R u‖ ≤ C₀ ‖u‖` and the weak coordinate derivatives of `R u` are bounded
by `C₁ ‖u‖` for Schwartz `u` (extended to `L²` by `weak_extend`), then the truncated bounds of
#1544 hold with `ε = √(λ C₀² + 3 C₁² / 4)`. -/
theorem trunc_bound_of_weak {lam : ℝ} (hlam : 0 < lam) (R : L2 →ₗ[ℂ] L2) {C₀ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : ∀ j (u ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (N : ℝ) (haN : √lam ≤ N) (u : L2) :
    ‖fmul (measurable_trunc (measurable_halfWeight lam))
        (abs_trunc_le (Real.sqrt_pos.2 hlam) sqrt_le_halfWeight haN) (R u)‖ ≤
      √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ‖u‖ := by
  have key : ∀ u : L2, WInt (halfWeight lam) (fourierOf R u) ∧
      wSq (halfWeight lam) (fourierOf R u) ≤ (√(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ‖u‖) ^ 2 := by
    intro u
    have h := wSq_le_of_weak hlam.le (R u) (C := fun _ => C₁ * ‖u‖) (fun _ => by positivity)
      (fun j ψ => weak_extend R hR0 (hW j) u ψ)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [Fin.sum_univ_three, mul_pow (√_), Real.sq_sqrt (by positivity)]
    have h0 : ‖R u‖ ^ 2 ≤ (C₀ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR0 u) 2
    nlinarith [hlam.le]
  exact trunc_bound_of_weighted (measurable_halfWeight lam) (Real.sqrt_pos.2 hlam)
    sqrt_le_halfWeight R (by positivity) (fun u => (key u).1) (fun u => (key u).2) N haN u

/-- **Headline: weak `L² → H¹` bounds give the half-Sobolev absorption bound.** A symmetric `R`
on `L²(ℝ³)` with `‖R u‖ ≤ C₀ ‖u‖` and weak coordinate derivatives of `R u` bounded by `C₁ ‖u‖`
(for Schwartz inputs `u`, tested on Schwartz `ψ`: the form of #1542's bound) satisfies, for
Schwartz `f`,
`|⟨R f, f⟩| ≤ √(λ C₀² + 3 C₁² / 4) ∫ |𝓕 f|² / √(λ + π² |ξ|²)`. -/
theorem norm_inner_le_halfSobolev_of_weak {lam : ℝ} (hlam : 0 < lam) (R : L2 →ₗ[ℂ] L2)
    (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : ∀ j (u ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (f : 𝓢(E3, ℂ)) :
    ‖⟪R (f.toLp 2), f.toLp 2⟫‖ ≤
      √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ :=
  norm_inner_le_halfSobolev_schwartz hlam R hR (Real.sqrt_nonneg _)
    (trunc_bound_of_weak hlam R hC₁ hR0 hW) f

theorem two_pi_mul_le {X a Y B b : ℝ} (h1 : X ≤ a * Y) (h2 : Y ≤ B * b) (ha : 0 ≤ a) :
    2 * π * X ≤ 2 * π * B * b * a := by
  have := mul_le_mul_of_nonneg_left h2 ha
  have hπ := pi_pos
  nlinarith

/-- Moving `⟨ξ, v⟩` across the inner product. -/
theorem inner_smulLeft_mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hℓm : Measurable fun ξ => inner ℝ ξ v * m ξ) (hℓb : ∀ ξ, |inner ℝ ξ v * m ξ| ≤ B)
    (χ : 𝓢(E3, ℂ)) (G : L2) :
    ⟪(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) χ).toLp 2, mulOp hm hb G⟫ =
      ⟪χ.toLp 2, mulOp hℓm hℓb G⟫ := by
  have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(smulLeftCLM ℂ (fun ξ => inner ℝ ξ v) χ).coeFn_toLp 2 volume,
    χ.coeFn_toLp 2 volume, mulOp_ae hm hb G, mulOp_ae hℓm hℓb G] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smulLeftCLM_apply_apply hv]
  simp only [inner, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

/-- **Fourier multipliers satisfy the weak hypothesis.** If `|⟨ξ, v⟩ m(ξ)| ≤ B`, the weak
derivative along `v` of `𝓕⁻¹ m 𝓕 u` is bounded by `2π B ‖u‖`. -/
theorem weak_bound_fmul (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hℓm : Measurable fun ξ => inner ℝ ξ v * m ξ) (hℓb : ∀ ξ, |inner ℝ ξ v * m ξ| ≤ B)
    (u : L2) (ψ : 𝓢(E3, ℂ)) :
    ‖⟪(∂_{v} ψ).toLp 2, fmul hm hb u⟫‖ ≤ 2 * π * B * ‖u‖ * ‖ψ.toLp 2‖ := by
  have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  have e0 : (𝓕₂ ((∂_{v} ψ).toLp 2) : L2) = (𝓕 (∂_{v} ψ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have es : ∀ (c : ℂ) (f : 𝓢(E3, ℂ)), (c • f).toLp 2 = c • f.toLp 2 := fun c f => by
    have := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E3)).map_smul c f
    rwa [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at this
  have e2 := inner_smulLeft_mulOp hm hb hℓm hℓb (𝓕 ψ) (𝓕₂ u)
  rw [← (𝓕₂).inner_map_map, e0, SchwartzMap.fourier_lineDerivOp_eq, es, inner_smul_left,
    fmul_apply, LinearIsometryEquiv.apply_symm_apply, e2, norm_mul]
  have e : ‖(starRingEnd ℂ) (2 * π * Complex.I)‖ = 2 * π := by
    rw [RCLike.norm_conj, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos]; norm_num
  rw [e]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) ((𝓕 ψ).toLp 2) (mulOp hℓm hℓb (𝓕₂ u))
  have h2 := norm_mulOp_le hℓm hℓb (𝓕₂ u)
  rw [LinearIsometryEquiv.norm_map] at h2
  have h3 : ‖(𝓕 ψ).toLp 2‖ = ‖ψ.toLp 2‖ := SchwartzMap.norm_fourier_toL2_eq ψ
  rw [h3] at h1
  exact two_pi_mul_le h1 h2 (norm_nonneg _)

end MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
