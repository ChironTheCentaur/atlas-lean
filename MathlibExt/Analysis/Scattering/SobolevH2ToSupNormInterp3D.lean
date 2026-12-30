/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D

/-!
# The 3D Sobolev bound `H² → L^∞` and its interpolation with `H^{-a}` (BR-12a)

With `w(ξ) = 1 + ‖ξ‖²` (`jw`) and Mathlib's Fourier transform `𝓕` (kernel `e^{-2πi⟨x,ξ⟩}`):

* `integral_jw_inv_sq`: `∫_{ℝ³} (1 + ‖ξ‖²)⁻² dξ = π²` (polar coordinates; the radial integral
  `∫₀^∞ r²/(1+r²)² dr = π/4` has antiderivative `(arctan r − r/(1+r²))/2`, `radial_integral`);
* `integral_norm_le_pi_mul_sqrt`: `∫ ‖F‖ ≤ π (∫ w² ‖F‖²)^{1/2}` (Cauchy-Schwarz with that integral);
* `norm_le_pi_mul_sqrt_sobolevTwo` (headline 1): for Schwartz `u` and every `x`,
  `‖u x‖ ≤ π ‖(1 + ‖ξ‖²) 𝓕u‖_{L²}` (Fourier inversion);
* `integral_sq_le_interp`: for `a ≥ 0`, `k > 2` and `θ = (k−2)/(k+a)`, the exact identity
  `w² ‖F‖² = (‖F‖²/w^a)^θ (w^k ‖F‖²)^{1−θ}` and Hölder with exponents `1/θ`, `1/(1−θ)` give
  `∫ w² ‖F‖² ≤ (∫ ‖F‖²/w^a)^θ (∫ w^k ‖F‖²)^{1−θ}`;
* `norm_le_interp` (headline 2): for Schwartz `u`,
  `‖u x‖ ≤ π (∫ ‖𝓕u‖²/w^a)^{θ/2} (∫ w^k ‖𝓕u‖²)^{(1−θ)/2}`, i.e.
  `‖u‖_∞ ≤ π ‖u‖_{H^{-a}}^θ ‖u‖_{H^k}^{1−θ}` in the Fourier norms
  `‖u‖²_{H^s} = ∫ (1+‖ξ‖²)^s ‖𝓕u‖²` (Mathlib's 2π convention). Instances:
  `norm_le_Hminushalf_interp` (`a = 1/2`, `k = 4`, `θ = 4/9`) and `norm_le_Hminusone_interp`
  (`a = 1`, `k = 4`, `θ = 2/5`);
* `norm_le_halfWeight_interp`: the `H^{-1/2}` factor in the weight of #1535/#1544,
  `√(λ + π²‖ξ‖²)`, at the cost of `√(max λ π²)` (`integral_div_sqrt_jw_le`);
* `norm_le_interp_of_cutoff`: the cut-off form. For `χ` smooth and compactly supported (a collar or
  cap cut-off) and `v` smooth, the bound holds for `v x` at every `x` with `χ x = 1`, with `χ v` in
  the two norms.

## Scope

All three BR-12a deliverables, with the `H^k` norm in its Fourier form. NOT done: bounding
`∫ (1+‖ξ‖²)^k ‖𝓕u‖²` by a `C^k` norm of a compactly supported `u` (Plancherel for each `∂^α`),
and any use in #1536. The constant `π` is the one of `∫ (1+‖ξ‖²)⁻² = π²`, not the sharp
constant of the interpolation. Mathematics classical (Fourier inversion, Cauchy-Schwarz,
Hölder); Mathlib's `MemSobolev.fourier_memL1` is the qualitative form of headline 1.
The route goes through `H²`; through `H^s` with `s > 3/2` the same argument gives the larger
`θ = (k−s)/(k+a)` (not built). Bounding the `H^k` factor by `C^k` brings factors `(2π)^{-2|α|}`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real Set Filter Topology
open scoped FourierTransform SchwartzMap ContDiff

/-! ## Part 1: `∫_{ℝ³} (1 + ‖ξ‖²)⁻² = π²` -/

/-- Antiderivative of `r²/(1+r²)²`. -/
def radialPrim (r : ℝ) : ℝ := (Real.arctan r - r / (1 + r ^ 2)) / 2

theorem hasDerivAt_radialPrim (r : ℝ) :
    HasDerivAt radialPrim (r ^ 2 / (1 + r ^ 2) ^ 2) r := by
  have h1 : (1 + r ^ 2) ≠ 0 := by positivity
  have hq : HasDerivAt (fun r : ℝ => r / (1 + r ^ 2))
      ((1 * (1 + r ^ 2) - r * (2 * r)) / (1 + r ^ 2) ^ 2) r := by
    have := (hasDerivAt_id' r).div ((hasDerivAt_pow 2 r).const_add 1) h1
    convert this using 1; push_cast; ring
  have := ((Real.hasDerivAt_arctan r).sub hq).div_const 2
  change HasDerivAt (fun r => (Real.arctan r - r / (1 + r ^ 2)) / 2) _ r
  convert this using 1
  field_simp
  ring

theorem tendsto_radialPrim : Tendsto radialPrim atTop (𝓝 (π / 4)) := by
  have ha : Tendsto Real.arctan atTop (𝓝 (π / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hq : Tendsto (fun r : ℝ => r / (1 + r ^ 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r⁻¹ / (r⁻¹ ^ 2 + 1)) atTop (𝓝 (0 / (0 ^ 2 + 1))) := by
      have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
      exact hi.div ((hi.pow 2).add_const 1) (by norm_num)
    rw [show (0:ℝ) / (0 ^ 2 + 1) = 0 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
  have := (ha.sub hq).div_const 2
  unfold radialPrim
  simpa [show π / 2 / 2 = π / 4 by ring] using this

/-- `∫₀^∞ r²/(1+r²)² dr = π/4`. -/
theorem radial_integral :
    IntegrableOn (fun r : ℝ => r ^ 2 / (1 + r ^ 2) ^ 2) (Ioi 0) ∧
    ∫ r in Ioi (0:ℝ), r ^ 2 / (1 + r ^ 2) ^ 2 = π / 4 := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt radialPrim (x ^ 2 / (1 + x ^ 2) ^ 2) x :=
    fun x _ => hasDerivAt_radialPrim x
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => by positivity) tendsto_radialPrim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint tendsto_radialPrim]
  simp [radialPrim]

/-- The radial profile `(1 + r²)⁻²`. -/
def invSqWeight (r : ℝ) : ℝ := ((1 + r ^ 2) ^ 2)⁻¹

theorem radial_part : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • invSqWeight y)
    (fun r => r ^ 2 / (1 + r ^ 2) ^ 2) (Ioi 0) := by
  intro y _
  simp [invSqWeight, div_eq_mul_inv]

/-- The Japanese bracket squared, `w(ξ) = 1 + ‖ξ‖²`. -/
def jw (ξ : E3) : ℝ := 1 + ‖ξ‖ ^ 2

theorem jw_pos (ξ : E3) : 0 < jw ξ := by unfold jw; positivity

theorem one_le_jw (ξ : E3) : 1 ≤ jw ξ := by unfold jw; nlinarith [sq_nonneg ‖ξ‖]

theorem continuous_jw : Continuous jw := by unfold jw; fun_prop

/-- **`∫_{ℝ³} (1 + ‖ξ‖²)⁻² dξ = π²`**, with integrability. -/
theorem integral_jw_inv_sq :
    Integrable (fun ξ : E3 => (jw ξ ^ 2)⁻¹) ∧ ∫ ξ : E3, (jw ξ ^ 2)⁻¹ = π ^ 2 := by
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  have hI : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • invSqWeight y) (Ioi 0) :=
    (integrableOn_congr_fun radial_part measurableSet_Ioi).2 radial_integral.1
  have hfun : (fun ξ : E3 => (jw ξ ^ 2)⁻¹) = fun ξ => invSqWeight ‖ξ‖ := rfl
  refine ⟨hfun ▸ (integrable_fun_norm_addHaar (volume : Measure E3) (f := invSqWeight)).2 hI, ?_⟩
  have := integral_fun_norm_addHaar (volume : Measure E3) invSqWeight
  rw [hfun, this, setIntegral_congr_fun measurableSet_Ioi radial_part, radial_integral.2, hfin,
    Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ## Part 2: `H² → L^∞` -/

/-- `∫ ‖F‖ ≤ π (∫ (1+‖ξ‖²)² ‖F‖²)^{1/2}` (Cauchy-Schwarz against `(1+‖ξ‖²)⁻¹`). -/
theorem integral_norm_le_pi_mul_sqrt {F : E3 → ℂ} (hF : AEStronglyMeasurable F)
    (h2 : Integrable fun ξ => jw ξ ^ 2 * ‖F ξ‖ ^ 2) :
    ∫ ξ, ‖F ξ‖ ≤ π * √(∫ ξ, jw ξ ^ 2 * ‖F ξ‖ ^ 2) := by
  have hpq : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hm1 : AEStronglyMeasurable (fun ξ : E3 => (jw ξ)⁻¹) :=
    (continuous_jw.inv₀ fun ξ => (jw_pos ξ).ne').aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ξ : E3 => jw ξ * ‖F ξ‖) :=
    continuous_jw.aestronglyMeasurable.mul hF.norm
  have hf : MemLp (fun ξ : E3 => (jw ξ)⁻¹) (ENNReal.ofReal 2) := by
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hm1]
    simpa [inv_pow] using integral_jw_inv_sq.1
  have hg : MemLp (fun ξ : E3 => jw ξ * ‖F ξ‖) (ENNReal.ofReal 2) := by
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hm2]
    simpa [mul_pow] using h2
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun ξ => (inv_pos.2 (jw_pos ξ)).le)
    (Eventually.of_forall fun ξ => mul_nonneg (jw_pos ξ).le (norm_nonneg _)) hf hg
  have e1 : (fun ξ => (jw ξ)⁻¹ * (jw ξ * ‖F ξ‖)) = fun ξ => ‖F ξ‖ := by
    funext ξ; field_simp [(jw_pos ξ).ne']
  have e2 : (fun ξ => (jw ξ)⁻¹ ^ (2:ℝ)) = fun ξ => (jw ξ ^ 2)⁻¹ := by
    funext ξ; rw [Real.rpow_two, inv_pow]
  have e3 : (fun ξ => (jw ξ * ‖F ξ‖) ^ (2:ℝ)) = fun ξ => jw ξ ^ 2 * ‖F ξ‖ ^ 2 := by
    funext ξ; rw [Real.rpow_two, mul_pow]
  rw [e1, e2, e3, integral_jw_inv_sq.2] at key
  rw [Real.sqrt_eq_rpow]
  have hp : (π ^ 2) ^ (1 / 2 : ℝ) = π := by
    rw [← Real.rpow_natCast π 2, ← Real.rpow_mul pi_pos.le]; norm_num
  rw [hp] at key; exact key

/-- Fourier inversion: `‖u x‖ ≤ ∫ ‖𝓕 u‖` for a Schwartz `u`. -/
theorem norm_le_integral_norm_fourier (u : 𝓢(E3, ℂ)) (x : E3) :
    ‖u x‖ ≤ ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ := by
  have h1 : u x = 𝓕⁻ (𝓕 (u : E3 → ℂ)) x := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rw [h1, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

theorem hasTemperateGrowth_jw_rpow (s : ℝ) :
    Function.HasTemperateGrowth (fun ξ : E3 => ((jw ξ ^ s : ℝ) : ℂ)) := by
  unfold jw; fun_prop

/-- For a Schwartz `g` and every real `s`, `(1 + ‖ξ‖²)^s ‖g ξ‖²` is integrable. -/
theorem integrable_jw_rpow_mul_sq (g : 𝓢(E3, ℂ)) (s : ℝ) :
    Integrable fun ξ => jw ξ ^ s * ‖g ξ‖ ^ 2 := by
  set h := SchwartzMap.smulLeftCLM ℂ (fun ξ : E3 => ((jw ξ ^ s : ℝ) : ℂ)) g
  have hh : ∀ ξ, ‖h ξ‖ = jw ξ ^ s * ‖g ξ‖ := fun ξ => by
    simp only [h, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jw_rpow s), smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (jw_pos ξ).le s)]
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖g ξ‖ ≤ C :=
    ⟨‖g.toBoundedContinuousFunction‖, fun ξ => by
      simpa using g.toBoundedContinuousFunction.norm_coe_le_norm ξ⟩
  have hi := (h.integrable (μ := volume)).norm.mul_bdd (c := C)
    g.continuous.norm.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC ξ)
  refine hi.congr (Eventually.of_forall fun ξ => ?_)
  dsimp only; rw [hh]; ring

/-- **`H² → L^∞` in 3D** (headline 1): for a Schwartz `u` and every `x`,
`‖u x‖ ≤ π ‖(1 + ‖ξ‖²) 𝓕u‖_{L²}`. -/
theorem norm_le_pi_mul_sqrt_sobolevTwo (u : 𝓢(E3, ℂ)) (x : E3) :
    ‖u x‖ ≤ π * √(∫ ξ, jw ξ ^ 2 * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(E3, ℂ), ⇑g = 𝓕 (u : E3 → ℂ) := ⟨𝓕 u, SchwartzMap.fourier_coe u⟩
  refine (norm_le_integral_norm_fourier u x).trans (integral_norm_le_pi_mul_sqrt ?_ ?_)
  · rw [← hg]; exact g.continuous.aestronglyMeasurable
  · rw [← hg]
    have h2 := integrable_jw_rpow_mul_sq g 2
    simp only [Real.rpow_two] at h2
    exact h2

/-! ## Part 3: interpolation with `H^{-a}` -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem memLp_rpow_inv {A : α → ℝ} (hA0 : ∀ x, 0 ≤ A x) (hA : Integrable A μ) {θ : ℝ}
    (hθ : 0 < θ) : MemLp (fun x => A x ^ θ) (ENNReal.ofReal θ⁻¹) μ := by
  have h := (memLp_one_iff_integrable.2 hA).norm_rpow_div (ENNReal.ofReal θ)
  rw [ENNReal.toReal_ofReal hθ.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hθ,
    one_div] at h
  refine h.congr_norm
    ((hA.aestronglyMeasurable.aemeasurable.pow_const θ).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    simp only [Real.norm_of_nonneg (hA0 x), Real.norm_of_nonneg (Real.rpow_nonneg (hA0 x) _)]

/-- Hölder in the form `∫ A^θ B^{1-θ} ≤ (∫ A)^θ (∫ B)^{1-θ}`. -/
theorem integral_rpow_mul_rpow_le {A B : α → ℝ} (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x)
    (hA : Integrable A μ) (hB : Integrable B μ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫ x, A x ^ θ * B x ^ (1 - θ) ∂μ ≤ (∫ x, A x ∂μ) ^ θ * (∫ x, B x ∂μ) ^ (1 - θ) := by
  have hpq := Real.HolderConjugate.inv_one_sub_inv hθ0 hθ1
  have h1θ : 0 < 1 - θ := by linarith
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (Eventually.of_forall fun x => Real.rpow_nonneg (hA0 x) θ)
    (Eventually.of_forall fun x => Real.rpow_nonneg (hB0 x) (1 - θ))
    (memLp_rpow_inv hA0 hA hθ0) (memLp_rpow_inv hB0 hB h1θ)
  have eA : (fun x => (A x ^ θ) ^ θ⁻¹) = A := by
    funext x; rw [← Real.rpow_mul (hA0 x), mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  have eB : (fun x => (B x ^ (1 - θ)) ^ (1 - θ)⁻¹) = B := by
    funext x; rw [← Real.rpow_mul (hB0 x), mul_inv_cancel₀ h1θ.ne', Real.rpow_one]
  rw [eA, eB, one_div, inv_inv, one_div, inv_inv] at key
  exact key

/-- The interpolation exponent `θ = (k − 2)/(k + a)`. -/
def interpExp (a k : ℝ) : ℝ := (k - 2) / (k + a)

theorem interpExp_pos {a k : ℝ} (ha : 0 ≤ a) (hk : 2 < k) : 0 < interpExp a k :=
  div_pos (by linarith) (by linarith)

theorem interpExp_lt_one {a k : ℝ} (ha : 0 ≤ a) (hk : 2 < k) : interpExp a k < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

/-- The exact pointwise identity `w² ‖F‖² = (‖F‖²/w^a)^θ (w^k ‖F‖²)^{1−θ}`, `θ = (k−2)/(k+a)`. -/
theorem jw_sq_mul_eq {a k : ℝ} (ha : 0 ≤ a) (hk : 2 < k) (ξ : E3) (z : ℝ) (hz : 0 ≤ z) :
    jw ξ ^ 2 * z = (z / jw ξ ^ a) ^ interpExp a k * (jw ξ ^ k * z) ^ (1 - interpExp a k) := by
  set θ := interpExp a k
  have hw := jw_pos ξ
  have hka : k + a ≠ 0 := by linarith
  rw [div_eq_mul_inv, ← Real.rpow_neg hw.le, Real.mul_rpow hz (Real.rpow_nonneg hw.le _),
    Real.mul_rpow (Real.rpow_nonneg hw.le _) hz, ← Real.rpow_mul hw.le, ← Real.rpow_mul hw.le]
  have hzz : z ^ θ * z ^ (1 - θ) = z := by
    rw [← Real.rpow_add' hz (by simp), add_sub_cancel, Real.rpow_one]
  have hww : jw ξ ^ (-a * θ) * jw ξ ^ (k * (1 - θ)) = jw ξ ^ 2 := by
    rw [← Real.rpow_add hw, ← Real.rpow_natCast]
    congr 1
    simp only [θ, interpExp]; field_simp; push_cast; ring
  calc jw ξ ^ 2 * z = (jw ξ ^ (-a * θ) * jw ξ ^ (k * (1 - θ))) * (z ^ θ * z ^ (1 - θ)) := by
        rw [hww, hzz]
    _ = _ := by ring

/-- **Log-convexity** of the weighted `L²` norms: for `a ≥ 0`, `k > 2`, `θ = (k−2)/(k+a)`,
`∫ w² ‖F‖² ≤ (∫ ‖F‖²/w^a)^θ (∫ w^k ‖F‖²)^{1−θ}` (and the left side is integrable). -/
theorem integral_sq_le_interp {F : E3 → ℂ} (hF : AEStronglyMeasurable F) {a k : ℝ} (ha : 0 ≤ a)
    (hk : 2 < k) (hA : Integrable fun ξ => ‖F ξ‖ ^ 2 / jw ξ ^ a)
    (hB : Integrable fun ξ => jw ξ ^ k * ‖F ξ‖ ^ 2) :
    Integrable (fun ξ => jw ξ ^ 2 * ‖F ξ‖ ^ 2) ∧
    ∫ ξ, jw ξ ^ 2 * ‖F ξ‖ ^ 2 ≤ (∫ ξ, ‖F ξ‖ ^ 2 / jw ξ ^ a) ^ interpExp a k *
      (∫ ξ, jw ξ ^ k * ‖F ξ‖ ^ 2) ^ (1 - interpExp a k) := by
  set θ := interpExp a k
  have hθ0 := interpExp_pos ha hk
  have hθ1 := interpExp_lt_one ha hk
  have hA0 : ∀ ξ, 0 ≤ ‖F ξ‖ ^ 2 / jw ξ ^ a := fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  have hB0 : ∀ ξ, 0 ≤ jw ξ ^ k * ‖F ξ‖ ^ 2 := fun ξ =>
    mul_nonneg (Real.rpow_nonneg (jw_pos ξ).le _) (by positivity)
  have heq : (fun ξ => jw ξ ^ 2 * ‖F ξ‖ ^ 2) = fun ξ =>
      (‖F ξ‖ ^ 2 / jw ξ ^ a) ^ θ * (jw ξ ^ k * ‖F ξ‖ ^ 2) ^ (1 - θ) := by
    funext ξ; exact jw_sq_mul_eq ha hk ξ _ (by positivity)
  refine ⟨?_, ?_⟩
  · refine ((hA.const_mul θ).add (hB.const_mul (1 - θ))).mono'
      ((continuous_jw.pow 2).aestronglyMeasurable.mul (hF.norm.pow 2))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by have := jw_pos ξ; positivity), congrFun heq ξ]
    exact Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith) (hA0 ξ) (hB0 ξ) (by ring)
  · rw [heq]; exact integral_rpow_mul_rpow_le hA0 hB0 hA hB hθ0 hθ1

/-- The generic interpolation bound: `∫ ‖F‖ ≤ π (∫ ‖F‖²/w^a)^{θ/2} (∫ w^k ‖F‖²)^{(1−θ)/2}`. -/
theorem integral_norm_le_interp {F : E3 → ℂ} (hF : AEStronglyMeasurable F) {a k : ℝ}
    (ha : 0 ≤ a) (hk : 2 < k) (hA : Integrable fun ξ => ‖F ξ‖ ^ 2 / jw ξ ^ a)
    (hB : Integrable fun ξ => jw ξ ^ k * ‖F ξ‖ ^ 2) :
    ∫ ξ, ‖F ξ‖ ≤ π * (∫ ξ, ‖F ξ‖ ^ 2 / jw ξ ^ a) ^ (interpExp a k / 2) *
      (∫ ξ, jw ξ ^ k * ‖F ξ‖ ^ 2) ^ ((1 - interpExp a k) / 2) := by
  obtain ⟨h2, hle⟩ := integral_sq_le_interp hF ha hk hA hB
  have hIA : 0 ≤ ∫ ξ, ‖F ξ‖ ^ 2 / jw ξ ^ a := integral_nonneg fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  have hIB : 0 ≤ ∫ ξ, jw ξ ^ k * ‖F ξ‖ ^ 2 := integral_nonneg fun ξ =>
    mul_nonneg (Real.rpow_nonneg (jw_pos ξ).le _) (by positivity)
  refine (integral_norm_le_pi_mul_sqrt hF h2).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg hIA _) (Real.rpow_nonneg hIB _),
    ← Real.rpow_mul hIA, ← Real.rpow_mul hIB]
  congr 2 <;> ring

/-- **Interpolation `H^{-a}`–`H^k` → `L^∞` in 3D** (headline 2): for a Schwartz `u`, `a ≥ 0`,
`k > 2`, `θ = (k−2)/(k+a)` and every `x`,
`‖u x‖ ≤ π (∫ ‖𝓕u‖²/(1+‖ξ‖²)^a)^{θ/2} (∫ (1+‖ξ‖²)^k ‖𝓕u‖²)^{(1−θ)/2}`. -/
theorem norm_le_interp (u : 𝓢(E3, ℂ)) {a k : ℝ} (ha : 0 ≤ a) (hk : 2 < k) (x : E3) :
    ‖u x‖ ≤ π * (∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ a) ^ (interpExp a k / 2) *
      (∫ ξ, jw ξ ^ k * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) ^ ((1 - interpExp a k) / 2) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(E3, ℂ), ⇑g = 𝓕 (u : E3 → ℂ) := ⟨𝓕 u, SchwartzMap.fourier_coe u⟩
  refine (norm_le_integral_norm_fourier u x).trans ?_
  rw [← hg]
  refine integral_norm_le_interp g.continuous.aestronglyMeasurable ha hk ?_
    (integrable_jw_rpow_mul_sq g k)
  refine (integrable_jw_rpow_mul_sq g (-a)).congr (Eventually.of_forall fun ξ => ?_)
  simp only [div_eq_mul_inv, Real.rpow_neg (jw_pos ξ).le]; ring

/-- `a = 1/2` (the `H^{-1/2}` norm), `k = 4`: `θ = 4/9`. -/
theorem norm_le_Hminushalf_interp (u : 𝓢(E3, ℂ)) (x : E3) :
    ‖u x‖ ≤ π * (∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ)) ^ (2 / 9 : ℝ) *
      (∫ ξ, jw ξ ^ (4 : ℝ) * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) ^ (5 / 18 : ℝ) := by
  have h := norm_le_interp u (a := 1 / 2) (k := 4) (by norm_num) (by norm_num) x
  have hθ : interpExp (1 / 2) 4 = 4 / 9 := by norm_num [interpExp]
  rw [hθ] at h
  convert h using 3 <;> norm_num

/-- `a = 1` (the `H^{-1}` norm), `k = 4`: `θ = 2/5`. -/
theorem norm_le_Hminusone_interp (u : 𝓢(E3, ℂ)) (x : E3) :
    ‖u x‖ ≤ π * (∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 : ℝ)) ^ (1 / 5 : ℝ) *
      (∫ ξ, jw ξ ^ (4 : ℝ) * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) ^ (3 / 10 : ℝ) := by
  have h := norm_le_interp u (a := 1) (k := 4) (by norm_num) (by norm_num) x
  have hθ : interpExp 1 4 = 2 / 5 := by norm_num [interpExp]
  rw [hθ] at h
  convert h using 3 <;> norm_num

/-! ## Part 4: the weight of #1535/#1544 and the cut-off form -/

/-- `1/√(1+‖ξ‖²) ≤ √(max λ π²)/√(λ + π²‖ξ‖²)`, integrated against `‖F‖²`. -/
theorem integral_div_sqrt_jw_le {F : E3 → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hF : Integrable fun ξ => ‖F ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2)) :
    ∫ ξ, ‖F ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) ≤
      √(max lam (π ^ 2)) * ∫ ξ, ‖F ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)) (hF.const_mul _)
    (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hM : 0 < max lam (π ^ 2) := lt_max_of_lt_left hlam
  have hl : 0 < lam + π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hle : lam + π ^ 2 * ‖ξ‖ ^ 2 ≤ max lam (π ^ 2) * jw ξ := by
    unfold jw
    nlinarith [le_max_left lam (π ^ 2), le_max_right lam (π ^ 2), sq_nonneg ‖ξ‖]
  have hs : √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤ √(max lam (π ^ 2)) * jw ξ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hM.le]; exact Real.sqrt_le_sqrt hle
  have hj : 0 < jw ξ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (jw_pos ξ) _
  rw [mul_div_assoc', div_le_div_iff₀ hj (Real.sqrt_pos.2 hl)]
  calc ‖F ξ‖ ^ 2 * √(lam + π ^ 2 * ‖ξ‖ ^ 2)
      ≤ ‖F ξ‖ ^ 2 * (√(max lam (π ^ 2)) * jw ξ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- The `H^{-1/2}` factor in the frozen models' weight `√(λ + π²‖ξ‖²)` (#1535, #1544):
`‖u x‖ ≤ π (√(max λ π²) ∫ ‖𝓕u‖²/√(λ+π²‖ξ‖²))^{2/9} (∫ (1+‖ξ‖²)⁴ ‖𝓕u‖²)^{5/18}`. -/
theorem norm_le_halfWeight_interp (u : 𝓢(E3, ℂ)) {lam : ℝ} (hlam : 0 < lam) (x : E3) :
    ‖u x‖ ≤ π * (√(max lam (π ^ 2)) *
        ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2)) ^ (2 / 9 : ℝ) *
      (∫ ξ, jw ξ ^ (4 : ℝ) * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2) ^ (5 / 18 : ℝ) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(E3, ℂ), ⇑g = 𝓕 (u : E3 → ℂ) := ⟨𝓕 u, SchwartzMap.fourier_coe u⟩
  have hl0 : 0 < √lam := Real.sqrt_pos.2 hlam
  have hint : Integrable fun ξ => ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by
    rw [← hg]
    refine ((integrable_jw_rpow_mul_sq g 0).const_mul (√lam)⁻¹).mono'
      (((g.continuous.norm.pow 2).div (Real.continuous_sqrt.comp (by fun_prop)) fun ξ =>
        (Real.sqrt_pos.2 (by positivity)).ne').aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    have hle : √lam ≤ √(lam + π ^ 2 * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), Real.rpow_zero,
      one_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) hl0 hle
  have h0 : 0 ≤ ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) := integral_nonneg fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  refine (norm_le_Hminushalf_interp u x).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
    (Real.rpow_nonneg (integral_nonneg fun ξ =>
      mul_nonneg (Real.rpow_nonneg (jw_pos ξ).le _) (by positivity)) _)
  exact Real.rpow_le_rpow h0 (integral_div_sqrt_jw_le hlam hint) (by norm_num)

/-- **Cut-off form**: for `χ` smooth with compact support and `v` smooth, at every `x` with
`χ x = 1`, the bound of `norm_le_interp` holds for `v x` with `χ v` in both norms. -/
theorem norm_le_interp_of_cutoff {χ v : E3 → ℂ} (hχ : HasCompactSupport χ)
    (hχs : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ v) {a k : ℝ} (ha : 0 ≤ a) (hk : 2 < k) {x : E3}
    (hx : χ x = 1) :
    ‖v x‖ ≤ π * (∫ ξ, ‖𝓕 (fun y => χ y * v y) ξ‖ ^ 2 / jw ξ ^ a) ^ (interpExp a k / 2) *
      (∫ ξ, jw ξ ^ k * ‖𝓕 (fun y => χ y * v y) ξ‖ ^ 2) ^ ((1 - interpExp a k) / 2) := by
  obtain ⟨u, hu⟩ : ∃ u : 𝓢(E3, ℂ), ⇑u = fun y => χ y * v y :=
    ⟨(hχ.mul_right (f' := v)).toSchwartzMap (hχs.mul hv), rfl⟩
  have h := norm_le_interp u ha hk x
  rw [hu] at h
  simpa [hx] using h

end MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D
