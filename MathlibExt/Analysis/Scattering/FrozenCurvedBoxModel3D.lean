/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

/-!
# The frozen curved box model (BR-12c-2 step 2, rung R1)

On one box of a lens cap, the curved cap form is to be compared with a FROZEN CURVED model at the
box centre `z₀`: the frozen launch operator `launchOp α ψ A` of `BasePointCutoffFrozenEllipticity3D`
with the bend `α` and the speed matrix `A` of the metric `g` at `z₀`. This file defines that model,
proves that it is a valid frozen model under strict convexity of the depth levels, and proves the
model step: a remainder that is small in `H^{-1/2}` is absorbed. The remainder bound itself is a
HYPOTHESIS (`BoxRemainderBound`); proving it for the curved cap form is rung R2.

The chart is #1589's (`framed`, `scaled`), which is also the chart for a curved metric because the
depth `capDepth` is an explicit Euclidean function. Only the curves change.

## The frozen data

With `p = z₀ + d x₀` and a frame `O` with `O p = ‖p‖ e₂`:

* `frozenA g O z₀ = cholInv (tanGram g O z₀)`: the upper-triangular `A` with `Aᵀ G A = 1`, `G` the
  Gram matrix of `g(z₀)` on the tangent plane in the frame `O`. So `O⁻¹ (A (cos θ, sin θ), 0)` is
  `g(z₀)`-unit (`g_horizVec_frozenA`). For the Euclidean metric `A = 1` (`frozenA_euclid`).
* `geoAcc g Dg z v = -g(z)⁻¹ K(z, v)`, with `K` the Koszul form: the unique solution of the geodesic
  equation `g(z)(a, w) + K(z, v)(w) = 0` (`geoAcc_spec`, `eq_geoAcc`), i.e. `γ''(0)`.
* `frozenBend g Dg O x₀ d z₀ θ = (‖v‖² + ⟪p, geoAcc v⟫) / 2` at `v = O⁻¹ (A (cos θ, sin θ), 0)`:
  half the second derivative of the depth along the `g`-unit geodesic launched horizontally in
  direction `θ` (`hasDerivAt_inner_geodesic`, `hasDerivAt_depth`). It is #1555's `bend` with
  `G₀ = a / 2`, and `frozenBendQuad` writes it as a function of `(cos θ, sin θ)`.
  In the scaled chart
  the frozen curve has depth `l t + α t²`, the scaling being exact (`α` has no `h`). For the
  Euclidean metric `α = 1/2` (`frozenBend_euclid`), the bend of `bentCurve_half`.

## Main results

* `bendBounds_frozenBend`: `FrozenMetricAt` (`g(z₀) ≥ c₀`, `Dg(z₀)` trilinear with bound `M`) and
  `DLevelConvex κ` (the `g`-Hessian of the depth is `≥ κ g` on the tangent plane of its level) give
  `BendBounds (κ/2) (bendUpper c₀ M ‖p‖) (frozenBend …)`, continuity in `θ` included.
* `exists_launch_cutoff_elliptic_L2`: #1545's ellipticity `c ‖u‖²_{H^{-1/2}} ≤ Re⟨u, N u⟩` extended
  from Schwartz `u` to every `u ∈ L²` (by density; `hNegHalfSq` uses Mathlib's `L²` Fourier
  transform). `norm_pairing_sq_le` is the dual pairing bound on `L²`.
* `box_coercive_of_remainder`, `exists_box_coercive_of_remainder` (**headline 1**, R2's form):
  `BoxRemainderBound Q α ψ A ε` with `ε ≤ modelConst α₀ A / 2` gives
  `(modelConst α₀ A / 2) ∫ |𝓕u|² / ⟨ξ⟩ ≤ Q u` for Schwartz `u`, with NO `L²` term.
* `exists_box_coercive_of_remainder_L2` (**headline 2**): the same for actual box functions `F`
  (bounded measurable, in `InBox`), with `u = scaled h c (framed O x₀ d F)`, from
  `BoxRemainderBoundL2`; both the `H^{-1/2}` bound and the bound in the norm dual to `H¹`.
* `exists_frozen_box_coercive` (**headline 3**): headline 1 at the frozen curved data, with one
  cut-off for all box centres sharing `c₀, M, κ` and a bound on `‖p‖`.

`modelConst α₀ A = gaussConst α₀ / 2 / √(1 + |A|²)`.

## The global chart (R1's output for the box patching)

Every box is measured in ONE chart: `u = scaled h c (framed O₀ x₀ d F)` with one frame `O₀` at
the pole. A local frame `O` at a box centre `z₀` (with `O (z₀ + d x₀) = ‖z₀ + d x₀‖ e₂`) is used
only to parametrise the tangent plane of the depth level there; the frozen model at `z₀` is
written with the frame `globalA g O₀ O z₀`, the tangential `O₀`-coordinates of the `g(z₀)`-unit
tangent vectors (`chartFrame_mulVec`), and the same bend `frozenBend`.

* `frobSq_globalA_le`: `|globalA|² ≤ 2 / c₀` from `g ≥ c₀` alone, at every centre, for every
  `O₀, O`. So `globalConst κ c₀ = gaussConst (κ/2) / 2 / √(1 + 2/c₀) ≤ modelConst (κ/2) (globalA …)`
  (`globalConst_le_modelConst`) is one constant for all centres; no lower bound on `d` is used here
  (the bound on `|globalA⁻¹|`, which needs the cap angle bounded, belongs to the remainder and
  summing steps).
* `exists_frozen_box_coercive_global` (**headline 4**, Schwartz) and
  `exists_frozen_box_coercive_global_L2` (**headline 5**, the box bound `hbox` for a class `𝓑` of
  box functions such as `χ_j G`, from `BoxRemainderBoundOn`, a HYPOTHESIS): one cut-off and the
  constant `globalConst κ c₀ / 2` for every centre, on or off the pole. `BoxFun`'s `Mb` only bounds
  the tangential extent of the support (`Mb ≈ θ_j / √h` at a box at angle `θ_j` from the pole), and
  no constant depends on it, so off-pole boxes are included.
* `chart_chord`, `chart_chord_euclid` (the Euclidean check off the pole): a straight unit chord
  from any centre in a HORIZONTAL frozen direction (tangent to the level, slope `l = 0` when `O`
  is a frame at the centre) is, in the global chart, exactly
  `chart p + τ (globalA (cos θ, sin θ), 0) + (l τ + τ²/2) e₂`: the launch curve with bend `1/2`
  and frame `globalA`. This is exact for horizontal launches only. A launch of slope `l` has
  tangential part `√(1 - l² h) globalA e_θ + l √h (p̂_j)_t`, a slope-dependent frame tilt of size
  `O(h S²)` at the pole but `O(√h S θ_j)` at a box at angle `θ_j`. So even for the Euclidean metric
  the flat form in the global chart equals `launchOp` only up to that tilt; it changes the line
  family and does not vanish on the diagonal, so it belongs to the remainder (R2's list).

## What is not proved

* `BoxRemainderBound` / `BoxRemainderBoundL2` is NOT proved for any curved metric: it is the
  interface for R2 (curved minus model on one box). Passing R2's Schwartz bound to box functions
  needs the box form to be continuous in `L²`; that density step is not done here.
* Uniformity in the box centre (R3): the constants `c₀, M, κ` and the bound on `‖p‖` are inputs
  (`|globalA|` is bounded by `c₀`, see above). `FrozenMetricAt` is pointwise; deriving it from
  `CollarMetricBounds` (trilinearity of `Dg`) is not done here.
* The frames `O₀, O` are inputs (`exists_frame` of #1589 gives one); the slope variable and the
  sphere-to-launch Jacobian of the curved cap form are R2's.
* Nothing across boxes (R5).

## References

No mathematical novelty is claimed. G. Uhlmann, A. Vasy, *The inverse problem for the local
geodesic ray transform*, Invent. Math. 205 (2016), 83–120, Section 3; A. Vasy, *A semiclassical
approach to geometric X-ray transforms in the presence of convexity*, arXiv:2012.14307.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D

namespace MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D

/-! ## The `H^{-1/2}` norm of an `L²` function -/

open Classical in
/-- The `L²` Fourier transform of `u`, as a function (`0` if `u ∉ L²`). -/
def fourierL2 (u : E3 → ℂ) : E3 → ℂ :=
  if hu : MemLp u 2 then ((𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) else 0

/-- `‖u‖²_{H^{-1/2}} = ∫ |𝓕 u|² / ⟨ξ⟩`, with the `L²` Fourier transform. -/
def hNegHalfSq (u : E3 → ℂ) : ℝ := ∫ ξ, ‖fourierL2 u ξ‖ ^ 2 / jbr ξ

section HalfNorm

variable {u v : E3 → ℂ}

theorem fourierL2_eq (hu : MemLp u 2) :
    fourierL2 u = ((𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) := by
  simp [fourierL2, hu]

theorem memLp_fourierL2 (hu : MemLp u 2) : MemLp (fourierL2 u) 2 := by
  rw [fourierL2_eq hu]; exact Lp.memLp _

theorem eLpNorm_fourierL2 (hu : MemLp u 2) :
    eLpNorm (fourierL2 u) 2 volume = eLpNorm u 2 volume := by
  rw [fourierL2_eq hu]
  have h1 : ‖(𝓕 (hu.toLp u) : Lp ℂ 2 (volume : Measure E3))‖ = ‖hu.toLp u‖ := Lp.norm_fourier_eq _
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)] at h1
  rw [h1]
  exact eLpNorm_congr_ae (hu.coeFn_toLp)

theorem fourierL2_sub (hu : MemLp u 2) (hv : MemLp v 2) :
    (fun ξ => fourierL2 u ξ - fourierL2 v ξ) =ᵐ[volume] fourierL2 (fun x => u x - v x) := by
  have huv : MemLp (fun x => u x - v x) 2 := hu.sub hv
  rw [fourierL2_eq hu, fourierL2_eq hv, fourierL2_eq huv]
  have e : huv.toLp (fun x => u x - v x) = hu.toLp u - hv.toLp v := MemLp.toLp_sub hu hv
  have e2 : (𝓕 (huv.toLp (fun x => u x - v x)) : Lp ℂ 2 (volume : Measure E3)) =
      𝓕 (hu.toLp u) - 𝓕 (hv.toLp v) := by
    rw [e]; exact (Lp.fourierTransformₗᵢ E3 ℂ).map_sub _ _
  rw [e2]
  exact (Lp.coeFn_sub _ _).symm

/-- On Schwartz functions the `L²` Fourier transform is the Fourier integral. -/
theorem fourierL2_schwartz (f : 𝓢(E3, ℂ)) : fourierL2 f =ᵐ[volume] 𝓕 (f : E3 → ℂ) := by
  have hf : MemLp (f : E3 → ℂ) 2 := f.memLp 2
  rw [fourierL2_eq hf]
  have e : hf.toLp (f : E3 → ℂ) = f.toLp 2 := rfl
  rw [e, SchwartzMap.toLp_fourier_eq]
  have := (𝓕 f).coeFn_toLp 2 (μ := volume)
  refine this.trans (Filter.Eventually.of_forall fun ξ => ?_)
  rw [SchwartzMap.fourier_coe]

theorem hNegHalfSq_schwartz (f : 𝓢(E3, ℂ)) :
    hNegHalfSq f = ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jbr ξ := by
  unfold hNegHalfSq
  refine integral_congr_ae ?_
  filter_upwards [fourierL2_schwartz f] with ξ hξ
  rw [hξ]

theorem jbr_pos (ξ : E3) : 0 < jbr ξ := one_pos.trans_le (one_le_jbr ξ)

theorem integrable_norm_sq_of_memLp {a : E3 → ℂ} (ha : MemLp a 2) :
    Integrable fun ξ => ‖a ξ‖ ^ 2 := ha.integrable_norm_pow two_ne_zero

theorem integrable_div_jbr_of_memLp {a : E3 → ℂ} (ha : MemLp a 2) :
    Integrable fun ξ => ‖a ξ‖ ^ 2 / jbr ξ := by
  refine (integrable_norm_sq_of_memLp ha).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (ha.aestronglyMeasurable.norm.pow 2).mul
      (continuous_jbr.measurable.inv.aestronglyMeasurable) |>.congr
      (Filter.Eventually.of_forall fun ξ => by simp [div_eq_mul_inv])
  · have h1 := one_le_jbr ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) h1

theorem hNegHalfSq_nonneg (u : E3 → ℂ) : 0 ≤ hNegHalfSq u :=
  integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (jbr_pos ξ).le

/-- `∫ |a| |b| ≤ ‖a‖₂ ‖b‖₂`. -/
theorem integral_norm_mul_le {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable (fun ξ => ‖a ξ‖ * ‖b ξ‖) ∧
      ∫ ξ, ‖a ξ‖ * ‖b ξ‖ ≤ (eLpNorm a 2 volume).toReal * (eLpNorm b 2 volume).toReal := by
  have hn : ∀ c : E3 → ℂ, MemLp c 2 → MemLp (fun ξ => (‖c ξ‖ : ℂ)) 2 ∧
      eLpNorm (fun ξ => (‖c ξ‖ : ℂ)) 2 volume = eLpNorm c 2 volume := fun c hc =>
    ⟨hc.norm.ofReal,
      eLpNorm_congr_norm_ae hc.norm.ofReal.aestronglyMeasurable hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by simp)⟩
  obtain ⟨ha1, ha2⟩ := hn a ha
  obtain ⟨hb1, hb2⟩ := hn b hb
  obtain ⟨hi, hle⟩ := norm_integral_conj_mul_le ha1 hb1
  rw [ha2, hb2] at hle
  have e : (fun ξ => conj ((‖a ξ‖ : ℂ)) * (‖b ξ‖ : ℂ)) = fun ξ => ((‖a ξ‖ * ‖b ξ‖ : ℝ) : ℂ) := by
    funext ξ; simp
  rw [e] at hi hle
  have hi' : Integrable (fun ξ => ‖a ξ‖ * ‖b ξ‖) := by
    simpa using hi.re
  refine ⟨hi', ?_⟩
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun ξ => by positivity)] at hle
  exact hle

/-- **Continuity of the `H^{-1/2}` norm in `L²`:**
`|‖a‖² − ‖b‖²| ≤ ‖a − b‖₂ (‖a‖₂ + ‖b‖₂)`. -/
theorem abs_hNegHalfSq_sub_le {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    |hNegHalfSq a - hNegHalfSq b| ≤ (eLpNorm (fun x => a x - b x) 2 volume).toReal *
      ((eLpNorm a 2 volume).toReal + (eLpNorm b 2 volume).toReal) := by
  set A := fourierL2 a
  set B := fourierL2 b
  have hA := memLp_fourierL2 ha
  have hB := memLp_fourierL2 hb
  have hD : MemLp (fun ξ => A ξ - B ξ) 2 := hA.sub hB
  have hDn : eLpNorm (fun ξ => A ξ - B ξ) 2 volume = eLpNorm (fun x => a x - b x) 2 volume := by
    rw [eLpNorm_congr_ae (fourierL2_sub ha hb)]
    exact eLpNorm_fourierL2 (u := fun x => a x - b x) (ha.sub hb)
  obtain ⟨i1, l1⟩ := integral_norm_mul_le hD hA
  obtain ⟨i2, l2⟩ := integral_norm_mul_le hD hB
  rw [hDn, eLpNorm_fourierL2 ha] at l1
  rw [hDn, eLpNorm_fourierL2 hb] at l2
  have hpt : ∀ ξ, |‖A ξ‖ ^ 2 / jbr ξ - ‖B ξ‖ ^ 2 / jbr ξ| ≤
      ‖A ξ - B ξ‖ * ‖A ξ‖ + ‖A ξ - B ξ‖ * ‖B ξ‖ := by
    intro ξ
    have hj := one_le_jbr ξ
    have h1 : |‖A ξ‖ - ‖B ξ‖| ≤ ‖A ξ - B ξ‖ := abs_norm_sub_norm_le _ _
    have e : ‖A ξ‖ ^ 2 / jbr ξ - ‖B ξ‖ ^ 2 / jbr ξ =
        (‖A ξ‖ - ‖B ξ‖) * (‖A ξ‖ + ‖B ξ‖) / jbr ξ := by ring
    rw [e, abs_div, abs_of_pos (jbr_pos ξ), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
      ‖A ξ‖ + ‖B ξ‖)]
    refine (div_le_self (by positivity) hj).trans ?_
    calc |‖A ξ‖ - ‖B ξ‖| * (‖A ξ‖ + ‖B ξ‖) ≤ ‖A ξ - B ξ‖ * (‖A ξ‖ + ‖B ξ‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  unfold hNegHalfSq
  rw [← integral_sub (integrable_div_jbr_of_memLp hA) (integrable_div_jbr_of_memLp hB)]
  refine (abs_integral_le_integral_abs).trans ?_
  have i3 : Integrable (fun ξ => ‖A ξ - B ξ‖ * ‖A ξ‖ + ‖A ξ - B ξ‖ * ‖B ξ‖) := i1.add i2
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => abs_nonneg _)
    i3 (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_add i1 i2]
  linarith

end HalfNorm


/-! ## Density: the `H^{-1/2}` bound on `L²` -/

section Density

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ] {w : P → ℝ} {c : P → E3}
  {u : E3 → ℂ}

theorem tendsto_hNegHalfSq (hu : MemLp u 2) {f : ℕ → 𝓢(E3, ℂ)}
    (hf : ∀ n, (eLpNorm (fun z => f n z - u z) 2 volume).toReal ≤ 1 / (n + 1)) :
    Tendsto (fun n => hNegHalfSq (f n)) atTop (𝓝 (hNegHalfSq u)) := by
  set nu := (eLpNorm u 2 volume).toReal
  have hnu : 0 ≤ nu := ENNReal.toReal_nonneg
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => (2 * nu + 1) * (1 / ((n : ℝ) + 1)))
    (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hlim0.const_mul (2 * nu + 1))
  have hfm : MemLp (f n : E3 → ℂ) 2 := (f n).memLp 2
  have h1 := abs_hNegHalfSq_sub_le hfm hu
  have hfn := toReal_eLpNorm_le_add hfm hu
  set d := (eLpNorm (fun z => f n z - u z) 2 volume).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdn1 : d ≤ 1 :=
    (hf n).trans (by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  calc d * ((eLpNorm (f n : E3 → ℂ) 2 volume).toReal + nu) ≤ d * (2 * nu + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hd0; linarith
    _ ≤ (1 / ((n : ℝ) + 1)) * (2 * nu + 1) := mul_le_mul_of_nonneg_right (hf n) (by positivity)
    _ = _ := by ring

theorem tendsto_pairing {φ : E3 → ℂ} (hφ : MemLp φ 2) (hu : MemLp u 2) {f : ℕ → 𝓢(E3, ℂ)}
    (hf : ∀ n, (eLpNorm (fun z => f n z - u z) 2 volume).toReal ≤ 1 / (n + 1)) :
    Tendsto (fun n => ∫ z, conj (φ z) * f n z) atTop (𝓝 (∫ z, conj (φ z) * u z)) := by
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  set nφ := (eLpNorm φ 2 volume).toReal
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => nφ * (1 / ((n : ℝ) + 1))) (fun n => norm_nonneg _)
    (fun n => ?_) (by simpa using hlim0.const_mul nφ)
  have hfm : MemLp (f n : E3 → ℂ) 2 := (f n).memLp 2
  have e : (∫ z, conj (φ z) * f n z) - ∫ z, conj (φ z) * u z =
      ∫ z, conj (φ z) * (f n z - u z) := by
    rw [← integral_sub (norm_integral_conj_mul_le hφ hfm).1 (norm_integral_conj_mul_le hφ hu).1]
    congr 1; funext z; ring
  rw [e]
  refine (norm_integral_conj_mul_le hφ (hfm.sub hu)).2.trans ?_
  exact mul_le_mul_of_nonneg_left (hf n) ENNReal.toReal_nonneg

theorem tendsto_lineForm_re (hw : Integrable w μ) (hc : Measurable c) (hu : MemLp u 2)
    {f : ℕ → 𝓢(E3, ℂ)}
    (hf : ∀ n, (eLpNorm (fun z => f n z - u z) 2 volume).toReal ≤ 1 / (n + 1)) :
    Tendsto (fun n => (lineForm μ w c (f n) (f n)).re) atTop (𝓝 (lineForm μ w c u u).re) := by
  set W := ∫ p, ‖w p‖ ∂μ
  set nu := (eLpNorm u 2 volume).toReal
  have hW : 0 ≤ W := integral_nonneg fun _ => norm_nonneg _
  have hnu : 0 ≤ nu := ENNReal.toReal_nonneg
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => W * (2 * nu + 1) * (1 / ((n : ℝ) + 1)))
    (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hlim0.const_mul (W * (2 * nu + 1)))
  have hfm : MemLp (f n : E3 → ℂ) 2 := (f n).memLp 2
  have hd : MemLp (fun z => f n z - u z) 2 := hfm.sub hu
  have e := lineForm_sub (μ := μ) hw hc hfm hu
  have hdn := hf n
  have hdn1 : (eLpNorm (fun z => f n z - u z) 2 volume).toReal ≤ 1 :=
    hdn.trans (by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hfn := toReal_eLpNorm_le_add hfm hu
  have h1 := norm_lineForm_le hw hc hd hfm
  have h2 := norm_lineForm_le hw hc hu hd
  have hsub : (f n : E3 → ℂ) - u = fun z => f n z - u z := rfl
  rw [hsub] at e
  calc ‖(lineForm μ w c (f n) (f n)).re - (lineForm μ w c u u).re‖
      ≤ ‖lineForm μ w c (f n) (f n) - lineForm μ w c u u‖ := by
        rw [← Complex.sub_re, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    _ ≤ ‖lineForm μ w c (fun z => f n z - u z) (f n)‖ +
          ‖lineForm μ w c u (fun z => f n z - u z)‖ := by rw [e]; exact norm_add_le _ _
    _ ≤ W * ((eLpNorm (fun z => f n z - u z) 2 volume).toReal * (2 * nu + 1)) := by
        set d := (eLpNorm (fun z => f n z - u z) 2 volume).toReal
        have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
        have k1 := mul_le_mul_of_nonneg_left hfn (mul_nonneg hW hd0)
        have k2 : W * d * d ≤ W * d * 1 := mul_le_mul_of_nonneg_left hdn1 (mul_nonneg hW hd0)
        have k3 : W * (d * (eLpNorm (f n : E3 → ℂ) 2 volume).toReal) =
            W * d * (eLpNorm (f n : E3 → ℂ) 2 volume).toReal := by ring
        have k4 : W * (nu * d) = W * d * nu := by ring
        nlinarith
    _ ≤ W * (2 * nu + 1) * (1 / ((n : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn
          (by positivity : (0 : ℝ) ≤ 2 * nu + 1)) hW
        linarith

/-- **Density for the `H^{-1/2}` bound.** `K ‖f‖²_{H^{-1/2}} ≤ Re ⟨f, N f⟩` for Schwartz `f`
implies it for every `u ∈ L²`. -/
theorem hNegHalf_le_of_forall_schwartz (hw : Integrable w μ) (hc : Measurable c) {K : ℝ}
    (h : ∀ f : 𝓢(E3, ℂ), K * hNegHalfSq f ≤ (lineForm μ w c f f).re) (hu : MemLp u 2) :
    K * hNegHalfSq u ≤ (lineForm μ w c u u).re := by
  obtain ⟨f, hf⟩ := exists_schwartz_seq hu
  exact le_of_tendsto_of_tendsto' ((tendsto_hNegHalfSq hu hf).const_mul K)
    (tendsto_lineForm_re hw hc hu hf) fun n => h (f n)

/-- **The pairing with an `H¹` test function is controlled by the `H^{-1/2}` norm, on `L²`.** -/
theorem norm_pairing_sq_le (φ : 𝓢(E3, ℂ)) (hu : MemLp u 2) :
    ‖∫ x, conj (φ x) * u x‖ ^ 2 ≤
      hNegHalfSq u * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
  obtain ⟨f, hf⟩ := exists_schwartz_seq hu
  refine le_of_tendsto_of_tendsto' ((tendsto_pairing (φ.memLp 2) hu hf).norm.pow 2)
    ((tendsto_hNegHalfSq hu hf).mul_const _) fun n => ?_
  rw [hNegHalfSq_schwartz]
  exact norm_integral_conj_mul_sq_le (f n) φ

end Density

/-! ## Frozen ellipticity in `H^{-1/2}`, on `L²` -/

/-- **Frozen ellipticity for every `u ∈ L²`.** The extension of `exists_launch_cutoff_elliptic`
(Schwartz `f`) to `L²`: `c ‖u‖²_{H^{-1/2}} ≤ Re ⟨u, N u⟩`
with `c = gaussConst α₀ / 2 / √(1 + |A|²)`,
for one cut-off `ψ`, all bendings `α₀ ≤ α ≤ α₁` and all frames `A`. -/
theorem exists_launch_cutoff_elliptic_L2 {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : E3 → ℂ),
        MemLp u 2 →
        gaussConst α₀ / 2 / √(1 + frobSq A) * hNegHalfSq u ≤
          (∫ z, conj (u z) * launchOp α ψ A u z).re := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun α hα A u hu => ?_⟩
  rw [← lineForm_launch]
  refine hNegHalf_le_of_forall_schwartz (integrable_launchWeight hα h1.continuous
    (fun l => (h2 l).1) (fun l => (h2 l).2)) (continuous_bentCurve hα.cont A).measurable
    (fun f => ?_) hu
  rw [lineForm_launch, hNegHalfSq_schwartz]
  exact h5 α hα A f


/-! ## The frozen data at a box centre -/

section Frozen

open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open scoped RealInnerProductSpace
open Matrix

variable (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)

/-- The `i`-th axis of the frame `O`, in the original coordinates. -/
def frameVec (O : E3 ≃ₗᵢ[ℝ] E3) (i : Fin 3) : E3 := O.symm (EuclideanSpace.single i 1)

/-- The Gram matrix of `g(z₀)` on the tangent plane `span (O⁻¹ e₀, O⁻¹ e₁)`. -/
def tanGram (O : E3 ≃ₗᵢ[ℝ] E3) (z₀ : E3) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g z₀ (frameVec O 0) (frameVec O 0), g z₀ (frameVec O 0) (frameVec O 1);
    g z₀ (frameVec O 1) (frameVec O 0), g z₀ (frameVec O 1) (frameVec O 1)]

/-- The upper-triangular inverse Cholesky factor of a `2 × 2` matrix: `Aᵀ G A = 1` when `G` is
symmetric positive definite (`cholInv_spec`). -/
def cholInv (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / √(G 0 0), -G 0 1 / (√(G 0 0) * √G.det); 0, √(G 0 0) / √G.det]

/-- **The frozen speed matrix** `A(z₀)`: `A (cos θ, sin θ)` is a `g(z₀)`-unit tangent vector in
the frame `O`. -/
def frozenA (O : E3 ≃ₗᵢ[ℝ] E3) (z₀ : E3) : Matrix (Fin 2) (Fin 2) ℝ := cholInv (tanGram g O z₀)

/-- The horizontal vector `O⁻¹ (A (x, y), 0)`. -/
def horizVec (O : E3 ≃ₗᵢ[ℝ] E3) (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : E3 :=
  (A 0 0 * x + A 0 1 * y) • frameVec O 0 + (A 1 0 * x + A 1 1 * y) • frameVec O 1

/-- The matrix of `g(z)` in the standard basis. -/
def gMat (z : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The Koszul form `K(v)(e_j)` on the standard basis. -/
def koszulVec (z v : E3) : Fin 3 → ℝ := fun j => koszulForm Dg z v (EuclideanSpace.single j 1)

/-- **The geodesic acceleration** `a = -g(z)⁻¹ K(v)`: the unique `a` with
`g(z)(a, w) + K(z, v)(w) = 0` for all `w` (`geoAcc_spec`, `eq_geoAcc`), i.e. `γ''(0)` for the
geodesic with `γ(0) = z`, `γ'(0) = v`. -/
def geoAcc (z v : E3) : E3 := WithLp.toLp 2 (-((gMat g z)⁻¹ *ᵥ koszulVec Dg z v))

/-- The bend `α = (‖v‖² + ⟪z + c, a⟫) / 2`, `a` the geodesic acceleration: half the second
derivative of the depth `(‖· + c‖² - ρ²) / 2` along the geodesic (`hasDerivAt_inner_geodesic`).
This is #1555's `bend c z v G₀` with `G₀ = a / 2`. -/
def bendAt (c z v : E3) : ℝ := (‖v‖ ^ 2 + ⟪z + c, geoAcc g Dg z v⟫) / 2

/-- The bend as a function of the horizontal coordinates `(x, y)`: a quadratic form in `(x, y)` once
`Dg(z₀)` is trilinear. `frozenBend θ = frozenBendQuad (cos θ, sin θ)`. -/
def frozenBendQuad (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (z₀ : E3) (q : ℝ × ℝ) : ℝ :=
  bendAt g Dg (d • x₀) z₀ (horizVec O (frozenA g O z₀) q.1 q.2)

/-- **The frozen bend** `α(z₀, θ)` of the cap depth along `g`-unit geodesics launched horizontally
in direction `θ` from the box centre `z₀`. -/
def frozenBend (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (z₀ : E3) (θ : ℝ) : ℝ :=
  frozenBendQuad g Dg O x₀ d z₀ (Real.cos θ, Real.sin θ)

/-- Pointwise hypotheses on the metric at the box centre: symmetric, `g ≥ c₀`, `Dg(z₀)` a bounded
trilinear form. -/
structure FrozenMetricAt (z₀ : E3) (c₀ M : ℝ) : Prop where
  pos : 0 < c₀
  M_nonneg : 0 ≤ M
  symm : ∀ u w, g z₀ u w = g z₀ w u
  lower : ∀ w, c₀ * ‖w‖ ^ 2 ≤ g z₀ w w
  trilin : ∃ T : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ, ∀ a b w, Dg z₀ a b w = T a b w
  deriv_bd : ∀ u v w, |Dg z₀ u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖

/-- **Strict `g`-convexity of the level of the depth at `z₀`**: the `g`-Hessian of the depth
`D = (‖· + c‖² - ρ²) / 2` is at least `κ g` on the Euclidean tangent plane of the level. The
Hessian along a geodesic is `‖v‖² + ⟪z₀ + c, γ''(0)⟫` (`hasDerivAt_inner_geodesic`). For `c = 0`
this is strict convexity of the sphere `S_{‖z₀‖}` for `g`. -/
def DLevelConvex (c z₀ : E3) (κ : ℝ) : Prop :=
  ∀ v, ⟪z₀ + c, v⟫ = 0 → κ * g z₀ v v ≤ ‖v‖ ^ 2 + ⟪z₀ + c, geoAcc g Dg z₀ v⟫

/-- The upper bend bound `(1 / c₀ + P · 3 M / (2 c₀²)) / 2`. -/
def bendUpper (c₀ M P : ℝ) : ℝ := (1 / c₀ + P * (3 * M / (2 * c₀ ^ 2))) / 2

variable {g Dg}

/-- A bilinear form in coordinates. -/
theorem bilin_eq_sum (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (u w : E3) :
    B u w = ∑ i, ∑ j, u i * w j *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hu : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
    simp
  have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
    simp
  calc B u w = ∑ i, u i * B (EuclideanSpace.single i 1) w := by
        conv_lhs => rw [hu]
        simp [map_sum, map_smul]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hw]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

theorem det_gMat_ne_zero {z₀ : E3} {c₀ M : ℝ} (hg : FrozenMetricAt g Dg z₀ c₀ M) :
    (gMat g z₀).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set w : E3 := WithLp.toLp 2 x
  have hgw : g z₀ w w = x ⬝ᵥ (gMat g z₀ *ᵥ x) := by
    rw [bilin_eq_sum]
    simp only [dotProduct, Matrix.mulVec, gMat, Finset.mul_sum, w]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hx, dotProduct_zero] at hgw
  have h1 := hg.lower w
  rw [hgw] at h1
  have h3 : w = 0 := by
    by_contra hw
    have := mul_pos hg.pos (pow_pos (norm_pos_iff.2 hw) 2)
    linarith
  apply hx0
  funext i
  have := congrArg (fun v : E3 => v i) h3
  simpa [w] using this

theorem gMat_symm {z₀ : E3} {c₀ M : ℝ} (hg : FrozenMetricAt g Dg z₀ c₀ M) (i j : Fin 3) :
    gMat g z₀ i j = gMat g z₀ j i := hg.symm _ _

/-- **The geodesic acceleration solves the geodesic equation at `z₀`.** -/
theorem geoAcc_spec {z₀ : E3} {c₀ M : ℝ} (hg : FrozenMetricAt g Dg z₀ c₀ M) (v w : E3) :
    g z₀ (geoAcc g Dg z₀ v) w + koszulForm Dg z₀ v w = 0 := by
  obtain ⟨T, hT⟩ := hg.trilin
  set G := gMat g z₀
  set k := koszulVec Dg z₀ v
  have hk : ∀ w : E3, koszulForm Dg z₀ v w = ∑ j, w j * k j := by
    intro w
    have e : ∀ w : E3, koszulForm Dg z₀ v w = ((T v).flip v - (1 / 2 : ℝ) • T v v) w := by
      intro w; simp [koszulForm, hT]
    have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
      simp
    rw [e]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, k, koszulVec, e]
  have hG : IsUnit G.det := isUnit_iff_ne_zero.2 (det_gMat_ne_zero hg)
  have hGa : G *ᵥ (-(G⁻¹ *ᵥ k)) = -k := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG,
      Matrix.one_mulVec]
  rw [bilin_eq_sum, hk]
  have e2 : ∀ j, ∑ i, (geoAcc g Dg z₀ v) i * G i j = -k j := by
    intro j
    have := congrFun hGa j
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [geoAcc, PiLp.toLp_apply, G, gMat_symm hg i j, Pi.neg_apply, Matrix.mulVec,
      dotProduct, k]
    ring
  have e3 : ∑ i, ∑ j, (geoAcc g Dg z₀ v) i * w j *
      g z₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ j, w j * ∑ i, (geoAcc g Dg z₀ v) i * G i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G, gMat]; ring
  rw [e3, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [e2 j]; ring

/-- **Uniqueness**: any `a` solving the geodesic equation at `z₀` is `geoAcc`. -/
theorem eq_geoAcc {z₀ : E3} {c₀ M : ℝ} (hg : FrozenMetricAt g Dg z₀ c₀ M) {v a : E3}
    (ha : ∀ w, g z₀ a w + koszulForm Dg z₀ v w = 0) : a = geoAcc g Dg z₀ v := by
  set b := a - geoAcc g Dg z₀ v
  have hb : g z₀ b b = 0 := by
    have h1 := ha b
    have h2 := geoAcc_spec hg v b
    simp only [b, map_sub, sub_apply] at h1 h2 ⊢
    linarith
  have h3 := hg.lower b
  rw [hb] at h3
  by_contra hne
  have := mul_pos hg.pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2)
  linarith

/-- **The bend is half the second derivative of the depth along the geodesic.** If `γ(0) = z₀`,
`γ'(0) = v` and `γ''(0) = a` solves the geodesic equation at `0`, then
`d/dt ⟪γ t + c, γ' t⟫ = 2 bendAt` at `t = 0`; and `⟪γ t + c, γ' t⟫` is the derivative of the
depth `(‖γ t + c‖² - ρ²) / 2`. -/
theorem hasDerivAt_inner_geodesic {z₀ : E3} {c₀ M : ℝ} (hg : FrozenMetricAt g Dg z₀ c₀ M)
    {γ γ' : ℝ → E3} {v a c : E3} (h0 : γ 0 = z₀) (h1 : γ' 0 = v) (hγ : HasDerivAt γ v 0)
    (hγ' : HasDerivAt γ' a 0) (hode : ∀ w, g z₀ a w + koszulForm Dg z₀ v w = 0) :
    HasDerivAt (fun t => ⟪γ t + c, γ' t⟫) (2 * bendAt g Dg c z₀ v) 0 := by
  have e := eq_geoAcc hg hode
  have := (hγ.add_const c).inner ℝ hγ'
  convert this using 1
  rw [h0, h1, bendAt, ← e, real_inner_self_eq_norm_sq]
  ring

theorem hasDerivAt_depth {γ : ℝ → E3} {v c : E3} {ρ t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => (‖γ s + c‖ ^ 2 - ρ ^ 2) / 2) ⟪γ t + c, v⟫ t := by
  have := ((hγ.add_const c).norm_sq).sub_const (ρ ^ 2) |>.div_const 2
  convert this using 1
  ring

end Frozen


/-! ## The frozen frame and the bend bounds -/

section FrozenBounds

open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open scoped RealInnerProductSpace
open Matrix

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {O : E3 ≃ₗᵢ[ℝ] E3} {z₀ x₀ : E3} {d c₀ M κ : ℝ}

theorem inner_frameVec (O : E3 ≃ₗᵢ[ℝ] E3) (i j : Fin 3) :
    ⟪frameVec O i, frameVec O j⟫ = if i = j then 1 else 0 := by
  unfold frameVec
  rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem norm_comb_sq (O : E3 ≃ₗᵢ[ℝ] E3) (X Y : ℝ) :
    ‖X • frameVec O 0 + Y • frameVec O 1‖ ^ 2 = X ^ 2 + Y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_frameVec]
  simp; ring

theorem g_comb (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (e₀ e₁ : E3) (X Y : ℝ) :
    B (X • e₀ + Y • e₁) (X • e₀ + Y • e₁) =
      X ^ 2 * B e₀ e₀ + X * Y * (B e₀ e₁ + B e₁ e₀) + Y ^ 2 * B e₁ e₁ := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The tangent axes of the frame are orthogonal to `z₀ + c`. -/
theorem inner_frameVec_of_frame {p : E3} (hO : O p = ‖p‖ • EuclideanSpace.single 2 1) (i : Fin 3)
    (hi : i ≠ 2) : ⟪p, frameVec O i⟫ = 0 := by
  unfold frameVec
  rw [← O.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hO, inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp [Ne.symm hi]

theorem inner_horizVec {p : E3} (hO : O p = ‖p‖ • EuclideanSpace.single 2 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ⟪p, horizVec O A x y⟫ = 0 := by
  unfold horizVec
  rw [inner_add_right, inner_smul_right, inner_smul_right,
    inner_frameVec_of_frame hO 0 (by decide), inner_frameVec_of_frame hO 1 (by decide)]
  ring

/-- The algebra behind `cholInv`. -/
theorem chol_identity {a b c p q x y : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hp : p ^ 2 = a)
    (hq : q ^ 2 = a * c - b ^ 2) :
    a * (1 / p * x + -b / (p * q) * y) ^ 2 +
        (1 / p * x + -b / (p * q) * y) * (0 * x + p / q * y) * (b + b) +
      c * (0 * x + p / q * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have hc : c = (q ^ 2 + b ^ 2) / p ^ 2 := by
    rw [eq_div_iff (by positivity)]; linear_combination c * hp - hq
  rw [hc, ← hp]
  field_simp
  ring

theorem tanGram_pos (hg : FrozenMetricAt g Dg z₀ c₀ M) :
    c₀ ≤ tanGram g O z₀ 0 0 ∧ 0 < (tanGram g O z₀).det ∧
      tanGram g O z₀ 1 0 = tanGram g O z₀ 0 1 := by
  have hn0 : ‖frameVec O 0‖ = 1 := by
    rw [frameVec, LinearIsometryEquiv.norm_map]; simp
  have h00 : c₀ ≤ tanGram g O z₀ 0 0 := by
    have := hg.lower (frameVec O 0); rw [hn0] at this; simpa [tanGram] using this
  have hsym : tanGram g O z₀ 1 0 = tanGram g O z₀ 0 1 := by simp [tanGram, hg.symm]
  refine ⟨h00, ?_, hsym⟩
  set a := tanGram g O z₀ 0 0
  set b := tanGram g O z₀ 0 1
  set c := tanGram g O z₀ 1 1
  have hw := hg.lower ((-b) • frameVec O 0 + a • frameVec O 1)
  rw [norm_comb_sq, g_comb] at hw
  have e1 : g z₀ (frameVec O 0) (frameVec O 0) = a := rfl
  have e2 : g z₀ (frameVec O 0) (frameVec O 1) = b := rfl
  have e3 : g z₀ (frameVec O 1) (frameVec O 0) = b := by
    rw [← hsym]; rfl
  have e4 : g z₀ (frameVec O 1) (frameVec O 1) = c := rfl
  rw [e1, e2, e3, e4] at hw
  have hdet : (tanGram g O z₀).det = a * c - b * b := by
    rw [Matrix.det_fin_two]; rw [hsym]
  rw [hdet]
  have ha : 0 < a := hg.pos.trans_le h00
  have hpos : 0 < c₀ * ((-b) ^ 2 + a ^ 2) := mul_pos hg.pos (by positivity)
  have : a * (a * c - b * b) ≥ c₀ * ((-b) ^ 2 + a ^ 2) := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hc]

/-- **The frozen speed matrix normalises the launches**: `g(z₀)(v, v) = x² + y²` for
`v = horizVec O (frozenA g O z₀) x y`; in particular `A (cos θ, sin θ)` is `g`-unit. -/
theorem g_horizVec_frozenA (hg : FrozenMetricAt g Dg z₀ c₀ M) (x y : ℝ) :
    g z₀ (horizVec O (frozenA g O z₀) x y) (horizVec O (frozenA g O z₀) x y) = x ^ 2 + y ^ 2 := by
  obtain ⟨h00, hdet, hsym⟩ := tanGram_pos (O := O) hg
  have ha : 0 < tanGram g O z₀ 0 0 := hg.pos.trans_le h00
  unfold horizVec
  rw [g_comb]
  have hdet' : (tanGram g O z₀).det =
      tanGram g O z₀ 0 0 * tanGram g O z₀ 1 1 - tanGram g O z₀ 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsym]; ring
  have := chol_identity (x := x) (y := y) (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hdet)
    (Real.sq_sqrt ha.le) ((Real.sq_sqrt hdet.le).trans hdet')
  have e3 : g z₀ (frameVec O 1) (frameVec O 0) = tanGram g O z₀ 0 1 := by
    rw [← hsym]; rfl
  simp only [frozenA, cholInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this ⊢
  rw [e3]
  convert this using 2 <;> simp [tanGram] <;> ring


theorem continuous_bendAt (hg : FrozenMetricAt g Dg z₀ c₀ M) (c : E3) :
    Continuous (bendAt g Dg c z₀) := by
  obtain ⟨T, hT⟩ := hg.trilin
  have hk : Continuous (koszulVec Dg z₀) := by
    have e : koszulVec Dg z₀ = fun v j =>
        T v (EuclideanSpace.single j 1) v - 1 / 2 * T v v (EuclideanSpace.single j 1) := by
      funext v j; simp [koszulVec, koszulForm, hT]
    rw [e]
    refine continuous_pi fun j => ?_
    fun_prop
  have ha : Continuous (geoAcc g Dg z₀) :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_const.matrix_mulVec hk).neg)
  unfold bendAt
  fun_prop

/-- `‖v‖² ≤ 1 / c₀` and `‖a‖ ≤ 3 M / (2 c₀²)` for a `g`-unit `v` and its geodesic acceleration. -/
theorem norm_geoAcc_le (hg : FrozenMetricAt g Dg z₀ c₀ M) {v : E3} (hv : g z₀ v v = 1) :
    ‖v‖ ^ 2 ≤ 1 / c₀ ∧ ‖geoAcc g Dg z₀ v‖ ≤ 3 * M / (2 * c₀ ^ 2) := by
  have hc := hg.pos
  have h1 : ‖v‖ ^ 2 ≤ 1 / c₀ := by
    rw [le_div_iff₀ hc]; have := hg.lower v; rw [hv] at this; linarith
  refine ⟨h1, ?_⟩
  set a := geoAcc g Dg z₀ v
  have hs := geoAcc_spec hg v a
  have hk : |koszulForm Dg z₀ v a| ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖a‖ := by
    unfold koszulForm
    have b1 := hg.deriv_bd v a v
    have b2 := hg.deriv_bd v v a
    calc |Dg z₀ v a v - 1 / 2 * Dg z₀ v v a| ≤ |Dg z₀ v a v| + 1 / 2 * |Dg z₀ v v a| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ M * ‖v‖ * ‖a‖ * ‖v‖ + 1 / 2 * (M * ‖v‖ * ‖v‖ * ‖a‖) := by gcongr
      _ = _ := by ring
  have hl := hg.lower a
  have hga : c₀ * ‖a‖ ^ 2 ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖a‖ := by
    have : g z₀ a a = -koszulForm Dg z₀ v a := by linarith
    rw [this] at hl
    exact hl.trans ((neg_le_abs _).trans hk)
  rcases (norm_nonneg a).eq_or_lt with h0 | hpos
  · rw [← h0]; have := hg.M_nonneg; positivity
  · have h2 : c₀ * ‖a‖ ≤ 3 / 2 * M * ‖v‖ ^ 2 := by
      have := hga; rw [sq] at this; nlinarith
    have h3 : 3 / 2 * M * ‖v‖ ^ 2 ≤ 3 / 2 * M * (1 / c₀) :=
      mul_le_mul_of_nonneg_left h1 (by have := hg.M_nonneg; positivity)
    rw [le_div_iff₀ (by positivity)]
    have : c₀ * ‖a‖ * c₀ ≤ 3 / 2 * M * (1 / c₀) * c₀ :=
      mul_le_mul_of_nonneg_right (h2.trans h3) hc.le
    have e : 3 / 2 * M * (1 / c₀) * c₀ = 3 / 2 * M := by field_simp
    nlinarith

theorem bendUpper_mono {c₀ M P P' : ℝ} (hc : 0 < c₀) (hM : 0 ≤ M) (h : P ≤ P') :
    bendUpper c₀ M P ≤ bendUpper c₀ M P' := by
  unfold bendUpper
  have : P * (3 * M / (2 * c₀ ^ 2)) ≤ P' * (3 * M / (2 * c₀ ^ 2)) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  linarith

/-- **Strict convexity of the depth levels gives the bend bounds.** With the frame `O` at the box
centre, `κ/2 ≤ α(z₀, θ) ≤ bendUpper c₀ M ‖z₀ + d x₀‖`, and `α` is continuous: `BendBounds`. -/
theorem bendBounds_frozenBend (hg : FrozenMetricAt g Dg z₀ c₀ M)
    (hO : O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1) (hκ : 0 < κ)
    (hconv : DLevelConvex g Dg (d • x₀) z₀ κ) :
    BendBounds (κ / 2) (bendUpper c₀ M ‖z₀ + d • x₀‖) (frozenBend g Dg O x₀ d z₀) := by
  have hunit : ∀ θ, g z₀ (horizVec O (frozenA g O z₀) (Real.cos θ) (Real.sin θ))
      (horizVec O (frozenA g O z₀) (Real.cos θ) (Real.sin θ)) = 1 := fun θ => by
    rw [g_horizVec_frozenA hg]; exact Real.cos_sq_add_sin_sq θ
  refine ⟨by positivity, ?_, fun θ => ?_, fun θ => ?_⟩
  · have hv : Continuous fun θ : ℝ => horizVec O (frozenA g O z₀) (Real.cos θ) (Real.sin θ) := by
      unfold horizVec; fun_prop
    exact (continuous_bendAt hg (d • x₀)).comp hv
  · have h := hconv _ (inner_horizVec hO (frozenA g O z₀) (Real.cos θ) (Real.sin θ))
    rw [hunit θ, mul_one] at h
    simp only [frozenBend, frozenBendQuad, bendAt]
    linarith
  · obtain ⟨h1, h2⟩ := norm_geoAcc_le hg (hunit θ)
    simp only [frozenBend, frozenBendQuad, bendAt, bendUpper]
    have h3 := real_inner_le_norm (z₀ + d • x₀)
      (geoAcc g Dg z₀ (horizVec O (frozenA g O z₀) (Real.cos θ) (Real.sin θ)))
    have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z₀ + d • x₀))
    linarith

end FrozenBounds


/-! ## The box remainder and the model step -/

section Model

/-- **The interface for R2 (Schwartz form, agreed with R2's owner).** The box form `Q`, written
on the scaled conjugated profile `u`, differs from the frozen model `⟨u, N u⟩` by at most `ε`
times the `H^{-1/2}` norm of `u`, with the same `𝓕` and weight as `launchOp_elliptic`.
It is a HYPOTHESIS here; R2 is to prove it with `ε = O(M √h · poly S)`. -/
def BoxRemainderBound (Q : 𝓢(E3, ℂ) → ℝ) (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : ℝ) : Prop :=
  ∀ u : 𝓢(E3, ℂ), |Q u - (∫ z, conj (u z) * launchOp α ψ A u z).re| ≤
    ε * ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)

/-- The coercivity constant of the frozen model, `gaussConst α₀ / 2 / √(1 + |A|²)`. -/
def modelConst (α₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := gaussConst α₀ / 2 / √(1 + frobSq A)

theorem modelConst_pos {α₀ : ℝ} (h : 0 < α₀) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < modelConst α₀ A := by
  have : 0 ≤ frobSq A := by unfold frobSq; positivity
  unfold modelConst; have := gaussConst_pos h; positivity

/-- Abstract absorption: `c X ≤ N` and `|q - N| ≤ ε X` with `ε ≤ c / 2` give `(c / 2) X ≤ q`. -/
theorem absorb {c ε X N q : ℝ} (hX : 0 ≤ X) (hN : c * X ≤ N) (hR : |q - N| ≤ ε * X)
    (hε : ε ≤ c / 2) : c / 2 * X ≤ q := by
  have h1 := neg_abs_le (q - N)
  have h2 : ε * X ≤ c / 2 * X := mul_le_mul_of_nonneg_right hε hX
  linarith

/-- **The model step, Schwartz form (R1 headline 1).** From `BendBounds`, the cut-off conditions of
`launchOp_elliptic` and `BoxRemainderBound` with `ε ≤ modelConst α₀ A / 2`:
`(modelConst α₀ A / 2) ‖u‖²_{H^{-1/2}} ≤ Q u` for every Schwartz `u`. No `L²` error term. -/
theorem box_coercive_of_remainder {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {Q : 𝓢(E3, ℂ) → ℝ} {ε : ℝ} (hQ : BoxRemainderBound Q α ψ A ε)
    (hε : ε ≤ modelConst α₀ A / 2) (u : 𝓢(E3, ℂ)) :
    modelConst α₀ A / 2 * ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤ Q u :=
  absorb (integral_nonneg fun ξ => by positivity) (launchOp_elliptic hα h hS hsmall A u) (hQ u) hε

/-- **The same with the cut-off chosen once** for all bendings `α₀ ≤ α ≤ α₁` and frames. -/
theorem exists_box_coercive_of_remainder {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : 𝓢(E3, ℂ) → ℝ)
        (ε : ℝ), BoxRemainderBound Q α ψ A ε → ε ≤ modelConst α₀ A / 2 → ∀ u : 𝓢(E3, ℂ),
          modelConst α₀ A / 2 * ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤ Q u := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  exact ⟨ψ, h1, h2, h3, h4, fun α hα A Q ε hQ hε u =>
    absorb (integral_nonneg fun ξ => by positivity) (h5 α hα A u) (hQ u) hε⟩

open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

/-- A box function: measurable, bounded, supported in `‖z‖ ≤ ‖x₀‖`, in the box of `InBox`. -/
def BoxFun (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d h M ρ₁ : ℝ) (F : E3 → ℝ) : Prop :=
  Measurable F ∧ (∃ m, ∀ z, |F z| ≤ m) ∧ (∀ z, ‖x₀‖ < ‖z‖ → F z = 0) ∧ InBox O x₀ d h M ρ₁ F

/-- The scaled conjugated profile of a box function (`scaled ∘ framed` of #1589), as a complex
function. -/
def boxU (h c : ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (F : E3 → ℝ) : E3 → ℂ :=
  fun ζ => (scaled h c (framed O x₀ d F) ζ : ℂ)

theorem memLp_boxU {O : E3 ≃ₗᵢ[ℝ] E3} {x₀ : E3} {d h c M ρ₁ : ℝ} {F : E3 → ℝ} (hh : 0 < h)
    (hd : 0 ≤ d) (hρ₁ : 0 < ρ₁) (hM : 0 ≤ M) (hF : BoxFun O x₀ d h M ρ₁ F) :
    MemLp (boxU h c O x₀ d F) 2 := by
  obtain ⟨hFm, ⟨m, hm⟩, hsupp, hb⟩ := hF
  exact memLp_scaled (c := c) (r := ‖x₀‖) hFm hh hρ₁ hM hb hsupp rfl hd hm

/-- **The interface for actual box functions (`L²` form).** Like `BoxRemainderBound`, but for the
box functions themselves (bounded measurable, not Schwartz), with `Q` the unscaled form and the
`L²` Fourier transform in the `H^{-1/2}` norm. A HYPOTHESIS here. -/
def BoxRemainderBoundL2 (Q : (E3 → ℝ) → ℝ) (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d h c M ρ₁ ε : ℝ) : Prop :=
  ∀ F, BoxFun O x₀ d h M ρ₁ F →
    |(h ^ 3)⁻¹ * Q F - (∫ ζ, conj (boxU h c O x₀ d F ζ) *
        launchOp α ψ A (boxU h c O x₀ d F) ζ).re| ≤ ε * hNegHalfSq (boxU h c O x₀ d F)

/-- **The model step for box functions (R1 headline 2).** One cut-off for all bendings
`α₀ ≤ α ≤ α₁` and frames. If the box form `Q` is within `ε ≤ modelConst α₀ A / 2` of the frozen
model in `H^{-1/2}` (`BoxRemainderBoundL2`), then for every box function `F`, with
`u = scaled h c (framed O x₀ d F)`:
`(modelConst α₀ A / 2) ‖u‖²_{H^{-1/2}} ≤ h⁻³ Q F`, and the same in the norm dual to `H¹`. -/
theorem exists_box_coercive_of_remainder_L2 {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q : (E3 → ℝ) → ℝ)
        (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d h c M ρ₁ ε : ℝ), 0 < h → 0 ≤ d → 0 < ρ₁ → 0 ≤ M →
        BoxRemainderBoundL2 Q α ψ A O x₀ d h c M ρ₁ ε → ε ≤ modelConst α₀ A / 2 →
        ∀ F, BoxFun O x₀ d h M ρ₁ F →
          modelConst α₀ A / 2 * hNegHalfSq (boxU h c O x₀ d F) ≤ (h ^ 3)⁻¹ * Q F ∧
          ∀ φ : 𝓢(E3, ℂ), modelConst α₀ A / 2 * ‖∫ ζ, conj (φ ζ) * boxU h c O x₀ d F ζ‖ ^ 2 ≤
            ((∫ ζ, ‖φ ζ‖ ^ 2) + ∫ ζ, ‖fderiv ℝ φ ζ‖ ^ 2) * ((h ^ 3)⁻¹ * Q F) := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic_L2 hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun α hα A Q O x₀ d h c M ρ₁ ε hh hd hρ₁ hM hQ hε F hF => ?_⟩
  have hu := memLp_boxU (c := c) hh hd hρ₁ hM hF
  have key := absorb (hNegHalfSq_nonneg _) (h5 α hα A _ hu) (hQ F hF) hε
  refine ⟨key, fun φ => ?_⟩
  have hp := norm_pairing_sq_le φ hu
  have hc := modelConst_pos hα₀ A
  have hH : 0 ≤ (∫ ζ, ‖φ ζ‖ ^ 2) + ∫ ζ, ‖fderiv ℝ φ ζ‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  calc modelConst α₀ A / 2 * ‖∫ ζ, conj (φ ζ) * boxU h c O x₀ d F ζ‖ ^ 2
      ≤ modelConst α₀ A / 2 * (hNegHalfSq (boxU h c O x₀ d F) *
          ((∫ ζ, ‖φ ζ‖ ^ 2) + ∫ ζ, ‖fderiv ℝ φ ζ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ((∫ ζ, ‖φ ζ‖ ^ 2) + ∫ ζ, ‖fderiv ℝ φ ζ‖ ^ 2) *
          (modelConst α₀ A / 2 * hNegHalfSq (boxU h c O x₀ d F)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hH

/-! ### The frozen curved instance -/

/-- **The frozen curved model step (R1 headline 3).** Fix `c₀, M, κ > 0` and a bound `P` on
`‖z₀ + d x₀‖`. There is one cut-off `ψ` such that at every box centre `z₀` where the metric
satisfies `FrozenMetricAt` and the depth level is strictly `g`-convex (`DLevelConvex κ`), with the
frame `O` at `z₀`, the frozen model `launchOp (frozenBend …) ψ (frozenA …)` absorbs every box
remainder `ε ≤ modelConst (κ/2) (frozenA …) / 2` (`BoxRemainderBound`, a hypothesis). -/
theorem exists_frozen_box_coercive {c₀ M κ P : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hκP : κ / 2 ≤ bendUpper c₀ M P) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (O : E3 ≃ₗᵢ[ℝ] E3)
        (x₀ : E3) (d : ℝ) (z₀ : E3), FrozenMetricAt g Dg z₀ c₀ M →
        O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 →
        DLevelConvex g Dg (d • x₀) z₀ κ → ‖z₀ + d • x₀‖ ≤ P →
        ∀ (Q : 𝓢(E3, ℂ) → ℝ) (ε : ℝ),
          BoxRemainderBound Q (frozenBend g Dg O x₀ d z₀) ψ (frozenA g O z₀) ε →
          ε ≤ modelConst (κ / 2) (frozenA g O z₀) / 2 → ∀ u : 𝓢(E3, ℂ),
            modelConst (κ / 2) (frozenA g O z₀) / 2 *
              ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤ Q u := by
  obtain ⟨S₀, hS₀⟩ := exists_box_coercive_of_remainder (half_pos hκ) hκP
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun g Dg O x₀ d z₀ hg hO hconv hP Q ε hQ hε u => ?_⟩
  have hb := bendBounds_frozenBend hg hO hκ hconv
  have hb' : BendBounds (κ / 2) (bendUpper c₀ M P) (frozenBend g Dg O x₀ d z₀) :=
    ⟨hb.pos, hb.cont, hb.lo, fun θ => (hb.hi θ).trans (bendUpper_mono hc₀ hM hP)⟩
  exact h5 _ hb' _ Q ε hQ hε u

end Model


/-! ## The global chart -/

section GlobalChart

open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open scoped RealInnerProductSpace
open Matrix

/-- The matrix of the horizontal frame `(x, y) ↦ horizVec O A x y` in the tangential coordinates
`(p₀, p₁)` of the global frame `O₀`. -/
def chartFrame (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![O₀ (horizVec O A 1 0) 0, O₀ (horizVec O A 0 1) 0;
    O₀ (horizVec O A 1 0) 1, O₀ (horizVec O A 0 1) 1]

variable (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) in
/-- **The frozen frame in the global chart**: `A_j` of the global-chart interface. The local frame
`O` at the centre `z₀` only parametrises the tangent plane of the depth level; `globalA (x, y)` is
the tangential `O₀`-part of the `g(z₀)`-unit tangent vector `horizVec O (frozenA g O z₀) x y`. -/
def globalA (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (z₀ : E3) : Matrix (Fin 2) (Fin 2) ℝ :=
  chartFrame O₀ O (frozenA g O z₀)

/-- The constant of the global-chart box bound: uniform over centres and frames. -/
def globalConst (κ c₀ : ℝ) : ℝ := gaussConst (κ / 2) / 2 / √(1 + 2 / c₀)

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {O₀ O : E3 ≃ₗᵢ[ℝ] E3} {x₀ z₀ : E3} {d c₀ M : ℝ}

theorem horizVec_eq (O : E3 ≃ₗᵢ[ℝ] E3) (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    horizVec O A x y = x • horizVec O A 1 0 + y • horizVec O A 0 1 := by
  simp only [horizVec, mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul]
  module

/-- `chartFrame` is the tangential `O₀`-part of the horizontal frame. -/
theorem chartFrame_mulVec (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    chartFrame O₀ O A 0 0 * x + chartFrame O₀ O A 0 1 * y = O₀ (horizVec O A x y) 0 ∧
      chartFrame O₀ O A 1 0 * x + chartFrame O₀ O A 1 1 * y = O₀ (horizVec O A x y) 1 := by
  rw [horizVec_eq O A x y]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, chartFrame,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor <;> ring

theorem sq_add_sq_le_norm_sq (w : E3) : w 0 ^ 2 + w 1 ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (w 2)]

theorem frobSq_chartFrame_le (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq (chartFrame O₀ O A) ≤ ‖horizVec O A 1 0‖ ^ 2 + ‖horizVec O A 0 1‖ ^ 2 := by
  have h1 := sq_add_sq_le_norm_sq (O₀ (horizVec O A 1 0))
  have h2 := sq_add_sq_le_norm_sq (O₀ (horizVec O A 0 1))
  rw [LinearIsometryEquiv.norm_map] at h1 h2
  simp only [frobSq, chartFrame, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linarith

/-- **The global frame is bounded by the metric alone**: `|A_j|² ≤ 2 / c₀` at every centre, for
every global frame `O₀` and local frame `O`. -/
theorem frobSq_globalA_le (hg : FrozenMetricAt g Dg z₀ c₀ M) :
    frobSq (globalA g O₀ O z₀) ≤ 2 / c₀ := by
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      ‖horizVec O (frozenA g O z₀) x y‖ ^ 2 ≤ 1 / c₀ := by
    intro x y hxy
    have h := hg.lower (horizVec O (frozenA g O z₀) x y)
    rw [g_horizVec_frozenA hg, hxy] at h
    rw [le_div_iff₀ hg.pos]; linarith
  have h1 := key 1 0 (by norm_num)
  have h2 := key 0 1 (by norm_num)
  calc frobSq (globalA g O₀ O z₀) ≤ _ := frobSq_chartFrame_le O₀ O _
    _ ≤ 1 / c₀ + 1 / c₀ := add_le_add h1 h2
    _ = 2 / c₀ := by ring

theorem globalConst_pos {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀) : 0 < globalConst κ c₀ := by
  unfold globalConst; have := gaussConst_pos (half_pos hκ); positivity

theorem globalConst_le_modelConst {κ c₀ : ℝ} (hκ : 0 < κ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : frobSq A ≤ 2 / c₀) : globalConst κ c₀ ≤ modelConst (κ / 2) A := by
  have hF : 0 ≤ frobSq A := by unfold frobSq; positivity
  have := gaussConst_pos (half_pos hκ)
  unfold globalConst modelConst
  gcongr

/-- **The global-chart box bound (R1 headline 4, Schwartz form).** One cut-off `ψ` and one constant
`globalConst κ c₀` for every box centre `z₀` and every global frame `O₀`: at a centre where the
metric satisfies `FrozenMetricAt` and the depth level is strictly `g`-convex, the frozen model in
the global chart, `launchOp (frozenBend …) ψ (globalA g O₀ O z₀)`, absorbs every remainder
`ε ≤ globalConst κ c₀ / 2` (`BoxRemainderBound`, a HYPOTHESIS). -/
theorem exists_frozen_box_coercive_global {c₀ M κ P : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hκ : 0 < κ) (hκP : κ / 2 ≤ bendUpper c₀ M P) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
        (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (z₀ : E3), FrozenMetricAt g Dg z₀ c₀ M →
        O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 →
        DLevelConvex g Dg (d • x₀) z₀ κ → ‖z₀ + d • x₀‖ ≤ P →
        ∀ (Q : 𝓢(E3, ℂ) → ℝ) (ε : ℝ),
          BoxRemainderBound Q (frozenBend g Dg O x₀ d z₀) ψ (globalA g O₀ O z₀) ε →
          ε ≤ globalConst κ c₀ / 2 → ∀ u : 𝓢(E3, ℂ),
            globalConst κ c₀ / 2 * ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤ Q u := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic (half_pos hκ) hκP
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun g Dg O₀ O x₀ d z₀ hg hO hconv hP Q ε hQ hε u => ?_⟩
  have hb := bendBounds_frozenBend hg hO hκ hconv
  have hb' : BendBounds (κ / 2) (bendUpper c₀ M P) (frozenBend g Dg O x₀ d z₀) :=
    ⟨hb.pos, hb.cont, hb.lo, fun θ => (hb.hi θ).trans (bendUpper_mono hc₀ hM hP)⟩
  have hX : 0 ≤ ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) :=
    integral_nonneg fun ξ => by positivity
  have hle := globalConst_le_modelConst (c₀ := c₀) hκ (frobSq_globalA_le (O₀ := O₀) (O := O) hg)
  exact absorb hX ((mul_le_mul_of_nonneg_right hle hX).trans (h5 _ hb' _ u)) (hQ u) hε

/-- **The box interface in the global chart (`L²` form).** For the box functions `F` of a class
`𝓑` (e.g. `χ_j G`), the box form `Q` is within `ε` of the frozen model at the box centre, both on
the profile `u = scaled h c (framed O₀ x₀ d F)` in the ONE global chart of the pole frame `O₀`.
A HYPOTHESIS here. -/
def BoxRemainderBoundOn (𝓑 : (E3 → ℝ) → Prop) (Q : (E3 → ℝ) → ℝ) (α ψ : ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (O₀ : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d h c ε : ℝ) : Prop :=
  ∀ F, 𝓑 F →
    |(h ^ 3)⁻¹ * Q F - (∫ ζ, conj (boxU h c O₀ x₀ d F ζ) *
        launchOp α ψ A (boxU h c O₀ x₀ d F) ζ).re| ≤ ε * hNegHalfSq (boxU h c O₀ x₀ d F)

/-- **The global-chart box bound for box functions (R1 headline 5, `hbox`).** One cut-off and one
constant `globalConst κ c₀` for every centre `z₀`, every global frame `O₀` and every class `𝓑`:
if the box form is within `ε ≤ globalConst κ c₀ / 2` of the frozen model at `z₀` written with
`globalA` (`BoxRemainderBoundOn`, a HYPOTHESIS), then
`globalConst κ c₀ / 2 · ‖u‖²_{H^{-1/2}} ≤ h⁻³ Q F` for every `F ∈ 𝓑` that is a box function
(`BoxFun`: `Mb` only needs `Mb² h ≥` the tangential extent of the support, about `θ_j² r²` at a
box at angle `θ_j`; no constant depends on `Mb`, so off-pole boxes are included). -/
theorem exists_frozen_box_coercive_global_L2 {c₀ M κ P : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hκ : 0 < κ) (hκP : κ / 2 ≤ bendUpper c₀ M P) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
        (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (z₀ : E3), FrozenMetricAt g Dg z₀ c₀ M →
        O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 →
        DLevelConvex g Dg (d • x₀) z₀ κ → ‖z₀ + d • x₀‖ ≤ P →
        ∀ (𝓑 : (E3 → ℝ) → Prop) (Q : (E3 → ℝ) → ℝ) (h c Mb ρ₁ ε : ℝ),
          0 < h → 0 ≤ d → 0 < ρ₁ → 0 ≤ Mb →
          BoxRemainderBoundOn 𝓑 Q (frozenBend g Dg O x₀ d z₀) ψ (globalA g O₀ O z₀) O₀ x₀ d h c ε →
          ε ≤ globalConst κ c₀ / 2 → ∀ F, 𝓑 F → BoxFun O₀ x₀ d h Mb ρ₁ F →
            globalConst κ c₀ / 2 * hNegHalfSq (boxU h c O₀ x₀ d F) ≤ (h ^ 3)⁻¹ * Q F := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic_L2 (half_pos hκ) hκP
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun g Dg O₀ O x₀ d z₀ hg hO hconv hP 𝓑 Q h c Mb ρ₁ ε hh hd hρ₁ hMb
    hQ hε F h𝓑 hF => ?_⟩
  have hb := bendBounds_frozenBend hg hO hκ hconv
  have hb' : BendBounds (κ / 2) (bendUpper c₀ M P) (frozenBend g Dg O x₀ d z₀) :=
    ⟨hb.pos, hb.cont, hb.lo, fun θ => (hb.hi θ).trans (bendUpper_mono hc₀ hM hP)⟩
  have hu := memLp_boxU (c := c) hh hd hρ₁ hMb hF
  have hX := hNegHalfSq_nonneg (boxU h c O₀ x₀ d F)
  have hle := globalConst_le_modelConst (c₀ := c₀) hκ (frobSq_globalA_le (O₀ := O₀) (O := O) hg)
  exact absorb hX ((mul_le_mul_of_nonneg_right hle hX).trans (h5 _ hb' _ _ hu)) (hQ F h𝓑) hε

/-- **A straight chord in the global chart** (`chart` of #1589): `p + √h τ w` with `‖w‖ = 1` is
`chart p + τ (w₀, w₁, 0) + (l τ + τ² / 2) e₂` with slope `l = ⟪p, w⟫ / √h`, at every centre `p`,
on or off the pole. -/
theorem chart_chord {h c : ℝ} (hh : 0 < h) (p w : E3) (hw : ‖w‖ = 1) (τ : ℝ) :
    chart h c (p + (√h * τ) • w) = chart h c p + τ • !₂[w 0, w 1, 0] +
      (⟪p, w⟫ / √h * τ + τ ^ 2 / 2) • EuclideanSpace.single 2 1 := by
  have hs : √h ^ 2 = h := Real.sq_sqrt hh.le
  have hs0 : √h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
  have hn : ‖p + (√h * τ) • w‖ ^ 2 = ‖p‖ ^ 2 + 2 * (√h * τ) * ⟪p, w⟫ + (√h * τ) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_right, hw, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  ext i
  fin_cases i
  · simp [chart]; field_simp
  · simp [chart]; field_simp
  · simp only [chart, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hn]
    simp
    field_simp
    linear_combination (2 * τ * ⟪p, w⟫ + √h * τ ^ 2) * hs

end GlobalChart


/-! ## The Euclidean instance -/

section Euclid

open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open scoped RealInnerProductSpace
open Matrix

variable {O : E3 ≃ₗᵢ[ℝ] E3} {z₀ x₀ : E3} {d : ℝ}

theorem frozenMetricAt_euclid (z₀ : E3) : FrozenMetricAt euclidG euclidDg z₀ 1 0 where
  pos := one_pos
  M_nonneg := le_rfl
  symm u w := real_inner_comm w u
  lower w := by
    change 1 * ‖w‖ ^ 2 ≤ inner ℝ w w; rw [real_inner_self_eq_norm_sq, one_mul]
  trilin := ⟨0, fun a b w => by simp [euclidDg]⟩
  deriv_bd u v w := by simp [euclidDg]

theorem geoAcc_euclid (z v : E3) : geoAcc euclidG euclidDg z v = 0 := by
  have hk : koszulVec euclidDg z v = 0 := by
    funext j
    simp [koszulVec, MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D.koszulForm,
      euclidDg]
  simp [geoAcc, hk]

theorem tanGram_euclid (O : E3 ≃ₗᵢ[ℝ] E3) (z₀ : E3) : tanGram euclidG O z₀ = 1 := by
  have e : ∀ i j, euclidG z₀ (frameVec O i) (frameVec O j) = if i = j then 1 else 0 :=
    fun i j => inner_frameVec O i j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tanGram, e]

/-- For the Euclidean metric the frozen speed matrix is the identity. -/
theorem frozenA_euclid (O : E3 ≃ₗᵢ[ℝ] E3) (z₀ : E3) : frozenA euclidG O z₀ = 1 := by
  rw [frozenA, tanGram_euclid]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cholInv]

/-- **For the Euclidean metric the frozen bend is `1/2`**, the bend of `bentCurve_half`. -/
theorem frozenBend_euclid (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (z₀ : E3) :
    frozenBend euclidG euclidDg O x₀ d z₀ = fun _ => 1 / 2 := by
  funext θ
  simp only [frozenBend, frozenBendQuad, bendAt, geoAcc_euclid, inner_zero_right, add_zero,
    frozenA_euclid, horizVec]
  have := norm_comb_sq O (Real.cos θ) (Real.sin θ)
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, zero_add]
  rw [this, Real.cos_sq_add_sin_sq]

theorem dLevelConvex_euclid (c z₀ : E3) : DLevelConvex euclidG euclidDg c z₀ 1 := by
  intro v _
  rw [geoAcc_euclid, inner_zero_right, add_zero, one_mul]
  change inner ℝ v v ≤ ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

end Euclid

section EuclidChord

open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open scoped RealInnerProductSpace

/-- **The Euclidean check in the global chart, at any centre.** The unit chord from the centre
`p = O₀ (z₀ + d x₀)` in the frozen direction `θ` (horizontal: `l = 0` when `O` is a frame at the
centre) is, in the ONE chart of `O₀`, exactly the launch curve
`chart p + τ (globalA (cos θ, sin θ), 0) + (l τ + α τ²) e₂` with bend `α = frozenBend … θ = 1/2`
and frame `globalA euclidG O₀ O z₀`. Exact for horizontal launches only: a launch of slope `l`
has the tangential frame tilted by `O(√h · l · θ_j)` off the pole (see the module doc), a
remainder term. -/
theorem chart_chord_euclid {h c : ℝ} (hh : 0 < h) (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ)
    (z₀ : E3) (θ τ : ℝ) :
    chart h c (O₀ (z₀ + d • x₀) +
        (√h * τ) • O₀ (horizVec O (frozenA euclidG O z₀) (Real.cos θ) (Real.sin θ))) =
      chart h c (O₀ (z₀ + d • x₀)) +
        τ • !₂[globalA euclidG O₀ O z₀ 0 0 * Real.cos θ + globalA euclidG O₀ O z₀ 0 1 * Real.sin θ,
          globalA euclidG O₀ O z₀ 1 0 * Real.cos θ + globalA euclidG O₀ O z₀ 1 1 * Real.sin θ, 0] +
        (⟪O₀ (z₀ + d • x₀), O₀ (horizVec O (frozenA euclidG O z₀) (Real.cos θ) (Real.sin θ))⟫ /
            √h * τ + frozenBend euclidG euclidDg O x₀ d z₀ θ * τ ^ 2) •
          EuclideanSpace.single 2 1 := by
  have h2 : ‖O₀ (horizVec O (frozenA euclidG O z₀) (Real.cos θ) (Real.sin θ))‖ ^ 2 = 1 := by
    rw [LinearIsometryEquiv.norm_map, frozenA_euclid]
    have := norm_comb_sq O (Real.cos θ) (Real.sin θ)
    simp only [horizVec, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, add_zero, zero_add]
    rw [this, Real.cos_sq_add_sin_sq]
  have hv : ‖O₀ (horizVec O (frozenA euclidG O z₀) (Real.cos θ) (Real.sin θ))‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨e0, e1⟩ := chartFrame_mulVec O₀ O (frozenA euclidG O z₀) (Real.cos θ) (Real.sin θ)
  rw [chart_chord hh _ _ hv, frozenBend_euclid, globalA, e0, e1]
  congr 2; ring

end EuclidChord

end MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D
