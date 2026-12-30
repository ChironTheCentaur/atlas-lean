/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalBoxCurvedCoercivityAssembly3D
public import MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D
public import MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D
public import MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D

/-!
# Single-box coercivity for vector fields, curved case (BR-12k)

BR-12k, the vector box step of rung R6. On one box, in the chart variables of the global chart
(one chart, one norm `N_λ(f) = ∫ |𝓕 f|² / √(λ + π²|ξ|²)`, box frame `A'`), the curved vector
operator acting on a field `u = (u₀, u₁, u₂)` of Schwartz components is to be

* the frozen vector normal operator `N_v` of #1584 (weight `bpWeight / ‖D‖⁴`, Householder
  projections), which acts componentwise as the scalar launch operator of #1583
  (`P_D P_D = ‖D‖⁴ I`);
* plus an angular part `Σᵢⱼ Re⟨uᵢ, N_{Re bᵢⱼ} uⱼ⟩`: a symmetric `3 × 3` matrix of #1575 line
  operators with smooth angular amplitudes;
* plus a remainder whose real form is bounded by `ε_d` in `H^{-1/2}_λ`, summed over components.

This file proves that it is coercive with constant `c/2` in `H^{-1/2}` and in the norm dual to
`H¹` (vector tests), once `9 · unifConst + ε_d ≤ (c/2) √min(λ, π²)`, with
`c = gaussConst α₀ / 2 / √(1 + |A'|²)`. Every remainder is a FORM bound in `H^{-1/2}_λ`, never an
`L²` bound.

* `ampOp_add`, `integrable_conj_mul_ampOp`, `crossForm_add_crossForm`: for a bounded jointly
  measurable amplitude the line operator is additive on Schwartz functions and
  `Re⟨f, N g⟩ + Re⟨g, N f⟩ = Q(f + g) - Q(f) - Q(g)` (no symmetry of `N` is used).
* `halfNorm`, `halfNorm_add_le`: `N_λ(f + g) ≤ 2 N_λ(f) + 2 N_λ(g)`.
* `AngAmp`: #1575's hypotheses on one complex amplitude; `AngAmp.measurable_re`,
  `AngAmp.abs_re_le` (`|Re b| ≤ G₁ L` by the mean value theorem), `AngAmp.abs_quadForm_le`
  (#1575 through #1583's adjoint identity).
* `angForm`, `abs_angForm_le`: **polarized angular bound**, `|angForm| ≤ 9 · unifConst · Σᵢ N_λ(uᵢ)`
  for a symmetric matrix amplitude whose entries satisfy `AngAmp`.
* `frozenForm`, `frozenForm_eq`: #1584's vector operator is #1583's launch operator per component,
  for an invertible frame.
* `vecBoxForm`, `vecBoxForm_coercive_of`, **headline** `exists_vec_box_coercive` (one cut-off `ψ`
  for all bendings `α₀ ≤ α ≤ α₁`, all invertible frames, amplitudes and remainders).
* `vecSchwartz`, `fourier_sc`, `integral_vec_div_halfWeight`, `opForm`, `opBoxForm`,
  `abs_opForm_le`, `vecBoxForm_coercive_op`: the remainder `Re⟨R u, u⟩` of an operator on
  `L²(ℝ³; ℂ³)` with #1568's hypotheses (BR-10e at `F = ℂ³`), `ε_d = √(λ C₀² + 3 C₁² / 4)`.
* `vecBoxForm_coercive_kernel`: #1574's matrix kernel `C(x, y) |x - y|⁻²` at `n = 3` (entries and
  transposed entries #1550 amplitudes); its symmetric part has the same real form as the full
  kernel operator.

## Scope

* **Symmetric angular amplitude only.** The polarization needs `bᵢⱼ = bⱼᵢ`. An antisymmetric
  part `N_a - N_a*` of the angular term is not covered; it belongs to the off-diagonal kernel
  class (`vecBoxForm_coercive_kernel`), as a kernel vanishing on the diagonal. As in #1575,
  `Im b` is not covered.
* **The box bound only.** Not here: the transfer `c · N_h(χ_j F) ≤ h⁻³ capForm` from chart
  images back to the cap, the normalisation `B · A_γ = I + O(√h τ)` of R6, and the vector cap
  predicate `VecLensCapCoercivity` (BR-12h's hypothesis). The field `u` is the chart image
  (`u = scaled h c (framed O₀ x₀ d F)`, componentwise) and `A'` the box frame `A_j`; the
  constant depends on `A'` only through `frobSq A'`, so it is uniform over `sup_j ‖A_j‖`.
* **Remainder regularity is not checked here.** The theorem takes the remainder as a form bound
  (or as an operator with #1568's or #1574's hypotheses). Showing that the curved vector error
  terms (in particular the `DΦ₂` weight error) are such operators is separate; per BR-12j
  (#1608) it needs the metric perturbation `f ∈ C³` with bounds near the cap.
* Schwartz components only; the constant `9 · unifConst` is not sharp.
* Mathematics classical (polarization, Cauchy–Schwarz); first formalization here.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D

open MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.LocalBoxCurvedCoercivityAssembly3D
open MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D
open MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D
  (norm_inner_le_halfSobolev_of_weak)
open MathlibExt.Analysis.Scattering.TensorFactorizedOpL2ToH1_3D
open MathlibExt.Analysis.Scattering.OffDiagonalSchurL2Global3D (OffDiagAmplitude)
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate ContDiff
open Filter Topology

/-! ### The line operator with a bounded measurable amplitude is additive -/

section Additive

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  (A : Matrix (Fin 2) (Fin 2) ℝ) {a : E3 → ℝ → ℝ → ℝ} {M : ℝ}
  (ha_m : Measurable fun q : E3 × ℝ × ℝ => a q.1 q.2.1 q.2.2) (ha_b : ∀ x θ s, |a x θ s| ≤ M)

include h ha_m in
theorem measurable_amp_integrand (g : 𝓢(E3, ℂ)) :
    Measurable fun q : E3 × (ℝ × ℝ × ℝ) =>
      ((a q.1 q.2.1 q.2.2.1 * anisoWeight lam κ χ q.2 : ℝ) : ℂ) *
        g (q.1 + q.2.2.2 • anisoDir A q.2.1 q.2.2.1) := by
  have h1 : Measurable fun q : E3 × (ℝ × ℝ × ℝ) => a q.1 q.2.1 q.2.2.1 :=
    ha_m.comp (f := fun q : E3 × (ℝ × ℝ × ℝ) => (q.1, q.2.1, q.2.2.1)) (by fun_prop)
  have h2 : Measurable fun q : E3 × (ℝ × ℝ × ℝ) => anisoWeight lam κ χ q.2 :=
    (h.continuous_weight.comp continuous_snd).measurable
  have h3 : Measurable fun q : E3 × (ℝ × ℝ × ℝ) =>
      g (q.1 + q.2.2.2 • anisoDir A q.2.1 q.2.2.1) :=
    (g.continuous.comp (continuous_shift2 A)).measurable
  exact (Complex.measurable_ofReal.comp (h1.mul h2)).mul h3

include ha_b in
theorem norm_ampIntegrand_le (x : E3) (p : ℝ × ℝ × ℝ) {u : ℂ} {C : ℝ} (hC : ‖u‖ ≤ C) :
    ‖((a x p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * u‖ ≤
      M * ‖anisoWeight lam κ χ p‖ * C := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha_b 0 0 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (ha_b _ _ _) (norm_nonneg _)) hC
    (norm_nonneg _) (by positivity)

include h ha_m ha_b in
theorem integrable_amp_integrand (g : 𝓢(E3, ℂ)) (x : E3) :
    Integrable (fun p : ℝ × ℝ × ℝ => ((a x p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) *
      g (x + p.2.2 • anisoDir A p.1 p.2.1)) paramMeasure := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_schwartz g
  refine Integrable.mono' ((h.integrable_weight.norm.const_mul M).mul_const C) ?_
    (Eventually.of_forall fun p => norm_ampIntegrand_le ha_b x p (hC _))
  exact ((measurable_amp_integrand h A ha_m g).comp
    (f := fun p : ℝ × ℝ × ℝ => (x, p)) measurable_prodMk_left).aestronglyMeasurable

include h ha_m ha_b in
/-- The line operator is additive on Schwartz functions. -/
theorem ampOp_add (f g : 𝓢(E3, ℂ)) (x : E3) :
    ampOp A lam κ χ a ((f + g : 𝓢(E3, ℂ)) : E3 → ℂ) x =
      ampOp A lam κ χ a f x + ampOp A lam κ χ a g x := by
  unfold ampOp
  rw [← integral_add (integrable_amp_integrand h A ha_m ha_b f x)
    (integrable_amp_integrand h A ha_m ha_b g x)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [add_apply, mul_add]

include h ha_b in
theorem norm_ampOp_le (g : 𝓢(E3, ℂ)) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (x : E3) :
    ‖ampOp A lam κ χ a g x‖ ≤ M * (∫ p, ‖anisoWeight lam κ χ p‖ ∂paramMeasure) * C := by
  unfold ampOp
  refine (norm_integral_le_of_norm_le ((h.integrable_weight.norm.const_mul M).mul_const C)
    (Eventually.of_forall fun p => norm_ampIntegrand_le ha_b x p (hC _))).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul]

include h ha_m in
theorem stronglyMeasurable_ampOp (g : 𝓢(E3, ℂ)) :
    StronglyMeasurable fun x => ampOp A lam κ χ a g x :=
  (measurable_amp_integrand h A ha_m g).stronglyMeasurable.integral_prod_right'

include h ha_m ha_b in
/-- The pairing `x ↦ conj (f x) · N_a g x` is integrable. -/
theorem integrable_conj_mul_ampOp (f g : 𝓢(E3, ℂ)) :
    Integrable fun x => conj (f x) * ampOp A lam κ χ a g x := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_schwartz g
  have hf : Integrable fun x => conj (f x) :=
    f.integrable.norm.mono' (Complex.continuous_conj.comp f.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  refine hf.mul_bdd (c := M * (∫ p, ‖anisoWeight lam κ χ p‖ ∂paramMeasure) * C)
    (stronglyMeasurable_ampOp h A ha_m g).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_ampOp_le h A ha_b g hC x)

/-- The real quadratic form `Q_a(f) = Re⟨f, N_a f⟩`. -/
def quadForm (a : E3 → ℝ → ℝ → ℝ) (f : 𝓢(E3, ℂ)) : ℝ :=
  (∫ x, conj (f x) * ampOp A lam κ χ a f x).re

/-- The real cross form `Re⟨f, N_a g⟩`. -/
def crossForm (a : E3 → ℝ → ℝ → ℝ) (f g : 𝓢(E3, ℂ)) : ℝ :=
  (∫ x, conj (f x) * ampOp A lam κ χ a g x).re

include h ha_m ha_b in
/-- **Polarization.** `Re⟨f, N g⟩ + Re⟨g, N f⟩ = Q(f + g) - Q(f) - Q(g)`; no symmetry of `N`
is used. -/
theorem crossForm_add_crossForm (f g : 𝓢(E3, ℂ)) :
    crossForm A (lam := lam) (κ := κ) (χ := χ) a f g +
        crossForm A (lam := lam) (κ := κ) (χ := χ) a g f =
      quadForm A (lam := lam) (κ := κ) (χ := χ) a (f + g) -
        quadForm A (lam := lam) (κ := κ) (χ := χ) a f -
        quadForm A (lam := lam) (κ := κ) (χ := χ) a g := by
  have I := fun u v : 𝓢(E3, ℂ) => integrable_conj_mul_ampOp h A ha_m ha_b u v
  have e : (fun x => conj ((f + g : 𝓢(E3, ℂ)) x) *
      ampOp A lam κ χ a ((f + g : 𝓢(E3, ℂ)) : E3 → ℂ) x) =
      fun x => (conj (f x) * ampOp A lam κ χ a f x + conj (f x) * ampOp A lam κ χ a g x) +
        (conj (g x) * ampOp A lam κ χ a f x + conj (g x) * ampOp A lam κ χ a g x) := by
    funext x
    rw [ampOp_add h A ha_m ha_b f g x, add_apply, map_add]
    ring
  have J1 : Integrable fun x => conj (f x) * ampOp A lam κ χ a f x +
      conj (f x) * ampOp A lam κ χ a g x := (I f f).add (I f g)
  have J2 : Integrable fun x => conj (g x) * ampOp A lam κ χ a f x +
      conj (g x) * ampOp A lam κ χ a g x := (I g f).add (I g g)
  unfold quadForm crossForm
  rw [e, integral_add J1 J2, integral_add (I f f) (I f g), integral_add (I g f) (I g g)]
  simp only [Complex.add_re]
  ring

end Additive

/-! ### The `H^{-1/2}_λ` norm -/

/-- `N_λ(f) = ∫ |𝓕 f|² / √(λ + π²|ξ|²)`. -/
def halfNorm (lam : ℝ) (f : 𝓢(E3, ℂ)) : ℝ := ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ

theorem halfNorm_nonneg (lam : ℝ) (f : 𝓢(E3, ℂ)) : 0 ≤ halfNorm lam f :=
  integral_nonneg fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem fourier_add_apply (f g : 𝓢(E3, ℂ)) (x : E3) :
    𝓕 ((f + g : 𝓢(E3, ℂ)) : E3 → ℂ) x = 𝓕 (f : E3 → ℂ) x + 𝓕 (g : E3 → ℂ) x := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  simp

theorem integrable_div_halfWeight {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) :
    Integrable fun ξ => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hr := weightRatio_pos hlam
  refine ((integrable_div_sqrt f).const_mul (weightRatio lam)⁻¹).mono' ?_
    (Eventually.of_forall fun ξ => ?_)
  · exact ((((SchwartzMap.fourier_coe f) ▸ (𝓕 f).continuous).norm.pow 2).measurable.div
      (measurable_halfWeight lam)).aestronglyMeasurable
  · have hj : 0 < √(1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hw := weightRatio_mul_le hlam ξ
    have hpos : 0 < weightRatio lam * √(1 + ‖ξ‖ ^ 2) := mul_pos hr hj
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _) :
      0 ≤ ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ)]
    calc ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ ≤
          ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / (weightRatio lam * √(1 + ‖ξ‖ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hw
      _ = (weightRatio lam)⁻¹ * (‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)) := by
          field_simp

theorem halfNorm_add_le {lam : ℝ} (hlam : 0 < lam) (f g : 𝓢(E3, ℂ)) :
    halfNorm lam (f + g) ≤ 2 * halfNorm lam f + 2 * halfNorm lam g := by
  unfold halfNorm
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_div_halfWeight hlam f).const_mul 2)
    ((integrable_div_halfWeight hlam g).const_mul 2)]
  refine integral_mono (integrable_div_halfWeight hlam (f + g))
    (((integrable_div_halfWeight hlam f).const_mul 2).add
      ((integrable_div_halfWeight hlam g).const_mul 2)) fun ξ => ?_
  have hw : 0 ≤ halfWeight lam ξ := Real.sqrt_nonneg _
  simp only [fourier_add_apply]
  have key : ‖𝓕 (f : E3 → ℂ) ξ + 𝓕 (g : E3 → ℂ) ξ‖ ^ 2 ≤
      2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 + 2 * ‖𝓕 (g : E3 → ℂ) ξ‖ ^ 2 := by
    have := norm_add_le (𝓕 (f : E3 → ℂ) ξ) (𝓕 (g : E3 → ℂ) ξ)
    have h0 := norm_nonneg (𝓕 (f : E3 → ℂ) ξ + 𝓕 (g : E3 → ℂ) ξ)
    nlinarith [sq_nonneg (‖𝓕 (f : E3 → ℂ) ξ‖ - ‖𝓕 (g : E3 → ℂ) ξ‖)]
  calc ‖𝓕 (f : E3 → ℂ) ξ + 𝓕 (g : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ ≤
        (2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 + 2 * ‖𝓕 (g : E3 → ℂ) ξ‖ ^ 2) / halfWeight lam ξ :=
        div_le_div_of_nonneg_right key hw
    _ = _ := by ring

/-! ### One entry of the angular amplitude -/

/-- The hypotheses of #1575 on one complex angular amplitude `b`: `C¹` in the base point with
gradient bound `G₁`, vanishing at `z₀`, supported in `B(z₀, L)`, with temperate box
coefficients summing to `b` on the box. -/
structure AngAmp {P : ℝ} (hP : 0 < P) (G₁ L : ℝ) (z₀ : E3) (b : E3 → ℝ → ℝ → ℂ) : Prop where
  deriv : ∃ db, AmpC1 b db G₁ ∧ Nonempty (AmpDerivSmooth P db G₁)
  zero : ∀ θ s, b z₀ θ s = 0
  supp : ∀ z, L < ‖z - z₀‖ → ∀ θ s, b z θ s = 0
  temp : ∀ q, (ampCoef hP b q).HasTemperateGrowth
  conv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
    HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s)

namespace AngAmp

variable {P : ℝ} {hP : 0 < P} {G₁ L : ℝ} {z₀ : E3} {b : E3 → ℝ → ℝ → ℂ}

theorem measurable_re (H : AngAmp hP G₁ L z₀ b) :
    Measurable fun q : E3 × ℝ × ℝ => (b q.1 q.2.1 q.2.2).re := by
  obtain ⟨db, H1, -⟩ := H.deriv
  have hm : Measurable (Function.uncurry fun (z : E3) (q : ℝ × ℝ) => b z q.1 q.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun q => continuous_iff_continuousAt.2 fun z => (H1.hasFDeriv z q.1 q.2).continuousAt)
      (fun z => (H1.cont z).measurable)
  exact Complex.measurable_re.comp hm

theorem abs_re_le (H : AngAmp hP G₁ L z₀ b) (hL : 0 ≤ L) (x : E3) (θ s : ℝ) :
    |(b x θ s).re| ≤ G₁ * L := by
  obtain ⟨db, H1, -⟩ := H.deriv
  have hG : 0 ≤ G₁ := (norm_nonneg _).trans (H1.bound 0 0 0)
  refine (Complex.abs_re_le_norm _).trans ?_
  by_cases hx : L < ‖x - z₀‖
  · rw [H.supp x hx θ s, norm_zero]; positivity
  · have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => b z θ s) (f' := fun z => db z θ s)
      (fun z _ => (H1.hasFDeriv z θ s).hasFDerivWithinAt) (fun z _ => H1.bound z θ s)
      convex_univ (Set.mem_univ z₀) (Set.mem_univ x)
    rw [H.zero θ s, sub_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (not_lt.1 hx) hG)

/-- **#1575 for one entry**, through #1583's adjoint identity:
`|Re⟨f, N_{Re b} f⟩| ≤ unifConst · N_λ(f)`. -/
theorem abs_quadForm_le (H : AngAmp hP G₁ L z₀ b) {lam κm K : ℝ} {κ χ : ℝ → ℝ}
    (h : AnisoAdm lam κm K κ χ) (hL : 0 ≤ L) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hχ : ∀ s, P ≤ |s| → χ s = 0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (f : 𝓢(E3, ℂ)) :
    |quadForm A (lam := lam) (κ := κ) (χ := χ) (fun x θ s => (b x θ s).re) f| ≤
      unifConst lam κm K a₀ P G₁ L κ χ * halfNorm lam f := by
  obtain ⟨db, H1, ⟨D⟩⟩ := H.deriv
  have hre := re_integral_ampOp_eq_re_ampForm hP h H1 D H.zero hL H.supp H.temp A hχ H.conv f
  have hb := norm_ampForm_le_halfSobolev hP h H1 D H.zero hL H.supp H.temp A hχ H.conv ha₀ hA f
  unfold quadForm halfNorm
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans hb

end AngAmp

/-! ### The vector angular form -/

section Vector

variable {P : ℝ} {hP : 0 < P} {G₁ L : ℝ} {z₀ : E3} {lam κm K : ℝ} {κ χ : ℝ → ℝ}
  (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- The angular part of a vector box operator, with a real matrix amplitude `B`:
`Σᵢⱼ Re⟨uᵢ, N_{Bᵢⱼ} uⱼ⟩`. -/
def angForm (lam : ℝ) (κ χ : ℝ → ℝ) (B : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℝ)
    (u : Fin 3 → 𝓢(E3, ℂ)) : ℝ :=
  ∑ i, ∑ j, crossForm A (lam := lam) (κ := κ) (χ := χ) (B i j) (u i) (u j)

/-- **Polarized angular bound.** For a symmetric complex matrix amplitude `b` whose entries all
satisfy #1575's hypotheses, the angular form of `Re b` is bounded by `9 · unifConst` in
`H^{-1/2}_λ`, summed over components. -/
theorem abs_angForm_le (h : AnisoAdm lam κm K κ χ) (hL : 0 ≤ L)
    (hχ : ∀ s, P ≤ |s| → χ s = 0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {b : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℂ} (hb : ∀ i j, AngAmp hP G₁ L z₀ (b i j))
    (hsym : ∀ i j, b i j = b j i) (u : Fin 3 → 𝓢(E3, ℂ)) :
    |angForm A lam κ χ (fun i j x θ s => (b i j x θ s).re) u| ≤
      9 * unifConst lam κm K a₀ P G₁ L κ χ * ∑ i, halfNorm lam (u i) := by
  set U := unifConst lam κm K a₀ P G₁ L κ χ
  have hU : 0 ≤ U := unifConst_nonneg _ _ _ _ _ _ _ _ _
  have hlam := h.lam_pos
  set B : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℝ := fun i j x θ s => (b i j x θ s).re
  set Q : Fin 3 → Fin 3 → 𝓢(E3, ℂ) → ℝ := fun i j f =>
    quadForm A (lam := lam) (κ := κ) (χ := χ) (B i j) f
  set X : Fin 3 → Fin 3 → 𝓢(E3, ℂ) → 𝓢(E3, ℂ) → ℝ := fun i j f g =>
    crossForm A (lam := lam) (κ := κ) (χ := χ) (B i j) f g
  have hpol : ∀ i j, X i j (u i) (u j) + X i j (u j) (u i) =
      Q i j (u i + u j) - Q i j (u i) - Q i j (u j) := fun i j =>
    crossForm_add_crossForm h A (hb i j).measurable_re ((hb i j).abs_re_le hL) (u i) (u j)
  have hsymX : ∀ i j, X j i (u j) (u i) = X i j (u j) (u i) := fun i j => by
    simp only [X, B, hsym j i]
  have hswap : ∑ i, ∑ j, X i j (u i) (u j) = ∑ i, ∑ j, X i j (u j) (u i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsymX i j
  have hhalf : angForm A lam κ χ B u =
      (1 / 2) * ∑ i, ∑ j, (Q i j (u i + u j) - Q i j (u i) - Q i j (u j)) := by
    have e : angForm A lam κ χ B u = ∑ i, ∑ j, X i j (u i) (u j) := rfl
    have e2 : ∑ i, ∑ j, (Q i j (u i + u j) - Q i j (u i) - Q i j (u j)) =
        ∑ i, ∑ j, X i j (u i) (u j) + ∑ i, ∑ j, X i j (u j) (u i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (hpol i j).symm
    rw [e2, ← hswap, e]; ring
  have hQ : ∀ i j f, |Q i j f| ≤ U * halfNorm lam f := fun i j f =>
    (hb i j).abs_quadForm_le h hL A hχ ha₀ hA f
  have hterm : ∀ i j, |Q i j (u i + u j) - Q i j (u i) - Q i j (u j)| ≤
      3 * U * (halfNorm lam (u i) + halfNorm lam (u j)) := fun i j => by
    have h1 := hQ i j (u i + u j)
    have h2 := hQ i j (u i)
    have h3 := hQ i j (u j)
    have h4 := halfNorm_add_le hlam (u i) (u j)
    have h5 := mul_le_mul_of_nonneg_left h4 hU
    calc |Q i j (u i + u j) - Q i j (u i) - Q i j (u j)| ≤
          |Q i j (u i + u j)| + |Q i j (u i)| + |Q i j (u j)| := by
          have := abs_sub (Q i j (u i + u j) - Q i j (u i)) (Q i j (u j))
          have := abs_sub (Q i j (u i + u j)) (Q i j (u i))
          linarith
      _ ≤ 3 * U * (halfNorm lam (u i) + halfNorm lam (u j)) := by nlinarith
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, (halfNorm lam (u i) + halfNorm lam (u j)) =
      6 * ∑ i, halfNorm lam (u i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    push_cast
    ring
  rw [hhalf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |∑ i, ∑ j, (Q i j (u i + u j) - Q i j (u i) - Q i j (u j))| ≤
        1 / 2 * ∑ i : Fin 3, ∑ j : Fin 3, 3 * U * (halfNorm lam (u i) + halfNorm lam (u j)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = 9 * U * ∑ i, halfNorm lam (u i) := by
        simp only [← Finset.mul_sum]
        rw [hsum]; ring

end Vector

/-! ### The frozen vector operator acts componentwise -/

/-- The vector field with Schwartz components `uᵢ`. -/
def vecField (u : Fin 3 → 𝓢(E3, ℂ)) (z : E3) (i : Fin 3) : ℂ := u i z

/-- The frozen part: #1584's vector normal operator with weight `bpWeight / ‖D‖⁴`,
`Re Σᵢ ⟨uᵢ, (N_v u)ᵢ⟩`. -/
def frozenForm (α ψ : ℝ → ℝ) (A' : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 3 → 𝓢(E3, ℂ)) : ℝ :=
  (∑ i, ∫ z, conj (u i z) * vecOp (launchVecWeight α ψ A') (anisoDir A') (vecField u) z i).re

/-- For an invertible frame, #1584's frozen vector operator is #1583's scalar launch operator on
each component. -/
theorem frozenForm_eq {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    {A' : Matrix (Fin 2) (Fin 2) ℝ} (hA' : A'.det ≠ 0) (u : Fin 3 → 𝓢(E3, ℂ)) :
    frozenForm α ψ A' u = ∑ i, (∫ z, conj (u i z) * launchOp α ψ A' (u i) z).re := by
  unfold frozenForm
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext z
  rw [vecOp_eq_genOp, vecWeight_launchVecWeight hA', launchOp_eq_genOp hα hψ A' (u i).continuous]
  rfl

/-! ### Assembly -/

/-- The real form of the vector box operator: frozen vector part, angular part with real matrix
amplitude `B`, and a remainder form `r`. -/
def vecBoxForm (α ψ : ℝ → ℝ) (A' : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (κ χ : ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℝ)
    (r : (Fin 3 → 𝓢(E3, ℂ)) → ℝ) (u : Fin 3 → 𝓢(E3, ℂ)) : ℝ :=
  frozenForm α ψ A' u + angForm A lam κ χ B u + r u

/-- The vector `H¹`-dual pairing: `|Σᵢ ⟨φᵢ, uᵢ⟩|² ≤ (Σᵢ Xᵢ)(Σᵢ Hᵢ)`. -/
theorem norm_sum_sq_le {a : Fin 3 → ℂ} {X H : Fin 3 → ℝ} (hX : ∀ i, 0 ≤ X i)
    (hH : ∀ i, 0 ≤ H i) (ha : ∀ i, ‖a i‖ ^ 2 ≤ X i * H i) :
    ‖∑ i, a i‖ ^ 2 ≤ (∑ i, X i) * ∑ i, H i := by
  have h1 : ∀ i, ‖a i‖ ≤ √(X i) * √(H i) := fun i => by
    rw [← Real.sqrt_mul (hX i), ← Real.sqrt_sq (norm_nonneg (a i))]
    exact Real.sqrt_le_sqrt (ha i)
  have h2 : ‖∑ i, a i‖ ≤ ∑ i, √(X i) * √(H i) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h1 i)
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(X i)) fun i => √(H i)
  simp only [Real.sq_sqrt (hX _), Real.sq_sqrt (hH _)] at h3
  calc ‖∑ i, a i‖ ^ 2 ≤ (∑ i, √(X i) * √(H i)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ _ := h3

section Assembly

variable {P : ℝ} {hP : 0 < P} {G₁ L : ℝ} {z₀ : E3} {lam κm K : ℝ} {κ χ : ℝ → ℝ}
  (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- **Vector single-box coercivity, given the frozen part.** If the scalar launch operator is
coercive in `H^{-1/2}` with constant `c`, the frame `A'` is invertible, the angular amplitude is a
symmetric complex matrix whose entries satisfy #1575's hypotheses, and the remainder form is
bounded by `ε_d` in `H^{-1/2}_λ`, then `9 · unifConst + ε_d ≤ (c/2) √min(λ, π²)` makes the vector
box form coercive with constant `c/2`, in `H^{-1/2}` and in the norm dual to `H¹`. -/
theorem vecBoxForm_coercive_of (h : AnisoAdm lam κm K κ χ) (hL : 0 ≤ L)
    (hχ : ∀ s, P ≤ |s| → χ s = 0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {b : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℂ} (hb : ∀ i j, AngAmp hP G₁ L z₀ (b i j))
    (hsym : ∀ i j, b i j = b j i)
    {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    {A' : Matrix (Fin 2) (Fin 2) ℝ} (hA' : A'.det ≠ 0) {c εd : ℝ} (hc : 0 ≤ c)
    (hN : ∀ f : 𝓢(E3, ℂ), c * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A' f z).re)
    {r : (Fin 3 → 𝓢(E3, ℂ)) → ℝ} (hR : ∀ u, |r u| ≤ εd * ∑ i, halfNorm lam (u i))
    (hεd : 0 ≤ εd)
    (hsmall : 9 * unifConst lam κm K a₀ P G₁ L κ χ + εd ≤ c / 2 * weightRatio lam)
    (u : Fin 3 → 𝓢(E3, ℂ)) :
    c / 2 * ∑ i, ∫ ξ, ‖𝓕 (u i : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
        vecBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) r u ∧
      ∀ φ : Fin 3 → 𝓢(E3, ℂ), c / 2 * ‖∑ i, ∫ x, conj (φ i x) * u i x‖ ^ 2 ≤
        (∑ i, ((∫ x, ‖φ i x‖ ^ 2) + ∫ x, ‖fderiv ℝ (φ i) x‖ ^ 2)) *
          vecBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) r u := by
  have hlam := h.lam_pos
  set X : Fin 3 → ℝ := fun i => ∫ ξ, ‖𝓕 (u i : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)
  have hX : ∀ i, 0 ≤ X i := fun i =>
    integral_nonneg fun ξ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hXs : 0 ≤ ∑ i, X i := Finset.sum_nonneg fun i _ => hX i
  have hY : ∑ i, halfNorm lam (u i) ≤ (weightRatio lam)⁻¹ * ∑ i, X i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => integral_div_halfWeight_le hlam (integrable_div_sqrt (u i))
  have hNs : c * ∑ i, X i ≤ frozenForm α ψ A' u := by
    rw [frozenForm_eq hα hψ hA', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hN (u i)
  have hRb : |angForm A lam κ χ (fun i j x θ s => (b i j x θ s).re) u + r u| ≤
      (9 * unifConst lam κm K a₀ P G₁ L κ χ + εd) * ∑ i, halfNorm lam (u i) := by
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_angForm_le A h hL hχ ha₀ hA hb hsym u) (hR u))
  have hε0 : 0 ≤ 9 * unifConst lam κm K a₀ P G₁ L κ χ + εd :=
    add_nonneg (mul_nonneg (by norm_num) (unifConst_nonneg _ _ _ _ _ _ _ _ _)) hεd
  refine ⟨?_, fun φ => ?_⟩
  · have := absorb_le hlam hXs hY hNs hRb hε0 hsmall
    unfold vecBoxForm; linarith
  · set Hφ : Fin 3 → ℝ := fun i => (∫ x, ‖φ i x‖ ^ 2) + ∫ x, ‖fderiv ℝ (φ i) x‖ ^ 2
    have hH : ∀ i, 0 ≤ Hφ i := fun i =>
      add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
    have hP' := norm_sum_sq_le hX hH fun i => norm_integral_conj_mul_sq_le (u i) (φ i)
    have := absorb_dual_le hlam hc hXs hP' (Finset.sum_nonneg fun i _ => hH i) hY hNs hRb hε0
      hsmall
    unfold vecBoxForm; rw [← add_assoc] at this; exact this

/-- **Headline (BR-12k).** For all bendings `α₀ ≤ α ≤ α₁` and all large launch radii there is one
cut-off `ψ` such that, for every invertible frame `A'`, every symmetric complex matrix angular
amplitude `b` whose entries satisfy #1575's hypotheses, and every remainder form `r` bounded by
`ε_d` in `H^{-1/2}_λ`, the smallness condition `9 · unifConst + ε_d ≤ (c/2) √min(λ, π²)` with
`c = gaussConst α₀ / 2 / √(1 + |A'|²)` makes the vector box form (#1584's frozen vector operator
plus `Σᵢⱼ Re⟨uᵢ, N_{Re bᵢⱼ} uⱼ⟩` plus `r`) coercive with constant `c/2`, in `H^{-1/2}` and in
the norm dual to `H¹`, for vector tests `φ`. -/
theorem exists_vec_box_coercive (h : AnisoAdm lam κm K κ χ) (hL : 0 ≤ L)
    (hχ : ∀ s, P ≤ |s| → χ s = 0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {b : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℂ} (hb : ∀ i j, AngAmp hP G₁ L z₀ (b i j))
    (hsym : ∀ i j, b i j = b j i) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A' : Matrix (Fin 2) (Fin 2) ℝ), A'.det ≠ 0 →
        ∀ (r : (Fin 3 → 𝓢(E3, ℂ)) → ℝ) (εd : ℝ),
        (∀ u, |r u| ≤ εd * ∑ i, halfNorm lam (u i)) → 0 ≤ εd →
        9 * unifConst lam κm K a₀ P G₁ L κ χ + εd ≤
          gaussConst α₀ / 2 / √(1 + frobSq A') / 2 * weightRatio lam →
        ∀ u : Fin 3 → 𝓢(E3, ℂ),
          gaussConst α₀ / 2 / √(1 + frobSq A') / 2 *
              ∑ i, ∫ ξ, ‖𝓕 (u i : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
            vecBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) r u ∧
          ∀ φ : Fin 3 → 𝓢(E3, ℂ), gaussConst α₀ / 2 / √(1 + frobSq A') / 2 *
              ‖∑ i, ∫ x, conj (φ i x) * u i x‖ ^ 2 ≤
            (∑ i, ((∫ x, ‖φ i x‖ ^ 2) + ∫ x, ‖fderiv ℝ (φ i) x‖ ^ 2)) *
              vecBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) r u := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun α hα A' hA' r εd hR hεd hsmall u => ?_⟩
  have hc : 0 ≤ gaussConst α₀ / 2 / √(1 + frobSq A') :=
    div_nonneg (half_pos (gaussConst_pos hα₀)).le (Real.sqrt_nonneg _)
  exact vecBoxForm_coercive_of A h hL hχ ha₀ hA hb hsym hα h1.continuous hA' hc (h5 α hα A') hR
    hεd hsmall u

end Assembly

/-! ### The remainder: an operator on `L²(ℝ³; ℂ³)` (#1568 at `F = ℂ³`, #1574 at `n = 3`) -/

/-- `ℂ³`. -/
local notation "C3" => EuclideanSpace ℂ (Fin 3)

/-- `L²(ℝ³; ℂ³)`. -/
local notation "L2V" => Lp (α := E3) (EuclideanSpace ℂ (Fin 3)) 2

/-- Linear operators on `L²(ℝ³; ℂ³)`. -/
abbrev VecOpL2 : Type := L2V →ₗ[ℂ] L2V

/-- The `ℂ³`-valued Schwartz function with components `uᵢ`. -/
def vecSchwartz (u : Fin 3 → 𝓢(E3, ℂ)) : 𝓢(E3, C3) :=
  ∑ i, SchwartzMap.postcompCLM ((1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))) (u i)

theorem vecSchwartz_apply (u : Fin 3 → 𝓢(E3, ℂ)) (x : E3) (j : Fin 3) :
    vecSchwartz u x j = u j x := by
  have e : ∀ i, SchwartzMap.postcompCLM ((1 : ℂ →L[ℂ] ℂ).smulRight
      (EuclideanSpace.single i (1 : ℂ))) (u i) x = u i x • EuclideanSpace.single i (1 : ℂ) :=
      fun i => by
    rfl
  rw [vecSchwartz, sum_apply]
  simp only [e, WithLp.ofLp_sum, Finset.sum_apply]
  simp [PiLp.single_apply]

theorem vecSchwartz_sc (w : 𝓢(E3, C3)) : vecSchwartz (fun i => sc i w) = w := by
  ext x j
  rw [vecSchwartz_apply, sc_apply]

theorem sc_vecSchwartz (u : Fin 3 → 𝓢(E3, ℂ)) (i : Fin 3) : sc i (vecSchwartz u) = u i := by
  ext x
  rw [sc_apply, vecSchwartz_apply]

/-- The Fourier transform commutes with taking a component. -/
theorem fourier_sc (w : 𝓢(E3, C3)) (i : Fin 3) (ξ : E3) :
    𝓕 (sc i w : E3 → ℂ) ξ = 𝓕 (w : E3 → C3) ξ i := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hi : Integrable fun v : E3 => Real.fourierChar (-inner ℝ v ξ) • w v :=
    (Real.fourierIntegral_convergent_iff ξ).2 w.integrable
  have := (EuclideanSpace.proj i : C3 →L[ℂ] ℂ).integral_comp_comm hi
  rw [show (∫ v, Real.fourierChar (-inner ℝ v ξ) • w v) i = (EuclideanSpace.proj i : C3 →L[ℂ] ℂ)
    (∫ v, Real.fourierChar (-inner ℝ v ξ) • w v) from rfl, ← this]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [Circle.smul_def, sc_apply]

/-- The vector `H^{-1/2}_λ` norm is the sum of the component norms. -/
theorem integral_vec_div_halfWeight {lam : ℝ} (hlam : 0 < lam) (w : 𝓢(E3, C3)) :
    ∫ ξ, ‖𝓕 (w : E3 → C3) ξ‖ ^ 2 / halfWeight lam ξ = ∑ i, halfNorm lam (sc i w) := by
  unfold halfNorm
  rw [← integral_finsetSum _ fun i _ => integrable_div_halfWeight hlam (sc i w)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [fourier_sc, EuclideanSpace.norm_sq_eq, Finset.sum_div]

/-- The remainder form of an operator `R` on `L²(ℝ³; ℂ³)`, on the reassembled field. -/
def opForm (R : VecOpL2) (u : Fin 3 → 𝓢(E3, ℂ)) : ℝ :=
  (⟪R ((vecSchwartz u).toLp 2), (vecSchwartz u).toLp 2⟫).re

/-- #1568's weak-derivative hypothesis on `L²(ℝ³; ℂ³)`. -/
def WeakBound (R : VecOpL2) (C₁ : ℝ) : Prop :=
  ∀ j (u ψ : 𝓢(E3, C3)), ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖

/-- #1568 at `F = ℂ³`: a symmetric `R` with `‖R u‖ ≤ C₀ ‖u‖` and weak coordinate derivatives
`‖⟨∂ⱼψ, R u⟩‖ ≤ C₁ ‖u‖ ‖ψ‖` has remainder form bounded by `√(λ C₀² + 3 C₁² / 4)` in
`H^{-1/2}_λ`, summed over components. -/
theorem abs_opForm_le {lam : ℝ} (hlam : 0 < lam) (R : VecOpL2)
    (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : WeakBound R C₁) (u : Fin 3 → 𝓢(E3, ℂ)) :
    |opForm R u| ≤ √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ∑ i, halfNorm lam (u i) := by
  have hb := norm_inner_le_halfSobolev_of_weak hlam R hR hC₁ hR0 hW (vecSchwartz u)
  rw [integral_vec_div_halfWeight hlam] at hb
  simp only [sc_vecSchwartz] at hb
  exact (Complex.abs_re_le_norm _).trans hb

/-- The vector box form with remainder `opForm R`. -/
def opBoxForm (α ψ : ℝ → ℝ) (A' : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (κ χ : ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℝ) (R : VecOpL2)
    (u : Fin 3 → 𝓢(E3, ℂ)) : ℝ :=
  vecBoxForm α ψ A' lam κ χ A B (opForm R) u

section Tensor

variable {P : ℝ} {hP : 0 < P} {G₁ L : ℝ} {z₀ : E3} {lam κm K : ℝ} {κ χ : ℝ → ℝ}
  (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- **Vector single-box coercivity with an operator remainder on `L²(ℝ³; ℂ³)`.** The remainder
form `Re⟨R u, u⟩` of a symmetric `R` with #1568's hypotheses, on the field `u` itself. -/
theorem vecBoxForm_coercive_op (h : AnisoAdm lam κm K κ χ) (hL : 0 ≤ L)
    (hχ : ∀ s, P ≤ |s| → χ s = 0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {b : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℂ} (hb : ∀ i j, AngAmp hP G₁ L z₀ (b i j))
    (hsym : ∀ i j, b i j = b j i)
    {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    {A' : Matrix (Fin 2) (Fin 2) ℝ} (hA' : A'.det ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hN : ∀ f : 𝓢(E3, ℂ), c * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A' f z).re)
    (R : VecOpL2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : WeakBound R C₁)
    (hsmall : 9 * unifConst lam κm K a₀ P G₁ L κ χ + √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) ≤
      c / 2 * weightRatio lam)
    (u : Fin 3 → 𝓢(E3, ℂ)) :
    c / 2 * ∑ i, ∫ ξ, ‖𝓕 (u i : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
        opBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) R u ∧
      ∀ φ : Fin 3 → 𝓢(E3, ℂ), c / 2 * ‖∑ i, ∫ x, conj (φ i x) * u i x‖ ^ 2 ≤
        (∑ i, ((∫ x, ‖φ i x‖ ^ 2) + ∫ x, ‖fderiv ℝ (φ i) x‖ ^ 2)) *
          opBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) R u := by
  have hR' : ∀ u, |opForm R u| ≤ √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ∑ i, halfNorm lam (u i) :=
    abs_opForm_le h.lam_pos R hR hC₁ hR0 hW
  exact vecBoxForm_coercive_of A h hL hχ ha₀ hA hb hsym hα hψ hA' hc hN hR' (Real.sqrt_nonneg _)
    hsmall u

theorem opForm_vecSchwartz (R : VecOpL2) (w : 𝓢(E3, C3)) :
    opForm R (fun i => sc i w) = (⟪R (w.toLp 2), w.toLp 2⟫).re := by
  rw [opForm, vecSchwartz_sc]

/-- **With #1574's matrix kernel at `n = 3`.** For the kernel `C(x, y) |x - y|⁻²` whose entries
and transposed entries are #1550 amplitudes, the remainder form `Re⟨K u, u⟩` of the full
(non-symmetric) kernel operator is absorbed with
`ε_d = √(λ (3 · 4πD²C₀)² + 3 (3 · 4πD(C₁ + 2C₀))² / 4)`. -/
theorem vecBoxForm_coercive_kernel (h : AnisoAdm lam κm K κ χ) (hL : 0 ≤ L)
    (hχ : ∀ s, P ≤ |s| → χ s = 0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    {b : Fin 3 → Fin 3 → E3 → ℝ → ℝ → ℂ} (hb : ∀ i j, AngAmp hP G₁ L z₀ (b i j))
    (hsym : ∀ i j, b i j = b j i)
    {α₀ α₁ : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α) (hψ : Continuous ψ)
    {A' : Matrix (Fin 2) (Fin 2) ℝ} (hA' : A'.det ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hN : ∀ f : 𝓢(E3, ℂ), c * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (f z) * launchOp α ψ A' f z).re)
    {k : Fin 3 → Fin 3 → E3 → E3 → ℝ} {k' kT' : Fin 3 → Fin 3 → E3 → E3 → (E3 →L[ℝ] ℝ)}
    {C₀ C₁ D : ℝ} (hk : ∀ i j, OffDiagAmplitude (k i j) (k' i j) C₀ C₁ D)
    (hkT : ∀ i j, OffDiagAmplitude (fun x y => k j i y x) (kT' i j) C₀ C₁ D)
    (hsmall : 9 * unifConst lam κm K a₀ P G₁ L κ χ +
        √(lam * (3 * (4 * π * D ^ 2 * C₀)) ^ 2 + 3 * (3 * (4 * π * D * (C₁ + 2 * C₀))) ^ 2 / 4) ≤
      c / 2 * weightRatio lam)
    (u : Fin 3 → 𝓢(E3, ℂ)) :
    c / 2 * ∑ i, ∫ ξ, ‖𝓕 (u i : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      vecBoxForm α ψ A' lam κ χ A (fun i j x θ s => (b i j x θ s).re) (opForm (kerSym hk hkT))
        u ∧
      opForm (kerSym hk hkT) u =
        (⟪kerMat hk ((vecSchwartz u).toLp 2), (vecSchwartz u).toLp 2⟫).re := by
  obtain ⟨hs, h0, hw⟩ := kerSym_halfSobolev_hyps hk hkT (n := 3) (by norm_num)
  have hC₁ := kerWeak_nonneg hk (n := 3) (by norm_num)
  have hsmall' : 9 * unifConst lam κm K a₀ P G₁ L κ χ +
      √(lam * ((3 : ℕ) * (4 * π * D ^ 2 * C₀)) ^ 2 +
        3 * ((3 : ℕ) * (4 * π * D * (C₁ + 2 * C₀))) ^ 2 / 4) ≤ c / 2 * weightRatio lam := by
    push_cast; exact hsmall
  refine ⟨(vecBoxForm_coercive_op A h hL hχ ha₀ hA hb hsym hα hψ hA' hc hN (kerSym hk hkT) hs
    hC₁ h0 hw hsmall' u).1, ?_⟩
  rw [opForm, inner_kerSym_self]
  simp

end Tensor

end MathlibExt.Analysis.Scattering.CurvedVectorBoxCoercivity3D
