/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
public import MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D

/-!
# The angular series limit of the factorized remainder (real amplitude), absorbed in `H^{-1/2}`

BR-11b-7.

#1563 (`SmoothAngularFourierZDependence3D`) expands an amplitude `b(z, θ, s)` in the box modes
`e_q(θ, s) = e^{ikθ} e^{iπms/P}`, with coefficients `c_q(z)` whose sum is `O(L)` and whose finite
truncations `T_S` have a re-summed gradient bounded uniformly in `S`. #1562
(`FactorizedOpL2Wiring3D`) absorbs the symmetric part of #1542's factorized operator for one finite
real family. This file passes every truncation through #1562 and lets `S → ∞`.

* Real pairing: `realIdx`, `realCoef`, `realPhi` turn `T_S` into a finite real family
  (`Re c_q · Re e_q - Im c_q · Im e_q`, `sum_realCoef_mul`), with `|φ| ≤ 1` and the re-summed
  gradient amplitude the real part of `∂ᵥ T_S` (`gradAmp_realIdx`).
* Global coefficient bounds: if `b(z, ·) = 0` off the ball `‖z - z₀‖ ≤ L`, #1563's bound on the ball
  is global (`norm_ampCoef_le`), and `Σ` of the bounds is at most `2 · 8(1 + (P/π)²) G₁ L Z²`.
* `norm_inner_truncSymL2_le`: every finite truncation is absorbed with the constant `unifConst`,
  uniform in `S`.
* `ampOp`, `adjAmpOp`, `ampForm`: the line operator with a general real amplitude `a(x, θ, s)` (at
  the base point, at the far end of the line), and the form of its symmetric part;
  `factOp_eq_ampOp`, `factAdj_eq_adjAmpOp` identify #1542's `T`, `T*` with them, and
  `inner_truncSymL2_eq` the form of `R_S` with `ampForm` of `Re T_S`.
* `tendsto_integral_amp`, `tendsto_integral_conj_amp`: dominated convergence, first over the line
  parameters, then over the base point.
* Headline `norm_ampForm_le_halfSobolev`:
  `|½(⟨f, N_{Re b} f⟩ + ⟨f, N_{Re b}* f⟩)| ≤ unifConst · ∫ |𝓕 f|² / √(λ + π²|ξ|²)` for Schwartz
  `f`, where `N_a` is the line operator with real amplitude `a`; `hasSum_ampCoef_of_boxSmooth`
  supplies its expansion hypothesis from #1554's box regularity. Only `Re b` is covered: for a
  complex amplitude the symmetric part of `N_{i a}` is `(i/2)(N_a - N_a^far)`, which is not zero,
  and is not bounded here. #1542's coefficients and modes are real, so for its family `b` is real.

## Scope

Hypotheses that are not discharged here:
- `h₀`: `b(z₀, ·) = 0`, which makes #1563's coefficient bound `O(L)`.
- `hcT`: the coefficients `z ↦ c_q(z)` have temperate growth. They are only `C¹` from #1563's
  data; `C^∞` in `z` needs differentiating under the integral to all orders, which Mathlib does not
  provide (or mollifying `b` in `z`).
- `hsupp`: `b(z, ·) = 0` off the ball `‖z - z₀‖ ≤ L`. A cut-off `χ_L(z)` puts any `b` in this form,
  so `G₁` grows by an `O(1)` factor (`O(1/L) · O(L)`, #1563 review F1).
- `hχ`: the slope cut-off vanishes for `|s| ≥ P`, so that only the box `(-P, P]` where the series
  converges is seen (true for `gaussCutoff (S := 3)` with `P = 6`).

Smallness (prose, not a theorem here): `unifConst ≤ A · L + B · λ^{-1/2}` with `B` proportional to
`G₁`. At fixed `λ`, `unifConst` does not go to `0` as `L → 0`: its gradient term
`∝ G₁ / √(λ κ_min)` has no factor `L` (#1562 review F2), so the spec's "`C(L) → 0`" is false and
absorption needs small `L` and large `λ`. The twin's control has only the modes `|k| = |m| = 1`, so
there the limit `S → ∞` is eventually constant. The result
stays conditional on the curved-minus-frozen step (B-4 / BR-9b-2b), the model-to-cap comparison
(#1538, #1541) and the secant- versus launch-slope step (#1545). Mathematics classical (Fourier
series, dominated convergence); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D

open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierExpansion3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.SmoothAngularFourierZDependence3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MeasureTheory Real SchwartzMap
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate
open Filter Topology

/-- The box mode `e^{ikθ} e^{iπms/P}`. -/
def boxMode (P : ℝ) (q : ℤ × ℤ) (θ s : ℝ) : ℂ := eT q.1 θ * eS P q.2 s

theorem norm_boxMode (P : ℝ) (q : ℤ × ℤ) (θ s : ℝ) : ‖boxMode P q θ s‖ = 1 := by
  simp only [boxMode, eT, eS, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

theorem continuous_boxMode (P : ℝ) (q : ℤ × ℤ) :
    Continuous fun p : ℝ × ℝ => boxMode P q p.1 p.2 := by
  unfold boxMode eT eS
  exact ((continuous_fourier_coe q.1).comp continuous_fst).mul
    ((continuous_fourier_coe q.2).comp continuous_snd)

/-- Real coefficients: `(q, true) ↦ Re a_q`, `(q, false) ↦ -Im a_q`. -/
def realCoef (a : ℤ × ℤ → E3 → ℂ) (i : (ℤ × ℤ) × Bool) (x : E3) : ℝ :=
  if i.2 then (a i.1 x).re else -(a i.1 x).im

/-- Real factors: `(q, true) ↦ Re e_q`, `(q, false) ↦ Im e_q`. -/
def realPhi (P : ℝ) (i : (ℤ × ℤ) × Bool) (θ s : ℝ) : ℝ :=
  if i.2 then (boxMode P i.1 θ s).re else (boxMode P i.1 θ s).im

/-- The real index set `S × {true, false}`. -/
def realIdx (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × Bool) := S ×ˢ Finset.univ

theorem abs_realPhi_le (P : ℝ) (i : (ℤ × ℤ) × Bool) (θ s : ℝ) : |realPhi P i θ s| ≤ 1 := by
  unfold realPhi
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_boxMode P i.1 θ s).le
  · exact (Complex.abs_im_le_norm _).trans (norm_boxMode P i.1 θ s).le

theorem continuous_realPhi (P : ℝ) (i : (ℤ × ℤ) × Bool) :
    Continuous fun p : ℝ × ℝ => realPhi P i p.1 p.2 := by
  unfold realPhi
  split_ifs
  · exact Complex.continuous_re.comp (continuous_boxMode P i.1)
  · exact Complex.continuous_im.comp (continuous_boxMode P i.1)

/-- The pairing: `Σ_i c_i φ_i = Re Σ_q a_q e_q`. -/
theorem sum_realCoef_mul (a : ℤ × ℤ → E3 → ℂ) (P : ℝ) (S : Finset (ℤ × ℤ)) (x : E3) (θ s : ℝ) :
    ∑ i ∈ realIdx S, realCoef a i x * realPhi P i θ s =
      (∑ q ∈ S, a q x * boxMode P q θ s).re := by
  rw [realIdx, Finset.sum_product, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [realCoef, realPhi, Complex.mul_re]
  ring

theorem realCoef_temperate {a : ℤ × ℤ → E3 → ℂ} (ha : ∀ q, (a q).HasTemperateGrowth)
    (i : (ℤ × ℤ) × Bool) : (realCoef a i).HasTemperateGrowth := by
  unfold realCoef
  split_ifs
  · exact Complex.hasTemperateGrowth_re.comp (ha i.1)
  · exact (Complex.hasTemperateGrowth_im.comp (ha i.1)).neg

theorem abs_realCoef_le {a : ℤ × ℤ → E3 → ℂ} {B : ℤ × ℤ → ℝ} (hB : ∀ q x, ‖a q x‖ ≤ B q)
    (i : (ℤ × ℤ) × Bool) (x : E3) : |realCoef a i x| ≤ B i.1 := by
  unfold realCoef
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (hB _ _)
  · rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans (hB _ _)

theorem fderiv_realCoef {a : ℤ × ℤ → E3 → ℂ} (i : (ℤ × ℤ) × Bool) {x : E3}
    (hd : DifferentiableAt ℝ (a i.1) x) (w : E3) :
    fderiv ℝ (realCoef a i) x w =
      if i.2 then (fderiv ℝ (a i.1) x w).re else -(fderiv ℝ (a i.1) x w).im := by
  unfold realCoef
  split_ifs
  · have := (Complex.reCLM.hasFDerivAt).comp x hd.hasFDerivAt
    rw [show (fun x => (a i.1 x).re) = Complex.reCLM ∘ a i.1 from rfl, this.fderiv]
    simp
  · have := ((Complex.imCLM.hasFDerivAt).comp x hd.hasFDerivAt).neg
    rw [show (fun x => -(a i.1 x).im) = -(Complex.imCLM ∘ a i.1) from rfl, this.fderiv]
    simp

theorem abs_fderiv_realCoef_le {a : ℤ × ℤ → E3 → ℂ} {B' : ℤ × ℤ → ℝ}
    (hd : ∀ q, Differentiable ℝ (a q)) (hB' : ∀ q x w, ‖fderiv ℝ (a q) x w‖ ≤ B' q * ‖w‖)
    (i : (ℤ × ℤ) × Bool) (x w : E3) : |fderiv ℝ (realCoef a i) x w| ≤ B' i.1 * ‖w‖ := by
  rw [fderiv_realCoef i (hd _ x)]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (hB' _ _ _)
  · rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans (hB' _ _ _)

/-- The re-summed gradient amplitude of the real family is the real part of the complex one. -/
theorem gradAmp_realIdx {a : ℤ × ℤ → E3 → ℂ} (hd : ∀ q, Differentiable ℝ (a q)) (P : ℝ)
    (S : Finset (ℤ × ℤ)) (v x : E3) (p : ℝ × ℝ × ℝ) :
    gradAmp (realIdx S) (realCoef a) (realPhi P) v x p =
      (∑ q ∈ S, fderiv ℝ (a q) x v * boxMode P q p.1 p.2.1).re := by
  unfold gradAmp
  rw [realIdx, Finset.sum_product, Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool, fderiv_realCoef (q, true) (hd q x), fderiv_realCoef (q, false) (hd q x)]
  simp only [realPhi, ite_true, Bool.false_eq_true, ite_false, Complex.mul_re]
  ring

theorem abs_gradAmp_realIdx_le {a : ℤ × ℤ → E3 → ℂ} (hd : ∀ q, Differentiable ℝ (a q))
    (P : ℝ) (S : Finset (ℤ × ℤ)) {C₁ : ℝ}
    (hG : ∀ v x θ s, ‖∑ q ∈ S, fderiv ℝ (a q) x v * boxMode P q θ s‖ ≤ C₁ * ‖v‖)
    (v x : E3) (p : ℝ × ℝ × ℝ) :
    |gradAmp (realIdx S) (realCoef a) (realPhi P) v x p| ≤ C₁ * ‖v‖ := by
  rw [gradAmp_realIdx hd]
  exact (Complex.abs_re_le_norm _).trans (hG _ _ _ _)

theorem sum_realIdx (S : Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℝ) :
    ∑ i ∈ realIdx S, g i.1 = 2 * ∑ q ∈ S, g q := by
  rw [realIdx, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool]; ring

theorem wNorm_phiWeight_le {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
    {φ : ℝ → ℝ → ℝ} (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2) (hφ1 : ∀ θ s, |φ θ s| ≤ 1) :
    wNorm (phiWeight lam κ χ φ) ≤ wNorm (anisoWeight lam κ χ) := by
  unfold wNorm
  refine integral_mono (AnisoAdm.integrable_phiWeight h hφc hφ1).norm h.integrable_weight.norm
    fun p => ?_
  simp only [phiWeight, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 _ _)

/-! ### The coefficients of #1563 as a real family for #1562 -/

section Coef

variable {P : ℝ} (hP : 0 < P)

/-- The coefficient `z ↦ c_{k,m}(z)` of `b(z, ·)`. -/
def ampCoef (b : E3 → ℝ → ℝ → ℂ) (q : ℤ × ℤ) (z : E3) : ℂ := boxCoeff hP (b z) q.1 q.2

/-- The coefficient bound `M_q = 8(1 + (P/π)²) G₁ L w_k w_m`. -/
def coefBound (P G₁ L : ℝ) (q : ℤ × ℤ) : ℝ := ampConst P * G₁ * L * (wt q.1 * wt q.2)

include hP in
/-- With `b(z, ·) = 0` off the ball `‖z - z₀‖ ≤ L`, #1563's bound on the ball is global. -/
theorem norm_ampCoef_le {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ L : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E3} (h₀ : ∀ θ s, b z₀ θ s = 0)
    (hL : 0 ≤ L) (hsupp : ∀ z, L < ‖z - z₀‖ → ∀ θ s, b z θ s = 0) (q : ℤ × ℤ) (z : E3) :
    ‖ampCoef hP b q z‖ ≤ coefBound P G₁ L q := by
  by_cases hz : ‖z - z₀‖ ≤ L
  · exact (sup_ampCoeff_le_of_C1 (L := L) hP H D h₀).1 z hz q.1 q.2
  · have e : b z = fun _ _ => (0 : ℂ) := funext fun θ => funext fun s => hsupp z (not_le.1 hz) θ s
    rw [ampCoef, e, boxCoeff_zero hP, norm_zero]
    · have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound z 0 0)
      have := ampConst_nonneg P
      have hw := (mul_pos (wt_pos q.1) (wt_pos q.2)).le
      unfold coefBound
      positivity

include hP in
theorem fderiv_ampCoef {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (q : ℤ × ℤ) (z : E3) :
    fderiv ℝ (ampCoef hP b q) z = boxDeriv P db z q.1 q.2 :=
  (hasFDerivAt_boxCoeff hP H q.1 q.2 z).fderiv

include hP in
theorem differentiable_ampCoef {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (q : ℤ × ℤ) : Differentiable ℝ (ampCoef hP b q) :=
  fun z => (hasFDerivAt_boxCoeff hP H q.1 q.2 z).differentiableAt

include hP in
theorem norm_fderiv_ampCoef_le {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ : ℝ}
    (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) (q : ℤ × ℤ) (z w : E3) :
    ‖fderiv ℝ (ampCoef hP b q) z w‖ ≤ ampConst P * G₁ * (wt q.1 * wt q.2) * ‖w‖ := by
  rw [fderiv_ampCoef hP H]
  exact ((boxDeriv P db z q.1 q.2).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (norm_boxDeriv_le hP H D z q.1 q.2) (norm_nonneg w))

include hP in
/-- #1563's re-summed gradient bound, in the form #1562's real family needs. -/
theorem norm_sum_fderiv_ampCoef_le {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ}
    {G₁ : ℝ} (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) (S : Finset (ℤ × ℤ))
    (v x : E3) (θ s : ℝ) :
    ‖∑ q ∈ S, fderiv ℝ (ampCoef hP b q) x v * boxMode P q θ s‖ ≤
      ampConst P * G₁ * wtSum ^ 2 * ‖v‖ := by
  have e : ∑ q ∈ S, fderiv ℝ (ampCoef hP b q) x v * boxMode P q θ s =
      truncDeriv P db S x θ s v := by
    unfold truncDeriv
    rw [sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [fderiv_ampCoef hP H, smul_apply, smul_eq_mul, boxMode, mul_comm]
  rw [e]
  exact norm_truncDeriv_apply_le hP H D S x θ s v

theorem sum_coefBound_le (P G₁ L : ℝ) (hPG : 0 ≤ ampConst P * G₁ * L) (S : Finset (ℤ × ℤ)) :
    ∑ i ∈ realIdx S, coefBound P G₁ L i.1 ≤ 2 * (ampConst P * G₁ * L * wtSum ^ 2) := by
  rw [sum_realIdx]
  unfold coefBound
  rw [← Finset.mul_sum]
  have := sum_wt_prod_le S
  gcongr

end Coef

/-! ### The bound for every finite truncation, with a constant uniform in `S` -/

/-- The `S`-uniform constant. With `M = 8(1 + (P/π)²) G₁ L Z²` (the coefficient sum),
`‖R_S‖ ≤ 2 M ‖w‖₁` and the weak constant is at most `6π²/√(…) · 2M + C₁ 3π²/(2√(λκ_min))`,
`C₁ = 8(1 + (P/π)²) G₁ Z²`. -/
def unifConst (lam κm K a₀ P G₁ L : ℝ) (κ χ : ℝ → ℝ) : ℝ :=
  √(lam * (2 * (ampConst P * G₁ * L * wtSum ^ 2) * wNorm (anisoWeight lam κ χ)) ^ 2 +
    3 * (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (2 * (ampConst P * G₁ * L * wtSum ^ 2)) +
      ampConst P * G₁ * wtSum ^ 2 * (3 * π ^ 2 / √(lam * κm)) / 2) ^ 2 / 4)

theorem sqrt_le_sqrt_of_le {lam X X' Y Y' : ℝ} (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hXX : X ≤ X')
    (hY : 0 ≤ Y) (hYY : Y ≤ Y') :
    √(lam * X ^ 2 + 3 * Y ^ 2 / 4) ≤ √(lam * X' ^ 2 + 3 * Y' ^ 2 / 4) := by
  apply Real.sqrt_le_sqrt
  have h1 : X ^ 2 ≤ X' ^ 2 := pow_le_pow_left₀ hX hXX 2
  have h2 : Y ^ 2 ≤ Y' ^ 2 := pow_le_pow_left₀ hY hYY 2
  nlinarith [mul_le_mul_of_nonneg_left h1 hlam]

section Uniform

variable {P : ℝ} (hP : 0 < P) {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ L : ℝ}
  (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E3} (h₀ : ∀ θ s, b z₀ θ s = 0)
  (hL : 0 ≤ L) (hsupp : ∀ z, L < ‖z - z₀‖ → ∀ θ s, b z θ s = 0)
  (hcT : ∀ q, (ampCoef hP b q).HasTemperateGrowth) (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- `R_S = (T_S + T_S*)/2` on `L²` for the real form of the truncation `T_S` of `b`. -/
def truncSymL2 (S : Finset (ℤ × ℤ)) : Lp (α := E3) ℂ 2 →ₗ[ℂ] Lp (α := E3) ℂ 2 :=
  factSymL2 (realIdx S) h (φ := realPhi P) (fun i => continuous_realPhi P i)
    (fun i => abs_realPhi_le P i) (c := realCoef (ampCoef hP b))
    (fun i => realCoef_temperate hcT i) (B := fun i => coefBound P G₁ L i.1)
    (fun i x => abs_realCoef_le (norm_ampCoef_le hP H D h₀ hL hsupp) i x) A

include H D h₀ hL hsupp in
/-- **Every finite truncation is absorbed, uniformly in `S`.** -/
theorem norm_inner_truncSymL2_le {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (S : Finset (ℤ × ℤ)) (f : 𝓢(E3, ℂ)) :
    ‖⟪truncSymL2 hP h H D h₀ hL hsupp hcT A S (f.toLp 2), f.toLp 2⟫‖ ≤
      unifConst lam κm K a₀ P G₁ L κ χ * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have hAc := ampConst_nonneg P
  have hM : 0 ≤ ampConst P * G₁ * L := by positivity
  have hC₁ : 0 ≤ ampConst P * G₁ * wtSum ^ 2 := by positivity
  have key := norm_inner_factSymL2_le_halfSobolev (realIdx S) h (φ := realPhi P)
    (fun i => continuous_realPhi P i) (fun i => abs_realPhi_le P i)
    (c := realCoef (ampCoef hP b)) (fun i => realCoef_temperate hcT i)
    (B := fun i => coefBound P G₁ L i.1)
    (fun i x => abs_realCoef_le (norm_ampCoef_le hP H D h₀ hL hsupp) i x) A
    (B' := fun i => ampConst P * G₁ * (wt i.1.1 * wt i.1.2))
    (abs_fderiv_realCoef_le (differentiable_ampCoef hP H) (norm_fderiv_ampCoef_le hP H D))
    hC₁ (abs_gradAmp_realIdx_le (differentiable_ampCoef hP H) P S
      (norm_sum_fderiv_ampCoef_le hP H D S)) ha₀ hA f
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ξ => ?_))
  · have hB0 : ∀ i : (ℤ × ℤ) × Bool, 0 ≤ coefBound P G₁ L i.1 := fun i => by
      have := (mul_pos (wt_pos i.1.1) (wt_pos i.1.2)).le
      unfold coefBound; positivity
    have hsum := sum_coefBound_le P G₁ L hM S
    have hwA : 0 ≤ wNorm (anisoWeight lam κ χ) := integral_nonneg fun _ => norm_nonneg _
    have hX : ∑ i ∈ realIdx S, coefBound P G₁ L i.1 * wNorm (phiWeight lam κ χ (realPhi P i)) ≤
        2 * (ampConst P * G₁ * L * wtSum ^ 2) * wNorm (anisoWeight lam κ χ) := by
      calc _ ≤ ∑ i ∈ realIdx S, coefBound P G₁ L i.1 * wNorm (anisoWeight lam κ χ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (wNorm_phiWeight_le h (continuous_realPhi P i) (abs_realPhi_le P i)) (hB0 i)
        _ = (∑ i ∈ realIdx S, coefBound P G₁ L i.1) * wNorm (anisoWeight lam κ χ) := by
            rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum hwA
    have hX0 : 0 ≤ ∑ i ∈ realIdx S, coefBound P G₁ L i.1 *
        wNorm (phiWeight lam κ χ (realPhi P i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hB0 i) (integral_nonneg fun _ => norm_nonneg _)
    have hY0 := weakConst_nonneg (lam := lam) (κm := κm) (K := K) (a₀ := a₀) (realIdx S) hC₁ hB0
    have hY : weakConst lam κm K a₀ (ampConst P * G₁ * wtSum ^ 2) (realIdx S)
        (fun i => coefBound P G₁ L i.1) ≤
        6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (2 * (ampConst P * G₁ * L * wtSum ^ 2)) +
          ampConst P * G₁ * wtSum ^ 2 * (3 * π ^ 2 / √(lam * κm)) / 2 := by
      unfold weakConst
      have : 0 ≤ 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) := by positivity
      have := mul_le_mul_of_nonneg_left hsum this
      linarith
    exact sqrt_le_sqrt_of_le h.lam_pos.le hX0 hX hY0 hY
  · have := (Real.sqrt_pos.2 h.lam_pos).trans_le (sqrt_le_halfWeight (lam := lam) ξ)
    positivity

end Uniform

/-! ### Amplitude operators and the identification with #1542's family -/

section Amp

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- The line operator with a general real amplitude `a(x, θ, s)` at the base point:
`(N_a f)(x) = ∫ a(x, θ, s) w(θ, s, t) f(x + t D(θ, s))`. -/
def ampOp (lam : ℝ) (κ χ : ℝ → ℝ) (a : E3 → ℝ → ℝ → ℝ) (f : E3 → ℂ) (x : E3) : ℂ :=
  ∫ p, ((a x p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * f (x + p.2.2 • anisoDir A p.1 p.2.1)
    ∂paramMeasure

/-- The same with the amplitude at the far end of the line, `a(x + t D(θ, s), θ, s)`. -/
def adjAmpOp (lam : ℝ) (κ χ : ℝ → ℝ) (a : E3 → ℝ → ℝ → ℝ) (f : E3 → ℂ) (x : E3) : ℂ :=
  ∫ p, ((a (x + p.2.2 • anisoDir A p.1 p.2.1) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) *
    f (x + p.2.2 • anisoDir A p.1 p.2.1) ∂paramMeasure

/-- The quadratic form `½(⟨f, N_a f⟩ + ⟨f, N_a* f⟩)` of the symmetric part. -/
def ampForm (lam : ℝ) (κ χ : ℝ → ℝ) (a : E3 → ℝ → ℝ → ℝ) (f : E3 → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((∫ x, conj (f x) * ampOp A lam κ χ a f x) +
    ∫ x, conj (f x) * adjAmpOp A lam κ χ a f x)

theorem exists_norm_le_schwartz (f : 𝓢(E3, ℂ)) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C :=
  ⟨‖f.toBoundedContinuousFunction‖, norm_nonneg _,
    fun x => f.toBoundedContinuousFunction.norm_coe_le_norm x⟩

theorem integrable_weight_mul {W : ℝ × ℝ × ℝ → ℝ} (hWi : Integrable W paramMeasure)
    {g : ℝ × ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) :
    Integrable (fun p => (W p : ℂ) * g p) paramMeasure :=
  hWi.ofReal.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hC)

end Amp

section Ident

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ) (A : Matrix (Fin 2) (Fin 2) ℝ)
  {ι : Type*} (S : Finset ι) {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ}
  (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)

theorem continuous_anisoDir_p (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ => anisoDir A p.1 p.2.1 :=
  (continuous_anisoDir A).comp (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

theorem continuous_shift (x : E3) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ => x + p.2.2 • anisoDir A p.1 p.2.1 :=
  continuous_const.add ((continuous_snd.comp continuous_snd).smul (continuous_anisoDir_p A))

include h hφc hφ1 in
/-- `factOp` is the amplitude operator of `a = Σ_k c_k φ_k`. -/
theorem factOp_eq_ampOp (f : 𝓢(E3, ℂ)) (x : E3) :
    factOp lam κ χ A S c φ (f : E3 → ℂ) x =
      ampOp A lam κ χ (fun x θ s => ∑ k ∈ S, c k x * φ k θ s) f x := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_schwartz f
  have hI : ∀ k, Integrable (fun p : ℝ × ℝ × ℝ => (c k x : ℂ) *
      ((phiWeight lam κ χ (φ k) p : ℂ) * f (x + p.2.2 • anisoDir A p.1 p.2.1))) paramMeasure :=
    fun k => (integrable_weight_mul (AnisoAdm.integrable_phiWeight h (hφc k) (hφ1 k))
      (f.continuous.comp (continuous_shift x A)) fun p => hC _).const_mul _
  unfold factOp genOp ampOp
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => hI k]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [phiWeight, Finset.sum_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

include h hφc hφ1 in
/-- `factAdj` is the far-end amplitude operator of `a = Σ_k c_k φ_k`. -/
theorem factAdj_eq_adjAmpOp (hc : ∀ k, (c k).HasTemperateGrowth) (f : 𝓢(E3, ℂ)) (x : E3) :
    AnisoAdm.factAdj (lam := lam) (κ := κ) (χ := χ) A S c φ f x =
      adjAmpOp A lam κ χ (fun x θ s => ∑ k ∈ S, c k x * φ k θ s) f x := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_schwartz f
  have hI : ∀ k, Integrable (fun p : ℝ × ℝ × ℝ => (phiWeight lam κ χ (φ k) p : ℂ) *
      ((SchwartzMap.smulLeftCLM ℂ (c k) f : 𝓢(E3, ℂ)) (x + p.2.2 • anisoDir A p.1 p.2.1)))
      paramMeasure := fun k => by
    obtain ⟨C', -, hC'⟩ := exists_norm_le_schwartz (SchwartzMap.smulLeftCLM ℂ (c k) f)
    exact integrable_weight_mul (AnisoAdm.integrable_phiWeight h (hφc k) (hφ1 k))
      ((SchwartzMap.smulLeftCLM ℂ (c k) f).continuous.comp (continuous_shift x A))
      fun p => hC' _
  unfold AnisoAdm.factAdj genOp adjAmpOp
  rw [← integral_finsetSum _ fun k _ => hI k]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [smulLeftCLM_apply_apply (hc _), phiWeight, Finset.sum_mul, Complex.real_smul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Ident

/-! ### Dominated convergence through the amplitude operators -/

section Limit

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ) (A : Matrix (Fin 2) (Fin 2) ℝ)
  {P : ℝ} (hχ : ∀ s, P ≤ |s| → χ s = 0)
  {a : Finset (ℤ × ℤ) → E3 → ℝ → ℝ → ℝ} {aL : E3 → ℝ → ℝ → ℝ} {M : ℝ}
  (ha_c : ∀ S, Continuous fun q : E3 × ℝ × ℝ => a S q.1 q.2.1 q.2.2)
  (ha_b : ∀ S x θ s, |a S x θ s| ≤ M)
  (ha_l : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
    Tendsto (fun S => a S x θ s) atTop (𝓝 (aL x θ s)))

theorem ae_mem_Ioc_param : ∀ᵐ p ∂paramMeasure, p.1 ∈ Set.Ioc 0 (2 * π) := by
  have e : paramMeasure = (volume.prod volume).restrict (Set.Ioc (0 : ℝ) (2 * π) ×ˢ Set.univ) := by
    rw [paramMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  exact hp.1

include hχ ha_l in
/-- Pointwise convergence of the integrand, at a.e. parameter `p`, for any base point `y`. -/
theorem ae_tendsto_amp (y : ℝ × ℝ × ℝ → E3) (g : ℝ × ℝ × ℝ → ℂ) :
    ∀ᵐ p ∂paramMeasure, Tendsto (fun S => ((a S (y p) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ)
      * g p) atTop (𝓝 (((aL (y p) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * g p)) := by
  filter_upwards [ae_mem_Ioc_param] with p hp
  by_cases hw : anisoWeight lam κ χ p = 0
  · simp only [hw, mul_zero, Complex.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  · have hs : p.2.1 ∈ Set.Ioc (-P) P := by
      have hχ0 : χ p.2.1 ≠ 0 := fun h0 => hw (by simp [anisoWeight, h0])
      have hlt : |p.2.1| < P := lt_of_not_ge fun hge => hχ0 (hχ _ hge)
      exact ⟨(abs_lt.1 hlt).1, (abs_lt.1 hlt).2.le⟩
    have hc : Continuous fun r : ℝ => ((r * anisoWeight lam κ χ p : ℝ) : ℂ) * g p := by fun_prop
    exact (hc.tendsto _).comp (ha_l _ _ _ hp hs)

include h hχ ha_c ha_b ha_l in
/-- **Inner dominated convergence**, over the line parameters, for any continuous base point. -/
theorem tendsto_integral_amp {y : ℝ × ℝ × ℝ → E3} (hy : Continuous y) {g : ℝ × ℝ × ℝ → ℂ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) :
    Tendsto (fun S => ∫ p, ((a S (y p) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * g p
      ∂paramMeasure) atTop
      (𝓝 (∫ p, ((aL (y p) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * g p ∂paramMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => M * ‖anisoWeight lam κ χ p‖ * C) (Eventually.of_forall fun S => ?_)
    (Eventually.of_forall fun S => Eventually.of_forall fun p => ?_)
    ((h.integrable_weight.norm.const_mul M).mul_const C) (ae_tendsto_amp hχ ha_l y g)
  · have h1 : Continuous fun p : ℝ × ℝ × ℝ => a S (y p) p.1 p.2.1 :=
      (ha_c S).comp (hy.prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have h2 := h.continuous_weight
    exact (((Complex.continuous_ofReal.comp (h1.mul h2))).mul hg).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, norm_mul]
    have hM : 0 ≤ M := (abs_nonneg _).trans (ha_b S 0 0 0)
    have := ha_b S (y p) p.1 p.2.1
    rw [Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (hC p) (norm_nonneg _)
      (by positivity)

include h ha_c in
theorem continuous_amp_integrand (S : Finset (ℤ × ℤ)) {y : E3 → ℝ × ℝ × ℝ → E3}
    (hy : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => y q.1 q.2) {g : E3 → ℝ × ℝ × ℝ → ℂ}
    (hg : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => g q.1 q.2) :
    Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
      ((a S (y q.1 q.2) q.2.1 q.2.2.1 * anisoWeight lam κ χ q.2 : ℝ) : ℂ) * g q.1 q.2 := by
  have h1 : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => a S (y q.1 q.2) q.2.1 q.2.2.1 :=
    (ha_c S).comp (f := fun q : E3 × (ℝ × ℝ × ℝ) => (y q.1 q.2, q.2.1, q.2.2.1))
      (hy.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have h2 : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => anisoWeight lam κ χ q.2 :=
    h.continuous_weight.comp continuous_snd
  exact (Complex.continuous_ofReal.comp (h1.mul h2)).mul hg

include ha_b in
theorem norm_amp_integrand_le (S : Finset (ℤ × ℤ)) (x' : E3) (p : ℝ × ℝ × ℝ) {u : ℂ} {C : ℝ}
    (hC : ‖u‖ ≤ C) :
    ‖((a S x' p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * u‖ ≤
      M * ‖anisoWeight lam κ χ p‖ * C := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha_b S 0 0 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (ha_b S _ _ _) (norm_nonneg _)) hC
    (norm_nonneg _) (by positivity)

include h ha_c ha_b in
/-- Each line integral is continuous in the base point. -/
theorem continuous_integral_amp (S : Finset (ℤ × ℤ)) {y : E3 → ℝ × ℝ × ℝ → E3}
    (hy : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => y q.1 q.2) {g : E3 → ℝ × ℝ × ℝ → ℂ}
    (hg : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => g q.1 q.2) {C : ℝ} (hC : ∀ x p, ‖g x p‖ ≤ C) :
    Continuous fun x => ∫ p, ((a S (y x p) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * g x p
      ∂paramMeasure := by
  have hF := continuous_amp_integrand h ha_c S hy hg
  refine continuous_of_dominated (bound := fun p => M * ‖anisoWeight lam κ χ p‖ * C)
    (fun x => (hF.comp (f := fun p : ℝ × ℝ × ℝ => (x, p))
      (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun p => norm_amp_integrand_le ha_b S _ p (hC x p))
    ((h.integrable_weight.norm.const_mul M).mul_const C)
    (Eventually.of_forall fun p => hF.comp (f := fun x : E3 => (x, p))
      (continuous_id.prodMk continuous_const))

include h ha_b in
/-- Each line integral is bounded by `M ‖w‖₁ C`. -/
theorem norm_integral_amp_le (S : Finset (ℤ × ℤ)) (x' : ℝ × ℝ × ℝ → E3) {g : ℝ × ℝ × ℝ → ℂ}
    {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) :
    ‖∫ p, ((a S (x' p) p.1 p.2.1 * anisoWeight lam κ χ p : ℝ) : ℂ) * g p ∂paramMeasure‖ ≤
      M * (∫ p, ‖anisoWeight lam κ χ p‖ ∂paramMeasure) * C := by
  refine (norm_integral_le_of_norm_le ((h.integrable_weight.norm.const_mul M).mul_const C)
    (Eventually.of_forall fun p => norm_amp_integrand_le ha_b S _ p (hC p))).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul]

theorem continuous_shift2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun q : E3 × (ℝ × ℝ × ℝ) => q.1 + q.2.2.2 • anisoDir A q.2.1 q.2.2.1 :=
  continuous_fst.add ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
    ((continuous_anisoDir_p A).comp continuous_snd))

include h hχ ha_c ha_b ha_l in
/-- **Outer dominated convergence**: `∫ conj f · N_{a_S} f → ∫ conj f · N_a f`. -/
theorem tendsto_integral_conj_amp {y : E3 → ℝ × ℝ × ℝ → E3}
    (hy : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => y q.1 q.2) (f : 𝓢(E3, ℂ)) :
    Tendsto (fun S => ∫ x, conj (f x) * ∫ p, ((a S (y x p) p.1 p.2.1 *
      anisoWeight lam κ χ p : ℝ) : ℂ) * f (x + p.2.2 • anisoDir A p.1 p.2.1) ∂paramMeasure)
      atTop (𝓝 (∫ x, conj (f x) * ∫ p, ((aL (y x p) p.1 p.2.1 *
        anisoWeight lam κ χ p : ℝ) : ℂ) * f (x + p.2.2 • anisoDir A p.1 p.2.1) ∂paramMeasure)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_schwartz f
  have hM : 0 ≤ M := (abs_nonneg _).trans (ha_b ∅ 0 0 0)
  have hg : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
      f (q.1 + q.2.2.2 • anisoDir A q.2.1 q.2.2.1) := f.continuous.comp (continuous_shift2 A)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f x‖ * (M * (∫ p, ‖anisoWeight lam κ χ p‖ ∂paramMeasure) * C))
    (Eventually.of_forall fun S => ?_) (Eventually.of_forall fun S => Eventually.of_forall
      fun x => ?_) (f.integrable.norm.mul_const _) (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_conj.comp f.continuous).mul (continuous_integral_amp h ha_c ha_b S
      hy hg fun x p => hC _)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_integral_amp_le h ha_b S _ fun p => hC _)
      (norm_nonneg _)
  · exact tendsto_const_nhds.mul (tendsto_integral_amp h hχ ha_c ha_b ha_l
      (hy.comp (f := fun p : ℝ × ℝ × ℝ => (x, p)) (Continuous.prodMk_right x))
      (f.continuous.comp (continuous_shift x A)) fun p => hC _)

end Limit

/-! ### The limit `S → ∞` -/

section Headline

variable {P : ℝ} (hP : 0 < P) {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  {b : E3 → ℝ → ℝ → ℂ} {db : E3 → ℝ → ℝ → E3 →L[ℝ] ℂ} {G₁ L : ℝ}
  (H : AmpC1 b db G₁) (D : AmpDerivSmooth P db G₁) {z₀ : E3} (h₀ : ∀ θ s, b z₀ θ s = 0)
  (hL : 0 ≤ L) (hsupp : ∀ z, L < ‖z - z₀‖ → ∀ θ s, b z θ s = 0)
  (hcT : ∀ q, (ampCoef hP b q).HasTemperateGrowth) (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- The real form `Σ_{i} c_i(x) φ_i(θ, s) = Re T_S(x, θ, s)` of the truncation. -/
def realAmp (b : E3 → ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)) (x : E3) (θ s : ℝ) : ℝ :=
  ∑ i ∈ realIdx S, realCoef (ampCoef hP b) i x * realPhi P i θ s

include hcT in
theorem continuous_realAmp (S : Finset (ℤ × ℤ)) :
    Continuous fun q : E3 × ℝ × ℝ => realAmp hP b S q.1 q.2.1 q.2.2 := by
  unfold realAmp
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((realCoef_temperate hcT i).1.continuous.comp continuous_fst).mul
    ((continuous_realPhi P i).comp continuous_snd)

include H D h₀ hL hsupp in
theorem abs_realAmp_le (S : Finset (ℤ × ℤ)) (x : E3) (θ s : ℝ) :
    |realAmp hP b S x θ s| ≤ ampConst P * G₁ * L * wtSum ^ 2 := by
  unfold realAmp
  rw [sum_realCoef_mul]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have e : ∀ q ∈ S, ‖ampCoef hP b q x * boxMode P q θ s‖ ≤ coefBound P G₁ L q := fun q _ => by
    rw [norm_mul, norm_boxMode, mul_one]; exact norm_ampCoef_le hP H D h₀ hL hsupp q x
  refine (Finset.sum_le_sum e).trans ?_
  unfold coefBound
  rw [← Finset.mul_sum]
  have hG₁ : 0 ≤ G₁ := (norm_nonneg _).trans (H.bound 0 0 0)
  have := ampConst_nonneg P
  have hM : 0 ≤ ampConst P * G₁ * L := by positivity
  exact mul_le_mul_of_nonneg_left (sum_wt_prod_le S) hM

theorem tendsto_realAmp {x : E3} {θ s : ℝ}
    (hconv : HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s)) :
    Tendsto (fun S => realAmp hP b S x θ s) atTop (𝓝 (b x θ s).re) := by
  have e : (fun S => realAmp hP b S x θ s) =
      fun S => (∑ q ∈ S, ampCoef hP b q x * boxMode P q θ s).re := by
    funext S; exact sum_realCoef_mul _ _ _ _ _ _
  rw [e]
  exact (Complex.continuous_re.tendsto _).comp hconv

include hcT in
/-- The form of `R_S` on a Schwartz function is the amplitude form of `Re T_S`. -/
theorem inner_truncSymL2_eq (S : Finset (ℤ × ℤ)) (f : 𝓢(E3, ℂ)) :
    ⟪f.toLp 2, truncSymL2 hP h H D h₀ hL hsupp hcT A S (f.toLp 2)⟫ =
      ampForm A lam κ χ (realAmp hP b S) f := by
  unfold truncSymL2 factSymL2 ampForm
  rw [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right, inner_add_right, inner_factL2,
    inner_factAdjL2]
  congr 2
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [factOp_eq_ampOp h A _ (fun i => continuous_realPhi P i) (fun i => abs_realPhi_le P i)]
    rfl
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [factAdj_eq_adjAmpOp h A _ (fun i => continuous_realPhi P i) (fun i => abs_realPhi_le P i)
      (fun i => realCoef_temperate hcT i)]
    rfl

include h H D h₀ hL hsupp hcT in
/-- **Headline (BR-11b-7).** The symmetric form of the line operator with real amplitude `Re b`
is absorbed: `|½(⟨f, N_{Re b} f⟩ + ⟨f, N_{Re b}* f⟩)| ≤ C ∫ |𝓕 f|² / √(λ + π²|ξ|²)`, with
`C = unifConst` (`O(L)` from the coefficients, plus a gradient term `O(λ^{-1/2})` with no factor
`L`). `Im b` is not covered. -/
theorem norm_ampForm_le_halfSobolev (hχ : ∀ s, P ≤ |s| → χ s = 0)
    (hconv : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (f : 𝓢(E3, ℂ)) :
    ‖ampForm A lam κ χ (fun x θ s => (b x θ s).re) f‖ ≤
      unifConst lam κm K a₀ P G₁ L κ χ * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hc := continuous_realAmp hP hcT
  have hb := abs_realAmp_le hP H D h₀ hL hsupp
  have hl : ∀ x θ s, θ ∈ Set.Ioc 0 (2 * π) → s ∈ Set.Ioc (-P) P →
      Tendsto (fun S => realAmp hP b S x θ s) atTop (𝓝 (b x θ s).re) :=
    fun x θ s hθ hs => tendsto_realAmp hP (hconv x θ s hθ hs)
  have hT1 := tendsto_integral_conj_amp h A hχ hc hb hl
    (y := fun x _ => x) continuous_fst f
  have hT2 := tendsto_integral_conj_amp h A hχ hc hb hl
    (y := fun x p => x + p.2.2 • anisoDir A p.1 p.2.1) (continuous_shift2 A) f
  have hT : Tendsto (fun S => ampForm A lam κ χ (realAmp hP b S) f) atTop
      (𝓝 (ampForm A lam κ χ (fun x θ s => (b x θ s).re) f)) := by
    unfold ampForm ampOp adjAmpOp
    exact tendsto_const_nhds.mul (hT1.add hT2)
  refine le_of_tendsto' hT.norm fun S => ?_
  rw [← inner_truncSymL2_eq hP h H D h₀ hL hsupp hcT A S f, norm_inner_symm]
  exact norm_inner_truncSymL2_le hP h H D h₀ hL hsupp hcT A ha₀ hA S f

include hP in
/-- The pointwise expansion `Σ_q c_q(x) e_q(θ, s) = b(x, θ, s)` on the box, from #1554. -/
theorem hasSum_ampCoef_of_boxSmooth (G : ∀ z, BoxSmooth P (b z))
    (hGb : ∀ z, ∃ A, (∀ θ s, ‖b z θ s‖ ≤ A) ∧ (∀ θ s, ‖(G z).gss θ s‖ ≤ A) ∧
      (∀ θ s, ‖(G z).gtt θ s‖ ≤ A) ∧ ∀ θ s, ‖(G z).gttss θ s‖ ≤ A)
    (x : E3) (θ s : ℝ) (hθ : θ ∈ Set.Ioc 0 (2 * π)) (hs : s ∈ Set.Ioc (-P) P) :
    HasSum (fun q => ampCoef hP b q x * boxMode P q θ s) (b x θ s) := by
  obtain ⟨A₀, h00, h02, h20, h22⟩ := hGb x
  exact hasSum_boxCoeff hP (G x) h00 h02 h20 h22 hθ hs

theorem boxCoeff_const_mul (g : ℝ → ℝ → ℂ) (r : ℂ) (k m : ℤ) :
    boxCoeff hP (fun θ s => r * g θ s) k m = r * boxCoeff hP g k m := by
  unfold boxCoeff tCoeff sCoeff
  simp_rw [fourierCoeffOn.const_mul]

end Headline

end MathlibExt.Analysis.Scattering.SeriesAngularLimitL2Absorption3D
