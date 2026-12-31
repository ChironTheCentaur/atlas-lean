/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Ring.Units
public import MathlibExt.Analysis.Scattering.GaugeOpLocal3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D

/-!
# Frozen Hodge split for the curved scattering 2-tensor gradient (tensor rigidity step 4f)

In box `j`'s linearised chart (`ℝ³`, Lebesgue measure, `#1677/#1689` conventions: `Sym⁶` basis,
Mathlib `𝓕`, `⟨ζ⟩² = F² + Σ (2πν_k)²`), let `d_j = dScatCurvedOp F a₁ a₂ b` be the frozen
curved scattering symmetric gradient (`∂₀ − F`, bend coupling `(2a₁, 2a₂, 2√2 b) v₀`) and
`δ_j = divScatCurvedOp` its `L²`-adjoint. Their symbols at Mathlib frequency `ν` are
`dHat F a₁ a₂ b ν` and `divHat F a₁ a₂ b ν = (dHat …)†`.

## Main results

Parameters are `Admissible K F a₁ a₂ b`: `0 < F`, `|a₁|, |a₂|, |b| ≤ K`, `12 K ≤ F`
(`admissible_of_bend`: every point of `#1705`'s parameter set with `12 κ_max ≤ Flo`).

* (H1) `dHat_lower`: `‖d̂(ν) a‖² ≥ ⟨ζ⟩²/8 · ‖a‖²` for every `ν`, i.e.
  `σ_min(δ̂ d̂) ≥ c_H ⟨ζ⟩²`, `c_H = 1/8`. Route: the exact identity `two_norm_sq_principal`
  `2‖ζ ⊙ a‖² = ⟨ζ⟩²‖a‖² + |⟪ζ, a⟫|²` (F-shifted complex `ζ`), the bend is order `0` and is
  absorbed since `F ≥ 12 K`. `dHat_upper`: `‖d̂(ν) a‖² ≤ 3 ⟨ζ⟩² ‖a‖²`.
* (H2) `pGrad = d̂ (δ̂ d̂)⁻¹ δ̂` pointwise (`pGrad_idem`, `inner_pGrad`, `divHat_sub_pGrad`,
  `pGrad_dHat`), and on `L²(ℝ³; Sym⁶)`: `pGradL2 = 𝓕⁻¹ pGrad 𝓕` with `isIdempotentElem_pGradL2`,
  `isSelfAdjoint_pGradL2` (an orthogonal projection), `pSolL2 = I − pGradL2`, `hodge_split`, and
  `divHat_pSolL2_ae` / `divNegSq_pSolL2`: `δ_j P^sol_j w = 0`.
* (H3) `norm_sq_pGradL2_le`: `‖P^grad_j w‖² ≤ 8 ‖δ_j w‖²_{H⁻¹_F}` for every `w ∈ L²`, with
  `‖δ_j w‖²_{H⁻¹_F} := divNegSq = ∫ ‖δ̂(ν) ŵ(ν)‖² / ⟨ζ⟩²`; `norm_pGradL2_le`: `C_H = √8`.
  (This beats the brief's `C_H = (sup|d̂|/⟨ζ⟩)/c_H = 8√3`: only `c_H` enters.)
* Vector wrappers: `sqrt_negSob1_vec_le` (H-zero for a 3-vector), `sqrt_negSob1_errOp_vec_le`
  (H-first in #1713's `HFirst` shape, `C₁ = √3 · max (15 A) (15 A₁ + 4 A₂)`, `x ≤ 1/R`, `F ≥ 1`).
* `divNegSq_eq_sum_negSob1` / `divNegSq_toLp_schwartz`: `divNegSq w = Σ_l negSob1 F ((δ_j w)_l)`.
* (H4) all constants are absolute (`1/8`, `3`, `√8`); the only condition is `F ≥ 12 κ_max`.
* H-zero `negSob1_mul_le` / `sqrt_negSob1_mul_le`: `‖c w‖_{H⁻¹_F} ≤ (‖c‖∞/F) ‖w‖_{L²}` in the
  repo's `GaugeOpLocal3D.negSob1` (weight `⟨ζ⟩⁻²`, dual of `‖∇φ‖² + F²‖φ‖²`), for every
  bounded measurable `c` and `w ∈ L¹ ∩ L²`.
* H-first `sqrt_negSob1_errOp_le`: the first-order freezing error `(δ_j − δ_F)(φ_j u)` (4e-i's
  `errOp`) with coefficient difference `|c| ≤ A·τ x_j R`, `|∂c| ≤ A₁`, `|d| ≤ A₂` has
  `‖·‖_{H⁻¹_F} ≤ (15 A τ x_j R + 15 A₁/F + 4 A₂/F) ‖φ_j u‖`, from 4e-op-F's
  `negSob1_errOp_le` (which goes through `negSob1_coeff_deriv_le`).
* Control `dHat_lower_fails_F_zero`: at `F = 0` and bend `0` the symbol vanishes at `ν = 0`.

## Scope

Constant coefficients, `L²(ℝ³)` with Lebesgue measure (box `j`'s lin chart). `divNegSq` is stated
on the Fourier side and identified with `Σ_l negSob1 F ((δ_j w)_l)` by `divNegSq_eq_sum_negSob1`
(any `w ∈ L²` whose `δ_j w` is given by functions) and `divNegSq_toLp_schwartz` (Schwartz `w`).
No mathematical novelty is claimed: the frozen Hodge decomposition is the solenoidal-gauge step of
Stefanov–Uhlmann–Vasy.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
  J. Anal. Math. 136 (2018), 151–208.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D

open Real MeasureTheory
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-- Frequency space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Symmetric 2-tensors in the orthonormal `Sym²(ℝ³)` basis (same as `ScatTensorDefs3D.Sym6`). -/
abbrev S6 := EuclideanSpace ℂ (Fin 6)
/-- Complex 3-vectors (same as `ScatTensorDefs3D.Vec3C`). -/
abbrev V3 := EuclideanSpace ℂ (Fin 3)

/-- The shifted weight `⟨ζ⟩² = F² + Σ (2π ν_k)²` (Mathlib `𝓕` convention, `#1677/#1689`). -/
def zetaSq (F : ℝ) (ν : E3) : ℝ :=
  F ^ 2 + (2 * π * ν 0) ^ 2 + (2 * π * ν 1) ^ 2 + (2 * π * ν 2) ^ 2

lemma zetaSq_pos {F : ℝ} (hF : 0 < F) (ν : E3) : 0 < zetaSq F ν := by
  unfold zetaSq; positivity

lemma sq_le_zetaSq (F : ℝ) (ν : E3) : F ^ 2 ≤ zetaSq F ν := by
  unfold zetaSq; nlinarith [sq_nonneg (2 * π * ν 0), sq_nonneg (2 * π * ν 1),
    sq_nonneg (2 * π * ν 2)]

/-- Frozen parameters `(F, a₁, a₂, b)` of box `j`: `F > 0`, bend bounded by `K`, `F ≥ 12 K`. -/
structure Admissible (K F a₁ a₂ b : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  a₁_le : |a₁| ≤ K
  a₂_le : |a₂| ≤ K
  b_le : |b| ≤ K
  F_ge : 12 * K ≤ F
  F_pos : 0 < F


/-! ## 1. The frozen symbols `d̂_j(ν)`, `δ̂_j(ν) = d̂_j(ν)†` -/

/-- Components of `d̂(ν) a` (frozen `dScatCurved` at Mathlib frequency `2πν`). -/
def dFun (F a₁ a₂ b : ℝ) (ν : E3) (a : V3) : S6 :=
  WithLp.toLp 2 (dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) (fun j => a j))

/-- Components of `δ̂(ν) u` (frozen `divScatCurved`). -/
def divFun (F a₁ a₂ b : ℝ) (ν : E3) (u : S6) : V3 :=
  WithLp.toLp 2 (divScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2)
    (fun i => u i))

/-- The frozen symmetric gradient symbol as a continuous linear map `ℂ³ → Sym⁶`. -/
def dHat (F a₁ a₂ b : ℝ) (ν : E3) : V3 →L[ℂ] S6 :=
  LinearMap.toContinuousLinearMap
    { toFun := dFun F a₁ a₂ b ν
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [dFun, dScatCurved] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [dFun, dScatCurved] <;> ring }

/-- The frozen divergence symbol `ℂ⁶ → ℂ³`. -/
def divHat (F a₁ a₂ b : ℝ) (ν : E3) : S6 →L[ℂ] V3 :=
  LinearMap.toContinuousLinearMap
    { toFun := divFun F a₁ a₂ b ν
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [divFun, divScatCurved] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [divFun, divScatCurved] <;> ring }

lemma dHat_apply (F a₁ a₂ b : ℝ) (ν : E3) (a : V3) (i : Fin 6) :
    dHat F a₁ a₂ b ν a i =
      dScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) (fun j => a j) i := rfl

lemma divHat_apply (F a₁ a₂ b : ℝ) (ν : E3) (u : S6) (j : Fin 3) :
    divHat F a₁ a₂ b ν u j =
      divScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1) (2 * π * ν 2) (fun i => u i) j := rfl

/-- `δ̂_j(ν)` is the Hermitian adjoint of `d̂_j(ν)` (so `δ_j` is the `L²`-adjoint of `d_j`). -/
theorem divHat_eq_adjoint (F a₁ a₂ b : ℝ) (ν : E3) :
    divHat F a₁ a₂ b ν = ContinuousLinearMap.adjoint (dHat F a₁ a₂ b ν) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u a
  have h := inner_dScatCurved_eq_inner_divScatCurved F a₁ a₂ b (2 * π * ν 0) (2 * π * ν 1)
    (2 * π * ν 2) (fun j => a j) (fun i => u i)
  simp only [PiLp.inner_apply, RCLike.inner_apply, dHat_apply, divHat_apply]
  have h' := congrArg (starRingEnd ℂ) h
  simp only [map_sum, map_mul, Complex.conj_conj] at h'
  rw [h']


/-! ## 2. The symbol bound (H1) -/

/-- The order-`0` bend coupling `(0, 2a₁, 2a₂, 0, 0, 2√2 b)`. -/
def bendVec (a₁ a₂ b : ℝ) : S6 :=
  WithLp.toLp 2 ![0, 2 * (a₁ : ℂ), 2 * (a₂ : ℂ), 0, 0, 2 * ((√2 : ℝ) : ℂ) * (b : ℂ)]

/-- The complex frequency `ζ = (-(F - 2πiν₀), 2πiν₁, 2πiν₂)` of the principal part. -/
def zetaVec (F : ℝ) (ν : E3) : V3 :=
  WithLp.toLp 2 ![-zParam F (2 * π * ν 0), Complex.I * ((2 * π * ν 1 : ℝ) : ℂ),
    Complex.I * ((2 * π * ν 2 : ℝ) : ℂ)]

lemma dHat_eq_principal_add_bend (F a₁ a₂ b : ℝ) (ν : E3) (a : V3) :
    dHat F a₁ a₂ b ν a = dHat F 0 0 0 ν a + a 0 • bendVec a₁ a₂ b := by
  ext i; fin_cases i <;> simp [dHat_apply, dScatCurved, bendVec] <;> ring

lemma norm_sq_zetaVec (F : ℝ) (ν : E3) : ‖zetaVec F ν‖ ^ 2 = zetaSq F ν := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [zetaVec, Fin.sum_univ_three, zetaSq, norm_sq_zParam]
  rw [mul_pow _ |ν 1|, mul_pow _ |ν 2|, _root_.sq_abs, _root_.sq_abs, ← mul_pow, ← mul_pow]

lemma norm_sq_bendVec (a₁ a₂ b : ℝ) :
    ‖bendVec a₁ a₂ b‖ ^ 2 = 4 * a₁ ^ 2 + 4 * a₂ ^ 2 + 8 * b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [bendVec, Fin.sum_univ_six, mul_pow]
  ring

/-- **Exact principal-part identity** `2‖ζ ⊙ a‖² = ⟨ζ⟩²‖a‖² + |⟪ζ, a⟫|²`. -/
theorem two_norm_sq_principal (F : ℝ) (ν : E3) (a : V3) :
    2 * ‖dHat F 0 0 0 ν a‖ ^ 2 = zetaSq F ν * ‖a‖ ^ 2 + ‖inner ℂ (zetaVec F ν) a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, dHat_apply, dScatCurved, zetaVec,
    RCLike.inner_apply, zetaSq]
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, zParam,
    ]
  field_simp
  have hs4 : (√2 : ℝ) ^ 4 = 4 := by nlinarith [hs]
  ring_nf
  simp only [hs, hs4]
  ring

lemma norm_sq_bendVec_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) :
    ‖bendVec a₁ a₂ b‖ ^ 2 ≤ 16 * K ^ 2 := by
  rw [norm_sq_bendVec]
  have h1 : a₁ ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.a₁_le 2
  have h2 : a₂ ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.a₂_le 2
  have h3 : b ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.b_le 2
  linarith

lemma norm_sq_apply_zero_le (a : V3) : ‖a 0‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_nonneg ‖a 1‖, sq_nonneg ‖a 2‖]

lemma principal_lower (F : ℝ) (ν : E3) (a : V3) :
    zetaSq F ν * ‖a‖ ^ 2 ≤ 2 * ‖dHat F 0 0 0 ν a‖ ^ 2 := by
  rw [two_norm_sq_principal]; nlinarith [sq_nonneg ‖inner ℂ (zetaVec F ν) a‖]

lemma principal_upper (F : ℝ) (ν : E3) (a : V3) :
    ‖dHat F 0 0 0 ν a‖ ^ 2 ≤ zetaSq F ν * ‖a‖ ^ 2 := by
  have h := two_norm_sq_principal F ν a
  have hcs : ‖inner ℂ (zetaVec F ν) a‖ ≤ ‖zetaVec F ν‖ * ‖a‖ := norm_inner_le_norm _ _
  have hcs2 : ‖inner ℂ (zetaVec F ν) a‖ ^ 2 ≤ zetaSq F ν * ‖a‖ ^ 2 := by
    rw [← norm_sq_zetaVec, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  linarith

private lemma sq_le_two_mul_add (x y : S6) : ‖x‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    simpa using norm_sub_le (x + y) y
  nlinarith [norm_nonneg x, norm_nonneg (x + y), norm_nonneg y, sq_nonneg (‖x + y‖ - ‖y‖)]

private lemma bend_term_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (a : V3) :
    ‖a 0 • bendVec a₁ a₂ b‖ ^ 2 ≤ 16 * K ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, mul_pow]
  have := norm_sq_bendVec_le hp
  have := norm_sq_apply_zero_le a
  nlinarith [sq_nonneg ‖a 0‖, sq_nonneg ‖bendVec a₁ a₂ b‖, sq_nonneg K]

private lemma bend_absorb {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) :
    144 * K ^ 2 ≤ zetaSq F ν := by
  have h0 := hp.K_nonneg
  have h1 : (12 * K) ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ (by linarith) hp.F_ge 2
  have := sq_le_zetaSq F ν
  nlinarith

/-- **(H1) Symbol lower bound.** For admissible frozen parameters (`F ≥ 12 K`, bend `≤ K`),
`‖d̂_j(ν) a‖² ≥ (1/8) ⟨ζ⟩² ‖a‖²` for every frequency `ν`; equivalently
`σ_min(δ̂_j d̂_j(ν)) ≥ c_H ⟨ζ⟩²` with `c_H = 1/8`. -/
theorem dHat_lower {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (a : V3) :
    zetaSq F ν / 8 * ‖a‖ ^ 2 ≤ ‖dHat F a₁ a₂ b ν a‖ ^ 2 := by
  rw [dHat_eq_principal_add_bend]
  have h1 := principal_lower F ν a
  have h2 := sq_le_two_mul_add (dHat F 0 0 0 ν a) (a 0 • bendVec a₁ a₂ b)
  have h3 := bend_term_le hp a
  have h4 := bend_absorb hp ν
  have h5 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Upper bound `‖d̂_j(ν) a‖² ≤ 3 ⟨ζ⟩² ‖a‖²` (so `sup |d̂|/⟨ζ⟩ ≤ √3`). -/
theorem dHat_upper {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (a : V3) :
    ‖dHat F a₁ a₂ b ν a‖ ^ 2 ≤ 3 * zetaSq F ν * ‖a‖ ^ 2 := by
  rw [dHat_eq_principal_add_bend]
  have h1 := principal_upper F ν a
  have h2 := sq_le_two_mul_add (dHat F 0 0 0 ν a + a 0 • bendVec a₁ a₂ b)
    (-(a 0 • bendVec a₁ a₂ b))
  rw [add_neg_cancel_right, norm_neg] at h2
  have h3 := bend_term_le hp a
  have h4 := bend_absorb hp ν
  have h5 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  nlinarith

lemma norm_dHat_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) :
    ‖dHat F a₁ a₂ b ν‖ ≤ √(3 * zetaSq F ν) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun a => ?_
  rw [← Real.sqrt_sq (norm_nonneg (dHat F a₁ a₂ b ν a)), ← Real.sqrt_sq (norm_nonneg a),
    ← Real.sqrt_mul (by have := zetaSq_pos hp.F_pos ν; positivity)]
  exact Real.sqrt_le_sqrt (dHat_upper hp ν a)

/-- `‖δ̂_j(ν) u‖² ≤ 3 ⟨ζ⟩² ‖u‖²`. -/
theorem divHat_upper {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (u : S6) :
    ‖divHat F a₁ a₂ b ν u‖ ^ 2 ≤ 3 * zetaSq F ν * ‖u‖ ^ 2 := by
  have hz := zetaSq_pos hp.F_pos ν
  have h : ‖divHat F a₁ a₂ b ν u‖ ≤ √(3 * zetaSq F ν) * ‖u‖ := by
    rw [divHat_eq_adjoint]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (norm_dHat_le hp ν) (norm_nonneg _)
  calc ‖divHat F a₁ a₂ b ν u‖ ^ 2 ≤ (√(3 * zetaSq F ν) * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 3 * zetaSq F ν * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-! ## 3. The pointwise Hodge split (H2) and the gradient bound (H3) -/

/-- The Gram symbol `G_j(ν) = δ̂_j(ν) d̂_j(ν)`. -/
def gram (F a₁ a₂ b : ℝ) (ν : E3) : V3 →L[ℂ] V3 := divHat F a₁ a₂ b ν ∘L dHat F a₁ a₂ b ν

lemma inner_gram (F a₁ a₂ b : ℝ) (ν : E3) (x y : V3) :
    inner ℂ x (gram F a₁ a₂ b ν y) = inner ℂ (dHat F a₁ a₂ b ν x) (dHat F a₁ a₂ b ν y) := by
  rw [gram, ContinuousLinearMap.comp_apply, divHat_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

lemma inner_gram_left (F a₁ a₂ b : ℝ) (ν : E3) (x y : V3) :
    inner ℂ (gram F a₁ a₂ b ν x) y = inner ℂ (dHat F a₁ a₂ b ν x) (dHat F a₁ a₂ b ν y) := by
  rw [gram, ContinuousLinearMap.comp_apply, divHat_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem isUnit_gram {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) :
    IsUnit (gram F a₁ a₂ b ν) := by
  have hinj : Function.Injective (gram F a₁ a₂ b ν) := by
    intro x y hxy
    have h0 : gram F a₁ a₂ b ν (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 := inner_gram F a₁ a₂ b ν (x - y) (x - y)
    rw [h0, inner_zero_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖dHat F a₁ a₂ b ν (x - y)‖ ^ 2 = 0 := by
      have := h1.symm
      exact Complex.ofReal_eq_zero.mp (by push_cast; exact this)
    have h3 := dHat_lower hp ν (x - y)
    have hz := zetaSq_pos hp.F_pos ν
    have h4 : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hsurj : Function.Surjective (gram F a₁ a₂ b ν) :=
    (LinearMap.injective_iff_surjective (f := (gram F a₁ a₂ b ν : V3 →ₗ[ℂ] V3))).mp hinj
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

/-- `G⁻¹` (via `Ring.inverse`; a true inverse for admissible parameters, `isUnit_gram`). -/
def gramInv (F a₁ a₂ b : ℝ) (ν : E3) : V3 →L[ℂ] V3 := Ring.inverse (gram F a₁ a₂ b ν)

lemma gram_gramInv {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : V3) :
    gram F a₁ a₂ b ν (gramInv F a₁ a₂ b ν x) = x := by
  have h := Ring.mul_inverse_cancel _ (isUnit_gram hp ν)
  exact congrArg (fun T : V3 →L[ℂ] V3 => T x) h

lemma gramInv_gram {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : V3) :
    gramInv F a₁ a₂ b ν (gram F a₁ a₂ b ν x) = x := by
  have h := Ring.inverse_mul_cancel _ (isUnit_gram hp ν)
  exact congrArg (fun T : V3 →L[ℂ] V3 => T x) h

/-- **The frozen gradient projection** `P^grad_j(ν) = d̂ (δ̂ d̂)⁻¹ δ̂` (pointwise symbol). -/
def pGrad (F a₁ a₂ b : ℝ) (ν : E3) : S6 →L[ℂ] S6 :=
  dHat F a₁ a₂ b ν ∘L gramInv F a₁ a₂ b ν ∘L divHat F a₁ a₂ b ν

lemma pGrad_apply (F a₁ a₂ b : ℝ) (ν : E3) (x : S6) :
    pGrad F a₁ a₂ b ν x = dHat F a₁ a₂ b ν (gramInv F a₁ a₂ b ν (divHat F a₁ a₂ b ν x)) := rfl

lemma divHat_pGrad {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : S6) :
    divHat F a₁ a₂ b ν (pGrad F a₁ a₂ b ν x) = divHat F a₁ a₂ b ν x := by
  rw [pGrad_apply, ← ContinuousLinearMap.comp_apply (divHat F a₁ a₂ b ν), ← gram,
    gram_gramInv hp]

/-- `P^grad` fixes the range of `d̂`. -/
theorem pGrad_dHat {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (a : V3) :
    pGrad F a₁ a₂ b ν (dHat F a₁ a₂ b ν a) = dHat F a₁ a₂ b ν a := by
  rw [pGrad_apply, ← ContinuousLinearMap.comp_apply (divHat F a₁ a₂ b ν), ← gram,
    gramInv_gram hp]

/-- (H2, pointwise) `P^grad` is idempotent. -/
theorem pGrad_idem {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : S6) :
    pGrad F a₁ a₂ b ν (pGrad F a₁ a₂ b ν x) = pGrad F a₁ a₂ b ν x :=
  pGrad_dHat hp ν _

/-- (H2, pointwise) `P^grad` is symmetric. -/
theorem inner_pGrad {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x y : S6) :
    inner ℂ (pGrad F a₁ a₂ b ν x) y = inner ℂ x (pGrad F a₁ a₂ b ν y) := by
  set d := dHat F a₁ a₂ b ν
  set Gi := gramInv F a₁ a₂ b ν
  set δ := divHat F a₁ a₂ b ν
  have hδ : δ = ContinuousLinearMap.adjoint d := divHat_eq_adjoint F a₁ a₂ b ν
  calc inner ℂ (d (Gi (δ x))) y = inner ℂ (Gi (δ x)) (δ y) := by
        rw [hδ, ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (Gi (δ x)) (gram F a₁ a₂ b ν (Gi (δ y))) := by rw [gram_gramInv hp]
    _ = inner ℂ (gram F a₁ a₂ b ν (Gi (δ x))) (Gi (δ y)) := by
        rw [inner_gram, inner_gram_left]
    _ = inner ℂ (δ x) (Gi (δ y)) := by rw [gram_gramInv hp]
    _ = inner ℂ x (d (Gi (δ y))) := by rw [hδ, ContinuousLinearMap.adjoint_inner_left]

/-- (H2, pointwise) `δ̂ (I − P^grad) = 0`: the solenoidal part is divergence free. -/
theorem divHat_sub_pGrad {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : S6) :
    divHat F a₁ a₂ b ν (x - pGrad F a₁ a₂ b ν x) = 0 := by
  rw [map_sub, divHat_pGrad hp, sub_self]

/-- `‖P^grad x‖ ≤ ‖x‖`. -/
theorem norm_pGrad_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : S6) :
    ‖pGrad F a₁ a₂ b ν x‖ ≤ ‖x‖ := by
  set P := pGrad F a₁ a₂ b ν
  have h' : inner ℂ (P x) x = inner ℂ (P x) (P x) := by
    conv_lhs => rw [← pGrad_idem hp ν x]
    exact inner_pGrad hp ν (P x) x
  have h : ‖P x‖ ^ 2 = RCLike.re (inner ℂ (P x) x) := by
    rw [h', inner_self_eq_norm_sq]
  have h2 : RCLike.re (inner ℂ (P x) x) ≤ ‖P x‖ * ‖x‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  nlinarith [norm_nonneg (P x), norm_nonneg x]

/-- **(H3, pointwise)** `‖P^grad_j(ν) x‖² ≤ 8 ‖δ̂_j(ν) x‖² / ⟨ζ⟩²`. -/
theorem norm_sq_pGrad_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (ν : E3) (x : S6) :
    ‖pGrad F a₁ a₂ b ν x‖ ^ 2 ≤ 8 * ‖divHat F a₁ a₂ b ν x‖ ^ 2 / zetaSq F ν := by
  set v := gramInv F a₁ a₂ b ν (divHat F a₁ a₂ b ν x)
  set g := divHat F a₁ a₂ b ν x
  have hz := zetaSq_pos hp.F_pos ν
  have hPv : pGrad F a₁ a₂ b ν x = dHat F a₁ a₂ b ν v := rfl
  have hkey : ‖dHat F a₁ a₂ b ν v‖ ^ 2 = RCLike.re (inner ℂ v g) := by
    rw [← gram_gramInv hp ν g, inner_gram, inner_self_eq_norm_sq]
  have hcs : RCLike.re (inner ℂ v g) ≤ ‖v‖ * ‖g‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hlow := dHat_lower hp ν v
  rw [hPv, le_div_iff₀ hz]
  have hv := norm_nonneg v
  have hg := norm_nonneg g
  -- `ζ²/8 ‖v‖² ≤ ‖v‖‖g‖`, so `ζ² ‖v‖ ≤ 8 ‖g‖`
  rcases hv.eq_or_lt with h0 | hpos
  · rw [← h0] at hcs; nlinarith
  · have hvg : zetaSq F ν * ‖v‖ ≤ 8 * ‖g‖ := by
      by_contra hc; have hc' := not_le.mp hc; nlinarith
    nlinarith

/-! ## 4. Continuity in the frequency -/

lemma zParam_eq (F ξ : ℝ) : zParam F ξ = (F : ℂ) - (ξ : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [zParam]

theorem continuous_dHat (F a₁ a₂ b : ℝ) : Continuous (dHat F a₁ a₂ b) := by
  refine continuous_clm_apply.mpr fun a => ?_
  show Continuous fun ν : E3 => (WithLp.toLp 2 (dScatCurved F a₁ a₂ b (2 * π * ν 0)
    (2 * π * ν 1) (2 * π * ν 2) (fun j => a j)) : S6)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp only [dScatCurved, zParam_eq] <;> fun_prop

theorem continuous_divHat (F a₁ a₂ b : ℝ) : Continuous (divHat F a₁ a₂ b) := by
  have h : divHat F a₁ a₂ b = fun ν => ContinuousLinearMap.adjoint (dHat F a₁ a₂ b ν) :=
    funext (divHat_eq_adjoint F a₁ a₂ b)
  rw [h]
  exact ContinuousLinearMap.adjoint.continuous.comp (continuous_dHat F a₁ a₂ b)

theorem continuous_gram (F a₁ a₂ b : ℝ) : Continuous (gram F a₁ a₂ b) :=
  (continuous_divHat F a₁ a₂ b).clm_comp (continuous_dHat F a₁ a₂ b)

theorem continuous_gramInv {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) :
    Continuous (gramInv F a₁ a₂ b) := by
  refine continuous_iff_continuousAt.mpr fun ν => ?_
  have hu := isUnit_gram hp ν
  have : CompleteSpace (V3 →L[ℂ] V3) :=
    ContinuousLinearMap.instCompleteSpace
  have : HasSummableGeomSeries (V3 →L[ℂ] V3) := instHasSummableGeomSeriesOfCompleteSpace
  have h := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at h
  exact h.comp (continuous_gram F a₁ a₂ b).continuousAt

theorem continuous_pGrad {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) :
    Continuous (pGrad F a₁ a₂ b) :=
  (continuous_dHat F a₁ a₂ b).clm_comp ((continuous_gramInv hp).clm_comp
    (continuous_divHat F a₁ a₂ b))

theorem continuous_zetaSq (F : ℝ) : Continuous (zetaSq F) := by
  unfold zetaSq; fun_prop

/-! ## 5. Pointwise multipliers on `L²(ℝ³; Sym⁶)` -/

/-- `L²(ℝ³; Sym⁶)` (Lebesgue measure, box `j`'s lin chart). -/
abbrev L2S := Lp (α := E3) S6 2 (volume : Measure E3)

/-- A continuous, uniformly bounded matrix field. -/
structure BddCont (M : E3 → S6 →L[ℂ] S6) : Prop where
  cont : Continuous M
  bdd : ∃ C, 0 ≤ C ∧ ∀ ν, ‖M ν‖ ≤ C

lemma aestronglyMeasurable_apply {M : E3 → S6 →L[ℂ] S6} (hM : Continuous M) (f : L2S) :
    AEStronglyMeasurable (fun ν => M ν (f ν)) volume :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hM.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))

lemma memLp_apply {M : E3 → S6 →L[ℂ] S6} (hM : BddCont M) (f : L2S) :
    MemLp (fun ν => M ν (f ν)) 2 volume := by
  obtain ⟨C, -, hC⟩ := hM.bdd
  refine (Lp.memLp f).of_le_mul (c := C) (aestronglyMeasurable_apply hM.cont f) ?_
  exact .of_forall fun ν => ((M ν).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC ν) (norm_nonneg _))

/-- The multiplier `f ↦ (ν ↦ M(ν) f(ν))` on `L²`. -/
def mulL {M : E3 → S6 →L[ℂ] S6} (hM : BddCont M) : L2S →L[ℂ] L2S :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_apply hM f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_apply hM (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_apply hM f).toLp _) ((memLp_apply hM g).toLp _),
          (memLp_apply hM f).coeFn_toLp, (memLp_apply hM g).coeFn_toLp] with ν h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(memLp_apply hM (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_apply hM f).toLp _),
          (memLp_apply hM f).coeFn_toLp] with ν h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, map_smul] }
    (Classical.choose hM.bdd) fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_apply hM f).coeFn_toLp] with ν h
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h]
      exact ((M ν).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((Classical.choose_spec hM.bdd).2 ν) (norm_nonneg _))

lemma mulL_ae {M : E3 → S6 →L[ℂ] S6} (hM : BddCont M) (f : L2S) :
    (mulL hM f : E3 → S6) =ᵐ[volume] fun ν => M ν (f ν) :=
  (memLp_apply hM f).coeFn_toLp

/-- `‖f‖² = ∫ ‖f ν‖²` on `L²(ℝ³; Sym⁶)`. -/
lemma norm_sq_eq_integral (f : L2S) : ‖f‖ ^ 2 = ∫ ν, ‖f ν‖ ^ 2 := by
  have h := @norm_sq_eq_re_inner ℂ L2S _ _ _ f
  rw [h, MeasureTheory.L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  rw [integral_ofReal, RCLike.ofReal_re]

lemma bddCont_pGrad {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) :
    BddCont (pGrad F a₁ a₂ b) :=
  ⟨continuous_pGrad hp, 1, zero_le_one, fun ν =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact norm_pGrad_le hp ν x⟩

/-! ## 6. The `L²` Hodge split (H2) and the gradient bound (H3) -/

/-- The `L²` Fourier transform on `L²(ℝ³; Sym⁶)` (Mathlib convention). -/
abbrev fourierS6 : L2S ≃ₗᵢ[ℂ] L2S := Lp.fourierTransformₗᵢ E3 S6

/-- **`P^grad_j` on `L²(ℝ³; Sym⁶)`**: `𝓕⁻¹ d̂ (δ̂ d̂)⁻¹ δ̂ 𝓕`. -/
def pGradL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) : L2S →L[ℂ] L2S :=
  (fourierS6.symm : L2S →L[ℂ] L2S) ∘L mulL (bddCont_pGrad hp) ∘L (fourierS6 : L2S →L[ℂ] L2S)

/-- `P^sol_j = I − P^grad_j`. -/
def pSolL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) : L2S →L[ℂ] L2S :=
  ContinuousLinearMap.id ℂ L2S - pGradL2 hp

lemma fourier_pGradL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    fourierS6 (pGradL2 hp w) = mulL (bddCont_pGrad hp) (fourierS6 w) := by
  simp [pGradL2]

/-- `𝓕(P^grad w)(ν) = P^grad(ν) ŵ(ν)` a.e. -/
theorem fourier_pGradL2_ae {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    (fourierS6 (pGradL2 hp w) : E3 → S6) =ᵐ[volume]
      fun ν => pGrad F a₁ a₂ b ν (fourierS6 w ν) := by
  rw [fourier_pGradL2]; exact mulL_ae _ _

/-- `𝓕(P^sol w)(ν) = ŵ(ν) − P^grad(ν) ŵ(ν)` a.e. -/
theorem fourier_pSolL2_ae {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    (fourierS6 (pSolL2 hp w) : E3 → S6) =ᵐ[volume]
      fun ν => fourierS6 w ν - pGrad F a₁ a₂ b ν (fourierS6 w ν) := by
  have h : fourierS6 (pSolL2 hp w) = fourierS6 w - fourierS6 (pGradL2 hp w) := by
    simp [pSolL2, map_sub]
  rw [h]
  filter_upwards [Lp.coeFn_sub (fourierS6 w) (fourierS6 (pGradL2 hp w)),
    fourier_pGradL2_ae hp w] with ν h1 h2
  rw [h1, Pi.sub_apply, h2]

/-- **(H2) `P^grad_j` is idempotent on `L²`.** -/
theorem pGradL2_idem {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    pGradL2 hp (pGradL2 hp w) = pGradL2 hp w := by
  apply fourierS6.injective
  rw [fourier_pGradL2, fourier_pGradL2]
  refine Lp.ext ?_
  filter_upwards [mulL_ae (bddCont_pGrad hp) (mulL (bddCont_pGrad hp) (fourierS6 w)),
    mulL_ae (bddCont_pGrad hp) (fourierS6 w)] with ν h1 h2
  rw [h1, h2, pGrad_idem hp]

/-- **(H2) `P^grad_j` is symmetric on `L²`** (with idempotence: an orthogonal projection). -/
theorem inner_pGradL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w v : L2S) :
    inner ℂ (pGradL2 hp w) v = inner ℂ w (pGradL2 hp v) := by
  rw [← fourierS6.inner_map_map (pGradL2 hp w), ← fourierS6.inner_map_map w,
    fourier_pGradL2, fourier_pGradL2, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulL_ae (bddCont_pGrad hp) (fourierS6 w),
    mulL_ae (bddCont_pGrad hp) (fourierS6 v)] with ν h1 h2
  rw [h1, h2, inner_pGrad hp]

theorem isSelfAdjoint_pGradL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) :
    IsSelfAdjoint (pGradL2 hp) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact inner_pGradL2 hp

theorem isIdempotentElem_pGradL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) :
    IsIdempotentElem (pGradL2 hp) :=
  ContinuousLinearMap.ext fun w => pGradL2_idem hp w

/-- **(H2) Orthogonal Hodge split**: `w = P^grad w + P^sol w` with `P^grad w ⊥ P^sol v`. -/
theorem hodge_split {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w v : L2S) :
    w = pGradL2 hp w + pSolL2 hp w ∧ inner ℂ (pGradL2 hp w) (pSolL2 hp v) = 0 := by
  refine ⟨by simp [pSolL2], ?_⟩
  rw [inner_pGradL2]
  simp [pSolL2, pGradL2_idem]

/-- **(H2) `δ_j P^sol_j w = 0`** on the Fourier side: `δ̂(ν) 𝓕(P^sol w)(ν) = 0` a.e. -/
theorem divHat_pSolL2_ae {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    ∀ᵐ ν ∂volume, divHat F a₁ a₂ b ν (fourierS6 (pSolL2 hp w) ν) = 0 := by
  filter_upwards [fourier_pSolL2_ae hp w] with ν h
  rw [h, divHat_sub_pGrad hp]

/-- **The `H⁻¹_F` norm squared of `δ_j w`**, `w ∈ L²(ℝ³; Sym⁶)`:
`∫ ‖δ̂_j(ν) ŵ(ν)‖² / ⟨ζ⟩² dν` (the dual weight of `‖·‖²_{H¹_F} = ∫ ⟨ζ⟩² |φ̂|²`). -/
def divNegSq (F a₁ a₂ b : ℝ) (w : L2S) : ℝ :=
  ∫ ν, ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν

theorem divNegSq_pSolL2 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    divNegSq F a₁ a₂ b (pSolL2 hp w) = 0 := by
  unfold divNegSq
  rw [integral_eq_zero_of_ae]
  filter_upwards [divHat_pSolL2_ae hp w] with ν h
  simp [h]

lemma integrable_divNeg {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    Integrable (fun ν => ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν) := by
  have hw : Integrable (fun ν => ‖(fourierS6 w : E3 → S6) ν‖ ^ 2) :=
    (Lp.memLp (fourierS6 w)).integrable_norm_pow two_ne_zero
  refine (hw.const_mul 3).mono' ?_ (.of_forall fun ν => ?_)
  · have hm : AEStronglyMeasurable (fun ν => divHat F a₁ a₂ b ν (fourierS6 w ν)) volume :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((continuous_divHat F a₁ a₂ b).aestronglyMeasurable.prodMk
          (Lp.aestronglyMeasurable (fourierS6 w)))
    exact ((hm.norm.pow 2).aemeasurable.div
      (continuous_zetaSq F).measurable.aemeasurable).aestronglyMeasurable
  · have hz := zetaSq_pos hp.F_pos ν
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hz]
    have := divHat_upper hp ν (fourierS6 w ν)
    linarith

/-- **(H3) Frozen Hodge gradient bound**: `‖P^grad_j w‖²_{L²} ≤ 8 ‖δ_j w‖²_{H⁻¹_F}`
for every `w ∈ L²(ℝ³; Sym⁶)`, i.e. `C_H = √8`, uniformly over admissible parameters. -/
theorem norm_sq_pGradL2_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    ‖pGradL2 hp w‖ ^ 2 ≤ 8 * divNegSq F a₁ a₂ b w := by
  rw [← fourierS6.norm_map, fourier_pGradL2, norm_sq_eq_integral, divNegSq,
    ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
    ((integrable_divNeg hp w).const_mul 8) ?_
  filter_upwards [mulL_ae (bddCont_pGrad hp) (fourierS6 w)] with ν h
  rw [h]
  have := norm_sq_pGrad_le hp ν (fourierS6 w ν)
  rw [mul_div_assoc'] ; exact this

theorem norm_pGradL2_le {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S) :
    ‖pGradL2 hp w‖ ≤ √8 * √(divNegSq F a₁ a₂ b w) := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sq_pGradL2_le hp w)

/-! ## 7. `H-zero` and `H-first` in the repo's `H⁻¹_F` (`GaugeOpLocal3D.negSob1`, weight `⟨ζ⟩⁻²`)

`negSob1 F g = ∫ ⟨ζ⟩⁻² |𝓕 g|²` is the dual of the `F`-weighted `H¹` (`∫ ⟨ζ⟩² |φ̂|² =
‖∇φ‖² + F² ‖φ‖²`), the same weight as `divNegSq` above (`jw F ν ^ 2 = zetaSq F ν`). -/

section NegSob

open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (negSob1 integrable_negSob1 negSob1_errOp_le)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
  (divScatCurvedOp fourier_divScatCurvedOp)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (jw jw_pos F_le_jw IsBoxFn errOp
  dphi)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (memLp_two_fourier
  integral_norm_sq_fourier_eq)
open FourierTransform

lemma jw_sq_eq_zetaSq (F : ℝ) (ν : E3) : jw F ν ^ 2 = zetaSq F ν := by
  rw [jw, Real.sq_sqrt (by positivity)]; rfl

/-- `negSob1 g ≤ ‖g‖² / F²` for every `g ∈ L¹ ∩ L²` (no support or continuity condition). -/
theorem negSob1_le_l2' {F : ℝ} (hF : 0 < F) {g : E3 → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    negSob1 F g ≤ (1 / F ^ 2) * ∫ x, ‖g x‖ ^ 2 := by
  rw [← integral_norm_sq_fourier_eq h1 h2, ← integral_const_mul]
  have hsq : Integrable fun ν => ‖𝓕 g ν‖ ^ 2 :=
    (memLp_two_fourier h1 h2).integrable_norm_pow two_ne_zero
  refine integral_mono (integrable_negSob1 hF h1 h2) (hsq.const_mul _)
    fun ν => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hF.le (F_le_jw hF ν) 2)

/-- **H-zero (zeroth-order `H⁻¹`)**: for a bounded measurable `c` (`|c| ≤ C` a.e. suffices
pointwise here) and `w ∈ L¹ ∩ L²`, `‖c w‖²_{H⁻¹_F} ≤ (C / F)² ‖w‖²_{L²}`. -/
theorem negSob1_mul_le {F C : ℝ} (hF : 0 < F) {c w : E3 → ℂ} (hc : AEStronglyMeasurable c)
    (hcC : ∀ x, ‖c x‖ ≤ C) (h1 : Integrable w) (h2 : MemLp w 2) :
    negSob1 F (fun x => c x * w x) ≤ (C / F) ^ 2 * ∫ x, ‖w x‖ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hcC 0)
  have hb : ∀ x, ‖c x * w x‖ ≤ C * ‖w x‖ := fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hcC x) (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun x => c x * w x) := hc.mul h1.aestronglyMeasurable
  have i1 : Integrable fun x => c x * w x :=
    (h1.norm.const_mul C).mono' hm (.of_forall fun x => (hb x))
  have i2 : MemLp (fun x => c x * w x) 2 := h2.of_le_mul hm (.of_forall hb)
  refine (negSob1_le_l2' hF i1 i2).trans ?_
  have hw : Integrable fun x => ‖w x‖ ^ 2 := h2.integrable_norm_pow two_ne_zero
  have : ∫ x, ‖c x * w x‖ ^ 2 ≤ C ^ 2 * ∫ x, ‖w x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (i2.integrable_norm_pow two_ne_zero) (hw.const_mul _) fun x => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  calc 1 / F ^ 2 * ∫ x, ‖c x * w x‖ ^ 2 ≤ 1 / F ^ 2 * (C ^ 2 * ∫ x, ‖w x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = (C / F) ^ 2 * ∫ x, ‖w x‖ ^ 2 := by ring

/-- `H-zero` in norm form: `‖c w‖_{H⁻¹_F} ≤ (C / F) ‖w‖_{L²}`. -/
theorem sqrt_negSob1_mul_le {F C : ℝ} (hF : 0 < F) {c w : E3 → ℂ}
    (hc : AEStronglyMeasurable c) (hcC : ∀ x, ‖c x‖ ≤ C) (h1 : Integrable w) (h2 : MemLp w 2) :
    √(negSob1 F (fun x => c x * w x)) ≤ C / F * √(∫ x, ‖w x‖ ^ 2) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hcC 0)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ C / F), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (negSob1_mul_le hF hc hcC h1 h2)

variable {c : Fin 3 → Fin 6 → Fin 3 → E3 → ℝ} {d : Fin 3 → Fin 6 → E3 → ℝ}
  {u : Fin 6 → E3 → ℂ}

/-- **H-first (first-order part of H-div)**: if the coefficient difference `c` of the two
divergences (`δ_j − δ_F` in box `j`'s lin chart, `errOp c d`) has `|c| ≤ A·t` with
`t = τ x_j R`, `|∂_k c| ≤ A₁` and zero-order part `|d| ≤ A₂` on the support of `u = φ_j u`, then
`‖(δ_j − δ_F)(φ_j u)_l‖_{H⁻¹_F} ≤ (15 A t + 15 A₁ / F + 4 A₂ / F) ‖φ_j u‖_{L²}`. -/
theorem sqrt_negSob1_errOp_le {F A A₁ A₂ t : ℝ} (hF : 0 < F) (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (ht : 0 ≤ t) (hc : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hus : ∀ i, HasCompactSupport (u i))
    (h₀ : ∀ j i k, ∀ x ∈ tsupport (u i), |c j i k x| ≤ A * t)
    (h₁ : ∀ j i k, ∀ x ∈ tsupport (u i), |dphi (c j i k) k x| ≤ A₁)
    (h₂ : ∀ j i, ∀ x ∈ tsupport (u i), |d j i x| ≤ A₂) (l : Fin 3) :
    √(negSob1 F (errOp c d u l)) ≤
      (15 * A * t + 15 * A₁ / F + 4 * A₂ / F) * √(∑ i, ∫ x, ‖u i x‖ ^ 2) := by
  have h := negSob1_errOp_le hF hc hd hu hus h₀ h₁ h₂ l
  have hN : 0 ≤ ∑ i, ∫ x, ‖u i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hK : 216 * ((A * t) ^ 2 + A₁ ^ 2 / F ^ 2) + 12 * (A₂ ^ 2 / F ^ 2) ≤
      (15 * A * t + 15 * A₁ / F + 4 * A₂ / F) ^ 2 := by
    have e1 : A₁ ^ 2 / F ^ 2 = (A₁ / F) ^ 2 := by rw [div_pow]
    have e2 : A₂ ^ 2 / F ^ 2 = (A₂ / F) ^ 2 := by rw [div_pow]
    have p1 : 0 ≤ A * t := mul_nonneg hA ht
    have p2 : 0 ≤ A₁ / F := div_nonneg hA₁ hF.le
    have p3 : 0 ≤ A₂ / F := div_nonneg hA₂ hF.le
    rw [e1, e2, show 15 * A * t = 15 * (A * t) by ring, mul_div_assoc, mul_div_assoc]
    nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p2 p3]
  have hS : 0 ≤ 15 * A * t + 15 * A₁ / F + 4 * A₂ / F := by positivity
  rw [← Real.sqrt_sq hS, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right hK hN))

/-- **H-first in the 4f-D shape** (`#1713`'s `HFirst` plus an `x_j/F` part): when the
derivative and zero-order parts of the coefficient difference are `O(x_j)`
(`|∂c| ≤ A₁ x_j`, `|d| ≤ A₂ x_j`), with `t = τ x_j R`,
`‖(δ_j − δ_F)(φ_j u)_l‖_{H⁻¹_F} ≤ 15 A τ x_j R ‖φ_j u‖ + (15 A₁ + 4 A₂) x_j / F ‖φ_j u‖`. -/
theorem sqrt_negSob1_errOp_le_split {F A A₁ A₂ τ x R : ℝ} (hF : 0 < F) (hA : 0 ≤ A)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hc : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hus : ∀ i, HasCompactSupport (u i))
    (h₀ : ∀ j i k, ∀ y ∈ tsupport (u i), |c j i k y| ≤ A * (τ * x * R))
    (h₁ : ∀ j i k, ∀ y ∈ tsupport (u i), |dphi (c j i k) k y| ≤ A₁ * x)
    (h₂ : ∀ j i, ∀ y ∈ tsupport (u i), |d j i y| ≤ A₂ * x) (l : Fin 3) :
    √(negSob1 F (errOp c d u l)) ≤
      15 * A * τ * x * R * √(∑ i, ∫ y, ‖u i y‖ ^ 2) +
        (15 * A₁ + 4 * A₂) * x / F * √(∑ i, ∫ y, ‖u i y‖ ^ 2) := by
  have h := sqrt_negSob1_errOp_le hF hA (mul_nonneg hA₁ hx) (mul_nonneg hA₂ hx)
    (by positivity : 0 ≤ τ * x * R) hc hd hu hus h₀ h₁ h₂ l
  refine h.trans (le_of_eq ?_)
  ring

/-! ### Vector wrappers for #1713's `HZero` / `HFirst` -/

/-- `negSob1` is nonnegative. -/
lemma negSob1_nonneg' (F : ℝ) (g : E3 → ℂ) : 0 ≤ negSob1 F g :=
  integral_nonneg fun ν => mul_nonneg (by positivity) (sq_nonneg _)

/-- **Vector `H-zero`**: for `g_l = Σ_i c_{li} w_i` with `|c_{li}| ≤ C` (e.g. `∇φ_j ⌟ u` or
`ι(∇ log ρ) u`, a 3-vector built from the 6 components of `u`),
`Σ_l ‖g_l‖²_{H⁻¹_F} ≤ (#l · #i) (C/F)² Σ_i ‖w_i‖²`. -/
theorem negSob1_vec_le {ι κ : Type*} [Fintype ι] [Fintype κ] {F C : ℝ} (hF : 0 < F)
    {c : κ → ι → E3 → ℂ} {w : ι → E3 → ℂ} (hc : ∀ l i, AEStronglyMeasurable (c l i))
    (hcC : ∀ l i x, ‖c l i x‖ ≤ C) (h1 : ∀ i, Integrable (w i)) (h2 : ∀ i, MemLp (w i) 2) :
    ∑ l, negSob1 F (fun x => ∑ i, c l i x * w i x) ≤
      (Fintype.card κ * Fintype.card ι) * (C / F) ^ 2 * ∑ i, ∫ x, ‖w i x‖ ^ 2 := by
  have hw : ∀ i, Integrable fun x => ‖w i x‖ ^ 2 := fun i => (h2 i).integrable_norm_pow two_ne_zero
  have hl : ∀ l, negSob1 F (fun x => ∑ i, c l i x * w i x) ≤
      Fintype.card ι * (C / F) ^ 2 * ∑ i, ∫ x, ‖w i x‖ ^ 2 := by
    intro l
    have hb : ∀ i x, ‖c l i x * w i x‖ ≤ C * ‖w i x‖ := fun i x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hcC l i x) (norm_nonneg _)
    have hm : ∀ i, AEStronglyMeasurable (fun x => c l i x * w i x) :=
      fun i => (hc l i).mul (h1 i).aestronglyMeasurable
    have i1 : ∀ i, Integrable fun x => c l i x * w i x := fun i =>
      ((h1 i).norm.const_mul C).mono' (hm i) (.of_forall fun x => hb i x)
    have i2 : ∀ i, MemLp (fun x => c l i x * w i x) 2 := fun i =>
      (h2 i).of_le_mul (hm i) (.of_forall (hb i))
    have j1 : Integrable fun x => ∑ i, c l i x * w i x := integrable_finsetSum _ fun i _ => i1 i
    have j2 : MemLp (fun x => ∑ i, c l i x * w i x) 2 := memLp_finsetSum _ fun i _ => i2 i
    refine (negSob1_le_l2' hF j1 j2).trans ?_
    have hpt : ∀ x, ‖∑ i, c l i x * w i x‖ ^ 2 ≤
        Fintype.card ι * C ^ 2 * ∑ i, ‖w i x‖ ^ 2 := fun x => by
      have e1 : ‖∑ i, c l i x * w i x‖ ≤ ∑ i, C * ‖w i x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i x)
      have e2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => C * ‖w i x‖)
      calc ‖∑ i, c l i x * w i x‖ ^ 2 ≤ (∑ i, C * ‖w i x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) e1 2
        _ ≤ _ := e2
        _ = Fintype.card ι * C ^ 2 * ∑ i, ‖w i x‖ ^ 2 := by
            rw [Finset.card_univ, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have hint : ∫ x, ‖∑ i, c l i x * w i x‖ ^ 2 ≤
        Fintype.card ι * C ^ 2 * ∑ i, ∫ x, ‖w i x‖ ^ 2 := by
      rw [← integral_finsetSum _ fun i _ => hw i, ← integral_const_mul]
      exact integral_mono (j2.integrable_norm_pow two_ne_zero)
        ((integrable_finsetSum _ fun i _ => hw i).const_mul _) hpt
    calc 1 / F ^ 2 * ∫ x, ‖∑ i, c l i x * w i x‖ ^ 2
        ≤ 1 / F ^ 2 * (Fintype.card ι * C ^ 2 * ∑ i, ∫ x, ‖w i x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Fintype.card ι * (C / F) ^ 2 * ∑ i, ∫ x, ‖w i x‖ ^ 2 := by ring
  calc ∑ l, negSob1 F (fun x => ∑ i, c l i x * w i x)
      ≤ ∑ _l : κ, Fintype.card ι * (C / F) ^ 2 * ∑ i, ∫ x, ‖w i x‖ ^ 2 :=
        Finset.sum_le_sum fun l _ => hl l
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Norm form of the vector `H-zero`. -/
theorem sqrt_negSob1_vec_le {ι κ : Type*} [Fintype ι] [Fintype κ] {F C : ℝ} (hF : 0 < F)
    (hC : 0 ≤ C) {c : κ → ι → E3 → ℂ} {w : ι → E3 → ℂ} (hc : ∀ l i, AEStronglyMeasurable (c l i))
    (hcC : ∀ l i x, ‖c l i x‖ ≤ C) (h1 : ∀ i, Integrable (w i)) (h2 : ∀ i, MemLp (w i) 2) :
    √(∑ l, negSob1 F (fun x => ∑ i, c l i x * w i x)) ≤
      √(Fintype.card κ * Fintype.card ι) * (C / F) * √(∑ i, ∫ x, ‖w i x‖ ^ 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ C / F), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (negSob1_vec_le hF hc hcC h1 h2)

/-- **H-first in #1713's `HFirst` shape** (vector form): on a box with `0 ≤ x ≤ 1/R` and
`F ≥ 1`, the three components of the first-order freezing error together satisfy
`‖(δ_j − δ_F)(φ_j u)‖_{H⁻¹_F} ≤ (C₁/R + C₁ τ x R) ‖φ_j u‖` with
`C₁ = √3 · max (15 A) (15 A₁ + 4 A₂)`: the `x/F` part is folded into `C₁/R`. -/
theorem sqrt_negSob1_errOp_vec_le {F A A₁ A₂ τ x R : ℝ} (hF : 1 ≤ F) (hA : 0 ≤ A)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hR : 0 < R) (hxR : x ≤ 1 / R)
    (hc : ∀ j i k, ContDiff ℝ 1 (c j i k))
    (hd : ∀ j i, Continuous (d j i)) (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hus : ∀ i, HasCompactSupport (u i))
    (hc₀ : ∀ j i k, ∀ y ∈ tsupport (u i), |c j i k y| ≤ A * (τ * x * R))
    (h₁ : ∀ j i k, ∀ y ∈ tsupport (u i), |dphi (c j i k) k y| ≤ A₁ * x)
    (h₂ : ∀ j i, ∀ y ∈ tsupport (u i), |d j i y| ≤ A₂ * x) :
    √(∑ l, negSob1 F (errOp c d u l)) ≤
      (√3 * max (15 * A) (15 * A₁ + 4 * A₂) / R +
        √3 * max (15 * A) (15 * A₁ + 4 * A₂) * τ * x * R) * √(∑ i, ∫ y, ‖u i y‖ ^ 2) := by
  set M := max (15 * A) (15 * A₁ + 4 * A₂)
  set s := √(∑ i, ∫ y, ‖u i y‖ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hM1 : 15 * A ≤ M := le_max_left _ _
  have hM2 : 15 * A₁ + 4 * A₂ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (by positivity : (0:ℝ) ≤ 15 * A).trans hM1
  have hxF : x / F ≤ 1 / R := (div_le_self hx hF).trans hxR
  set β := M * (1 / R + τ * x * R) * s
  have hβ : 0 ≤ β := by positivity
  have hl : ∀ l, negSob1 F (errOp c d u l) ≤ β ^ 2 := by
    intro l
    have h := sqrt_negSob1_errOp_le_split (by linarith : (0:ℝ) < F) hA hA₁ hA₂ hτ hx hR.le
      hc hd hu hus hc₀ h₁ h₂ l
    have h' : √(negSob1 F (errOp c d u l)) ≤ β := by
      refine h.trans ?_
      have e1 : 15 * A * τ * x * R * s ≤ M * (τ * x * R) * s := by
        have : 0 ≤ τ * x * R * s := by positivity
        nlinarith
      have e2 : (15 * A₁ + 4 * A₂) * x / F * s ≤ M * (1 / R) * s := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hM2 hxF (by positivity) hM) hs
      calc _ ≤ M * (τ * x * R) * s + M * (1 / R) * s := add_le_add e1 e2
        _ = β := by rw [show β = M * (1 / R + τ * x * R) * s from rfl]; ring
    calc negSob1 F (errOp c d u l) = √(negSob1 F (errOp c d u l)) ^ 2 :=
          (Real.sq_sqrt (negSob1_nonneg' F _)).symm
      _ ≤ β ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  have hsum : ∑ l, negSob1 F (errOp c d u l) ≤ (√3 * β) ^ 2 := by
    calc _ ≤ ∑ _l : Fin 3, β ^ 2 := Finset.sum_le_sum fun l _ => hl l
      _ = (√3 * β) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow √3,
          Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]; norm_num
  calc √(∑ l, negSob1 F (errOp c d u l)) ≤ √3 * β := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ √3 * β)]; exact Real.sqrt_le_sqrt hsum
    _ = _ := by rw [show β = M * (1 / R + τ * x * R) * s from rfl]; ring

/-! ### `divNegSq` is the repo's box `H⁻¹_F` norm of `δ_j w`

For every `w ∈ L²` and every `g = (g_l)` whose Fourier transform is `δ̂_j(ν) ŵ(ν)` (i.e. `g = δ_j w`
in the sense of distributions, with each `g_l` given by a function), `divNegSq w` is
`Σ_l negSob1 F g_l`. For Schwartz `w` the hypothesis holds with `g = divScatCurvedOp w`
(`divNegSq_toLp_schwartz`). -/

/-- **`divNegSq` as a sum of `negSob1`**: if `𝓕 g_l = (δ̂_j ŵ)_l` a.e. for each `l`, then
`divNegSq F a₁ a₂ b w = Σ_l negSob1 F g_l`. -/
theorem divNegSq_eq_sum_negSob1 {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b) (w : L2S)
    (g : Fin 3 → E3 → ℂ)
    (hg : ∀ l, ∀ᵐ ν, 𝓕 (g l) ν = divHat F a₁ a₂ b ν (fourierS6 w ν) l) :
    divNegSq F a₁ a₂ b w = ∑ l, negSob1 F (g l) := by
  set T : Fin 3 → E3 → ℝ := fun l ν => ‖divHat F a₁ a₂ b ν (fourierS6 w ν) l‖ ^ 2 / zetaSq F ν
  have hm : AEStronglyMeasurable (fun ν => divHat F a₁ a₂ b ν (fourierS6 w ν)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((continuous_divHat F a₁ a₂ b).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable (fourierS6 w)))
  have hT : ∀ l, Integrable (T l) := by
    intro l
    refine (integrable_divNeg hp w).mono' ?_ (.of_forall fun ν => ?_)
    · have hl : AEStronglyMeasurable (fun ν => divHat F a₁ a₂ b ν (fourierS6 w ν) l) volume :=
        (EuclideanSpace.proj (𝕜 := ℂ) l).continuous.comp_aestronglyMeasurable hm
      exact ((hl.norm.pow 2).aemeasurable.div
        (continuous_zetaSq F).measurable.aemeasurable).aestronglyMeasurable
    · have hz := zetaSq_pos hp.F_pos ν
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : ‖divHat F a₁ a₂ b ν (fourierS6 w ν) l‖ ≤ ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ :=
        PiLp.norm_apply_le _ l
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) hz.le
  unfold divNegSq
  have hsum : (fun ν => ‖divHat F a₁ a₂ b ν (fourierS6 w ν)‖ ^ 2 / zetaSq F ν) =
      fun ν => ∑ l, T l ν := by
    funext ν; simp only [T, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]
  rw [hsum, integral_finsetSum _ fun l _ => hT l]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold negSob1
  refine integral_congr_ae ?_
  filter_upwards [hg l] with ν h
  simp only [T, h, jw_sq_eq_zetaSq]; ring

/-- The `i`-th component of a `Sym⁶`-valued Schwartz field, as a scalar Schwartz function. -/
noncomputable def compS (u : SchwartzMap E3 S6) (i : Fin 6) : SchwartzMap E3 ℂ :=
  u.postcompCLM (EuclideanSpace.proj (𝕜 := ℂ) i)

lemma fourier_compS (u : SchwartzMap E3 S6) (i : Fin 6) (ν : E3) :
    𝓕 (compS u i : E3 → ℂ) ν = 𝓕 (u : E3 → S6) ν i := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hi : Integrable (fun v => 𝐞 (-inner ℝ v ν) • (u : E3 → S6) v) :=
    (Real.fourierIntegral_convergent_iff ν).2 u.integrable
  have := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm hi
  exact this

/-- **Schwartz case**: `divNegSq (u : L²) = Σ_l negSob1 F ((δ_j u)_l)` with
`δ_j = divScatCurvedOp F a₁ a₂ b` the physical-space frozen divergence. -/
theorem divNegSq_toLp_schwartz {K F a₁ a₂ b : ℝ} (hp : Admissible K F a₁ a₂ b)
    (u : SchwartzMap E3 S6) :
    divNegSq F a₁ a₂ b (u.toLp 2) =
      ∑ l, negSob1 F (divScatCurvedOp F a₁ a₂ b (fun i => (compS u i : E3 → ℂ)) l) := by
  refine divNegSq_eq_sum_negSob1 hp _ _ fun l => ?_
  have h1 : fourierS6 (u.toLp 2) = (𝓕 u).toLp 2 := SchwartzMap.toLp_fourier_eq u
  filter_upwards [((𝓕 u).coeFn_toLp 2 (μ := volume) : _ =ᵐ[volume] _)] with ν hν
  rw [fourier_divScatCurvedOp F a₁ a₂ b (fun i => compS u i) l ν, h1, hν, divHat_apply]
  simp only [fourier_compS, SchwartzMap.fourier_coe]

end NegSob

/-! ## 9. (H4) Uniformity over the admissible set

`#1705`'s parameter set is `Flo ≤ F ≤ Fhi`, `κ_min ≤ bendForm ≤ κ_max` (`0 < κ_min`). Every such
parameter is `Admissible κ_max` once `12 κ_max ≤ Flo`, so (H1)–(H3) hold there with the absolute
constants `c_H = 1/8`, `C_H = √8` and `sup |d̂|/⟨ζ⟩ ≤ √3` (they do not even depend on `Fhi`). -/

theorem admissible_of_bend {Flo Fhi κ_min κ_max F a₁ a₂ b : ℝ} (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hF : Flo ≤ F ∧ F ≤ Fhi) (hF₀ : 12 * κ_max ≤ Flo) : Admissible κ_max F a₁ a₂ b := by
  obtain ⟨h1, h2, h3⟩ :=
    MathlibExt.Analysis.Scattering.GaugeOpLocal3D.abs_le_of_bend hκ hbend
  have hκmax : κ_min ≤ κ_max := ((hbend 0).1).trans (hbend 0).2
  exact ⟨by linarith, h1, h2, h3, by linarith, by linarith⟩

/-! ## 8. Controls -/

/-- **Control (`F = 0`, bend `0`)**: without the conjugation (`F = 0`) and with no bend, the symbol
vanishes at `ν = 0`, so no lower bound `c ‖a‖² ≤ ‖d̂(0) a‖²` with `c > 0` holds (for any shifted
weight `c = c_H F₀² > 0`). This is why `Admissible` asks `0 < F`. -/
theorem dHat_zero_F_zero : dHat 0 0 0 0 0 = 0 := by
  ext a i; fin_cases i <;> simp [dHat_apply, dScatCurved, zParam] <;> left <;> rfl

theorem dHat_lower_fails_F_zero : ¬ ∃ c > 0, ∀ a : V3, c * ‖a‖ ^ 2 ≤ ‖dHat 0 0 0 0 0 a‖ ^ 2 := by
  rintro ⟨c, hc, h⟩
  have h1 := h (EuclideanSpace.single 0 1)
  rw [dHat_zero_F_zero, zero_apply, norm_zero, PiLp.norm_single,
    norm_one] at h1
  norm_num at h1; linarith

end MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D
