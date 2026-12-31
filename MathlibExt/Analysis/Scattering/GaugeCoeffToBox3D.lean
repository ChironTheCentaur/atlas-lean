/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeOpTrue3D
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# Box-chart coefficients of the true `d_F`, `δ_F` (tensor rigidity, item K2B-6)

`GaugeOpTrue3D.h1_locErr_le` (rung 4e-op) takes the true gauge operator through its coefficients
in box `j`'s chart: outer `α = α_F + a` (`d^true w = Σ_m α_m ∂_m w + α_0 w`) and inner
`β = β_F + g` (`δ^true u = Σ_k ∂_k (β_k u) + β_0 u`), with
`|φ a| ≤ K₀`, `‖∇(φ a)‖ ≤ K₁`, `|g| ≤ δ`, `|β_F + g| ≤ B`. This file computes those coefficients
from the frame, the conjugation term and the connection, and proves the four bounds.

## The coefficient map

At a point of the box chart let `E i m` be the `m`-th box coordinate of the frame vector `V_i`,
`c i` the zero-order term of the frame derivative (conjugation and weight, below), and
`Γ k i j` the connection coefficients. The conjugated symmetric gradient
`(d w)_{ij} = (V_i w_j + V_j w_i)/2 + (c_i w_j + c_j w_i)/2 - Σ_l Γs l i j w_l` (`ScatTensorDefs3D`,
`dsym`, `dsF`), stored in the `Sym⁶` basis (`symIdx`, `symCoef`), has the coefficients `dsCoefR`.

* `dsCoef_model`: for the standard frame, `c = -F e₀` and the model connection `modelΓ a₁ a₂ b`
  (`ScatTensorDefs3D.modelChart`), `dsCoef` IS `alphaF F a₁ a₂ b`, the frozen operator of #1693.
* `betaOf α` (`β_k = -α_kᴴ`, `β_0 = α_0ᴴ`) is the formal adjoint in `L²` (Lebesgue, box chart);
  `betaOf_alphaF : betaOf (alphaF …) = betaF …`.
* `dsCoef_true_eq`: the true coefficients are `alphaF + a` with `a = dsCoef` of the DEVIATION
  `(E - e, c + F e₀, Γ - modelΓ)` (linearity), and `betaOf` of them is `betaF + betaOf a`.
* `gaugeCoeffToBox`: every hypothesis of `h1_locErr_le` for `a`, `g = betaOf a`, with
  `K₀ = √2 (e₀ + c₀ + γ₀)`, `K₁ = √2 (e₁ + c₁ + γ₁)`, `δ = √2 (e_δ + c_δ + γ_δ)`,
  `B = dFr F κ + δ`, from per-box bounds on the deviation. The constants are the deviation bounds
  only, so they are uniform over the boxes as soon as those are (end-theorem constraint: they
  depend on the class and `F` only).
* `h1_locErr_le_box`: `h1_locErr_le` with those inputs.

## The one measure (REVIEW_1714 W4)

All box norms use ONE transport: `(T_j u)(Z) = (J_j ρ(Φ_j Z))^{1/2} u(Φ_j Z)`, with `Φ_j` the box
map of #1719 (`boxMap`, Jacobian `J_j = x_j⁴`) and `ρ = x^{2r-4}` the density of `μ_r`
(`ScatTensorDefs3D.measureF`). `T_j` is an isometry from `L²(μ_r)` on the box's image onto
`L²(Lebesgue)` in the box chart, so `U_j = ‖T_j(φ_j u)‖²`, `N_j`, `negSob1` and `hm1 j` are all
Lebesgue quantities of `T_j`-transported fields, and `Σ_j U_j = ‖u‖²_{μ_r}` exactly when
`Σ φ_j² = 1`. No density ratio enters a norm: conjugating `d_F` by `T_j` (the same scalar on
one-forms and on tensors) only adds `-(1/2) V_i log ρ` to the zero-order term, so
`c_i = F V_i(1/x) - (1/2) V_i log ρ`, and `c + F e₀ = O(x_j)` on a box
(`V_0(1/x) = -1 + O(x)`, `V_i log x = O(x)`). That is the `dc` deviation below.

**`F x_j` must be small.** `dc` contains `F (V_0(1/x) + 1) = O(F x_j)`, so `c_δ, c₀ ≲ F x_j R`
(and `c₁ ≲ F x_j`): the deviation constants carry a factor `F`, and the constants built from
them (`K₀`, `K₁`, `δ` here, hence the `x_j R` coefficients a consumer feeds to #1713) depend on
`F`. That is allowed because `F` is fixed FIRST and the collar threshold after it (REVIEW_1713,
order of choice): the consumer puts these `F`-dependent constants into `solR0`, and then
`x_j ≤ 1/(R R₀′)` (`starSolBoundOn_of_boxes`) is where `F x_j R` is made small. No separate
`F x_j ≪ 1` hypothesis appears in this file.

## Scope, stated openly

The pointwise identity "`T_j d_F T_j⁻¹` has coefficients `dsCoefR (E, c, Γ)` with
`E i = Φ_j'⁻¹ V_i(Φ_j Z)`" (chain rule through the affine `Φ_j`) and the bounds on the deviation
for the polar chart (frame facts, #1715's `Γs_le_uniform`) are not in this file: they are the
inputs `dE`, `dc`, `dΓ` and their bounds. The cut `χ_j` of the inner coefficients
(`GaugeOpTrue3D`, scope) is part of the deviation the caller passes.

No mathematical novelty is claimed. The route follows Stefanov–Uhlmann–Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D
open MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D (dEnt dC dL zParam_eq)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (symIdx symCoef modelΓ bendMat)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (dScatCurved zParam bendForm)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (CutOff h1Const)
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (gaugeA abs_le_of_bend)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MeasureTheory Real
open scoped ComplexConjugate

/-! ## The coefficient map -/

/-- The Kronecker delta, real-valued. -/
def kd (a l : Fin 3) : ℝ := if a = l then 1 else 0

lemma abs_kd_le (a l : Fin 3) : |kd a l| ≤ 1 := by unfold kd; split_ifs <;> simp

/-- The coefficients of `(d w)_{ij} = (V_i w_j + V_j w_i)/2 + (c_i w_j + c_j w_i)/2
- Σ_l Γs l i j w_l` in the `Sym⁶` basis, with entries in any real vector space (`ℝ` for the
coefficients, `E3 →L[ℝ] ℝ` for their derivatives): `some m` is the `∂_m` coefficient, `none` the
zero-order one (`k` the `Sym⁶` row, `l` the one-form component). -/
def dsCoefG {M : Type*} [AddCommGroup M] [Module ℝ M] (E : Fin 3 → Fin 3 → M) (c : Fin 3 → M)
    (Γ : Fin 3 → Fin 3 → Fin 3 → M) : Option (Fin 3) → Fin 6 → Fin 3 → M
  | some m, k, l => symCoef k • ((1 / 2 : ℝ) •
      (kd (symIdx k).2 l • E (symIdx k).1 m + kd (symIdx k).1 l • E (symIdx k).2 m))
  | none, k, l => symCoef k • ((1 / 2 : ℝ) •
      (kd (symIdx k).2 l • c (symIdx k).1 + kd (symIdx k).1 l • c (symIdx k).2) -
        (1 / 2 : ℝ) • (Γ l (symIdx k).1 (symIdx k).2 + Γ l (symIdx k).2 (symIdx k).1))

/-- The real coefficients at one point. -/
abbrev dsCoefR (E : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Option (Fin 3) → Fin 6 → Fin 3 → ℝ :=
  dsCoefG E c Γ

/-- The coefficients of a field of frames, zero-order terms and connections, `ℂ`-valued. -/
def dsCoef (E : E3 → Fin 3 → Fin 3 → ℝ) (c : E3 → Fin 3 → ℝ)
    (Γ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ :=
  fun o k l Z => (dsCoefR (E Z) (c Z) (Γ Z) o k l : ℂ)

/-- The formal `L²` adjoint's coefficients: `δ = d*` in divergence form has `β_k = -α_kᴴ`,
`β_0 = α_0ᴴ`. -/
def betaOf (α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ) :
    Option (Fin 3) → Fin 3 → Fin 6 → E3 → ℂ
  | none, l, j => fun Z => conj (α none j l Z)
  | some k, l, j => fun Z => -conj (α (some k) j l Z)

/-! ## The model: `dsCoef` is the frozen `d_F` of #1693 -/

/-- The standard frame. -/
def stdE : Fin 3 → Fin 3 → ℝ := fun i m => kd i m

/-- The model zero-order term `c = -F e₀` (`V_0 (F/x) = -F` for `x = -1/z₀`). -/
def stdC (F : ℝ) : Fin 3 → ℝ := fun i => -F * kd i 0

set_option linter.flexible false in
/-- **The model identity**: for the standard frame, `c = -F e₀` and the model connection, the
coefficients are exactly #1693's frozen `alphaF`. The `72` entries are checked case by case
(`fin_cases`, then `simp` and `field_simp` on each), hence the flexible-tactic linter is off. -/
theorem dsCoefR_model (F a₁ a₂ b : ℝ) (o : Option (Fin 3)) (k : Fin 6) (l : Fin 3) (Z : E3) :
    (dsCoefR stdE (stdC F) (modelΓ a₁ a₂ b) o k l : ℂ) = alphaF F a₁ a₂ b o k l Z := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hs : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, hs]
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rcases o with _ | m
  · fin_cases k <;> fin_cases l <;>
      simp [dsCoefG, alphaF, dC, dEnt, dScatCurved, zParam_eq, stdC, kd, modelΓ, bendMat,
        symIdx, symCoef] <;> field_simp <;> (try simp only [hs2]) <;> ring
  · fin_cases k <;> fin_cases l <;> fin_cases m <;>
      simp [dsCoefG, alphaF, dL, dEnt, dScatCurved, zParam_eq, stdE, kd, symIdx, symCoef] <;>
      field_simp <;> ring_nf <;> simp [Complex.ext_iff, hs2] <;> ring_nf

theorem betaOf_alphaF (F a₁ a₂ b : ℝ) (o : Option (Fin 3)) (l : Fin 3) (j : Fin 6) (Z : E3) :
    betaOf (alphaF F a₁ a₂ b) o l j Z = betaF F a₁ a₂ b o l j Z := by
  rcases o with _ | k
  · rfl
  · simp only [betaOf, alphaF, betaF, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
    have hpi' : (2 * (π : ℂ) * -Complex.I) ≠ 0 := by
      rw [mul_neg]; exact neg_ne_zero.2 hpi
    field_simp

/-! ## Linearity: true = frozen + deviation -/

theorem dsCoefG_add {M : Type*} [AddCommGroup M] [Module ℝ M] (E E' : Fin 3 → Fin 3 → M)
    (c c' : Fin 3 → M) (Γ Γ' : Fin 3 → Fin 3 → Fin 3 → M) (o : Option (Fin 3)) (k : Fin 6)
    (l : Fin 3) :
    dsCoefG (E + E') (c + c') (Γ + Γ') o k l = dsCoefG E c Γ o k l + dsCoefG E' c' Γ' o k l := by
  rcases o with _ | m <;> simp only [dsCoefG, Pi.add_apply, smul_add, smul_sub] <;> abel

theorem dsCoefR_mul (t : ℝ) (E : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (o : Option (Fin 3)) (k : Fin 6) (l : Fin 3) :
    t * dsCoefR E c Γ o k l =
      dsCoefR (fun i m => t * E i m) (fun i => t * c i) (fun k i j => t * Γ k i j) o k l := by
  rcases o with _ | m <;> simp only [dsCoefR, dsCoefG, smul_eq_mul] <;> ring

/-- **The true coefficients are the frozen ones plus those of the deviation.** With the frame
`E = e + dE`, the zero-order term `c = -F e₀ + dc` and the connection `Γ = modelΓ + dΓ`, the
coefficients are `alphaF + dsCoef dE dc dΓ`. -/
theorem dsCoef_true_eq (F a₁ a₂ b : ℝ) (dE : E3 → Fin 3 → Fin 3 → ℝ) (dc : E3 → Fin 3 → ℝ)
    (dΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (o : Option (Fin 3)) (k : Fin 6) (l : Fin 3) (Z : E3) :
    dsCoef (fun Z => stdE + dE Z) (fun Z => stdC F + dc Z) (fun Z => modelΓ a₁ a₂ b + dΓ Z)
        o k l Z = alphaF F a₁ a₂ b o k l Z + dsCoef dE dc dΓ o k l Z := by
  simp only [dsCoef, dsCoefR, dsCoefG_add, Complex.ofReal_add]
  rw [← dsCoefR_model F a₁ a₂ b o k l Z]

theorem betaOf_add (α α' : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ) (o : Option (Fin 3))
    (l : Fin 3) (j : Fin 6) (Z : E3) :
    betaOf (fun o k l Z => α o k l Z + α' o k l Z) o l j Z =
      betaOf α o l j Z + betaOf α' o l j Z := by
  rcases o with _ | k <;> simp only [betaOf, map_add, neg_add]

/-- The adjoint of the true coefficients is `betaF` plus the adjoint of the deviation: the inner
coefficients that #1693 takes are `β_F + g` with `g = betaOf (dsCoef dE dc dΓ)`. -/
theorem betaOf_true_eq (F a₁ a₂ b : ℝ) (dE : E3 → Fin 3 → Fin 3 → ℝ) (dc : E3 → Fin 3 → ℝ)
    (dΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (o : Option (Fin 3)) (l : Fin 3) (j : Fin 6) (Z : E3) :
    betaOf (dsCoef (fun Z => stdE + dE Z) (fun Z => stdC F + dc Z)
        (fun Z => modelΓ a₁ a₂ b + dΓ Z)) o l j Z =
      betaF F a₁ a₂ b o l j Z + betaOf (dsCoef dE dc dΓ) o l j Z := by
  have : dsCoef (fun Z => stdE + dE Z) (fun Z => stdC F + dc Z)
      (fun Z => modelΓ a₁ a₂ b + dΓ Z) =
      fun o k l Z => alphaF F a₁ a₂ b o k l Z + dsCoef dE dc dΓ o k l Z := by
    funext o k l Z; exact dsCoef_true_eq F a₁ a₂ b dE dc dΓ o k l Z
  rw [this, betaOf_add, betaOf_alphaF]

/-! ## Size of the coefficients -/

lemma abs_symCoef_le (k : Fin 6) : |symCoef k| ≤ √2 := by
  have h1 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  fin_cases k <;> simp [symCoef, h1, abs_of_nonneg (Real.sqrt_nonneg 2)]

lemma norm_half_kd_le {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M] {p q : M} {e : ℝ}
    (hp : ‖p‖ ≤ e) (hq : ‖q‖ ≤ e) (a b a' b' : Fin 3) :
    ‖(1 / 2 : ℝ) • (kd a b • p + kd a' b' • q)‖ ≤ e := by
  have h1 : ‖kd a b • p‖ ≤ e := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_kd_le a b, abs_nonneg (kd a b), norm_nonneg p]
  have h2 : ‖kd a' b' • q‖ ≤ e := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_kd_le a' b', abs_nonneg (kd a' b'), norm_nonneg q]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := norm_add_le (kd a b • p) (kd a' b' • q)
  linarith

/-- All coefficients are at most `√2 (e + e' + e'')` when the frame entries are at most `e`,
the zero-order terms at most `e'` and the connection at most `e''`. -/
theorem norm_dsCoefG_le {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    {E : Fin 3 → Fin 3 → M} {c : Fin 3 → M} {Γ : Fin 3 → Fin 3 → Fin 3 → M} {e e' e'' : ℝ}
    (hE : ∀ i m, ‖E i m‖ ≤ e) (hc : ∀ i, ‖c i‖ ≤ e') (hΓ : ∀ k i j, ‖Γ k i j‖ ≤ e'')
    (o : Option (Fin 3)) (k : Fin 6) (l : Fin 3) :
    ‖dsCoefG E c Γ o k l‖ ≤ √2 * (e + e' + e'') := by
  have he : 0 ≤ e := (norm_nonneg _).trans (hE 0 0)
  have he' : 0 ≤ e' := (norm_nonneg _).trans (hc 0)
  have he'' : 0 ≤ e'' := (norm_nonneg _).trans (hΓ 0 0 0)
  have hs : ‖symCoef k‖ ≤ √2 := by rw [Real.norm_eq_abs]; exact abs_symCoef_le k
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  rcases o with _ | m
  · simp only [dsCoefG]
    rw [norm_smul]
    have hcc := norm_half_kd_le (hc (symIdx k).1) (hc (symIdx k).2) (symIdx k).2 l (symIdx k).1 l
    have hgg : ‖(1 / 2 : ℝ) • (Γ l (symIdx k).1 (symIdx k).2 + Γ l (symIdx k).2 (symIdx k).1)‖
        ≤ e'' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := norm_add_le (Γ l (symIdx k).1 (symIdx k).2) (Γ l (symIdx k).2 (symIdx k).1)
      linarith [hΓ l (symIdx k).1 (symIdx k).2, hΓ l (symIdx k).2 (symIdx k).1]
    have hsub := (norm_sub_le _ _).trans (add_le_add hcc hgg)
    calc ‖symCoef k‖ * _ ≤ √2 * (e' + e'') := mul_le_mul hs hsub (norm_nonneg _) h2
      _ ≤ √2 * (e + e' + e'') := by nlinarith
  · simp only [dsCoefG]
    rw [norm_smul]
    have hee := norm_half_kd_le (hE (symIdx k).1 m) (hE (symIdx k).2 m) (symIdx k).2 l
      (symIdx k).1 l
    calc ‖symCoef k‖ * _ ≤ √2 * e := mul_le_mul hs hee (norm_nonneg _) h2
      _ ≤ √2 * (e + e' + e'') := by nlinarith

/-! ## Regularity of the coefficients -/

theorem hasFDerivAt_dsCoefG {pE : E3 → Fin 3 → Fin 3 → ℝ} {pc : E3 → Fin 3 → ℝ}
    {pΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {DE : Fin 3 → Fin 3 → E3 →L[ℝ] ℝ}
    {Dc : Fin 3 → E3 →L[ℝ] ℝ} {DΓ : Fin 3 → Fin 3 → Fin 3 → E3 →L[ℝ] ℝ} {Z : E3}
    (hE : ∀ i m, HasFDerivAt (fun Z => pE Z i m) (DE i m) Z)
    (hc : ∀ i, HasFDerivAt (fun Z => pc Z i) (Dc i) Z)
    (hΓ : ∀ k i j, HasFDerivAt (fun Z => pΓ Z k i j) (DΓ k i j) Z)
    (o : Option (Fin 3)) (k : Fin 6) (l : Fin 3) :
    HasFDerivAt (fun Z => dsCoefG (pE Z) (pc Z) (pΓ Z) o k l) (dsCoefG DE Dc DΓ o k l) Z := by
  rcases o with _ | m
  · simp only [dsCoefG]
    exact (((((hc (symIdx k).1).const_smul (kd (symIdx k).2 l)).add
      ((hc (symIdx k).2).const_smul (kd (symIdx k).1 l))).const_smul (1 / 2 : ℝ)).sub
      (((hΓ l (symIdx k).1 (symIdx k).2).add (hΓ l (symIdx k).2 (symIdx k).1)).const_smul
        (1 / 2 : ℝ))).const_smul (symCoef k)
  · simp only [dsCoefG]
    exact ((((hE (symIdx k).1 m).const_smul (kd (symIdx k).2 l)).add
      ((hE (symIdx k).2 m).const_smul (kd (symIdx k).1 l))).const_smul (1 / 2 : ℝ)).const_smul
        (symCoef k)

theorem measurable_dsCoefG {pE : E3 → Fin 3 → Fin 3 → ℝ} {pc : E3 → Fin 3 → ℝ}
    {pΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hE : ∀ i m, Measurable fun Z => pE Z i m) (hc : ∀ i, Measurable fun Z => pc Z i)
    (hΓ : ∀ k i j, Measurable fun Z => pΓ Z k i j) (o : Option (Fin 3)) (k : Fin 6) (l : Fin 3) :
    Measurable fun Z => dsCoefG (pE Z) (pc Z) (pΓ Z) o k l := by
  rcases o with _ | m
  · simp only [dsCoefG]
    exact (((((hc (symIdx k).1).const_smul (kd (symIdx k).2 l)).add
      ((hc (symIdx k).2).const_smul (kd (symIdx k).1 l))).const_smul (1 / 2 : ℝ)).sub
      (((hΓ l (symIdx k).1 (symIdx k).2).add (hΓ l (symIdx k).2 (symIdx k).1)).const_smul
        (1 / 2 : ℝ))).const_smul (symCoef k)
  · simp only [dsCoefG]
    exact ((((hE (symIdx k).1 m).const_smul (kd (symIdx k).2 l)).add
      ((hE (symIdx k).2 m).const_smul (kd (symIdx k).1 l))).const_smul (1 / 2 : ℝ)).const_smul
        (symCoef k)

lemma norm_betaOf_le {α : Option (Fin 3) → Fin 6 → Fin 3 → E3 → ℂ} {K : ℝ}
    (h : ∀ o k l Z, ‖α o k l Z‖ ≤ K) (o : Option (Fin 3)) (l : Fin 3) (j : Fin 6) (Z : E3) :
    ‖betaOf α o l j Z‖ ≤ K := by
  rcases o with _ | k
  · simp only [betaOf, RCLike.norm_conj]; exact h _ _ _ _
  · simp only [betaOf, norm_neg, RCLike.norm_conj]; exact h _ _ _ _

/-! ## The coefficients #1693 takes, with their bounds -/

/-- **K2B-6: every coefficient hypothesis of `h1_locErr_le` for one box.** Let the deviation of
box `j` from the frozen model (frame `dE`, zero-order term `dc`, connection `dΓ`, already cut off
near the box, in the box chart) be measurable with

* `|dE| ≤ e_δ`, `|dc| ≤ c_δ`, `|dΓ| ≤ γ_δ` everywhere (the inner bound: `≲ x_j R`);
* `|φ dE| ≤ e₀`, `|φ dc| ≤ c₀`, `|φ dΓ| ≤ γ₀` (the outer bound: `≲ x_j R` on `supp φ`);
* `φ dE`, `φ dc`, `φ dΓ` differentiable with `‖∇(φ ·)‖ ≤ e₁, c₁, γ₁`.

Then `a = dsCoef dE dc dΓ` and `g = betaOf a` satisfy the hypotheses of `h1_locErr_le` with
`K₀ = √2 (e₀ + c₀ + γ₀)`, `K₁ = √2 (e₁ + c₁ + γ₁)`, `δ = √2 (e_δ + c_δ + γ_δ)` and
`B = dFr F κ + δ`. By `dsCoef_true_eq` and `betaOf_true_eq`, `α_F + a` and `β_F + g` are the
coefficients of the true operator and of its `L²` adjoint. -/
theorem gaugeCoeffToBox {F a₁ a₂ b κ : ℝ} (hF : 0 ≤ F) (ha₁ : |a₁| ≤ κ) (ha₂ : |a₂| ≤ κ)
    (hb : |b| ≤ κ) {φ : E3 → ℝ} {dE : E3 → Fin 3 → Fin 3 → ℝ} {dc : E3 → Fin 3 → ℝ}
    {dΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hmE : ∀ i m, Measurable fun Z => dE Z i m) (hmc : ∀ i, Measurable fun Z => dc Z i)
    (hmΓ : ∀ k i j, Measurable fun Z => dΓ Z k i j)
    {eδ cδ γδ e₀ c₀ γ₀ e₁ c₁ γ₁ : ℝ}
    (hEδ : ∀ Z i m, |dE Z i m| ≤ eδ) (hcδ : ∀ Z i, |dc Z i| ≤ cδ)
    (hΓδ : ∀ Z k i j, |dΓ Z k i j| ≤ γδ)
    (hE₀ : ∀ Z i m, |φ Z * dE Z i m| ≤ e₀) (hc₀ : ∀ Z i, |φ Z * dc Z i| ≤ c₀)
    (hΓ₀ : ∀ Z k i j, |φ Z * dΓ Z k i j| ≤ γ₀)
    (hdE : ∀ i m, Differentiable ℝ fun Z => φ Z * dE Z i m)
    (hdc : ∀ i, Differentiable ℝ fun Z => φ Z * dc Z i)
    (hdΓ : ∀ k i j, Differentiable ℝ fun Z => φ Z * dΓ Z k i j)
    (hE₁ : ∀ Z i m, ‖fderiv ℝ (fun Z => φ Z * dE Z i m) Z‖ ≤ e₁)
    (hc₁ : ∀ Z i, ‖fderiv ℝ (fun Z => φ Z * dc Z i) Z‖ ≤ c₁)
    (hΓ₁ : ∀ Z k i j, ‖fderiv ℝ (fun Z => φ Z * dΓ Z k i j) Z‖ ≤ γ₁) :
    (∀ o i l, IsBdd (dsCoef dE dc dΓ o i l)) ∧
    (∀ o i l, Differentiable ℝ fun x => (φ x : ℂ) * dsCoef dE dc dΓ o i l x) ∧
    (∀ o i l x, ‖(φ x : ℂ) * dsCoef dE dc dΓ o i l x‖ ≤ √2 * (e₀ + c₀ + γ₀)) ∧
    (∀ o i l x, ‖fderiv ℝ (fun x => (φ x : ℂ) * dsCoef dE dc dΓ o i l x) x‖ ≤
      √2 * (e₁ + c₁ + γ₁)) ∧
    (∀ o l j, AEStronglyMeasurable (betaOf (dsCoef dE dc dΓ) o l j)) ∧
    (∀ o l j x, ‖betaOf (dsCoef dE dc dΓ) o l j x‖ ≤ √2 * (eδ + cδ + γδ)) ∧
    (∀ o l j x, ‖betaF F a₁ a₂ b o l j x + betaOf (dsCoef dE dc dΓ) o l j x‖ ≤
      dFr F κ + √2 * (eδ + cδ + γδ)) := by
  -- the deviation coefficients, their size, their measurability
  have hsz : ∀ o k l Z, ‖dsCoef dE dc dΓ o k l Z‖ ≤ √2 * (eδ + cδ + γδ) := by
    intro o k l Z
    rw [dsCoef, Complex.norm_real]
    exact norm_dsCoefG_le (fun i m => by rw [Real.norm_eq_abs]; exact hEδ Z i m)
      (fun i => by rw [Real.norm_eq_abs]; exact hcδ Z i)
      (fun k i j => by rw [Real.norm_eq_abs]; exact hΓδ Z k i j) o k l
  have hmeas : ∀ o k l, Measurable (dsCoef dE dc dΓ o k l) := fun o k l =>
    Complex.measurable_ofReal.comp (measurable_dsCoefG hmE hmc hmΓ o k l)
  -- `φ a` is the coefficient of the cut deviation
  have hφa : ∀ o k l, (fun x => (φ x : ℂ) * dsCoef dE dc dΓ o k l x) = fun x =>
      ((dsCoefR (fun i m => φ x * dE x i m) (fun i => φ x * dc x i)
        (fun k i j => φ x * dΓ x k i j) o k l : ℝ) : ℂ) := by
    intro o k l; funext x
    rw [dsCoef, ← Complex.ofReal_mul, dsCoefR_mul]
  have hder : ∀ o k l x, HasFDerivAt (fun x => (φ x : ℂ) * dsCoef dE dc dΓ o k l x)
      (Complex.ofRealCLM.comp (dsCoefG (fun i m => fderiv ℝ (fun Z => φ Z * dE Z i m) x)
        (fun i => fderiv ℝ (fun Z => φ Z * dc Z i) x)
        (fun k i j => fderiv ℝ (fun Z => φ Z * dΓ Z k i j) x) o k l)) x := by
    intro o k l x
    rw [hφa]
    exact Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_dsCoefG
      (pE := fun Z i m => φ Z * dE Z i m) (pc := fun Z i => φ Z * dc Z i)
      (pΓ := fun Z k i j => φ Z * dΓ Z k i j)
      (fun i m => (hdE i m x).hasFDerivAt) (fun i => (hdc i x).hasFDerivAt)
      (fun k i j => (hdΓ k i j x).hasFDerivAt) o k l)
  refine ⟨fun o i l => ⟨(hmeas o i l).aestronglyMeasurable, _, hsz o i l⟩,
    fun o i l x => (hder o i l x).differentiableAt, fun o i l x => ?_, fun o i l x => ?_,
    fun o l j => ?_, fun o l j x => norm_betaOf_le hsz o l j x, fun o l j x => ?_⟩
  · have e := congrFun (hφa o i l) x
    rw [e, Complex.norm_real]
    exact norm_dsCoefG_le (fun i m => by rw [Real.norm_eq_abs]; exact hE₀ x i m)
      (fun i => by rw [Real.norm_eq_abs]; exact hc₀ x i)
      (fun k i j => by rw [Real.norm_eq_abs]; exact hΓ₀ x k i j) o i l
  · rw [(hder o i l x).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact norm_dsCoefG_le (fun i m => hE₁ x i m) (fun i => hc₁ x i)
      (fun k i j => hΓ₁ x k i j) o i l
  · rcases o with _ | k
    · exact (Complex.continuous_conj.measurable.comp (hmeas none j l)).aestronglyMeasurable
    · exact (Complex.continuous_conj.measurable.comp
        (hmeas (some k) j l)).neg.aestronglyMeasurable
  · exact (norm_add_le _ _).trans (add_le_add (norm_betaF_le hF ha₁ ha₂ hb o l j x)
      (norm_betaOf_le hsz o l j x))

/-- **4e-op for one box, from its deviation.** `h1_locErr_le` with the coefficients of
`gaugeCoeffToBox`: `K₀ = √2 (e₀ + c₀ + γ₀)`, `K₁ = √2 (e₁ + c₁ + γ₁)`, `δ = √2 (e_δ + c_δ + γ_δ)`,
`B = dFr F κ_max + δ`. -/
theorem h1_locErr_le_box {F κ_min κ_max a₁ a₂ b : ℝ} (hF : 1 ≤ F) (hκ : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G) {dE : E3 → Fin 3 → Fin 3 → ℝ}
    {dc : E3 → Fin 3 → ℝ} {dΓ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hmE : ∀ i m, Measurable fun Z => dE Z i m) (hmc : ∀ i, Measurable fun Z => dc Z i)
    (hmΓ : ∀ k i j, Measurable fun Z => dΓ Z k i j)
    {eδ cδ γδ e₀ c₀ γ₀ e₁ c₁ γ₁ : ℝ}
    (hEδ : ∀ Z i m, |dE Z i m| ≤ eδ) (hcδ : ∀ Z i, |dc Z i| ≤ cδ)
    (hΓδ : ∀ Z k i j, |dΓ Z k i j| ≤ γδ)
    (hE₀ : ∀ Z i m, |φ Z * dE Z i m| ≤ e₀) (hc₀ : ∀ Z i, |φ Z * dc Z i| ≤ c₀)
    (hΓ₀ : ∀ Z k i j, |φ Z * dΓ Z k i j| ≤ γ₀)
    (hdE : ∀ i m, Differentiable ℝ fun Z => φ Z * dE Z i m)
    (hdc : ∀ i, Differentiable ℝ fun Z => φ Z * dc Z i)
    (hdΓ : ∀ k i j, Differentiable ℝ fun Z => φ Z * dΓ Z k i j)
    (hE₁ : ∀ Z i m, ‖fderiv ℝ (fun Z => φ Z * dE Z i m) Z‖ ≤ e₁)
    (hc₁ : ∀ Z i, ‖fderiv ℝ (fun Z => φ Z * dc Z i) Z‖ ≤ c₁)
    (hΓ₁ : ∀ Z k i j, ‖fderiv ℝ (fun Z => φ Z * dΓ Z k i j) Z‖ ≤ γ₁)
    (u : Fin 6 → Lp (α := E3) ℂ 2 (volume : Measure E3)) :
    (∀ i, WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b hφ (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ)) u i)))
    ∧ ∑ i, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b hφ (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ)) u i)) ≤
      3 * (36 * h1Const (F / 4) (2 * G * gaugeA F κ_max) * ∑ j, ‖u j‖ ^ 2 +
        6 * ((48 * (dFr F κ_max + √2 * (eδ + cδ + γδ)) * ∑ j, ‖u j‖) ^ 2 *
          ((√2 * (e₀ + c₀ + γ₀)) ^ 2 +
            3 * (√2 * (e₀ + c₀ + γ₀) + √2 * (e₁ + c₁ + γ₁) * (1 / F)) ^ 2 / 4)) +
        6 * ((48 * (√2 * (eδ + cδ + γδ)) * ∑ j, ‖u j‖) ^ 2 * ((M * dFr F κ_max) ^ 2 +
          3 * (M * dFr F κ_max + G * dFr F κ_max * (1 / F)) ^ 2 / 4))) := by
  obtain ⟨hb₁, hb₂, hbb⟩ := abs_le_of_bend hκ hbend
  obtain ⟨ha, hpa, hpa0, hpa1, hgm, hg, hB⟩ :=
    gaugeCoeffToBox (F := F) (a₁ := a₁) (a₂ := a₂) (b := b) (φ := φ) (by linarith)
      hb₁ hb₂ hbb hmE hmc hmΓ hEδ hcδ hΓδ hE₀ hc₀ hΓ₀ hdE hdc hdΓ
      hE₁ hc₁ hΓ₁
  exact h1_locErr_le hF hκ hbend hφ ha hpa hpa0 hpa1 hgm hg hB u

end MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D
