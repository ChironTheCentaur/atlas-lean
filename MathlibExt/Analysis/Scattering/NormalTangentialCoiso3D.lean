/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D

/-!
# The tangential gauge component and the coisotropic bound on a frozen box (W6c-1, W6c-2)

Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021)) solve the normal-gauge transport system
column by column. After `v_N` (W6b), the tangential component `v_T` solves
`u^s_NT + A_NT v_T + B_NT v_N = 0` with `σ(A_NT) = ½(ξ + iF)` and `σ(B_NT) = ½ η ⊗`, and the
tangential-tangential part of `u = u^s + d^s_F v` loses two derivatives (their `eq:u-coiso-0`).
This file proves both bounds on W6a's frozen box, on the Fourier side.

Conventions are W6a's (`NormalGaugeSpaces3D`): `ν ∈ ℝ³`, coordinate `0` is the frozen `x²∂_x`
direction, `a = 2πν₀` is the symbol of `D₀ = x²D_x`, `ξ_F = a + iF` (`symXiF`, `|ξ_F|² = xiSq`),
`η = 2πν_T = (2πν₁, 2πν₂)` (`etaVec`, `|η|² = zetaSq − xiSq`), `‖·‖²_s = ∫ sobWt F s ‖·‖²`.
The `x` here is abstract (W6a's box coordinate `0`); consumers instantiate it with the
`g₁`-normal coordinate of `S_τ` (planner RULING 28), never the Euclidean `τ − ‖z‖`.

## Main results

* `vT_pointwise`, `vT_bound` (**W6c-1**): for `1 ≤ F`, `‖β‖ ≤ F/4` (frozen lower order, `β = 0`
  allowed) and `(½ξ_F + β) V̂_T = −Û − ½ V̂_N η` a.e.,
  `‖V_T‖²₋₁ + ‖D₀V_T‖²₋₁ + ‖D₀²V_T‖²₋₁ ≤ 96‖U‖²₀ + 16‖V_N‖²₀ + 8‖D₀V_N‖²₀`.
* `uTT_pointwise`, `uTT_bound_of_vT` (**W6c-2**, tangential-tangential part of `eq:u-coiso-0`):
  if `‖û_TT − û^s_TT − i·sym(η ⊗ V̂_T)‖ ≤ K(‖V̂_N‖ + ‖V̂_T‖)` a.e. (the frozen Christoffel terms
  `κ V_N + κ′ V_T`, `|κ|, ‖κ′‖ ≤ K`, review R1), then
  `Σ_{k ≤ 2} ‖D₀^k u_TT‖²₋₂ ≤ 9‖u^s‖²₀ + (3 + 6K²) Σ_{k ≤ 2} ‖D₀^k V_T‖²₋₁ + 18K²‖V_N‖²₀`.
* `uTT_bound`: the two combined, `C′(K)` explicit.
* `symTT`: `sym(η ⊗ v)` in the orthonormal tangential `Sym²` frame
  (`e₁e₁`, `(e₁e₂ + e₂e₁)/√2`, `e₂e₂`; the frame of W6a's `XSp`), with `‖symTT η v‖ ≤ ‖η‖‖v‖`.

## Controls

* `vT_fails_F_zero`: at `F = 0`, `ν = (0, 1, 0)`, the equation reads `0 = 0` for zero data, so
  no constant bounds `‖V̂_T‖²₋₁` (the `ν₀ = 0` modes need `F`).
* `not_vT_bound_without_D0VN`: dropping `‖D₀V_N‖` from the right side is false (pointwise
  family with `|η| = a² ≫ a ≫ F = 1`).

## Scope

Frozen coefficients (constant `β`, constant Christoffel bounds). The true-`x`, `y`-dependent
freezing error is W6c-3 (statement to be agreed before it is built). No novelty is claimed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D

open Real MeasureTheory
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 V3 zetaSq zetaSq_pos sq_le_zetaSq
  continuous_zetaSq)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (xiSq xiSq_le_zetaSq symXiF
  norm_sq_symXiF sobWt continuous_xiSq)

/-- Tangential vectors (coefficients in an orthonormal tangential frame). -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-! ## 1. Symbols -/

/-- `a = 2πν₀`, the symbol of `D₀ = x²D_x`. -/
def aSym (ν : E3) : ℝ := 2 * π * ν 0

/-- `η = 2πν_T`, the tangential frequency. -/
def etaVec (ν : E3) : C2 := !₂[((2 * π * ν 1 : ℝ) : ℂ), ((2 * π * ν 2 : ℝ) : ℂ)]

lemma norm_sq_etaVec (ν : E3) : ‖etaVec ν‖ ^ 2 = (2 * π * ν 1) ^ 2 + (2 * π * ν 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [etaVec, Fin.sum_univ_two, Complex.norm_real, mul_pow, sq_abs]

lemma zetaSq_eq (F : ℝ) (ν : E3) : zetaSq F ν = xiSq F ν + ‖etaVec ν‖ ^ 2 := by
  rw [norm_sq_etaVec]
  simp only [zetaSq, xiSq]
  ring

lemma xiSq_eq (F : ℝ) (ν : E3) : xiSq F ν = F ^ 2 + aSym ν ^ 2 := rfl

/-- `sym(η ⊗ v)` in the orthonormal tangential `Sym²` frame (`√2` on the off-diagonal slot). -/
def symTT (η v : C2) : V3 :=
  !₂[η 0 * v 0, (η 0 * v 1 + η 1 * v 0) / (√2 : ℂ), η 1 * v 1]

lemma norm_sq_C2 (v : C2) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma norm_symTT_le (η v : C2) : ‖symTT η v‖ ≤ ‖η‖ * ‖v‖ := by
  have key : ‖symTT η v‖ ^ 2 ≤ (‖η‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_C2 η, norm_sq_C2 v, EuclideanSpace.norm_sq_eq]
    simp only [symTT, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, norm_mul, norm_div]
    have h2 : ‖(√2 : ℂ)‖ = √2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [h2, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have ht := norm_add_le (η 0 * v 1) (η 1 * v 0)
    rw [norm_mul, norm_mul] at ht
    have hs : ‖η 0 * v 1 + η 1 * v 0‖ ^ 2 ≤ 2 * ((‖η 0‖ * ‖v 1‖) ^ 2 + (‖η 1‖ * ‖v 0‖) ^ 2) := by
      nlinarith [norm_nonneg (η 0 * v 1 + η 1 * v 0),
        mul_nonneg (norm_nonneg (η 0)) (norm_nonneg (v 1)),
        mul_nonneg (norm_nonneg (η 1)) (norm_nonneg (v 0)),
        sq_nonneg (‖η 0‖ * ‖v 1‖ - ‖η 1‖ * ‖v 0‖)]
    nlinarith [hs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key

/-! ## 2. W6c-1: the tangential component in `H⁻¹` with `D₀`, `D₀²` -/

/-- `|½ ξ_F + β| ≥ ¼ |ξ_F|` when `|β| ≤ F/4`. -/
lemma norm_half_xi_add_ge {F : ℝ} (hF : 0 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) (ν : E3) :
    ‖symXiF F ν‖ / 4 ≤ ‖(1 / 2 : ℂ) * symXiF F ν + β‖ := by
  have hxi : F ≤ ‖symXiF F ν‖ := by
    have h := norm_sq_symXiF F ν
    have : F ^ 2 ≤ ‖symXiF F ν‖ ^ 2 := by rw [h, xiSq]; nlinarith [sq_nonneg (2 * π * ν 0)]
    exact (pow_le_pow_iff_left₀ hF (norm_nonneg _) two_ne_zero).1 this
  have h1 : ‖(1 / 2 : ℂ) * symXiF F ν‖ = ‖symXiF F ν‖ / 2 := by
    rw [norm_mul]; norm_num; ring
  have := norm_sub_norm_le ((1 / 2 : ℂ) * symXiF F ν) (-β)
  rw [sub_neg_eq_add, h1, norm_neg] at this
  linarith

/-- **W6c-1, the symbol step.** `xiSq ‖V̂_T‖² ≤ 32 ‖Û‖² + 8 |η|² ‖V̂_N‖²`. -/
lemma xiSq_mul_vT_le {F : ℝ} (hF : 0 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {ν : E3}
    {U VT : C2} {VN : ℂ}
    (heq : ((1 / 2 : ℂ) * symXiF F ν + β) • VT = -U - ((1 / 2 : ℂ) * VN) • etaVec ν) :
    xiSq F ν * ‖VT‖ ^ 2 ≤ 32 * ‖U‖ ^ 2 + 8 * ‖etaVec ν‖ ^ 2 * ‖VN‖ ^ 2 := by
  have hL : ‖symXiF F ν‖ / 4 * ‖VT‖ ≤ ‖U‖ + ‖etaVec ν‖ * ‖VN‖ / 2 := by
    calc ‖symXiF F ν‖ / 4 * ‖VT‖ ≤ ‖((1 / 2 : ℂ) * symXiF F ν + β) • VT‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (norm_half_xi_add_ge hF hβ ν) (norm_nonneg _)
      _ = ‖-U - ((1 / 2 : ℂ) * VN) • etaVec ν‖ := by rw [heq]
      _ ≤ ‖-U‖ + ‖((1 / 2 : ℂ) * VN) • etaVec ν‖ := norm_sub_le _ _
      _ = ‖U‖ + ‖etaVec ν‖ * ‖VN‖ / 2 := by
          rw [norm_neg, norm_smul, norm_mul]; norm_num; ring
  have hsq : xiSq F ν * ‖VT‖ ^ 2 = 16 * (‖symXiF F ν‖ / 4 * ‖VT‖) ^ 2 := by
    rw [← norm_sq_symXiF]; ring
  rw [hsq]
  have h0 : 0 ≤ ‖symXiF F ν‖ / 4 * ‖VT‖ := by positivity
  have h1 := pow_le_pow_left₀ h0 hL 2
  nlinarith [h1, sq_nonneg (2 * ‖U‖ - ‖etaVec ν‖ * ‖VN‖)]

/-- Real-variable core of W6c-1: with `x = F² + A ≥ 1 + A`, `z = x + E` and `x v ≤ 32u + 8En`,
`z⁻¹ (1 + A + A²) v ≤ 96u + 16n + 8An`. -/
lemma core_ineq {F A E u v n : ℝ} (hF : 1 ≤ F) (hA : 0 ≤ A) (hE : 0 ≤ E) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hn : 0 ≤ n) (h : (F ^ 2 + A) * v ≤ 32 * u + 8 * E * n) :
    (F ^ 2 + A + E)⁻¹ * v + (F ^ 2 + A + E)⁻¹ * A * v + (F ^ 2 + A + E)⁻¹ * A ^ 2 * v ≤
      96 * u + 16 * n + 8 * A * n := by
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have hz : 0 < F ^ 2 + A + E := by linarith
  have e : (F ^ 2 + A + E)⁻¹ * v + (F ^ 2 + A + E)⁻¹ * A * v + (F ^ 2 + A + E)⁻¹ * A ^ 2 * v =
      (1 + A + A ^ 2) * v / (F ^ 2 + A + E) := by field_simp
  rw [e, div_le_iff₀ hz]
  have s1 : (1 + A + A ^ 2) * v ≤ (2 + A) * ((F ^ 2 + A) * v) := by nlinarith [mul_nonneg hA hv]
  have s2 : (2 + A) * ((F ^ 2 + A) * v) ≤ (2 + A) * (32 * u + 8 * E * n) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  nlinarith [mul_nonneg hA hu, mul_nonneg hE hn, mul_nonneg (mul_nonneg hA hE) hn,
    mul_nonneg hA hn, mul_nonneg (mul_nonneg hA hA) hn, mul_nonneg hu (by linarith : 0 ≤ F ^ 2 - 1),
    mul_nonneg (mul_nonneg hA hu) (by linarith : 0 ≤ F ^ 2 - 1), mul_nonneg hE hu,
    mul_nonneg (mul_nonneg hA hn) (by linarith : 0 ≤ F ^ 2 - 1),
    mul_nonneg hn (by linarith : 0 ≤ F ^ 2 - 1), mul_nonneg (mul_nonneg hA hE) hu]

/-- **W6c-1, pointwise.** -/
theorem vT_pointwise {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {ν : E3}
    {U VT : C2} {VN : ℂ}
    (heq : ((1 / 2 : ℂ) * symXiF F ν + β) • VT = -U - ((1 / 2 : ℂ) * VN) • etaVec ν) :
    sobWt F (-1) ν * ‖VT‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 2 * ‖VT‖ ^ 2 +
        sobWt F (-1) ν * aSym ν ^ 4 * ‖VT‖ ^ 2 ≤
      96 * ‖U‖ ^ 2 + 16 * ‖VN‖ ^ 2 + 8 * (aSym ν ^ 2 * ‖VN‖ ^ 2) := by
  have h := xiSq_mul_vT_le (by linarith) hβ heq
  rw [xiSq_eq] at h
  have hs : sobWt F (-1) ν = (F ^ 2 + aSym ν ^ 2 + ‖etaVec ν‖ ^ 2)⁻¹ := by
    rw [sobWt, zpow_neg_one, zetaSq_eq, xiSq_eq]
  rw [hs]
  have := core_ineq (E := ‖etaVec ν‖ ^ 2) (u := ‖U‖ ^ 2) (v := ‖VT‖ ^ 2) (n := ‖VN‖ ^ 2) hF
    (sq_nonneg (aSym ν))
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by linarith)
  have e : (aSym ν ^ 2) ^ 2 = aSym ν ^ 4 := by ring
  rw [e] at this
  linarith

lemma measurable_aSym : Measurable aSym := by
  unfold aSym; fun_prop

lemma measurable_sobWt {F : ℝ} (hF : 0 < F) (s : ℤ) : Measurable (sobWt F s) :=
  (NormalGaugeSpaces3D.continuous_sobWt hF s).measurable

/-- **W6c-1** (`v_T ∈ H⁻¹` with `D₀`, `D₀²`). For `1 ≤ F`, `‖β‖ ≤ F/4` and the frozen
equation `(½ ξ_F + β) V̂_T = −Û − ½ V̂_N η` a.e.,
`‖V_T‖²₋₁ + ‖D₀V_T‖²₋₁ + ‖D₀²V_T‖²₋₁ ≤ 96‖U‖²₀ + 16‖V_N‖²₀ + 8‖D₀V_N‖²₀`. The left side is
integrable (it is returned), so no assumption on `V_T` beyond measurability is made. -/
theorem vT_bound {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4)
    {U VT : E3 → C2} {VN : E3 → ℂ} (hVT : AEStronglyMeasurable VT)
    (hU : Integrable fun ν => ‖U ν‖ ^ 2) (hN : Integrable fun ν => ‖VN ν‖ ^ 2)
    (hN1 : Integrable fun ν => aSym ν ^ 2 * ‖VN ν‖ ^ 2)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) • VT ν = -U ν - ((1 / 2 : ℂ) * VN ν) • etaVec ν) :
    ((Integrable fun ν => sobWt F (-1) ν * ‖VT ν‖ ^ 2) ∧
      (Integrable fun ν => sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2) ∧
      (Integrable fun ν => sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2)) ∧
    (∫ ν, sobWt F (-1) ν * ‖VT ν‖ ^ 2) + (∫ ν, sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2) +
        (∫ ν, sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2) ≤
      96 * (∫ ν, ‖U ν‖ ^ 2) + 16 * (∫ ν, ‖VN ν‖ ^ 2) + 8 * (∫ ν, aSym ν ^ 2 * ‖VN ν‖ ^ 2) := by
  have hF0 : 0 < F := by linarith
  have hw := measurable_sobWt hF0 (-1)
  have hw0 : ∀ ν, 0 ≤ sobWt F (-1) ν := fun ν => (NormalGaugeSpaces3D.sobWt_pos hF0 _ ν).le
  have hm : AEStronglyMeasurable fun ν => ‖VT ν‖ ^ 2 := (hVT.norm.pow 2)
  have hR : Integrable fun ν => 96 * ‖U ν‖ ^ 2 + 16 * ‖VN ν‖ ^ 2 +
      8 * (aSym ν ^ 2 * ‖VN ν‖ ^ 2) :=
    ((hU.const_mul 96).add (hN.const_mul 16)).add (hN1.const_mul 8)
  have hpt : ∀ᵐ ν, sobWt F (-1) ν * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2 ≤
      96 * ‖U ν‖ ^ 2 + 16 * ‖VN ν‖ ^ 2 + 8 * (aSym ν ^ 2 * ‖VN ν‖ ^ 2) :=
    heq.mono fun ν h => vT_pointwise hF hβ h
  have hnn : ∀ ν, 0 ≤ sobWt F (-1) ν * ‖VT ν‖ ^ 2 := fun ν => mul_nonneg (hw0 ν) (sq_nonneg _)
  have hnn1 : ∀ ν, 0 ≤ sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 := fun ν =>
    mul_nonneg (mul_nonneg (hw0 ν) (by positivity)) (sq_nonneg _)
  have hnn2 : ∀ ν, 0 ≤ sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2 := fun ν =>
    mul_nonneg (mul_nonneg (hw0 ν) (by positivity)) (sq_nonneg _)
  have mk : ∀ g : E3 → ℝ, Measurable g → (∀ ν, 0 ≤ g ν * ‖VT ν‖ ^ 2) →
      (∀ᵐ ν, g ν * ‖VT ν‖ ^ 2 ≤ 96 * ‖U ν‖ ^ 2 + 16 * ‖VN ν‖ ^ 2 +
        8 * (aSym ν ^ 2 * ‖VN ν‖ ^ 2)) → Integrable fun ν => g ν * ‖VT ν‖ ^ 2 := by
    intro g hg h0 hle
    refine hR.mono' (hg.aestronglyMeasurable.mul hm) ?_
    filter_upwards [hle] with ν hν
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ν)]; exact hν
  have i0 := mk _ hw hnn (hpt.mono fun ν h => by linarith [hnn1 ν, hnn2 ν])
  have i1 := mk (fun ν => sobWt F (-1) ν * aSym ν ^ 2) (hw.mul (measurable_aSym.pow_const 2))
    hnn1 (hpt.mono fun ν h => by linarith [hnn ν, hnn2 ν])
  have i2 := mk (fun ν => sobWt F (-1) ν * aSym ν ^ 4) (hw.mul (measurable_aSym.pow_const 4))
    hnn2 (hpt.mono fun ν h => by linarith [hnn ν, hnn1 ν])
  have hL : Integrable fun ν => sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2 :=
    (i0.add i1).add i2
  refine ⟨⟨i0, i1, i2⟩, ?_⟩
  have i01 : Integrable fun ν => sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 := i0.add i1
  have r01 : Integrable fun ν => 96 * ‖U ν‖ ^ 2 + 16 * ‖VN ν‖ ^ 2 :=
    (hU.const_mul 96).add (hN.const_mul 16)
  have hmono := integral_mono_ae hL hR hpt
  rw [integral_add i01 i2, integral_add i0 i1, integral_add r01 (hN1.const_mul 8),
    integral_add (hU.const_mul _) (hN.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  exact hmono

/-! ## 3. W6c-2: the coisotropic bound for `u_TT` in `H⁻²` with `D₀`, `D₀²` -/

/-- Real-variable core of W6c-2. -/
lemma core_ineq2 {F A E K s t n : ℝ} (hF : 1 ≤ F) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : 0 ≤ n) {w : ℝ}
    (h : w ≤ 3 * s + 3 * E * t + 6 * K ^ 2 * n + 6 * K ^ 2 * t) :
    ((F ^ 2 + A + E) ^ 2)⁻¹ * w + ((F ^ 2 + A + E) ^ 2)⁻¹ * A * w +
        ((F ^ 2 + A + E) ^ 2)⁻¹ * A ^ 2 * w ≤
      9 * s + (3 + 6 * K ^ 2) * ((F ^ 2 + A + E)⁻¹ * t + (F ^ 2 + A + E)⁻¹ * A * t +
        (F ^ 2 + A + E)⁻¹ * A ^ 2 * t) + 18 * K ^ 2 * n := by
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have hz1 : 1 ≤ F ^ 2 + A + E := by linarith
  have hAz : A ≤ F ^ 2 + A + E := by linarith
  have hEz : E ≤ F ^ 2 + A + E := by linarith
  generalize F ^ 2 + A + E = z at hz1 hAz hEz ⊢
  have hz : 0 < z := by linarith
  have hPz : 1 + A + A ^ 2 ≤ 3 * z ^ 2 := by
    nlinarith [mul_le_mul hAz hAz hA (by linarith)]
  have hP : 0 ≤ 1 + A + A ^ 2 := by positivity
  have eL : (z ^ 2)⁻¹ * w + (z ^ 2)⁻¹ * A * w + (z ^ 2)⁻¹ * A ^ 2 * w =
      (1 + A + A ^ 2) * w / z ^ 2 := by ring
  have eR : z⁻¹ * t + z⁻¹ * A * t + z⁻¹ * A ^ 2 * t = (1 + A + A ^ 2) * t / z := by ring
  have ez : (1 + A + A ^ 2) * t / z * z ^ 2 = (1 + A + A ^ 2) * t * z := by
    field_simp
  have e : (9 * s + (3 + 6 * K ^ 2) * ((1 + A + A ^ 2) * t / z) + 18 * K ^ 2 * n) * z ^ 2 =
      9 * s * z ^ 2 + (3 + 6 * K ^ 2) * ((1 + A + A ^ 2) * t * z) + 18 * K ^ 2 * n * z ^ 2 := by
    rw [add_mul, add_mul, mul_assoc (3 + 6 * K ^ 2), ez]
  rw [eL, eR, div_le_iff₀ (by positivity), e]
  have k1 := mul_le_mul_of_nonneg_left hPz (by positivity : (0 : ℝ) ≤ 3 * s)
  have k2 := mul_le_mul_of_nonneg_left hEz (by positivity : (0 : ℝ) ≤ 3 * (1 + A + A ^ 2) * t)
  have k3 := mul_le_mul_of_nonneg_left hPz (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 * n)
  have k4 := mul_le_mul_of_nonneg_left hz1
    (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 * ((1 + A + A ^ 2) * t))
  calc (1 + A + A ^ 2) * w ≤
        (1 + A + A ^ 2) * (3 * s + 3 * E * t + 6 * K ^ 2 * n + 6 * K ^ 2 * t) :=
        mul_le_mul_of_nonneg_left h hP
    _ ≤ _ := by linarith

/-- **W6c-2, pointwise.** If `‖û_TT − û^s − i·sym(η ⊗ V̂_T)‖ ≤ K(‖V̂_N‖ + ‖V̂_T‖)`, then
`Σ_k ζ⁻⁴ a^{2k} ‖û_TT‖² ≤ 9 ‖û^s‖² + (3 + 6K²) Σ_k ζ⁻² a^{2k} ‖V̂_T‖² + 18 K² ‖V̂_N‖²`. -/
theorem uTT_pointwise {F K : ℝ} (hF : 1 ≤ F) {ν : E3} {u us : V3} {VT : C2}
    {VN : ℂ} (hu : ‖u - us - Complex.I • symTT (etaVec ν) VT‖ ≤ K * (‖VN‖ + ‖VT‖)) :
    sobWt F (-2) ν * ‖u‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 2 * ‖u‖ ^ 2 +
        sobWt F (-2) ν * aSym ν ^ 4 * ‖u‖ ^ 2 ≤
      9 * ‖us‖ ^ 2 + (3 + 6 * K ^ 2) * (sobWt F (-1) ν * ‖VT‖ ^ 2 +
        sobWt F (-1) ν * aSym ν ^ 2 * ‖VT‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT‖ ^ 2) +
        18 * K ^ 2 * ‖VN‖ ^ 2 := by
  have hsym : ‖Complex.I • symTT (etaVec ν) VT‖ ≤ ‖etaVec ν‖ * ‖VT‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact norm_symTT_le _ _
  have htri : ‖u‖ ≤ ‖us‖ + ‖etaVec ν‖ * ‖VT‖ + K * (‖VN‖ + ‖VT‖) := by
    have e : u = us + Complex.I • symTT (etaVec ν) VT +
        (u - us - Complex.I • symTT (etaVec ν) VT) := by abel
    calc ‖u‖ = ‖us + Complex.I • symTT (etaVec ν) VT +
          (u - us - Complex.I • symTT (etaVec ν) VT)‖ := by rw [← e]
      _ ≤ ‖us‖ + ‖Complex.I • symTT (etaVec ν) VT‖ +
          ‖u - us - Complex.I • symTT (etaVec ν) VT‖ := norm_add₃_le
      _ ≤ _ := by linarith
  have hw : ‖u‖ ^ 2 ≤ 3 * ‖us‖ ^ 2 + 3 * ‖etaVec ν‖ ^ 2 * ‖VT‖ ^ 2 + 6 * K ^ 2 * ‖VN‖ ^ 2 +
      6 * K ^ 2 * ‖VT‖ ^ 2 := by
    have h0 : 0 ≤ ‖u‖ := norm_nonneg _
    have hp := pow_le_pow_left₀ h0 htri 2
    nlinarith [sq_nonneg (‖us‖ - ‖etaVec ν‖ * ‖VT‖), sq_nonneg (‖us‖ - K * (‖VN‖ + ‖VT‖)),
      sq_nonneg (‖etaVec ν‖ * ‖VT‖ - K * (‖VN‖ + ‖VT‖)), sq_nonneg (‖VN‖ - ‖VT‖),
      sq_nonneg K]
  have hs2 : sobWt F (-2) ν = ((F ^ 2 + aSym ν ^ 2 + ‖etaVec ν‖ ^ 2) ^ 2)⁻¹ := by
    rw [sobWt, zpow_neg, zetaSq_eq, xiSq_eq]; norm_cast
  have hs1 : sobWt F (-1) ν = (F ^ 2 + aSym ν ^ 2 + ‖etaVec ν‖ ^ 2)⁻¹ := by
    rw [sobWt, zpow_neg_one, zetaSq_eq, xiSq_eq]
  rw [hs2, hs1]
  have := core_ineq2 (E := ‖etaVec ν‖ ^ 2) (s := ‖us‖ ^ 2) (t := ‖VT‖ ^ 2) (n := ‖VN‖ ^ 2) hF
    (sq_nonneg (aSym ν)) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hw
  have e : (aSym ν ^ 2) ^ 2 = aSym ν ^ 4 := by ring
  rw [e] at this
  exact this

/-- **W6c-2** (`eq:u-coiso-0`, tangential-tangential part, in terms of W6c-1's left side):
`Σ_{k ≤ 2} ‖D₀^k u_TT‖²₋₂ ≤ 9‖u^s‖²₀ + (3 + 6K²) Σ_{k ≤ 2} ‖D₀^k V_T‖²₋₁ + 18K²‖V_N‖²₀`. -/
theorem uTT_bound_of_vT {F K : ℝ} (hF : 1 ≤ F) {u us : E3 → V3} {VT : E3 → C2}
    {VN : E3 → ℂ} (hum : AEStronglyMeasurable u) (hs : Integrable fun ν => ‖us ν‖ ^ 2)
    (hN : Integrable fun ν => ‖VN ν‖ ^ 2)
    (hT : Integrable fun ν => sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2)
    (hu : ∀ᵐ ν, ‖u ν - us ν - Complex.I • symTT (etaVec ν) (VT ν)‖ ≤
      K * (‖VN ν‖ + ‖VT ν‖)) :
    (Integrable fun ν => sobWt F (-2) ν * ‖u ν‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 +
        sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2) ∧
    (∫ ν, sobWt F (-2) ν * ‖u ν‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 +
        sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2) ≤
      9 * (∫ ν, ‖us ν‖ ^ 2) + (3 + 6 * K ^ 2) * (∫ ν, sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
        sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2) +
        18 * K ^ 2 * (∫ ν, ‖VN ν‖ ^ 2) := by
  have hF0 : 0 < F := by linarith
  have hw := measurable_sobWt hF0 (-2)
  have hw0 : ∀ ν, 0 ≤ sobWt F (-2) ν := fun ν => (NormalGaugeSpaces3D.sobWt_pos hF0 _ ν).le
  have hR : Integrable fun ν => 9 * ‖us ν‖ ^ 2 + (3 + 6 * K ^ 2) * (sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2) +
      18 * K ^ 2 * ‖VN ν‖ ^ 2 :=
    ((hs.const_mul 9).add (hT.const_mul _)).add (hN.const_mul _)
  have hpt := hu.mono fun ν h => uTT_pointwise hF h
  have hm : AEStronglyMeasurable fun ν => sobWt F (-2) ν * ‖u ν‖ ^ 2 +
      sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2 := by
    have h2 := hum.norm.pow 2
    exact ((hw.aestronglyMeasurable.mul h2).add
      ((hw.mul (measurable_aSym.pow_const 2)).aestronglyMeasurable.mul h2)).add
      ((hw.mul (measurable_aSym.pow_const 4)).aestronglyMeasurable.mul h2)
  have hL : Integrable fun ν => sobWt F (-2) ν * ‖u ν‖ ^ 2 +
      sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2 := by
    refine hR.mono' hm ?_
    filter_upwards [hpt] with ν hν
    have : 0 ≤ sobWt F (-2) ν * ‖u ν‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 +
        sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2 := by
      have := hw0 ν
      have h1 : 0 ≤ sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 :=
        mul_nonneg (mul_nonneg this (by positivity)) (sq_nonneg _)
      have h2 : 0 ≤ sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2 :=
        mul_nonneg (mul_nonneg this (by positivity)) (sq_nonneg _)
      linarith [mul_nonneg this (sq_nonneg ‖u ν‖)]
    rw [Real.norm_eq_abs, abs_of_nonneg this]; exact hν
  refine ⟨hL, ?_⟩
  have hmono := integral_mono_ae hL hR hpt
  have r01 : Integrable fun ν => 9 * ‖us ν‖ ^ 2 + (3 + 6 * K ^ 2) * (sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2) :=
    (hs.const_mul 9).add (hT.const_mul _)
  rw [integral_add r01 (hN.const_mul _), integral_add (hs.const_mul _) (hT.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **W6c-1 + W6c-2 combined**: `Σ_{k ≤ 2} ‖D₀^k u_TT‖²₋₂ ≤ 9‖u^s‖²₀ +
(3 + 6K²)(96‖U‖²₀ + 16‖V_N‖²₀ + 8‖D₀V_N‖²₀) + 18K²‖V_N‖²₀`. -/
theorem uTT_bound {F K : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4)
    {u us : E3 → V3} {U VT : E3 → C2} {VN : E3 → ℂ} (hum : AEStronglyMeasurable u)
    (hVT : AEStronglyMeasurable VT) (hs : Integrable fun ν => ‖us ν‖ ^ 2)
    (hU : Integrable fun ν => ‖U ν‖ ^ 2) (hN : Integrable fun ν => ‖VN ν‖ ^ 2)
    (hN1 : Integrable fun ν => aSym ν ^ 2 * ‖VN ν‖ ^ 2)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) • VT ν = -U ν - ((1 / 2 : ℂ) * VN ν) • etaVec ν)
    (hu : ∀ᵐ ν, ‖u ν - us ν - Complex.I • symTT (etaVec ν) (VT ν)‖ ≤
      K * (‖VN ν‖ + ‖VT ν‖)) :
    (∫ ν, sobWt F (-2) ν * ‖u ν‖ ^ 2 + sobWt F (-2) ν * aSym ν ^ 2 * ‖u ν‖ ^ 2 +
        sobWt F (-2) ν * aSym ν ^ 4 * ‖u ν‖ ^ 2) ≤
      9 * (∫ ν, ‖us ν‖ ^ 2) + (3 + 6 * K ^ 2) * (96 * (∫ ν, ‖U ν‖ ^ 2) +
        16 * (∫ ν, ‖VN ν‖ ^ 2) + 8 * (∫ ν, aSym ν ^ 2 * ‖VN ν‖ ^ 2)) +
        18 * K ^ 2 * (∫ ν, ‖VN ν‖ ^ 2) := by
  obtain ⟨⟨i0, i1, i2⟩, h1⟩ := vT_bound hF hβ hVT hU hN hN1 heq
  have i01 : Integrable fun ν => sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 := i0.add i1
  have hT : Integrable fun ν => sobWt F (-1) ν * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2 :=
    i01.add i2
  obtain ⟨-, h2⟩ := uTT_bound_of_vT hF hum hs hN hT hu
  have hsplit : (∫ ν, sobWt F (-1) ν * ‖VT ν‖ ^ 2 + sobWt F (-1) ν * aSym ν ^ 2 * ‖VT ν‖ ^ 2 +
      sobWt F (-1) ν * aSym ν ^ 4 * ‖VT ν‖ ^ 2) ≤
      96 * (∫ ν, ‖U ν‖ ^ 2) + 16 * (∫ ν, ‖VN ν‖ ^ 2) + 8 * (∫ ν, aSym ν ^ 2 * ‖VN ν‖ ^ 2) := by
    rw [integral_add i01 i2, integral_add i0 i1]
    exact h1
  have hc : 0 ≤ 3 + 6 * K ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsplit hc]

/-! ## 4. Controls -/

/-- **Control `F = 0`.** Without `F`, the `ν₀ = 0` modes are not controlled: at `ν = (0, 1, 0)`
the frozen equation `½ ξ_0 V̂_T = −Û − ½ V̂_N η` reads `0 = 0` for `Û = 0`, `V̂_N = 0`, and no
constant bounds `‖V̂_T‖²₋₁` by the data. -/
theorem vT_fails_F_zero : ¬ ∃ C : ℝ, ∀ (ν : E3) (U VT : C2) (VN : ℂ),
    ((1 / 2 : ℂ) * symXiF 0 ν + 0) • VT = -U - ((1 / 2 : ℂ) * VN) • etaVec ν →
    sobWt 0 (-1) ν * ‖VT‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ‖VN‖ ^ 2 + aSym ν ^ 2 * ‖VN‖ ^ 2) := by
  rintro ⟨C, hC⟩
  set ν : E3 := !₂[0, 1, 0]
  have h0 : symXiF 0 ν = 0 := by simp [symXiF, ν]
  have h := hC ν 0 (!₂[1, 0]) 0 (by simp [h0])
  have hz : 0 < zetaSq 0 ν := by
    simp only [zetaSq, ν]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Fin.isValue,
      Matrix.cons_val_zero, mul_zero, add_zero, Matrix.cons_val_one, mul_one, zero_add,
      Matrix.cons_val]
    positivity
  have hv : ‖(!₂[1, 0] : C2)‖ ^ 2 = 1 := by rw [norm_sq_C2]; simp
  rw [hv] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero, mul_one] at h
  have : 0 < sobWt 0 (-1) ν := by rw [sobWt, zpow_neg_one]; exact inv_pos.2 hz
  linarith

/-- **Control "drop `‖D₀V_N‖`".** With only `‖U‖₀`, `‖V_N‖₀` on the right, no constant works,
already at `F = 1`, `β = 0`: take `Û = 0`, `V̂_N = 1`, `a = m`, `|η| = m²`; the `D₀²` term is
`≥ m²/6 > m`. -/
theorem not_vT_bound_without_D0VN : ¬ ∃ C : ℝ, ∀ (ν : E3) (U VT : C2) (VN : ℂ),
    ((1 / 2 : ℂ) * symXiF 1 ν + 0) • VT = -U - ((1 / 2 : ℂ) * VN) • etaVec ν →
    sobWt 1 (-1) ν * ‖VT‖ ^ 2 + sobWt 1 (-1) ν * aSym ν ^ 2 * ‖VT‖ ^ 2 +
      sobWt 1 (-1) ν * aSym ν ^ 4 * ‖VT‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ‖VN‖ ^ 2) := by
  rintro ⟨C, hC⟩
  set m : ℝ := |C| + 7 with hm
  have hm6 : 7 ≤ m := by have := abs_nonneg C; linarith
  have hπ : (2 * π) ≠ 0 := by positivity
  set ν : E3 := !₂[m / (2 * π), m ^ 2 / (2 * π), 0]
  have ha : aSym ν = m := by simp [aSym, ν]; field_simp
  have hη : ‖etaVec ν‖ ^ 2 = m ^ 4 := by
    rw [norm_sq_etaVec]; simp [ν]; field_simp
  have hxi : xiSq 1 ν = 1 + m ^ 2 := by rw [xiSq_eq, ha]; ring
  have hxi0 : symXiF 1 ν ≠ 0 := by
    intro h0
    have := norm_sq_symXiF 1 ν
    rw [h0, norm_zero, hxi] at this
    nlinarith
  set VT : C2 := (-(symXiF 1 ν)⁻¹) • etaVec ν
  have heq : ((1 / 2 : ℂ) * symXiF 1 ν + 0) • VT = -0 - ((1 / 2 : ℂ) * 1) • etaVec ν := by
    simp only [VT, add_zero, smul_smul, neg_zero, zero_sub, mul_one, ← neg_smul]
    congr 1
    field_simp
  have h := hC ν 0 VT 1 heq
  have hVT : ‖VT‖ ^ 2 = m ^ 4 / (1 + m ^ 2) := by
    simp only [VT, norm_smul, norm_neg, norm_inv, mul_pow, hη]
    rw [inv_pow, norm_sq_symXiF, hxi]
    ring
  have hs : sobWt 1 (-1) ν = (1 + m ^ 2 + m ^ 4)⁻¹ := by
    rw [sobWt, zpow_neg_one, zetaSq_eq, hxi, hη]
  rw [hVT, hs, ha] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_one,
    one_pow, zero_add, mul_one] at h
  -- the third term alone is `m⁸ / ((1 + m² + m⁴)(1 + m²)) ≥ m² / 6 ≥ m > C`
  have hpos1 : 0 < 1 + m ^ 2 := by positivity
  have hpos2 : 0 < 1 + m ^ 2 + m ^ 4 := by positivity
  have h3 : m < (1 + m ^ 2 + m ^ 4)⁻¹ * m ^ 4 * (m ^ 4 / (1 + m ^ 2)) := by
    rw [show (1 + m ^ 2 + m ^ 4)⁻¹ * m ^ 4 * (m ^ 4 / (1 + m ^ 2)) =
      m ^ 8 / ((1 + m ^ 2 + m ^ 4) * (1 + m ^ 2)) by field_simp]
    rw [lt_div_iff₀ (by positivity)]
    have hm1 : 1 ≤ m := by linarith
    have e1 : 1 + m ^ 2 + m ^ 4 ≤ 3 * m ^ 4 := by
      nlinarith [pow_le_pow_left₀ zero_le_one hm1 2, pow_le_pow_left₀ zero_le_one hm1 4,
        pow_le_pow_right₀ hm1 (by norm_num : 2 ≤ 4)]
    have e2 : 1 + m ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    have e3 : (1 + m ^ 2 + m ^ 4) * (1 + m ^ 2) ≤ 6 * m ^ 6 := by
      nlinarith [mul_le_mul e1 e2 hpos1.le (by positivity)]
    have e4 : m * (6 * m ^ 6) < m ^ 8 := by
      have := mul_pos (pow_pos (by linarith : (0 : ℝ) < m) 7) (by linarith : (0 : ℝ) < m - 6)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e3 (by linarith : (0 : ℝ) ≤ m)]
  have hn0 : 0 ≤ (1 + m ^ 2 + m ^ 4)⁻¹ * (m ^ 4 / (1 + m ^ 2)) := by positivity
  have hn1 : 0 ≤ (1 + m ^ 2 + m ^ 4)⁻¹ * m ^ 2 * (m ^ 4 / (1 + m ^ 2)) := by positivity
  have hC' : C ≤ |C| := le_abs_self C
  linarith

end MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D
