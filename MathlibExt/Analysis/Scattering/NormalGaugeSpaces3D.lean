/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DivL2Extension3D

/-!
# The mixed-order spaces `𝒳`, `𝒴` of the normal-gauge estimate (nonlinear rigidity W6a)

Stefanov–Uhlmann–Vasy (Ann. of Math. 194 (2021), eq. `cX-def`) prove the normal-gauge estimate
`‖u‖_𝒳 ≤ C ‖N_F u‖_𝒴` in the spaces
`𝒳 = {u₀ ∈ H⁰; u₁, x²D_x u₁ ∈ H⁻¹; u₂, x²D_x u₂, (x²D_x)² u₂ ∈ H⁻²}` and `𝒴 = H¹`.
This file builds these spaces on a frozen box of the tensor rigidity line, on the Fourier side.

Conventions are those of `#1714` (`FrozenHodgeGrad3D`): box `j`'s linearised chart is `ℝ³` with
Lebesgue measure, coordinate `0` is the frozen `x²∂_x` direction (the frozen operator there is
`∂₀ − F`), Mathlib's `𝓕`, `⟨ζ⟩² = zetaSq F ν = F² + |2πν|²`. New here:
`xiSq F ν = F² + (2πν₀)² = |ξ + iF|²` with `ξ = 2πν₀`, and
`rho F ν = xiSq F ν / zetaSq F ν ∈ (0, 1]`.

## Main definitions

* `wMeas w` = `w(ν) dν`, `WL2 V w` = `L²(w dν; V)`; `sobWt F s = ⟨ζ⟩^{2s}` (`s : ℤ`), so
  `WL2 ℂ (sobWt F s)` is the Fourier side of `H^s_F`. `hm1Meas_eq`: `#1729`'s `Hm1F F` is
  `WL2 V3 (sobWt F (-1))` on the nose.
* `XSp F = PiLp 2 (k : Fin 3 ↦ WL2 ℂ (rho^k))` (`n = 3`: `u₀, u₁, u₂` are scalars, the
  coefficients of the ORTHONORMAL tangential `Sym²` frame `e⊥⊗e⊥`, `(e⊥⊗e_η + e_η⊗e⊥)/√2`,
  `e_η⊗e_η`, so `|u₀|² + |u₁|² + |u₂|²` is the Frobenius norm; matches `#1689`'s `√2 y₁y₂` slot),
  `YSp F = WL2 S6 (zetaSq F)` (all six `Sym²` components, `#1714`'s `S6`).

## Main results

* `graph_one`, `graph_two`: for a compactly supported `C¹` (resp. `C²`) box function `u` and any
  bounded measurable weight `w ≥ 0`,
  `∫ w xiSq |û|² = F² ∫ w |û|² + ∫ w |(∂₀u)^|²` and
  `∫ w xiSq² |û|² = F⁴ ∫ w |û|² + 2F² ∫ w |(∂₀u)^|² + ∫ w |(∂₀²u)^|²`:
  the `rho^k` weights ARE the `F`-weighted `x²D_x` graph norms.
* `norm_sq_toX`: for box functions `u₀, u₁ ∈ C¹_c`, `u₂ ∈ C²_c`, the `𝒳` norm of `(û₀, û₁, û₂)` is
  `‖u₀‖₀² + (F²‖u₁‖₋₁² + ‖∂₀u₁‖₋₁²) + (F⁴‖u₂‖₋₂² + 2F²‖∂₀u₂‖₋₂² + ‖∂₀²u₂‖₋₂²)`, `‖·‖ₛ` the
  `H^s_F` norm (`sobSq`).
* `graph_one_equiv`, `graph_two_equiv`: equivalence with SUV's plain sums `Σ_{k ≤ m} ‖∂₀^k u‖ₛ²`
  with constants `min(1, F²)^m` and `max(1, F²)^m` (times `2` for `m = 2`), equal at `F = 1`.
* `fourier_transportOp`, `energy_identity_weighted`: `𝓕((D₀ + iF)u) = (ξ + iF) û` and
  `∫ w |(ξ + iF) f|² = ∫ w xiSq |f|²`: the box form of
  `‖(x²D_x + iF)v‖² = ‖x²D_x v‖² + F² ‖v‖²`.
* `integral_mul_sq_le` (pointwise symbol bound ⇒ weighted `L²` bound, the step W6d′/W6e′ use for
  their `2 × 2` bounds), `memLp_of_wt_le` / `norm_le_of_wt_le` (inclusions `WL2 w' ⊂ WL2 w`).

## Controls

* `not_rho_lower`: `ρ` has no positive lower bound, so no `C` gives `∫ |f|² ≤ C ∫ ρ |f|²`: the
  `𝒳` norm of `u₁` does not control its `H⁰` norm (the derivative loss is real).
* `xiSq_zero_F_zero`: at `F = 0` the normal weight vanishes at `ν = 0` (no `‖u‖` term).

## Scope

Constant-coefficient box model only. Multiplication by smooth box functions on the negative spaces
(Peetre + Schur) is NOT in this file (W6c or a follow-up). No mathematical novelty is claimed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D

open Real MeasureTheory FourierTransform
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 S6 V3 zetaSq zetaSq_pos sq_le_zetaSq
  continuous_zetaSq)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (IsBoxFn fourier_coordDeriv_box
  isBoxFn_coordDeriv fourier_add_fn fourier_const_mul_fn)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (coordDeriv)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2 (memLp_two_fourier)

/-! ## 1. Weights -/

/-- The normal weight `|ξ + iF|² = F² + (2πν₀)²`. -/
def xiSq (F : ℝ) (ν : E3) : ℝ := F ^ 2 + (2 * π * ν 0) ^ 2

lemma xiSq_pos {F : ℝ} (hF : 0 < F) (ν : E3) : 0 < xiSq F ν := by unfold xiSq; positivity

lemma xiSq_nonneg (F : ℝ) (ν : E3) : 0 ≤ xiSq F ν := by unfold xiSq; positivity

lemma xiSq_le_zetaSq (F : ℝ) (ν : E3) : xiSq F ν ≤ zetaSq F ν := by
  unfold xiSq zetaSq; nlinarith [sq_nonneg (2 * π * ν 1), sq_nonneg (2 * π * ν 2)]

lemma continuous_xiSq (F : ℝ) : Continuous (xiSq F) := by
  unfold xiSq; fun_prop

/-- `ρ = ⟨ξ⟩_F² / ⟨ζ⟩²`, the weight of one `x²D_x` derivative traded for one order of `H^s`. -/
def rho (F : ℝ) (ν : E3) : ℝ := xiSq F ν / zetaSq F ν

lemma rho_pos {F : ℝ} (hF : 0 < F) (ν : E3) : 0 < rho F ν :=
  div_pos (xiSq_pos hF ν) (zetaSq_pos hF ν)

lemma rho_le_one {F : ℝ} (hF : 0 < F) (ν : E3) : rho F ν ≤ 1 :=
  (div_le_one (zetaSq_pos hF ν)).2 (xiSq_le_zetaSq F ν)

lemma continuous_rho {F : ℝ} (hF : 0 < F) : Continuous (rho F) :=
  (continuous_xiSq F).div (continuous_zetaSq F) fun ν => (zetaSq_pos hF ν).ne'

/-- The Sobolev weight `⟨ζ⟩^{2s} = zetaSq^s`. -/
def sobWt (F : ℝ) (s : ℤ) (ν : E3) : ℝ := zetaSq F ν ^ s

lemma sobWt_pos {F : ℝ} (hF : 0 < F) (s : ℤ) (ν : E3) : 0 < sobWt F s ν :=
  zpow_pos (zetaSq_pos hF ν) s

/-- For `s ≤ 0`, `⟨ζ⟩^{2s} ≤ F^{2s}`. -/
lemma sobWt_le {F : ℝ} (hF : 0 < F) {s : ℤ} (hs : s ≤ 0) (ν : E3) :
    sobWt F s ν ≤ (F ^ 2) ^ s := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hs
  rw [sobWt, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (sq_le_zetaSq F ν) n)

lemma continuous_sobWt {F : ℝ} (hF : 0 < F) (s : ℤ) : Continuous (sobWt F s) :=
  (continuous_zetaSq F).zpow₀ s fun ν => Or.inl (zetaSq_pos hF ν).ne'

/-- The `𝒳` weight of the `k`-th component: `ρ^k`. -/
def xWt (F : ℝ) (k : Fin 3) (ν : E3) : ℝ := rho F ν ^ (k : ℕ)

lemma xWt_eq (F : ℝ) (k : Fin 3) (ν : E3) (hF : 0 < F) :
    xWt F k ν = sobWt F (-(k : ℕ) : ℤ) ν * xiSq F ν ^ (k : ℕ) := by
  have h := (zetaSq_pos hF ν).ne'
  simp only [xWt, rho, sobWt, div_pow, zpow_neg, zpow_natCast]
  field_simp

lemma xWt_nonneg {F : ℝ} (hF : 0 < F) (k : Fin 3) (ν : E3) : 0 ≤ xWt F k ν :=
  pow_nonneg (rho_pos hF ν).le _

lemma xWt_le_one {F : ℝ} (hF : 0 < F) (k : Fin 3) (ν : E3) : xWt F k ν ≤ 1 :=
  pow_le_one₀ (rho_pos hF ν).le (rho_le_one hF ν)

/-! ## 2. Weighted `L²` on the Fourier side -/

/-- The measure `w(ν) dν`. -/
abbrev wMeas (w : E3 → ℝ) : Measure E3 := volume.withDensity fun ν => ENNReal.ofReal (w ν)

/-- `L²(w dν; V)`. -/
abbrev WL2 (V : Type*) [NormedAddCommGroup V] (w : E3 → ℝ) := Lp (α := E3) V 2 (wMeas w)

lemma integral_wMeas {w : E3 → ℝ} (hw : Measurable w) (hw0 : ∀ ν, 0 ≤ w ν) (g : E3 → ℝ) :
    ∫ ν, g ν ∂wMeas w = ∫ ν, w ν * g ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext ν
  rw [ENNReal.toReal_ofReal (hw0 ν), smul_eq_mul]

lemma norm_sq_eq_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {w : E3 → ℝ} (f : WL2 V w) : ‖f‖ ^ 2 = ∫ ν, ‖f ν‖ ^ 2 ∂wMeas w := by
  have h := @norm_sq_eq_re_inner ℂ (WL2 V w) _ _ _ f
  rw [h, MeasureTheory.L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  rw [integral_ofReal, RCLike.ofReal_re]

/-- **The norm of `WL2`**: `‖f‖² = ∫ w ‖f‖²`. -/
theorem norm_sq_WL2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {w : E3 → ℝ} (hw : Measurable w) (hw0 : ∀ ν, 0 ≤ w ν) (f : WL2 V w) :
    ‖f‖ ^ 2 = ∫ ν, w ν * ‖f ν‖ ^ 2 := by
  rw [norm_sq_eq_integral, integral_wMeas hw hw0]

lemma wMeas_le_smul {w : E3 → ℝ} {C : ℝ} (hw : ∀ ν, w ν ≤ C) :
    wMeas w ≤ ENNReal.ofReal C • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun ν => ENNReal.ofReal_le_ofReal (hw ν))

/-- A bounded weight keeps `L²(dν)` functions in `WL2`. -/
lemma memLp_wMeas {V : Type*} [NormedAddCommGroup V] {w : E3 → ℝ} {C : ℝ} (hw : ∀ ν, w ν ≤ C)
    {f : E3 → V} (hf : MemLp f 2 volume) : MemLp f 2 (wMeas w) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (wMeas_le_smul hw)

/-- Inclusion of weighted spaces: `w ≤ C w'` gives `L²(w') ⊂ L²(w)`. -/
lemma memLp_of_wt_le {V : Type*} [NormedAddCommGroup V] {w w' : E3 → ℝ} {C : ℝ}
    (hle : ∀ ν, w ν ≤ C * w' ν) (hw' : ∀ ν, 0 ≤ w' ν) {f : E3 → V} (hf : MemLp f 2 (wMeas w')) :
    MemLp f 2 (wMeas w) := by
  refine hf.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
  rw [Measure.le_iff]
  intro s hs
  rw [smul_apply, withDensity_apply _ hs, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ν => ?_
  rw [← ENNReal.ofReal_mul' (hw' ν)]
  exact ENNReal.ofReal_le_ofReal (hle ν)

/-! ### Bridge to `#1729`'s `Hm1F` -/

open MathlibExt.Analysis.Scattering.DivL2Extension3D (hm1Meas Hm1F) in
/-- `#1729`'s `H⁻¹_F` measure is `wMeas (sobWt F (-1))`, so `Hm1F F = WL2 V3 (sobWt F (-1))`. -/
theorem hm1Meas_eq (F : ℝ) : hm1Meas F = wMeas (sobWt F (-1)) := by
  simp only [hm1Meas, wMeas, sobWt, zpow_neg_one]
  congr 1; funext ν
  unfold DivL2Extension3D.hm1Wt
  rw [one_div]

/-! ## 3. Graph norms of `x²D_x` on the Fourier side -/

/-- `‖g‖²` in a weighted Fourier space: `∫ w |ĝ|²`. -/
def wSq (w : E3 → ℝ) (g : E3 → ℂ) : ℝ := ∫ ν, w ν * ‖𝓕 g ν‖ ^ 2

/-- The `H^s_F` norm squared: `∫ ⟨ζ⟩^{2s} |ĝ|²`. -/
abbrev sobSq (F : ℝ) (s : ℤ) (g : E3 → ℂ) : ℝ := wSq (sobWt F s) g

/-- A box function in the sense of this file: `C¹` with compact support. -/
structure Box1 (u : E3 → ℂ) : Prop where
  smooth : ContDiff ℝ 1 u
  cpt : HasCompactSupport u

/-- `C²` with compact support. -/
structure Box2 (u : E3 → ℂ) : Prop where
  smooth : ContDiff ℝ 2 u
  cpt : HasCompactSupport u

lemma Box2.toBox1 {u : E3 → ℂ} (h : Box2 u) : Box1 u :=
  ⟨h.smooth.of_le (by norm_num), h.cpt⟩

lemma Box1.isBoxFn {u : E3 → ℂ} (h : Box1 u) : IsBoxFn u := ⟨h.smooth.continuous, h.cpt⟩

lemma Box1.memLp_fourier {u : E3 → ℂ} (h : Box1 u) : MemLp (𝓕 u) 2 volume :=
  memLp_two_fourier h.isBoxFn.integrable h.isBoxFn.memLp

lemma Box1.deriv {u : E3 → ℂ} (h : Box1 u) (k : Fin 3) : IsBoxFn (coordDeriv k u) :=
  isBoxFn_coordDeriv h.smooth h.cpt k

/-- `∂_k u` of a `C²` box function is a `C¹` box function. -/
lemma Box2.deriv {u : E3 → ℂ} (h : Box2 u) (k : Fin 3) : Box1 (coordDeriv k u) := by
  refine ⟨?_, (h.toBox1.deriv k).2⟩
  have : ContDiff ℝ 1 (fderiv ℝ u) := h.smooth.fderiv_right (m := 1) (by norm_num)
  exact this.clm_apply contDiff_const

lemma norm_fourier_coordDeriv {u : E3 → ℂ} (h : Box1 u) (k : Fin 3) (ν : E3) :
    ‖𝓕 (coordDeriv k u) ν‖ ^ 2 = (2 * π * ν k) ^ 2 * ‖𝓕 u ν‖ ^ 2 := by
  rw [fourier_coordDeriv_box h.smooth h.cpt k ν, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma integrable_wt_sq {w : E3 → ℝ} {M : ℝ} (hw : Measurable w) (hwM : ∀ ν, |w ν| ≤ M)
    {g : E3 → ℂ} (hg : MemLp g 2 volume) : Integrable fun ν => w ν * ‖g ν‖ ^ 2 :=
  (hg.integrable_norm_pow two_ne_zero).bdd_mul (c := M) hw.aestronglyMeasurable
    (.of_forall fun ν => by simpa [Real.norm_eq_abs] using hwM ν)

/-- **One `x²D_x` derivative.** For a bounded measurable weight `w`,
`∫ w (F² + ξ²) |û|² = F² ∫ w |û|² + ∫ w |(∂₀ u)^|²`. -/
theorem graph_one {w : E3 → ℝ} {M : ℝ} (hw : Measurable w) (hwM : ∀ ν, |w ν| ≤ M)
    (F : ℝ) {u : E3 → ℂ} (hu : Box1 u) :
    ∫ ν, w ν * xiSq F ν * ‖𝓕 u ν‖ ^ 2 = F ^ 2 * wSq w u + wSq w (coordDeriv 0 u) := by
  have h1 := integrable_wt_sq hw hwM hu.memLp_fourier
  have h2 := integrable_wt_sq hw hwM (memLp_two_fourier (hu.deriv 0).integrable (hu.deriv 0).memLp)
  unfold wSq
  rw [← integral_const_mul, ← integral_add (h1.const_mul _) h2]
  congr 1; ext ν
  rw [norm_fourier_coordDeriv hu 0 ν, xiSq]; ring

/-- **Two `x²D_x` derivatives.**
`∫ w (F² + ξ²)² |û|² = F⁴ ∫ w |û|² + 2F² ∫ w |(∂₀u)^|² + ∫ w |(∂₀²u)^|²`. -/
theorem graph_two {w : E3 → ℝ} {M : ℝ} (hw : Measurable w) (hwM : ∀ ν, |w ν| ≤ M)
    (F : ℝ) {u : E3 → ℂ} (hu : Box2 u) :
    ∫ ν, w ν * xiSq F ν ^ 2 * ‖𝓕 u ν‖ ^ 2 =
      F ^ 4 * wSq w u + 2 * F ^ 2 * wSq w (coordDeriv 0 u) +
        wSq w (coordDeriv 0 (coordDeriv 0 u)) := by
  have hu1 := hu.toBox1
  have hd := hu.deriv 0
  have h1 := integrable_wt_sq hw hwM hu1.memLp_fourier
  have h2 := integrable_wt_sq hw hwM hd.memLp_fourier
  have h3 := integrable_wt_sq hw hwM
    (memLp_two_fourier (hd.deriv 0).integrable (hd.deriv 0).memLp)
  have hpt : ∀ ν, w ν * xiSq F ν ^ 2 * ‖𝓕 u ν‖ ^ 2 =
      F ^ 4 * (w ν * ‖𝓕 u ν‖ ^ 2) + 2 * F ^ 2 * (w ν * ‖𝓕 (coordDeriv 0 u) ν‖ ^ 2) +
        w ν * ‖𝓕 (coordDeriv 0 (coordDeriv 0 u)) ν‖ ^ 2 := by
    intro ν
    rw [norm_fourier_coordDeriv hd 0 ν, norm_fourier_coordDeriv hu1 0 ν, xiSq]; ring
  unfold wSq
  simp_rw [hpt]
  rw [integral_add ?a1 ?a2, integral_add ?a3 ?a4, integral_const_mul, integral_const_mul]
  all_goals first
    | exact (h1.const_mul _).add (h2.const_mul _)
    | exact h3
    | exact h1.const_mul _
    | exact h2.const_mul _

/-! ### Equivalence with SUV's plain graph sums -/

/-- `min(1, F²)(a + b) ≤ F² a + b ≤ max(1, F²)(a + b)` for `a, b ≥ 0`. -/
theorem graph_one_equiv (F : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (F ^ 2) * (a + b) ≤ F ^ 2 * a + b ∧ F ^ 2 * a + b ≤ max 1 (F ^ 2) * (a + b) := by
  have h1 := min_le_left 1 (F ^ 2); have h2 := min_le_right 1 (F ^ 2)
  have h3 := le_max_left 1 (F ^ 2); have h4 := le_max_right 1 (F ^ 2)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h2 ha, mul_le_mul_of_nonneg_right h1 hb,
    mul_le_mul_of_nonneg_right h4 ha, mul_le_mul_of_nonneg_right h3 hb]

/-- `min(1, F²)² (a + b + c) ≤ F⁴ a + 2F² b + c ≤ 2 max(1, F²)² (a + b + c)`. -/
theorem graph_two_equiv (F : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min 1 (F ^ 2) ^ 2 * (a + b + c) ≤ F ^ 4 * a + 2 * F ^ 2 * b + c ∧
      F ^ 4 * a + 2 * F ^ 2 * b + c ≤ 2 * max 1 (F ^ 2) ^ 2 * (a + b + c) := by
  set m := min 1 (F ^ 2) with hm
  set M := max 1 (F ^ 2) with hM
  have hm0 : 0 ≤ m := le_min zero_le_one (sq_nonneg F)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmF : m ≤ F ^ 2 := min_le_right _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMF : F ^ 2 ≤ M := le_max_right _ _
  have hF4 : F ^ 4 = (F ^ 2) ^ 2 := by ring
  have e1 : m ^ 2 ≤ F ^ 4 := by rw [hF4]; exact pow_le_pow_left₀ hm0 hmF 2
  have e2 : m ^ 2 ≤ 2 * F ^ 2 := by nlinarith
  have e3 : m ^ 2 ≤ 1 := by nlinarith
  have f1 : F ^ 4 ≤ 2 * M ^ 2 := by rw [hF4]; nlinarith [sq_nonneg F]
  have f2 : 2 * F ^ 2 ≤ 2 * M ^ 2 := by nlinarith
  have f3 : 1 ≤ 2 * M ^ 2 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right e1 ha, mul_le_mul_of_nonneg_right e2 hb,
      mul_le_mul_of_nonneg_right e3 hc]
  · nlinarith [mul_le_mul_of_nonneg_right f1 ha, mul_le_mul_of_nonneg_right f2 hb,
      mul_le_mul_of_nonneg_right f3 hc]

/-! ## 4. The spaces `𝒳` and `𝒴` -/

/-- **`𝒳`** (SUV eq. `cX-def`, `n = 3`): `u_k ∈ L²(ρ^k dν)`, `k = 0, 1, 2`, `ℓ²`-summed. -/
abbrev XSp (F : ℝ) := PiLp 2 fun k : Fin 3 => WL2 ℂ (xWt F k)

/-- **`𝒴`** = `H¹_F` with values in `Sym²` (`#1714`'s `S6`). -/
abbrev YSp (F : ℝ) := WL2 S6 (zetaSq F)

lemma measurable_xWt {F : ℝ} (hF : 0 < F) (k : Fin 3) : Measurable (xWt F k) :=
  ((continuous_rho hF).pow _).measurable

/-- The `𝒳` norm: `‖u‖² = Σ_k ∫ ρ^k |u_k|²`. -/
theorem norm_sq_XSp {F : ℝ} (hF : 0 < F) (u : XSp F) :
    ‖u‖ ^ 2 = ∑ k : Fin 3, ∫ ν, xWt F k ν * ‖u k ν‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ =>
    norm_sq_WL2 (measurable_xWt hF k) (xWt_nonneg hF k) (u k)

/-- The `𝒴` norm: `‖f‖² = ∫ ⟨ζ⟩² ‖f‖²`. -/
theorem norm_sq_YSp {F : ℝ} (f : YSp F) : ‖f‖ ^ 2 = ∫ ν, zetaSq F ν * ‖f ν‖ ^ 2 :=
  norm_sq_WL2 (continuous_zetaSq F).measurable (fun ν => (sq_nonneg F).trans (sq_le_zetaSq F ν))
    f

/-- A triple of box functions (`u₀, u₁ ∈ C¹_c`, `u₂ ∈ C²_c`). -/
structure BoxTriple (u : Fin 3 → E3 → ℂ) : Prop where
  b0 : Box1 (u 0)
  b1 : Box1 (u 1)
  b2 : Box2 (u 2)

lemma BoxTriple.box1 {u : Fin 3 → E3 → ℂ} (h : BoxTriple u) (k : Fin 3) : Box1 (u k) := by
  fin_cases k
  exacts [h.b0, h.b1, h.b2.toBox1]

/-- The triple `(û₀, û₁, û₂)` as an element of `𝒳`. -/
lemma BoxTriple.memLp {F : ℝ} (hF : 0 < F) {u : Fin 3 → E3 → ℂ} (hu : BoxTriple u) (k : Fin 3) :
    MemLp (𝓕 (u k)) 2 (wMeas (xWt F k)) := by
  have h1 : MemLp (𝓕 (u k)) 2 volume := Box1.memLp_fourier (hu.box1 k)
  exact memLp_wMeas (C := 1) (xWt_le_one hF k) h1

def toX {F : ℝ} (hF : 0 < F) (u : Fin 3 → E3 → ℂ) (hu : BoxTriple u) : XSp F :=
  WithLp.toLp 2 fun k => (hu.memLp hF k).toLp (𝓕 (u k))

lemma toX_ae {F : ℝ} (hF : 0 < F) {u : Fin 3 → E3 → ℂ} (hu : BoxTriple u) (k : Fin 3) :
    ((toX hF u hu) k : E3 → ℂ) =ᵐ[wMeas (xWt F k)] 𝓕 (u k) :=
  MemLp.coeFn_toLp (hu.memLp hF k)

lemma sobWt_abs_le {F : ℝ} (hF : 0 < F) {s : ℤ} (hs : s ≤ 0) (ν : E3) :
    |sobWt F s ν| ≤ (F ^ 2) ^ s := by
  rw [abs_of_pos (sobWt_pos hF s ν)]; exact sobWt_le hF hs ν

/-- **The `𝒳` norm of a box triple is SUV's `x²D_x` graph norm** (`F`-weighted):
`‖u‖_𝒳² = ‖u₀‖₀² + (F²‖u₁‖₋₁² + ‖∂₀u₁‖₋₁²) + (F⁴‖u₂‖₋₂² + 2F²‖∂₀u₂‖₋₂² + ‖∂₀²u₂‖₋₂²)`. -/
theorem norm_sq_toX {F : ℝ} (hF : 0 < F) (u : Fin 3 → E3 → ℂ) (hu : BoxTriple u) :
    ‖toX hF u hu‖ ^ 2 =
      sobSq F 0 (u 0) +
        (F ^ 2 * sobSq F (-1) (u 1) + sobSq F (-1) (coordDeriv 0 (u 1))) +
        (F ^ 4 * sobSq F (-2) (u 2) + 2 * F ^ 2 * sobSq F (-2) (coordDeriv 0 (u 2)) +
          sobSq F (-2) (coordDeriv 0 (coordDeriv 0 (u 2)))) := by
  rw [norm_sq_XSp hF, Fin.sum_univ_three]
  have hk : ∀ k : Fin 3, ∫ ν, xWt F k ν * ‖(toX hF u hu) k ν‖ ^ 2 =
      ∫ ν, xWt F k ν * ‖𝓕 (u k) ν‖ ^ 2 := by
    intro k
    have hac : ∀ᵐ ν ∂volume, ν ∈ {ν | ((toX hF u hu) k : E3 → ℂ) ν = 𝓕 (u k) ν} := by
      have := toX_ae hF hu k
      rw [Filter.EventuallyEq, ae_withDensity_iff (measurable_xWt hF k).ennreal_ofReal] at this
      filter_upwards [this] with ν hν
      by_cases h0 : xWt F k ν = 0
      · exact absurd h0 (pow_pos (rho_pos hF ν) _).ne'
      · exact hν (by simpa [ENNReal.ofReal_eq_zero, not_le] using
          lt_of_le_of_ne (xWt_nonneg hF k ν) (Ne.symm h0))
    exact integral_congr_ae (hac.mono fun ν h => by
      simp only [Set.mem_ofPred_eq] at h; simp only [h])
  rw [hk 0, hk 1, hk 2]
  have hw : ∀ s : ℤ, Measurable (sobWt F s) := fun s => (continuous_sobWt hF s).measurable
  have g1 := graph_one (hw (-1)) (sobWt_abs_le hF (by norm_num)) F hu.b1
  have g2 := graph_two (hw (-2)) (sobWt_abs_le hF (by norm_num)) F hu.b2
  have hpos := fun ν => (zetaSq_pos hF ν).ne'
  have e0 : ∫ ν, xWt F 0 ν * ‖𝓕 (u 0) ν‖ ^ 2 = sobSq F 0 (u 0) := by
    unfold sobSq wSq; simp [xWt, sobWt]
  have e1 : ∫ ν, xWt F 1 ν * ‖𝓕 (u 1) ν‖ ^ 2 =
      ∫ ν, sobWt F (-1) ν * xiSq F ν * ‖𝓕 (u 1) ν‖ ^ 2 := by
    congr 1; ext ν
    have := hpos ν
    simp only [xWt, rho, sobWt, Fin.val_one, pow_one, zpow_neg, zpow_one]
    field_simp
  have e2 : ∫ ν, xWt F 2 ν * ‖𝓕 (u 2) ν‖ ^ 2 =
      ∫ ν, sobWt F (-2) ν * xiSq F ν ^ 2 * ‖𝓕 (u 2) ν‖ ^ 2 := by
    congr 1; ext ν
    have := hpos ν
    simp only [xWt, rho, sobWt, Fin.val_two, zpow_neg, div_pow]
    norm_cast
    field_simp
  rw [e0, e1, e2, g1, g2]

/-! ## 5. The frozen energy identity -/

/-- The symbol `ξ + iF` of `x²D_x + iF`. -/
def symXiF (F : ℝ) (ν : E3) : ℂ := ((2 * π * ν 0 : ℝ) : ℂ) + (F : ℂ) * Complex.I

lemma norm_sq_symXiF (F : ℝ) (ν : E3) : ‖symXiF F ν‖ ^ 2 = xiSq F ν := by
  rw [symXiF, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, xiSq]
  simp; ring

/-- The box operator `(D₀ + iF) u = -i ∂₀u + iF u` (`D₀ = -i∂₀`, box form of `x²D_x + iF`). -/
def transportOp (F : ℝ) (u : E3 → ℂ) (x : E3) : ℂ :=
  -Complex.I * coordDeriv 0 u x + (F : ℂ) * Complex.I * u x

/-- `𝓕((D₀ + iF)u) = (ξ + iF) û`. -/
theorem fourier_transportOp (F : ℝ) {u : E3 → ℂ} (hu : Box1 u) (ν : E3) :
    𝓕 (transportOp F u) ν = symXiF F ν * 𝓕 u ν := by
  have hd := hu.deriv 0
  have hint1 : Integrable fun x => -Complex.I * coordDeriv 0 u x := hd.integrable.const_mul _
  have hint2 : Integrable fun x => (F : ℂ) * Complex.I * u x :=
    hu.isBoxFn.integrable.const_mul _
  have e : transportOp F u = (fun x => -Complex.I * coordDeriv 0 u x) +
      fun x => (F : ℂ) * Complex.I * u x := rfl
  rw [e]
  change 𝓕 (fun x => -Complex.I * coordDeriv 0 u x + (F : ℂ) * Complex.I * u x) ν = _
  rw [fourier_add_fn hint1 hint2, fourier_const_mul_fn, fourier_const_mul_fn]
  rw [fourier_coordDeriv_box hu.smooth hu.cpt 0 ν, symXiF]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Frozen energy identity, any weight**: `∫ w |(ξ + iF) f|² = ∫ w (F² + ξ²) |f|²`. -/
theorem energy_identity_weighted (w : E3 → ℝ) (F : ℝ) (f : E3 → ℂ) :
    ∫ ν, w ν * ‖symXiF F ν * f ν‖ ^ 2 = ∫ ν, w ν * xiSq F ν * ‖f ν‖ ^ 2 := by
  congr 1; ext ν
  rw [norm_mul, mul_pow, norm_sq_symXiF]; ring

/-- The box energy identity in `H^s`-type norms: for a `C¹` box function `u` and bounded `w`,
`‖(D₀ + iF)u‖²_w = F² ‖u‖²_w + ‖∂₀ u‖²_w`. -/
theorem energy_identity_box {w : E3 → ℝ} {M : ℝ} (hw : Measurable w) (hwM : ∀ ν, |w ν| ≤ M)
    (F : ℝ) {u : E3 → ℂ} (hu : Box1 u) :
    wSq w (transportOp F u) = F ^ 2 * wSq w u + wSq w (coordDeriv 0 u) := by
  rw [← graph_one hw hwM F hu, ← energy_identity_weighted]
  unfold wSq
  simp_rw [fourier_transportOp F hu]

/-! ## 6. Pointwise symbol bounds give weighted bounds -/

/-- **Multiplier bound.** If `w ‖a‖² ≤ M² w'` pointwise, then `∫ w ‖a f‖² ≤ M² ∫ w' ‖f‖²`. -/
theorem integral_mul_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {w w' : E3 → ℝ} {a : E3 → ℂ} {M : ℝ} (hle : ∀ ν, w ν * ‖a ν‖ ^ 2 ≤ M ^ 2 * w' ν)
    {f : E3 → V} (hi : Integrable fun ν => w ν * ‖a ν • f ν‖ ^ 2)
    (hi' : Integrable fun ν => w' ν * ‖f ν‖ ^ 2) :
    ∫ ν, w ν * ‖a ν • f ν‖ ^ 2 ≤ M ^ 2 * ∫ ν, w' ν * ‖f ν‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono hi (hi'.const_mul _) fun ν => ?_
  rw [norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle ν) (sq_nonneg _)

/-- Norm comparison for the inclusion `WL2 w' ⊂ WL2 w` (`w ≤ C w'`). -/
theorem integral_le_of_wt_le {V : Type*} [NormedAddCommGroup V] {w w' : E3 → ℝ} {C : ℝ}
    (hle : ∀ ν, w ν ≤ C * w' ν) {f : E3 → V} (hi : Integrable fun ν => w ν * ‖f ν‖ ^ 2)
    (hi' : Integrable fun ν => w' ν * ‖f ν‖ ^ 2) :
    ∫ ν, w ν * ‖f ν‖ ^ 2 ≤ C * ∫ ν, w' ν * ‖f ν‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono hi (hi'.const_mul _) fun ν => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle ν) (sq_nonneg _)

/-- `ρ^{k+1} ≤ ρ^k` and `⟨ζ⟩^{2s'} ≤ F^{2(s'-s)} ⟨ζ⟩^{2s}` for `s' ≤ s`: the `𝒳` weights nest. -/
lemma xWt_succ_le {F : ℝ} (hF : 0 < F) (k : ℕ) (ν : E3) :
    rho F ν ^ (k + 1) ≤ rho F ν ^ k :=
  pow_le_pow_of_le_one (rho_pos hF ν).le (rho_le_one hF ν) (Nat.le_succ k)

/-! ## 7. Controls -/

/-- **Control: at `F = 0` the normal weight vanishes** at `ν = 0`, so the graph norm loses
its `‖u‖` term (`graph_one` at `F = 0` is `‖∂₀u‖²` alone). -/
theorem xiSq_zero_F_zero : xiSq 0 0 = 0 := by simp [xiSq]

theorem not_xiSq_lower_F_zero : ¬ ∃ c > 0, ∀ ν, c ≤ xiSq 0 ν :=
  fun ⟨c, hc, h⟩ => by have := h 0; rw [xiSq_zero_F_zero] at this; linarith

/-- **Control: `ρ` has no positive lower bound** (along `ν = t e₁`, `ρ = F² / (F² + (2πt)²) → 0`),
so `∫ |f|² ≤ C ∫ ρ |f|²` fails and the `𝒳` norm of `u₁` does not control its `H⁰` norm. -/
theorem not_rho_lower {F : ℝ} (hF : 0 < F) : ¬ ∃ c > 0, ∀ ν, c ≤ rho F ν := by
  rintro ⟨c, hc, h⟩
  set t : ℝ := F / (π * √c) with ht
  set ν : E3 := EuclideanSpace.single 1 t
  have hν := h ν
  have h0 : ν 0 = 0 := by simp [ν]
  have h1 : ν 1 = t := by simp [ν]
  have h2 : ν 2 = 0 := by simp [ν]
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have htt : (2 * π * t) ^ 2 = 4 * F ^ 2 / c := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hq : (2 * π * (F / (π * √c))) = 2 * F / √c := by field_simp
    rw [ht, hq, div_pow, Real.sq_sqrt hc.le]; ring
  have hr : rho F ν = F ^ 2 / (F ^ 2 + 4 * F ^ 2 / c) := by
    simp only [rho, xiSq, zetaSq, h0, h1, h2]
    rw [htt]; ring_nf
  rw [hr, le_div_iff₀ (by positivity)] at hν
  have : c * (4 * F ^ 2 / c) = 4 * F ^ 2 := by field_simp
  nlinarith [sq_nonneg F, mul_pos hc (sq_pos_of_pos hF)]

end MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D
