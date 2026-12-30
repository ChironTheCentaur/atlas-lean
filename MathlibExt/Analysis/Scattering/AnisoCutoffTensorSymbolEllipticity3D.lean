/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
public import MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-!
# Anisotropic, compactly cut-off frozen 2-tensor symbol: augmented ellipticity (BR-10d)

The frozen ultraviolet (UV) normal operator on symmetric 2-tensors with the anisotropic,
compactly cut-off line family of #1535 (BR-9b-1),
`N f (z) = ∫_0^{2π} ∫ ∫ χ(s) e^{-λ κ(θ) t²} ⟨f(z + t D_A) D_A, D_A⟩ D_A ⊗ D_A dt ds dθ`,
`D_A = anisoDir A θ s = (A (cos θ, sin θ), s)`, has, after the Gaussian `t`-integral, the symbol
quadratic form

  `Q(ξ, H) = ∫_{(0,2π]} ∫_ℝ χ(s) √(π/(λκ(θ))) e^{-π² ⟨D_A, ξ⟩² / (λκ(θ))} ⟨H D_A, D_A⟩² ds dθ`

(`anisoTensorForm`). This file proves the augmented lower bound of #1558 (BR-10b) for it.

## Main results
* `AnisoAdm.integrable_anisoIntegrand`: the integrand is absolutely integrable, so `Q` is a
  genuine integral.
* `AnisoAdm.aniso_tensor_symbol_augmented_lower` (headline): for `κ` continuous with
  `0 < κ_min ≤ κ ≤ K`, `0 ≤ χ ≤ e^{-s²}` continuous with `χ = e^{-s²}` on `|s| ≤ 3`, and `A`
  INVERTIBLE, for every `ξ ∈ ℝ³` and every symmetric `H`,
  `c / √(λ + π² ‖ξ‖²) · ‖H‖²_F ≤ Q(ξ, H) + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`,
  `c = anisoConst λ κ_min K A > 0` explicit (`anisoConst_pos`).
  The penalty weight `(1 + ‖ξ‖²)^{-3/2}` (written `(1 + ‖ξ‖²) * √(1 + ‖ξ‖²)`) is #1558's: the
  penalty is then the symbol of `d^s M δ^s` with `M` of order `-3`, an operator of order `-1`
  (Stefanov–Uhlmann–Vasy 2018, Prop. 3.3). The penalty is the EUCLIDEAN `δ^s` (`H ↦ H ξ`), not
  the `δ^s` of the frozen metric `g(z₀)`; the two differ by the frame `M` and a constant.
* `aniso_cutoff_tensor_symbol_augmented_lower`: the same for the `C_c^∞` cut-off `gaussCutoff`
  with `S = 3` (support `[-6, 6]`). The threshold `S = 3` does not depend on `K`, `κ_min`, `A`.

## Proof
1. `AnisoAdm.integrand_ge`: pointwise, `⟨M D, ξ⟩ = ⟨D, Mᵀ ξ⟩` and `⟨H M D, M D⟩ = ⟨Mᵀ H M D, D⟩`
   for `M = diag(A, 1)`, and `κ_min ≤ κ ≤ K`, give `Q ≥ √(κ_min/K) · Q_iso,3(λκ_min, Mᵀξ, MᵀHM)`,
   where `Q_iso,3` is #1558's form cut to slopes `|s| ≤ 3` (`formS`).
2. `formS_frame_lower`: #1558's box only sees slopes `s² ≤ 5`, so its frame lower bound holds for
   the cut form verbatim (`lintegral_region_le_S`).
3. `tanPart_le_conjM`, `frob_le_conjM`: `H ↦ MᵀHM` maps `ξ ⊙ ℝ³` onto `(Mᵀξ) ⊙ ℝ³`, so the
   tangential part of `H` for `ξ` is at most `4 F²` times that of `MᵀHM` for `Mᵀξ`, with
   `F = invConst A = 1 + ‖A‖²_F / det(A)² = 1 + ‖A⁻¹‖²_F` (`adj A` has the Frobenius norm of
   `A` in `2 × 2`; Cauchy–Schwarz on the tangential block).
4. The normal part of `H` for `ξ` is paid for by the penalty `‖H ξ‖²` in the ORIGINAL `ξ`, as in
   #1558, using `‖Mᵀξ‖ ≤ √(1 + ‖A‖²_F) ‖ξ‖` for the frequency floor.

`anisoConst` is continuous in `A` on `GL₂(ℝ)`, so it is bounded below by a positive constant
uniformly for `A` in any compact subset of `GL₂(ℝ)` (and `κ_min, K` fixed).

Invertibility of `A` cannot be dropped, unlike in the scalar #1535: for EVERY singular `A` there
is `u = (u₀, u₁, 0) ≠ 0` with `⟨u, D_A⟩ = 0` for all `(θ, s)`, so `H = u ⊗ u` has `Q(0, H) = 0`
and no augmented bound holds (`not_lower_of_singular_frame`; `A = 0`:
`not_lower_of_zero_frame`). So `det A ≠ 0` is exactly the condition.

## Credits
Frozen, fixed-`λ` model of the symbol ellipticity of the gauge-augmented normal operator in
Stefanov–Uhlmann–Vasy, *Local and global boundary rigidity and the geodesic X-ray transform in
the normal gauge*, Ann. of Math. 194 (2021), arXiv:1702.03638, and Stefanov–Uhlmann–Vasy,
*Inverting the local geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018),
arXiv:1410.5145; anisotropic front face and cut-off as in Uhlmann–Vasy, Invent. Math. 205 (2016),
arXiv:1210.2084, §3. Mathematics known; this is its formalization in the frozen model, with our
own elementary route and constants.

## Scope
Frozen (translation-invariant, flat, straight-line) model, fixed `λ > 0`; `κ`, `A` are constants of
the base point. Symbol level only: the operator (Plancherel) form on Schwartz tensor fields is
BR-10b-2, and the identification of `Q` with the symbol of the tensor operator is not done here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D

open MeasureTheory Real
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-! ## Part 1: the block matrix `M = diag(A, 1)` and its action -/

/-- `M x` for `M = diag(A, 1)`: `(A (x₀, x₁), x₂)`. -/
def liftVec (A : Matrix (Fin 2) (Fin 2) ℝ) (x : E3) : E3 :=
  !₂[A 0 0 * x 0 + A 0 1 * x 1, A 1 0 * x 0 + A 1 1 * x 1, x 2]

/-- `Mᵀ ξ = (Aᵀ (ξ₀, ξ₁), ξ₂)`. -/
def liftT (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : E3 :=
  !₂[etaX A ξ, etaY A ξ, ξ 2]

/-- `M⁻¹ x = (A⁻¹ (x₀, x₁), x₂)`, with `A⁻¹ = adj A / det A`. -/
def liftInv (A : Matrix (Fin 2) (Fin 2) ℝ) (x : E3) : E3 :=
  !₂[(A 1 1 * x 0 - A 0 1 * x 1) / A.det, (-(A 1 0) * x 0 + A 0 0 * x 1) / A.det, x 2]

/-- The conjugated matrix `Mᵀ H M`. -/
def conjM (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => bil H (liftVec A (EuclideanSpace.single i 1)) (liftVec A (EuclideanSpace.single j 1))

theorem anisoDir_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (θ s : ℝ) :
    anisoDir A θ s = liftVec A (lineDir θ s) := by
  ext i; fin_cases i <;> simp [anisoDir, liftVec, lineDir]

theorem inner_liftVec (A : Matrix (Fin 2) (Fin 2) ℝ) (x ξ : E3) :
    inner ℝ (liftVec A x) ξ = inner ℝ x (liftT A ξ) := by
  simp [liftVec, liftT, etaX, etaY, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem liftVec_liftInv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (x : E3) :
    liftVec A (liftInv A x) = x := by
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  ext i; fin_cases i
  · simp only [liftVec, liftInv]; simp; field_simp; rw [hdet]; ring
  · simp only [liftVec, liftInv]; simp; field_simp; rw [hdet]; ring
  · simp [liftVec, liftInv]

theorem liftVec_add (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : E3) :
    liftVec A (x + y) = liftVec A x + liftVec A y := by
  ext i; fin_cases i <;> simp [liftVec] <;> ring

theorem liftVec_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (x : E3) :
    liftVec A (c • x) = c • liftVec A x := by
  ext i; fin_cases i <;> simp [liftVec] <;> ring

/-- `⟨(Mᵀ H M) x, y⟩ = ⟨H (M x), M y⟩`. -/
theorem bil_conjM (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (x y : E3) :
    bil (conjM A H) x y = bil H (liftVec A x) (liftVec A y) := by
  simp only [bil, conjM, liftVec, Fin.sum_univ_three, PiLp.single_apply]
  simp; ring

theorem conjM_isSymm {A : Matrix (Fin 2) (Fin 2) ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) : (conjM A H).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, conjM]
  exact bil_symm hH _ _

/-! ## Part 2: norm bounds for `Mᵀ` and `M⁻¹` -/

/-- `‖Mᵀ ξ‖² ≤ (1 + ‖A‖²_F) ‖ξ‖²`. -/
theorem norm_liftT_sq_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    ‖liftT A ξ‖ ^ 2 ≤ (1 + frobSq A) * ‖ξ‖ ^ 2 := by
  have h := eta_sq_le A ξ
  have hA : 0 ≤ frobSq A := by unfold frobSq; positivity
  rw [norm_sq_E3, norm_sq_E3]
  simp only [liftT]
  simp
  nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]

/-- The constant `F(A) = 1 + ‖A‖²_F / det(A)²`, a bound for `‖M⁻¹‖²`. -/
def invConst (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 1 + frobSq A / A.det ^ 2

theorem one_le_invConst (A : Matrix (Fin 2) (Fin 2) ℝ) : 1 ≤ invConst A := by
  unfold invConst frobSq
  have : 0 ≤ (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) / A.det ^ 2 := by positivity
  linarith

/-- `‖M⁻¹ x‖² ≤ F(A) ‖x‖²`. -/
theorem norm_liftInv_sq_le {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (x : E3) :
    ‖liftInv A x‖ ^ 2 ≤ invConst A * ‖x‖ ^ 2 := by
  have hd : 0 < A.det ^ 2 := by positivity
  have key : (A 1 1 * x 0 - A 0 1 * x 1) ^ 2 + (-(A 1 0) * x 0 + A 0 0 * x 1) ^ 2 ≤
      frobSq A * (x 0 ^ 2 + x 1 ^ 2) := by
    unfold frobSq
    nlinarith [sq_nonneg (A 1 1 * x 1 + A 0 1 * x 0), sq_nonneg (A 1 0 * x 1 + A 0 0 * x 0),
      sq_nonneg (A 0 0 * x 0), sq_nonneg (A 1 1 * x 1), sq_nonneg (A 0 1 * x 0),
      sq_nonneg (A 1 0 * x 1), sq_nonneg (A 0 0 * x 1), sq_nonneg (A 1 1 * x 0),
      sq_nonneg (A 0 1 * x 1), sq_nonneg (A 1 0 * x 0)]
  rw [norm_sq_E3, norm_sq_E3]
  simp only [liftInv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, div_pow]
  unfold invConst
  have hF : 0 ≤ frobSq A / A.det ^ 2 := by unfold frobSq; positivity
  have h1 : (A 1 1 * x 0 - A 0 1 * x 1) ^ 2 / A.det ^ 2 + (-(A 1 0) * x 0 + A 0 0 * x 1) ^ 2 /
      A.det ^ 2 ≤ frobSq A / A.det ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    rw [← add_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right key hd.le
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-! ## Part 3: the isotropic form restricted to slopes `|s| ≤ 3` -/

/-- #1558's integrand, cut to slopes `|s| ≤ 3`. -/
def integrandS (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : ℝ :=
  if |q.2| ≤ 3 then tensorIntegrand lam ξ H q else 0

/-- The isotropic form with slopes cut to `|s| ≤ 3`. -/
def formS (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ q, integrandS lam ξ H q ∂angleMeasure

theorem integrandS_nonneg (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) :
    0 ≤ integrandS lam ξ H q := by
  unfold integrandS; split_ifs
  · exact tensorIntegrand_nonneg lam ξ H q
  · exact le_rfl

theorem measurableSet_slope : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ 3} :=
  measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const

theorem integrandS_eq_indicator (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    integrandS lam ξ H = {q : ℝ × ℝ | |q.2| ≤ 3}.indicator (tensorIntegrand lam ξ H) := by
  funext q; simp [integrandS, Set.indicator]

theorem measurable_integrandS (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (integrandS lam ξ H) := by
  rw [integrandS_eq_indicator]
  exact (continuous_tensorIntegrand lam ξ H).measurable.indicator measurableSet_slope

theorem integrable_integrandS {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : Integrable (integrandS lam ξ H) angleMeasure := by
  rw [integrandS_eq_indicator]
  exact (integrable_tensorIntegrand hlam ξ H).indicator measurableSet_slope

theorem formS_nonneg (lam : ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ formS lam ξ H :=
  integral_nonneg (integrandS_nonneg lam ξ H)

theorem ofReal_formS {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ENNReal.ofReal (formS lam ξ H) =
      ∫⁻ θ in Set.Ioc 0 (2 * π), ∫⁻ s, ENNReal.ofReal (integrandS lam ξ H (θ, s)) := by
  unfold formS
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_integrandS hlam ξ H)
    (Filter.Eventually.of_forall (integrandS_nonneg lam ξ H)), angleMeasure,
    lintegral_prod _ ((measurable_integrandS lam ξ H).ennreal_ofReal.aemeasurable)]

/-- #1558's `lintegral_region_le` for the cut form: the box region only sees slopes `s² ≤ 5`. -/
theorem lintegral_region_le_S {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (S : Set E3) (hS : MeasurableSet S)
    (hSr : ∀ u ∈ S, 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 6) :
    ∫⁻ u, S.indicator (boxWeight lam ξ H) u ≤
      ENNReal.ofReal (648 * Real.exp 6 / √(π / lam)) * ENNReal.ofReal (formS lam ξ H) := by
  set C : ℝ≥0∞ := ENNReal.ofReal (216 * Real.exp 6 / √(π / lam)) with hC
  set G : ℝ → ℝ≥0∞ := fun θ => ∫⁻ s, ENNReal.ofReal (integrandS lam ξ H (θ, s)) with hG
  have hmI : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (integrandS lam ξ H q) :=
    (measurable_integrandS lam ξ H).ennreal_ofReal
  have hGm : Measurable G := hmI.lintegral_prod_right'
  rw [lintegral_cyl _ ((measurable_boxWeight lam ξ H).indicator hS)]
  have hpt : ∀ p ∈ polarCoord.target, ∫⁻ s, ENNReal.ofReal (p.1 ^ 2) *
      S.indicator (boxWeight lam ξ H) (p.1 • lineDir p.2 s) ≤
        (Set.Ioc (0 : ℝ) 3).indicator (fun _ => C) p.1 * G p.2 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [hG]
    rw [← lintegral_const_mul _ (show Measurable fun s =>
      ENNReal.ofReal (integrandS lam ξ H (p.2, s)) from hmI.comp measurable_prodMk_left)]
    refine lintegral_mono fun s => ?_
    by_cases hu : p.1 • lineDir p.2 s ∈ S
    · obtain ⟨h1, h6⟩ := hSr _ hu
      have hb := boxWeight_le hlam ξ H hr h1 h6
      have hr2 : (p.1 • lineDir p.2 s) 0 ^ 2 + (p.1 • lineDir p.2 s) 1 ^ 2 = p.1 ^ 2 := by
        simp [lineDir, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
      have hz : (p.1 • lineDir p.2 s) 2 = p.1 * s := by simp [lineDir]
      have hr3 : p.1 ≤ 3 := by nlinarith [sq_nonneg ((p.1 • lineDir p.2 s) 2)]
      have hs3 : |s| ≤ 3 := by
        rw [hr2] at h1 h6; rw [hz] at h6
        have hs5 : s ^ 2 ≤ 5 := by nlinarith [sq_nonneg (p.1 * s), sq_nonneg s]
        rw [abs_le]; constructor <;> nlinarith
      have heq : integrandS lam ξ H (p.2, s) = tensorIntegrand lam ξ H (p.2, s) := by
        simp [integrandS, hs3]
      rw [Set.indicator_of_mem hu,
        Set.indicator_of_mem (show p.1 ∈ Set.Ioc (0 : ℝ) 3 from ⟨hr, hr3⟩), heq]
      exact hb
    · rw [Set.indicator_of_notMem hu, mul_zero]; exact zero_le
  calc ∫⁻ p in polarCoord.target, ∫⁻ s, ENNReal.ofReal (p.1 ^ 2) *
        S.indicator (boxWeight lam ξ H) (p.1 • lineDir p.2 s)
      ≤ ∫⁻ p in polarCoord.target, (Set.Ioc (0 : ℝ) 3).indicator (fun _ => C) p.1 * G p.2 :=
        setLIntegral_mono' polarCoord.open_target.measurableSet hpt
    _ = (∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 3).indicator (fun _ => C) r) *
          ∫⁻ θ in Set.Ioo (-π) π, G θ := by
        have ht : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
        rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul
          ((measurable_const.indicator measurableSet_Ioc).aemeasurable) hGm.aemeasurable]
    _ ≤ (C * ENNReal.ofReal 3) * ∫⁻ θ in Set.Ioc 0 (2 * π), G θ := by
        refine mul_le_mul' ?_ ?_
        · rw [lintegral_indicator_const measurableSet_Ioc]
          gcongr
          refine (Measure.restrict_apply_le _ _).trans ?_
          simp
        · exact setLIntegral_Ioo_le_Ioc_of_periodic G hGm fun θ => by
            simp only [hG, integrandS, tensorIntegrand, lineDir_periodic]
    _ = ENNReal.ofReal (648 * Real.exp 6 / √(π / lam)) * ENNReal.ofReal (formS lam ξ H) := by
        rw [ofReal_formS hlam, hC, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- #1558's `tensorSymbolForm_frame_lower` for the cut form `formS`. -/
theorem formS_frame_lower {lam : ℝ} (hlam : 0 < lam) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) (b : OrthonormalBasis (Fin 3) ℝ E3) (hb0 : b 0 2 = 0) {ξ : E3}
    (hξ : ξ = ‖ξ‖ • b 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεξ : π ^ 2 * ‖ξ‖ ^ 2 * ε ^ 2 ≤ lam) :
    √(π / lam) * ε *
      ((bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2) +
        ε ^ 4 * (bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2)) /
      (64800 * Real.exp 7) ≤ formS lam ξ H := by
  set K := (bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2) +
    ε ^ 4 * (bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2) with hK
  have hS : MeasurableSet (b.repr ⁻¹' frameBox ε) :=
    (measurableSet_frameBox ε).preimage b.repr.continuous.measurable
  have hSr : ∀ u ∈ b.repr ⁻¹' frameBox ε,
      1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 6 := by
    intro u hu
    simp only [Set.mem_preimage, frameBox, Set.mem_ofPred_eq, Set.mem_Icc] at hu
    have hsymm : b.repr.symm (b.repr u) = u := LinearIsometryEquiv.symm_apply_apply _ _
    have h1 := horiz_ge hb0 (b.repr u)
    have h2 := repr_frame_sq b (b.repr u)
    rw [hsymm] at h1 h2
    simp only [Fin.sum_univ_three] at h2
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hu
    constructor
    · nlinarith
    · nlinarith
  have h1 := box_lower hlam hH b hξ hε0 hε1 hεξ
  have h2 := lintegral_region_le_S hlam ξ H _ hS hSr
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (formS_nonneg lam ξ H))] at h3
  have hsq : 0 < √(π / lam) := Real.sqrt_pos.2 (by positivity)
  have he : Real.exp 7 = Real.exp 1 * Real.exp 6 := by rw [← Real.exp_add]; norm_num
  rw [he, div_le_iff₀ (by positivity)]
  rw [← hK] at h3
  have hK0 : 0 ≤ K := by positivity
  calc √(π / lam) * ε * K = √(π / lam) * (100 * Real.exp 1) * (ε * K / (100 * Real.exp 1)) := by
        field_simp
    _ ≤ √(π / lam) * (100 * Real.exp 1) *
          (648 * Real.exp 6 / √(π / lam) * formS lam ξ H) := by
        gcongr; rw [div_mul_eq_mul_div] at h3; exact h3
    _ = formS lam ξ H * (64800 * (Real.exp 1 * Real.exp 6)) := by
        field_simp; ring

/-! ## Part 4: the anisotropic, cut-off 2-tensor symbol form -/

/-- Integrand of the anisotropic cut-off 2-tensor symbol form, after the `t`-integral of
`e^{-λκ(θ)t²}`: `χ(s) √(π/(λκ(θ))) e^{-π² ⟨D_A, ξ⟩² / (λκ(θ))} ⟨H D_A, D_A⟩²`,
`D_A = anisoDir A θ s = (A (cos θ, sin θ), s)`. -/
def anisoIntegrand (lam : ℝ) (κ χ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : ℝ :=
  χ q.2 * (√(π / (lam * κ q.1)) *
    Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (lam * κ q.1))) *
    bil H (anisoDir A q.1 q.2) (anisoDir A q.1 q.2) ^ 2

/-- **The quadratic form `⟨σ₂^{A,κ,χ}(ξ) H, H⟩`** of the anisotropic cut-off frozen 2-tensor
symbol. -/
def anisoTensorForm (lam : ℝ) (κ χ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ q, anisoIntegrand lam κ χ A ξ H q ∂angleMeasure

theorem bil_anisoDir (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (θ s : ℝ) :
    bil H (anisoDir A θ s) (anisoDir A θ s) =
      bil (conjM A H) (lineDir θ s) (lineDir θ s) := by
  rw [bil_conjM, anisoDir_eq]

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

theorem anisoIntegrand_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) : 0 ≤ anisoIntegrand lam κ χ A ξ H q := by
  unfold anisoIntegrand
  have := h.χ_nonneg q.2
  positivity

theorem continuous_anisoIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (anisoIntegrand lam κ χ A ξ H) := by
  have hL : Continuous fun q : ℝ × ℝ => lam * κ q.1 :=
    continuous_const.mul (h.κ_cont.comp continuous_fst)
  have hL0 : ∀ q : ℝ × ℝ, lam * κ q.1 ≠ 0 := fun q => (h.L_pos q.1).ne'
  have h1 : Continuous fun q : ℝ × ℝ => inner ℝ (anisoDir A q.1 q.2) ξ :=
    (continuous_anisoDir A).inner continuous_const
  have h2 : Continuous fun q : ℝ × ℝ => bil H (anisoDir A q.1 q.2) (anisoDir A q.1 q.2) :=
    (continuous_bil H).comp (continuous_anisoDir A)
  have h3 : Continuous fun q : ℝ × ℝ => √(π / (lam * κ q.1)) :=
    (continuous_const.div hL hL0).sqrt
  have h4 : Continuous fun q : ℝ × ℝ =>
      Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (lam * κ q.1)) :=
    ((continuous_const.mul (h1.pow 2)).div hL hL0).rexp
  have h5 : Continuous fun q : ℝ × ℝ => χ q.2 := h.χ_cont.comp continuous_snd
  unfold anisoIntegrand
  exact (h5.mul (h3.mul h4)).mul (h2.pow 2)

theorem integrable_anisoIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : Integrable (anisoIntegrand lam κ χ A ξ H) angleMeasure := by
  set B : ℝ := ∑ i, ∑ j, |conjM A H i j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlm : 0 < lam * κm := mul_pos h.lam_pos h.κm_pos
  have h1 : Integrable (fun _ : ℝ => (16 * √(π / (lam * κm)) * B ^ 2 : ℝ))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) := integrable_const _
  have h2 : Integrable fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (h1.mul_prod h2).mono' (continuous_anisoIntegrand h A ξ H).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (anisoIntegrand_nonneg h A ξ H q)]
  have hb := abs_bil_lineDir_le (conjM A H) q.1 q.2
  have hbsq : bil H (anisoDir A q.1 q.2) (anisoDir A q.1 q.2) ^ 2 ≤
      B ^ 2 * (1 + q.2 ^ 2) ^ 2 := by
    rw [bil_anisoDir, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hexp : Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (lam * κ q.1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (lam * κ q.1) :=
      div_nonneg (by positivity) (h.L_pos q.1).le
    rw [neg_mul, neg_div]; linarith
  have hsq : √(π / (lam * κ q.1)) ≤ √(π / (lam * κm)) := by
    gcongr
    · exact h.lam_pos.le
    · exact h.κ_lo q.1
  have hs := one_add_sq_sq_le q.2
  have hχ := h.χ_le q.2
  have hχ0 := h.χ_nonneg q.2
  unfold anisoIntegrand
  calc χ q.2 * (√(π / (lam * κ q.1)) *
        Real.exp (-π ^ 2 * inner ℝ (anisoDir A q.1 q.2) ξ ^ 2 / (lam * κ q.1))) *
        bil H (anisoDir A q.1 q.2) (anisoDir A q.1 q.2) ^ 2
      ≤ Real.exp (-q.2 ^ 2) * (√(π / (lam * κm)) * 1) * (B ^ 2 * (1 + q.2 ^ 2) ^ 2) := by
        gcongr
    _ = √(π / (lam * κm)) * B ^ 2 * ((1 + q.2 ^ 2) ^ 2 * Real.exp (-q.2 ^ 2)) := by ring
    _ ≤ √(π / (lam * κm)) * B ^ 2 * (16 * Real.exp (-(1 / 2) * q.2 ^ 2)) := by gcongr
    _ = 16 * √(π / (lam * κm)) * B ^ 2 * Real.exp (-(1 / 2) * q.2 ^ 2) := by ring

theorem anisoTensorForm_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ anisoTensorForm lam κ χ A ξ H :=
  integral_nonneg (anisoIntegrand_nonneg h A ξ H)

/-- **Pointwise reduction to the isotropic model.** If `χ = e^{-s²}` on `|s| ≤ 3`, the anisotropic
integrand dominates `√(κ_min/K)` times the cut isotropic integrand at `(λ κ_min, Mᵀ ξ, Mᵀ H M)`. -/
theorem integrand_ge (hχ3 : ∀ s, |s| ≤ 3 → χ s = Real.exp (-s ^ 2))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) (q : ℝ × ℝ) :
    √(κm / K) * integrandS (lam * κm) (liftT A ξ) (conjM A H) q ≤
      anisoIntegrand lam κ χ A ξ H q := by
  unfold integrandS
  split_ifs with hs
  · have hK : 0 < K := h.κm_pos.trans_le h.κm_le_K
    have hlm : 0 < lam * κm := mul_pos h.lam_pos h.κm_pos
    have hL := h.L_pos q.1
    unfold anisoIntegrand tensorIntegrand
    rw [hχ3 q.2 hs, bil_anisoDir, anisoDir_eq, inner_liftVec]
    set b := inner ℝ (lineDir q.1 q.2) (liftT A ξ)
    set B := bil (conjM A H) (lineDir q.1 q.2) (lineDir q.1 q.2)
    have hsq : √(κm / K) * √(π / (lam * κm)) ≤ √(π / (lam * κ q.1)) := by
      rw [← Real.sqrt_mul (div_nonneg h.κm_pos.le hK.le)]
      refine Real.sqrt_le_sqrt ?_
      calc κm / K * (π / (lam * κm)) = π / (lam * K) := by
            field_simp [h.κm_pos.ne', hK.ne', h.lam_pos.ne']
        _ ≤ π / (lam * κ q.1) :=
            div_le_div_of_nonneg_left Real.pi_pos.le hL
              (mul_le_mul_of_nonneg_left (h.κ_hi q.1) h.lam_pos.le)
    have hexp : Real.exp (-π ^ 2 * b ^ 2 / (lam * κm)) ≤
        Real.exp (-π ^ 2 * b ^ 2 / (lam * κ q.1)) := by
      rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hlm
        (mul_le_mul_of_nonneg_left (h.κ_lo q.1) h.lam_pos.le)
    calc √(κm / K) * (Real.exp (-q.2 ^ 2) * (√(π / (lam * κm)) *
          Real.exp (-π ^ 2 * b ^ 2 / (lam * κm))) * B ^ 2)
        = Real.exp (-q.2 ^ 2) * ((√(κm / K) * √(π / (lam * κm))) *
          Real.exp (-π ^ 2 * b ^ 2 / (lam * κm))) * B ^ 2 := by ring
      _ ≤ Real.exp (-q.2 ^ 2) * (√(π / (lam * κ q.1)) *
          Real.exp (-π ^ 2 * b ^ 2 / (lam * κ q.1))) * B ^ 2 := by gcongr
  · rw [mul_zero]; exact anisoIntegrand_nonneg h A ξ H q

/-- `√(κ_min/K) · formS(λκ_min, Mᵀξ, MᵀHM) ≤ ⟨σ₂^{A,κ,χ}(ξ) H, H⟩`. -/
theorem form_ge (hχ3 : ∀ s, |s| ≤ 3 → χ s = Real.exp (-s ^ 2))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    √(κm / K) * formS (lam * κm) (liftT A ξ) (conjM A H) ≤ anisoTensorForm lam κ χ A ξ H := by
  have hlm : 0 < lam * κm := mul_pos h.lam_pos h.κm_pos
  unfold formS anisoTensorForm
  rw [← integral_const_mul]
  exact integral_mono ((integrable_integrandS hlm _ _).const_mul _)
    (integrable_anisoIntegrand h A ξ H) (integrand_ge h hχ3 A ξ H)

end AnisoAdm

/-! ## Part 5: transferring the tangential part through `H ↦ Mᵀ H M` -/

theorem bil_single (H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    bil H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = H i j := by
  fin_cases i <;> fin_cases j <;> simp [bil, PiLp.single_apply]

theorem norm_single_sq (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ ^ 2 = 1 := by
  simp

/-- Cauchy–Schwarz: `⟨H x, y⟩² ≤ ‖H‖²_F ‖x‖² ‖y‖²`. -/
theorem bil_sq_le_frob (H : Matrix (Fin 3) (Fin 3) ℝ) (x y : E3) :
    bil H x y ^ 2 ≤ frob H * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => H p.1 p.2) (fun p => x p.1 * y p.2)
  have e1 : bil H x y = ∑ p : Fin 3 × Fin 3, H p.1 p.2 * (x p.1 * y p.2) := by
    rw [bil, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : frob H = ∑ p : Fin 3 × Fin 3, H p.1 p.2 ^ 2 := by
    rw [frob, ← Finset.univ_product_univ, Finset.sum_product]
  have e3 : ‖x‖ ^ 2 * ‖y‖ ^ 2 = ∑ p : Fin 3 × Fin 3, (x p.1 * y p.2) ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Fin.sum_univ_three, mul_pow]; ring
  rw [e1, e2, e3]; exact hcs

/-- `bil H (Σ wₐ bₐ) (Σ z꜀ b꜀) = Σₐ꜀ wₐ z꜀ ⟨H bₐ, b꜀⟩`. -/
theorem bil_frame2 (H : Matrix (Fin 3) (Fin 3) ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (w z : E3) :
    bil H (b.repr.symm w) (b.repr.symm z) = ∑ a, ∑ c, w a * z c * bil H (b a) (b c) := by
  rw [← b.sum_repr_symm w, ← b.sum_repr_symm z, bil_eq_lin, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, bil_eq_lin]
  simp; ring

/-- The tangential part `T_b(H) = h₀₀² + h₁₁² + 2 h₀₁²` of `‖H‖²_F` in a frame `b`. -/
def tanPart (H : Matrix (Fin 3) (Fin 3) ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) : ℝ :=
  bil H (b 0) (b 0) ^ 2 + bil H (b 1) (b 1) ^ 2 + 2 * bil H (b 0) (b 1) ^ 2

theorem norm_sq_eq_repr (b : OrthonormalBasis (Fin 3) ℝ E3) (x : E3) :
    ‖x‖ ^ 2 = (b.repr x) 0 ^ 2 + (b.repr x) 1 ^ 2 + (b.repr x) 2 ^ 2 := by
  have h := repr_frame_sq b (b.repr x)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  rw [norm_sq_E3, ← Fin.sum_univ_three (fun i => x i ^ 2), h, Fin.sum_univ_three]

/-- Cauchy–Schwarz on the tangential block: for `x, y` with no `b₂` component,
`⟨H x, y⟩² ≤ T_b(H) ‖x‖² ‖y‖²`. -/
theorem bil_sq_le_tanPart {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {x y : E3} (hx : b.repr x 2 = 0) (hy : b.repr y 2 = 0) :
    bil H x y ^ 2 ≤ tanPart H b * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hxe : x = b.repr.symm (b.repr x) := (LinearIsometryEquiv.symm_apply_apply _ _).symm
  have hye : y = b.repr.symm (b.repr y) := (LinearIsometryEquiv.symm_apply_apply _ _).symm
  set w := b.repr x; set z := b.repr y
  have hb := bil_frame2 H b w z
  rw [← hxe, ← hye] at hb
  simp only [Fin.sum_univ_three, hx, hy] at hb
  rw [bil_symm hH (b 1) (b 0)] at hb
  rw [norm_sq_eq_repr b x, norm_sq_eq_repr b y, hx, hy, hb]
  unfold tanPart
  set h00 := bil H (b 0) (b 0); set h11 := bil H (b 1) (b 1); set h01 := bil H (b 0) (b 1)
  set P := w 0 * z 0; set Q := w 1 * z 1; set R := (w 0 * z 1 + w 1 * z 0) / 2
  have hcs : (P * h00 + Q * h11 + 2 * R * h01) ^ 2 ≤ (P ^ 2 + Q ^ 2 + 2 * R ^ 2) *
      (h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) := by
    nlinarith [sq_nonneg (P * h11 - Q * h00), sq_nonneg (P * h01 - R * h00),
      sq_nonneg (Q * h01 - R * h11)]
  have hPQR : P ^ 2 + Q ^ 2 + 2 * R ^ 2 ≤ (w 0 ^ 2 + w 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by
    simp only [P, Q, R]; nlinarith [sq_nonneg (w 0 * z 1 - w 1 * z 0)]
  have hT : 0 ≤ h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2 := by positivity
  calc _ = (P * h00 + Q * h11 + 2 * R * h01) ^ 2 := by simp only [P, Q, R]; ring
    _ ≤ (P ^ 2 + Q ^ 2 + 2 * R ^ 2) * (h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) := hcs
    _ ≤ (w 0 ^ 2 + w 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) * (h00 ^ 2 + h11 ^ 2 + 2 * h01 ^ 2) := by gcongr
    _ = _ := by ring

/-- `⟨H u, v⟩ = ⟨(Mᵀ H M) M⁻¹u, M⁻¹v⟩`. -/
theorem bil_eq_conjM_liftInv {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (u v : E3) :
    bil H u v = bil (conjM A H) (liftInv A u) (liftInv A v) := by
  rw [bil_conjM, liftVec_liftInv hA, liftVec_liftInv hA]

/-- **Low-frequency transfer:** `‖H‖²_F ≤ 9 F(A)² ‖Mᵀ H M‖²_F`. -/
theorem frob_le_conjM {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (H : Matrix (Fin 3) (Fin 3) ℝ) : frob H ≤ 9 * invConst A ^ 2 * frob (conjM A H) := by
  have hF1 := one_le_invConst A
  have key : ∀ i j : Fin 3, H i j ^ 2 ≤ invConst A ^ 2 * frob (conjM A H) := by
    intro i j
    rw [← bil_single H i j, bil_eq_conjM_liftInv hA]
    refine (bil_sq_le_frob _ _ _).trans ?_
    have h1 := norm_liftInv_sq_le hA (EuclideanSpace.single i 1)
    have h2 := norm_liftInv_sq_le hA (EuclideanSpace.single j 1)
    rw [norm_single_sq, mul_one] at h1 h2
    have hf : 0 ≤ frob (conjM A H) := by unfold frob; positivity
    calc frob (conjM A H) * (‖liftInv A (EuclideanSpace.single i 1)‖ ^ 2 *
          ‖liftInv A (EuclideanSpace.single j 1)‖ ^ 2)
        ≤ frob (conjM A H) * (invConst A * invConst A) := by gcongr
      _ = _ := by ring
  unfold frob
  simp only [Fin.sum_univ_three]
  have := key 0 0; have := key 0 1; have := key 0 2; have := key 1 0; have := key 1 1
  have := key 1 2; have := key 2 0; have := key 2 1; have := key 2 2
  unfold frob at *
  simp only [Fin.sum_univ_three] at *
  linarith

/-- **High-frequency transfer of the tangential part.** With frames `b` for `ξ` and `b'` for
`ξ' = Mᵀ ξ ≠ 0`: `T_b(H) ≤ 4 F(A)² T_{b'}(Mᵀ H M)`. -/
theorem tanPart_le_conjM {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) (b b' : OrthonormalBasis (Fin 3) ℝ E3)
    {ξ : E3} (hξ : ξ = ‖ξ‖ • b 2) (hξ' : liftT A ξ = ‖liftT A ξ‖ • b' 2)
    (hξ'0 : liftT A ξ ≠ 0) :
    tanPart H b ≤ 4 * invConst A ^ 2 * tanPart (conjM A H) b' := by
  have hn : 0 < ‖liftT A ξ‖ := norm_pos_iff.2 hξ'0
  have hperp : ∀ a : Fin 3, a ≠ 2 → b'.repr (liftInv A (b a)) 2 = 0 := by
    intro a ha
    rw [b'.repr_apply_apply]
    have h1 : inner ℝ (liftInv A (b a)) (liftT A ξ) = 0 := by
      rw [← inner_liftVec, liftVec_liftInv hA, hξ, inner_smul_right,
        b.orthonormal.2 ha, mul_zero]
    rw [hξ', inner_smul_right] at h1
    rw [real_inner_comm]
    exact (mul_eq_zero.1 h1).resolve_left hn.ne'
  have hnorm : ∀ a : Fin 3, ‖liftInv A (b a)‖ ^ 2 ≤ invConst A := by
    intro a
    have := norm_liftInv_sq_le hA (b a)
    rwa [b.orthonormal.1 a, one_pow, mul_one] at this
  have hT' : 0 ≤ tanPart (conjM A H) b' := by unfold tanPart; positivity
  have key : ∀ a c : Fin 3, a ≠ 2 → c ≠ 2 →
      bil H (b a) (b c) ^ 2 ≤ invConst A ^ 2 * tanPart (conjM A H) b' := by
    intro a c ha hc
    rw [bil_eq_conjM_liftInv hA]
    refine (bil_sq_le_tanPart (conjM_isSymm hH) b' (hperp a ha) (hperp c hc)).trans ?_
    calc tanPart (conjM A H) b' * (‖liftInv A (b a)‖ ^ 2 * ‖liftInv A (b c)‖ ^ 2)
        ≤ tanPart (conjM A H) b' * (invConst A * invConst A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hnorm a) (hnorm c) (sq_nonneg _)
            (by linarith [one_le_invConst A])) hT'
      _ = _ := by ring
  have k00 := key 0 0 (by decide) (by decide)
  have k11 := key 1 1 (by decide) (by decide)
  have k01 := key 0 1 (by decide) (by decide)
  unfold tanPart at k00 k11 k01 ⊢
  linarith

/-! ## Part 6: the headline -/

/-- The constant of the anisotropic cut-off augmented bound, with `F = invConst A`,
`G = 1 + ‖A‖²_F`: `min (√π / (583200 e⁷ √K F²)) (min (√(κ_min/K) √π / (259200 e⁷ F² √G)) (m³/2))`,
`m = min 1 (√(λ κ_min) / (π √G))`. -/
def anisoConst (lam κm K : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  min (√π / (583200 * Real.exp 7 * √K * invConst A ^ 2))
    (min (√(κm / K) * √π / (259200 * Real.exp 7 * invConst A ^ 2 * √(1 + frobSq A)))
      (min 1 (√(lam * κm) / (π * √(1 + frobSq A))) ^ 3 / 2))

theorem frobSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobSq A := by
  unfold frobSq; positivity

theorem frob_nonneg (H : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frob H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tanPart_nonneg (H : Matrix (Fin 3) (Fin 3) ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    0 ≤ tanPart H b := by
  unfold tanPart; nlinarith [sq_nonneg (bil H (b 0) (b 0)), sq_nonneg (bil H (b 1) (b 1)),
    sq_nonneg (bil H (b 0) (b 1))]

theorem anisoConst_pos {lam κm K : ℝ} (hlam : 0 < lam) (hκm : 0 < κm) (hK : 0 < K)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 < anisoConst lam κm K A := by
  have hF : 0 < invConst A := one_pos.trans_le (one_le_invConst A)
  have hG : 0 < 1 + frobSq A := by linarith [frobSq_nonneg A]
  unfold anisoConst
  refine lt_min (by positivity)
    (lt_min (by positivity) (div_pos (pow_pos (lt_min one_pos ?_) 3) two_pos))
  positivity

theorem low_eq {K F l e : ℝ} (hK : 0 < K) (hF : 0 < F) (hl : 0 < l) (he : 0 < e) (f : ℝ) :
    √π / (583200 * e * √K * F ^ 2) / √l * (9 * F ^ 2 * f) = √π / (√l * √K) * f / (64800 * e) := by
  have : 0 < √K := Real.sqrt_pos.2 hK
  have : 0 < √l := Real.sqrt_pos.2 hl
  field_simp; ring

theorem high_eq {F sG X e : ℝ} (hF : 0 < F) (hG : 0 < sG) (hX : 0 < X) (he : 0 < e) (r t : ℝ) :
    r * √π / (259200 * e * F ^ 2 * sG) / (π * X) * (4 * F ^ 2 * t) =
      r * √π / (π * (sG * X)) * t / (64800 * e) := by
  have := Real.pi_pos
  field_simp; ring

theorem pen_eq {X Mv w : ℝ} (hw : 0 < w) : X ^ 2 / (2 * w) * (2 * Mv) = X ^ 2 * Mv / w := by
  field_simp

theorem window_sq {a Y : ℝ} (ha : 0 ≤ a) (hY : 0 < π * Y) :
    π ^ 2 * Y ^ 2 * (√a / (π * Y)) ^ 2 = a := by
  have hY0 : Y ≠ 0 := by rintro rfl; simp at hY
  rw [div_pow, Real.sq_sqrt ha]; field_simp

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

/-- Low-frequency half of `aniso_tensor_symbol_augmented_lower` (`π ‖Mᵀξ‖ ≤ √(λκ_min)`). -/
theorem lower_of_low (hχ3 : ∀ s, |s| ≤ 3 → χ s = Real.exp (-s ^ 2))
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) (ξ : E3)
    (hcase : π * ‖liftT A ξ‖ ≤ √(lam * κm)) :
    anisoConst lam κm K A / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm lam κ χ A ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have hlam := h.lam_pos
  have hκm := h.κm_pos
  have hK : 0 < K := hκm.trans_le h.κm_le_K
  have hlm : 0 < lam * κm := mul_pos hlam hκm
  set F := invConst A with hFdef
  have hF1 : 1 ≤ F := one_le_invConst A
  have hF0 : 0 < F := one_pos.trans_le hF1
  set G := 1 + frobSq A with hGdef
  have hG1 : 1 ≤ G := by linarith [frobSq_nonneg A]
  have hG0 : 0 < G := one_pos.trans_le hG1
  have hsG : 0 < √G := Real.sqrt_pos.2 hG0
  set c := anisoConst lam κm K A with hc
  obtain ⟨ξ', hξ'⟩ : ∃ v : E3, v = liftT A ξ := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M = conjM A H := ⟨_, rfl⟩
  rw [← hξ'] at hcase
  have hH's : H'.IsSymm := hH' ▸ conjM_isSymm hH
  obtain ⟨b, hb0, hξb⟩ := exists_frame ξ
  obtain ⟨b', hb'0, hξb'⟩ := exists_frame ξ'
  set X := ‖ξ‖ with hX
  set X' := ‖ξ'‖ with hX'
  have hX0 : 0 ≤ X := norm_nonneg _
  have hX'0 : 0 ≤ X' := norm_nonneg _
  have hXX : X' ≤ √G * X := by
    have h1 := norm_liftT_sq_le A ξ
    rw [← hξ', ← hGdef] at h1
    calc X' = √(X' ^ 2) := (Real.sqrt_sq hX'0).symm
      _ ≤ √(G * X ^ 2) := Real.sqrt_le_sqrt h1
      _ = √G * X := by rw [Real.sqrt_mul hG0.le, Real.sqrt_sq hX0]
  set Wx := √(lam + π ^ 2 * X ^ 2) with hWdef
  have hWpos : 0 < Wx := Real.sqrt_pos.2 (by positivity)
  have hslam : 0 < √lam := Real.sqrt_pos.2 hlam
  have hlamA : √lam ≤ Wx := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg X, Real.pi_pos])
  have hπX : π * X ≤ Wx := by
    rw [hWdef]; refine Real.le_sqrt_of_sq_le ?_; nlinarith [sq_nonneg X]
  have hQ := form_ge h hχ3 A ξ H
  rw [← hξ', ← hH'] at hQ
  set QA := anisoTensorForm lam κ χ A ξ H
  set r := √(κm / K) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos hκm hK)
  have hrs : r * √(π / (lam * κm)) = √π / (√lam * √K) := by
    rw [hr, ← Real.sqrt_mul (div_nonneg hκm.le hK.le), ← Real.sqrt_mul hlam.le,
      ← Real.sqrt_div' π (mul_pos hlam hK).le]
    congr 1; field_simp
  set T := tanPart H b with hT
  set N := bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2 with hN
  set Mv := bil H (b 0) (b 2) ^ 2 + bil H (b 1) (b 2) ^ 2 + bil H (b 2) (b 2) ^ 2 with hM
  have hfrob : frob H = T + N := frob_frame3 hH b
  have hmul : mulVecSq H ξ = X ^ 2 * Mv := by
    rw [mulVecSq_eq_frame H b ξ, Fin.sum_univ_three]
    conv_lhs => rw [hξb]
    simp only [bil_smul_right]
    rw [hM]; ring
  have hT0 : 0 ≤ T := by rw [hT]; exact tanPart_nonneg H b
  have hN0 : 0 ≤ N := by positivity
  have hNM : N ≤ 2 * Mv := by rw [hN, hM]; nlinarith [sq_nonneg (bil H (b 2) (b 2))]
  have hQA0 : 0 ≤ QA := anisoTensorForm_nonneg h A ξ H
  have hpen0 : 0 ≤ mulVecSq H ξ / ((1 + X ^ 2) * √(1 + X ^ 2)) := by rw [hmul]; positivity
  have he7 : 0 < Real.exp 7 := Real.exp_pos 7
  -- low frequency for `ξ'`: window `ε = 1`, whole `‖H'‖²_F`
  have hεξ : π ^ 2 * X' ^ 2 * 1 ^ 2 ≤ lam * κm := by
    have := mul_self_le_mul_self (by positivity) hcase
    rw [Real.mul_self_sqrt hlm.le] at this; nlinarith
  have hS := formS_frame_lower hlm hH's b' hb'0 hξb' one_pos le_rfl hεξ
  simp only [one_pow, one_mul, mul_one] at hS
  rw [← frob_frame3 hH's b'] at hS
  have hfr := frob_le_conjM hA H
  rw [← hH', ← hFdef] at hfr
  have hf' : 0 ≤ frob H' := frob_nonneg H'
  have hc1 : c ≤ √π / (583200 * Real.exp 7 * √K * F ^ 2) := min_le_left _ _
  have hsK : 0 < √K := Real.sqrt_pos.2 hK
  have hfH : 0 ≤ frob H := frob_nonneg H
  have hcpos : 0 ≤ c := (anisoConst_pos hlam hκm hK A).le
  have hc1n : 0 ≤ √π / (583200 * Real.exp 7 * √K * F ^ 2) := by positivity
  calc c / Wx * frob H ≤ √π / (583200 * Real.exp 7 * √K * F ^ 2) / √lam * frob H :=
        mul_le_mul_of_nonneg_right (div_le_div₀ hc1n hc1 hslam hlamA) hfH
    _ ≤ √π / (583200 * Real.exp 7 * √K * F ^ 2) / √lam * (9 * F ^ 2 * frob H') :=
        mul_le_mul_of_nonneg_left hfr (div_nonneg hc1n hslam.le)
    _ = r * (√(π / (lam * κm)) * frob H' / (64800 * Real.exp 7)) := by
        rw [← mul_div_assoc, ← mul_assoc r, hrs]
        exact low_eq hK hF0 hlam he7 _
    _ ≤ r * formS (lam * κm) ξ' H' := mul_le_mul_of_nonneg_left hS hr0.le
    _ ≤ QA := hQ
    _ ≤ _ := le_add_of_nonneg_right hpen0

/-- High-frequency half of `aniso_tensor_symbol_augmented_lower`. -/
theorem lower_of_high (hχ3 : ∀ s, |s| ≤ 3 → χ s = Real.exp (-s ^ 2))
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) (ξ : E3)
    (hcase : √(lam * κm) < π * ‖liftT A ξ‖) :
    anisoConst lam κm K A / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm lam κ χ A ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have hlam := h.lam_pos
  have hκm := h.κm_pos
  have hK : 0 < K := hκm.trans_le h.κm_le_K
  have hlm : 0 < lam * κm := mul_pos hlam hκm
  set F := invConst A with hFdef
  have hF1 : 1 ≤ F := one_le_invConst A
  have hF0 : 0 < F := one_pos.trans_le hF1
  set G := 1 + frobSq A with hGdef
  have hG1 : 1 ≤ G := by linarith [frobSq_nonneg A]
  have hG0 : 0 < G := one_pos.trans_le hG1
  have hsG : 0 < √G := Real.sqrt_pos.2 hG0
  set c := anisoConst lam κm K A with hc
  obtain ⟨ξ', hξ'⟩ : ∃ v : E3, v = liftT A ξ := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M = conjM A H := ⟨_, rfl⟩
  rw [← hξ'] at hcase
  have hH's : H'.IsSymm := hH' ▸ conjM_isSymm hH
  obtain ⟨b, hb0, hξb⟩ := exists_frame ξ
  obtain ⟨b', hb'0, hξb'⟩ := exists_frame ξ'
  set X := ‖ξ‖ with hX
  set X' := ‖ξ'‖ with hX'
  have hX0 : 0 ≤ X := norm_nonneg _
  have hX'0 : 0 ≤ X' := norm_nonneg _
  have hXX : X' ≤ √G * X := by
    have h1 := norm_liftT_sq_le A ξ
    rw [← hξ', ← hGdef] at h1
    calc X' = √(X' ^ 2) := (Real.sqrt_sq hX'0).symm
      _ ≤ √(G * X ^ 2) := Real.sqrt_le_sqrt h1
      _ = √G * X := by rw [Real.sqrt_mul hG0.le, Real.sqrt_sq hX0]
  set Wx := √(lam + π ^ 2 * X ^ 2) with hWdef
  have hWpos : 0 < Wx := Real.sqrt_pos.2 (by positivity)
  have hslam : 0 < √lam := Real.sqrt_pos.2 hlam
  have hlamA : √lam ≤ Wx := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg X, Real.pi_pos])
  have hπX : π * X ≤ Wx := by
    rw [hWdef]; refine Real.le_sqrt_of_sq_le ?_; nlinarith [sq_nonneg X]
  have hQ := form_ge h hχ3 A ξ H
  rw [← hξ', ← hH'] at hQ
  set QA := anisoTensorForm lam κ χ A ξ H
  set r := √(κm / K) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos hκm hK)
  have hrs : r * √(π / (lam * κm)) = √π / (√lam * √K) := by
    rw [hr, ← Real.sqrt_mul (div_nonneg hκm.le hK.le), ← Real.sqrt_mul hlam.le,
      ← Real.sqrt_div' π (mul_pos hlam hK).le]
    congr 1; field_simp
  set T := tanPart H b with hT
  set N := bil H (b 2) (b 2) ^ 2 + 2 * bil H (b 0) (b 2) ^ 2 + 2 * bil H (b 1) (b 2) ^ 2 with hN
  set Mv := bil H (b 0) (b 2) ^ 2 + bil H (b 1) (b 2) ^ 2 + bil H (b 2) (b 2) ^ 2 with hM
  have hfrob : frob H = T + N := frob_frame3 hH b
  have hmul : mulVecSq H ξ = X ^ 2 * Mv := by
    rw [mulVecSq_eq_frame H b ξ, Fin.sum_univ_three]
    conv_lhs => rw [hξb]
    simp only [bil_smul_right]
    rw [hM]; ring
  have hT0 : 0 ≤ T := by rw [hT]; exact tanPart_nonneg H b
  have hN0 : 0 ≤ N := by positivity
  have hNM : N ≤ 2 * Mv := by rw [hN, hM]; nlinarith [sq_nonneg (bil H (b 2) (b 2))]
  have hQA0 : 0 ≤ QA := anisoTensorForm_nonneg h A ξ H
  have hpen0 : 0 ≤ mulVecSq H ξ / ((1 + X ^ 2) * √(1 + X ^ 2)) := by rw [hmul]; positivity
  have he7 : 0 < Real.exp 7 := Real.exp_pos 7
  -- high frequency for `ξ'`: window `ε = √(λκ_min) / (π ‖ξ'‖)`, penalty for the normal part
  have hX'pos : 0 < X' := by
    by_contra hh; push Not at hh
    have : X' = 0 := le_antisymm hh hX'0
    rw [this, mul_zero] at hcase; exact absurd hcase (not_lt.2 (Real.sqrt_nonneg _))
  have hξ'0 : ξ' ≠ 0 := norm_pos_iff.1 hX'pos
  have hXpos : 0 < X := by
    by_contra hh; push Not at hh
    have : X = 0 := le_antisymm hh hX0
    rw [this, mul_zero] at hXX; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = √(lam * κm) / (π * X') := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; exact hcase.le
  have hεξ : π ^ 2 * X' ^ 2 * ε ^ 2 ≤ lam * κm := by
    have he : π ^ 2 * X' ^ 2 * ε ^ 2 = lam * κm := by
      rw [hε]; exact window_sq hlm.le (by positivity)
    exact he.le
  have hS := formS_frame_lower hlm hH's b' hb'0 hξb' hε0 hε1 hεξ
  have hT'0 : 0 ≤ tanPart H' b' := tanPart_nonneg H' b'
  have hS' : √(π / (lam * κm)) * ε * tanPart H' b' / (64800 * Real.exp 7) ≤
      formS (lam * κm) ξ' H' := by
    refine le_trans ?_ hS
    have hle : tanPart H' b' ≤ (bil H' (b' 0) (b' 0) ^ 2 + bil H' (b' 1) (b' 1) ^ 2 +
        2 * bil H' (b' 0) (b' 1) ^ 2) + ε ^ 4 * (bil H' (b' 2) (b' 2) ^ 2 +
        2 * bil H' (b' 0) (b' 2) ^ 2 + 2 * bil H' (b' 1) (b' 2) ^ 2) := by
      unfold tanPart
      have : 0 ≤ ε ^ 4 * (bil H' (b' 2) (b' 2) ^ 2 + 2 * bil H' (b' 0) (b' 2) ^ 2 +
        2 * bil H' (b' 1) (b' 2) ^ 2) := by positivity
      linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (by positivity)
  have htan := tanPart_le_conjM hA hH b b' hξb (by rw [← hξ']; exact hξb')
    (by rw [← hξ']; exact hξ'0)
  rw [← hH', ← hFdef, ← hT] at htan
  have hrε : r * √(π / (lam * κm)) * ε = r * √π / (π * X') := by
    have hsl : √(π / (lam * κm)) * √(lam * κm) = √π := by
      rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le hlm.le)]; congr 1; field_simp
    rw [hε, mul_assoc r, mul_div_assoc', hsl, mul_div_assoc]
  have hc2 : c ≤ r * √π / (259200 * Real.exp 7 * F ^ 2 * √G) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hTQ : c / Wx * T ≤ QA := by
    have hc2n : 0 ≤ r * √π / (259200 * Real.exp 7 * F ^ 2 * √G) := by positivity
    have hcpos : 0 ≤ c := (anisoConst_pos hlam hκm hK A).le
    calc c / Wx * T ≤ r * √π / (259200 * Real.exp 7 * F ^ 2 * √G) / (π * X) *
          (4 * F ^ 2 * tanPart H' b') :=
          mul_le_mul (div_le_div₀ hc2n hc2 (by positivity) hπX) htan hT0
            (div_nonneg hc2n (by positivity))
        _ = r * √π / (π * (√G * X)) * tanPart H' b' / (64800 * Real.exp 7) :=
          high_eq hF0 hsG hXpos he7 _ _
        _ ≤ r * √π / (π * X') * tanPart H' b' / (64800 * Real.exp 7) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hT'0) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hXX Real.pi_pos.le)
        _ = r * (√(π / (lam * κm)) * ε * tanPart H' b' / (64800 * Real.exp 7)) := by
          rw [← hrε]; ring
        _ ≤ r * formS (lam * κm) ξ' H' := mul_le_mul_of_nonneg_left hS' hr0.le
        _ ≤ QA := hQ
  set m := min 1 (√(lam * κm) / (π * √G)) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmX : m ≤ X := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc √(lam * κm) ≤ π * X' := hcase.le
      _ ≤ π * (√G * X) := mul_le_mul_of_nonneg_left hXX Real.pi_pos.le
      _ = X * (π * √G) := by ring
  have hc3 : c ≤ m ^ 3 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hkey := penalty_key hm0 hm1 hmX
  have hNpen : c / Wx * N ≤ mulVecSq H ξ / ((1 + X ^ 2) * √(1 + X ^ 2)) := by
    obtain ⟨P, hP⟩ : ∃ P, P = (1 + X ^ 2) * √(1 + X ^ 2) := ⟨_, rfl⟩
    rw [← hP] at hkey ⊢
    have hs1 : 0 < P := by rw [hP]; positivity
    rw [hmul]
    calc c / Wx * N ≤ m ^ 3 / 2 / (π * X) * N :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hc3 (by positivity) hπX) hN0
      _ ≤ X ^ 2 / (2 * P) * N := by
          refine mul_le_mul_of_nonneg_right ?_ hN0
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc m ^ 3 / 2 * (2 * P) = m ^ 3 * P := by ring
            _ ≤ π * X ^ 3 := hkey
            _ = X ^ 2 * (π * X) := by ring
      _ ≤ X ^ 2 / (2 * P) * (2 * Mv) :=
          mul_le_mul_of_nonneg_left hNM (by positivity)
      _ = X ^ 2 * Mv / P := pen_eq hs1
  rw [hfrob]
  calc c / Wx * (T + N) = c / Wx * T + c / Wx * N := by ring
    _ ≤ _ := add_le_add hTQ hNpen

/-- **BR-10d: augmented ellipticity of the anisotropic, compactly cut-off frozen 2-tensor
symbol.** For `κ` with `0 < κ_min ≤ κ ≤ K`, a slope cut-off `0 ≤ χ ≤ e^{-s²}` equal to `e^{-s²}`
on `|s| ≤ 3`, and an INVERTIBLE `2 × 2` frame `A`: for every `ξ ∈ ℝ³` and every symmetric `H`,
`c / √(λ + π² ‖ξ‖²) · ‖H‖²_F ≤ ⟨σ₂^{A,κ,χ}(ξ) H, H⟩ + ‖H ξ‖² / (1 + ‖ξ‖²)^{3/2}`,
`c = anisoConst λ κ_min K A > 0`. -/
theorem aniso_tensor_symbol_augmented_lower (hχ3 : ∀ s, |s| ≤ 3 → χ s = Real.exp (-s ^ 2))
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) (ξ : E3) :
    anisoConst lam κm K A / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm lam κ χ A ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  by_cases hcase : π * ‖liftT A ξ‖ ≤ √(lam * κm)
  · exact lower_of_low h hχ3 hA hH ξ hcase
  · exact lower_of_high h hχ3 hA hH ξ (not_le.1 hcase)

end AnisoAdm

/-- **BR-10d with the explicit `C_c^∞` cut-off.** `gaussCutoff` with `S = 3` (support in `[-6, 6]`,
equal to `e^{-s²}` on `|s| ≤ 3`) satisfies the hypotheses for every continuous `κ` with
`0 < κ_min ≤ κ ≤ K` and every invertible `A`: no threshold on `S` depending on `K`, `κ_min`
or `A`. -/
theorem aniso_cutoff_tensor_symbol_augmented_lower {lam κm K : ℝ} {κ : ℝ → ℝ} (hlam : 0 < lam)
    (hκc : Continuous κ) (hκm : 0 < κm) (hlo : ∀ θ, κm ≤ κ θ) (hhi : ∀ θ, κ θ ≤ K)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsSymm) (ξ : E3) :
    anisoConst lam κm K A / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
      anisoTensorForm lam κ (gaussCutoff (by norm_num : (0 : ℝ) < 3)) A ξ H +
        mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) :=
  AnisoAdm.aniso_tensor_symbol_augmented_lower
    (anisoAdm_gaussCutoff hlam hκc hκm hlo hhi (by norm_num : (0 : ℝ) < 3))
    (fun _ hs => gaussCutoff_eq _ hs) hA hH ξ

/-! ## Part 7: invertibility of `A` cannot be dropped -/

/-- If `⟨H D_A, D_A⟩ = 0` on every line of the family, the form vanishes. -/
theorem anisoTensorForm_eq_zero_of_bil (lam : ℝ) (κ χ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : E3) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : ∀ θ s, bil H (anisoDir A θ s) (anisoDir A θ s) = 0) :
    anisoTensorForm lam κ χ A ξ H = 0 := by
  unfold anisoTensorForm
  have : ∀ q : ℝ × ℝ, anisoIntegrand lam κ χ A ξ H q = 0 := by
    intro q; simp [anisoIntegrand, hH q.1 q.2]
  simp [this]

/-- For `A = 0` the line family only sees `⟨H e₃, e₃⟩`: every `H` with `H₂₂ = 0` is invisible. -/
theorem anisoTensorForm_zero_frame (lam : ℝ) (κ χ : ℝ → ℝ) (ξ : E3)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H 2 2 = 0) : anisoTensorForm lam κ χ 0 ξ H = 0 := by
  unfold anisoTensorForm
  have : ∀ q : ℝ × ℝ, anisoIntegrand lam κ χ 0 ξ H q = 0 := by
    intro q
    have hb : bil H (anisoDir 0 q.1 q.2) (anisoDir 0 q.1 q.2) = 0 := by
      simp [bil, anisoDir, Fin.sum_univ_three, hH]
    simp [anisoIntegrand, hb]
  simp [this]

/-- **The hypothesis `det A ≠ 0` cannot be dropped**, already for `A = 0`: no constant `c > 0`
gives the augmented bound, even at `ξ = 0` (witness `H = e₀ ⊗ e₀`). Every singular `A` fails the
same way: `not_lower_of_singular_frame`. -/
theorem not_lower_of_zero_frame (lam : ℝ) (hlam : 0 < lam) (κ χ : ℝ → ℝ) :
    ¬ ∃ c > 0, ∀ (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm →
      c / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
        anisoTensorForm lam κ χ 0 ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  rintro ⟨c, hc, hall⟩
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1 with hHdef
  have hs : H.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hHdef]
  have h := hall 0 H hs
  have hQ : anisoTensorForm lam κ χ 0 0 H = 0 :=
    anisoTensorForm_zero_frame lam κ χ 0 (by simp [hHdef])
  have hf : frob H = 1 := by
    simp only [frob, hHdef, Fin.sum_univ_three]; simp
  have hm : mulVecSq H 0 = 0 := by simp [mulVecSq]
  rw [hQ, hm, hf] at h
  simp at h
  have : 0 < c / √lam := div_pos hc (Real.sqrt_pos.2 hlam)
  linarith

/-- **Every singular frame fails.** If `det A = 0` there is no constant `c > 0` with the
augmented bound: take `v ≠ 0` with `Aᵀ v = 0`, `u = (v₀, v₁, 0)` and `H = u ⊗ u`; then
`⟨H D_A, D_A⟩ = ⟨u, D_A⟩² = ⟨Aᵀ v, (cos θ, sin θ)⟩² = 0`, so `Q(0, H) = 0` while `‖H‖_F > 0`. -/
theorem not_lower_of_singular_frame (lam : ℝ) (hlam : 0 < lam) (κ χ : ℝ → ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 0) :
    ¬ ∃ c > 0, ∀ (ξ : E3) (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm →
      c / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * frob H ≤
        anisoTensorForm lam κ χ A ξ H + mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    ((Matrix.det_transpose A).trans hA)
  have h0 : A 0 0 * v 0 + A 1 0 * v 1 = 0 := by
    have := congrFun hv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply] using this
  have h1 : A 0 1 * v 0 + A 1 1 * v 1 = 0 := by
    have := congrFun hv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply] using this
  set u : Fin 3 → ℝ := ![v 0, v 1, 0] with hu
  set H : Matrix (Fin 3) (Fin 3) ℝ := fun i j => u i * u j with hHdef
  have hs : H.IsSymm := by
    rw [Matrix.IsSymm]; ext i j
    change H j i = H i j
    rw [hHdef]; exact mul_comm _ _
  have hbil : ∀ θ s, bil H (anisoDir A θ s) (anisoDir A θ s) = 0 := by
    intro θ s
    have hz : v 0 * (A 0 0 * Real.cos θ + A 0 1 * Real.sin θ) +
        v 1 * (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ) = 0 := by
      linear_combination Real.cos θ * h0 + Real.sin θ * h1
    have e : bil H (anisoDir A θ s) (anisoDir A θ s) = (v 0 * (A 0 0 * Real.cos θ +
        A 0 1 * Real.sin θ) + v 1 * (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ)) ^ 2 := by
      simp [bil, hHdef, hu, anisoDir, Fin.sum_univ_three]; ring
    rw [e, hz]; ring
  have hvpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hh
    push Not at hh
    have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv0 (funext fun i => by fin_cases i <;> simp [a0, a1])
  have hf : frob H = (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by
    simp [frob, hHdef, hu, Fin.sum_univ_three]; ring
  have h := hall 0 H hs
  rw [anisoTensorForm_eq_zero_of_bil lam κ χ A 0 hbil, hf] at h
  have hm : mulVecSq H 0 = 0 := by simp [mulVecSq]
  rw [hm, norm_zero] at h
  have hz : lam + π ^ 2 * 0 ^ 2 = lam := by ring
  rw [hz, zero_div, add_zero] at h
  have : 0 < c / √lam * (v 0 ^ 2 + v 1 ^ 2) ^ 2 :=
    mul_pos (div_pos hc (Real.sqrt_pos.2 hlam)) (by positivity)
  linarith

end MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D
