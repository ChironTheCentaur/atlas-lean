/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D

/-!
# Quantitative `O((log(1/δ))^{-2/5})` Partial-Data `Γ × Γ` Stability for 3D Semilinear Calderón

**Track E (`SEMILINEAR-CAL-3D`) Rung 4 — Quantitative Logarithmic Stability for Local Partial-Data
`Γ × Γ` Realizable Weak `H¹ ∩ C` 3D Polynomial Semilinear Elliptic Calderón**

On the 3D cube `Q_L = (-L/2, L/2)³`, let `Γ₀ = {x ∈ ∂Q_L : x 0 = -L / 2}` be the inaccessible flat
face and `Γ = ∂Q_L \ Γ₀` the 5 accessible faces. Assume two polynomial nonlinearities
`-Δ u + ∑_{j=2}^N a_j(x) u^j = 0` and `-Δ u + ∑_{j=2}^N b_j(x) u^j = 0` agree below order `k`
(`2 ≤ k ≤ N`), are `C¹` at order `k` (`|a_k|, |b_k| ≤ M_a`, `|∂₀ a_k|, |∂₀ b_k| ≤ M_da`),
and satisfy the noisy local partial-data `Γ × Γ` weak `H¹` Dirichlet-to-Neumann bound
`|Λ_a(g, h) - Λ_b(g, h)| ≤ δ * ‖h‖_{H¹(Q_L)}` ONLY for traces `g` and tests `h` that BOTH vanish
identically on the inaccessible face `Γ₀`.

With **ZERO CGO machinery**, **ZERO positivity/smallness on `a_k`**, and **ZERO custom axioms**:
1. **Explicit `H¹(Q_L)` norm bounds for face-vanishing harmonic exponentials**
   (`norm_embH1_faceHarmCos_le`, `norm_embH1_faceHarmSin_le`).
2. **Zero-boundary-term 1D integration by parts at `ω_m = 2 π m / L`**
   (`intervalIntegral_mul_cos_two_pi_m_le`, `boxIntegral_mul_cos_two_pi_m_le`), eliminating the
   oscillatory residual at rate `O(1 / m)` because `sin(2 π m) = sin(0) = 0`.
3. **Quantitative `(1 - cos(t (x 0 + L/2)))` Fourier bound on `Γ × Γ`**
   (`partialData_one_sub_cos_fourier_bound`), subtracted at `t = 2 π m / L` and `t = ξ 0 / 2` to
   recover `boxFourier3D L (W ∘ foldCoord0 L) ξ` for all `‖ξ‖ ≤ R_cut`.
4. **Headline Theorem 1 (`partialData_poly_semilinear_folded_Hminus1_stability_3D`):**
   Balancing `R_cut^{3/2} / m = 1 / R_cut` (`m ≈ R_cut^{5/2}`, `R_cut ≈ (log(1/δ))^{2/5}`) yields
   global weighted folded `H⁻¹(Q_L)` logarithmic stability `O((log(1/δ))^{-2/5})`!
5. **Headline Theorem 2 (`partialData_poly_semilinear_interior_Hminus1_stability_3D`):**
   Unweighted interior `H⁻¹(Q_L)` logarithmic stability `O((1 + η^{-k}) (log(1/δ))^{-2/5})` for
   every `C_c²(Q_L)` test function vanishing within distance `η > 0` of the inaccessible face `Γ₀`!
6. **Headline Theorem 3 (`concrete_partialData_poly_semilinear_stability_witness_3D`):**
   Explicit degree-3 `C^∞` non-vacuous witness satisfying all `C¹` stability hypotheses with a
   strictly positive quantitative lower bound on the `Γ × Γ` weak `H¹` DtN discrepancy.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D

namespace MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D

/-! ### Section 1: Explicit `H¹(Q_L)` Norm Bounds for `faceHarmCos` and `faceHarmSin` -/

private lemma pdss_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

private lemma pdss_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨t, ht, rfl⟩
  have heq : (boxCoordEquiv b3 t) j = t j := by
    rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rw [heq]; exact ht j (Set.mem_univ j)

private lemma pdss_dirDerivR_sin_x0 (L a₀ : ℝ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => Real.sin (a₀ * (y 0 + L / 2))) x =
      if j = 0 then a₀ * Real.cos (a₀ * (x 0 + L / 2)) else 0 := by
  unfold dirDerivR
  have h0 : HasFDerivAt (fun y : R3 => y 0 + L / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    simpa using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const (L / 2)
  have hfd := (Real.hasDerivAt_sin (a₀ * (x 0 + L / 2))).comp_hasFDerivAt x (h0.const_mul a₀)
  have hfdeq : fderiv ℝ (fun y : R3 => Real.sin (a₀ * (y 0 + L / 2))) x =
      Real.cos (a₀ * (x 0 + L / 2)) •
        (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := hfd.fderiv
  rw [hfdeq]
  simp only [smul_apply, smul_eq_mul]
  change Real.cos (a₀ * (x 0 + L / 2)) * (a₀ * (b3 j) 0) = _
  fin_cases j
  · simp [b3, EuclideanSpace.basisFun_apply]; ring
  · simp [b3, EuclideanSpace.basisFun_apply]
  · simp [b3, EuclideanSpace.basisFun_apply]

private lemma pdss_dirDerivR_mul {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y => f y * g y) x =
      dirDerivR b3 j f x * g x + f x * dirDerivR b3 j g x := by
  unfold dirDerivR
  have hfd := (hf.differentiable (by norm_num) x).hasFDerivAt.mul
    (hg.differentiable (by norm_num) x).hasFDerivAt
  have hfdeq : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x := hfd.fderiv
  rw [hfdeq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma pdss_norm_x_le {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ closedBox3 L) :
    ‖x‖ ≤ Real.sqrt 3 * L / 2 := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (L / 2) ^ 2 := fun i => by
      have h := pdss_mem_closedBox3_coord hx i
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h.1], h.2⟩) 2
    have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
      rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hc 0, hc 1, hc 2]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq (by positivity)

private lemma pdss_harm_exp_abs_le {L : ℝ} (hL : 0 < L) (a' b' : R3)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |harmCosExp a' b' x| ≤ Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2)) ∧
    |harmSinExp a' b' x| ≤ Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2)) := by
  have hexp : Real.exp ⟪b', x⟫_ℝ ≤ Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2)) := by
    apply Real.exp_le_exp.mpr
    calc ⟪b', x⟫_ℝ ≤ |⟪b', x⟫_ℝ| := le_abs_self _
      _ ≤ ‖b'‖ * ‖x‖ := abs_real_inner_le_norm b' x
      _ ≤ ‖b'‖ * (Real.sqrt 3 * L / 2) :=
          mul_le_mul_of_nonneg_left (pdss_norm_x_le hL hx) (norm_nonneg _)
  constructor
  · unfold harmCosExp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans
      (by linarith)
  · unfold harmSinExp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans
      (by linarith)

/-- Explicit `H¹(Q_L)` norm bound for `faceHarmCos L a₀ a' b'`:
`‖embH1 (faceHarmCos L a₀ a' b')‖ ≤ √(L³) * (1 + 2 ‖b'‖) * exp(‖b'‖ √3 L / 2)`. -/
lemma norm_embH1_faceHarmCos_le {L a₀ : ℝ} (hL : 0 < L) {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (hnorm : ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2) :
    ‖embH1 L hL (faceHarmCos L a₀ a' b')
        ((contDiff_faceHarmCos L a₀ a' b').of_le (by norm_num))‖ ≤
      Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2)) := by
  set E : ℝ := Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2))
  set f := faceHarmCos L a₀ a' b'
  have hf1 : ContDiff ℝ 1 f := (contDiff_faceHarmCos L a₀ a' b').of_le (by norm_num)
  have hE_pos : 0 < E := Real.exp_pos _
  set s0 : R3 → ℝ := fun y => Real.sin (a₀ * (y 0 + L / 2))
  have hs0_cd : ContDiff ℝ 1 s0 :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have hfun : f = fun y => s0 y * harmCosExp a' b' y := by
    ext y; dsimp only [f, s0]; unfold faceHarmCos harmCosExp; ring
  have hpt_sq : ∀ x ∈ boxSetND b3 L,
      f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2 ≤ ((1 + 2 * ‖b'‖) * E) ^ 2 := fun x hx => by
    have hcl := boxSetND_subset_closedBox3 L hx
    have ⟨hcb, hsb⟩ := pdss_harm_exp_abs_le hL a' b' hcl
    have hcb2 : harmCosExp a' b' x ^ 2 ≤ E ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcb 2
    have hsb2 : harmSinExp a' b' x ^ 2 ≤ E ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsb 2
    have hfx2 : f x ^ 2 ≤ E ^ 2 := by
      rw [hfun]; dsimp only [s0]; rw [mul_pow]
      have hs1 : Real.sin (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      exact (mul_le_mul hs1 hcb2 (sq_nonneg _) zero_le_one).trans (by linarith)
    have hgrad_eq : ∀ j : Fin 3, gradVec f x j = dirDerivR b3 j f x := fun j => by
      simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    have hg0 : gradVec f x 0 ^ 2 ≤ a₀ ^ 2 * E ^ 2 := by
      rw [hgrad_eq 0, hfun,
        pdss_dirDerivR_mul hs0_cd ((contDiff_harmCosExp a' b').of_le (by norm_num))]
      rw [dirDerivR_harmCosExp, hb0, ha0, zero_mul, zero_mul, sub_self, mul_zero, add_zero]
      dsimp only [s0]; rw [pdss_dirDerivR_sin_x0]; simp only [ite_true]
      rw [mul_pow, mul_pow]
      have hc1 : Real.cos (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
      calc a₀ ^ 2 * Real.cos (a₀ * (x 0 + L / 2)) ^ 2 * harmCosExp a' b' x ^ 2
          ≤ a₀ ^ 2 * 1 * E ^ 2 := mul_le_mul
            (mul_le_mul_of_nonneg_left hc1 (sq_nonneg _)) hcb2 (sq_nonneg _) (by positivity)
        _ = a₀ ^ 2 * E ^ 2 := by ring
    have hgj : ∀ j : Fin 3, j ≠ 0 →
        gradVec f x j ^ 2 ≤ 2 * (b' j ^ 2 + a' j ^ 2) * E ^ 2 := fun j hj => by
      rw [hgrad_eq j, hfun,
        pdss_dirDerivR_mul hs0_cd ((contDiff_harmCosExp a' b').of_le (by norm_num))]
      dsimp only [s0]; rw [pdss_dirDerivR_sin_x0]
      simp only [hj, ↓reduceIte, zero_mul, zero_add]; rw [
        dirDerivR_harmCosExp, mul_pow]
      have hs1 : Real.sin (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      have hsub2 : (b' j * harmCosExp a' b' x - a' j * harmSinExp a' b' x) ^ 2 ≤
          2 * (b' j ^ 2 + a' j ^ 2) * E ^ 2 := by
        have h1 : (b' j * harmCosExp a' b' x - a' j * harmSinExp a' b' x) ^ 2 ≤
            2 * ((b' j * harmCosExp a' b' x) ^ 2 + (a' j * harmSinExp a' b' x) ^ 2) := by
          nlinarith [sq_nonneg (b' j * harmCosExp a' b' x + a' j * harmSinExp a' b' x)]
        have h2 : (b' j * harmCosExp a' b' x) ^ 2 ≤ b' j ^ 2 * E ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcb2 (sq_nonneg _)
        have h3 : (a' j * harmSinExp a' b' x) ^ 2 ≤ a' j ^ 2 * E ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsb2 (sq_nonneg _)
        linarith
      exact (mul_le_mul hs1 hsub2 (sq_nonneg _) zero_le_one).trans (by linarith)
    have hnb : b' 1 ^ 2 + b' 2 ^ 2 = ‖b'‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq b'
      rw [Fin.sum_univ_three] at h; simp [Real.norm_eq_abs, sq_abs, hb0] at h; linarith
    have hna : a' 1 ^ 2 + a' 2 ^ 2 = ‖a'‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq a'
      rw [Fin.sum_univ_three] at h; simp [Real.norm_eq_abs, sq_abs, ha0] at h; linarith
    have hsum_g : ∑ j : Fin 3, gradVec f x j ^ 2 ≤ 4 * ‖b'‖ ^ 2 * E ^ 2 := by
      rw [Fin.sum_univ_three]
      have h1 := hgj 1 (by decide)
      have h2 := hgj 2 (by decide)
      have ha_le : ‖a'‖ ^ 2 ≤ ‖b'‖ ^ 2 := by linarith [sq_nonneg a₀]
      have ha0_le : a₀ ^ 2 ≤ ‖b'‖ ^ 2 := by linarith [sq_nonneg ‖a'‖]
      nlinarith [sq_nonneg E]
    have hquad : E ^ 2 + 4 * ‖b'‖ ^ 2 * E ^ 2 ≤ ((1 + 2 * ‖b'‖) * E) ^ 2 := by
      have hnn : 0 ≤ 4 * ‖b'‖ * E ^ 2 := by positivity
      nlinarith
    linarith
  have hsq_le : ‖embH1 L hL f hf1‖ ^ 2 ≤ (Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E) ^ 2 := by
    rw [h1_norm_sq_embH1 L hL f hf1]
    have hc_l : Continuous (fun x => f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2) := by
      refine (hf1.continuous.pow 2).add ?_
      have hrew : (fun x => ∑ j : Fin 3, gradVec f x j ^ 2) =
          fun x => gradVec f x 0 ^ 2 + gradVec f x 1 ^ 2 + gradVec f x 2 ^ 2 :=
        funext fun x => by simp [Fin.sum_univ_three]
      rw [hrew]
      exact (((continuous_gradVec_coord_h1 hf1 0).pow 2).add
        ((continuous_gradVec_coord_h1 hf1 1).pow 2)).add
        ((continuous_gradVec_coord_h1 hf1 2).pow 2)
    have hvol : ∫ _x in boxSetND b3 L, ((1 + 2 * ‖b'‖) * E) ^ 2 =
        L ^ 3 * ((1 + 2 * ‖b'‖) * E) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    calc ∫ x in boxSetND b3 L, (f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2)
        ≤ ∫ _x in boxSetND b3 L, ((1 + 2 * ‖b'‖) * E) ^ 2 :=
          setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hc_l)
            (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            (measurableSet_boxSetND b3 L) hpt_sq
      _ = L ^ 3 * ((1 + 2 * ‖b'‖) * E) ^ 2 := hvol
      _ = (Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E) ^ 2 := by
          rw [mul_assoc (Real.sqrt (L ^ 3)), mul_pow (Real.sqrt (L ^ 3)),
            Real.sq_sqrt (by positivity)]
  calc ‖embH1 L hL f hf1‖ = Real.sqrt (‖embH1 L hL f hf1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E := Real.sqrt_sq (by positivity)

/-- Explicit `H¹(Q_L)` norm bound for `faceHarmSin L a₀ a' b'`:
`‖embH1 (faceHarmSin L a₀ a' b')‖ ≤ √(L³) * (1 + 2 ‖b'‖) * exp(‖b'‖ √3 L / 2)`. -/
lemma norm_embH1_faceHarmSin_le {L a₀ : ℝ} (hL : 0 < L) {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (hnorm : ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2) :
    ‖embH1 L hL (faceHarmSin L a₀ a' b')
        ((contDiff_faceHarmSin L a₀ a' b').of_le (by norm_num))‖ ≤
      Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2)) := by
  set E : ℝ := Real.exp (‖b'‖ * (Real.sqrt 3 * L / 2))
  set f := faceHarmSin L a₀ a' b'
  have hf1 : ContDiff ℝ 1 f := (contDiff_faceHarmSin L a₀ a' b').of_le (by norm_num)
  have hE_pos : 0 < E := Real.exp_pos _
  set s0 : R3 → ℝ := fun y => Real.sin (a₀ * (y 0 + L / 2))
  have hs0_cd : ContDiff ℝ 1 s0 :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have hfun : f = fun y => s0 y * harmSinExp a' b' y := by
    ext y; dsimp only [f, s0]; unfold faceHarmSin harmSinExp; ring
  have hpt_sq : ∀ x ∈ boxSetND b3 L,
      f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2 ≤ ((1 + 2 * ‖b'‖) * E) ^ 2 := fun x hx => by
    have hcl := boxSetND_subset_closedBox3 L hx
    have ⟨hcb, hsb⟩ := pdss_harm_exp_abs_le hL a' b' hcl
    have hcb2 : harmCosExp a' b' x ^ 2 ≤ E ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcb 2
    have hsb2 : harmSinExp a' b' x ^ 2 ≤ E ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsb 2
    have hfx2 : f x ^ 2 ≤ E ^ 2 := by
      rw [hfun]; dsimp only [s0]; rw [mul_pow]
      have hs1 : Real.sin (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      exact (mul_le_mul hs1 hsb2 (sq_nonneg _) zero_le_one).trans (by linarith)
    have hgrad_eq : ∀ j : Fin 3, gradVec f x j = dirDerivR b3 j f x := fun j => by
      simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    have hg0 : gradVec f x 0 ^ 2 ≤ a₀ ^ 2 * E ^ 2 := by
      rw [hgrad_eq 0, hfun,
        pdss_dirDerivR_mul hs0_cd ((contDiff_harmSinExp a' b').of_le (by norm_num))]
      rw [dirDerivR_harmSinExp, hb0, ha0, zero_mul, zero_mul, add_zero, mul_zero, add_zero]
      dsimp only [s0]; rw [pdss_dirDerivR_sin_x0]; simp only [ite_true]
      rw [mul_pow, mul_pow]
      have hc1 : Real.cos (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2
      calc a₀ ^ 2 * Real.cos (a₀ * (x 0 + L / 2)) ^ 2 * harmSinExp a' b' x ^ 2
          ≤ a₀ ^ 2 * 1 * E ^ 2 := mul_le_mul
            (mul_le_mul_of_nonneg_left hc1 (sq_nonneg _)) hsb2 (sq_nonneg _) (by positivity)
        _ = a₀ ^ 2 * E ^ 2 := by ring
    have hgj : ∀ j : Fin 3, j ≠ 0 →
        gradVec f x j ^ 2 ≤ 2 * (b' j ^ 2 + a' j ^ 2) * E ^ 2 := fun j hj => by
      rw [hgrad_eq j, hfun,
        pdss_dirDerivR_mul hs0_cd ((contDiff_harmSinExp a' b').of_le (by norm_num))]
      dsimp only [s0]; rw [pdss_dirDerivR_sin_x0]
      simp only [hj, ↓reduceIte, zero_mul, zero_add]; rw [
        dirDerivR_harmSinExp, mul_pow]
      have hs1 : Real.sin (a₀ * (x 0 + L / 2)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      have hadd2 : (b' j * harmSinExp a' b' x + a' j * harmCosExp a' b' x) ^ 2 ≤
          2 * (b' j ^ 2 + a' j ^ 2) * E ^ 2 := by
        have h1 : (b' j * harmSinExp a' b' x + a' j * harmCosExp a' b' x) ^ 2 ≤
            2 * ((b' j * harmSinExp a' b' x) ^ 2 + (a' j * harmCosExp a' b' x) ^ 2) := by
          nlinarith [sq_nonneg (b' j * harmSinExp a' b' x - a' j * harmCosExp a' b' x)]
        have h2 : (b' j * harmSinExp a' b' x) ^ 2 ≤ b' j ^ 2 * E ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsb2 (sq_nonneg _)
        have h3 : (a' j * harmCosExp a' b' x) ^ 2 ≤ a' j ^ 2 * E ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcb2 (sq_nonneg _)
        linarith
      exact (mul_le_mul hs1 hadd2 (sq_nonneg _) zero_le_one).trans (by linarith)
    have hnb : b' 1 ^ 2 + b' 2 ^ 2 = ‖b'‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq b'
      rw [Fin.sum_univ_three] at h; simp [Real.norm_eq_abs, sq_abs, hb0] at h; linarith
    have hna : a' 1 ^ 2 + a' 2 ^ 2 = ‖a'‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq a'
      rw [Fin.sum_univ_three] at h; simp [Real.norm_eq_abs, sq_abs, ha0] at h; linarith
    have hsum_g : ∑ j : Fin 3, gradVec f x j ^ 2 ≤ 4 * ‖b'‖ ^ 2 * E ^ 2 := by
      rw [Fin.sum_univ_three]
      have h1 := hgj 1 (by decide)
      have h2 := hgj 2 (by decide)
      have ha_le : ‖a'‖ ^ 2 ≤ ‖b'‖ ^ 2 := by linarith [sq_nonneg a₀]
      have ha0_le : a₀ ^ 2 ≤ ‖b'‖ ^ 2 := by linarith [sq_nonneg ‖a'‖]
      nlinarith [sq_nonneg E]
    have hquad : E ^ 2 + 4 * ‖b'‖ ^ 2 * E ^ 2 ≤ ((1 + 2 * ‖b'‖) * E) ^ 2 := by
      have hnn : 0 ≤ 4 * ‖b'‖ * E ^ 2 := by positivity
      nlinarith
    linarith
  have hsq_le : ‖embH1 L hL f hf1‖ ^ 2 ≤ (Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E) ^ 2 := by
    rw [h1_norm_sq_embH1 L hL f hf1]
    have hc_l : Continuous (fun x => f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2) := by
      refine (hf1.continuous.pow 2).add ?_
      have hrew : (fun x => ∑ j : Fin 3, gradVec f x j ^ 2) =
          fun x => gradVec f x 0 ^ 2 + gradVec f x 1 ^ 2 + gradVec f x 2 ^ 2 :=
        funext fun x => by simp [Fin.sum_univ_three]
      rw [hrew]
      exact (((continuous_gradVec_coord_h1 hf1 0).pow 2).add
        ((continuous_gradVec_coord_h1 hf1 1).pow 2)).add
        ((continuous_gradVec_coord_h1 hf1 2).pow 2)
    have hvol : ∫ _x in boxSetND b3 L, ((1 + 2 * ‖b'‖) * E) ^ 2 =
        L ^ 3 * ((1 + 2 * ‖b'‖) * E) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    calc ∫ x in boxSetND b3 L, (f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2)
        ≤ ∫ _x in boxSetND b3 L, ((1 + 2 * ‖b'‖) * E) ^ 2 :=
          setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hc_l)
            (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            (measurableSet_boxSetND b3 L) hpt_sq
      _ = L ^ 3 * ((1 + 2 * ‖b'‖) * E) ^ 2 := hvol
      _ = (Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E) ^ 2 := by
          rw [mul_assoc (Real.sqrt (L ^ 3)), mul_pow (Real.sqrt (L ^ 3)),
            Real.sq_sqrt (by positivity)]
  calc ‖embH1 L hL f hf1‖ = Real.sqrt (‖embH1 L hL f hf1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (L ^ 3) * (1 + 2 * ‖b'‖) * E := Real.sqrt_sq (by positivity)

/-! ### Section 2: Zero-Boundary-Term 1D Integration by Parts at `ω_m = 2 π m / L` -/

/-- **Zero-Boundary-Term 1D Cosine Decay (`ω_m = 2 π m / L`):**
For `L > 0`, `m ≥ 1`, and any `C¹` function `f` on `[0, L]` with `|f' s| ≤ M_f'`:
`|∫ s in 0..L, f s * cos((2 π m / L) s)| ≤ L² * M_f' / (2 π m)`.
The antiderivative `v(s) = (L / (2 π m)) * sin((2 π m / L) s)` vanishes at BOTH endpoints `0` and
`L` (`sin(2 π m) = 0`), eliminating boundary terms completely! -/
lemma intervalIntegral_mul_cos_two_pi_m_le {L M_f' : ℝ} (hL : 0 < L) (hMf' : 0 ≤ M_f')
    {m : ℕ} (hm : 1 ≤ m) {f f' : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.uIcc 0 L, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Set.uIcc 0 L))
    (hf'_bd : ∀ s ∈ Set.Icc 0 L, |f' s| ≤ M_f') :
    |∫ s in (0 : ℝ)..L, f s * Real.cos ((2 * Real.pi * (m : ℝ) / L) * s)| ≤
      L ^ 2 * M_f' / (2 * Real.pi * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set ω : ℝ := 2 * Real.pi * (m : ℝ) / L
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  set v : ℝ → ℝ := fun s => ω⁻¹ * Real.sin (ω * s)
  have hv_deriv : ∀ s ∈ Set.uIcc 0 L, HasDerivAt v (Real.cos (ω * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => ω * t) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have h2 := (Real.hasDerivAt_sin (ω * s)).comp s h1
    have h3 : HasDerivAt v (ω⁻¹ * (Real.cos (ω * s) * ω)) s := h2.const_mul ω⁻¹
    have hd : ω⁻¹ * (Real.cos (ω * s) * ω) = Real.cos (ω * s) := by field_simp [hω_pos.ne']
    rwa [hd] at h3
  have hv_cont : ContinuousOn (fun s => Real.cos (ω * s)) (Set.uIcc 0 L) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv hv_deriv
    (hf'_cont.intervalIntegrable) (hv_cont.intervalIntegrable)
  have hv0 : v 0 = 0 := by simp [v]
  have hvL : v L = 0 := by
    dsimp only [v, ω]
    have harg : 2 * Real.pi * (m : ℝ) / L * L = (m : ℝ) * (2 * Real.pi) := by
      field_simp [hL.ne']
    have h2 : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [harg, h2, Real.sin_nat_mul_pi, mul_zero]
  rw [hvL, hv0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp, abs_neg]
  have hint_bd : |∫ s in (0 : ℝ)..L, f' s * v s| ≤ ∫ s in (0 : ℝ)..L, ω⁻¹ * M_f' := by
    refine (intervalIntegral.abs_integral_le_integral_abs hL.le).trans
      (intervalIntegral.integral_mono_on hL.le ?_
        intervalIntegrable_const fun s hs => ?_)
    · have hv_c : ContinuousOn v (Set.uIcc 0 L) :=
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).continuousOn
      exact (hf'_cont.mul hv_c).abs.intervalIntegrable
    · rw [abs_mul]
      have hv_le : |v s| ≤ ω⁻¹ := by
        dsimp only [v]; rw [abs_mul, abs_of_pos (inv_pos.mpr hω_pos)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_pos.mpr hω_pos).le).trans_eq
          (mul_one _)
      calc |f' s| * |v s| ≤ M_f' * ω⁻¹ :=
            mul_le_mul (hf'_bd s hs) hv_le (abs_nonneg _) hMf'
        _ = ω⁻¹ * M_f' := mul_comm _ _
  have hconst : ∫ _s in (0 : ℝ)..L, ω⁻¹ * M_f' = L ^ 2 * M_f' / (2 * Real.pi * (m : ℝ)) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [ω]; field_simp [hL.ne', hm_pos.ne', Real.pi_pos.ne']
  linarith

/-- **3D Cube Oscillatory Cosine Decay via Slicewise Zero-Boundary IBP:**
For any `C¹` function `W : R3 → ℝ` with `|dirDerivR b3 0 W x| ≤ M_dW` on `closedBox3 L`,
any tangential frequency `ξ'` (`ξ' 0 = 0`), and any integer `m ≥ 1`:
`‖∫_{Q_L} (W x : ℂ) * cos((2 π m / L)(x 0 + L/2)) * exp(-i ⟪ξ', x⟫)‖ ≤ L⁴ * M_dW / (2 π m)`. -/
lemma boxIntegral_mul_cos_two_pi_m_le {L M_dW : ℝ} (hL : 0 < L) (hMdW : 0 ≤ M_dW)
    {W : R3 → ℝ} (hW_c1 : ContDiff ℝ 1 W)
    (hdW_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 W x| ≤ M_dW)
    {ξ' : R3} (hξ'0 : ξ' 0 = 0) {m : ℕ} (hm : 1 ≤ m) :
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) *
        (Real.cos ((2 * Real.pi * (m : ℝ) / L) * (x 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤
      L ^ 4 * M_dW / (2 * Real.pi * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set ω : ℝ := 2 * Real.pi * (m : ℝ) / L
  have hfc : Continuous (fun x : R3 => ((W x : ℝ) : ℂ) *
      (Real.cos (ω * (x 0 + L / 2)) : ℂ) * Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
    ((Complex.continuous_ofReal.comp hW_c1.continuous).mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  rw [integral_boxSetND_eq_iterated b3 hL 0 hfc]
  have hslice_le : ∀ y ∈ boxCube 2 L,
      ‖∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
        (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))‖ ≤
      L ^ 2 * M_dW / (2 * Real.pi * (m : ℝ)) := fun y hy => by
    have hinner_const : ∀ u : ℝ,
        ⟪ξ', boxPoint b3 0 u y⟫_ℝ = ⟪ξ', boxPoint b3 0 0 y⟫_ℝ := fun u => by
      rw [boxPoint_eq_add_smul b3 0 u y, inner_add_right, inner_smul_right]
      have h0 : ⟪ξ', b3 0⟫_ℝ = 0 := by
        simpa [b3, EuclideanSpace.inner_single_right] using hξ'0
      rw [h0, mul_zero, add_zero]
    have hcoord0 : ∀ u : ℝ, (boxPoint b3 0 u y) 0 = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 u y
    have hpull : (∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
          Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))) =
        Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 0 y⟫_ℝ : ℂ)) *
          ((∫ s in (0 : ℝ)..L, W (boxPoint b3 0 (s - L / 2) y) * Real.cos (ω * s) : ℝ) : ℂ) := by
      have hsub := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := L) (d := L / 2)
        (f := fun u : ℝ => W (boxPoint b3 0 u y) * Real.cos (ω * (u + L / 2)))
      have ha : (0 : ℝ) - L / 2 = -L / 2 := by ring
      have hb : L - L / 2 = L / 2 := by ring
      rw [ha, hb] at hsub
      have hof : ((∫ s in (0 : ℝ)..L,
            W (boxPoint b3 0 (s - L / 2) y) * Real.cos (ω * s) : ℝ) : ℂ) =
          ∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) *
            Real.cos (ω * (u + L / 2)) : ℝ) : ℂ) := by
        have hre : (∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) *
            Real.cos (ω * (u + L / 2)) : ℝ) : ℂ)) =
            ((∫ u in (-L / 2)..(L / 2), W (boxPoint b3 0 u y) *
              Real.cos (ω * (u + L / 2)) : ℝ) : ℂ) := intervalIntegral.integral_ofReal
        rw [hre, ← hsub]
        congr 1; refine intervalIntegral.integral_congr fun s _ => by ring_nf
      rw [hof, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hinner_const u, hcoord0 u]; push_cast; ring
    have hnorm_e : ‖Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 0 y⟫_ℝ : ℂ))‖ = 1 := by
      have harg : -Complex.I * (⟪ξ', boxPoint b3 0 0 y⟫_ℝ : ℂ) =
          ((-⟪ξ', boxPoint b3 0 0 y⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hpull, norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hderiv : ∀ s ∈ Set.uIcc 0 L,
        HasDerivAt (fun t : ℝ => W (boxPoint b3 0 (t - L / 2) y))
          (dirDerivR b3 0 W (boxPoint b3 0 (s - L / 2) y)) s := fun s _ => by
      have hline : HasDerivAt (fun t : ℝ => boxPoint b3 0 (t - L / 2) y) (b3 0) s := by
        have heq : (fun t : ℝ => boxPoint b3 0 (t - L / 2) y) =
            fun t => boxPoint b3 0 0 y + (t - L / 2) • b3 0 :=
          funext fun t => boxPoint_eq_add_smul b3 0 (t - L / 2) y
        rw [heq]
        have h1 : HasDerivAt (fun t : ℝ => t - L / 2) 1 s := (hasDerivAt_id s).sub_const (L / 2)
        simpa using (h1.smul_const (b3 0)).const_add (boxPoint b3 0 0 y)
      exact ((hW_c1.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s hline
    have hf'_cont : ContinuousOn (fun s : ℝ => dirDerivR b3 0 W (boxPoint b3 0 (s - L / 2) y))
        (Set.uIcc 0 L) := by
      have hline_c : Continuous (fun s : ℝ => boxPoint b3 0 (s - L / 2) y) := by
        have heq : (fun s : ℝ => boxPoint b3 0 (s - L / 2) y) =
            fun s => boxPoint b3 0 0 y + (s - L / 2) • b3 0 :=
          funext fun s => boxPoint_eq_add_smul b3 0 (s - L / 2) y
        rw [heq]; exact continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)
      exact ((continuous_dirDerivR b3 0 hW_c1).comp hline_c).continuousOn
    have hf'_bd : ∀ s ∈ Set.Icc 0 L, |dirDerivR b3 0 W (boxPoint b3 0 (s - L / 2) y)| ≤ M_dW := by
      intro s hs
      have hcl : boxPoint b3 0 (s - L / 2) y ∈ closedBox3 L :=
        pdss_mem_closedBox3_of_coord fun i => by
          rw [← sl_inner_b3 i]
          by_cases hi : i = 0
          · subst hi; rw [boxPoint_inner_same b3 0 (s - L / 2) y]
            constructor <;> linarith [hs.1, hs.2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [boxPoint_inner_succAbove b3 0 (s - L / 2) y j]
            have hyj := hy j trivial
            exact ⟨hyj.1.le, hyj.2⟩
      exact hdW_bd _ hcl
    exact intervalIntegral_mul_cos_two_pi_m_le hL hMdW hm hderiv hf'_cont hf'_bd
  have hnorm_le := norm_integral_le_integral_norm
    (f := fun y : Fin 2 → ℝ => ∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
      (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
      Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ)))
    (μ := (volume : Measure (Fin 2 → ℝ)).restrict (boxCube 2 L))
  have hint_slice : IntegrableOn (fun y : Fin 2 → ℝ =>
      ‖∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
        (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))‖) (boxCube 2 L) volume := by
    have hK : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
    have hbp_c : Continuous (fun p : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 p.1 p.2) := by
      have hfun : (fun p : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 p.1 p.2) =
          fun p => boxPoint b3 0 0 p.2 + p.1 • b3 0 :=
        funext fun p => boxPoint_eq_add_smul b3 0 p.1 p.2
      rw [hfun]
      exact ((continuous_boxPoint b3 0 0).comp continuous_snd).add
        (continuous_fst.smul continuous_const)
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        ((W (boxPoint b3 0 p.2 p.1) : ℝ) : ℂ) *
        (Real.cos (ω * ((boxPoint b3 0 p.2 p.1) 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 p.2 p.1⟫_ℝ : ℂ))) :=
      hfc.comp (hbp_c.comp continuous_swap)
    have hint_c : Continuous (fun y : Fin 2 → ℝ =>
        ∫ u in (-L / 2)..(L / 2), ((W (boxPoint b3 0 u y) : ℝ) : ℂ) *
          (Real.cos (ω * ((boxPoint b3 0 u y) 0 + L / 2)) : ℂ) *
          Complex.exp (-Complex.I * (⟪ξ', boxPoint b3 0 u y⟫_ℝ : ℂ))) := by
      refine continuous_iff_continuousAt.mpr fun y₀ => ?_
      have hKprod : IsCompact (Metric.closedBall y₀ 1 ×ˢ Set.Icc (-L / 2) (L / 2)) :=
        (isCompact_closedBall y₀ 1).prod isCompact_Icc
      obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn hPhi_c.continuousOn
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
        (Eventually.of_forall fun y =>
          (hPhi_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (by
          filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
          filter_upwards with u hu
          rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at hu
          exact hM (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun u _ =>
          (hPhi_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact (hint_c.norm.continuousOn.integrableOn_compact hK).mono_set hsub
  have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
    unfold boxCube; rw [volume_pi_pi]
    have hL2 : L / 2 - -L / 2 = L := by ring
    simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ => L ^ 2 * M_dW / (2 * Real.pi * (m : ℝ)))
      (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on hint_slice hconst_i (measurableSet_boxCube 2 L) hslice_le
  have hconst_eval : ∫ _y in boxCube 2 L, (L ^ 2 * M_dW / (2 * Real.pi * (m : ℝ))) =
      L ^ 4 * M_dW / (2 * Real.pi * (m : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  exact hnorm_le.trans (hmono.trans_eq hconst_eval)

/-! ### Section 3: Quantitative Local Partial-Data `(1 - cos(t (x 0 + L/2)))` Fourier Bound -/

/-- **Quantitative Local Partial-Data `Γ × Γ` `(1 - cos(t (x 0 + L/2)))` Fourier Bound:**
Under the noisy local partial-data `Γ × Γ` DtN bound `|Λ_a(g, h) - Λ_b(g, h)| ≤ δ ‖h‖_{H¹}`
for traces `g` and tests `h` BOTH vanishing on `x 0 = -L / 2`, writing
`W(x) = (a_k(x) - b_k(x)) * (x 0 + L / 2)^{k - 1}`, for every tangential `ξ'` (`ξ' 0 = 0`),
every `t : ℝ`, and every `ε > 0` with `ε * k * B ≤ polySemilinearRadius L M_a N`:
`‖∫_{Q_L} W(x) (1 - cos(t (x 0 + L/2))) exp(-i ⟪ξ', x⟫)‖ ≤
  8 * ((2^k / (k! ε^k)) * (δ * H) + (2^k / k!) * (L³ B polyErrConst (2 k B)^{k+1}) * ε)`! -/
lemma partialData_one_sub_cos_fourier_bound
    {L M_a ε δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_partial : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_face : ∀ x : R3, x 0 = -L / 2 → g x = 0)
      (_hh_face : ∀ x : R3, x 0 = -L / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ' : R3} (hξ'0 : ξ' 0 = 0) (t : ℝ)
    (hsmall :
      let ρ : ℝ := Real.sqrt ((t / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2)
      let B : ℝ := max L (Real.exp (ρ * (Real.sqrt 3 * L / 2)))
      ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N) :
    let W : R3 → ℝ := fun x => (a k x - b k x) * (x 0 + L / 2) ^ (k - 1)
    let ρ : ℝ := Real.sqrt ((t / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2)
    let B : ℝ := max L (Real.exp (ρ * (Real.sqrt 3 * L / 2)))
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + 2 * ρ) * B
    ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos (t * (x 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤
      8 * (((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * (δ * H) +
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε) := by
  intro W ρ B H
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hW_cont : Continuous W :=
    ((ha_c k hk_mem).sub (hb_c k hk_mem)).mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const).pow (k - 1))
  set a₀ : ℝ := t / 2
  set a' : R3 := (-(1 / 2 : ℝ)) • ξ'
  have ha'0 : a' 0 = 0 := by dsimp only [a']; simp [hξ'0]
  obtain ⟨b', hb'0, hab_orth, hab_norm⟩ := exists_tangential_ortho_R3 a₀ ha'0
  have hnorm_b' : ‖b'‖ = ρ := by
    have ha'_sq : ‖a'‖ ^ 2 = (‖ξ'‖ / 2) ^ 2 := by
      dsimp only [a']; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]; ring
    have hsq : ‖b'‖ ^ 2 = (t / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2 := by rw [hab_norm, ha'_sq]
    calc ‖b'‖ = Real.sqrt (‖b'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = ρ := by rw [hsq]
  have hneg_orth : ⟪a', -b'⟫_ℝ = 0 := by rw [inner_neg_right, hab_orth, neg_zero]
  have hneg_norm : ‖-b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2 := by rw [norm_neg]; exact hab_norm
  have hneg_b0 : (-b') 0 = 0 := by simp [hb'0]
  have hB_pos : 0 < B := lt_of_lt_of_le hL (le_max_left _ _)
  have hface_bd : ∀ (b'' : R3), ‖b''‖ = ρ → ∀ x ∈ closedBox3 L,
      |faceHarmCos L a₀ a' b'' x| ≤ B ∧ |faceHarmSin L a₀ a' b'' x| ≤ B := fun b'' hb'' x hx => by
    have ⟨hcb, hsb⟩ := pdss_harm_exp_abs_le hL a' b'' hx
    rw [hb''] at hcb hsb
    have hE_le : Real.exp (ρ * (Real.sqrt 3 * L / 2)) ≤ B := le_max_right _ _
    constructor
    · unfold faceHarmCos; rw [abs_mul, abs_mul]
      have h1 : |Real.exp ⟪b'', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ| ≤ B := by
        simpa [harmCosExp] using hcb.trans hE_le
      calc |Real.exp ⟪b'', x⟫_ℝ| * |Real.sin (a₀ * (x 0 + L / 2))| * |Real.cos ⟪a', x⟫_ℝ|
          = |Real.exp ⟪b'', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ| * |Real.sin (a₀ * (x 0 + L / 2))| := by
            rw [abs_mul]; ring
        _ ≤ B * 1 := mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) hB_pos.le
        _ = B := mul_one _
    · unfold faceHarmSin; rw [abs_mul, abs_mul]
      have h1 : |Real.exp ⟪b'', x⟫_ℝ * Real.sin ⟪a', x⟫_ℝ| ≤ B := by
        simpa [harmSinExp] using hsb.trans hE_le
      calc |Real.exp ⟪b'', x⟫_ℝ| * |Real.sin (a₀ * (x 0 + L / 2))| * |Real.sin ⟪a', x⟫_ℝ|
          = |Real.exp ⟪b'', x⟫_ℝ * Real.sin ⟪a', x⟫_ℝ| * |Real.sin (a₀ * (x 0 + L / 2))| := by
            rw [abs_mul]; ring
        _ ≤ B * 1 := mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) hB_pos.le
        _ = B := mul_one _
  have hshift_bd : ∀ x ∈ closedBox3 L, |x 0 + L / 2| ≤ B := fun x hx => by
    have h0 := pdss_mem_closedBox3_coord hx 0
    rw [abs_of_nonneg (by linarith [h0.1])]
    exact (by linarith [h0.2] : x 0 + L / 2 ≤ L).trans (le_max_left _ _)
  have hpair_bd : ∀ (f₀ g₁ : R3 → ℝ) (hf₀ : ContDiff ℝ 2 f₀) (hg₁ : ContDiff ℝ 2 g₁),
      (∀ x ∈ closedBox3 L, laplacianR f₀ x = 0) →
      (∀ x ∈ closedBox3 L, laplacianR g₁ x = 0) →
      (∀ x : R3, x 0 = -L / 2 → f₀ x = 0) →
      (∀ x : R3, x 0 = -L / 2 → g₁ x = 0) →
      (∀ x ∈ closedBox3 L, |f₀ x| ≤ B) →
      (∀ x ∈ closedBox3 L, |g₁ x| ≤ B) →
      ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ≤ H →
      |∫ x in boxSetND b3 L, W x * f₀ x * g₁ x| ≤
        ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * (δ * H) +
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε := by
    intro f₀ g₁ hf₀ hg₁ hf₀_h hg₁_h hf₀_f hg₁_f hf₀_b hg₁_b hf₀_H
    let j0 : Fin k := ⟨0, by omega⟩
    let f : Fin k → R3 → ℝ := fun j => if j = j0 then g₁ else fun y => y 0 + L / 2
    have hprod_eq : ∀ x : R3, ∏ j : Fin k, f j x = g₁ x * (x 0 + L / 2) ^ (k - 1) := fun x => by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f j x) (Finset.mem_univ j0)]
      have h0 : f j0 x = g₁ x := by simp [f]
      have hrest : ∏ j ∈ Finset.univ.erase j0, f j x = (x 0 + L / 2) ^ (k - 1) := by
        have hcongr : ∏ j ∈ Finset.univ.erase j0, f j x =
            ∏ _j ∈ Finset.univ.erase j0, (x 0 + L / 2) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1; simp [f, hne]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_univ, Fintype.card_fin]
      rw [h0, hrest]
    have hf_cd : ∀ j : Fin k, ContDiff ℝ 2 (f j) := fun j => by
      dsimp only [f]; split_ifs
      · exact hg₁
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add contDiff_const
    have hf_harm : ∀ j : Fin k, ∀ x ∈ closedBox3 L, laplacianR (f j) x = 0 := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_h x hx
      · exact laplacianR_x0_shift_eq_zero L x
    have hf_face : ∀ j : Fin k, ∀ x : R3, x 0 = -L / 2 → f j x = 0 := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_f x hx
      · dsimp only; rw [hx]; ring
    have hf_b : ∀ j : Fin k, ∀ x ∈ closedBox3 L, |f j x| ≤ B := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_b x hx
      · exact hshift_bd x hx
    have hH_nn : 0 ≤ H := by dsimp only [H]; positivity
    have hlin := poly_semilinear_higher_order_linearization_bound hL hMa hB_pos.le hε
      (mul_nonneg hδ hH_nn) hk2 hkN ha_c hb_c ha_b hb_b hagree hf₀ hf₀_h hf₀_b
      hf_cd hf_harm hf_b hsmall
      (fun S => by
        have hS_face : ∀ x : R3, x 0 = -L / 2 → ε * ∑ i ∈ S, f i x = 0 := fun x hx => by
          rw [Finset.sum_eq_zero fun i _ => hf_face i x hx, mul_zero]
        dsimp only
        exact (hDtN_partial _ _ _ hf₀ hS_face hf₀_f _).trans
          (mul_le_mul_of_nonneg_left hf₀_H hδ))
    have hrew_int : (∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x) =
        ∫ x in boxSetND b3 L, W x * f₀ x * g₁ x := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [hprod_eq x]; dsimp only [W]; ring
    rwa [hrew_int] at hlin
  have hH_cos : ‖embH1 L hL (faceHarmCos L a₀ a' b')
      ((contDiff_faceHarmCos L a₀ a' b').of_le (by norm_num))‖ ≤ H := by
    refine (norm_embH1_faceHarmCos_le hL ha'0 hb'0 hab_norm).trans ?_
    rw [hnorm_b']; dsimp only [H]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hH_sin : ‖embH1 L hL (faceHarmSin L a₀ a' b')
      ((contDiff_faceHarmSin L a₀ a' b').of_le (by norm_num))‖ ≤ H := by
    refine (norm_embH1_faceHarmSin_le hL ha'0 hb'0 hab_norm).trans ?_
    rw [hnorm_b']; dsimp only [H]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hcc := hpair_bd (faceHarmCos L a₀ a' b') (faceHarmCos L a₀ a' (-b'))
    (contDiff_faceHarmCos L a₀ a' b') (contDiff_faceHarmCos L a₀ a' (-b'))
    (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hb'0 hab_orth hab_norm x)
    (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
    (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' b' hx)
    (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' (-b') hx)
    (fun x hx => (hface_bd b' hnorm_b' x hx).1)
    (fun x hx => (hface_bd (-b') (by rw [norm_neg]; exact hnorm_b') x hx).1) hH_cos
  have hss := hpair_bd (faceHarmSin L a₀ a' b') (faceHarmSin L a₀ a' (-b'))
    (contDiff_faceHarmSin L a₀ a' b') (contDiff_faceHarmSin L a₀ a' (-b'))
    (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hb'0 hab_orth hab_norm x)
    (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
    (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' b' hx)
    (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' (-b') hx)
    (fun x hx => (hface_bd b' hnorm_b' x hx).2)
    (fun x hx => (hface_bd (-b') (by rw [norm_neg]; exact hnorm_b') x hx).2) hH_sin
  have hcs := hpair_bd (faceHarmCos L a₀ a' b') (faceHarmSin L a₀ a' (-b'))
    (contDiff_faceHarmCos L a₀ a' b') (contDiff_faceHarmSin L a₀ a' (-b'))
    (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hb'0 hab_orth hab_norm x)
    (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
    (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' b' hx)
    (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' (-b') hx)
    (fun x hx => (hface_bd b' hnorm_b' x hx).1)
    (fun x hx => (hface_bd (-b') (by rw [norm_neg]; exact hnorm_b') x hx).2) hH_cos
  have hsc := hpair_bd (faceHarmSin L a₀ a' b') (faceHarmCos L a₀ a' (-b'))
    (contDiff_faceHarmSin L a₀ a' b') (contDiff_faceHarmCos L a₀ a' (-b'))
    (fun x _ => laplacianR_faceHarmSin_eq_zero ha'0 hb'0 hab_orth hab_norm x)
    (fun x _ => laplacianR_faceHarmCos_eq_zero ha'0 hneg_b0 hneg_orth hneg_norm x)
    (fun _ hx => faceHarmSin_eq_zero_of_face L a₀ a' b' hx)
    (fun _ hx => faceHarmCos_eq_zero_of_face L a₀ a' (-b') hx)
    (fun x hx => (hface_bd b' hnorm_b' x hx).2)
    (fun x hx => (hface_bd (-b') (by rw [norm_neg]; exact hnorm_b') x hx).1) hH_sin
  -- Combine via exact trig identities for `1 - cos(t(x 0 + L/2))` and `exp(-i ⟪ξ', x⟫)`:
  have htrig_cos : ∀ x : R3,
      (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ =
        2 * (faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x -
          faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x) := fun x => by
    unfold faceHarmCos faceHarmSin
    have hexp1 : Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ = 1 := by
      rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
    have h2a : 2 * ⟪a', x⟫_ℝ = -⟪ξ', x⟫_ℝ := by
      dsimp only [a']; rw [inner_smul_left]; simp
    have hsin2 : 1 - Real.cos (t * (x 0 + L / 2)) = 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 := by
      have ht2 : t * (x 0 + L / 2) = 2 * (a₀ * (x 0 + L / 2)) := by dsimp only [a₀]; ring
      rw [ht2, two_mul, Real.cos_add]
      linarith [Real.sin_sq_add_cos_sq (a₀ * (x 0 + L / 2))]
    have hcos_2a : Real.cos ⟪ξ', x⟫_ℝ =
        Real.cos ⟪a', x⟫_ℝ ^ 2 - Real.sin ⟪a', x⟫_ℝ ^ 2 := by
      rw [← Real.cos_neg, ← h2a, two_mul, Real.cos_add]; ring
    rw [hsin2, hcos_2a]
    calc 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 *
          (Real.cos ⟪a', x⟫_ℝ ^ 2 - Real.sin ⟪a', x⟫_ℝ ^ 2)
        = 2 * (Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ) * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 *
            (Real.cos ⟪a', x⟫_ℝ ^ 2 - Real.sin ⟪a', x⟫_ℝ ^ 2) := by rw [hexp1, mul_one]
      _ = _ := by ring
  have htrig_sin : ∀ x : R3,
      (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) =
        2 * (faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x +
          faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x) := fun x => by
    unfold faceHarmCos faceHarmSin
    have hexp1 : Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ = 1 := by
      rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
    have h2a : 2 * ⟪a', x⟫_ℝ = -⟪ξ', x⟫_ℝ := by
      dsimp only [a']; rw [inner_smul_left]; simp
    have hsin2 : 1 - Real.cos (t * (x 0 + L / 2)) = 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 := by
      have ht2 : t * (x 0 + L / 2) = 2 * (a₀ * (x 0 + L / 2)) := by dsimp only [a₀]; ring
      rw [ht2, two_mul, Real.cos_add]
      linarith [Real.sin_sq_add_cos_sq (a₀ * (x 0 + L / 2))]
    have hsin_2a : -Real.sin ⟪ξ', x⟫_ℝ = 2 * Real.sin ⟪a', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ := by
      rw [← Real.sin_neg, ← h2a, two_mul, Real.sin_add]; ring
    rw [hsin2, hsin_2a]
    calc 2 * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 * (2 * Real.sin ⟪a', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ)
        = 2 * (Real.exp ⟪b', x⟫_ℝ * Real.exp ⟪-b', x⟫_ℝ) * Real.sin (a₀ * (x 0 + L / 2)) ^ 2 *
            (2 * Real.sin ⟪a', x⟫_ℝ * Real.cos ⟪a', x⟫_ℝ) := by rw [hexp1, mul_one]
      _ = _ := by ring
  set Q : ℝ := ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * (δ * H) +
    ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε
  have hre_bd : |∫ x in boxSetND b3 L,
      W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ| ≤ 4 * Q := by
    have hcongr : (∫ x in boxSetND b3 L,
          W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ) =
        2 * ((∫ x in boxSetND b3 L,
            W x * faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x) -
          (∫ x in boxSetND b3 L,
            W x * faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)) := by
      have hi_cc : IntegrableOn
          (fun x => W x * faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L
          ((hW_cont.mul (contDiff_faceHarmCos L a₀ a' b').continuous).mul
            (contDiff_faceHarmCos L a₀ a' (-b')).continuous)
      have hi_ss : IntegrableOn
          (fun x => W x * faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L
          ((hW_cont.mul (contDiff_faceHarmSin L a₀ a' b').continuous).mul
            (contDiff_faceHarmSin L a₀ a' (-b')).continuous)
      rw [← integral_sub hi_cc hi_ss, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        have h := htrig_cos x; rw [mul_assoc, h]; ring
    rw [hcongr, abs_mul, abs_of_pos zero_lt_two]
    linarith [abs_sub (∫ x in boxSetND b3 L,
        W x * faceHarmCos L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)
      (∫ x in boxSetND b3 L,
        W x * faceHarmSin L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)]
  have him_bd : |∫ x in boxSetND b3 L,
      W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ)| ≤ 4 * Q := by
    have hcongr : (∫ x in boxSetND b3 L,
          W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ)) =
        2 * ((∫ x in boxSetND b3 L,
            W x * faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x) +
          (∫ x in boxSetND b3 L,
            W x * faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)) := by
      have hi_cs : IntegrableOn
          (fun x => W x * faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L
          ((hW_cont.mul (contDiff_faceHarmCos L a₀ a' b').continuous).mul
            (contDiff_faceHarmSin L a₀ a' (-b')).continuous)
      have hi_sc : IntegrableOn
          (fun x => W x * faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L
          ((hW_cont.mul (contDiff_faceHarmSin L a₀ a' b').continuous).mul
            (contDiff_faceHarmCos L a₀ a' (-b')).continuous)
      rw [← integral_add hi_cs hi_sc, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        have h := htrig_sin x; rw [mul_assoc, h]; ring
    rw [hcongr, abs_mul, abs_of_pos zero_lt_two]
    linarith [abs_add_le (∫ x in boxSetND b3 L,
        W x * faceHarmCos L a₀ a' b' x * faceHarmSin L a₀ a' (-b') x)
      (∫ x in boxSetND b3 L,
        W x * faceHarmSin L a₀ a' b' x * faceHarmCos L a₀ a' (-b') x)]
  have hptC : ∀ x : R3,
      ((W x : ℝ) : ℂ) * (1 - Real.cos (t * (x 0 + L / 2)) : ℂ) *
        Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) =
      ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ) +
      ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) *
        Complex.I := fun x => by
    have harg : -Complex.I * (⟪ξ', x⟫_ℝ : ℂ) = ((-⟪ξ', x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc1 : Continuous (fun x : R3 =>
      ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((hW_cont.mul (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))))).mul (Real.continuous_cos.comp (innerSL ℝ ξ').continuous))
  have hc2 : Continuous (fun x : R3 =>
      ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) *
        Complex.I) :=
    (Complex.continuous_ofReal.comp
      ((hW_cont.mul (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))))).mul
        (Real.continuous_sin.comp (innerSL ℝ ξ').continuous).neg)).mul continuous_const
  simp_rw [hptC]
  rw [integral_add (integrableOn_boxSetND_of_continuousC b3 L hc1)
    (integrableOn_boxSetND_of_continuousC b3 L hc2), integral_mul_const]
  have hr1 : (∫ x in boxSetND b3 L,
      ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L,
        W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ) :=
    integral_ofReal
  have hr2 : (∫ x in boxSetND b3 L,
      ((W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L,
        W x * (1 - Real.cos (t * (x 0 + L / 2))) * (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hr1, hr2]
  have htri := norm_add_le
    ((∫ x in boxSetND b3 L, W x * (1 - Real.cos (t * (x 0 + L / 2))) * Real.cos ⟪ξ', x⟫_ℝ : ℝ) : ℂ)
    (((∫ x in boxSetND b3 L, W x * (1 - Real.cos (t * (x 0 + L / 2))) *
      (-Real.sin ⟪ξ', x⟫_ℝ) : ℝ) : ℂ) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at htri
  linarith

/-! ### Section 4: Global Weighted Folded `H⁻¹(Q_L)` `O((log(1/δ))^{-2/5})` Stability -/

/-- Elementary exponential-polynomial absorption: `t ^ 3 * exp(-t / (4 k)) ≤ 384 * k ^ 3` for
all `t > 0` and `k ≥ 1`. -/
private lemma pdss_rpow_three_mul_exp_neg_div_4k_le {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    t ^ 3 * Real.exp (-t / (4 * (k : ℝ))) ≤ 384 * (k : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set u : ℝ := t / (4 * (k : ℝ))
  have hu_pos : 0 < u := div_pos ht (by positivity)
  have ht_eq : t = 4 * (k : ℝ) * u := by dsimp only [u]; field_simp [hk_pos.ne']
  have hexp_lb : u ^ 3 / 6 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
    have h3 : (3 : ℕ) ∈ Finset.range 4 := by decide
    have hle : u ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => u ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) h3
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac] at hle; exact hle.trans hsum
  have h1 : u ^ 3 * Real.exp (-u) ≤ 6 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u)]; linarith
  have hrew : t ^ 3 * Real.exp (-t / (4 * (k : ℝ))) =
      64 * (k : ℝ) ^ 3 * (u ^ 3 * Real.exp (-u)) := by
    have hneg : -t / (4 * (k : ℝ)) = -u := by dsimp only [u]; ring
    rw [hneg, ht_eq]; ring
  rw [hrew]; nlinarith [pow_nonneg hk_pos.le 3]

private lemma pdss_rho_bounds {L t D R_cut ω : ℝ} (hL : 0 < L) (ht_ge1 : 1 ≤ t) (hD_pos : 0 < D)
    {k m : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hD_def : D = 16 * (k : ℝ) * ((k : ℝ) + 2) * (Real.pi + L + 1))
    (ht_piL : 16 * (k : ℝ) * ((k : ℝ) + 2) * (Real.pi + |Real.log L| + 1) ≤ t)
    (hR_pos : 0 < R_cut) (hR_le_u : R_cut ≤ t / D) (hm_le : (m : ℝ) ≤ t / D + 1)
    (hω_def : ω = 2 * Real.pi * (m : ℝ) / L)
    {ξ : R3} (hξ : ‖ξ‖ ≤ R_cut) {t' : ℝ} (ht' : |t'| ≤ max ω R_cut) :
    let ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
    let ρ : ℝ := Real.sqrt ((t' / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2)
    1 + 2 * ρ ≤ (1 + 2 * Real.pi / L + (2 * Real.pi / L + 2) / D) * t ∧
    max L (Real.exp (ρ * (Real.sqrt 3 * L / 2))) ≤
      Real.exp (t / (4 * (k : ℝ) * ((k : ℝ) + 2))) := by
  intro ξ' ρ
  have ht_pos : 0 < t := by linarith
  have hξ'_le : ‖ξ'‖ ≤ ‖ξ‖ := by
    have h1 : ‖ξ'‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 : ‖ξ' 0‖ ^ 2 = 0 := by simp [ξ']
      have h1 : ‖ξ' 1‖ ^ 2 = ‖ξ 1‖ ^ 2 := by simp [ξ']
      have h2 : ‖ξ' 2‖ ^ 2 = ‖ξ 2‖ ^ 2 := by simp [ξ']
      rw [h0, h1, h2]; linarith [sq_nonneg ‖ξ 0‖]
    calc ‖ξ'‖ = Real.sqrt (‖ξ'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖ξ‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = ‖ξ‖ := Real.sqrt_sq (norm_nonneg _)
  have hρ_le : ρ ≤ Real.pi * (m : ℝ) / L + R_cut := by
    have ht_half : |t' / 2| ≤ Real.pi * (m : ℝ) / L + R_cut / 2 := by
      rw [abs_div, abs_two]
      have hω_nn : 0 ≤ ω := by rw [hω_def]; positivity
      have hmax : max ω R_cut ≤ ω + R_cut := max_le (by linarith) (by linarith)
      have hω2 : ω / 2 = Real.pi * (m : ℝ) / L := by rw [hω_def]; ring
      linarith [ht', hmax, hω2]
    have h1 : (t' / 2) ^ 2 ≤ (Real.pi * (m : ℝ) / L + R_cut / 2) ^ 2 := by
      rw [← sq_abs (t' / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) ht_half 2
    have h2 : (‖ξ'‖ / 2) ^ 2 ≤ (R_cut / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsum : (t' / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2 ≤ (Real.pi * (m : ℝ) / L + R_cut) ^ 2 := by
      have h_expand : (Real.pi * (m : ℝ) / L + R_cut) ^ 2 =
          (Real.pi * (m : ℝ) / L + R_cut / 2) ^ 2 + (R_cut / 2) ^ 2 +
            2 * (Real.pi * (m : ℝ) / L + R_cut / 2) * (R_cut / 2) := by ring
      have hcross : 0 ≤ 2 * (Real.pi * (m : ℝ) / L + R_cut / 2) * (R_cut / 2) := by positivity
      linarith [h1, h2, h_expand, hcross]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have h12ρ : 1 + 2 * ρ ≤ (1 + 2 * Real.pi / L + (2 * Real.pi / L + 2) / D) * t := by
    have h1 : 1 + 2 * ρ ≤ 1 + 2 * Real.pi * (t / D + 1) / L + 2 * (t / D) := by
      have hpm : 2 * (Real.pi * (m : ℝ) / L) ≤ 2 * Real.pi * (t / D + 1) / L := by
        have hle : Real.pi * (m : ℝ) ≤ Real.pi * (t / D + 1) :=
          mul_le_mul_of_nonneg_left hm_le Real.pi_pos.le
        have hdiv := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hle hL.le) zero_le_two
        calc 2 * (Real.pi * (m : ℝ) / L) ≤ 2 * (Real.pi * (t / D + 1) / L) := hdiv
          _ = 2 * Real.pi * (t / D + 1) / L := by ring
      linarith [hρ_le, hR_le_u, hpm]
    have h2 : 1 + 2 * Real.pi * (t / D + 1) / L + 2 * (t / D) =
        (1 + 2 * Real.pi / L) + ((2 * Real.pi / L + 2) / D) * t := by ring
    have h3 : (1 + 2 * Real.pi / L) ≤ (1 + 2 * Real.pi / L) * t :=
      le_mul_of_one_le_right (by positivity) ht_ge1
    have hA_eq : (1 + 2 * Real.pi / L + (2 * Real.pi / L + 2) / D) * t =
        (1 + 2 * Real.pi / L) * t + ((2 * Real.pi / L + 2) / D) * t := by ring
    linarith [h1, h2, h3, hA_eq]
  have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hkk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 2) := by positivity
  have hprod : ρ * (Real.sqrt 3 * L / 2) ≤ t / (4 * (k : ℝ) * ((k : ℝ) + 2)) := by
    have h1 : ρ * (Real.sqrt 3 * L / 2) ≤ (Real.pi * (m : ℝ) / L + R_cut) * L := by
      have hL2 : Real.sqrt 3 * L / 2 ≤ L := by
        have h := mul_le_mul_of_nonneg_right hsq3 hL.le; linarith
      exact mul_le_mul hρ_le hL2 (by positivity) (by positivity)
    have h2 : (Real.pi * (m : ℝ) / L + R_cut) * L = Real.pi * (m : ℝ) + L * R_cut := by
      field_simp [hL.ne']
    have h3 : Real.pi * (m : ℝ) + L * R_cut ≤ (Real.pi + L + 1) * (t / D) + Real.pi := by
      have hpm : Real.pi * (m : ℝ) ≤ Real.pi * (t / D) + Real.pi :=
        (mul_le_mul_of_nonneg_left hm_le Real.pi_pos.le).trans_eq (by ring)
      have hLr : L * R_cut ≤ L * (t / D) := mul_le_mul_of_nonneg_left hR_le_u hL.le
      have hu_nn : 0 ≤ t / D := by positivity
      linarith [hpm, hLr, hu_nn]
    have h4 : (Real.pi + L + 1) * (t / D) = t / (16 * (k : ℝ) * ((k : ℝ) + 2)) := by
      rw [hD_def]; field_simp [hk_pos.ne', (by positivity : Real.pi + L + 1 ≠ 0)]
    have h5 : Real.pi ≤ t / (16 * (k : ℝ) * ((k : ℝ) + 2)) := by
      rw [le_div_iff₀ (by positivity : 0 < 16 * (k : ℝ) * ((k : ℝ) + 2))]
      have hpi_le : Real.pi ≤ Real.pi + |Real.log L| + 1 := by linarith [abs_nonneg (Real.log L)]
      have hm1 := mul_le_mul_of_nonneg_left hpi_le
        (by positivity : 0 ≤ 16 * (k : ℝ) * ((k : ℝ) + 2))
      linarith [hm1, ht_piL]
    have h6 : t / (16 * (k : ℝ) * ((k : ℝ) + 2)) + t / (16 * (k : ℝ) * ((k : ℝ) + 2)) ≤
        t / (4 * (k : ℝ) * ((k : ℝ) + 2)) := by
      have heq : t / (16 * (k : ℝ) * ((k : ℝ) + 2)) + t / (16 * (k : ℝ) * ((k : ℝ) + 2)) =
          t / (8 * (k : ℝ) * ((k : ℝ) + 2)) := by
        have h16 : (16 : ℝ) * (k : ℝ) * ((k : ℝ) + 2) =
            2 * (8 * (k : ℝ) * ((k : ℝ) + 2)) := by ring
        rw [h16, ← two_mul, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
      rw [heq]
      exact div_le_div_of_nonneg_left ht_pos.le (by positivity)
        (by linarith [hkk_pos])
    linarith [h1, h2, h3, h4, h5, h6]
  have hB_le : max L (Real.exp (ρ * (Real.sqrt 3 * L / 2))) ≤
      Real.exp (t / (4 * (k : ℝ) * ((k : ℝ) + 2))) := by
    refine max_le ?_ (Real.exp_le_exp.mpr hprod)
    have hlogL : Real.log L ≤ t / (4 * (k : ℝ) * ((k : ℝ) + 2)) := by
      have h1 : |Real.log L| ≤ t / (16 * (k : ℝ) * ((k : ℝ) + 2)) := by
        rw [le_div_iff₀ (by positivity : 0 < 16 * (k : ℝ) * ((k : ℝ) + 2))]
        have hl_le : |Real.log L| ≤ Real.pi + |Real.log L| + 1 := by linarith [Real.pi_pos]
        have hm1 := mul_le_mul_of_nonneg_left hl_le
          (by positivity : 0 ≤ 16 * (k : ℝ) * ((k : ℝ) + 2))
        linarith [hm1, ht_piL]
      have h2 : t / (16 * (k : ℝ) * ((k : ℝ) + 2)) ≤ t / (4 * (k : ℝ) * ((k : ℝ) + 2)) :=
        div_le_div_of_nonneg_left ht_pos.le (by positivity) (by linarith [hkk_pos])
      exact (le_abs_self _).trans (h1.trans h2)
    calc L = Real.exp (Real.log L) := (Real.exp_log hL).symm
      _ ≤ Real.exp (t / (4 * (k : ℝ) * ((k : ℝ) + 2))) := Real.exp_le_exp.mpr hlogL
  exact ⟨h12ρ, hB_le⟩

private lemma pdss_asymptotic_rate_combine {L t D K_pd A_ρ M_W M_dW R_cut : ℝ}
    (hL : 0 < L) (ht_ge_one : 1 ≤ t) (hD_pos : 0 < D) (hK_nn : 0 ≤ K_pd) (hA_pos : 0 < A_ρ)
    (_hMW_nn : 0 ≤ M_W) (hMdW_nn : 0 ≤ M_dW) {k m : ℕ} (hk_pos_nat : 0 < k)
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_ge_u : t / D ≤ (m : ℝ)) (hR_def : R_cut = (t / D) ^ (2 / 5 : ℝ)) :
    let ε_exp : ℝ := K_pd * (A_ρ * t) * Real.exp (-t / (4 * (k : ℝ)))
    let ε_ibp : ℝ := L ^ 4 * M_dW / (2 * Real.pi * (m : ℝ))
    let C_exp : ℝ := 384 * (k : ℝ) ^ 3 * K_pd * A_ρ / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))
    let C_ibp : ℝ := L ^ 4 * M_dW * D ^ (2 / 5 : ℝ) / (2 * Real.pi ^ (5 / 2 : ℝ))
    let C_tail : ℝ := M_W * Real.sqrt (L ^ 3) * D ^ (2 / 5 : ℝ)
    (ε_exp + ε_ibp) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + M_W * Real.sqrt (L ^ 3) / R_cut ≤
      (C_exp + C_ibp + C_tail) * t ^ (-(2 / 5 : ℝ)) := by
  intro ε_exp ε_ibp C_exp C_ibp C_tail
  have ht_pos : 0 < t := by linarith
  have hR_pos : 0 < R_cut := by rw [hR_def]; exact Real.rpow_pos_of_pos (div_pos ht_pos hD_pos) _
  have hR32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      t ^ (3 / 5 : ℝ) / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ)) := by
    rw [Real.div_rpow hR_pos.le Real.pi_pos.le]
    have hRc : R_cut ^ (3 / 2 : ℝ) = (t / D) ^ (3 / 5 : ℝ) := by
      rw [hR_def, ← Real.rpow_mul (by positivity : 0 ≤ t / D)]; norm_num
    rw [hRc, Real.div_rpow ht_pos.le hD_pos.le, div_div]
  have hinv_R : R_cut⁻¹ = D ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ)) := by
    rw [hR_def, Real.div_rpow ht_pos.le hD_pos.le, inv_div, div_eq_mul_inv,
      ← Real.rpow_neg ht_pos.le]
  have hterm_exp : ε_exp * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      C_exp * t ^ (-(2 / 5 : ℝ)) := by
    rw [hR32]
    have ht_pow : t * t ^ (3 / 5 : ℝ) * t ^ (2 / 5 : ℝ) ≤ t ^ 3 := by
      have hsum : t ^ (3 / 5 : ℝ) * t ^ (2 / 5 : ℝ) = t := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have h2 : t * t ≤ t ^ 3 := by nlinarith [ht_ge_one]
      calc t * t ^ (3 / 5 : ℝ) * t ^ (2 / 5 : ℝ)
          = t * (t ^ (3 / 5 : ℝ) * t ^ (2 / 5 : ℝ)) := by ring
        _ = t * t := by rw [hsum]
        _ ≤ t ^ 3 := h2
    have hcore : t * t ^ (3 / 5 : ℝ) * Real.exp (-t / (4 * (k : ℝ))) ≤
        384 * (k : ℝ) ^ 3 * t ^ (-(2 / 5 : ℝ)) := by
      have hpos_r : 0 < t ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      rw [Real.rpow_neg ht_pos.le, le_mul_inv_iff₀ hpos_r]
      calc t * t ^ (3 / 5 : ℝ) * Real.exp (-t / (4 * (k : ℝ))) * t ^ (2 / 5 : ℝ)
          = (t * t ^ (3 / 5 : ℝ) * t ^ (2 / 5 : ℝ)) * Real.exp (-t / (4 * (k : ℝ))) := by ring
        _ ≤ t ^ 3 * Real.exp (-t / (4 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right ht_pow (Real.exp_pos _).le
        _ ≤ 384 * (k : ℝ) ^ 3 := pdss_rpow_three_mul_exp_neg_div_4k_le ht_pos hk_pos_nat
    dsimp only [ε_exp, C_exp]
    have hrew : K_pd * (A_ρ * t) * Real.exp (-t / (4 * (k : ℝ))) *
          (t ^ (3 / 5 : ℝ) / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))) =
        (K_pd * A_ρ / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))) *
          (t * t ^ (3 / 5 : ℝ) * Real.exp (-t / (4 * (k : ℝ)))) := by ring
    rw [hrew]
    calc (K_pd * A_ρ / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))) *
            (t * t ^ (3 / 5 : ℝ) * Real.exp (-t / (4 * (k : ℝ))))
        ≤ (K_pd * A_ρ / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))) *
            (384 * (k : ℝ) ^ 3 * t ^ (-(2 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = _ := by ring
  have hterm_ibp : ε_ibp * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      C_ibp * t ^ (-(2 / 5 : ℝ)) := by
    rw [hR32]; dsimp only [ε_ibp, C_ibp]
    have h1m : 1 / (m : ℝ) ≤ D / t := by
      rw [div_le_div_iff₀ hm_pos ht_pos, one_mul]
      exact (div_le_iff₀ hD_pos).mp hm_ge_u |>.trans_eq (mul_comm _ _)
    have ht_comb : t ^ (3 / 5 : ℝ) / t = t ^ (-(2 / 5 : ℝ)) := by
      calc t ^ (3 / 5 : ℝ) / t = t ^ (3 / 5 : ℝ) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ ((3 / 5 : ℝ) - 1) := (Real.rpow_sub ht_pos _ _).symm
        _ = t ^ (-(2 / 5 : ℝ)) := by norm_num
    have hD_comb : D / D ^ (3 / 5 : ℝ) = D ^ (2 / 5 : ℝ) := by
      calc D / D ^ (3 / 5 : ℝ) = D ^ (1 : ℝ) / D ^ (3 / 5 : ℝ) := by rw [Real.rpow_one]
        _ = D ^ ((1 : ℝ) - 3 / 5) := (Real.rpow_sub hD_pos _ _).symm
        _ = D ^ (2 / 5 : ℝ) := by norm_num
    have hpi_comb : Real.pi * Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ (5 / 2 : ℝ) := by
      calc Real.pi * Real.pi ^ (3 / 2 : ℝ)
          = Real.pi ^ (1 : ℝ) * Real.pi ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = Real.pi ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add Real.pi_pos _ _).symm
        _ = Real.pi ^ (5 / 2 : ℝ) := by norm_num
    have hstep : L ^ 4 * M_dW / (2 * Real.pi * (m : ℝ)) *
          (t ^ (3 / 5 : ℝ) / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))) =
        (L ^ 4 * M_dW * (t ^ (3 / 5 : ℝ) / (2 * Real.pi * D ^ (3 / 5 : ℝ) *
          Real.pi ^ (3 / 2 : ℝ)))) * (1 / (m : ℝ)) := by ring
    rw [hstep]
    calc (L ^ 4 * M_dW * (t ^ (3 / 5 : ℝ) / (2 * Real.pi * D ^ (3 / 5 : ℝ) *
            Real.pi ^ (3 / 2 : ℝ)))) * (1 / (m : ℝ))
        ≤ (L ^ 4 * M_dW * (t ^ (3 / 5 : ℝ) / (2 * Real.pi * D ^ (3 / 5 : ℝ) *
            Real.pi ^ (3 / 2 : ℝ)))) * (D / t) :=
          mul_le_mul_of_nonneg_left h1m (by positivity)
      _ = L ^ 4 * M_dW * (D / D ^ (3 / 5 : ℝ)) / (2 * (Real.pi * Real.pi ^ (3 / 2 : ℝ))) *
            (t ^ (3 / 5 : ℝ) / t) := by ring
      _ = L ^ 4 * M_dW * D ^ (2 / 5 : ℝ) / (2 * Real.pi ^ (5 / 2 : ℝ)) *
            t ^ (-(2 / 5 : ℝ)) := by rw [hD_comb, hpi_comb, ht_comb]
  have hterm_tail : M_W * Real.sqrt (L ^ 3) / R_cut = C_tail * t ^ (-(2 / 5 : ℝ)) := by
    rw [div_eq_mul_inv, hinv_R]; dsimp only [C_tail]; ring
  have hadd : (ε_exp + ε_ibp) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      ε_exp * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + ε_ibp * (R_cut / Real.pi) ^ (3 / 2 : ℝ) := by
    ring
  rw [hadd, hterm_tail]; linarith [hterm_exp, hterm_ibp]

/-- Explicit folded stability constant depending only on `(L, M_a, M_da, N, k)` (independent of
the data error `δ` and test function `φ`). -/
noncomputable def partialDataPolyStabConst (L M_a M_da : ℝ) (N k : ℕ) : ℝ :=
  let M_W : ℝ := 2 * M_a * L ^ (k - 1)
  let M_dW : ℝ := 2 * M_da * L ^ (k - 1) + 2 * M_a * ((k - 1 : ℕ) : ℝ) * L ^ (k - 2)
  let D : ℝ := 16 * (k : ℝ) * ((k : ℝ) + 2) * (Real.pi + L + 1)
  let t₀ : ℝ := max (max D (4 * (k : ℝ) * ((k : ℝ) / polySemilinearRadius L M_a N + 1)))
    (16 * (k : ℝ) * ((k : ℝ) + 2) * (Real.pi + |Real.log L| + 1))
  let K_pd : ℝ := 16 * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
    (Real.sqrt (L ^ 3) + L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))
  let A_ρ : ℝ := 1 + 2 * Real.pi / L + (2 * Real.pi / L + 2) / D
  let C_exp : ℝ := 384 * (k : ℝ) ^ 3 * K_pd * A_ρ / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))
  let C_ibp : ℝ := L ^ 4 * M_dW * D ^ (2 / 5 : ℝ) / (2 * Real.pi ^ (5 / 2 : ℝ))
  let C_tail : ℝ := M_W * Real.sqrt (L ^ 3) * D ^ (2 / 5 : ℝ)
  max (C_exp + C_ibp + C_tail) (M_W * Real.sqrt (L ^ 3) * (max t₀ 1) ^ (2 / 5 : ℝ))

/-- **HEADLINE THEOREM 1 (Global Weighted Folded `H⁻¹(Q_L)` `O((log(1/δ))^{-2/5})` Stability):**
On `Q_L = (-L/2, L/2)³`, assume polynomial nonlinearities `a, b` of degree `≤ N` agree below order
`k` (`2 ≤ k ≤ N`), are `C¹` in coordinate `0` at order `k` with `|a_k|, |b_k| ≤ M_a` and
`|∂₀ a_k|, |∂₀ b_k| ≤ M_da`, and satisfy the noisy local partial-data `Γ × Γ` DtN bound
`|Λ_a(g, h) - Λ_b(g, h)| ≤ δ ‖h‖_{H¹}` ONLY for `g, h` vanishing on the inaccessible face
`x 0 = -L / 2` (`0 < δ ≤ 1 / 4`). Then writing `W(x) = (a_k(x) - b_k(x)) (x 0 + L / 2)^{k - 1}`,
for EVERY `C²` test `φ` supported in `Q_L`:
`|∫_{Q_L} W(foldCoord0 L z) φ(z) dz| ≤
  partialDataPolyStabConst L M_a M_da N k * (log(1/δ)) ^ (-(2/5)) * ‖φ‖_{H¹(Q_L)}`! -/
theorem partialData_poly_semilinear_folded_Hminus1_stability_3D
    {L M_a M_da δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd : ContDiff ℝ 1 (a k)) (hb_cd : ContDiff ℝ 1 (b k))
    (ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a k) x| ≤ M_da)
    (hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b k) x| ≤ M_da)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_partial : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_face : ∀ x : R3, x 0 = -L / 2 → g x = 0)
      (_hh_face : ∀ x : R3, x 0 = -L / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) :
    let W : R3 → ℝ := fun x => (a k x - b k x) * (x 0 + L / 2) ^ (k - 1)
    |∫ z in boxSetND b3 L, W (foldCoord0 L z) * φ z| ≤
      partialDataPolyStabConst L M_a M_da N k *
        (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro W
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hpe_nn : 0 ≤ polyErrConst L M_a N := polyErrConst_nonneg hMa N
  set M_W : ℝ := 2 * M_a * L ^ (k - 1)
  set M_dW : ℝ := 2 * M_da * L ^ (k - 1) + 2 * M_a * ((k - 1 : ℕ) : ℝ) * L ^ (k - 2)
  set D : ℝ := 16 * (k : ℝ) * ((k : ℝ) + 2) * (Real.pi + L + 1)
  set t₀ : ℝ := max (max D (4 * (k : ℝ) * ((k : ℝ) / polySemilinearRadius L M_a N + 1)))
    (16 * (k : ℝ) * ((k : ℝ) + 2) * (Real.pi + |Real.log L| + 1))
  set K_pd : ℝ := 16 * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
    (Real.sqrt (L ^ 3) + L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))
  set A_ρ : ℝ := 1 + 2 * Real.pi / L + (2 * Real.pi / L + 2) / D
  set C_exp : ℝ := 384 * (k : ℝ) ^ 3 * K_pd * A_ρ / (D ^ (3 / 5 : ℝ) * Real.pi ^ (3 / 2 : ℝ))
  set C_ibp : ℝ := L ^ 4 * M_dW * D ^ (2 / 5 : ℝ) / (2 * Real.pi ^ (5 / 2 : ℝ))
  set C_tail : ℝ := M_W * Real.sqrt (L ^ 3) * D ^ (2 / 5 : ℝ)
  have hMW_nn : 0 ≤ M_W := by dsimp only [M_W]; positivity
  have hMdW_nn : 0 ≤ M_dW := by dsimp only [M_dW]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hK_nn : 0 ≤ K_pd := by dsimp only [K_pd]; positivity
  have hA_pos : 0 < A_ρ := by dsimp only [A_ρ]; positivity
  have hW_cd : ContDiff ℝ 1 W := (ha_cd.sub hb_cd).mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add contDiff_const).pow (k - 1))
  have hW_cont : Continuous W := hW_cd.continuous
  have hW_bd : ∀ x ∈ closedBox3 L, |W x| ≤ M_W := fun x hx => by
    have h0 := pdss_mem_closedBox3_coord hx 0
    have hs_nn : 0 ≤ x 0 + L / 2 := by linarith [h0.1]
    have hs_le : x 0 + L / 2 ≤ L := by linarith [h0.2]
    have hdiff : |a k x - b k x| ≤ 2 * M_a :=
      (abs_sub _ _).trans (by linarith [ha_b k hk_mem x hx, hb_b k hk_mem x hx])
    dsimp only [W, M_W]; rw [abs_mul, abs_pow, abs_of_nonneg hs_nn]
    exact mul_le_mul hdiff (pow_le_pow_left₀ hs_nn hs_le (k - 1)) (by positivity) (by positivity)
  have hfold_mem : ∀ z ∈ closedBox3 L, foldCoord0 L z ∈ closedBox3 L := fun z hz =>
    pdss_mem_closedBox3_of_coord fun j => by
      have hj := pdss_mem_closedBox3_coord hz j
      fin_cases j
      · change -L / 2 ≤ |2 * z 0| - L / 2 ∧ |2 * z 0| - L / 2 ≤ L / 2
        change -L / 2 ≤ z 0 ∧ z 0 ≤ L / 2 at hj
        have h0 : |z 0| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
        have h2z : |2 * z 0| ≤ L := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
        constructor <;> linarith [abs_nonneg (2 * z 0)]
      · change -L / 2 ≤ z 1 ∧ z 1 ≤ L / 2; exact hj
      · change -L / 2 ≤ z 2 ∧ z 2 ≤ L / 2; exact hj
  have hWfold_bd : ∀ z ∈ closedBox3 L, |W (foldCoord0 L z)| ≤ M_W := fun z hz =>
    hW_bd (foldCoord0 L z) (hfold_mem z hz)
  have hW_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 W x| ≤ M_dW := fun x hx => by
    have h0 := pdss_mem_closedBox3_coord hx 0
    have hs_nn : 0 ≤ x 0 + L / 2 := by linarith [h0.1]
    have hs_le : x 0 + L / 2 ≤ L := by linarith [h0.2]
    have hpow_cd : ContDiff ℝ 1 (fun y : R3 => (y 0 + L / 2) ^ (k - 1)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add contDiff_const).pow (k - 1)
    have hd_sub : dirDerivR b3 0 (fun y => a k y - b k y) x =
        dirDerivR b3 0 (a k) x - dirDerivR b3 0 (b k) x := by
      unfold dirDerivR
      have hfdeq : fderiv ℝ (fun y => a k y - b k y) x = fderiv ℝ (a k) x - fderiv ℝ (b k) x :=
        ((ha_cd.differentiable (by norm_num) x).hasFDerivAt.sub
          (hb_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
      rw [hfdeq]; simp
    have hd_pow : dirDerivR b3 0 (fun y : R3 => (y 0 + L / 2) ^ (k - 1)) x =
        ((k - 1 : ℕ) : ℝ) * (x 0 + L / 2) ^ (k - 2) := by
      unfold dirDerivR
      have hlin : HasFDerivAt (fun y : R3 => y 0 + L / 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
        simpa using
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const (L / 2)
      have hfd := (hasDerivAt_pow (k - 1) (x 0 + L / 2)).comp_hasFDerivAt x hlin
      have hfdeq : fderiv ℝ (fun y : R3 => (y 0 + L / 2) ^ (k - 1)) x =
          (((k - 1 : ℕ) : ℝ) * (x 0 + L / 2) ^ (k - 1 - 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := hfd.fderiv
      rw [hfdeq]
      simp only [smul_apply, smul_eq_mul]
      change ((k - 1 : ℕ) : ℝ) * (x 0 + L / 2) ^ (k - 1 - 1) * (b3 0) 0 = _
      have hsub2 : k - 1 - 1 = k - 2 := by omega
      rw [hsub2]; simp [b3, EuclideanSpace.basisFun_apply]
    have hprod := pdss_dirDerivR_mul (ha_cd.sub hb_cd) hpow_cd 0 x
    have hWeq : W = fun y => (a k y - b k y) * (y 0 + L / 2) ^ (k - 1) := rfl
    rw [hWeq, hprod, hd_sub, hd_pow]
    have h1 : |(dirDerivR b3 0 (a k) x - dirDerivR b3 0 (b k) x) * (x 0 + L / 2) ^ (k - 1)| ≤
        2 * M_da * L ^ (k - 1) := by
      rw [abs_mul, abs_pow, abs_of_nonneg hs_nn]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [ha_db x hx, hb_db x hx]))
        (pow_le_pow_left₀ hs_nn hs_le (k - 1)) (by positivity) (by positivity)
    have h2 : |(a k x - b k x) * (((k - 1 : ℕ) : ℝ) * (x 0 + L / 2) ^ (k - 2))| ≤
        2 * M_a * ((k - 1 : ℕ) : ℝ) * L ^ (k - 2) := by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_of_nonneg hs_nn]
      have hdiff : |a k x - b k x| ≤ 2 * M_a :=
        (abs_sub _ _).trans (by linarith [ha_b k hk_mem x hx, hb_b k hk_mem x hx])
      have hp : ((k - 1 : ℕ) : ℝ) * (x 0 + L / 2) ^ (k - 2) ≤
          ((k - 1 : ℕ) : ℝ) * L ^ (k - 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hs_le (k - 2)) (Nat.cast_nonneg _)
      calc |a k x - b k x| * (((k - 1 : ℕ) : ℝ) * (x 0 + L / 2) ^ (k - 2))
          ≤ (2 * M_a) * (((k - 1 : ℕ) : ℝ) * L ^ (k - 2)) :=
            mul_le_mul hdiff hp (by positivity) (by positivity)
        _ = _ := by ring
    exact (abs_add_le _ _).trans (by dsimp only [M_dW]; linarith)
  set t : ℝ := Real.log (1 / δ)
  have ht_ge_one : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  have hC_def : partialDataPolyStabConst L M_a M_da N k =
      max (C_exp + C_ibp + C_tail) (M_W * Real.sqrt (L ^ 3) * (max t₀ 1) ^ (2 / 5 : ℝ)) := rfl
  rw [hC_def]
  by_cases ht_big : t₀ ≤ t
  · -- Asymptotic regime `t ≥ t₀`: set `R_cut = (t / D)^{2/5}`, `m = ⌈t / D⌉₊`, `ε = exp(-t/(2k))`!
    have hD_le_t : D ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht_big)
    have hu_ge1 : 1 ≤ t / D := (one_le_div hD_pos).mpr hD_le_t
    set R_cut : ℝ := (t / D) ^ (2 / 5 : ℝ)
    have hR_pos : 0 < R_cut := Real.rpow_pos_of_pos (div_pos ht_pos hD_pos) _
    have hR_le_u : R_cut ≤ t / D := by
      calc (t / D) ^ (2 / 5 : ℝ) ≤ (t / D) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
        _ = t / D := Real.rpow_one _
    set m : ℕ := Nat.ceil (t / D)
    have hm_ge_u : t / D ≤ (m : ℝ) := Nat.le_ceil (t / D)
    have hm_pos_nat : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      rw [hm0, Nat.cast_zero] at hm_ge_u; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hm_le : (m : ℝ) ≤ t / D + 1 := by
      have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ t / D); linarith
    set ω : ℝ := 2 * Real.pi * (m : ℝ) / L
    set ε : ℝ := Real.exp (-t / (2 * (k : ℝ)))
    have hε_pos : 0 < ε := Real.exp_pos _
    have hρ_bound : ∀ (ξ : R3), ‖ξ‖ ≤ R_cut → ∀ (t' : ℝ), |t'| ≤ max ω R_cut →
        let ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
        let ρ : ℝ := Real.sqrt ((t' / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2)
        1 + 2 * ρ ≤ A_ρ * t ∧
        max L (Real.exp (ρ * (Real.sqrt 3 * L / 2))) ≤
          Real.exp (t / (4 * (k : ℝ) * ((k : ℝ) + 2))) := fun ξ hξ t' ht' =>
      pdss_rho_bounds hL ht_ge_one hD_pos hk_pos rfl ((le_max_right _ _).trans ht_big)
        hR_pos hR_le_u hm_le rfl hξ ht'
    set ε_exp : ℝ := K_pd * (A_ρ * t) * Real.exp (-t / (4 * (k : ℝ)))
    set ε_ibp : ℝ := L ^ 4 * M_dW / (2 * Real.pi * (m : ℝ))
    set ε_R : ℝ := ε_exp + ε_ibp
    have hεR_nn : 0 ≤ ε_R := by dsimp only [ε_R, ε_exp, ε_ibp]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun z => W (foldCoord0 L z)) ξ‖ ≤ ε_R := by
      intro ξ hξ
      set ξ' : R3 := WithLp.toLp 2 ![0, ξ 1, ξ 2]
      have hξ'0 : ξ' 0 = 0 := by simp [ξ']
      have hone_sub_bd : ∀ (t' : ℝ), |t'| ≤ max ω R_cut →
          ‖∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos (t' * (x 0 + L / 2)) : ℂ) *
              Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))‖ ≤ ε_exp / 2 := by
        intro t' ht'
        set ρ : ℝ := Real.sqrt ((t' / 2) ^ 2 + (‖ξ'‖ / 2) ^ 2)
        set B : ℝ := max L (Real.exp (ρ * (Real.sqrt 3 * L / 2)))
        have ⟨h12ρ, hB_le⟩ := hρ_bound ξ hξ t' ht'
        have hB_pos : 0 < B := lt_of_lt_of_le hL (le_max_left _ _)
        have hB_le_4k : B ≤ Real.exp (t / (4 * (k : ℝ))) :=
          hB_le.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ht_pos.le (by positivity)
            (le_mul_of_one_le_right (by positivity) (by linarith [hk_pos]))))
        have hsmall : ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N := by
          have hr_pos := polySemilinearRadius_pos (L := L) hMa N
          have h1 : ε * B ≤ Real.exp (-t / (4 * (k : ℝ))) := by
            calc ε * B ≤ Real.exp (-t / (2 * (k : ℝ))) * Real.exp (t / (4 * (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left hB_le_4k hε_pos.le
              _ = Real.exp (-t / (4 * (k : ℝ))) := by
                  rw [← Real.exp_add]; congr 1; ring
          have ht_r : 4 * (k : ℝ) * ((k : ℝ) / polySemilinearRadius L M_a N + 1) ≤ t :=
            (le_max_right _ _).trans ((le_max_left _ _).trans ht_big)
          have h2 : (k : ℝ) / polySemilinearRadius L M_a N ≤ Real.exp (t / (4 * (k : ℝ))) := by
            have hlin : (k : ℝ) / polySemilinearRadius L M_a N + 1 ≤ t / (4 * (k : ℝ)) := by
              rw [le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ))]; linarith
            linarith [Real.add_one_le_exp (t / (4 * (k : ℝ)))]
          have h3 : (k : ℝ) * Real.exp (-t / (4 * (k : ℝ))) ≤ polySemilinearRadius L M_a N := by
            rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            have := (div_le_iff₀ hr_pos).mp h2
            linarith
          calc ε * (k : ℝ) * B = (k : ℝ) * (ε * B) := by ring
            _ ≤ (k : ℝ) * Real.exp (-t / (4 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 hk_pos.le
            _ ≤ polySemilinearRadius L M_a N := h3
        have hraw := partialData_one_sub_cos_fourier_bound hL hMa hε_pos hδ_pos.le hk2 hkN
          ha_c hb_c ha_b hb_b hagree hDtN_partial hξ'0 t' hsmall
        have hδ_eq : δ = Real.exp (-t) := by
          dsimp only [t]; rw [Real.log_div one_ne_zero hδ_pos.ne', Real.log_one, zero_sub,
            neg_neg, Real.exp_log hδ_pos]
        have hε_pow : ε ^ k = Real.exp (-t / 2) := by
          dsimp only [ε]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
        have hB_pow : B ^ (k + 2) ≤ Real.exp (t / (4 * (k : ℝ))) := by
          calc B ^ (k + 2) ≤ (Real.exp (t / (4 * (k : ℝ) * ((k : ℝ) + 2)))) ^ (k + 2) :=
                pow_le_pow_left₀ hB_pos.le hB_le (k + 2)
            _ = Real.exp (t / (4 * (k : ℝ))) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast
                field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]
        have hterm1 : ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) *
              (δ * (Real.sqrt (L ^ 3) * (1 + 2 * ρ) * B)) ≤
            ((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) * (A_ρ * t) *
              Real.exp (-t / (4 * (k : ℝ))) := by
          have hde : δ / ε ^ k * B ≤ Real.exp (-t / (4 * (k : ℝ))) := by
            rw [hδ_eq, hε_pow, ← Real.exp_sub]
            calc Real.exp (-t - -t / 2) * B
                ≤ Real.exp (-t - -t / 2) * Real.exp (t / (4 * (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left hB_le_4k (Real.exp_pos _).le
              _ = Real.exp (-t / 2 + t / (4 * (k : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-t / (4 * (k : ℝ))) := by
                  apply Real.exp_le_exp.mpr
                  have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                  have hdiv : t / (4 * (k : ℝ)) ≤ t / 8 :=
                    div_le_div_of_nonneg_left ht_pos.le (by norm_num) (by linarith)
                  rw [neg_div, neg_div]; linarith [hdiv]
          have h1 : ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) *
                (δ * (Real.sqrt (L ^ 3) * (1 + 2 * ρ) * B)) =
              ((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) *
                ((1 + 2 * ρ) * (δ / ε ^ k * B)) := by ring
          rw [h1]
          have hm := mul_le_mul h12ρ hde (by positivity) (by positivity)
          have hle := mul_le_mul_of_nonneg_left hm
            (by positivity : 0 ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3))
          linarith
        have hterm2 : ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
              (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε ≤
            ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
              (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) * (A_ρ * t) *
              Real.exp (-t / (4 * (k : ℝ))) := by
          have hBε : B ^ (k + 2) * ε ≤ Real.exp (-t / (4 * (k : ℝ))) := by
            calc B ^ (k + 2) * ε
                ≤ Real.exp (t / (4 * (k : ℝ))) * Real.exp (-t / (2 * (k : ℝ))) :=
                  mul_le_mul_of_nonneg_right hB_pow hε_pos.le
              _ = Real.exp (-t / (4 * (k : ℝ))) := by
                  rw [← Real.exp_add]; congr 1; ring
          have hAt_ge1 : 1 ≤ A_ρ * t := by
            have hA_ge1 : 1 ≤ A_ρ := by
              dsimp only [A_ρ]
              have hnn : 0 ≤ 2 * Real.pi / L + (2 * Real.pi / L + 2) / D := by positivity
              linarith [hnn]
            exact one_le_mul_of_one_le_of_one_le hA_ge1 ht_ge_one
          have hrew : L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1) * ε =
              L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1) * (B ^ (k + 2) * ε) := by
            rw [mul_pow]; ring
          have hstep := mul_le_mul hAt_ge1 hBε (by positivity) (by positivity)
          have hle := mul_le_mul_of_nonneg_left hstep
            (by positivity : 0 ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
              (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)))
          calc ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
                (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε
              = ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
                  (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
                  (1 * (B ^ (k + 2) * ε)) := by rw [one_mul, mul_assoc, hrew]; ring
            _ ≤ _ := by linarith
        have hsum_eq : 8 * (((2 : ℝ) ^ k / (k.factorial : ℝ)) * Real.sqrt (L ^ 3) * (A_ρ * t) *
              Real.exp (-t / (4 * (k : ℝ))) +
            ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
              (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) * (A_ρ * t) *
              Real.exp (-t / (4 * (k : ℝ)))) = ε_exp / 2 := by
          dsimp only [ε_exp, K_pd]; ring
        exact hraw.trans (by linarith)
      -- Combine `t' = ω`, `t' = ξ 0 / 2`, and the zero-boundary-term IBP bound at `ω`:
      have hbf : boxFourier3D L (fun z => W (foldCoord0 L z)) ξ =
          ∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) :=
        boxFourier3D_foldCoord0_eq hL hW_cont ξ
      rw [hbf]
      have hω_le : |ω| ≤ max ω R_cut := by
        rw [abs_of_nonneg (by dsimp only [ω]; positivity)]; exact le_max_left _ _
      have hξ0_le : |ξ 0 / 2| ≤ max ω R_cut := by
        have h0 : |ξ 0| ≤ ‖ξ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
        rw [abs_div, abs_two]
        exact (by linarith [h0, hξ, hR_pos] : |ξ 0| / 2 ≤ R_cut).trans (le_max_right _ _)
      have hb1 := hone_sub_bd ω hω_le
      have hb2 := hone_sub_bd (ξ 0 / 2) hξ0_le
      have hb3 := boxIntegral_mul_cos_two_pi_m_le hL hMdW_nn hW_cd hW_db hξ'0 hm_pos_nat
      have hpt : ∀ x : R3,
          ((W x : ℝ) : ℂ) * (Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) =
          ((W x : ℝ) : ℂ) * (1 - Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) -
          ((W x : ℝ) : ℂ) * (1 - Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) +
          ((W x : ℝ) : ℂ) * (Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) := fun x => by ring
      have hc_osc : ∀ (t' : ℝ), Continuous (fun x : R3 =>
          ((W x : ℝ) : ℂ) * (1 - Real.cos (t' * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) := fun t' =>
        ((Complex.continuous_ofReal.comp hW_cont).mul (continuous_const.sub
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
            (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
              continuous_const)))))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
      have hc_cos : Continuous (fun x : R3 =>
          ((W x : ℝ) : ℂ) * (Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
        ((Complex.continuous_ofReal.comp hW_cont).mul (Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp (continuous_const.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
              continuous_const))))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
      have hi1 := integrableOn_boxSetND_of_continuousC b3 L (hc_osc ω)
      have hi2 := integrableOn_boxSetND_of_continuousC b3 L (hc_osc (ξ 0 / 2))
      have hi3 := integrableOn_boxSetND_of_continuousC b3 L hc_cos
      have hi12 : IntegrableOn (fun x =>
          ((W x : ℝ) : ℂ) * (1 - Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) -
          ((W x : ℝ) : ℂ) * (1 - Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) (boxSetND b3 L) volume := hi1.sub hi2
      simp_rw [hpt]
      rw [integral_add hi12 hi3, integral_sub hi1 hi2]
      have htri1 := norm_add_le
        ((∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) -
          (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ))))
        (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)))
      have htri2 := norm_sub_le
        (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos (ω * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)))
        (∫ x in boxSetND b3 L, ((W x : ℝ) : ℂ) * (1 - Real.cos ((ξ 0 / 2) * (x 0 + L / 2)) : ℂ) *
            Complex.exp (-Complex.I * (⟪ξ', x⟫_ℝ : ℂ)))
      dsimp only [ε_R, ε_ibp, ω] at hb1 hb2 hb3 ⊢
      linarith
    have hlow_neg : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (W ∘ foldCoord0 L) (-ξ)‖ ≤ ε_R := fun ξ hξ =>
      hlow (-ξ) (by rwa [norm_neg])
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL hMW_nn hR_pos hεR_nn
      (hW_cont.comp (continuous_foldCoord0 L)) hWfold_bd hlow_neg hφ hφ_supp
    have hcomb1 : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + M_W * Real.sqrt (L ^ 3) / R_cut ≤
        (C_exp + C_ibp + C_tail) * t ^ (-(2 / 5 : ℝ)) :=
      pdss_asymptotic_rate_combine hL ht_ge_one hD_pos hK_nn hA_pos hMW_nn hMdW_nn
        hk_pos_nat hm_pos hm_ge_u rfl
    have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + M_W * Real.sqrt (L ^ 3) / R_cut ≤
        max (C_exp + C_ibp + C_tail) (M_W * Real.sqrt (L ^ 3) * (max t₀ 1) ^ (2 / 5 : ℝ)) *
          t ^ (-(2 / 5 : ℝ)) :=
      hcomb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos ht_pos _).le)
    exact hstab.trans (mul_le_mul_of_nonneg_right hcomb hφ_norm_nn)
  · -- Pre-asymptotic regime `1 ≤ t < t₀`: direct Cauchy-Schwarz on `Q_L`!
    push Not at ht_big
    have hcs_raw := sq_integral_mul_le_boxSetND b3 L (f := fun _ => (1 : ℝ)) continuous_const
      hφ.continuous.abs
    have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) = L ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    simp only [one_mul, one_pow, hvol, sq_abs] at hcs_raw
    have hφ_L1 : ∫ x in boxSetND b3 L, |φ x| ≤
        Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      have hφ_L2 : ∫ x in boxSetND b3 L, φ x ^ 2 ≤
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ^ 2 := by
        rw [h1_norm_sq_eq L (embH1 L hL φ (hφ.of_le (by norm_num))),
          h1ValNormSq_embH1 hL (hφ.of_le (by norm_num))]
        unfold h1GradNormSq
        linarith [sq_nonneg ‖h1GradLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖]
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, |φ x| :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => abs_nonneg _
      have hsq : (∫ x in boxSetND b3 L, |φ x|) ^ 2 ≤
          (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hcs_raw.trans (mul_le_mul_of_nonneg_left hφ_L2 (by positivity))
      calc ∫ x in boxSetND b3 L, |φ x|
          = Real.sqrt ((∫ x in boxSetND b3 L, |φ x|) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = _ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hφ_norm_nn)
    have hdirect : |∫ z in boxSetND b3 L, W (foldCoord0 L z) * φ z| ≤
        M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      calc |∫ z in boxSetND b3 L, W (foldCoord0 L z) * φ z|
          ≤ ∫ z in boxSetND b3 L, |W (foldCoord0 L z) * φ z| := abs_integral_le_integral_abs
        _ ≤ ∫ z in boxSetND b3 L, M_W * |φ z| :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR b3 L
                ((hW_cont.comp (continuous_foldCoord0 L)).mul hφ.continuous).abs)
              (integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul hφ.continuous.abs))
              (measurableSet_boxSetND b3 L)
              (fun z hz => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (hWfold_bd z (boxSetND_subset_closedBox3 L hz)) (abs_nonneg _))
        _ = M_W * ∫ z in boxSetND b3 L, |φ z| := integral_const_mul _ _
        _ ≤ M_W * (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
            mul_le_mul_of_nonneg_left hφ_L1 hMW_nn
        _ = _ := by ring
    have ht_le : t ≤ max t₀ 1 := le_trans ht_big.le (le_max_left _ _)
    have h1_le : 1 ≤ (max t₀ 1) ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ)) := by
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos ht_pos _)]
      exact Real.rpow_le_rpow ht_pos.le ht_le (by norm_num)
    have hC_ge : M_W * Real.sqrt (L ^ 3) ≤
        max (C_exp + C_ibp + C_tail) (M_W * Real.sqrt (L ^ 3) * (max t₀ 1) ^ (2 / 5 : ℝ)) *
          t ^ (-(2 / 5 : ℝ)) := by
      calc M_W * Real.sqrt (L ^ 3)
          = M_W * Real.sqrt (L ^ 3) * 1 := (mul_one _).symm
        _ ≤ M_W * Real.sqrt (L ^ 3) * ((max t₀ 1) ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (M_W * Real.sqrt (L ^ 3) * (max t₀ 1) ^ (2 / 5 : ℝ)) * t ^ (-(2 / 5 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos ht_pos _).le
    exact hdirect.trans (mul_le_mul_of_nonneg_right hC_ge hφ_norm_nn)

/-! ### Section 5: Unweighted Interior `H⁻¹(Q_L)` Stability and Concrete Degree-3 Witness -/

/-- Unfolding pullback of an interior test function `φ` (vanishing for `x 0 ≤ -L / 2 + η`) to the
half-cube `z 0 ∈ (η / 2, L / 2)`:
`unfoldTest L η k φ z = 2 * φ (2 z 0 - L / 2, z 1, z 2) / (2 z 0)^{k - 1}` for `z 0 > η / 4` and
`0` otherwise. Satisfies `∫ W(foldCoord0 L z) unfoldTest L η k φ z = ∫ (a_k - b_k) φ`. -/
noncomputable def unfoldTest (L η : ℝ) (k : ℕ) (φ : R3 → ℝ) (z : R3) : ℝ :=
  if η / 4 < z 0 then
    2 * φ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]) / (2 * z 0) ^ (k - 1)
  else 0

private lemma pdss_continuous_boxPoint_coord (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 0 t y) := by
  have hfun : (fun t : ℝ => boxPoint b3 0 t y) = fun t => boxPoint b3 0 0 y + t • b3 0 :=
    funext fun t => boxPoint_eq_add_smul b3 0 t y
  rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma pdss_boxPoint_coord0 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 0 = t := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 t y

private lemma pdss_boxPoint_coord1 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 1 = y 0 := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 0

private lemma pdss_boxPoint_coord2 (t : ℝ) (y : Fin 2 → ℝ) : (boxPoint b3 0 t y) 2 = y 1 := by
  simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 t y 1

private lemma pdss_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) := by
  have hC := integral_boxSetND_eq_iterated b3 hL j (Complex.continuous_ofReal.comp hf)
  have hL_eq : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) := integral_ofReal
  have hR_eq : (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2),
        ((f (boxPoint b3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) := by
    have hin : ∀ y : Fin 2 → ℝ,
        (∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 j t y) : ℝ) : ℂ)) =
          ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) := fun _ =>
      intervalIntegral.integral_ofReal
    simp_rw [hin]; exact integral_ofReal
  exact Complex.ofReal_injective (hL_eq.symm.trans (hC.trans hR_eq))

private lemma contDiff_unfoldCoordMap (L : ℝ) :
    ContDiff ℝ 2 (fun z : R3 => (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2] : R3)) := by
  have hL_lin : ContDiff ℝ 2 (fun z : R3 =>
      (2 * z 0) • b3 0 + z 1 • b3 1 + z 2 • b3 2 + (-L / 2) • b3 0) :=
    (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul
        contDiff_const).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).smul contDiff_const)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).smul contDiff_const) |>.add
      contDiff_const
  have heq : (fun z : R3 =>
      (2 * z 0) • b3 0 + z 1 • b3 1 + z 2 • b3 2 + (-L / 2) • b3 0) =
      fun z : R3 => (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2] : R3) := by
    ext z j; fin_cases j
    · simp [b3, EuclideanSpace.basisFun_apply]; ring
    · simp [b3, EuclideanSpace.basisFun_apply]
    · simp [b3, EuclideanSpace.basisFun_apply]
  rwa [← heq]

private lemma contDiff_unfoldTest {L η : ℝ} (hη : 0 < η) (k : ℕ) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ContDiff ℝ 2 (unfoldTest L η k φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : η / 3 < z 0
  · have hopen : IsOpen {w : R3 | η / 4 < w 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hmem : z ∈ {w : R3 | η / 4 < w 0} := by change η / 4 < z 0; linarith
    have hev : unfoldTest L η k φ =ᶠ[𝓝 z]
        fun w : R3 => 2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2]) / (2 * w 0) ^ (k - 1) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
        have hw' : η / 4 < w 0 := hw
        simp only [unfoldTest, hw', ↓reduceIte]
    have hnum : ContDiffAt ℝ 2 (fun w : R3 =>
        2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2])) z :=
      (contDiff_const.mul (hφ.comp (contDiff_unfoldCoordMap L))).contDiffAt
    have hden : ContDiffAt ℝ 2 (fun w : R3 => (2 * w 0) ^ (k - 1)) z :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).pow
        (k - 1)).contDiffAt
    have hne : (2 * z 0) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by linarith)
    exact (hnum.div hden hne).congr_of_eventuallyEq hev
  · have hopen : IsOpen {w : R3 | w 0 < η / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
    have hmem : z ∈ {w : R3 | w 0 < η / 2} := by change z 0 < η / 2; linarith
    have hev : unfoldTest L η k φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
        have hw' : w 0 < η / 2 := hw
        unfold unfoldTest; split_ifs with hgt
        · have h0 : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) 0 ≤ -L / 2 + η := by
            simp; linarith
          rw [hφ_eta _ h0, mul_zero, zero_div]
        · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma unfoldTest_supp {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (k : ℕ) {φ : R3 → ℝ}
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (_hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ∀ z : R3, z ∉ boxSetND b3 L → unfoldTest L η k φ z = 0 := by
  intro z hz
  unfold unfoldTest; split_ifs with hgt
  · set x : R3 := WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]
    by_cases hx : x ∈ boxSetND b3 L
    · exfalso; apply hz; intro j
      have hj := hx j; rw [Set.mem_Ioc, sl_inner_b3] at hj ⊢
      fin_cases j
      · change -L / 2 < z 0 ∧ z 0 ≤ L / 2
        change -L / 2 < x 0 ∧ x 0 ≤ L / 2 at hj
        simp only [x, Matrix.cons_val_zero] at hj
        constructor <;> linarith
      · change -L / 2 < z 1 ∧ z 1 ≤ L / 2
        change -L / 2 < x 1 ∧ x 1 ≤ L / 2 at hj
        simpa [x] using hj
      · change -L / 2 < z 2 ∧ z 2 ≤ L / 2
        change -L / 2 < x 2 ∧ x 2 ≤ L / 2 at hj
        simpa [x] using hj
    · rw [hφ_supp x hx, mul_zero, zero_div]
  · rfl

private lemma integral_foldCoord0_mul_unfoldTest_eq {L η : ℝ} (hL : 0 < L) (hη : 0 < η)
    {k : ℕ} {g φ : R3 → ℝ} (hg : Continuous g) (hφ : ContDiff ℝ 2 φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let W : R3 → ℝ := fun x => g x * (x 0 + L / 2) ^ (k - 1)
    ∫ z in boxSetND b3 L, W (foldCoord0 L z) * unfoldTest L η k φ z =
      ∫ x in boxSetND b3 L, g x * φ x := by
  intro W
  have hψ_cd := contDiff_unfoldTest hη k hφ hφ_eta
  have hW_c : Continuous W := hg.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const).pow (k - 1))
  have hlhs_c : Continuous (fun z : R3 => W (foldCoord0 L z) * unfoldTest L η k φ z) :=
    (hW_c.comp (continuous_foldCoord0 L)).mul hψ_cd.continuous
  have hrhs_c : Continuous (fun x : R3 => g x * φ x) := hg.mul hφ.continuous
  rw [pdss_integral_boxSetND_eq_iterated_real hL 0 hlhs_c,
    pdss_integral_boxSetND_eq_iterated_real hL 0 hrhs_c]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have h_ic : Continuous (fun t : ℝ =>
      W (foldCoord0 L (boxPoint b3 0 t y)) * unfoldTest L η k φ (boxPoint b3 0 t y)) :=
    hlhs_c.comp (pdss_continuous_boxPoint_coord y)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (a := -L / 2) (b := 0) (c := L / 2)
    (h_ic.intervalIntegrable _ _) (h_ic.intervalIntegrable _ _)]
  have hzero_neg : ∫ t in (-L / 2)..0,
      W (foldCoord0 L (boxPoint b3 0 t y)) * unfoldTest L η k φ (boxPoint b3 0 t y) = 0 := by
    calc ∫ t in (-L / 2)..0,
          W (foldCoord0 L (boxPoint b3 0 t y)) * unfoldTest L η k φ (boxPoint b3 0 t y)
        = ∫ _t in (-L / 2)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
          have h0 : (boxPoint b3 0 t y) 0 = t := pdss_boxPoint_coord0 t y
          have hnot : ¬(η / 4 < (boxPoint b3 0 t y) 0) := by rw [h0]; linarith [ht.2]
          simp [unfoldTest, hnot]
      _ = 0 := intervalIntegral.integral_zero
  rw [hzero_neg, zero_add]
  have hcongr_pos : ∫ t in (0 : ℝ)..(L / 2),
      W (foldCoord0 L (boxPoint b3 0 t y)) * unfoldTest L η k φ (boxPoint b3 0 t y) =
      ∫ t in (0 : ℝ)..(L / 2), 2 * (g (boxPoint b3 0 (2 * t - L / 2) y) *
        φ (boxPoint b3 0 (2 * t - L / 2) y)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ L / 2)] at ht
    have h0 : (boxPoint b3 0 t y) 0 = t := pdss_boxPoint_coord0 t y
    have hbp_eq : (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
        (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2] : R3) =
        boxPoint b3 0 (2 * t - L / 2) y := by
      ext j; fin_cases j
      · change 2 * (boxPoint b3 0 t y) 0 - L / 2 = (boxPoint b3 0 (2 * t - L / 2) y) 0
        rw [pdss_boxPoint_coord0, pdss_boxPoint_coord0]
      · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (2 * t - L / 2) y) 1
        rw [pdss_boxPoint_coord1, pdss_boxPoint_coord1]
      · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (2 * t - L / 2) y) 2
        rw [pdss_boxPoint_coord2, pdss_boxPoint_coord2]
    have hfold_eq : foldCoord0 L (boxPoint b3 0 t y) = boxPoint b3 0 (2 * t - L / 2) y := by
      rw [foldCoord0_boxPoint, abs_of_nonneg (by linarith [ht.1])]
    unfold unfoldTest
    split_ifs with hgt
    · rw [hbp_eq, hfold_eq]; dsimp only [W]
      have hcoord : (boxPoint b3 0 (2 * t - L / 2) y) 0 + L / 2 = 2 * t := by
        rw [pdss_boxPoint_coord0]; ring
      have ht_pos : 0 < t := by rw [h0] at hgt; linarith
      have hpow_ne : (2 * t) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by linarith)
      rw [hcoord, h0]; field_simp [hpow_ne]
    · have hle : (boxPoint b3 0 (2 * t - L / 2) y) 0 ≤ -L / 2 + η := by
        rw [h0] at hgt; rw [pdss_boxPoint_coord0]; linarith
      rw [hφ_eta _ hle, mul_zero, mul_zero, mul_zero]
  rw [hcongr_pos, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (f := fun u : ℝ => g (boxPoint b3 0 u y) * φ (boxPoint b3 0 u y))
    (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) (L / 2)
  have hlim1 : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
  have hlim2 : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
  rw [hlim1, hlim2] at hsub
  have hmul : 2 * ∫ t in (0 : ℝ)..(L / 2),
      g (boxPoint b3 0 (2 * t - L / 2) y) * φ (boxPoint b3 0 (2 * t - L / 2) y) =
      2 * ((2 : ℝ)⁻¹ * ∫ u in (-L / 2)..(L / 2),
        g (boxPoint b3 0 u y) * φ (boxPoint b3 0 u y)) := by
    rw [hsub, smul_eq_mul]
  rw [hmul]; ring

private lemma norm_embH1_unfoldTest_le {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (k : ℕ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let ψ := unfoldTest L η k φ
    ‖embH1 L hL ψ ((contDiff_unfoldTest hη k hφ hφ_eta).of_le (by norm_num))‖ ≤
      (4 / η ^ (k - 1) + 4 * (k : ℝ) / η ^ k) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro ψ
  have hψ_cd := contDiff_unfoldTest hη k hφ hφ_eta
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set C_u : ℝ := 4 / η ^ (k - 1) + 4 * (k : ℝ) / η ^ k
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  set Fφ : R3 → ℝ := fun x => φ x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j φ x ^ 2
  have hFφ_nn : ∀ x : R3, 0 ≤ Fφ x := fun x => by
    dsimp only [Fφ]; exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hFφ_zero : ∀ x : R3, x 0 < -L / 2 + η → Fφ x = 0 := fun x hx => by
    have hopen : IsOpen {w : R3 | w 0 < -L / 2 + η} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
    have hmem : x ∈ {w : R3 | w 0 < -L / 2 + η} := hx
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => hφ_eta w (le_of_lt hw)
    have hφx : φ x = 0 := hev.self_of_nhds
    have hfd0 : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    have hdj0 : ∀ j : Fin 3, dirDerivR b3 j φ x = 0 := fun j => by
      unfold dirDerivR; rw [hfd0]; simp
    dsimp only [Fφ]; simp [hφx, hdj0]
  have hpt_sq : ∀ z : R3,
      ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2 ≤
        2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]) := by
    intro z
    set x : R3 := WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2]
    by_cases hz_half : η / 2 ≤ z 0
    · have h2z_ge : η ≤ 2 * z 0 := by linarith
      have h2z_pos : 0 < 2 * z 0 := by linarith
      have hopen : IsOpen {w : R3 | η / 4 < w 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      have hmem : z ∈ {w : R3 | η / 4 < w 0} := by change η / 4 < z 0; linarith
      have hev : ψ =ᶠ[𝓝 z] fun w : R3 =>
          (2 * φ (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2])) * ((2 * w 0) ^ (k - 1))⁻¹ :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
          have hw' : η / 4 < w 0 := hw
          change unfoldTest L η k φ w = _
          unfold unfoldTest; simp only [hw', ↓reduceIte]; rw [div_eq_mul_inv]
      have hval : |ψ z| ≤ (2 / η ^ (k - 1)) * |φ x| := by
        have hgt : η / 4 < z 0 := by linarith
        simp only [ψ, unfoldTest, hgt, ↓reduceIte]
        rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_of_pos h2z_pos]
        calc 2 * |φ x| / (2 * z 0) ^ (k - 1)
            ≤ 2 * |φ x| / η ^ (k - 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ hη.le h2z_ge (k - 1))
          _ = (2 / η ^ (k - 1)) * |φ x| := by ring
      have hM_fd : HasFDerivAt
          (fun w : R3 => (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3))
          (ContinuousLinearMap.id ℝ R3 +
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)) z := by
        have hlin : (fun w : R3 => (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3)) =
            fun w : R3 => (ContinuousLinearMap.id ℝ R3 +
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)) w +
              (-L / 2) • b3 0 := by
          ext w j; fin_cases j
          · simp [b3, EuclideanSpace.basisFun_apply]; ring
          · simp [b3, EuclideanSpace.basisFun_apply]
          · simp [b3, EuclideanSpace.basisFun_apply]
        rw [hlin]
        exact ((ContinuousLinearMap.id ℝ R3 +
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)).hasFDerivAt).add_const _
      have hφM_fd := (hφ1.differentiable (by norm_num) x).hasFDerivAt.comp z hM_fd
      have hnum_fd := hφM_fd.const_mul (2 : ℝ)
      have h0_fd : HasFDerivAt (fun w : R3 => 2 * w 0)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul 2
      have hinv_d : HasDerivAt (fun u : ℝ => (u ^ (k - 1))⁻¹)
          (-(((k - 1 : ℕ) : ℝ) * (2 * z 0) ^ (k - 1 - 1)) / ((2 * z 0) ^ (k - 1)) ^ 2)
          (2 * z 0) :=
        (hasDerivAt_pow (k - 1) (2 * z 0)).inv (pow_ne_zero (k - 1) h2z_pos.ne')
      have hden_inv_fd := hinv_d.comp_hasFDerivAt z h0_fd
      have hψ_fd := (hnum_fd.mul hden_inv_fd).congr_of_eventuallyEq hev
      have hdj : ∀ j : Fin 3, |dirDerivR b3 j ψ z| ≤
          if j = 0 then (4 / η ^ (k - 1)) * |dirDerivR b3 0 φ x| +
              (4 * (k : ℝ) / η ^ k) * |φ x|
          else (2 / η ^ (k - 1)) * |dirDerivR b3 j φ x| := fun j => by
        have hdd : dirDerivR b3 j ψ z = (fderiv ℝ ψ z) (b3 j) := rfl
        rw [hdd, hψ_fd.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          Function.comp_apply]
        have hproj : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (b3 j) =
            if j = 0 then 1 else 0 := by
          change (b3 j) 0 = _
          fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
        rw [hproj]
        by_cases hj : j = 0
        · subst hj; simp only [↓reduceIte, one_smul, mul_one]
          have h2v : (fderiv ℝ φ x) (b3 0 + b3 0) = 2 * dirDerivR b3 0 φ x := by
            rw [map_add]; unfold dirDerivR; ring
          rw [h2v]
          have hfrac : 2 * φ x * (-(((k - 1 : ℕ) : ℝ) * (2 * z 0) ^ (k - 1 - 1)) /
                ((2 * z 0) ^ (k - 1)) ^ 2 * 2) +
              ((2 * z 0) ^ (k - 1))⁻¹ * (2 * (2 * dirDerivR b3 0 φ x)) =
              4 * dirDerivR b3 0 φ x / (2 * z 0) ^ (k - 1) -
              4 * ((k - 1 : ℕ) : ℝ) * φ x / (2 * z 0) ^ k := by
            cases k with
            | zero => simp; ring
            | succ m =>
              cases m with
              | zero => simp; ring
              | succ m' =>
                simp only [Nat.add_sub_cancel]
                field_simp [h2z_pos.ne']
                ring
          rw [hfrac]
          have ha1 : |4 * dirDerivR b3 0 φ x / (2 * z 0) ^ (k - 1)| ≤
              (4 / η ^ (k - 1)) * |dirDerivR b3 0 φ x| := by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow,
              abs_of_pos h2z_pos]
            calc 4 * |dirDerivR b3 0 φ x| / (2 * z 0) ^ (k - 1)
                ≤ 4 * |dirDerivR b3 0 φ x| / η ^ (k - 1) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ hη.le h2z_ge (k - 1))
              _ = _ := by ring
          have ha2 : |4 * ((k - 1 : ℕ) : ℝ) * φ x / (2 * z 0) ^ k| ≤
              (4 * (k : ℝ) / η ^ k) * |φ x| := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              Nat.abs_cast, abs_pow, abs_of_pos h2z_pos]
            have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            calc 4 * ((k - 1 : ℕ) : ℝ) * |φ x| / (2 * z 0) ^ k
                ≤ 4 * (k : ℝ) * |φ x| / (2 * z 0) ^ k :=
                  div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (φ x)]) (by positivity)
              _ ≤ 4 * (k : ℝ) * |φ x| / η ^ k :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ hη.le h2z_ge k)
              _ = _ := by ring
          exact (abs_sub _ _).trans (add_le_add ha1 ha2)
        · simp only [hj, ↓reduceIte, zero_smul, add_zero, mul_zero, zero_add]
          have hfrac : ((2 * z 0) ^ (k - 1))⁻¹ * (2 * (fderiv ℝ φ x) (b3 j)) =
              2 * dirDerivR b3 j φ x / (2 * z 0) ^ (k - 1) := by
            unfold dirDerivR; rw [div_eq_mul_inv]; ring
          rw [hfrac, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_of_pos h2z_pos]
          calc 2 * |dirDerivR b3 j φ x| / (2 * z 0) ^ (k - 1)
              ≤ 2 * |dirDerivR b3 j φ x| / η ^ (k - 1) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ hη.le h2z_ge (k - 1))
            _ = _ := by ring
      have hA_le : 4 / η ^ (k - 1) ≤ C_u := by
        dsimp only [C_u]; linarith [(by positivity : 0 ≤ 4 * (k : ℝ) / η ^ k)]
      have hB_le : 4 * (k : ℝ) / η ^ k ≤ C_u := by
        dsimp only [C_u]; linarith [(by positivity : 0 ≤ 4 / η ^ (k - 1))]
      have h2_le : 2 / η ^ (k - 1) ≤ C_u :=
        (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (by positivity)).trans hA_le
      have hv_sq : ψ z ^ 2 ≤ C_u ^ 2 * φ x ^ 2 := by
        have h1 : |ψ z| ≤ C_u * |φ x| :=
          hval.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs, mul_pow, sq_abs] at this
      have hd0_sq : dirDerivR b3 0 ψ z ^ 2 ≤
          C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 + C_u ^ 2 * φ x ^ 2 := by
        have h0 := hdj 0; simp only [↓reduceIte] at h0
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h0 2
        rw [sq_abs] at hsq
        set A0 : ℝ := 4 / η ^ (k - 1)
        set B0 : ℝ := 4 * (k : ℝ) / η ^ k
        have hA0_nn : 0 ≤ A0 := by dsimp only [A0]; positivity
        have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
        have hAB_eq : A0 + B0 = C_u := rfl
        have hcs : (A0 * |dirDerivR b3 0 φ x| + B0 * |φ x|) ^ 2 ≤
            (A0 + B0) * (A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2) := by
          nlinarith [mul_nonneg (mul_nonneg hA0_nn hB0_nn)
            (sq_nonneg (|dirDerivR b3 0 φ x| - |φ x|))]
        have hAB_le : A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2 ≤
            C_u * |dirDerivR b3 0 φ x| ^ 2 + C_u * |φ x| ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hA_le (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hB_le (sq_nonneg _))
        calc dirDerivR b3 0 ψ z ^ 2
            ≤ C_u * (A0 * |dirDerivR b3 0 φ x| ^ 2 + B0 * |φ x| ^ 2) := by
              rw [← hAB_eq]; exact hsq.trans hcs
          _ ≤ C_u * (C_u * |dirDerivR b3 0 φ x| ^ 2 + C_u * |φ x| ^ 2) :=
              mul_le_mul_of_nonneg_left hAB_le hCu_nn
          _ = C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 + C_u ^ 2 * φ x ^ 2 := by
              rw [sq_abs, sq_abs]; ring
      have hd1_sq : dirDerivR b3 1 ψ z ^ 2 ≤ C_u ^ 2 * dirDerivR b3 1 φ x ^ 2 := by
        have h1 := hdj 1; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h1
        have h2 : |dirDerivR b3 1 ψ z| ≤ C_u * |dirDerivR b3 1 φ x| :=
          h1.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rwa [sq_abs, mul_pow, sq_abs] at this
      have hd2_sq : dirDerivR b3 2 ψ z ^ 2 ≤ C_u ^ 2 * dirDerivR b3 2 φ x ^ 2 := by
        have h1 := hdj 2; simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h1
        have h2 : |dirDerivR b3 2 ψ z| ≤ C_u * |dirDerivR b3 2 φ x| :=
          h1.trans (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
        have := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rwa [sq_abs, mul_pow, sq_abs] at this
      dsimp only [Fφ]; simp only [Fin.sum_univ_three]
      have hnn0 : 0 ≤ C_u ^ 2 * dirDerivR b3 0 φ x ^ 2 := by positivity
      have hnn1 : 0 ≤ C_u ^ 2 * dirDerivR b3 1 φ x ^ 2 := by positivity
      have hnn2 : 0 ≤ C_u ^ 2 * dirDerivR b3 2 φ x ^ 2 := by positivity
      linarith [hv_sq, hd0_sq, hd1_sq, hd2_sq, hnn0, hnn1, hnn2]
    · -- Case `z 0 < η / 2`: `ψ = 0` on open `{w 0 < η / 2}` containing `z`!
      push Not at hz_half
      have hopen : IsOpen {w : R3 | w 0 < η / 2} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
      have hmem : z ∈ {w : R3 | w 0 < η / 2} := hz_half
      have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => by
          have hw' : w 0 < η / 2 := hw
          unfold ψ unfoldTest; split_ifs with hgt
          · have h0 : (WithLp.toLp 2 ![2 * w 0 - L / 2, w 1, w 2] : R3) 0 ≤ -L / 2 + η := by
              simp; linarith
            rw [hφ_eta _ h0, mul_zero, zero_div]
          · rfl
      have hψz : ψ z = 0 := hev.self_of_nhds
      have hfd0 : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
      have hdj0 : ∀ j : Fin 3, dirDerivR b3 j ψ z = 0 := fun j => by
        unfold dirDerivR; rw [hfd0]; simp
      rw [hψz]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hdj0,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (by positivity) (hFφ_nn x)
  -- Integrate `hpt_sq` over `boxSetND b3 L` and apply the 1D Jacobian `2 dz 0 = du`:
  have hsq_int : ∫ z in boxSetND b3 L, (ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2) ≤
      C_u ^ 2 * ∫ x in boxSetND b3 L, Fφ x := by
    have hFφ_c : Continuous Fφ := (hφ1.continuous.pow 2).add (sl_cont_finset_sum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hφ1.continuous_fderiv (by norm_num))).pow 2))
    have hFψ_c : Continuous (fun z : R3 => ψ z ^ 2 + ∑ j : Fin 3, dirDerivR b3 j ψ z ^ 2) :=
      (hψ1.continuous.pow 2).add (sl_cont_finset_sum _ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hψ1.continuous_fderiv (by norm_num))).pow 2))
    have hR_c : Continuous (fun z : R3 =>
        2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * z 0 - L / 2, z 1, z 2])) :=
      continuous_const.mul (hFφ_c.comp (contDiff_unfoldCoordMap L).continuous)
    have hmono := setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hFψ_c)
      (integrableOn_boxSetND_of_continuousR b3 L hR_c) (measurableSet_boxSetND b3 L)
      fun z _ => hpt_sq z
    refine hmono.trans_eq ?_
    rw [pdss_integral_boxSetND_eq_iterated_real hL 0 hR_c,
      pdss_integral_boxSetND_eq_iterated_real hL 0 hFφ_c, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    have hbase_c : Continuous (fun t : ℝ => Fφ (boxPoint b3 0 (2 * t - L / 2) y)) :=
      hFφ_c.comp ((pdss_continuous_boxPoint_coord y).comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have heq_f : ∀ t : ℝ,
        2 * C_u ^ 2 * Fφ (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
          (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2]) =
        2 * C_u ^ 2 * Fφ (boxPoint b3 0 (2 * t - L / 2) y) := fun t => by
      have hbp : (WithLp.toLp 2 ![2 * (boxPoint b3 0 t y) 0 - L / 2,
          (boxPoint b3 0 t y) 1, (boxPoint b3 0 t y) 2] : R3) =
          boxPoint b3 0 (2 * t - L / 2) y := by
        ext j; fin_cases j
        · change 2 * (boxPoint b3 0 t y) 0 - L / 2 = (boxPoint b3 0 (2 * t - L / 2) y) 0
          rw [pdss_boxPoint_coord0, pdss_boxPoint_coord0]
        · change (boxPoint b3 0 t y) 1 = (boxPoint b3 0 (2 * t - L / 2) y) 1
          rw [pdss_boxPoint_coord1, pdss_boxPoint_coord1]
        · change (boxPoint b3 0 t y) 2 = (boxPoint b3 0 (2 * t - L / 2) y) 2
          rw [pdss_boxPoint_coord2, pdss_boxPoint_coord2]
      rw [hbp]
    simp_rw [heq_f]
    rw [intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hbase_c.intervalIntegrable (-L / 2) 0) (hbase_c.intervalIntegrable 0 (L / 2))]
    have hzero : ∫ t in (-L / 2)..0, Fφ (boxPoint b3 0 (2 * t - L / 2) y) = 0 := by
      calc ∫ t in (-L / 2)..0, Fφ (boxPoint b3 0 (2 * t - L / 2) y)
          = ∫ _t in (-L / 2)..0, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by linarith : -L / 2 ≤ 0)] at ht
            refine hFφ_zero _ ?_
            rw [pdss_boxPoint_coord0]; linarith [ht.2]
        _ = 0 := intervalIntegral.integral_zero
    rw [hzero, zero_add]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun u : ℝ => Fφ (boxPoint b3 0 u y))
      (a := (0 : ℝ)) (b := L / 2) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) (L / 2)
    have hlim1 : (2 : ℝ) * 0 - L / 2 = -L / 2 := by ring
    have hlim2 : (2 : ℝ) * (L / 2) - L / 2 = L / 2 := by ring
    rw [hlim1, hlim2] at hsub
    rw [hsub, smul_eq_mul]; ring
  have hnorm_eq : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 1 g),
      ‖embH1 L hL g hg‖ ^ 2 =
        ∫ x in boxSetND b3 L, (g x ^ 2 + ∑ j : Fin 3, dirDerivR b3 j g x ^ 2) := fun g hg => by
    rw [h1_norm_sq_eq L (embH1 L hL g hg), h1ValNormSq_embH1 hL hg, h1GradNormSq_embH1 hL hg]
    have hi1 : IntegrableOn (fun x : R3 => g x ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hg.continuous.pow 2)
    have hgd : ∀ (x : R3) (j : Fin 3), gradVec g x j = dirDerivR b3 j g x := fun x j => by
      simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    simp_rw [hgd]
    have hi2 : IntegrableOn (fun x : R3 => ∑ j : Fin 3, dirDerivR b3 j g x ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (sl_cont_finset_sum _ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hg.continuous_fderiv (by norm_num))).pow 2))
    exact (integral_add hi1 hi2).symm
  have hsq : ‖embH1 L hL ψ hψ1‖ ^ 2 ≤ (C_u * ‖embH1 L hL φ hφ1‖) ^ 2 := by
    rw [mul_pow, hnorm_eq ψ hψ1, hnorm_eq φ hφ1]; exact hsq_int
  calc ‖embH1 L hL ψ hψ1‖ = Real.sqrt (‖embH1 L hL ψ hψ1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C_u * ‖embH1 L hL φ hφ1‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C_u * ‖embH1 L hL φ hφ1‖ := Real.sqrt_sq (mul_nonneg hCu_nn (norm_nonneg _))

/-- **HEADLINE THEOREM 2 (Unweighted Interior `H⁻¹(Q_L)` `O((1 + η^{-k})(log(1/δ))^{-2/5})`
Stability for Local Partial-Data `Γ × Γ` Semilinear Calderón):**
Under the same `C¹` and noisy local partial-data `Γ × Γ` DtN hypotheses as Headline Theorem 1,
for EVERY `η > 0` and EVERY `C²` test `φ` supported in `Q_L` vanishing within distance `η` of the
inaccessible face `Γ₀ = {x 0 = -L / 2}`:
`|∫_{Q_L} (a_k - b_k) φ| ≤
  partialDataPolyStabConst L M_a M_da N k * (4 / η^{k - 1} + 4 k / η^k) *
    (log(1/δ)) ^ (-(2 / 5)) * ‖φ‖_{H¹(Q_L)}`! -/
theorem partialData_poly_semilinear_interior_Hminus1_stability_3D
    {L M_a M_da δ η : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hη : 0 < η)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd : ContDiff ℝ 1 (a k)) (hb_cd : ContDiff ℝ 1 (b k))
    (ha_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a k) x| ≤ M_da)
    (hb_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b k) x| ≤ M_da)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_partial : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_face : ∀ x : R3, x 0 = -L / 2 → g x = 0)
      (_hh_face : ∀ x : R3, x 0 = -L / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    |∫ x in boxSetND b3 L, (a k x - b k x) * φ x| ≤
      partialDataPolyStabConst L M_a M_da N k *
        (4 / η ^ (k - 1) + 4 * (k : ℝ) / η ^ k) *
        (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hψ_cd := contDiff_unfoldTest hη k hφ hφ_eta
  have hψ_supp := unfoldTest_supp hL hη k hφ_supp hφ_eta
  have hint_eq := integral_foldCoord0_mul_unfoldTest_eq hL hη (k := k)
    (g := fun x => a k x - b k x) ((ha_c k hk_mem).sub (hb_c k hk_mem)) hφ hφ_eta
  rw [← hint_eq]
  have hfold := partialData_poly_semilinear_folded_Hminus1_stability_3D hL hMa hMda hδ_pos hδ_le
    hk2 hkN ha_c hb_c ha_b hb_b ha_cd hb_cd ha_db hb_db hagree hDtN_partial hψ_cd hψ_supp
  have hnorm := norm_embH1_unfoldTest_le hL hη k hφ hφ_eta
  have hC_nn : 0 ≤ partialDataPolyStabConst L M_a M_da N k := by
    unfold partialDataPolyStabConst; exact le_max_of_le_right (by positivity)
  have hlog_pos : 0 < Real.log (1 / δ) := by
    have h1 : (1 : ℝ) < 1 / δ := by rw [one_lt_div hδ_pos]; linarith
    exact Real.log_pos h1
  calc |∫ z in boxSetND b3 L,
          ((a k (foldCoord0 L z) - b k (foldCoord0 L z)) *
            (foldCoord0 L z 0 + L / 2) ^ (k - 1)) * unfoldTest L η k φ z|
      ≤ partialDataPolyStabConst L M_a M_da N k * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) *
          ‖embH1 L hL (unfoldTest L η k φ) (hψ_cd.of_le (by norm_num))‖ := hfold
    _ ≤ partialDataPolyStabConst L M_a M_da N k * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) *
          ((4 / η ^ (k - 1) + 4 * (k : ℝ) / η ^ k) *
            ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
        mul_le_mul_of_nonneg_left hnorm
          (mul_nonneg hC_nn (Real.rpow_pos_of_pos hlog_pos _).le)
    _ = _ := by ring

/-- **HEADLINE THEOREM 3 (Concrete Degree-3 `C¹` Local Partial-Data `Γ × Γ` Quantitative Stability
Witness):**
On `Q_1` with `N = 3`, `k = 3`, `M_a = 1`, `M_da = 4`, setting
`w(x) = cos(π x 0)² * cos(π x 1)² * cos(π x 2)²`:
- `a`: `a_2 = w`, `a_3 = w` (`-Δ u + w * (u² + u³) = 0`),
- `b`: `b_2 = w`, `b_3 = 0` (`-Δ u + w * u² = 0`),
satisfy EVERY `C¹` hypothesis of Headline Theorems 1 and 2 (`a_2 = b_2`, `|a_j|, |b_j| ≤ 1`,
`|∂₀ a_3|, |∂₀ b_3| ≤ 4`), and admit a strictly positive local partial-data `Γ × Γ` discrepancy
between `Λ_a` and `Λ_b` tested ONLY on traces and tests vanishing on the inaccessible face
`x 0 = -1 / 2`. -/
theorem concrete_partialData_poly_semilinear_stability_witness_3D :
    let L : ℝ := 1
    let hL : 0 < L := zero_lt_one
    let M_a : ℝ := 1
    let M_da : ℝ := 4
    let w : R3 → ℝ := fun x =>
      (Real.cos (Real.pi * x 0)) ^ 2 * (Real.cos (Real.pi * x 1)) ^ 2 *
        (Real.cos (Real.pi * x 2)) ^ 2
    let a : ℕ → R3 → ℝ := fun j => if j = 2 ∨ j = 3 then w else fun _ => 0
    let b : ℕ → R3 → ℝ := fun j => if j = 2 then w else fun _ => 0
    ∃ (ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j))
      (hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j))
      (ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
      (hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a),
      ContDiff ℝ 1 (a 3) ∧ ContDiff ℝ 1 (b 3) ∧
      (∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a 3) x| ≤ M_da) ∧
      (∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b 3) x| ≤ M_da) ∧
      (∀ j : ℕ, 2 ≤ j → j < 3 → ∀ x ∈ closedBox3 L, a j x = b j x) ∧
      (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
        (_hg_face : ∀ x : R3, x 0 = -L / 2 → g x = 0)
        (_hh_face : ∀ x : R3, x 0 = -L / 2 → h x = 0)
        (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a 3),
        weakPolySemilinearDtN hL zero_le_one 3 ha_c ha_b hg hsm
            (embH1 L hL h (hh.of_le (by norm_num))) ≠
          weakPolySemilinearDtN hL zero_le_one 3 hb_c hb_b hg hsm
            (embH1 L hL h (hh.of_le (by norm_num)))) := by
  intro L hL M_a M_da w a b
  have hcos_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x : R3 => Real.cos (Real.pi * x j)) := fun j =>
    Real.contDiff_cos.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
  have hw_cd : ContDiff ℝ 1 w :=
    (((hcos_cd 0).pow 2).mul ((hcos_cd 1).pow 2)).mul ((hcos_cd 2).pow 2)
  have hw_b : ∀ x : R3, |w x| ≤ 1 := fun x => by
    have hc : ∀ j : Fin 3, (Real.cos (Real.pi * x j)) ^ 2 ≤ 1 := fun j => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (Real.pi * x j)) 2
    dsimp only [w]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul (hc 0) (hc 1) (sq_nonneg _) zero_le_one) (hc 2)
      (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
    dsimp only [a]; split_ifs
    · exact hw_cd.continuous
    · exact continuous_const
  have hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun j _ => by
    dsimp only [b]; split_ifs
    · exact hw_cd.continuous
    · exact continuous_const
  have ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a := fun j _ x _ => by
    dsimp only [a, M_a]; split_ifs
    · exact hw_b x
    · simp
  have hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a := fun j _ x _ => by
    dsimp only [b, M_a]; split_ifs
    · exact hw_b x
    · simp
  have ha3_eq : a 3 = w := by simp [a]
  have hb3_eq : b 3 = fun _ => 0 := by simp [b]
  have ha3_cd : ContDiff ℝ 1 (a 3) := by rw [ha3_eq]; exact hw_cd
  have hb3_cd : ContDiff ℝ 1 (b 3) := by rw [hb3_eq]; exact contDiff_const
  have ha3_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (a 3) x| ≤ M_da := fun x _ => by
    rw [ha3_eq]
    have hdef : w = fun y : R3 =>
        (Real.cos (Real.pi * y 0)) ^ 2 *
          ((Real.cos (Real.pi * y 1)) ^ 2 * (Real.cos (Real.pi * y 2)) ^ 2) := by
      ext y; dsimp only [w]; ring
    have hd1 : dirDerivR b3 0 (fun y : R3 => (Real.cos (Real.pi * y 1)) ^ 2) x = 0 := by
      unfold dirDerivR
      have hp : HasFDerivAt (fun y : R3 => Real.pi * y 1)
          (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul Real.pi
      have hsq := ((hasDerivAt_pow 2 (Real.cos (Real.pi * x 1))).comp_hasFDerivAt x
        ((Real.hasDerivAt_cos (Real.pi * x 1)).comp_hasFDerivAt x hp))
      have hfdeq : fderiv ℝ (fun y : R3 => (Real.cos (Real.pi * y 1)) ^ 2) x = _ := hsq.fderiv
      rw [hfdeq]; simp only [smul_apply, smul_eq_mul]
      change _ * (_ * (_ * (b3 0) 1)) = 0
      simp [b3, EuclideanSpace.basisFun_apply]
    have hd2 : dirDerivR b3 0 (fun y : R3 => (Real.cos (Real.pi * y 2)) ^ 2) x = 0 := by
      unfold dirDerivR
      have hp : HasFDerivAt (fun y : R3 => Real.pi * y 2)
          (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul Real.pi
      have hsq := ((hasDerivAt_pow 2 (Real.cos (Real.pi * x 2))).comp_hasFDerivAt x
        ((Real.hasDerivAt_cos (Real.pi * x 2)).comp_hasFDerivAt x hp))
      have hfdeq : fderiv ℝ (fun y : R3 => (Real.cos (Real.pi * y 2)) ^ 2) x = _ := hsq.fderiv
      rw [hfdeq]; simp only [smul_apply, smul_eq_mul]
      change _ * (_ * (_ * (b3 0) 2)) = 0
      simp [b3, EuclideanSpace.basisFun_apply]
    have hd12 : dirDerivR b3 0 (fun y : R3 =>
        (Real.cos (Real.pi * y 1)) ^ 2 * (Real.cos (Real.pi * y 2)) ^ 2) x = 0 := by
      rw [pdss_dirDerivR_mul ((hcos_cd 1).pow 2) ((hcos_cd 2).pow 2) 0 x, hd1, hd2]; ring
    have hd0 : dirDerivR b3 0 (fun y : R3 => (Real.cos (Real.pi * y 0)) ^ 2) x =
        -Real.pi * Real.sin (2 * (Real.pi * x 0)) := by
      unfold dirDerivR
      have hp : HasFDerivAt (fun y : R3 => Real.pi * y 0)
          (Real.pi • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul Real.pi
      have hsq := ((hasDerivAt_pow 2 (Real.cos (Real.pi * x 0))).comp_hasFDerivAt x
        ((Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x hp))
      have hfdeq : fderiv ℝ (fun y : R3 => (Real.cos (Real.pi * y 0)) ^ 2) x = _ := hsq.fderiv
      rw [hfdeq]; simp only [smul_apply, smul_eq_mul]
      change _ * (_ * (_ * (b3 0) 0)) = _
      simp [b3, EuclideanSpace.basisFun_apply, Real.sin_two_mul]; ring
    rw [hdef, pdss_dirDerivR_mul ((hcos_cd 0).pow 2)
      (((hcos_cd 1).pow 2).mul ((hcos_cd 2).pow 2)) 0 x, hd12, hd0]
    simp only [mul_zero, add_zero, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_pow]
    have hs : |Real.sin (2 * (Real.pi * x 0))| ≤ 1 := Real.abs_sin_le_one _
    have hc1 : |Real.cos (Real.pi * x 1)| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one (Real.pi * x 1); nlinarith [abs_nonneg (Real.cos (Real.pi * x 1))]
    have hc2 : |Real.cos (Real.pi * x 2)| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one (Real.pi * x 2); nlinarith [abs_nonneg (Real.cos (Real.pi * x 2))]
    have h12 : |Real.cos (Real.pi * x 1)| ^ 2 * |Real.cos (Real.pi * x 2)| ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg |Real.cos (Real.pi * x 1)|, sq_nonneg |Real.cos (Real.pi * x 2)|]
    have hps : Real.pi * |Real.sin (2 * (Real.pi * x 0))| ≤ 4 := by
      nlinarith [Real.pi_lt_four, Real.pi_pos]
    calc Real.pi * |Real.sin (2 * (Real.pi * x 0))| *
            (|Real.cos (Real.pi * x 1)| ^ 2 * |Real.cos (Real.pi * x 2)| ^ 2)
        ≤ 4 * 1 := mul_le_mul hps h12 (by positivity) (by norm_num)
      _ = M_da := by dsimp only [M_da]; ring
  have hb3_db : ∀ x ∈ closedBox3 L, |dirDerivR b3 0 (b 3) x| ≤ M_da := fun x _ => by
    rw [hb3_eq]
    have hd0 : dirDerivR b3 0 (fun _ : R3 => (0 : ℝ)) x = 0 := by
      unfold dirDerivR; rw [fderiv_const_apply]; simp
    rw [hd0, abs_zero]; dsimp only [M_da]; norm_num
  have hagree : ∀ j : ℕ, 2 ≤ j → j < 3 → ∀ x ∈ closedBox3 L, a j x = b j x :=
    fun j hj2 hj3 x _ => by
    have hj : j = 2 := by omega
    subst hj; simp [a, b]
  refine ⟨ha_c, hb_c, ha_b, hb_b, ha3_cd, hb3_cd, ha3_db, hb3_db, hagree, ?_⟩
  by_contra hall
  push Not at hall
  have hDtN_p : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_ : ∀ x : R3, x 0 = -L / 2 → g x = 0) (_ : ∀ x : R3, x 0 = -L / 2 → h x = 0)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a 3),
      weakPolySemilinearDtN hL zero_le_one 3 ha_c ha_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL zero_le_one 3 hb_c hb_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgf hhf hsm => hall g h hg hh hgf hhf hsm
  have huniq := partialData_poly_semilinear_simultaneous_uniqueness_3D hL zero_le_one 3
    ha_c hb_c ha_b hb_b hDtN_p 3 (by decide)
  have h0_mem : (0 : R3) ∈ closedBox3 L :=
    boxSetND_subset_closedBox3 L (fun j => by simp [b3, L]; norm_num)
  have h0_eq := huniq 0 h0_mem
  have hw0 : w 0 = 1 := by simp [w]
  simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
