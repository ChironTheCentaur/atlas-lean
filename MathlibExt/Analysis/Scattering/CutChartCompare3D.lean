/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrameVariationSob3D
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Comparing box charts on cut functions (rung 4f, v6 ruling 2, parts (i) and (ii))

Box `j` carries two charts: the linearised one `Z = ((x - x_j)/x_j², (y - y_j)/x_j)` and the
`X = 1/x` one. On functions supported where the change of chart `Ψ` is a near-identity
diffeomorphism (`supp χ̃_j ⊆ {x ≥ x_j/2}`), norms and integral operators move between the charts
by one change of variables (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`):

* (i) `lintegral_sq_image_le`, `le_lintegral_sq_image`: `L²` norms change by the Jacobian bounds;
  `lintegral_h1Dens_comp_le`: the `H¹` density `|v|² + α Σ_k |∂_k v|²` pulls back with factor
  `(1 + 2ε)² / J_lo` when the columns of `DΨ` are `ε`-close to `±e_k`.
* (ii) `integral_kernel_image`: an integral operator with ANY kernel `K`, applied to a function
  supported in `Ψ '' s`, is the operator with kernel `K(·, Ψ z′) |det DΨ(z′)|` on `s`
  (no hypothesis on `K`, so the curve-shape kernel of lane A2 uses it unchanged).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CutChartCompare3D

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrameVariationKN3D
open MathlibExt.Analysis.Scattering.FrameVariationSob3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ψ : E3 → E3} {Ψ' : E3 → E3 →L[ℝ] E3} {s : Set E3}

/-! ## (i) `L²` norms -/

/-- **Upper `L²` comparison**: `∫_{Ψ(s)} |g|² ≤ J_hi ∫_s |g ∘ Ψ|²`. -/
theorem lintegral_sq_image_le (hs : MeasurableSet s)
    (hΨ' : ∀ z ∈ s, HasFDerivWithinAt Ψ (Ψ' z) s z) (hinj : InjOn Ψ s) (g : E3 → ℂ) {Jhi : ℝ}
    (hhi : ∀ z ∈ s, |(Ψ' z).det| ≤ Jhi) :
    ∫⁻ y in Ψ '' s, ‖g y‖ₑ ^ 2 ≤ ENNReal.ofReal Jhi * ∫⁻ z in s, ‖g (Ψ z)‖ₑ ^ 2 := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hΨ' hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hs fun z hz => by gcongr; exact hhi z hz

/-- **Lower `L²` comparison**: `J_lo ∫_s |g ∘ Ψ|² ≤ ∫_{Ψ(s)} |g|²`. -/
theorem le_lintegral_sq_image (hs : MeasurableSet s)
    (hΨ' : ∀ z ∈ s, HasFDerivWithinAt Ψ (Ψ' z) s z) (hinj : InjOn Ψ s) (g : E3 → ℂ) {Jlo : ℝ}
    (hlo : ∀ z ∈ s, Jlo ≤ |(Ψ' z).det|) :
    ENNReal.ofReal Jlo * ∫⁻ z in s, ‖g (Ψ z)‖ₑ ^ 2 ≤ ∫⁻ y in Ψ '' s, ‖g y‖ₑ ^ 2 := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hΨ' hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hs fun z hz => by gcongr; exact hlo z hz

/-! ## (i) `H¹` densities -/

/-- `|L h| ≤ ‖h‖ (Σ_k |L e_k|²)^{1/2}` for a real-linear functional on `ℝ³`. -/
theorem norm_apply_le_sqrt_sum (L : E3 →L[ℝ] ℂ) (h : E3) :
    ‖L h‖ ≤ ‖h‖ * √(∑ k, ‖L (eDir k)‖ ^ 2) := by
  have hh : h = ∑ k, h k • eDir k := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr h]
    simp [eDir]
  calc ‖L h‖ = ‖∑ k, h k • L (eDir k)‖ := by
        conv_lhs => rw [hh]
        simp [map_sum, map_smul]
    _ ≤ ∑ k, ‖h k‖ * ‖L (eDir k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_smul]
    _ ≤ √(∑ k, ‖h k‖ ^ 2) * √(∑ k, ‖L (eDir k)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖h‖ * √(∑ k, ‖L (eDir k)‖ ^ 2) := by rw [EuclideanSpace.norm_eq]

/-- The arithmetic step: `b_k ≤ a_k + ε (Σ a²)^{1/2}` gives `Σ b² ≤ (1 + 2ε)² Σ a²` in `ℝ³`. -/
theorem sum_sq_le_of_le (a b : Fin 3 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ k, 0 ≤ a k)
    (hb0 : ∀ k, 0 ≤ b k) (hb : ∀ k, b k ≤ a k + ε * √(∑ i, a i ^ 2)) :
    ∑ k, b k ^ 2 ≤ (1 + 2 * ε) ^ 2 * ∑ k, a k ^ 2 := by
  set S := √(∑ i, a i ^ 2) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simp only [Fin.sum_univ_three] at hSsq ⊢
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2
  have hsum : a 0 + a 1 + a 2 ≤ 2 * S := by
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 2), sq_nonneg (a 0 - a 2),
      sq_nonneg (a 0 + a 1 + a 2 - 2 * S)]
  have e0 : b 0 ^ 2 ≤ (a 0 + ε * S) ^ 2 := pow_le_pow_left₀ (hb0 0) h0 2
  have e1 : b 1 ^ 2 ≤ (a 1 + ε * S) ^ 2 := pow_le_pow_left₀ (hb0 1) h1 2
  have e2 : b 2 ^ 2 ≤ (a 2 + ε * S) ^ 2 := pow_le_pow_left₀ (hb0 2) h2 2
  have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg hε hS0)
  rw [← hSsq]
  have hexp : (a 0 + ε * S) ^ 2 + (a 1 + ε * S) ^ 2 + (a 2 + ε * S) ^ 2 =
      (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + 2 * (ε * S * (a 0 + a 1 + a 2)) + 3 * (ε * S) ^ 2 := by ring
  have hsq : 0 ≤ (ε * S) ^ 2 := sq_nonneg _
  have hfin : (1 + 2 * ε) ^ 2 * S ^ 2 = S ^ 2 + 2 * (ε * S * (2 * S)) + 4 * (ε * S) ^ 2 := by ring
  rw [hfin]; rw [← hSsq] at hexp
  linarith

/-- **Pointwise chain rule bound**: if the columns of `DΨ(z)` are `ε`-close to `σ_k e_k`
(`|σ_k| = 1`), then `Σ_k |∂_k(v ∘ Ψ)(z)|² ≤ (1 + 2ε)² Σ_k |∂_k v(Ψ z)|²`. -/
theorem sum_dirD_comp_le {v : E3 → ℂ} {z : E3} {L : E3 →L[ℝ] E3} (hΨz : HasFDerivAt Ψ L z)
    (hv : DifferentiableAt ℝ v (Ψ z)) {σ : Fin 3 → ℝ} (hσ : ∀ k, |σ k| = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcol : ∀ k, ‖L (eDir k) - σ k • eDir k‖ ≤ ε) :
    ∑ k, ‖dirD k (v ∘ Ψ) z‖ ^ 2 ≤ (1 + 2 * ε) ^ 2 * ∑ k, ‖dirD k v (Ψ z)‖ ^ 2 := by
  have hd : fderiv ℝ (v ∘ Ψ) z = (fderiv ℝ v (Ψ z)).comp L := (hv.hasFDerivAt.comp z hΨz).fderiv
  refine sum_sq_le_of_le (fun k => ‖dirD k v (Ψ z)‖) (fun k => ‖dirD k (v ∘ Ψ) z‖) hε
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) fun k => ?_
  set D := fderiv ℝ v (Ψ z)
  have hsplit : dirD k (v ∘ Ψ) z = σ k • D (eDir k) + D (L (eDir k) - σ k • eDir k) := by
    simp only [dirD, hd, ContinuousLinearMap.comp_apply, map_sub, map_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, hσ k, one_mul]; rfl
  · refine (norm_apply_le_sqrt_sum D _).trans ?_
    exact mul_le_mul_of_nonneg_right (hcol k) (Real.sqrt_nonneg _)

/-- The `H¹` density `|v|² + α Σ_k |∂_k v|²` (`α = 1/4` is the Fourier `halfWeight 1` norm). -/
def h1Dens (α : ℝ) (v : E3 → ℂ) (y : E3) : ℝ := ‖v y‖ ^ 2 + α * ∑ k, ‖dirD k v y‖ ^ 2

/-- **`H¹` pull-back bound on a cut chart**: on an open `s` where `Ψ` is injective with
`DΨ`'s columns `ε`-close to `±e_k` and `|det DΨ| ≥ J_lo > 0`,
`∫_s h1Dens(v ∘ Ψ) ≤ (1 + 2ε)² / J_lo · ∫_{Ψ(s)} h1Dens(v)`. Applied to `Ψ⁻¹` it gives the
reverse direction. -/
theorem lintegral_h1Dens_comp_le (hso : IsOpen s) (hΨ' : ∀ z ∈ s, HasFDerivAt Ψ (Ψ' z) z)
    (hinj : InjOn Ψ s) {v : E3 → ℂ} (hv : Differentiable ℝ v) {σ : Fin 3 → ℝ}
    (hσ : ∀ k, |σ k| = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcol : ∀ z ∈ s, ∀ k, ‖Ψ' z (eDir k) - σ k • eDir k‖ ≤ ε) {Jlo : ℝ} (hJ : 0 < Jlo)
    (hlo : ∀ z ∈ s, Jlo ≤ |(Ψ' z).det|) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ z in s, ENNReal.ofReal (h1Dens α (v ∘ Ψ) z) ≤
      ENNReal.ofReal ((1 + 2 * ε) ^ 2 / Jlo) * ∫⁻ y in Ψ '' s, ENNReal.ofReal (h1Dens α v y) := by
  have hs := hso.measurableSet
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun z hz => (hΨ' z hz).hasFDerivWithinAt) hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hs fun z hz => ?_
  have hdet := hlo z hz
  have hsum := sum_dirD_comp_le (hΨ' z hz) (hv (Ψ z)) hσ hε (hcol z hz)
  have hS0 : 0 ≤ ∑ k, ‖dirD k v (Ψ z)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ h1Dens α v (Ψ z) := by unfold h1Dens; positivity
  have hpt : h1Dens α (v ∘ Ψ) z ≤ (1 + 2 * ε) ^ 2 * h1Dens α v (Ψ z) := by
    unfold h1Dens
    have h1 : 1 ≤ (1 + 2 * ε) ^ 2 := one_le_pow₀ (by linarith)
    simp only [Function.comp_apply]
    nlinarith [mul_le_mul_of_nonneg_left hsum hα, sq_nonneg ‖v (Ψ z)‖]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hpt.trans ?_)
  have hq : (1 + 2 * ε) ^ 2 ≤ (1 + 2 * ε) ^ 2 / Jlo * |(Ψ' z).det| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ]
    exact mul_le_mul_of_nonneg_left hdet (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hq hD0]

/-! ## (ii) Integral operators -/

/-- **Kernel conjugation**: for `h` supported in `Ψ(s)` and ANY kernel `K`,
`∫ K(x, y) h(y) dy = ∫_s K(x, Ψ z′) |det DΨ(z′)| h(Ψ z′) dz′`. Taking `x = Ψ z` expresses the
operator in the other chart with kernel `K(Ψ z, Ψ z′) |det DΨ(z′)|`. -/
theorem integral_kernel_image (hs : MeasurableSet s)
    (hΨ' : ∀ z ∈ s, HasFDerivWithinAt Ψ (Ψ' z) s z) (hinj : InjOn Ψ s) (K : E3 → E3 → ℂ)
    {h : E3 → ℂ} (hh : ∀ y, y ∉ Ψ '' s → h y = 0) (x : E3) :
    ∫ y, K x y * h y = ∫ z' in s, K x (Ψ z') * |(Ψ' z').det| * h (Ψ z') := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ψ '' s)
      (fun y hy => by rw [hh y hy, mul_zero]),
    integral_image_eq_integral_abs_det_fderiv_smul volume hs hΨ' hinj]
  refine setIntegral_congr_fun hs fun z _ => ?_
  simp only [Complex.real_smul]
  ring

end MathlibExt.Analysis.Scattering.CutChartCompare3D
