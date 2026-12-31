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

/-! ## The box chart change `X_lin ↦ X − X_j = −X_lin / (1 + x_j X_lin)` -/

/-- The normal coordinate change from the linearised chart to the `1/x` chart. -/
def gJ (xj t : ℝ) : ℝ := -t / (1 + xj * t)

/-- Its derivative `−1/(1 + x_j t)²`. -/
def gJd (xj t : ℝ) : ℝ := -1 / (1 + xj * t) ^ 2

/-- Box `j`'s chart change `Ψ_j : (X_lin, Y) ↦ (−X_lin/(1 + x_j X_lin), Y)` (`Y` is the same in
both charts). -/
def psiJ (xj : ℝ) (Z : E3) : E3 := Z + (gJ xj (Z 0) - Z 0) • eDir 0

/-- `DΨ_j = diag(−1/(1 + x_j X_lin)², 1, 1)`. -/
def psiD (xj : ℝ) (Z : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 +
    ((gJd xj (Z 0) - 1) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight (eDir 0)

theorem hasDerivAt_gJ {xj t : ℝ} (ht : 1 + xj * t ≠ 0) : HasDerivAt (gJ xj) (gJd xj t) t := by
  have h := ((hasDerivAt_id t).neg).div (((hasDerivAt_id t).const_mul xj).const_add 1) ht
  refine h.congr_deriv ?_
  simp only [gJd, id, mul_one, Pi.neg_apply]
  field_simp
  ring

theorem psiJ_apply_zero (xj : ℝ) (Z : E3) : psiJ xj Z 0 = gJ xj (Z 0) := by
  simp [psiJ, eDir]

theorem psiJ_apply_ne {xj : ℝ} (Z : E3) {k : Fin 3} (hk : k ≠ 0) : psiJ xj Z k = Z k := by
  simp [psiJ, eDir, hk]

theorem hasFDerivAt_psiJ {xj : ℝ} {Z : E3} (hZ : 1 + xj * Z 0 ≠ 0) :
    HasFDerivAt (psiJ xj) (psiD xj Z) Z := by
  have hp : HasFDerivAt (fun Z : E3 => Z 0) (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) Z :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hc : HasFDerivAt (fun Z : E3 => gJ xj (Z 0) - Z 0)
      ((gJd xj (Z 0) - 1) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) Z :=
    have hh : HasDerivAt (fun t => gJ xj t - t) (gJd xj (Z 0) - 1) (Z 0) :=
      (hasDerivAt_gJ hZ).sub (hasDerivAt_id' _)
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => gJ xj t - t) (f := fun Z : E3 => Z 0) Z hh hp
  exact (hasFDerivAt_id Z).add (hc.smul_const (eDir 0))

theorem psiD_eDir_zero (xj : ℝ) (Z : E3) : psiD xj Z (eDir 0) = gJd xj (Z 0) • eDir 0 := by
  simp only [psiD, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply]
  simp [eDir]
  module

theorem psiD_eDir_ne (xj : ℝ) (Z : E3) {k : Fin 3} (hk : k ≠ 0) : psiD xj Z (eDir k) = eDir k := by
  simp [psiD, eDir, hk]

theorem det_psiD (xj : ℝ) (Z : E3) : (psiD xj Z).det = gJd xj (Z 0) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  have h0 := psiD_eDir_zero xj Z
  have h1 := psiD_eDir_ne xj Z (k := 1) (by decide)
  have h2 := psiD_eDir_ne xj Z (k := 2) (by decide)
  simp only [eDir] at h0 h1 h2
  rw [h0, h1, h2]
  simp

/-- `Ψ_j` is an involution: `X ↦ −X/(1 + x_j X)` is its own inverse (so the reverse chart change
is `Ψ_j` again, and every statement here applies in both directions). -/
theorem gJ_gJ {xj t : ℝ} (ht : 1 + xj * t ≠ 0) : gJ xj (gJ xj t) = t := by
  have h1 : 1 + xj * gJ xj t = 1 / (1 + xj * t) := by
    unfold gJ; field_simp; ring
  have ht' : 1 + t * xj ≠ 0 := by rwa [mul_comm]
  rw [gJ, h1]; unfold gJ; field_simp

theorem psiJ_psiJ {xj : ℝ} {Z : E3} (hZ : 1 + xj * Z 0 ≠ 0) : psiJ xj (psiJ xj Z) = Z := by
  ext k
  by_cases hk : k = 0
  · subst hk; rw [psiJ_apply_zero, psiJ_apply_zero, gJ_gJ hZ]
  · rw [psiJ_apply_ne _ hk, psiJ_apply_ne _ hk]

/-- The cut region of box `j` in the linearised chart: `|x_j X_lin| < δ`. -/
def cutSet (xj δ : ℝ) : Set E3 := {Z | |xj * Z 0| < δ}

theorem mem_cutSet {xj δ : ℝ} {Z : E3} : Z ∈ cutSet xj δ ↔ |xj * Z 0| < δ := Iff.rfl

theorem isOpen_cutSet (xj δ : ℝ) : IsOpen (cutSet xj δ) :=
  isOpen_lt ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 3)).continuous).abs)
    continuous_const

theorem one_add_ne_zero_of_cut {xj δ : ℝ} (hδ : δ ≤ 1 / 2) {Z : E3} (hZ : Z ∈ cutSet xj δ) :
    1 + xj * Z 0 ≠ 0 := by
  have := (abs_lt.1 (mem_cutSet.1 hZ)).1; intro h; linarith

theorem injOn_psiJ {xj δ : ℝ} (hδ : δ ≤ 1 / 2) : InjOn (psiJ xj) (cutSet xj δ) := by
  intro Z hZ Z' hZ' h
  rw [← psiJ_psiJ (one_add_ne_zero_of_cut hδ hZ), h, psiJ_psiJ (one_add_ne_zero_of_cut hδ hZ')]

/-- Size of `DΨ_j` on the cut: for `|x_j t| < δ ≤ 1/2`, `|g′ + 1| ≤ 10δ` and
`1/(1+δ)² ≤ |g′| ≤ 1/(1−δ)²`. -/
theorem gJd_bounds {xj δ t : ℝ} (hδ : δ ≤ 1 / 2) (ht : |xj * t| < δ) :
    |gJd xj t + 1| ≤ 10 * δ ∧ 1 / (1 + δ) ^ 2 ≤ |gJd xj t| ∧ |gJd xj t| ≤ 1 / (1 - δ) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  set a := 1 + xj * t with ha
  have ha0 : 0 < a := by linarith
  have hlo : 1 - δ < a := by linarith
  have hhi : a < 1 + δ := by linarith
  have hδ0 : 0 < δ := lt_of_le_of_lt (abs_nonneg _) ht
  have hg : gJd xj t = -1 / a ^ 2 := rfl
  have habs : |gJd xj t| = 1 / a ^ 2 := by
    rw [hg, neg_div, abs_neg, abs_of_pos (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hg, show -1 / a ^ 2 + 1 = (a ^ 2 - 1) / a ^ 2 by field_simp; ring, abs_div,
      abs_of_pos (by positivity : 0 < a ^ 2), div_le_iff₀ (by positivity)]
    have hq : |a ^ 2 - 1| ≤ 5 / 2 * δ := by
      rw [abs_le]; constructor <;> nlinarith
    have ha2 : 1 / 4 ≤ a ^ 2 := by nlinarith
    nlinarith
  · rw [habs]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · rw [habs]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

/-- **(i) for box `j`'s chart, `H¹`**: on any open `s` inside the cut `|x_j X_lin| < δ ≤ 1/2`,
`∫_s h1Dens(v ∘ Ψ_j) ≤ (1 + 20δ)²(1 + δ)² ∫_{Ψ_j(s)} h1Dens(v)`. With `δ = C τ x_j R` this is the
`1 + C τ x_j R` of v6 ruling 2 (i); by `psiJ_psiJ` the same lemma gives the other direction. -/
theorem lintegral_h1Dens_psiJ_le {xj δ : ℝ} (hδ : δ ≤ 1 / 2) {s : Set E3} (hso : IsOpen s)
    (hsc : s ⊆ cutSet xj δ) {v : E3 → ℂ} (hv : Differentiable ℝ v) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ z in s, ENNReal.ofReal (h1Dens α (v ∘ psiJ xj) z) ≤
      ENNReal.ofReal ((1 + 20 * δ) ^ 2 * (1 + δ) ^ 2) *
        ∫⁻ y in psiJ xj '' s, ENNReal.ofReal (h1Dens α v y) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (mem_cutSet.1 (hsc hz₀)).le
  have key := lintegral_h1Dens_comp_le (Ψ' := psiD xj) (σ := ![-1, 1, 1]) (ε := 10 * δ)
    (Jlo := 1 / (1 + δ) ^ 2) hso
    (fun z hz => hasFDerivAt_psiJ (one_add_ne_zero_of_cut hδ (hsc hz)))
    ((injOn_psiJ hδ).mono hsc) hv (fun k => by fin_cases k <;> simp) (by positivity)
    (fun z hz k => by
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, psiD_eDir_zero, Matrix.cons_val_zero]
        rw [← sub_smul, norm_smul, show ‖eDir 0‖ = 1 from norm_eDir 0, mul_one, Real.norm_eq_abs,
          sub_neg_eq_add]
        exact (gJd_bounds hδ (mem_cutSet.1 (hsc hz))).1
      · simpa [psiD_eDir_ne xj z (k := 1) (by decide)] using (by positivity : (0 : ℝ) ≤ 10 * δ)
      · simpa [psiD_eDir_ne xj z (k := 2) (by decide)] using (by positivity : (0 : ℝ) ≤ 10 * δ))
    (by positivity)
    (fun z hz => by rw [det_psiD]; exact (gJd_bounds hδ (mem_cutSet.1 (hsc hz))).2.1) hα
  refine key.trans (le_of_eq ?_)
  congr 2
  field_simp
  ring

/-- **(i) for box `j`'s chart, `L²`**: on a measurable `s` inside the cut,
`(1+δ)⁻² ∫_s |g ∘ Ψ_j|² ≤ ∫_{Ψ_j(s)} |g|² ≤ (1−δ)⁻² ∫_s |g ∘ Ψ_j|²`. -/
theorem lintegral_sq_psiJ {xj δ : ℝ} (hδ : δ ≤ 1 / 2) {s : Set E3} (hso : IsOpen s)
    (hsc : s ⊆ cutSet xj δ) (g : E3 → ℂ) :
    ENNReal.ofReal (1 / (1 + δ) ^ 2) * ∫⁻ z in s, ‖g (psiJ xj z)‖ₑ ^ 2 ≤
        ∫⁻ y in psiJ xj '' s, ‖g y‖ₑ ^ 2 ∧
      ∫⁻ y in psiJ xj '' s, ‖g y‖ₑ ^ 2 ≤
        ENNReal.ofReal (1 / (1 - δ) ^ 2) * ∫⁻ z in s, ‖g (psiJ xj z)‖ₑ ^ 2 := by
  have hd : ∀ z ∈ s, HasFDerivWithinAt (psiJ xj) (psiD xj z) s z := fun z hz =>
    (hasFDerivAt_psiJ (one_add_ne_zero_of_cut hδ (hsc hz))).hasFDerivWithinAt
  have hinj := (injOn_psiJ hδ).mono hsc
  exact ⟨le_lintegral_sq_image hso.measurableSet hd hinj g fun z hz => by
      rw [det_psiD]; exact (gJd_bounds hδ (mem_cutSet.1 (hsc hz))).2.1,
    lintegral_sq_image_le hso.measurableSet hd hinj g fun z hz => by
      rw [det_psiD]; exact (gJd_bounds hδ (mem_cutSet.1 (hsc hz))).2.2⟩

/-- **(ii) for box `j`'s chart**: an integral operator with any kernel `K`, applied to `h`
supported in `Ψ_j(s)`, has kernel `K(·, Ψ_j z′) |g′(z′₀)|` on `s`. -/
theorem integral_kernel_psiJ {xj δ : ℝ} (hδ : δ ≤ 1 / 2) {s : Set E3} (hso : IsOpen s)
    (hsc : s ⊆ cutSet xj δ) (K : E3 → E3 → ℂ) {h : E3 → ℂ} (hh : ∀ y, y ∉ psiJ xj '' s → h y = 0)
    (x : E3) :
    ∫ y, K x y * h y = ∫ z' in s, K x (psiJ xj z') * |gJd xj (z' 0)| * h (psiJ xj z') := by
  rw [integral_kernel_image hso.measurableSet (fun z hz =>
      (hasFDerivAt_psiJ (one_add_ne_zero_of_cut hδ (hsc hz))).hasFDerivWithinAt)
      ((injOn_psiJ hδ).mono hsc) K hh x]
  simp only [det_psiD]

end MathlibExt.Analysis.Scattering.CutChartCompare3D
