/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersLatticeTransfer3D
public import MathlibExt.Analysis.Scattering.CaroRogersLatticeSampling3D

/-!
# Caro–Rogers lattice transfer, rungs R5b–R6: the lattice side of the duality

AH76's lattice operator `crSchrodingerOp3D` acts on `l2Zd 3`, the coefficient space of the
rotated `2L`-torus. Its test vectors are `ω · c(1_Q φ)` (`crTestVec3D`), coefficients of functions
supported in the standard cube `Q = boxSetND b3 L`. The `ℝ³` side of the Caro–Rogers duality needs
coefficients of functions supported in the larger ball `ball(0, L)` inside the rotated cell
`boxSetND b (2L)`, so this module adds a second embedding WITHOUT the cube indicator:

* `crCellLp b hL τ hf`: `t ↦ conj(e^{iτ·x}) f(x)`, `x = torusToBoxND b (2L) t` (the whole cell);
* `repr_crCellLp_eq_cell`: its coefficients are `(2L)^{-3} ∫_cell conj(e_n) f`;
* `repr_crCellLp_eq_fourier`: for `f = 0` off the cell they are `(2L)^{-3} 𝓕f(pₙ)`,
  `pₙ = (2π)⁻¹ κₙ`;
* `crCellLp_eq_indicator`: for `f = 0` off `Q` it agrees with AH76's indicator embedding;
* `inner_crCellLp`: Parseval on the cell.

Then for Schwartz functions supported in a closed ball inside the cell it identifies the
lattice action of the derivative, of `L_ζ` and of the potential operator with the `ℝ³`
pairing (rung R6, `inner_crSchrodingerOp3D_crCellVec`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D

open MeasureTheory Real ComplexConjugate Filter FourierTransform LineDeriv Laplacian
open scoped RealInnerProductSpace SchwartzMap ENNReal

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CaroRogersUnrestrictedLipschitz3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersLatticeTransfer3D
open MathlibExt.Analysis.Scattering.CaroRogersLatticeSampling3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. The cell embedding (R5b) -/

/-- Uniform bound of a continuous function on the image of the torus chart (copy of AH76's private
`exists_bound_torusToBoxND_cr`). -/
theorem exists_bound_torusToBoxND_cell (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) {g : R3 → ℂ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : UnitAddTorus (Fin 3), ‖g (torusToBoxND b L t)‖ ≤ B := by
  have hsub : Set.range (torusToBoxND b L) ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * L) := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖torusToBoxND b L t‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b L t) j‖ ^ 2 ≤ L ^ 2 := fun j => by
        have hcoord : b.repr (torusToBoxND b L t) j =
            L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j := by
          unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hI := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).2 j
        have habs : |(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j| ≤
            1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hsq1 : ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j) ^ 2
            ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg L)).trans_eq (mul_one _)
      calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b L t) j‖ ^ 2
          ≤ ∑ _j : Fin 3, L ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * L ^ 2 := by simp
        _ = (Real.sqrt 3 * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun t => (hB _ (hsub ⟨t, rfl⟩)).trans (le_max_left _ _)⟩

/-- `MemLp 2` of the cell pullback `t ↦ conj(e^{iτ·x}) f(x)`, `x = torusToBoxND b (2L) t`. -/
theorem memLp_torus_cell_tau (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f) :
    MemLp (fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
      f (torusToBoxND b (2 * L) t)) 2 (torusMeasureND 3) := by
  have h2L : 0 < 2 * L := by positivity
  obtain ⟨B, hBnn, hB⟩ := exists_bound_torusToBoxND_cell b h2L hf
  have hinner : Measurable (fun z : R3 => conj (tauPhase3D b τ z) * f z) :=
    (Complex.continuous_conj.measurable.comp (measurable_tauPhase3D b τ)).mul hf.measurable
  have hmeas : AEStronglyMeasurable (fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
      f (torusToBoxND b (2 * L) t)) (torusMeasureND 3) :=
    (hinner.comp (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
  refine MemLp.of_bound hmeas B (Eventually.of_forall fun t => ?_)
  rw [norm_mul, RCLike.norm_conj, norm_tauPhase3D, one_mul]
  exact hB t

/-- The cell embedding of a continuous function into `L²` of the torus. -/
def crCellLp (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (τ : Fin 3 → ℝ)
    {f : R3 → ℂ} (hf : Continuous f) : L2TorusND 3 :=
  (memLp_torus_cell_tau b hL τ hf).toLp _

theorem coeFn_crCellLp (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (τ : Fin 3 → ℝ)
    {f : R3 → ℂ} (hf : Continuous f) :
    (crCellLp b hL τ hf : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) * f (torusToBoxND b (2 * L) t) :=
  (memLp_torus_cell_tau b hL τ hf).coeFn_toLp

/-- Coefficients of the cell embedding: `(2L)^{-3} ∫_cell conj(e_n) f`. -/
theorem repr_crCellLp_eq_cell (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (crCellLp b hL τ hf) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
        ∫ x in boxSetND b (2 * L), conj (tauMode3D b L τ n x) * f x := by
  have h2L : 0 < 2 * L := by positivity
  rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis, MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) t)
      ((crCellLp b hL τ hf) t)) =ᵐ[torusMeasureND 3]
      fun t => conj (tauMode3D b L τ n (torusToBoxND b (2 * L) t)) *
        f (torusToBoxND b (2 * L) t) := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n,
      coeFn_crCellLp b hL τ hf] with t hm h1
    rw [hm, h1, RCLike.inner_apply', tauMode3D_torusToBoxND b hL τ n t, map_mul]
    ring
  change ∫ t, inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) t)
      ((crCellLp b hL τ hf) t) ∂(torusMeasureND 3) = _
  rw [integral_congr_ae hae]
  have hmeas : AEStronglyMeasurable (fun z : R3 => conj (tauMode3D b L τ n z) * f z)
      (volume.restrict (boxSetND b (2 * L))) :=
    ((Complex.continuous_conj.comp (contDiff_tauMode3D b L τ n).continuous).mul
      hf).aestronglyMeasurable
  refine (integral_torusToBoxND b h2L hmeas).trans ?_
  rw [Complex.real_smul, Complex.ofReal_inv]

/-- Points of `closedBall 0 r` with `r < L` lie in the rotated cell `boxSetND b (2L)`. -/
theorem closedBall_subset_cell (b : OrthonormalBasis (Fin 3) ℝ R3) {r L : ℝ} (hrL : r < L) :
    Metric.closedBall (0 : R3) r ⊆ boxSetND b (2 * L) :=
  closedBall_subset_boxSetND (by linarith) b

/-- Coefficients of the cell embedding of a function vanishing off the cell are samples of its
Fourier transform at `pₙ = (2π)⁻¹ κₙ`. -/
theorem repr_crCellLp_eq_fourier (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f)
    (hf_z : ∀ x, x ∉ boxSetND b (2 * L) → f x = 0) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (crCellLp b hL τ hf) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n) := by
  rw [repr_crCellLp_eq_cell b hL τ hf n]
  congr 1
  rw [Real.fourier_eq', ← integral_indicator (measurableSet_boxSetND b (2 * L))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b (2 * L)
  · dsimp only
    rw [Set.indicator_of_mem hx, tauMode3D_eq_exp_inner, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm x (tauFreqVec3D b L τ n)]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpi]
  · dsimp only
    rw [Set.indicator_of_notMem hx, hf_z x hx, smul_zero]

/-- For `f = 0` off the cube `Q = boxSetND b3 L`, the cell embedding is AH76's indicator
embedding. -/
theorem crCellLp_eq_indicator (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f)
    (hf_z : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    crCellLp b hL τ hf = (memLp_torus_indicator_tau_cr b hL τ hf).toLp _ := by
  unfold crCellLp
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun t => ?_)
  by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
  · simp only [Set.indicator_of_mem hm]
  · simp only [Set.indicator_of_notMem hm, hf_z _ hm, mul_zero]

/-- **Parseval on the cell.** -/
theorem inner_crCellLp (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    inner ℂ (crCellLp b hL τ hf) (crCellLp b hL τ hg) =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b (2 * L), conj (f x) * g x := by
  have h2L : 0 < 2 * L := by positivity
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ ((crCellLp b hL τ hf) t) ((crCellLp b hL τ hg) t)) =ᵐ[
      torusMeasureND 3] fun t => conj (f (torusToBoxND b (2 * L) t)) *
        g (torusToBoxND b (2 * L) t) := by
    filter_upwards [coeFn_crCellLp b hL τ hf, coeFn_crCellLp b hL τ hg] with t h1 h2
    rw [h1, h2, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    set tp := tauPhase3D b τ x
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hmul : tp * conj tp = 1 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
    linear_combination (conj (f x) * g x) * hmul
  rw [integral_congr_ae hae]
  have hmeas : AEStronglyMeasurable (fun z : R3 => conj (f z) * g z)
      (volume.restrict (boxSetND b (2 * L))) :=
    ((Complex.continuous_conj.comp hf).mul hg).aestronglyMeasurable
  refine (integral_torusToBoxND b h2L hmeas).trans ?_
  rw [Complex.real_smul, Complex.ofReal_inv]

/-- Parseval on the cell, coefficient form: `Σₙ conj(c_n f) c_n g = (2L)^{-3} ∫_cell conj f g`. -/
theorem inner_repr_crCellLp (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    inner ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (crCellLp b hL τ hf))
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (crCellLp b hL τ hg)) =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b (2 * L), conj (f x) * g x := by
  rw [LinearIsometryEquiv.inner_map_map, inner_crCellLp]

/-! ## 2. Fourier transforms of `∂` and `L_ζ` on `𝓢(ℝ³)` (Mathlib only) -/

theorem fourier_lineDeriv_apply (f : 𝓢(R3, ℂ)) (m p : R3) :
    𝓕 (∂_{m} f) p = (2 * π * Complex.I) * ((⟪p, m⟫ : ℝ) : ℂ) * 𝓕 f p := by
  have h : (fun x : R3 => ⟪x, m⟫).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul, Complex.real_smul, ← mul_assoc]

theorem fourier_crZetaOp_apply (ζ : Fin 3 → ℂ) (u : 𝓢(R3, ℂ)) (p : R3) :
    𝓕 (crZetaOp ζ u) p = crZetaSym ζ p * 𝓕 u p := by
  have hlap : Δ u = ∑ j : Fin 3, ∂_{ej j} (∂_{ej j} u) :=
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) u
  have hcoord : ∀ j : Fin 3, ⟪p, ej j⟫ = p j := fun j => by
    simp [ej, PiLp.inner_apply, EuclideanSpace.single_apply]
  unfold crZetaOp
  rw [hlap]
  simp only [map_add, map_neg, map_sum, map_smul, SchwartzMap.add_apply, SchwartzMap.neg_apply,
    SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul, fourier_lineDeriv_apply, hcoord]
  unfold crZetaSym
  have hn : ‖(2 * π) • p‖ ^ 2 = ∑ j : Fin 3, ((2 * π) * p j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hn]
  push_cast
  simp only [Fin.sum_univ_three]
  linear_combination (𝓕 u p) * (0 : ℂ) + (𝓕 u p) * (-(2 * π * Complex.I) ^ 2 - 4 * π ^ 2) *
    ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2) / 1 * 0 +
    (𝓕 u p) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2) * (4 * π ^ 2) *
      (Complex.I ^ 2 + 1)


/-! ## 3. Coefficient vectors of Schwartz functions supported inside the cell -/

/-- A function vanishing outside `closedBall 0 r`, `r < L`, vanishes off the rotated cell. -/
theorem vanish_off_cell (b : OrthonormalBasis (Fin 3) ℝ R3) {r L : ℝ} (hrL : r < L)
    {f : R3 → ℂ} (hf : ∀ x : R3, r < ‖x‖ → f x = 0) :
    ∀ x, x ∉ boxSetND b (2 * L) → f x = 0 := fun x hx => by
  refine hf x ?_
  by_contra h
  exact hx (closedBall_subset_cell b hrL (by
    rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 h))

/-- The coefficient vector `c(f) = B.repr (crCellLp f)`. -/
def crCoef (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (τ : Fin 3 → ℝ)
    {f : R3 → ℂ} (hf : Continuous f) : l2Zd 3 :=
  (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (crCellLp b hL τ hf)

/-- Coefficients of a Schwartz function supported in a ball inside the cell are Fourier samples. -/
theorem crCoef_schwartz_apply (b : OrthonormalBasis (Fin 3) ℝ R3) {r L : ℝ} (hL : 0 < L)
    (hrL : r < L) (τ : Fin 3 → ℝ) (f : 𝓢(R3, ℂ)) (hf : ∀ x : R3, r < ‖x‖ → f x = 0)
    (n : Fin 3 → ℤ) :
    crCoef b hL τ f.continuous n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n) := by
  unfold crCoef
  rw [repr_crCellLp_eq_fourier b hL τ f.continuous (vanish_off_cell b hrL hf) n,
    SchwartzMap.fourier_coe]

/-- **Lattice derivative.** `c(∂_m f)_n = i ⟨κₙ, m⟩ c(f)_n`. -/
theorem crCoef_lineDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) {r L : ℝ} (hL : 0 < L)
    (hrL : r < L) (τ : Fin 3 → ℝ) (f : 𝓢(R3, ℂ)) (hf : ∀ x : R3, r < ‖x‖ → f x = 0)
    (m : R3) (n : Fin 3 → ℤ) :
    crCoef b hL τ (∂_{m} f).continuous n =
      Complex.I * ((⟪tauFreqVec3D b L τ n, m⟫ : ℝ) : ℂ) * crCoef b hL τ f.continuous n := by
  rw [crCoef_schwartz_apply b hL hrL τ _ (lineDeriv_vanish_of_vanish hf m) n,
    crCoef_schwartz_apply b hL hrL τ f hf n, fourier_lineDeriv_apply, real_inner_smul_left]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  ring

/-- **Lattice symbol.** `c(L_ζ f)_n = p_ζ(pₙ) c(f)_n`. -/
theorem crCoef_crZetaOp (b : OrthonormalBasis (Fin 3) ℝ R3) {r L : ℝ} (hL : 0 < L)
    (hrL : r < L) (τ : Fin 3 → ℝ) (f : 𝓢(R3, ℂ)) (hf : ∀ x : R3, r < ‖x‖ → f x = 0)
    (ζ : Fin 3 → ℂ) (n : Fin 3 → ℤ) :
    crCoef b hL τ (crZetaOp ζ f).continuous n =
      crZetaSym ζ ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n) * crCoef b hL τ f.continuous n := by
  rw [crCoef_schwartz_apply b hL hrL τ _ (crZetaOp_vanish_of_vanish hf ζ) n,
    crCoef_schwartz_apply b hL hrL τ f hf n, fourier_crZetaOp_apply]
  ring

/-- At the lattice frequencies the `ℝ³` symbol of `ζ' = crLatZeta` is `conj λₙ`. -/
theorem crZetaSym_crLatZeta_lattice (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    crZetaSym (crLatZeta ξ s θ σ) ((2 * Real.pi)⁻¹ • tauFreqVec3D (rotFrame3D ξ θ) L τ n) =
      conj (htEig3D ξ s θ σ L τ n) := by
  rw [crZetaSym_crLatZeta, smul_smul, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    one_smul]
  rfl

/-- Pointwise equality of the summands gives equality of `ℓ²` inner products. -/
theorem inner_eq_inner_of_pointwise (u v X Y : l2Zd 3)
    (h : ∀ n, conj (u n) * v n = conj (X n) * Y n) : inner ℂ u v = inner ℂ X Y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [RCLike.inner_apply', RCLike.inner_apply']
  exact h n

/-- `‖ω c(f)‖²` is summable: `ω² ≤ 25β² + 2‖κ‖²` and `κⱼ c(f) = -i c(∂_{bⱼ} f)`. -/
theorem memℓp_weight_crCoef (ξ : R3) {s L : ℝ} (hs : 0 < s) (hs_xi : ‖ξ‖ ≤ s) (hL : 0 < L)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ) {r : ℝ} (hrL : r < L)
    (f : 𝓢(R3, ℂ)) (hf : ∀ x : R3, r < ‖x‖ → f x = 0) :
    Memℓp (fun n : Fin 3 → ℤ => (htWeight3D ξ s θ σ L τ n : ℂ) *
      crCoef (rotFrame3D ξ θ) hL τ f.continuous n) 2 := by
  set b := rotFrame3D ξ θ
  set β := cgoBetaND ξ s
  set C := crCoef b hL τ f.continuous
  let D : Fin 3 → l2Zd 3 := fun j => crCoef b hL τ (∂_{b j} f).continuous
  have hD : ∀ j n, ‖D j n‖ ^ 2 = (tauFreq3D L τ n j) ^ 2 * ‖C n‖ ^ 2 := fun j n => by
    change ‖crCoef b hL τ (∂_{b j} f).continuous n‖ ^ 2 = _
    rw [crCoef_lineDeriv b hL hrL τ f hf (b j) n, real_inner_comm, inner_tauFreqVec3D,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  have hterm_sq : ∀ n : Fin 3 → ℤ,
      ‖(htWeight3D ξ s θ σ L τ n : ℂ) * C n‖ ^ 2 ≤
        25 * β ^ 2 * ‖C n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖D j n‖ ^ 2 := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hw := htWeight3D_sq_le ξ (L := L) hs hs_xi θ hσ τ n
    have hsum_j : ∑ j : Fin 3, ‖D j n‖ ^ 2 = ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖C n‖ ^ 2 := by
      simp_rw [hD, ← Finset.sum_mul, norm_sq_tauFreqVec3D]
    rw [hsum_j]
    calc (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖C n‖ ^ 2
        ≤ (25 * β ^ 2 + 2 * ‖tauFreqVec3D b L τ n‖ ^ 2) * ‖C n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = _ := by ring
  have hs_0 : Summable fun n : Fin 3 → ℤ => ‖C n‖ ^ 2 := by
    simpa using C.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs_j : ∀ j : Fin 3, Summable fun n : Fin 3 → ℤ => ‖D j n‖ ^ 2 := fun j => by
    simpa using (D j).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs_rhs : Summable fun n : Fin 3 → ℤ =>
      25 * β ^ 2 * ‖C n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖D j n‖ ^ 2 :=
    (hs_0.mul_left _).add ((summable_sum fun j _ => hs_j j).mul_left 2)
  have hs_w : Summable fun n : Fin 3 → ℤ => ‖(htWeight3D ξ s θ σ L τ n : ℂ) * C n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm_sq hs_rhs
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hs_w

/-- The weighted coefficient vector `Ω(f) = ω · c(f) ∈ ℓ²` of a Schwartz function supported in a
ball inside the cell (the `ℝ³` analogue of `crTestVec3D`). -/
def crCellVec (ξ : R3) {s L : ℝ} (hs : 0 < s) (hs_xi : ‖ξ‖ ≤ s) (hL : 0 < L) (θ : ℝ) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ) {r : ℝ} (hrL : r < L) (f : 𝓢(R3, ℂ))
    (hf : ∀ x : R3, r < ‖x‖ → f x = 0) : l2Zd 3 :=
  ⟨fun n => (htWeight3D ξ s θ σ L τ n : ℂ) * crCoef (rotFrame3D ξ θ) hL τ f.continuous n,
    memℓp_weight_crCoef ξ hs hs_xi hL θ hσ τ hrL f hf⟩

theorem crCellVec_apply (ξ : R3) {s L : ℝ} (hs : 0 < s) (hs_xi : ‖ξ‖ ≤ s) (hL : 0 < L) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ) {r : ℝ} (hrL : r < L) (f : 𝓢(R3, ℂ))
    (hf : ∀ x : R3, r < ‖x‖ → f x = 0) (n : Fin 3 → ℤ) :
    crCellVec ξ hs hs_xi hL θ hσ τ hrL f hf n =
      (htWeight3D ξ s θ σ L τ n : ℂ) * crCoef (rotFrame3D ξ θ) hL τ f.continuous n := rfl


/-! ## 4. Operator identification (R6) -/

/-- The rotated-frame field `a_b j = Σ_k ⟨b3 k, b j⟩ a_k` as a complex function. -/
def crFrameField (b : OrthonormalBasis (Fin 3) ℝ R3) (γ : R3 → ℝ) (j : Fin 3) (x : R3) : ℂ :=
  ((∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k x : ℝ) : ℂ)

/-- The squared field `|a|²` as a complex function. -/
def crFieldSq (γ : R3 → ℝ) (x : R3) : ℂ := ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ)

theorem continuous_crFrameField (b : OrthonormalBasis (Fin 3) ℝ R3) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) (j : Fin 3) :
    Continuous (crFrameField b γ j) :=
  Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
    continuous_const.mul (continuous_b3GradLog hγ hγ_pos k))

theorem continuous_crFieldSq {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) :
    Continuous (crFieldSq γ) :=
  Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
    (continuous_b3GradLog hγ hγ_pos k).pow 2)

/-- `crMulAbOp` acts on the cell embedding by pointwise multiplication. -/
theorem crMulAbOp_crCellLp (ξ : R3) {L c_min C_max K : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hK : 0 ≤ K) (θ : ℝ) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (j : Fin 3) (τ : Fin 3 → ℝ)
    {g : R3 → ℂ} (hg : Continuous g) :
    crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j (crCellLp (rotFrame3D ξ θ) hL τ hg) =
      crCellLp (rotFrame3D ξ θ) hL τ
        ((continuous_crFrameField (rotFrame3D ξ θ) hγ
          (fun x => lt_of_lt_of_le hc_min (hbnd x).1) j).mul hg) := by
  apply Lp.ext
  filter_upwards [crMulAbOp_coeFn ξ hc_min hK θ hγ hbnd hgrad j (crCellLp (rotFrame3D ξ θ) hL τ hg),
    coeFn_crCellLp (rotFrame3D ξ θ) hL τ hg,
    coeFn_crCellLp (rotFrame3D ξ θ) hL τ ((continuous_crFrameField (rotFrame3D ξ θ) hγ
      (fun x => lt_of_lt_of_le hc_min (hbnd x).1) j).mul hg)] with t h1 h2 h3
  rw [h1, h2, h3]
  simp only [crFrameField, Pi.mul_apply]
  ring

/-- `crMulA2Op` acts on the cell embedding by pointwise multiplication. -/
theorem crMulA2Op_crCellLp (ξ : R3) {L c_min C_max K : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hK : 0 ≤ K) (θ : ℝ) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (τ : Fin 3 → ℝ)
    {g : R3 → ℂ} (hg : Continuous g) :
    crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad (crCellLp (rotFrame3D ξ θ) hL τ hg) =
      crCellLp (rotFrame3D ξ θ) hL τ
        ((continuous_crFieldSq hγ (fun x => lt_of_lt_of_le hc_min (hbnd x).1)).mul hg) := by
  apply Lp.ext
  filter_upwards [crMulA2Op_coeFn ξ hc_min hK θ hγ hbnd hgrad (crCellLp (rotFrame3D ξ θ) hL τ hg),
    coeFn_crCellLp (rotFrame3D ξ θ) hL τ hg,
    coeFn_crCellLp (rotFrame3D ξ θ) hL τ
      ((continuous_crFieldSq hγ (fun x => lt_of_lt_of_le hc_min (hbnd x).1)).mul hg)]
    with t h1 h2 h3
  rw [h1, h2, h3]
  simp only [crFieldSq, Pi.mul_apply]
  ring

/-- **R6, lattice form.** For Schwartz `f, g` supported in a ball inside the rotated cell,
`(2L)³ ⟨Ω f, S Ω g⟩` is the cell integral of the conjugated weak form
`conj(L_{ζ'} f) g + |a|² conj f g − Σⱼ a_{bⱼ}(conj(∂_{bⱼ} f) g + conj f ∂_{bⱼ} g)`. -/
theorem inner_crCellVec_crSchrodingerOp3D_cell (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s)
    (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ}
    (hτ : τ ∈ tauBox3D L) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) {r : ℝ} (hrL : r < L)
    (f g : 𝓢(R3, ℂ)) (hf : ∀ x : R3, r < ‖x‖ → f x = 0) (hg : ∀ x : R3, r < ‖x‖ → g x = 0) :
    (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ (crCellVec ξ hs hs_xi hL θ hσ τ hrL f hf)
          (crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
            (crCellVec ξ hs hs_xi hL θ hσ τ hrL g hg)) =
      ((∫ x in boxSetND (rotFrame3D ξ θ) (2 * L),
          conj (crZetaOp (crLatZeta ξ s θ σ) f x) * g x) +
        ∫ x in boxSetND (rotFrame3D ξ θ) (2 * L), conj (f x) * (crFieldSq γ x * g x)) -
      (∑ j : Fin 3, ∫ x in boxSetND (rotFrame3D ξ θ) (2 * L),
          conj ((∂_{rotFrame3D ξ θ j} f) x) * (crFrameField (rotFrame3D ξ θ) γ j x * g x)) -
      ∑ j : Fin 3, ∫ x in boxSetND (rotFrame3D ξ θ) (2 * L),
          conj (f x) * (crFrameField (rotFrame3D ξ θ) γ j x * (∂_{rotFrame3D ξ θ j} g) x) := by
  set b := rotFrame3D ξ θ
  set ω := htWeight3D ξ s θ σ L τ
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hω_ne : ∀ n, (ω n : ℂ) ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
  set B := UnitAddTorus.mFourierBasis (d := Fin 3)
  set Ωf := crCellVec ξ hs hs_xi hL θ hσ τ hrL f hf
  set Ωg := crCellVec ξ hs hs_xi hL θ hσ τ hrL g hg
  set D_inv := crInvWeightOp ξ hL hs θ hσ hτ
  set D_drv := fun j => crDerivWeightOp ξ hL hs hs_xi hs_L θ hσ hτ j
  set P := crPhaseOp ξ hL hs θ hσ hτ
  set M_ab := fun j => crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j
  set M_a2 := crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad
  have ha := fun j => continuous_crFrameField b hγ hγ_pos j
  have ha2 := continuous_crFieldSq hγ hγ_pos
  -- the operator, componentwise
  have hsplit : crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad Ωg =
      P Ωg + ((∑ j : Fin 3, D_drv j (B.repr (M_ab j (B.repr.symm (D_inv Ωg))))) +
        (∑ j : Fin 3, -(D_inv (B.repr (M_ab j (B.repr.symm (D_drv j Ωg)))))) +
        D_inv (B.repr (M_a2 (B.repr.symm (D_inv Ωg))))) := by
    unfold crSchrodingerOp3D crPotentialOp3D
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
    rfl
  -- `D⁻¹ Ω g = c(g)`, `D_j Ω g = c(∂_{b_j} g)`
  have hDinv : D_inv Ωg = crCoef b hL τ g.continuous := by
    ext n
    change ((ω n : ℂ))⁻¹ * ((ω n : ℂ) * crCoef b hL τ g.continuous n) = _
    field_simp [hω_ne n]
  have hDdrv : ∀ j, D_drv j Ωg = crCoef b hL τ (∂_{b j} g).continuous := fun j => by
    ext n
    change Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ) *
      ((ω n : ℂ) * crCoef b hL τ g.continuous n) = _
    rw [crCoef_lineDeriv b hL hrL τ g hg (b j) n, real_inner_comm, inner_tauFreqVec3D]
    field_simp [hω_ne n]
  have hsymm : ∀ (h : R3 → ℂ) (hh : Continuous h), B.repr.symm (crCoef b hL τ hh) =
      crCellLp b hL τ hh := fun h hh => LinearIsometryEquiv.symm_apply_apply _ _
  -- the five inner products
  have hP : inner ℂ Ωf (P Ωg) =
      inner ℂ (crCoef b hL τ (crZetaOp (crLatZeta ξ s θ σ) f).continuous)
        (crCoef b hL τ g.continuous) := by
    refine inner_eq_inner_of_pointwise _ _ _ _ fun n => ?_
    change conj ((ω n : ℂ) * crCoef b hL τ f.continuous n) *
        (htPhase3D ξ s θ σ L τ n * ((ω n : ℂ) * crCoef b hL τ g.continuous n)) = _
    rw [crCoef_crZetaOp b hL hrL τ f hf _ n, crZetaSym_crLatZeta_lattice,
      htEig3D_eq_phase_mul_weight_sq ξ hs hL θ hσ hτ n]
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, map_pow]
    ring
  have hQ1 : ∀ j, inner ℂ Ωf (D_drv j (B.repr (M_ab j (B.repr.symm (D_inv Ωg))))) =
      -inner ℂ (crCoef b hL τ (∂_{b j} f).continuous) (crCoef b hL τ ((ha j).mul g.continuous)) :=
    fun j => by
    rw [hDinv, hsymm, show M_ab j (crCellLp b hL τ g.continuous) =
      crCellLp b hL τ ((ha j).mul g.continuous) from
        crMulAbOp_crCellLp ξ hL hc_min hK θ hγ hbnd hgrad j τ g.continuous,
      ← inner_neg_left]
    refine inner_eq_inner_of_pointwise _ _ _ _ fun n => ?_
    change conj ((ω n : ℂ) * crCoef b hL τ f.continuous n) *
        (Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ) *
          crCoef b hL τ ((ha j).mul g.continuous) n) =
      conj (-crCoef b hL τ (∂_{b j} f).continuous n) * crCoef b hL τ ((ha j).mul g.continuous) n
    rw [crCoef_lineDeriv b hL hrL τ f hf (b j) n, real_inner_comm, inner_tauFreqVec3D]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    field_simp [hω_ne n]
    ring
  have hQ2 : ∀ j, inner ℂ Ωf (-(D_inv (B.repr (M_ab j (B.repr.symm (D_drv j Ωg)))))) =
      -inner ℂ (crCoef b hL τ f.continuous)
        (crCoef b hL τ ((ha j).mul (∂_{b j} g).continuous)) := fun j => by
    rw [hDdrv, hsymm, show M_ab j (crCellLp b hL τ (∂_{b j} g).continuous) =
      crCellLp b hL τ ((ha j).mul (∂_{b j} g).continuous) from
        crMulAbOp_crCellLp ξ hL hc_min hK θ hγ hbnd hgrad j τ (∂_{b j} g).continuous,
      inner_neg_right]
    congr 1
    refine inner_eq_inner_of_pointwise _ _ _ _ fun n => ?_
    change conj ((ω n : ℂ) * crCoef b hL τ f.continuous n) *
        (((ω n : ℂ))⁻¹ * crCoef b hL τ ((ha j).mul (∂_{b j} g).continuous) n) = _
    simp only [map_mul, Complex.conj_ofReal]
    field_simp [hω_ne n]
  have hQ3 : inner ℂ Ωf (D_inv (B.repr (M_a2 (B.repr.symm (D_inv Ωg))))) =
      inner ℂ (crCoef b hL τ f.continuous) (crCoef b hL τ (ha2.mul g.continuous)) := by
    rw [hDinv, hsymm, show M_a2 (crCellLp b hL τ g.continuous) =
      crCellLp b hL τ (ha2.mul g.continuous) from
        crMulA2Op_crCellLp ξ hL hc_min hK θ hγ hbnd hgrad τ g.continuous]
    refine inner_eq_inner_of_pointwise _ _ _ _ fun n => ?_
    change conj ((ω n : ℂ) * crCoef b hL τ f.continuous n) *
        (((ω n : ℂ))⁻¹ * crCoef b hL τ (ha2.mul g.continuous) n) = _
    simp only [map_mul, Complex.conj_ofReal]
    field_simp [hω_ne n]
  rw [hsplit, inner_add_right, inner_add_right, inner_add_right, inner_sum, inner_sum, hP]
  simp_rw [hQ1, hQ2]
  rw [hQ3]
  simp only [crCoef, inner_repr_crCellLp, Finset.sum_neg_distrib, Pi.mul_apply]
  have hc : (((2 * L) ^ 3 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * L) ^ 3 := by positivity
    exact_mod_cast this.ne'
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring


/-- Change of frame for directional derivatives: `∂_{e_k} h = Σⱼ ⟨b3 k, b j⟩ ∂_{b j} h`. -/
theorem lineDeriv_ej_eq_sum (b : OrthonormalBasis (Fin 3) ℝ R3) (h : 𝓢(R3, ℂ)) (k : Fin 3)
    (x : R3) :
    (∂_{ej k} h) x = ∑ j : Fin 3, ((⟪b3 k, b j⟫ : ℝ) : ℂ) * (∂_{b j} h) x := by
  have hek : ej k = ∑ j : Fin 3, ⟪b j, b3 k⟫ • b j := by
    rw [b.sum_repr' (b3 k)]
    simp [ej, b3, EuclideanSpace.basisFun_apply]
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hek, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul, real_inner_comm]

/-- **R6, `ℝ³` form.** For Schwartz `f, g` supported in a ball inside the rotated cell,
`(2L)³ ⟨Ω f, S Ω g⟩ = conj(⟨L_{ζ'} f + q f, g⟩)` with AH76's field `a = crLatPot γ` and the
Caro–Rogers vector `ζ' = crLatZeta ξ s θ σ`. -/
theorem inner_crCellVec_crSchrodingerOp3D (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s)
    (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ}
    (hτ : τ ∈ tauBox3D L) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) {r : ℝ} (hrL : r < L)
    (f g : 𝓢(R3, ℂ)) (hf : ∀ x : R3, r < ‖x‖ → f x = 0) (hg : ∀ x : R3, r < ‖x‖ → g x = 0) :
    (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ (crCellVec ξ hs hs_xi hL θ hσ τ hrL f hf)
          (crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
            (crCellVec ξ hs hs_xi hL θ hσ τ hrL g hg)) =
      conj (crPair (crZetaOp (crLatZeta ξ s θ σ) f) g + crQForm (crLatPot γ) f g) := by
  rw [inner_crCellVec_crSchrodingerOp3D_cell ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
    hrL f g hf hg]
  set b := rotFrame3D ξ θ
  set Q := boxSetND b (2 * L)
  set Lf := crZetaOp (crLatZeta ξ s θ σ) f
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hfz := vanish_off_cell b hrL hf
  have hLfz := vanish_off_cell b hrL (crZetaOp_vanish_of_vanish hf (crLatZeta ξ s θ σ))
  have hdfz : ∀ m, ∀ x, x ∉ Q → (∂_{m} f) x = 0 := fun m =>
    vanish_off_cell b hrL (lineDeriv_vanish_of_vanish hf m)
  have ha := fun j => continuous_crFrameField b hγ hγ_pos j
  have hint : ∀ {F : R3 → ℂ}, Continuous F → IntegrableOn F Q volume := fun hF =>
    integrableOn_boxSetND_of_continuous b (2 * L) hF
  -- the pairing term
  have hA : conj (crPair Lf g) = ∫ x in Q, conj (Lf x) * g x := by
    unfold crPair
    rw [← integral_conj]
    simp only [map_mul, Complex.conj_conj]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hLfz x hx, map_zero, zero_mul]).symm
  -- the potential terms
  have hB : conj (∫ x, ((∑ j, crLatPot γ x j ^ 2 : ℝ) : ℂ) * f x * conj (g x)) =
      ∫ x in Q, conj (f x) * (crFieldSq γ x * g x) := by
    rw [← integral_conj]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hfz x hx]; simp).symm.trans ?_ |>.symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [crFieldSq, crLatPot, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have hE : ∀ k : Fin 3, conj (∫ x, ((crLatPot γ x k : ℝ) : ℂ) *
        ((∂_{ej k} f) x * conj (g x) + f x * conj ((∂_{ej k} g) x))) =
      ∫ x in Q, ((crLatPot γ x k : ℝ) : ℂ) *
        (conj ((∂_{ej k} f) x) * g x + conj (f x) * (∂_{ej k} g) x) := fun k => by
    rw [← integral_conj]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hfz x hx, hdfz (ej k) x hx]; simp).symm.trans ?_ |>.symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal]
  unfold crQForm
  rw [map_add, map_sub, map_sum, hA, hB]
  simp_rw [hE]
  -- frame change inside one cell integral
  have hcont_E : ∀ k : Fin 3, Continuous fun x => ((crLatPot γ x k : ℝ) : ℂ) *
      (conj ((∂_{ej k} f) x) * g x + conj (f x) * (∂_{ej k} g) x) := fun k =>
    (Complex.continuous_ofReal.comp ((continuous_apply k).comp
      (continuous_crLatPot hγ hγ_pos))).mul
      (((Complex.continuous_conj.comp (∂_{ej k} f).continuous).mul g.continuous).add
        ((Complex.continuous_conj.comp f.continuous).mul (∂_{ej k} g).continuous))
  have hcont_C : ∀ j : Fin 3, Continuous fun x =>
      conj ((∂_{b j} f) x) * (crFrameField b γ j x * g x) := fun j =>
    (Complex.continuous_conj.comp (∂_{b j} f).continuous).mul ((ha j).mul g.continuous)
  have hcont_D : ∀ j : Fin 3, Continuous fun x =>
      conj (f x) * (crFrameField b γ j x * (∂_{b j} g) x) := fun j =>
    (Complex.continuous_conj.comp f.continuous).mul ((ha j).mul (∂_{b j} g).continuous)
  rw [← integral_finsetSum _ fun k _ => hint (hcont_E k),
    ← integral_finsetSum _ fun j _ => hint (hcont_C j),
    ← integral_finsetSum _ fun j _ => hint (hcont_D j),
    sub_sub, ← integral_add (integrable_finset_sum _ fun j _ => hint (hcont_C j))
      (integrable_finset_sum _ fun j _ => hint (hcont_D j))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [lineDeriv_ej_eq_sum b f, lineDeriv_ej_eq_sum b g, crFrameField, crLatPot]
  push_cast
  simp only [Fin.sum_univ_three, map_add, map_mul, Complex.conj_ofReal]
  ring

end MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D
