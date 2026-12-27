/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticityIncreasingStability3D
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Track J Rung 2 (Part 1): Disjoint Opposite-Face (`F_+ × F_-`) 3D Nonlinear Isotropic
# Navier–Lamé Elasticity — Divergence-Free Shear Waveguides & Propagating Increasing Stability

On the 3D cube `Q_L = (-L/2, L/2]³`, let `F_+ = {x ∈ ∂Q_L : x 0 = L/2}` be the single source face
and `F_- = {x ∈ ∂Q_L : x 0 = -L/2}` be the disjoint opposite receiver face (`dist(F_+, F_-) = L`).
Every Navier-slip source excitation `g` has BOTH tangential displacement and normal stress
supported **exclusively on `F_+`** (`NavierDataOffTopFace L lam mu g`), and every receiver test
wave `w` has BOTH tangential displacement and normal stress supported **exclusively on `F_-`**
(`NavierDataOffBotFace L lam mu w`, with vanishing normal stress across all of `∂Q_L`, so
`weakNavierCauchyMap` reduces to pure tangential shear traction measured solely on `F_-`).

## Main Results in This Module

1. **Pure `F_-` Tangential Shear-Traction (`weakNavierCauchyMap_eq_traction_of_botFace`):**
   Whenever `w` satisfies `NavierDataOffBotFace L lam mu w` with `σ_{00}(w) = 0` on `F_-`,
   `navierNormalTractionPairing L lam mu w u = 0` identically, so `weakNavierCauchyMap` reduces to
   `weakNavierTractionPairing` (pure tangential shear traction on `F_-`).
2. **Exact Divergence-Free 3D Curl Shear Waveguides (`shearWaveguide`, `topFaceShearProp`,
   `botFaceShearProp`, `topFaceShearEvan`, `botFaceShearEvan`):**
   Exact `div = 0`, `σ_{00} ≡ 0`, `navierLameOp lam mu ω u = 0`, `NavierDataOffTopFace` /
   `NavierDataOffBotFace` boundary localization, pointwise `L^∞` bounds, and unified `H¹` norm
   bounds (`norm_embH1Vec_shearWaveguide_le`).
3. **Exact 64-Term `cos × cos` 4-Wave Shear Polarization (`shear_four_polarization_eq_sum64`):**
   Pointwise trig expansion and constructive lower bound `≥ 1 / 5` across the entire
   `odd_prop_exists_quad` parameter regime, plus phase-eliminated `neuCosCoeff` Fourier-mode bound
   (`navier_disjoint_prop_neuCosCoeff_bound`).
4. **Theorem 1 (`disjointFace_nonlinear_navier_lame_propagating_increasing_stability_3D`):**
   Unweighted `C₁ (1 + ω)⁶ δ^{1/5} + C₂ / ω^{1/5}` propagating `H⁻¹(Q_L)` increasing stability for
   the cubic nonlinearity `q₁ - p₁` from `F_+ × F_-` weak-`H¹` Navier–Lamé Cauchy data.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology Polynomial
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.NonlinearNavierLameElasticity3D

namespace MathlibExt.Analysis.Scattering
namespace DisjointFaceNonlinearNavierLameElasticity3D

private abbrev R3 := Rd 3

/-! ### Section 1: Disjoint Opposite-Face (`F_+ × F_-`) Navier-Slip Support Predicates -/

/-- Navier-slip boundary inputs (tangential displacement `u_tan` and normal stress `σ_{νν}(u)`)
vanish on all 5 faces `∂Q_L \ F_+` (`F_+ = {x 0 = L/2}`). -/
def NavierDataOffTopFace (L lam mu : ℝ) (g : R3 → R3) : Prop :=
  (∀ x : R3, x 0 = -L / 2 →
    g x 1 = 0 ∧ g x 2 = 0 ∧ navierNormalStress lam mu g 0 x = 0) ∧
  (∀ x : R3, (x 1 = -L / 2 ∨ x 1 = L / 2) →
    g x 0 = 0 ∧ g x 2 = 0 ∧ navierNormalStress lam mu g 1 x = 0) ∧
  (∀ x : R3, (x 2 = -L / 2 ∨ x 2 = L / 2) →
    g x 0 = 0 ∧ g x 1 = 0 ∧ navierNormalStress lam mu g 2 x = 0)

/-- Navier-slip boundary inputs (tangential displacement `w_tan` and normal stress `σ_{νν}(w)`)
vanish on all 5 faces `∂Q_L \ F_-` (`F_- = {x 0 = -L/2}`). -/
def NavierDataOffBotFace (L lam mu : ℝ) (w : R3 → R3) : Prop :=
  (∀ x : R3, x 0 = L / 2 →
    w x 1 = 0 ∧ w x 2 = 0 ∧ navierNormalStress lam mu w 0 x = 0) ∧
  (∀ x : R3, (x 1 = -L / 2 ∨ x 1 = L / 2) →
    w x 0 = 0 ∧ w x 2 = 0 ∧ navierNormalStress lam mu w 1 x = 0) ∧
  (∀ x : R3, (x 2 = -L / 2 ∨ x 2 = L / 2) →
    w x 0 = 0 ∧ w x 1 = 0 ∧ navierNormalStress lam mu w 2 x = 0)

lemma navierNormalStress_zero (lam mu : ℝ) (d : Fin 3) (x : R3) :
    navierNormalStress lam mu (fun _ => (0 : R3)) d x = 0 := by
  unfold navierNormalStress
  simp [dirDerivR]

lemma navierDataOffTopFace_zero (L lam mu : ℝ) :
    NavierDataOffTopFace L lam mu (fun _ => (0 : R3)) := by
  refine ⟨fun x _ => ⟨rfl, rfl, navierNormalStress_zero lam mu 0 x⟩,
    fun x _ => ⟨rfl, rfl, navierNormalStress_zero lam mu 1 x⟩,
    fun x _ => ⟨rfl, rfl, navierNormalStress_zero lam mu 2 x⟩⟩

/-- Linearity of `navierNormalStress` on `C¹` fields. -/
lemma navierNormalStress_linear_comb {lam mu a b : ℝ} {u v : R3 → R3}
    (hu1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => u x d))
    (hv1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => v x d)) (d : Fin 3) (x : R3) :
    navierNormalStress lam mu (fun y => a • u y + b • v y) d x =
      a * navierNormalStress lam mu u d x + b * navierNormalStress lam mu v d x := by
  have hd : ∀ i j : Fin 3,
      dirDerivR b3 i (fun y => (a • u y + b • v y) j) x =
        a * dirDerivR b3 i (fun y => u y j) x + b * dirDerivR b3 i (fun y => v y j) x := by
    intro i j
    change fderiv ℝ (fun y => a * u y j + b * v y j) x (b3 i) = _
    have hdu := (hu1 j).differentiable (by norm_num) x
    have hdv := (hv1 j).differentiable (by norm_num) x
    rw [fderiv_fun_add (hdu.const_mul a) (hdv.const_mul b),
      fderiv_const_mul hdu, fderiv_const_mul hdv]
    simp only [add_apply, smul_apply, smul_eq_mul, dirDerivR]
  unfold navierNormalStress
  simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `NavierDataOffTopFace` is closed under real linear combinations of `C¹` fields. -/
lemma navierDataOffTopFace_linear_comb {L lam mu a b : ℝ} {u v : R3 → R3}
    (hu1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => u x d))
    (hv1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => v x d))
    (hu : NavierDataOffTopFace L lam mu u) (hv : NavierDataOffTopFace L lam mu v) :
    NavierDataOffTopFace L lam mu (fun y => a • u y + b • v y) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hu.1 x hx; have h2 := hv.1 x hx
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1.1, h2.1]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1.2.1, h2.2.1]; ring
    · rw [navierNormalStress_linear_comb hu1 hv1, h1.2.2, h2.2.2]; ring
  · have h1 := hu.2.1 x hx; have h2 := hv.2.1 x hx
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1.1, h2.1]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1.2.1, h2.2.1]; ring
    · rw [navierNormalStress_linear_comb hu1 hv1, h1.2.2, h2.2.2]; ring
  · have h1 := hu.2.2 x hx; have h2 := hv.2.2 x hx
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1.1, h2.1]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1.2.1, h2.2.1]; ring
    · rw [navierNormalStress_linear_comb hu1 hv1, h1.2.2, h2.2.2]; ring

lemma navierDataOffTopFace_smul {L lam mu a : ℝ} {u : R3 → R3}
    (hu1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => u x d))
    (hu : NavierDataOffTopFace L lam mu u) :
    NavierDataOffTopFace L lam mu (fun y => a • u y) := by
  have heq : (fun y => a • u y) = (fun y => a • u y + (0 : ℝ) • (0 : R3)) := by
    ext y d; simp
  rw [heq]
  exact navierDataOffTopFace_linear_comb hu1 (fun _ => contDiff_const) hu
    (navierDataOffTopFace_zero L lam mu)

/-- Pure `F_-` tangential-traction reduction: whenever `w` satisfies `NavierDataOffBotFace` and
has zero normal stress on `F_-`, `navierNormalTractionPairing L lam mu w u = 0` for EVERY `u`. -/
lemma navierNormalTractionPairing_eq_zero_of_botFace {L lam mu : ℝ} {w u : R3 → R3}
    (hw : NavierDataOffBotFace L lam mu w)
    (hw0_bot : ∀ x : R3, x 0 = -L / 2 → navierNormalStress lam mu w 0 x = 0) :
    navierNormalTractionPairing L lam mu w u = 0 := by
  unfold navierNormalTractionPairing
  refine Finset.sum_eq_zero fun d _ => ?_
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  have hbp : ∀ t : ℝ, (boxPoint b3 d t y) d = t := fun t => by
    have h1 := boxPoint_inner_same b3 d t y
    rwa [sl_inner_b3] at h1
  fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hbp ⊢
  · rw [(hw.1 _ (hbp (L / 2))).2.2, hw0_bot _ (hbp (-L / 2))]; ring
  · rw [(hw.2.1 _ (Or.inr (hbp (L / 2)))).2.2, (hw.2.1 _ (Or.inl (hbp (-L / 2)))).2.2]; ring
  · rw [(hw.2.2 _ (Or.inr (hbp (L / 2)))).2.2, (hw.2.2 _ (Or.inl (hbp (-L / 2)))).2.2]; ring

/-- Whenever `w` satisfies `NavierDataOffBotFace` and `σ_{00}(w) = 0` on `F_-`,
`weakNavierCauchyMap` equals `weakNavierTractionPairing` (pure tangential traction on `F_-`). -/
theorem weakNavierCauchyMap_eq_traction_of_botFace
    {L lam mu ω M_q : ℝ} (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (g : R3 → R3) (hg1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => g x d)) (hg_c : Continuous g)
    (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
    {w : R3 → R3} (hw1 : ∀ d : Fin 3, ContDiff ℝ 1 (fun x => w x d))
    (hw_bot : NavierDataOffBotFace L lam mu w)
    (hw0_bot : ∀ x : R3, x 0 = -L / 2 → navierNormalStress lam mu w 0 x = 0) :
    weakNavierCauchyMap hL hg hMq hq_c hq_b g hg1 hg_c hsmall w hw1 =
      weakNavierTractionPairing hL hg hMq hq_c hq_b g hg1 hg_c hsmall (embH1Vec L hL w hw1) := by
  unfold weakNavierCauchyMap
  rw [navierNormalTractionPairing_eq_zero_of_botFace hw_bot hw0_bot, sub_zero]

/-! ### Section 2: Exact Divergence-Free 3D Curl Shear Waveguides (`F_+` and `F_-`) -/

/-- Transverse dimensionless mode radius `r(n₁, n₂) = √((n₁ + 1)² + (n₂ + 1)²)`. -/
noncomputable def shearRadius (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt (((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2)

lemma shearRadius_pos (n₁ n₂ : ℕ) : 0 < shearRadius n₁ n₂ :=
  Real.sqrt_pos.mpr (by positivity)

lemma shearRadius_sq (n₁ n₂ : ℕ) :
    shearRadius n₁ n₂ ^ 2 = ((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma wgTransFreq_eq_pi_mul_shearRadius {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    wgTransFreq L n₁ n₂ = (Real.pi / L) * shearRadius n₁ n₂ := by
  have hsq : wgTransFreq L n₁ n₂ ^ 2 = ((Real.pi / L) * shearRadius n₁ n₂) ^ 2 := by
    rw [wgTransFreq_sq, mul_pow, shearRadius_sq]; ring
  have h1 : 0 ≤ wgTransFreq L n₁ n₂ := (wgTransFreq_pos hL n₁ n₂).le
  have h2 : 0 ≤ (Real.pi / L) * shearRadius n₁ n₂ :=
    mul_nonneg (by positivity) (shearRadius_pos n₁ n₂).le
  nlinarith [sq_nonneg (wgTransFreq L n₁ n₂ - (Real.pi / L) * shearRadius n₁ n₂)]

/-- First transverse `cos × sin` factor of `shearWaveguide`. -/
noncomputable def shearTrans1 (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L)

/-- Second transverse `sin × cos` factor of `shearWaveguide`. -/
noncomputable def shearTrans2 (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L)

/-- Transverse `sin × sin` derivative factor. -/
noncomputable def shearTransSS (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L)

/-- Transverse `cos × cos` derivative factor. -/
noncomputable def shearTransCC (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L)

lemma contDiff_shearTrans1 (L : ℝ) (n₁ n₂ : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (shearTrans1 L n₁ n₂) := by
  unfold shearTrans1
  exact (Real.contDiff_cos.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add
      contDiff_const)).div_const L)).mul
    (Real.contDiff_sin.comp
      ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
        contDiff_const)).div_const L))

lemma contDiff_shearTrans2 (L : ℝ) (n₁ n₂ : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (shearTrans2 L n₁ n₂) := by
  unfold shearTrans2
  exact (Real.contDiff_sin.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add
      contDiff_const)).div_const L)).mul
    (Real.contDiff_cos.comp
      ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
        contDiff_const)).div_const L))

lemma contDiff_shearTransSS (L : ℝ) (n₁ n₂ : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (shearTransSS L n₁ n₂) := by
  unfold shearTransSS
  exact (Real.contDiff_sin.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add
      contDiff_const)).div_const L)).mul
    (Real.contDiff_sin.comp
      ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
        contDiff_const)).div_const L))

lemma contDiff_shearTransCC (L : ℝ) (n₁ n₂ : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (shearTransCC L n₁ n₂) := by
  unfold shearTransCC
  exact (Real.contDiff_cos.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add
      contDiff_const)).div_const L)).mul
    (Real.contDiff_cos.comp
      ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
        contDiff_const)).div_const L))

/-- Helper directional derivative of `x ↦ φ (x i)` along `b3 j`. -/
private lemma dirDerivR_comp_coord {φ : ℝ → ℝ} (i j : Fin 3) (x : R3)
    (hφ : DifferentiableAt ℝ φ (x i)) :
    dirDerivR b3 j (fun y : R3 => φ (y i)) x =
      if i = j then deriv φ (x i) else 0 := by
  have hf : HasFDerivAt (fun y : R3 => φ (y i))
      (deriv φ (x i) • (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toContinuousLinearMap) x :=
    hφ.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  unfold dirDerivR
  rw [hf.fderiv]
  change deriv φ (x i) * b3 j i = _
  fin_cases i <;> fin_cases j <;> simp [b3]

private lemma dirDerivR_sin_aff {L A : ℝ} (hL : L ≠ 0) (i j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => Real.sin (Real.pi * A * (y i + L / 2) / L)) x =
      if i = j then (Real.pi * A / L) * Real.cos (Real.pi * A * (x i + L / 2) / L) else 0 := by
  let φ : ℝ → ℝ := fun t => Real.sin (Real.pi * A * (t + L / 2) / L)
  have hφ_d : HasDerivAt φ ((Real.pi * A / L) * Real.cos (Real.pi * A * (x i + L / 2) / L))
      (x i) := by
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * A * (t + L / 2) / L) (Real.pi * A / L) (x i) := by
      have heq : (fun t : ℝ => Real.pi * A * (t + L / 2) / L) =
          fun t => (Real.pi * A / L) * t + Real.pi * A / 2 := by
        ext t; field_simp [hL]
      rw [heq]
      simpa using ((hasDerivAt_id (x i)).const_mul (Real.pi * A / L)).add_const (Real.pi * A / 2)
    convert h1.sin using 1; ring
  rw [show (fun y : R3 => Real.sin (Real.pi * A * (y i + L / 2) / L)) = fun y => φ (y i) from rfl,
    dirDerivR_comp_coord i j x hφ_d.differentiableAt, hφ_d.deriv]

private lemma dirDerivR_cos_aff {L A : ℝ} (hL : L ≠ 0) (i j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => Real.cos (Real.pi * A * (y i + L / 2) / L)) x =
      if i = j then -(Real.pi * A / L) * Real.sin (Real.pi * A * (x i + L / 2) / L) else 0 := by
  let φ : ℝ → ℝ := fun t => Real.cos (Real.pi * A * (t + L / 2) / L)
  have hφ_d : HasDerivAt φ (-(Real.pi * A / L) * Real.sin (Real.pi * A * (x i + L / 2) / L))
      (x i) := by
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * A * (t + L / 2) / L) (Real.pi * A / L) (x i) := by
      have heq : (fun t : ℝ => Real.pi * A * (t + L / 2) / L) =
          fun t => (Real.pi * A / L) * t + Real.pi * A / 2 := by
        ext t; field_simp [hL]
      rw [heq]
      simpa using ((hasDerivAt_id (x i)).const_mul (Real.pi * A / L)).add_const (Real.pi * A / 2)
    convert h1.cos using 1; ring
  rw [show (fun y : R3 => Real.cos (Real.pi * A * (y i + L / 2) / L)) = fun y => φ (y i) from rfl,
    dirDerivR_comp_coord i j x hφ_d.differentiableAt, hφ_d.deriv]

lemma dirDerivR_shearTrans1 {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (shearTrans1 L n₁ n₂) x =
      if j = 1 then -(Real.pi * ((n₁ : ℝ) + 1) / L) * shearTransSS L n₁ n₂ x
      else if j = 2 then (Real.pi * ((n₂ : ℝ) + 1) / L) * shearTransCC L n₁ n₂ x
      else 0 := by
  have hc1 : ContDiff ℝ 1 (fun y : R3 =>
      Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (y 1 + L / 2) / L)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  have hs2 : ContDiff ℝ 1 (fun y : R3 =>
      Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (y 2 + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  change dirDerivR b3 j (fun y => _ * _) x = _
  rw [dirDerivR_mul_real hc1 hs2 j x, dirDerivR_cos_aff hL.ne' 1 j x,
    dirDerivR_sin_aff hL.ne' 2 j x]
  fin_cases j <;> simp [shearTransSS, shearTransCC] <;> ring

lemma dirDerivR_shearTrans2 {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (shearTrans2 L n₁ n₂) x =
      if j = 1 then (Real.pi * ((n₁ : ℝ) + 1) / L) * shearTransCC L n₁ n₂ x
      else if j = 2 then -(Real.pi * ((n₂ : ℝ) + 1) / L) * shearTransSS L n₁ n₂ x
      else 0 := by
  have hs1 : ContDiff ℝ 1 (fun y : R3 =>
      Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (y 1 + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  have hc2 : ContDiff ℝ 1 (fun y : R3 =>
      Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (y 2 + L / 2) / L)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  change dirDerivR b3 j (fun y => _ * _) x = _
  rw [dirDerivR_mul_real hs1 hc2 j x, dirDerivR_sin_aff hL.ne' 1 j x,
    dirDerivR_cos_aff hL.ne' 2 j x]
  fin_cases j <;> simp [shearTransSS, shearTransCC] <;> ring

lemma dirDerivR_shearTransSS_1 {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (x : R3) :
    dirDerivR b3 1 (shearTransSS L n₁ n₂) x =
      (Real.pi * ((n₁ : ℝ) + 1) / L) * shearTrans1 L n₁ n₂ x := by
  have hs1 : ContDiff ℝ 1 (fun y : R3 =>
      Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (y 1 + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  have hs2 : ContDiff ℝ 1 (fun y : R3 =>
      Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (y 2 + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  change dirDerivR b3 1 (fun y => _ * _) x = _
  rw [dirDerivR_mul_real hs1 hs2 1 x, dirDerivR_sin_aff hL.ne' 1 1 x,
    dirDerivR_sin_aff hL.ne' 2 1 x]
  simp [shearTrans1]; ring

lemma dirDerivR_shearTransSS_2 {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (x : R3) :
    dirDerivR b3 2 (shearTransSS L n₁ n₂) x =
      (Real.pi * ((n₂ : ℝ) + 1) / L) * shearTrans2 L n₁ n₂ x := by
  have hs1 : ContDiff ℝ 1 (fun y : R3 =>
      Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (y 1 + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  have hs2 : ContDiff ℝ 1 (fun y : R3 =>
      Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (y 2 + L / 2) / L)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  change dirDerivR b3 2 (fun y => _ * _) x = _
  rw [dirDerivR_mul_real hs1 hs2 2 x, dirDerivR_sin_aff hL.ne' 1 2 x,
    dirDerivR_sin_aff hL.ne' 2 2 x]
  simp [shearTrans2]; ring

lemma dirDerivR_shearTransCC_1 {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (x : R3) :
    dirDerivR b3 1 (shearTransCC L n₁ n₂) x =
      -(Real.pi * ((n₁ : ℝ) + 1) / L) * shearTrans2 L n₁ n₂ x := by
  have hc1 : ContDiff ℝ 1 (fun y : R3 =>
      Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (y 1 + L / 2) / L)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  have hc2 : ContDiff ℝ 1 (fun y : R3 =>
      Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (y 2 + L / 2) / L)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  change dirDerivR b3 1 (fun y => _ * _) x = _
  rw [dirDerivR_mul_real hc1 hc2 1 x, dirDerivR_cos_aff hL.ne' 1 1 x,
    dirDerivR_cos_aff hL.ne' 2 1 x]
  simp [shearTrans2]; ring

lemma dirDerivR_shearTransCC_2 {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) (x : R3) :
    dirDerivR b3 2 (shearTransCC L n₁ n₂) x =
      -(Real.pi * ((n₂ : ℝ) + 1) / L) * shearTrans1 L n₁ n₂ x := by
  have hc1 : ContDiff ℝ 1 (fun y : R3 =>
      Real.cos (Real.pi * ((n₁ : ℝ) + 1) * (y 1 + L / 2) / L)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  have hc2 : ContDiff ℝ 1 (fun y : R3 =>
      Real.cos (Real.pi * ((n₂ : ℝ) + 1) * (y 2 + L / 2) / L)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const)).div_const L)
  change dirDerivR b3 2 (fun y => _ * _) x = _
  rw [dirDerivR_mul_real hc1 hc2 2 x, dirDerivR_cos_aff hL.ne' 1 2 x,
    dirDerivR_cos_aff hL.ne' 2 2 x]
  simp [shearTrans1]; ring

/-- Exact divergence-free 3D curl shear waveguide with axial profile `h(x 0)` and transverse mode
`(A, B) = (n₁ + 1, n₂ + 1)`. -/
noncomputable def shearWaveguide (L : ℝ) (h : ℝ → ℝ) (n₁ n₂ : ℕ) (x : R3) : R3 :=
  WithLp.toLp 2 ![0,
    -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * h (x 0) * shearTrans1 L n₁ n₂ x,
    (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * h (x 0) * shearTrans2 L n₁ n₂ x]

lemma shearWaveguide_contDiff {L : ℝ} {h : ℝ → ℝ} {k : WithTop ℕ∞} (hh : ContDiff ℝ k h)
    (n₁ n₂ : ℕ) (d : Fin 3) :
    ContDiff ℝ k (fun x : R3 => shearWaveguide L h n₁ n₂ x d) := by
  have hh0 : ContDiff ℝ k (fun x : R3 => h (x 0)) :=
    hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  fin_cases d
  · exact contDiff_const
  · exact (contDiff_const.mul hh0).mul (contDiff_shearTrans1 L n₁ n₂)
  · exact (contDiff_const.mul hh0).mul (contDiff_shearTrans2 L n₁ n₂)

lemma continuous_shearWaveguide {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h) (n₁ n₂ : ℕ) :
    Continuous (shearWaveguide L h n₁ n₂) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun d => ?_)
  have hh0 : Continuous (fun x : R3 => h (x 0)) :=
    hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  fin_cases d
  · exact continuous_const
  · exact (continuous_const.mul hh0).mul (contDiff_shearTrans1 L n₁ n₂ (k := ⊤)).continuous
  · exact (continuous_const.mul hh0).mul (contDiff_shearTrans2 L n₁ n₂ (k := ⊤)).continuous

/-- Exact directional derivatives of `shearWaveguide` components. -/
lemma dirDerivR_shearWaveguide_0 (L : ℝ) (h : ℝ → ℝ) (n₁ n₂ : ℕ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 0) x = 0 := by
  change dirDerivR b3 j (fun _ : R3 => (0 : ℝ)) x = 0
  simp [dirDerivR]

private lemma dirDerivR_const_mul_coord0 (c : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => c * h (y 0)) x =
      c * (if (0 : Fin 3) = j then deriv h (x 0) else 0) := by
  have hd0 := hh.differentiable (by norm_num) (x 0)
  have hsub : DifferentiableAt ℝ (fun y : R3 => h (y 0)) x :=
    hd0.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  have hcomp := dirDerivR_comp_coord 0 j x hd0
  unfold dirDerivR at hcomp ⊢
  rw [fderiv_const_mul hsub, smul_apply, smul_eq_mul, hcomp]

lemma dirDerivR_shearWaveguide_1 {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (n₁ n₂ : ℕ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 1) x =
      if j = 0 then
        -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * deriv h (x 0) * shearTrans1 L n₁ n₂ x
      else if j = 1 then
        (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L) * h (x 0) *
          shearTransSS L n₁ n₂ x
      else
        -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L) * h (x 0) *
          shearTransCC L n₁ n₂ x := by
  set c : ℝ := -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂)
  have hf : ContDiff ℝ 1 (fun y : R3 => c * h (y 0)) :=
    contDiff_const.mul (hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  have hg : ContDiff ℝ 1 (shearTrans1 L n₁ n₂) := contDiff_shearTrans1 L n₁ n₂
  change dirDerivR b3 j (fun y => (c * h (y 0)) * shearTrans1 L n₁ n₂ y) x = _
  rw [dirDerivR_mul_real hf hg j x, dirDerivR_shearTrans1 hL n₁ n₂ j x,
    dirDerivR_const_mul_coord0 c hh j x]
  dsimp only [c]
  fin_cases j <;> simp <;> ring

lemma dirDerivR_shearWaveguide_2 {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (n₁ n₂ : ℕ) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 2) x =
      if j = 0 then
        (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * deriv h (x 0) * shearTrans2 L n₁ n₂ x
      else if j = 1 then
        (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L) * h (x 0) *
          shearTransCC L n₁ n₂ x
      else
        -(((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L) * h (x 0) *
          shearTransSS L n₁ n₂ x := by
  set c : ℝ := ((n₁ : ℝ) + 1) / shearRadius n₁ n₂
  have hf : ContDiff ℝ 1 (fun y : R3 => c * h (y 0)) :=
    contDiff_const.mul (hh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  have hg : ContDiff ℝ 1 (shearTrans2 L n₁ n₂) := contDiff_shearTrans2 L n₁ n₂
  change dirDerivR b3 j (fun y => (c * h (y 0)) * shearTrans2 L n₁ n₂ y) x = _
  rw [dirDerivR_mul_real hf hg j x, dirDerivR_shearTrans2 hL n₁ n₂ j x,
    dirDerivR_const_mul_coord0 c hh j x]
  dsimp only [c]
  fin_cases j <;> simp <;> ring

/-- **Exact Divergence-Free Identity:** `∇ · (shearWaveguide L h n₁ n₂) = 0` everywhere on `ℝ³`! -/
theorem div_shearWaveguide_eq_zero {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (n₁ n₂ : ℕ) (x : R3) :
    ∑ j : Fin 3, dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y j) x = 0 := by
  rw [Fin.sum_univ_three, dirDerivR_shearWaveguide_0, dirDerivR_shearWaveguide_1 hL hh,
    dirDerivR_shearWaveguide_2 hL hh]
  simp
  ring

/-- **Zero Normal Cauchy Stress on `F_+ ∪ F_-`:** `σ_{00}(shearWaveguide) = 0` on all `ℝ³`! -/
theorem navierNormalStress_shearWaveguide_0 {L : ℝ} (hL : 0 < L) (lam mu : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (n₁ n₂ : ℕ) (x : R3) :
    navierNormalStress lam mu (shearWaveguide L h n₁ n₂) 0 x = 0 := by
  unfold navierNormalStress
  rw [dirDerivR_shearWaveguide_0, div_shearWaveguide_eq_zero hL hh]
  ring

private lemma sin_mode_eq_zero_of_side {L : ℝ} (hL : 0 < L) (n : ℕ) {t : ℝ}
    (ht : t = -L / 2 ∨ t = L / 2) :
    Real.sin (Real.pi * ((n : ℝ) + 1) * (t + L / 2) / L) = 0 := by
  rcases ht with rfl | rfl
  · have h0 : Real.pi * ((n : ℝ) + 1) * (-L / 2 + L / 2) / L = 0 := by ring
    rw [h0]; exact Real.sin_zero
  · have harg : Real.pi * ((n : ℝ) + 1) * (L / 2 + L / 2) / L = ((n + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']; ring
    rw [harg]; exact Real.sin_nat_mul_pi (n + 1)

/-- Whenever `h (-L / 2) = 0`, `shearWaveguide L h n₁ n₂` has Navier-slip data supported
**exclusively on `F_+`** (`NavierDataOffTopFace`). -/
theorem shearWaveguide_dataOffTopFace {L : ℝ} (hL : 0 < L) (lam mu : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh_bot : h (-L / 2) = 0) (n₁ n₂ : ℕ) :
    NavierDataOffTopFace L lam mu (shearWaveguide L h n₁ n₂) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine ⟨?_, ?_, navierNormalStress_shearWaveguide_0 hL lam mu hh n₁ n₂ x⟩
    · simp [shearWaveguide, hx, hh_bot]
    · simp [shearWaveguide, hx, hh_bot]
  · have hs : Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L) = 0 :=
      sin_mode_eq_zero_of_side hL n₁ hx
    refine ⟨rfl, ?_, ?_⟩
    · simp [shearWaveguide, shearTrans2, hs]
    · unfold navierNormalStress
      rw [div_shearWaveguide_eq_zero hL hh, dirDerivR_shearWaveguide_1 hL hh]
      simp [shearTransSS, hs]
  · have hs : Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L) = 0 :=
      sin_mode_eq_zero_of_side hL n₂ hx
    refine ⟨rfl, ?_, ?_⟩
    · simp [shearWaveguide, shearTrans1, hs]
    · unfold navierNormalStress
      rw [div_shearWaveguide_eq_zero hL hh, dirDerivR_shearWaveguide_2 hL hh]
      simp [shearTransSS, hs]

/-- Whenever `h (L / 2) = 0`, `shearWaveguide L h n₁ n₂` has Navier-slip data supported
**exclusively on `F_-`** (`NavierDataOffBotFace`). -/
theorem shearWaveguide_dataOffBotFace {L : ℝ} (hL : 0 < L) (lam mu : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh_top : h (L / 2) = 0) (n₁ n₂ : ℕ) :
    NavierDataOffBotFace L lam mu (shearWaveguide L h n₁ n₂) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine ⟨?_, ?_, navierNormalStress_shearWaveguide_0 hL lam mu hh n₁ n₂ x⟩
    · simp [shearWaveguide, hx, hh_top]
    · simp [shearWaveguide, hx, hh_top]
  · have hs : Real.sin (Real.pi * ((n₁ : ℝ) + 1) * (x 1 + L / 2) / L) = 0 :=
      sin_mode_eq_zero_of_side hL n₁ hx
    refine ⟨rfl, ?_, ?_⟩
    · simp [shearWaveguide, shearTrans2, hs]
    · unfold navierNormalStress
      rw [div_shearWaveguide_eq_zero hL hh, dirDerivR_shearWaveguide_1 hL hh]
      simp [shearTransSS, hs]
  · have hs : Real.sin (Real.pi * ((n₂ : ℝ) + 1) * (x 2 + L / 2) / L) = 0 :=
      sin_mode_eq_zero_of_side hL n₂ hx
    refine ⟨rfl, ?_, ?_⟩
    · simp [shearWaveguide, shearTrans1, hs]
    · unfold navierNormalStress
      rw [div_shearWaveguide_eq_zero hL hh, dirDerivR_shearWaveguide_2 hL hh]
      simp [shearTransSS, hs]

/-- **Exact Linear Navier–Lamé PDE Solution Identity for `shearWaveguide`:**
Whenever `h''(t) = (wgTransFreq L n₁ n₂ ^ 2 - (ω / √μ)²) h(t)` (`0 < μ`),
`navierLameOp lam mu ω (shearWaveguide L h n₁ n₂) x = 0` for all `x ∈ ℝ³`! -/
theorem navierLameOp_shearWaveguide_eq_zero {L : ℝ} (hL : 0 < L) (lam : ℝ) {mu ω : ℝ}
    (hmu : 0 < mu) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (n₁ n₂ : ℕ)
    (hode : ∀ t : ℝ, deriv (deriv h) t =
      (wgTransFreq L n₁ n₂ ^ 2 - (ω / Real.sqrt mu) ^ 2) * h t) (x : R3) :
    navierLameOp lam mu ω (shearWaveguide L h n₁ n₂) x = 0 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hh'1 : ContDiff ℝ 1 (deriv h) := by
    change ContDiff ℝ 1 (fun t : ℝ => fderiv ℝ h t (1 : ℝ))
    exact (hh.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const (c := (1 : ℝ)))
  -- First show `∑ j, dirDerivR b3 d (dirDerivR b3 j (u · j)) x = 0`:
  have hgrad_div : ∀ d : Fin 3,
      ∑ j : Fin 3, dirDerivR b3 d
        (dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y j)) x = 0 := by
    intro d
    have hdiff_j : ∀ j : Fin 3, DifferentiableAt ℝ
        (dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y j)) x := by
      intro j
      have hcd : ContDiff ℝ 1 (dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y j)) := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have heq : dirDerivR b3 0 (fun y : R3 => shearWaveguide L h n₁ n₂ y 0) = fun _ => 0 :=
            funext (dirDerivR_shearWaveguide_0 L h n₁ n₂ 0)
          rw [heq]; exact contDiff_const
        · have heq : dirDerivR b3 1 (fun y : R3 => shearWaveguide L h n₁ n₂ y 1) =
              fun z => (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) *
                (Real.pi * ((n₁ : ℝ) + 1) / L) * h (z 0) * shearTransSS L n₁ n₂ z := by
            ext z; rw [dirDerivR_shearWaveguide_1 hL hh1]; simp
          rw [heq]
          exact (contDiff_const.mul (hh1.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).mul
            (contDiff_shearTransSS L n₁ n₂)
        · have heq : dirDerivR b3 2 (fun y : R3 => shearWaveguide L h n₁ n₂ y 2) =
              fun z => -(((n₁ : ℝ) + 1) / shearRadius n₁ n₂) *
                (Real.pi * ((n₂ : ℝ) + 1) / L) * h (z 0) * shearTransSS L n₁ n₂ z := by
            ext z; rw [dirDerivR_shearWaveguide_2 hL hh1]; simp
          rw [heq]
          exact (contDiff_const.mul (hh1.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).mul
            (contDiff_shearTransSS L n₁ n₂)
      exact hcd.differentiable (by norm_num) x
    let dj : Fin 3 → R3 → ℝ :=
      fun j => dirDerivR b3 j (fun y => shearWaveguide L h n₁ n₂ y j)
    have hsum_d : dirDerivR b3 d (fun z : R3 => ∑ j : Fin 3, dj j z) x =
        ∑ j : Fin 3, dirDerivR b3 d (dj j) x := by
      simp_rw [Fin.sum_univ_three]
      unfold dirDerivR
      rw [fderiv_fun_add ((hdiff_j 0).fun_add (hdiff_j 1)) (hdiff_j 2),
        fderiv_fun_add (hdiff_j 0) (hdiff_j 1)]
      simp only [add_apply]; rfl
    rw [← hsum_d]
    have hzero : (fun z : R3 => ∑ j : Fin 3,
        dirDerivR b3 j (fun y => shearWaveguide L h n₁ n₂ y j) z) = fun _ => (0 : ℝ) :=
      funext (div_shearWaveguide_eq_zero hL hh1 n₁ n₂)
    rw [hzero]; simp [dirDerivR]
  -- Now evaluate the componentwise Laplacian:
  have hlap1 : ∑ j : Fin 3, dirDerivR b3 j
      (dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 1)) x =
      -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) *
        (deriv (deriv h) (x 0) - wgTransFreq L n₁ n₂ ^ 2 * h (x 0)) *
        shearTrans1 L n₁ n₂ x := by
    rw [Fin.sum_univ_three]
    have h0 : dirDerivR b3 0 (dirDerivR b3 0 (fun y => shearWaveguide L h n₁ n₂ y 1)) x =
        -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * deriv (deriv h) (x 0) *
          shearTrans1 L n₁ n₂ x := by
      have heq : dirDerivR b3 0 (fun y => shearWaveguide L h n₁ n₂ y 1) =
          fun z => (-(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * deriv h (z 0)) *
            shearTrans1 L n₁ n₂ z := by
        ext z; rw [dirDerivR_shearWaveguide_1 hL hh1]; simp
      rw [heq]
      have hf : ContDiff ℝ 1 (fun z : R3 =>
          -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * deriv h (z 0)) :=
        contDiff_const.mul (hh'1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
      rw [dirDerivR_mul_real hf (contDiff_shearTrans1 L n₁ n₂) 0 x,
        dirDerivR_shearTrans1 hL n₁ n₂ 0 x,
        dirDerivR_const_mul_coord0 (-(((n₂ : ℝ) + 1) / shearRadius n₁ n₂)) hh'1 0 x]
      simp
    have h1 : dirDerivR b3 1 (dirDerivR b3 1 (fun y => shearWaveguide L h n₁ n₂ y 1)) x =
        (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * h (x 0) *
          shearTrans1 L n₁ n₂ x := by
      set c1 : ℝ := (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L)
      have heq : dirDerivR b3 1 (fun y => shearWaveguide L h n₁ n₂ y 1) =
          fun z => (c1 * h (z 0)) * shearTransSS L n₁ n₂ z := by
        ext z; rw [dirDerivR_shearWaveguide_1 hL hh1]; simp [c1]
      rw [heq]
      have hf : ContDiff ℝ 1 (fun z : R3 => c1 * h (z 0)) :=
        contDiff_const.mul (hh1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
      rw [dirDerivR_mul_real hf (contDiff_shearTransSS L n₁ n₂) 1 x,
        dirDerivR_shearTransSS_1 hL n₁ n₂ x, dirDerivR_const_mul_coord0 c1 hh1 1 x]
      dsimp only [c1]; simp; ring
    have h2 : dirDerivR b3 2 (dirDerivR b3 2 (fun y => shearWaveguide L h n₁ n₂ y 1)) x =
        (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * h (x 0) *
          shearTrans1 L n₁ n₂ x := by
      set c2 : ℝ := -(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L)
      have heq : dirDerivR b3 2 (fun y => shearWaveguide L h n₁ n₂ y 1) =
          fun z => (c2 * h (z 0)) * shearTransCC L n₁ n₂ z := by
        ext z; rw [dirDerivR_shearWaveguide_1 hL hh1]; simp [c2]
      rw [heq]
      have hf : ContDiff ℝ 1 (fun z : R3 => c2 * h (z 0)) :=
        contDiff_const.mul (hh1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
      rw [dirDerivR_mul_real hf (contDiff_shearTransCC L n₁ n₂) 2 x,
        dirDerivR_shearTransCC_2 hL n₁ n₂ x, dirDerivR_const_mul_coord0 c2 hh1 2 x]
      dsimp only [c2]; simp; ring
    rw [h0, h1, h2, wgTransFreq_sq]
    ring
  have hlap2 : ∑ j : Fin 3, dirDerivR b3 j
      (dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 2)) x =
      (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) *
        (deriv (deriv h) (x 0) - wgTransFreq L n₁ n₂ ^ 2 * h (x 0)) *
        shearTrans2 L n₁ n₂ x := by
    rw [Fin.sum_univ_three]
    have h0 : dirDerivR b3 0 (dirDerivR b3 0 (fun y => shearWaveguide L h n₁ n₂ y 2)) x =
        (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * deriv (deriv h) (x 0) *
          shearTrans2 L n₁ n₂ x := by
      have heq : dirDerivR b3 0 (fun y => shearWaveguide L h n₁ n₂ y 2) =
          fun z => ((((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * deriv h (z 0)) *
            shearTrans2 L n₁ n₂ z := by
        ext z; rw [dirDerivR_shearWaveguide_2 hL hh1]; simp
      rw [heq]
      have hf : ContDiff ℝ 1 (fun z : R3 =>
          (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * deriv h (z 0)) :=
        contDiff_const.mul (hh'1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
      rw [dirDerivR_mul_real hf (contDiff_shearTrans2 L n₁ n₂) 0 x,
        dirDerivR_shearTrans2 hL n₁ n₂ 0 x,
        dirDerivR_const_mul_coord0 (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) hh'1 0 x]
      simp
    have h1 : dirDerivR b3 1 (dirDerivR b3 1 (fun y => shearWaveguide L h n₁ n₂ y 2)) x =
        -(((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * h (x 0) *
          shearTrans2 L n₁ n₂ x := by
      set c1 : ℝ := (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L)
      have heq : dirDerivR b3 1 (fun y => shearWaveguide L h n₁ n₂ y 2) =
          fun z => (c1 * h (z 0)) * shearTransCC L n₁ n₂ z := by
        ext z; rw [dirDerivR_shearWaveguide_2 hL hh1]; simp [c1]
      rw [heq]
      have hf : ContDiff ℝ 1 (fun z : R3 => c1 * h (z 0)) :=
        contDiff_const.mul (hh1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
      rw [dirDerivR_mul_real hf (contDiff_shearTransCC L n₁ n₂) 1 x,
        dirDerivR_shearTransCC_1 hL n₁ n₂ x, dirDerivR_const_mul_coord0 c1 hh1 1 x]
      dsimp only [c1]; simp; ring
    have h2 : dirDerivR b3 2 (dirDerivR b3 2 (fun y => shearWaveguide L h n₁ n₂ y 2)) x =
        -(((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * h (x 0) *
          shearTrans2 L n₁ n₂ x := by
      set c2 : ℝ := -(((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L)
      have heq : dirDerivR b3 2 (fun y => shearWaveguide L h n₁ n₂ y 2) =
          fun z => (c2 * h (z 0)) * shearTransSS L n₁ n₂ z := by
        ext z; rw [dirDerivR_shearWaveguide_2 hL hh1]; simp [c2]
      rw [heq]
      have hf : ContDiff ℝ 1 (fun z : R3 => c2 * h (z 0)) :=
        contDiff_const.mul (hh1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
      rw [dirDerivR_mul_real hf (contDiff_shearTransSS L n₁ n₂) 2 x,
        dirDerivR_shearTransSS_2 hL n₁ n₂ x, dirDerivR_const_mul_coord0 c2 hh1 2 x]
      dsimp only [c2]; simp; ring
    rw [h0, h1, h2, wgTransFreq_sq]
    ring
  have hmu_sq : mu * (ω / Real.sqrt mu) ^ 2 = ω ^ 2 := by
    rw [div_pow, Real.sq_sqrt hmu.le]; field_simp [hmu.ne']
  ext d
  simp only [navierLameOp, PiLp.zero_apply, WithLp.ofLp_toLp]
  rw [hgrad_div d, mul_zero, sub_zero]
  match d with
  | 0 =>
    have hlap0 : ∑ j : Fin 3, dirDerivR b3 j
        (dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 0)) x = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have heq : dirDerivR b3 j (fun y : R3 => shearWaveguide L h n₁ n₂ y 0) = fun _ => 0 :=
        funext (dirDerivR_shearWaveguide_0 L h n₁ n₂ j)
      rw [heq]; simp [dirDerivR]
    rw [hlap0]; simp [shearWaveguide]
  | 1 =>
    rw [hlap1, hode (x 0)]
    simp only [shearWaveguide, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * h (x 0) * shearTrans1 L n₁ n₂ x *
      (-hmu_sq)
  | 2 =>
    rw [hlap2, hode (x 0)]
    simp only [shearWaveguide, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * h (x 0) * shearTrans2 L n₁ n₂ x *
      hmu_sq

/-- Pointwise Euclidean `ℝ³` norm bound `‖shearWaveguide L h n₁ n₂ x‖ ≤ |h (x 0)|`. -/
lemma norm_shearWaveguide_le (L : ℝ) (h : ℝ → ℝ) (n₁ n₂ : ℕ) (x : R3) :
    ‖shearWaveguide L h n₁ n₂ x‖ ≤ |h (x 0)| := by
  have h1 : |shearTrans1 L n₁ n₂ x| ≤ 1 := by
    unfold shearTrans1; rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : |shearTrans2 L n₁ n₂ x| ≤ 1 := by
    unfold shearTrans2; rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hs1 : shearTrans1 L n₁ n₂ x ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
  have hs2 : shearTrans2 L n₁ n₂ x ^ 2 ≤ 1 := by nlinarith [abs_le.mp h2]
  have hr_pos := shearRadius_pos n₁ n₂
  have hr_sq := shearRadius_sq n₁ n₂
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]
  simp only [shearWaveguide, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have hunit : (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 +
      (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hr_sq, add_comm (((n₂ : ℝ) + 1) ^ 2),
      div_self (by positivity)]
  calc (0 : ℝ) ^ 2 +
        (-(((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * h (x 0) * shearTrans1 L n₁ n₂ x) ^ 2 +
        ((((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * h (x 0) * shearTrans2 L n₁ n₂ x) ^ 2
      = (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 * h (x 0) ^ 2 * shearTrans1 L n₁ n₂ x ^ 2 +
        (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 * h (x 0) ^ 2 * shearTrans2 L n₁ n₂ x ^ 2 := by
          ring
    _ ≤ (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 * h (x 0) ^ 2 * 1 +
        (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 * h (x 0) ^ 2 * 1 := by
          gcongr
    _ = ((((n₂ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2 +
          (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) ^ 2) * h (x 0) ^ 2 := by ring
    _ = h (x 0) ^ 2 := by rw [hunit, one_mul]

/-- Unified `H¹(Q_L; ℝ³)` norm bound for `shearWaveguide` in terms of uniform bounds `M₀` on `|h|`
and `M₁` on `|h'|` across `[-L/2, L/2]`. -/
lemma norm_embH1Vec_shearWaveguide_le {L M₀ M₁ : ℝ} (hL : 0 < L) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (n₁ n₂ : ℕ)
    (hh_b : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |h t| ≤ M₀)
    (hdh_b : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |deriv h t| ≤ M₁) :
    ‖embH1Vec L hL (shearWaveguide L h n₁ n₂) (shearWaveguide_contDiff hh n₁ n₂)‖ ≤
      Real.sqrt (L ^ 3) * ((1 + 2 * wgTransFreq L n₁ n₂) * M₀ + M₁) := by
  set B : ℝ := (1 + 2 * wgTransFreq L n₁ n₂) * M₀ + M₁
  have hWT_pos := wgTransFreq_pos hL n₁ n₂
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB_nn)).mpr fun d => ?_
  dsimp only [embH1Vec]
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hB_nn)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_embH1_sq_eq hL (shearWaveguide_contDiff hh n₁ n₂ d), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ L ^ 3)]
  set fd : R3 → ℝ := fun x => shearWaveguide L h n₁ n₂ x d
  have hfd_cd : ContDiff ℝ 1 fd := shearWaveguide_contDiff hh n₁ n₂ d
  have hint_f : IntegrableOn (fun x : R3 => fd x ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (hfd_cd.continuous.pow 2)
  have hint_g : ∀ j : Fin 3, IntegrableOn (fun x : R3 => dirDerivR b3 j fd x ^ 2)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuousR b3 L
      (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
        (hfd_cd.continuous_fderiv (by norm_num))).pow 2)
  have hint_sum : IntegrableOn (fun x : R3 => ∑ j : Fin 3, dirDerivR b3 j fd x ^ 2)
      (boxSetND b3 L) volume := by
    have heq : (fun x : R3 => ∑ j : Fin 3, dirDerivR b3 j fd x ^ 2) =
        fun x => (dirDerivR b3 0 fd x ^ 2 + dirDerivR b3 1 fd x ^ 2) +
          dirDerivR b3 2 fd x ^ 2 := by ext x; rw [Fin.sum_univ_three]
    rw [heq]
    exact ((hint_g 0).add (hint_g 1)).add (hint_g 2)
  rw [← sl_integral_finset_sum Finset.univ (fun j _ => hint_g j),
    ← MeasureTheory.integral_add hint_f hint_sum]
  have hpt : ∀ x ∈ boxSetND b3 L,
      fd x ^ 2 + (∑ j : Fin 3, dirDerivR b3 j fd x ^ 2) ≤ B ^ 2 := by
    intro x hx
    have hxcl := dfh_boxSetND_subset_closedBox3 hx
    have hx0 : x 0 ∈ Set.Icc (-L / 2) (L / 2) := dfh_mem_closedBox3_coord hxcl 0
    have hr_pos := shearRadius_pos n₁ n₂
    have hc1_le : ((n₁ : ℝ) + 1) / shearRadius n₁ n₂ ≤ 1 := by
      rw [div_le_one hr_pos, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n₁ : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((n₂ : ℝ) + 1)])
    have hc2_le : ((n₂ : ℝ) + 1) / shearRadius n₁ n₂ ≤ 1 := by
      rw [div_le_one hr_pos, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n₂ : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((n₁ : ℝ) + 1)])
    have hk1_le : Real.pi * ((n₁ : ℝ) + 1) / L ≤ wgTransFreq L n₁ n₂ := by
      rw [wgTransFreq_eq_pi_mul_shearRadius hL, show Real.pi * ((n₁ : ℝ) + 1) / L =
        (Real.pi / L) * ((n₁ : ℝ) + 1) by ring]
      gcongr
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n₁ : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((n₂ : ℝ) + 1)])
    have hk2_le : Real.pi * ((n₂ : ℝ) + 1) / L ≤ wgTransFreq L n₁ n₂ := by
      rw [wgTransFreq_eq_pi_mul_shearRadius hL, show Real.pi * ((n₂ : ℝ) + 1) / L =
        (Real.pi / L) * ((n₂ : ℝ) + 1) by ring]
      gcongr
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n₂ : ℝ) + 1)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((n₁ : ℝ) + 1)])
    have hT1 : |shearTrans1 L n₁ n₂ x| ≤ 1 := by
      unfold shearTrans1; rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hT2 : |shearTrans2 L n₁ n₂ x| ≤ 1 := by
      unfold shearTrans2; rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hTSS : |shearTransSS L n₁ n₂ x| ≤ 1 := by
      unfold shearTransSS; rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hTCC : |shearTransCC L n₁ n₂ x| ≤ 1 := by
      unfold shearTransCC; rw [abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hfd_le : |fd x| ≤ M₀ := by
      have h1 : |fd x| ≤ ‖shearWaveguide L h n₁ n₂ x‖ := by
        simpa [fd, Real.norm_eq_abs] using (PiLp.norm_apply_le (shearWaveguide L h n₁ n₂ x) d)
      exact h1.trans ((norm_shearWaveguide_le L h n₁ n₂ x).trans (hh_b (x 0) hx0))
    have hd0_le : |dirDerivR b3 0 fd x| ≤ M₁ := by
      dsimp only [fd]
      match d with
      | 0 => rw [dirDerivR_shearWaveguide_0]; simpa using hM₁
      | 1 =>
        rw [dirDerivR_shearWaveguide_1 hL hh]; simp only [↓reduceIte]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hr_pos)]
        calc (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * |deriv h (x 0)| * |shearTrans1 L n₁ n₂ x|
            ≤ 1 * M₁ * 1 := mul_le_mul (mul_le_mul hc2_le (hdh_b _ hx0) (abs_nonneg _) zero_le_one)
                hT1 (abs_nonneg _) (mul_nonneg zero_le_one hM₁)
          _ = M₁ := by ring
      | 2 =>
        rw [dirDerivR_shearWaveguide_2 hL hh]; simp only [↓reduceIte]
        rw [abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) hr_pos)]
        calc (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * |deriv h (x 0)| * |shearTrans2 L n₁ n₂ x|
            ≤ 1 * M₁ * 1 := mul_le_mul (mul_le_mul hc1_le (hdh_b _ hx0) (abs_nonneg _) zero_le_one)
                hT2 (abs_nonneg _) (mul_nonneg zero_le_one hM₁)
          _ = M₁ := by ring
    have hd1_le : |dirDerivR b3 1 fd x| ≤ wgTransFreq L n₁ n₂ * M₀ := by
      dsimp only [fd]
      match d with
      | 0 => rw [dirDerivR_shearWaveguide_0, abs_zero]; exact mul_nonneg hWT_pos.le hM₀
      | 1 =>
        rw [dirDerivR_shearWaveguide_1 hL hh]
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) hr_pos),
          abs_of_pos (by positivity : 0 < Real.pi * ((n₁ : ℝ) + 1) / L)]
        calc (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
              |h (x 0)| * |shearTransSS L n₁ n₂ x|
            ≤ 1 * wgTransFreq L n₁ n₂ * M₀ * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul hc2_le hk1_le (by positivity) zero_le_one)
                (hh_b _ hx0) (abs_nonneg _) (mul_nonneg zero_le_one hWT_pos.le)) hTSS (abs_nonneg _)
                (mul_nonneg (by positivity) hM₀)
          _ = wgTransFreq L n₁ n₂ * M₀ := by ring
      | 2 =>
        rw [dirDerivR_shearWaveguide_2 hL hh]
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) hr_pos),
          abs_of_pos (by positivity : 0 < Real.pi * ((n₁ : ℝ) + 1) / L)]
        calc (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
              |h (x 0)| * |shearTransCC L n₁ n₂ x|
            ≤ 1 * wgTransFreq L n₁ n₂ * M₀ * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul hc1_le hk1_le (by positivity) zero_le_one)
                (hh_b _ hx0) (abs_nonneg _) (mul_nonneg zero_le_one hWT_pos.le)) hTCC (abs_nonneg _)
                (mul_nonneg (by positivity) hM₀)
          _ = wgTransFreq L n₁ n₂ * M₀ := by ring
    have hd2_le : |dirDerivR b3 2 fd x| ≤ wgTransFreq L n₁ n₂ * M₀ := by
      dsimp only [fd]
      match d with
      | 0 => rw [dirDerivR_shearWaveguide_0, abs_zero]; exact mul_nonneg hWT_pos.le hM₀
      | 1 =>
        rw [dirDerivR_shearWaveguide_1 hL hh]
        simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hr_pos),
          abs_of_pos (by positivity : 0 < Real.pi * ((n₂ : ℝ) + 1) / L)]
        calc (((n₂ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
              |h (x 0)| * |shearTransCC L n₁ n₂ x|
            ≤ 1 * wgTransFreq L n₁ n₂ * M₀ * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul hc2_le hk2_le (by positivity) zero_le_one)
                (hh_b _ hx0) (abs_nonneg _) (mul_nonneg zero_le_one hWT_pos.le)) hTCC (abs_nonneg _)
                (mul_nonneg (by positivity) hM₀)
          _ = wgTransFreq L n₁ n₂ * M₀ := by ring
      | 2 =>
        rw [dirDerivR_shearWaveguide_2 hL hh]
        simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hr_pos),
          abs_of_pos (by positivity : 0 < Real.pi * ((n₂ : ℝ) + 1) / L)]
        calc (((n₁ : ℝ) + 1) / shearRadius n₁ n₂) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
              |h (x 0)| * |shearTransSS L n₁ n₂ x|
            ≤ 1 * wgTransFreq L n₁ n₂ * M₀ * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul hc1_le hk2_le (by positivity) zero_le_one)
                (hh_b _ hx0) (abs_nonneg _) (mul_nonneg zero_le_one hWT_pos.le)) hTSS (abs_nonneg _)
                (mul_nonneg (by positivity) hM₀)
          _ = wgTransFreq L n₁ n₂ * M₀ := by ring
    rw [Fin.sum_univ_three]
    have hsq0 : fd x ^ 2 ≤ M₀ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM₀])
    have hsq_d0 : dirDerivR b3 0 fd x ^ 2 ≤ M₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM₁])
    have hsq_d1 : dirDerivR b3 1 fd x ^ 2 ≤ (wgTransFreq L n₁ n₂ * M₀) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hWT_pos.le hM₀)])
    have hsq_d2 : dirDerivR b3 2 fd x ^ 2 ≤ (wgTransFreq L n₁ n₂ * M₀) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hWT_pos.le hM₀)])
    dsimp only [B]
    nlinarith [mul_nonneg hWT_pos.le hM₀, mul_nonneg hM₀ hM₁]
  have hint_lhs := hint_f.add hint_sum
  have hint_rhs : IntegrableOn (fun _ : R3 => B ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L continuous_const
  refine (MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs (measurableSet_boxSetND b3 L)
    hpt).trans_eq ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
    ENNReal.toReal_ofReal (by positivity)]

/-- Propagating top-face (`F_+`) 3D divergence-free shear waveguide (`μ(n₁, n₂) ≤ ω / √μ`). -/
noncomputable def topFaceShearProp (L mu ω : ℝ) (n₁ n₂ : ℕ) : R3 → R3 :=
  shearWaveguide L (fun t => Real.sin (wgPropFreq L (ω / Real.sqrt mu) n₁ n₂ * (t + L / 2))) n₁ n₂

/-- Propagating bottom-face (`F_-`) 3D divergence-free shear waveguide (`μ(m₁, m₂) ≤ ω / √μ`). -/
noncomputable def botFaceShearProp (L mu ω : ℝ) (m₁ m₂ : ℕ) : R3 → R3 :=
  shearWaveguide L (fun t => Real.sin (wgPropFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - t))) m₁ m₂

/-- Evanescent top-face (`F_+`) 3D divergence-free shear waveguide (`μ(n₁, n₂) ≥ ω / √μ`). -/
noncomputable def topFaceShearEvan (L mu ω : ℝ) (n₁ n₂ : ℕ) : R3 → R3 :=
  shearWaveguide L (fun t => Real.sinh (wgEvanFreq L (ω / Real.sqrt mu) n₁ n₂ * (t + L / 2))) n₁ n₂

/-- Evanescent bottom-face (`F_-`) 3D divergence-free shear waveguide (`μ(m₁, m₂) ≥ ω / √μ`). -/
noncomputable def botFaceShearEvan (L mu ω : ℝ) (m₁ m₂ : ℕ) : R3 → R3 :=
  shearWaveguide L (fun t => Real.sinh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - t))) m₁ m₂

private lemma contDiff_sin_add (α c : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ => Real.sin (α * (t + c))) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

private lemma contDiff_sin_sub (α c : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ => Real.sin (α * (c - t))) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

private lemma contDiff_sinh_add (α c : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ => Real.sinh (α * (t + c))) :=
  Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

private lemma contDiff_sinh_sub (α c : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ => Real.sinh (α * (c - t))) :=
  Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

lemma topFaceShearProp_contDiff (L mu ω : ℝ) (n₁ n₂ : ℕ) {k : WithTop ℕ∞} :
    ∀ d : Fin 3, ContDiff ℝ k (fun x : R3 => topFaceShearProp L mu ω n₁ n₂ x d) :=
  shearWaveguide_contDiff (contDiff_sin_add _ _) n₁ n₂

lemma botFaceShearProp_contDiff (L mu ω : ℝ) (m₁ m₂ : ℕ) {k : WithTop ℕ∞} :
    ∀ d : Fin 3, ContDiff ℝ k (fun x : R3 => botFaceShearProp L mu ω m₁ m₂ x d) :=
  shearWaveguide_contDiff (contDiff_sin_sub _ _) m₁ m₂

lemma topFaceShearEvan_contDiff (L mu ω : ℝ) (n₁ n₂ : ℕ) {k : WithTop ℕ∞} :
    ∀ d : Fin 3, ContDiff ℝ k (fun x : R3 => topFaceShearEvan L mu ω n₁ n₂ x d) :=
  shearWaveguide_contDiff (contDiff_sinh_add _ _) n₁ n₂

lemma botFaceShearEvan_contDiff (L mu ω : ℝ) (m₁ m₂ : ℕ) {k : WithTop ℕ∞} :
    ∀ d : Fin 3, ContDiff ℝ k (fun x : R3 => botFaceShearEvan L mu ω m₁ m₂ x d) :=
  shearWaveguide_contDiff (contDiff_sinh_sub _ _) m₁ m₂

lemma topFaceShearProp_dataOffTopFace {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ) (n₁ n₂ : ℕ) :
    NavierDataOffTopFace L lam mu (topFaceShearProp L mu ω n₁ n₂) :=
  shearWaveguide_dataOffTopFace hL lam mu (contDiff_sin_add _ _)
    (by ring_nf; exact Real.sin_zero) n₁ n₂

lemma botFaceShearProp_dataOffBotFace {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ) (m₁ m₂ : ℕ) :
    NavierDataOffBotFace L lam mu (botFaceShearProp L mu ω m₁ m₂) :=
  shearWaveguide_dataOffBotFace hL lam mu (contDiff_sin_sub _ _)
    (by ring_nf; exact Real.sin_zero) m₁ m₂

lemma topFaceShearEvan_dataOffTopFace {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ) (n₁ n₂ : ℕ) :
    NavierDataOffTopFace L lam mu (topFaceShearEvan L mu ω n₁ n₂) :=
  shearWaveguide_dataOffTopFace hL lam mu (contDiff_sinh_add _ _)
    (by ring_nf; exact Real.sinh_zero) n₁ n₂

lemma botFaceShearEvan_dataOffBotFace {L : ℝ} (hL : 0 < L) (lam mu ω : ℝ) (m₁ m₂ : ℕ) :
    NavierDataOffBotFace L lam mu (botFaceShearEvan L mu ω m₁ m₂) :=
  shearWaveguide_dataOffBotFace hL lam mu (contDiff_sinh_sub _ _)
    (by ring_nf; exact Real.sinh_zero) m₁ m₂

private lemma hasDerivAt_mul_sub (α c s : ℝ) :
    HasDerivAt (fun u : ℝ => α * (c - u)) (-α) s := by
  simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
    ((hasDerivAt_const s c).sub (hasDerivAt_id s)).const_mul α

private lemma second_deriv_sin_add (α c : ℝ) :
    ∀ t : ℝ, deriv (deriv (fun s : ℝ => Real.sin (α * (s + c)))) t =
      -(α ^ 2) * Real.sin (α * (t + c)) := by
  have hd1 : deriv (fun s : ℝ => Real.sin (α * (s + c))) =
      fun s => α * Real.cos (α * (s + c)) := by
    ext s
    have h1 : HasDerivAt (fun u : ℝ => α * (u + c)) α s := by
      simpa using ((hasDerivAt_id s).add_const c).const_mul α
    exact (((Real.hasDerivAt_sin _).comp s h1).congr_deriv (mul_comm _ _)).deriv
  intro t
  rw [hd1]
  have h1 : HasDerivAt (fun u : ℝ => α * (u + c)) α t := by
    simpa using ((hasDerivAt_id t).add_const c).const_mul α
  have h2 : HasDerivAt (fun u : ℝ => α * Real.cos (α * (u + c)))
      (-(α ^ 2) * Real.sin (α * (t + c))) t := by
    convert (h1.cos.const_mul α) using 1; ring
  exact h2.deriv

private lemma second_deriv_sin_sub (α c : ℝ) :
    ∀ t : ℝ, deriv (deriv (fun s : ℝ => Real.sin (α * (c - s)))) t =
      -(α ^ 2) * Real.sin (α * (c - t)) := by
  have hd1 : deriv (fun s : ℝ => Real.sin (α * (c - s))) =
      fun s => -α * Real.cos (α * (c - s)) := by
    ext s
    have h1 : HasDerivAt (fun u : ℝ => Real.sin (α * (c - u)))
        (-α * Real.cos (α * (c - s))) s := by
      convert (hasDerivAt_mul_sub α c s).sin using 1; ring
    exact h1.deriv
  intro t
  rw [hd1]
  have h2 : HasDerivAt (fun u : ℝ => -α * Real.cos (α * (c - u)))
      (-(α ^ 2) * Real.sin (α * (c - t))) t := by
    convert ((hasDerivAt_mul_sub α c t).cos.const_mul (-α)) using 1; ring
  exact h2.deriv

private lemma second_deriv_sinh_add (α c : ℝ) :
    ∀ t : ℝ, deriv (deriv (fun s : ℝ => Real.sinh (α * (s + c)))) t =
      α ^ 2 * Real.sinh (α * (t + c)) := by
  have hd1 : deriv (fun s : ℝ => Real.sinh (α * (s + c))) =
      fun s => α * Real.cosh (α * (s + c)) := by
    ext s
    have h1 : HasDerivAt (fun u : ℝ => α * (u + c)) α s := by
      simpa using ((hasDerivAt_id s).add_const c).const_mul α
    exact (((Real.hasDerivAt_sinh _).comp s h1).congr_deriv (mul_comm _ _)).deriv
  intro t
  rw [hd1]
  have h1 : HasDerivAt (fun u : ℝ => α * (u + c)) α t := by
    simpa using ((hasDerivAt_id t).add_const c).const_mul α
  have h2 : HasDerivAt (fun u : ℝ => α * Real.cosh (α * (u + c)))
      (α ^ 2 * Real.sinh (α * (t + c))) t := by
    convert (h1.cosh.const_mul α) using 1; ring
  exact h2.deriv

private lemma second_deriv_sinh_sub (α c : ℝ) :
    ∀ t : ℝ, deriv (deriv (fun s : ℝ => Real.sinh (α * (c - s)))) t =
      α ^ 2 * Real.sinh (α * (c - t)) := by
  have hd1 : deriv (fun s : ℝ => Real.sinh (α * (c - s))) =
      fun s => -α * Real.cosh (α * (c - s)) := by
    ext s
    have h1 : HasDerivAt (fun u : ℝ => Real.sinh (α * (c - u)))
        (-α * Real.cosh (α * (c - s))) s := by
      convert (hasDerivAt_mul_sub α c s).sinh using 1; ring
    exact h1.deriv
  intro t
  rw [hd1]
  have h2 : HasDerivAt (fun u : ℝ => -α * Real.cosh (α * (c - u)))
      (α ^ 2 * Real.sinh (α * (c - t))) t := by
    convert ((hasDerivAt_mul_sub α c t).cosh.const_mul (-α)) using 1; ring
  exact h2.deriv

theorem navierLameOp_topFaceShearProp_zero {L : ℝ} (hL : 0 < L) (lam : ℝ) {mu ω : ℝ}
    (hmu : 0 < mu) {n₁ n₂ : ℕ}
    (hprop : wgTransFreq L n₁ n₂ ^ 2 ≤ (ω / Real.sqrt mu) ^ 2) (x : R3) :
    navierLameOp lam mu ω (topFaceShearProp L mu ω n₁ n₂) x = 0 := by
  refine navierLameOp_shearWaveguide_eq_zero hL lam hmu (contDiff_sin_add _ _)
    n₁ n₂ (fun t => ?_) x
  rw [second_deriv_sin_add]
  unfold wgPropFreq
  rw [Real.sq_sqrt (sub_nonneg.mpr hprop)]
  ring

theorem navierLameOp_botFaceShearProp_zero {L : ℝ} (hL : 0 < L) (lam : ℝ) {mu ω : ℝ}
    (hmu : 0 < mu) {m₁ m₂ : ℕ}
    (hprop : wgTransFreq L m₁ m₂ ^ 2 ≤ (ω / Real.sqrt mu) ^ 2) (x : R3) :
    navierLameOp lam mu ω (botFaceShearProp L mu ω m₁ m₂) x = 0 := by
  refine navierLameOp_shearWaveguide_eq_zero hL lam hmu (contDiff_sin_sub _ _)
    m₁ m₂ (fun t => ?_) x
  rw [second_deriv_sin_sub]
  unfold wgPropFreq
  rw [Real.sq_sqrt (sub_nonneg.mpr hprop)]
  ring

theorem navierLameOp_topFaceShearEvan_zero {L : ℝ} (hL : 0 < L) (lam : ℝ) {mu ω : ℝ}
    (hmu : 0 < mu) {n₁ n₂ : ℕ}
    (hevan : (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L n₁ n₂ ^ 2) (x : R3) :
    navierLameOp lam mu ω (topFaceShearEvan L mu ω n₁ n₂) x = 0 := by
  refine navierLameOp_shearWaveguide_eq_zero hL lam hmu (contDiff_sinh_add _ _)
    n₁ n₂ (fun t => ?_) x
  rw [second_deriv_sinh_add]
  unfold wgEvanFreq
  rw [Real.sq_sqrt (sub_nonneg.mpr hevan)]

theorem navierLameOp_botFaceShearEvan_zero {L : ℝ} (hL : 0 < L) (lam : ℝ) {mu ω : ℝ}
    (hmu : 0 < mu) {m₁ m₂ : ℕ}
    (hevan : (ω / Real.sqrt mu) ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2) (x : R3) :
    navierLameOp lam mu ω (botFaceShearEvan L mu ω m₁ m₂) x = 0 := by
  refine navierLameOp_shearWaveguide_eq_zero hL lam hmu (contDiff_sinh_sub _ _)
    m₁ m₂ (fun t => ?_) x
  rw [second_deriv_sinh_sub]
  unfold wgEvanFreq
  rw [Real.sq_sqrt (sub_nonneg.mpr hevan)]

lemma norm_topFaceShearProp_le_one (L mu ω : ℝ) (n₁ n₂ : ℕ) (x : R3) :
    ‖topFaceShearProp L mu ω n₁ n₂ x‖ ≤ 1 :=
  (norm_shearWaveguide_le _ _ _ _ _).trans (Real.abs_sin_le_one _)

lemma norm_botFaceShearProp_le_one (L mu ω : ℝ) (m₁ m₂ : ℕ) (x : R3) :
    ‖botFaceShearProp L mu ω m₁ m₂ x‖ ≤ 1 :=
  (norm_shearWaveguide_le _ _ _ _ _).trans (Real.abs_sin_le_one _)

lemma norm_embH1Vec_botFaceShearProp_le {L mu ω : ℝ} (hL : 0 < L) (_hmu : 0 < mu) (hω : 0 ≤ ω)
    {m₁ m₂ : ℕ} (hprop : wgTransFreq L m₁ m₂ ^ 2 ≤ (ω / Real.sqrt mu) ^ 2) :
    ‖embH1Vec L hL (botFaceShearProp L mu ω m₁ m₂) (botFaceShearProp_contDiff L mu ω m₁ m₂)‖ ≤
      Real.sqrt (L ^ 3) * (1 + 3 * (ω / Real.sqrt mu)) := by
  set ks : ℝ := ω / Real.sqrt mu
  have hks_nn : 0 ≤ ks := div_nonneg hω (Real.sqrt_nonneg _)
  have hWT_le : wgTransFreq L m₁ m₂ ≤ ks :=
    (Real.sqrt_sq (wgTransFreq_pos hL m₁ m₂).le).symm.trans_le
      ((Real.sqrt_le_sqrt hprop).trans_eq (Real.sqrt_sq hks_nn))
  have hWP_nn : 0 ≤ wgPropFreq L ks m₁ m₂ := Real.sqrt_nonneg _
  have hWP_le : wgPropFreq L ks m₁ m₂ ≤ ks := by
    calc wgPropFreq L ks m₁ m₂
        ≤ Real.sqrt (ks ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = ks := Real.sqrt_sq hks_nn
  have h1 := norm_embH1Vec_shearWaveguide_le hL zero_le_one hks_nn (contDiff_sin_sub _ _)
    m₁ m₂ (fun t _ => Real.abs_sin_le_one _) (fun t _ => by
      have hd : deriv (fun s : ℝ => Real.sin (wgPropFreq L ks m₁ m₂ * (L / 2 - s))) t =
          -wgPropFreq L ks m₁ m₂ * Real.cos (wgPropFreq L ks m₁ m₂ * (L / 2 - t)) :=
        (((Real.hasDerivAt_sin _).comp t
          (hasDerivAt_mul_sub (wgPropFreq L ks m₁ m₂) (L / 2) t)).congr_deriv (by ring)).deriv
      rw [hd, abs_mul, abs_neg, abs_of_nonneg hWP_nn]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hWP_nn).trans_eq (mul_one _)
        |>.trans hWP_le)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))

private lemma abs_sinh_le_exp_of_le {u M : ℝ} (hu_nn : 0 ≤ u) (hu_le : u ≤ M) :
    |Real.sinh u| ≤ Real.exp M := by
  have h1 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < Real.exp (-u) := Real.exp_pos _
  have h3 : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr hu_le
  rw [Real.sinh_eq, abs_of_nonneg (by linarith)]
  linarith

private lemma abs_cosh_le_exp_of_le {u M : ℝ} (hu_nn : 0 ≤ u) (hu_le : u ≤ M) :
    |Real.cosh u| ≤ Real.exp M := by
  have h1 : Real.exp u ≤ Real.exp M := Real.exp_le_exp.mpr hu_le
  have h2 : Real.exp (-u) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_pos (Real.cosh_pos u), Real.cosh_eq]
  linarith

lemma norm_topFaceShearEvan_le {L mu ω : ℝ} (_hL : 0 < L) (n₁ n₂ : ℕ)
    {x : R3} (hx : x ∈ closedBox3 L) :
    ‖topFaceShearEvan L mu ω n₁ n₂ x‖ ≤
      Real.exp (wgEvanFreq L (ω / Real.sqrt mu) n₁ n₂ * L) := by
  refine (norm_shearWaveguide_le _ _ _ _ _).trans ?_
  have hx0 := dfh_mem_closedBox3_coord hx 0
  have hγ_nn : 0 ≤ wgEvanFreq L (ω / Real.sqrt mu) n₁ n₂ := Real.sqrt_nonneg _
  exact abs_sinh_le_exp_of_le (mul_nonneg hγ_nn (by linarith [hx0.1]))
    (mul_le_mul_of_nonneg_left (by linarith [hx0.2]) hγ_nn)

lemma norm_botFaceShearEvan_le {L mu ω : ℝ} (_hL : 0 < L) (m₁ m₂ : ℕ)
    {x : R3} (hx : x ∈ closedBox3 L) :
    ‖botFaceShearEvan L mu ω m₁ m₂ x‖ ≤
      Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L) := by
  refine (norm_shearWaveguide_le _ _ _ _ _).trans ?_
  have hx0 := dfh_mem_closedBox3_coord hx 0
  have hγ_nn : 0 ≤ wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ := Real.sqrt_nonneg _
  exact abs_sinh_le_exp_of_le (mul_nonneg hγ_nn (by linarith [hx0.2]))
    (mul_le_mul_of_nonneg_left (by linarith [hx0.1]) hγ_nn)

lemma norm_embH1Vec_botFaceShearEvan_le {L mu ω : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) :
    ‖embH1Vec L hL (botFaceShearEvan L mu ω m₁ m₂) (botFaceShearEvan_contDiff L mu ω m₁ m₂)‖ ≤
      Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) *
        Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L) := by
  have hγ_nn : 0 ≤ wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ := Real.sqrt_nonneg _
  have hγ_le : wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ ≤ wgTransFreq L m₁ m₂ := by
    calc wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂
        ≤ Real.sqrt (wgTransFreq L m₁ m₂ ^ 2) :=
          Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = wgTransFreq L m₁ m₂ := Real.sqrt_sq (wgTransFreq_pos hL m₁ m₂).le
  have hE_pos : 0 < Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L) := Real.exp_pos _
  have h1 := norm_embH1Vec_shearWaveguide_le hL hE_pos.le (mul_nonneg hγ_nn hE_pos.le)
    (contDiff_sinh_sub (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂) (L / 2))
    m₁ m₂ (fun t ht =>
      abs_sinh_le_exp_of_le (mul_nonneg hγ_nn (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hγ_nn))
    (fun t ht => by
      have hd : deriv (fun s : ℝ =>
            Real.sinh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - s))) t =
          -wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ *
            Real.cosh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - t)) := by
        have h2 : HasDerivAt (fun s : ℝ =>
              Real.sinh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - s)))
            (-wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ *
              Real.cosh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - t))) t := by
          have hc : HasDerivAt (fun s : ℝ =>
                Real.sinh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - s)))
              (Real.cosh (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * (L / 2 - t)) *
                (-wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂)) t :=
            (Real.hasDerivAt_sinh _).comp t
              (hasDerivAt_mul_sub (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂) (L / 2) t)
          convert hc using 1; ring
        exact h2.deriv
      rw [hd, abs_mul, abs_neg, abs_of_nonneg hγ_nn]
      exact mul_le_mul_of_nonneg_left
        (abs_cosh_le_exp_of_le (mul_nonneg hγ_nn (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hγ_nn)) hγ_nn)
  calc ‖embH1Vec L hL (botFaceShearEvan L mu ω m₁ m₂) _‖
      ≤ Real.sqrt (L ^ 3) * ((1 + 2 * wgTransFreq L m₁ m₂) *
          Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L) +
        wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ *
          Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L)) := h1
    _ ≤ Real.sqrt (L ^ 3) * ((1 + 2 * wgTransFreq L m₁ m₂) *
          Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L) +
        wgTransFreq L m₁ m₂ *
          Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L)) := by gcongr
    _ = Real.sqrt (L ^ 3) * (1 + 3 * wgTransFreq L m₁ m₂) *
          Real.exp (wgEvanFreq L (ω / Real.sqrt mu) m₁ m₂ * L) := by ring

/-! ### Section 3: Single-Field `F_+ × F_-` Extraction,
Cubic 8-Sign Polarization & 64-Term `cos × cos` Identity -/

/-- **Single-Field `F_+ × F_-` Leading-Order Extraction (`g = ε • U`):**
For any `m ∈ Icc 1 N` with matched lower orders `q_j = p_j` (`j < m`), any `C²` top-face linear
Navier–Lamé solution `U` (`‖U‖ ≤ M_U` on `closedBox3 L`), any `C²` bottom-face linear Navier–Lamé
solution `w` (`‖w‖ ≤ M_W` on `closedBox3 L`), and any `0 < ε` with
`ε * M_U ≤ navierPolyRadius L lam mu M_q N ω`, setting `g = ε • U` yields an explicit bound on
`∫_{Q_L} (q_m - p_m) ‖U‖^{2m} ⟨U, w⟩ dx`. -/
theorem navier_disjoint_single_extract
    {L lam mu ω M_q δ M_U M_W ε : ℝ} {N m : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (_hδ : 0 ≤ δ) (hMU : 0 ≤ M_U) (_hMW : 0 ≤ M_W) (hε : 0 < ε)
    (hε_rad : ε * M_U ≤ navierPolyRadius L lam mu M_q N ω)
    (hm : m ∈ Finset.Icc 1 N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hmatch : ∀ j ∈ Finset.Icc 1 (m - 1), ∀ x ∈ closedBox3 L, q j x = p j x)
    {U w : R3 → R3}
    (hU2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => U x d))
    (hU_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω U x = 0)
    (hU_top : NavierDataOffTopFace L lam mu U)
    (hU_b : ∀ x ∈ closedBox3 L, ‖U x‖ ≤ M_U)
    (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0)
    (hw_bot : NavierDataOffBotFace L lam mu w)
    (hw_b : ∀ x ∈ closedBox3 L, ‖w x‖ ≤ M_W)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
        δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖) :
    |∫ x in boxSetND b3 L, (q m x - p m x) * (‖U x‖ ^ (2 * m) * ⟪U x, w x⟫_ℝ)| ≤
      (δ * ‖embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))‖) / ε ^ (2 * m + 1) +
      L ^ 3 * M_W *
        (4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
          (navierGreenBoundConst L lam mu ω + 1)) *
        M_U ^ (2 * m + 3) * ε ^ 2 := by
  set g : R3 → R3 := fun x => ε • U x
  have hU_c : Continuous U := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hU2 d).continuous
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have hg_c : Continuous g := hU_c.const_smul ε
  have hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d) :=
    fun d => contDiff_const.mul (hU2 d)
  have hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0 := by
    intro x hx
    have heq : g = fun y => ε • U y + (0 : ℝ) • (0 : R3) := by ext y d; simp [g]
    have h0_sol : navierLameOp lam mu ω (fun _ => (0 : R3)) x = 0 := by
      have hd0 : ∀ i : Fin 3, dirDerivR b3 i (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := by
        intro i; ext z; simp [dirDerivR]
      ext d
      simp only [navierLameOp, PiLp.zero_apply, WithLp.ofLp_toLp, hd0, Finset.sum_const_zero]
      ring
    rw [heq, navierLameOp_linear_comb_zero hU2 (fun _ => contDiff_const) (hU_sol x hx) h0_sol]
  have hg_top : NavierDataOffTopFace L lam mu g :=
    navierDataOffTopFace_smul (fun d => (hU2 d).of_le (by norm_num)) hU_top
  have hg_norm : ‖restrictBox3Vec L g hg_c‖ ≤ ε * M_U := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hε.le hMU)]
    intro x
    change ‖ε • U x.1‖ ≤ ε * M_U
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hU_b x.1 x.2) hε.le
  have hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω :=
    hg_norm.trans hε_rad
  have hsub := weakNavierCauchyMap_sub_eq hL hg hMq hq_c hq_b hp_c hp_b g
    (fun d => (hg2 d).of_le (by norm_num)) hg_c hsmall hw2 hw_sol
  have hdat := hdata g hg2 hg_c hg_sol hg_top hsmall w hw2 hw_sol hw_bot
  rw [hsub] at hdat
  have hrem := norm_navierPolyNonlin_sub_main_le hL hg hMq hm hq_c hq_b hp_c hp_b hmatch
    g hg_c hg_norm hε_rad
  set C_rem : ℝ := 4 ^ (m + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
    (navierGreenBoundConst L lam mu ω + 1)
  have hCrem_nn : 0 ≤ C_rem := by
    dsimp only [C_rem]
    have hG := navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hg.1.le
    positivity
  set ΔN : R3 → R3 := fun x =>
    navierPolyNonlin N q (weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall) x -
    navierPolyNonlin N p (weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall) x
  set M_main : R3 → R3 := fun x => (q m x - p m x) • (‖g x‖ ^ (2 * m) • g x)
  have hΔN_c : Continuous ΔN :=
    (continuous_navierPolyNonlin hq_c
      (continuous_weakNavierPolySolC hL hg hMq hq_c hq_b g hg_c hsmall)).sub
      (continuous_navierPolyNonlin hp_c
        (continuous_weakNavierPolySolC hL hg hMq hp_c hp_b g hg_c hsmall))
  have hMm_c : Continuous M_main :=
    ((hq_c m hm).sub (hp_c m hm)).smul ((hg_c.norm.pow (2 * m)).smul hg_c)
  have hint_diff :
      |(∫ x in boxSetND b3 L, ⟪M_main x, w x⟫_ℝ) - (∫ x in boxSetND b3 L, ⟪ΔN x, w x⟫_ℝ)| ≤
        L ^ 3 * M_W * C_rem * (ε * M_U) ^ (2 * m + 3) := by
    rw [← MeasureTheory.integral_sub
      (integrableOn_boxSetND_of_continuousR b3 L (hMm_c.inner hw_c))
      (integrableOn_boxSetND_of_continuousR b3 L (hΔN_c.inner hw_c))]
    have hnorm : |∫ x in boxSetND b3 L, (⟪M_main x, w x⟫_ℝ - ⟪ΔN x, w x⟫_ℝ)| ≤
        ∫ x in boxSetND b3 L, |⟪M_main x, w x⟫_ℝ - ⟪ΔN x, w x⟫_ℝ| := by
      simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (f := fun x : R3 => ⟪M_main x, w x⟫_ℝ - ⟪ΔN x, w x⟫_ℝ)
        (μ := volume.restrict (boxSetND b3 L))
    refine hnorm.trans ?_
    have hi_l := ((integrableOn_boxSetND_of_continuousR b3 L (hMm_c.inner hw_c)).sub
      (integrableOn_boxSetND_of_continuousR b3 L (hΔN_c.inner hw_c))).abs
    have hi_r := integrableOn_boxSetND_of_continuousR b3 L
      (f := fun _ => M_W * (C_rem * (ε * M_U) ^ (2 * m + 3))) continuous_const
    refine (MeasureTheory.setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND b3 L)
      fun x hx => ?_).trans_eq ?_
    · have hxcl := dfh_boxSetND_subset_closedBox3 hx
      change |⟪M_main x, w x⟫_ℝ - ⟪ΔN x, w x⟫_ℝ| ≤ M_W * (C_rem * (ε * M_U) ^ (2 * m + 3))
      rw [abs_sub_comm, ← inner_sub_left]
      calc |⟪ΔN x - M_main x, w x⟫_ℝ|
          ≤ ‖ΔN x - M_main x‖ * ‖w x‖ := abs_real_inner_le_norm _ _
        _ ≤ (C_rem * (ε * M_U) ^ (2 * m + 3)) * M_W :=
            mul_le_mul (hrem x hxcl) (hw_b x hxcl) (norm_nonneg _)
              (mul_nonneg hCrem_nn (pow_nonneg (mul_nonneg hε.le hMU) _))
        _ = M_W * (C_rem * (ε * M_U) ^ (2 * m + 3)) := by ring
    · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
      ring
  have hMm_bd : |∫ x in boxSetND b3 L, ⟪M_main x, w x⟫_ℝ| ≤
      δ * ‖embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))‖ +
      L ^ 3 * M_W * C_rem * (ε * M_U) ^ (2 * m + 3) := by
    have htri := abs_sub_le (∫ x in boxSetND b3 L, ⟪M_main x, w x⟫_ℝ)
      (∫ x in boxSetND b3 L, ⟪ΔN x, w x⟫_ℝ) 0
    simp only [sub_zero] at htri
    linarith [htri, hdat, hint_diff]
  have hscale : (∫ x in boxSetND b3 L, ⟪M_main x, w x⟫_ℝ) =
      ε ^ (2 * m + 1) *
        (∫ x in boxSetND b3 L, (q m x - p m x) * (‖U x‖ ^ (2 * m) * ⟪U x, w x⟫_ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [M_main, g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow, smul_smul,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    rw [pow_succ ε (2 * m)]
    ring
  rw [hscale, abs_mul, abs_of_pos (pow_pos hε (2 * m + 1))] at hMm_bd
  have hpow_pos : 0 < ε ^ (2 * m + 1) := pow_pos hε (2 * m + 1)
  rw [← le_div_iff₀' hpow_pos] at hMm_bd
  refine hMm_bd.trans_eq ?_
  rw [add_div, mul_pow ε M_U (2 * m + 3),
    show (2 * m + 3 : ℕ) = (2 * m + 1) + 2 by omega, pow_add ε (2 * m + 1) 2]
  field_simp [hpow_pos.ne']

/-- Exact 8-sign (`{-1, +1}³`) cubic polarization identity on `ℝ³`:
averaging `(s₁ s₂ s₃) * ‖s₁ u₁ + s₂ u₂ + s₂ u₃‖² ⟨s₁ u₁ + s₂ u₂ +
  s₃ u₃, w⟩` over `(s₁, s₂, s₃) ∈ {-1, 1}³`
isolates `2 * (⟨u₁, u₂⟩⟨u₃, w⟩ + ⟨u₁, u₃⟩⟨u₂, w⟩ + ⟨u₂, u₃⟩⟨u₁, w⟩)`. -/
lemma cubic_eight_sign_polarize_id (u₁ u₂ u₃ w : R3) :
    (1 / 8 : ℝ) *
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
        (boolSign b₁ * boolSign b₂ * boolSign b₃) *
          (‖boolSign b₁ • u₁ + boolSign b₂ • u₂ + boolSign b₃ • u₃‖ ^ 2 *
            ⟪boolSign b₁ • u₁ + boolSign b₂ • u₂ + boolSign b₃ • u₃, w⟫_ℝ)) =
      2 * (⟪u₁, u₂⟫_ℝ * ⟪u₃, w⟫_ℝ + ⟪u₁, u₃⟫_ℝ * ⟪u₂, w⟫_ℝ + ⟪u₂, u₃⟫_ℝ * ⟪u₁, w⟫_ℝ) := by
  have hnorm_sq : ∀ v : R3, ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := fun v => (real_inner_self_eq_norm_sq v).symm
  simp_rw [hnorm_sq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_comm u₁ u₂, real_inner_comm u₁ u₃, real_inner_comm u₂ u₃]
  simp only [Fintype.sum_bool, boolSign, ↓reduceIte, Bool.false_eq_true]
  ring

/-- **Cubic (`m = 1`) 3-Source + 1-Receiver Disjoint-Face Extraction:**
Combines `navier_disjoint_single_extract` across the 8 sign combinations `b₁, b₂, b₃ : Bool`
of `U = ± u₁ ± u₂ ± u₃` (`‖U‖ ≤ 3`). -/
theorem navier_disjoint_cubic_polarize
    {L lam mu ω M_q δ ε : ℝ} {N : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hε_rad : 3 * ε ≤ navierPolyRadius L lam mu M_q N ω)
    (hN1 : 1 ≤ N)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    {u₁ u₂ u₃ w : R3 → R3}
    (hu₁2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₁ x d))
    (hu₂2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₂ x d))
    (hu₃2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => u₃ x d))
    (hu₁_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₁ x = 0)
    (hu₂_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₂ x = 0)
    (hu₃_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω u₃ x = 0)
    (hu₁_top : NavierDataOffTopFace L lam mu u₁)
    (hu₂_top : NavierDataOffTopFace L lam mu u₂)
    (hu₃_top : NavierDataOffTopFace L lam mu u₃)
    (hu₁_b : ∀ x ∈ closedBox3 L, ‖u₁ x‖ ≤ 1)
    (hu₂_b : ∀ x ∈ closedBox3 L, ‖u₂ x‖ ≤ 1)
    (hu₃_b : ∀ x ∈ closedBox3 L, ‖u₃ x‖ ≤ 1)
    (hw2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w x d))
    (hw_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w x = 0)
    (hw_bot : NavierDataOffBotFace L lam mu w)
    (hw_b : ∀ x ∈ closedBox3 L, ‖w x‖ ≤ 1)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
        δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖) :
    |∫ x in boxSetND b3 L, (q 1 x - p 1 x) *
        (2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w x⟫_ℝ +
          ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ))| ≤
      (δ * ‖embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))‖) / ε ^ 3 +
      L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
        (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ 5 * ε ^ 2 := by
  have hm1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hmatch : ∀ j ∈ Finset.Icc 1 (1 - 1), ∀ x ∈ closedBox3 L, q j x = p j x := by
    intro j hj; simp at hj
  set B_err : ℝ := (δ * ‖embH1Vec L hL w (fun d => (hw2 d).of_le (by norm_num))‖) / ε ^ 3 +
    L ^ 3 * 1 * (4 ^ (1 + 3) * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
      (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ (2 * 1 + 3) * ε ^ 2
  let U : Bool → Bool → Bool → R3 → R3 := fun b₁ b₂ b₃ x =>
    boolSign b₁ • u₁ x + boolSign b₂ • u₂ x + boolSign b₃ • u₃ x
  have hU_c : ∀ b₁ b₂ b₃, Continuous (U b₁ b₂ b₃) := fun b₁ b₂ b₃ => by
    have hc : ∀ (v : R3 → R3), (∀ d, ContDiff ℝ 2 (fun x => v x d)) → Continuous v :=
      fun v hv => (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
        continuous_pi fun d => (hv d).continuous
    exact (((hc u₁ hu₁2).const_smul (boolSign b₁)).add
      ((hc u₂ hu₂2).const_smul (boolSign b₂))).add
      ((hc u₃ hu₃2).const_smul (boolSign b₃))
  have hw_c : Continuous w := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp <|
    continuous_pi fun d => (hw2 d).continuous
  have hqp_c : Continuous (fun x => q 1 x - p 1 x) := (hq_c 1 hm1).sub (hp_c 1 hm1)
  have heach : ∀ b₁ b₂ b₃ : Bool,
      |∫ x in boxSetND b3 L, (q 1 x - p 1 x) *
        (‖U b₁ b₂ b₃ x‖ ^ 2 * ⟪U b₁ b₂ b₃ x, w x⟫_ℝ)| ≤ B_err := by
    intro b₁ b₂ b₃
    have h12_2 : ∀ d : Fin 3, ContDiff ℝ 2
        (fun x => (boolSign b₁ • u₁ x + boolSign b₂ • u₂ x) d) :=
      fun d => (contDiff_const.mul (hu₁2 d)).add (contDiff_const.mul (hu₂2 d))
    have hU2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => U b₁ b₂ b₃ x d) :=
      fun d => (h12_2 d).add (contDiff_const.mul (hu₃2 d))
    have h12_sol : ∀ x ∈ boxSetND b3 L,
        navierLameOp lam mu ω (fun y => boolSign b₁ • u₁ y + boolSign b₂ • u₂ y) x = 0 :=
      fun x hx => navierLameOp_linear_comb_zero hu₁2 hu₂2 (hu₁_sol x hx) (hu₂_sol x hx)
    have hU_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω (U b₁ b₂ b₃) x = 0 := by
      intro x hx
      have heq : U b₁ b₂ b₃ = fun y =>
          (1 : ℝ) • (boolSign b₁ • u₁ y + boolSign b₂ • u₂ y) + boolSign b₃ • u₃ y := by
        ext y d; simp [U]
      rw [heq]
      exact navierLameOp_linear_comb_zero h12_2 hu₃2 (h12_sol x hx) (hu₃_sol x hx)
    have h12_top : NavierDataOffTopFace L lam mu
        (fun y => boolSign b₁ • u₁ y + boolSign b₂ • u₂ y) :=
      navierDataOffTopFace_linear_comb (fun d => (hu₁2 d).of_le (by norm_num))
        (fun d => (hu₂2 d).of_le (by norm_num)) hu₁_top hu₂_top
    have hU_top : NavierDataOffTopFace L lam mu (U b₁ b₂ b₃) := by
      have heq : U b₁ b₂ b₃ = fun y =>
          (1 : ℝ) • (boolSign b₁ • u₁ y + boolSign b₂ • u₂ y) + boolSign b₃ • u₃ y := by
        ext y d; simp [U]
      rw [heq]
      exact navierDataOffTopFace_linear_comb (fun d => (h12_2 d).of_le (by norm_num))
        (fun d => (hu₃2 d).of_le (by norm_num)) h12_top hu₃_top
    have hU_b : ∀ x ∈ closedBox3 L, ‖U b₁ b₂ b₃ x‖ ≤ 3 := fun x hx => by
      dsimp only [U]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      simp only [norm_smul, Real.norm_eq_abs, abs_boolSign, one_mul]
      linarith [hu₁_b x hx, hu₂_b x hx, hu₃_b x hx]
    have hex := navier_disjoint_single_extract hL hg hMq hδ (by norm_num : (0 : ℝ) ≤ 3)
      zero_le_one hε (by linarith only [hε_rad]) hm1 hq_c hq_b hp_c hp_b hmatch
      hU2 hU_sol hU_top hU_b hw2 hw_sol hw_bot hw_b hdata
    simpa [B_err] using hex
  -- Pull `(1/8) * ∑ b₁, ∑ b₂, ∑ b₃` outside the integral:
  have hint_eq :
      (∫ x in boxSetND b3 L, (q 1 x - p 1 x) *
        (2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w x⟫_ℝ +
          ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ))) =
      (1 / 8 : ℝ) *
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (boolSign b₁ * boolSign b₂ * boolSign b₃) *
            (∫ x in boxSetND b3 L, (q 1 x - p 1 x) *
              (‖U b₁ b₂ b₃ x‖ ^ 2 * ⟪U b₁ b₂ b₃ x, w x⟫_ℝ)) := by
    let T3 : Bool × Bool × Bool → R3 → ℝ := fun b x =>
      (boolSign b.1 * boolSign b.2.1 * boolSign b.2.2) *
        ((q 1 x - p 1 x) * (‖U b.1 b.2.1 b.2.2 x‖ ^ 2 * ⟪U b.1 b.2.1 b.2.2 x, w x⟫_ℝ))
    have hT3_i : ∀ b : Bool × Bool × Bool, IntegrableOn (T3 b) (boxSetND b3 L) volume := fun b =>
      integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (hqp_c.mul (((hU_c b.1 b.2.1 b.2.2).norm.pow 2).mul
          ((hU_c b.1 b.2.1 b.2.2).inner hw_c))))
    have hpt : ∀ x : R3,
        (q 1 x - p 1 x) *
          (2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w x⟫_ℝ +
            ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w x⟫_ℝ)) =
        (1 / 8 : ℝ) * ∑ b : Bool × Bool × Bool, T3 b x := fun x => by
      rw [← cubic_eight_sign_polarize_id (u₁ x) (u₂ x) (u₃ x) (w x)]
      simp only [T3, Fintype.sum_prod_type, Fintype.sum_bool]
      ring
    simp_rw [hpt, MeasureTheory.integral_const_mul]
    congr 1
    rw [sl_integral_finset_sum Finset.univ (fun b _ => hT3_i b)]
    simp only [T3, Fintype.sum_prod_type, Fintype.sum_bool, MeasureTheory.integral_const_mul]
  rw [hint_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have habs_s : ∀ b₁ b₂ b₃ : Bool,
      |(boolSign b₁ * boolSign b₂ * boolSign b₃) *
        (∫ x in boxSetND b3 L, (q 1 x - p 1 x) *
          (‖U b₁ b₂ b₃ x‖ ^ 2 * ⟪U b₁ b₂ b₃ x, w x⟫_ℝ))| ≤ B_err := fun b₁ b₂ b₃ => by
    simp only [abs_mul, abs_boolSign, one_mul]
    exact heach b₁ b₂ b₃
  have hsum8 : |∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      (boolSign b₁ * boolSign b₂ * boolSign b₃) *
        (∫ x in boxSetND b3 L, (q 1 x - p 1 x) *
          (‖U b₁ b₂ b₃ x‖ ^ 2 * ⟪U b₁ b₂ b₃ x, w x⟫_ℝ))| ≤ 8 * B_err := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun b₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun b₂ _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun b₃ _ => habs_s b₁ b₂ b₃).trans_eq ?_
    simp only [Fintype.sum_bool]
    ring
  dsimp only [B_err] at hsum8
  linarith

/-- Sign-group multiplication on `Bool` matching `boolSign (bMul a b) = boolSign a * boolSign b`. -/
def bMul (a b : Bool) : Bool :=
  if a then b else !b

lemma boolSign_bMul (a b : Bool) : boolSign (bMul a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp [bMul, boolSign]

lemma bMul_self_left (a b : Bool) : bMul a (bMul a b) = b := by
  cases a <;> cases b <;> rfl

/-- Unit transverse polarization vector at mode `(A, B)` and sign `(ea, eb)`. -/
noncomputable def shearPol2 (A B : ℕ) (ea eb : Bool) : ℝ × ℝ :=
  let r := Real.sqrt ((A : ℝ) ^ 2 + (B : ℝ) ^ 2)
  (boolSign ea * (A : ℝ) / r, boolSign eb * (B : ℝ) / r)

noncomputable def dot2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

lemma abs_dot2_shearPol2_le_one (A₁ B₁ A₂ B₂ : ℕ) (ea₁ eb₁ ea₂ eb₂ : Bool) :
    |dot2 (shearPol2 A₁ B₁ ea₁ eb₁) (shearPol2 A₂ B₂ ea₂ eb₂)| ≤ 1 := by
  dsimp only [shearPol2, dot2]
  set r1 := Real.sqrt ((A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2)
  set r2 := Real.sqrt ((A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2)
  by_cases hr1 : r1 = 0
  · simp [hr1]
  · by_cases hr2 : r2 = 0
    · simp [hr2]
    · have hr1_sq : r1 ^ 2 ≠ 0 := pow_ne_zero 2 hr1
      have hr2_sq : r2 ^ 2 ≠ 0 := pow_ne_zero 2 hr2
      have hu1 : (boolSign ea₁ * (A₁ : ℝ) / r1) ^ 2 + (boolSign eb₁ * (B₁ : ℝ) / r1) ^ 2 = 1 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, boolSign_sq, boolSign_sq, one_mul, one_mul,
          ← add_div, ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2),
          div_self hr1_sq]
      have hu2 : (boolSign ea₂ * (A₂ : ℝ) / r2) ^ 2 + (boolSign eb₂ * (B₂ : ℝ) / r2) ^ 2 = 1 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, boolSign_sq, boolSign_sq, one_mul, one_mul,
          ← add_div, ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2),
          div_self hr2_sq]
      have hsq : ((boolSign ea₁ * (A₁ : ℝ) / r1) * (boolSign ea₂ * (A₂ : ℝ) / r2) +
          (boolSign eb₁ * (B₁ : ℝ) / r1) * (boolSign eb₂ * (B₂ : ℝ) / r2)) ^ 2 ≤ 1 ^ 2 := by
        nlinarith [sq_nonneg ((boolSign ea₁ * (A₁ : ℝ) / r1) * (boolSign eb₂ * (B₂ : ℝ) / r2) -
          (boolSign eb₁ * (B₁ : ℝ) / r1) * (boolSign ea₂ * (A₂ : ℝ) / r2)),
          sq_nonneg ((boolSign ea₁ * (A₁ : ℝ) / r1) * (boolSign ea₂ * (A₂ : ℝ) / r2) -
            (boolSign eb₁ * (B₁ : ℝ) / r1) * (boolSign eb₂ * (B₂ : ℝ) / r2))]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

/-- Exact 4-term `cos × cos` expansion of the inner product of two transverse shear vectors. -/
lemma shear_pair_inner_eq {L : ℝ} {A₁ B₁ A₂ B₂ : ℕ}
    (hA₁ : 1 ≤ A₁) (hB₁ : 1 ≤ B₁) (hA₂ : 1 ≤ A₂) (hB₂ : 1 ≤ B₂) (h₁ h₂ : ℝ) (x : R3) :
    ⟪shearWaveguide L (fun _ => h₁) (A₁ - 1) (B₁ - 1) x,
     shearWaveguide L (fun _ => h₂) (A₂ - 1) (B₂ - 1) x⟫_ℝ =
      (h₁ * h₂) * ((-1 / 4 : ℝ) *
        ∑ ea : Bool, ∑ eb : Bool,
          dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ ea eb) *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign ea * (A₂ : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign eb * (B₂ : ℝ)) * (x 2 + L / 2) / L)) := by
  have hcA1 : ((A₁ - 1 : ℕ) : ℝ) + 1 = (A₁ : ℝ) := by rw [Nat.cast_sub hA₁]; push_cast; ring
  have hcB1 : ((B₁ - 1 : ℕ) : ℝ) + 1 = (B₁ : ℝ) := by rw [Nat.cast_sub hB₁]; push_cast; ring
  have hcA2 : ((A₂ - 1 : ℕ) : ℝ) + 1 = (A₂ : ℝ) := by rw [Nat.cast_sub hA₂]; push_cast; ring
  have hcB2 : ((B₂ - 1 : ℕ) : ℝ) + 1 = (B₂ : ℝ) := by rw [Nat.cast_sub hB₂]; push_cast; ring
  have hr1 : shearRadius (A₁ - 1) (B₁ - 1) = Real.sqrt ((A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2) := by
    unfold shearRadius; rw [hcA1, hcB1]
  have hr2 : shearRadius (A₂ - 1) (B₂ - 1) = Real.sqrt ((A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2) := by
    unfold shearRadius; rw [hcA2, hcB2]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [shearWaveguide, shearTrans1, shearTrans2, shearPol2, dot2, hcA1, hcB1, hcA2, hcB2,
    hr1, hr2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.inner_apply]
  set α₁ := Real.pi * (A₁ : ℝ) * (x 1 + L / 2) / L
  set α₂ := Real.pi * (A₂ : ℝ) * (x 1 + L / 2) / L
  set β₁ := Real.pi * (B₁ : ℝ) * (x 2 + L / 2) / L
  set β₂ := Real.pi * (B₂ : ℝ) * (x 2 + L / 2) / L
  simp only [Fintype.sum_bool, boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  have ha_p : Real.pi * ((A₁ : ℝ) + (A₂ : ℝ)) * (x 1 + L / 2) / L = α₁ + α₂ := by
    dsimp only [α₁, α₂]; ring
  have ha_m : Real.pi * ((A₁ : ℝ) + -(A₂ : ℝ)) * (x 1 + L / 2) / L = α₁ - α₂ := by
    dsimp only [α₁, α₂]; ring
  have hb_p : Real.pi * ((B₁ : ℝ) + (B₂ : ℝ)) * (x 2 + L / 2) / L = β₁ + β₂ := by
    dsimp only [β₁, β₂]; ring
  have hb_m : Real.pi * ((B₁ : ℝ) + -(B₂ : ℝ)) * (x 2 + L / 2) / L = β₁ - β₂ := by
    dsimp only [β₁, β₂]; ring
  rw [ha_p, ha_m, hb_p, hb_m, Real.cos_add α₁ α₂, Real.cos_sub α₁ α₂,
    Real.cos_add β₁ β₂, Real.cos_sub β₁ β₂]
  ring

private lemma cos_mul_cos_bool (u v : ℝ) :
    Real.cos u * Real.cos v = (1 / 2 : ℝ) * ∑ e : Bool, Real.cos (u + boolSign e * v) := by
  simp only [Fintype.sum_bool, boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
    Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- 64-sign total transverse polarization amplitude for `(A₁, B₁), (A₂, B₂), (A₃, B₃), (A₄, B₄)`
at sign tuple `s = (ea₂, ea₃, ea₄, eb₂, eb₃, eb₄) : (Bool × Bool × Bool) × (Bool × Bool × Bool)`. -/
noncomputable def shearRaw64 (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ)
    (sa sb : Bool × Bool × Bool) : ℝ :=
  let v1 := shearPol2 A₁ B₁ true true
  let v2 := shearPol2 A₂ B₂ sa.1 sb.1
  let v3 := shearPol2 A₃ B₃ sa.2.1 sb.2.1
  let v4 := shearPol2 A₄ B₄ sa.2.2 sb.2.2
  dot2 v1 v2 * dot2 v3 v4 + dot2 v1 v3 * dot2 v2 v4 + dot2 v2 v3 * dot2 v1 v4

lemma abs_shearRaw64_le_three (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ)
    (sa sb : Bool × Bool × Bool) :
    |shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb| ≤ 3 := by
  unfold shearRaw64
  have h12 := abs_dot2_shearPol2_le_one A₁ B₁ A₂ B₂ true true sa.1 sb.1
  have h34 := abs_dot2_shearPol2_le_one A₃ B₃ A₄ B₄ sa.2.1 sb.2.1 sa.2.2 sb.2.2
  have h13 := abs_dot2_shearPol2_le_one A₁ B₁ A₃ B₃ true true sa.2.1 sb.2.1
  have h24 := abs_dot2_shearPol2_le_one A₂ B₂ A₄ B₄ sa.1 sb.1 sa.2.2 sb.2.2
  have h23 := abs_dot2_shearPol2_le_one A₂ B₂ A₃ B₃ sa.1 sb.1 sa.2.1 sb.2.1
  have h14 := abs_dot2_shearPol2_le_one A₁ B₁ A₄ B₄ true true sa.2.2 sb.2.2
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have p1 : |dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ sa.1 sb.1)| *
      |dot2 (shearPol2 A₃ B₃ sa.2.1 sb.2.1) (shearPol2 A₄ B₄ sa.2.2 sb.2.2)| ≤ 1 :=
    (mul_le_mul h12 h34 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have p2 : |dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₃ B₃ sa.2.1 sb.2.1)| *
      |dot2 (shearPol2 A₂ B₂ sa.1 sb.1) (shearPol2 A₄ B₄ sa.2.2 sb.2.2)| ≤ 1 :=
    (mul_le_mul h13 h24 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have p3 : |dot2 (shearPol2 A₂ B₂ sa.1 sb.1) (shearPol2 A₃ B₃ sa.2.1 sb.2.1)| *
      |dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₄ B₄ sa.2.2 sb.2.2)| ≤ 1 :=
    (mul_le_mul h23 h14 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  linarith

private lemma dot2_bMul_cancel (A₁ B₁ A₂ B₂ : ℕ) (p q ea eb : Bool) :
    dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ ea eb) =
      dot2 (shearPol2 A₁ B₁ p q) (shearPol2 A₂ B₂ (bMul p ea) (bMul q eb)) := by
  dsimp only [shearPol2, dot2]
  rw [boolSign_bMul, boolSign_bMul]
  have hp := boolSign_sq p
  have hq := boolSign_sq q
  have htrue : boolSign true = 1 := rfl
  rw [htrue]
  linear_combination
    -((A₁ : ℝ) * (A₂ : ℝ) * boolSign ea /
      (Real.sqrt ((A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2) * Real.sqrt ((A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2))) * hp -
    ((B₁ : ℝ) * (B₂ : ℝ) * boolSign eb /
      (Real.sqrt ((A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2) * Real.sqrt ((A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2))) * hq

private def equivPair1 : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun s := (s.1, s.2.1, bMul s.2.1 s.2.2)
  invFun s := (s.1, s.2.1, bMul s.2.1 s.2.2)
  left_inv s := by obtain ⟨a, p, d⟩ := s; simp [bMul_self_left]
  right_inv s := by obtain ⟨a, p, d⟩ := s; simp [bMul_self_left]

private def equivPair2 : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun s := (s.2.1, s.1, bMul s.2.1 s.2.2)
  invFun s := (s.2.1, s.1, bMul s.1 s.2.2)
  left_inv s := by obtain ⟨a, p, d⟩ := s; simp [bMul_self_left]
  right_inv s := by obtain ⟨u, v, w⟩ := s; simp [bMul_self_left]

private def equivPair3 : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun s := (s.2.1, bMul s.2.1 s.2.2, s.1)
  invFun s := (s.2.2, s.1, bMul s.1 s.2.1)
  left_inv s := by obtain ⟨a, p, d⟩ := s; simp [bMul_self_left]
  right_inv s := by obtain ⟨u, v, w⟩ := s; simp [bMul_self_left]

/-- **Exact 64-Term `cos × cos` Decomposition of the 4-Shear-Waveguide Polarization:**
Valid for ALL positive integer mode pairs `(A_i, B_i)` (including `P = 0` or `Q = 0`!). -/
theorem shear_four_polarization_eq_sum64 {L : ℝ} {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ}
    (hA₁ : 1 ≤ A₁) (hB₁ : 1 ≤ B₁) (hA₂ : 1 ≤ A₂) (hB₂ : 1 ≤ B₂)
    (hA₃ : 1 ≤ A₃) (hB₃ : 1 ≤ B₃) (hA₄ : 1 ≤ A₄) (hB₄ : 1 ≤ B₄)
    (h₁ h₂ h₃ h₄ : ℝ) (x : R3) :
    let u₁ := shearWaveguide L (fun _ => h₁) (A₁ - 1) (B₁ - 1) x
    let u₂ := shearWaveguide L (fun _ => h₂) (A₂ - 1) (B₂ - 1) x
    let u₃ := shearWaveguide L (fun _ => h₃) (A₃ - 1) (B₃ - 1) x
    let u₄ := shearWaveguide L (fun _ => h₄) (A₄ - 1) (B₄ - 1) x
    2 * (⟪u₁, u₂⟫_ℝ * ⟪u₃, u₄⟫_ℝ + ⟪u₁, u₃⟫_ℝ * ⟪u₂, u₄⟫_ℝ + ⟪u₂, u₃⟫_ℝ * ⟪u₁, u₄⟫_ℝ) =
      (h₁ * h₂ * h₃ * h₄) * ((1 / 32 : ℝ) *
        ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
          shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
              boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
              boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) := by
  intro u₁ u₂ u₃ u₄
  -- General helper for `(1, q)(r, s)` before permutation re-indexing:
  have hpair_prod : ∀ (Aq Bq Ar Br As Bs : ℕ)
      (hAq : 1 ≤ Aq) (hBq : 1 ≤ Bq) (hAr : 1 ≤ Ar) (hBr : 1 ≤ Br) (hAs : 1 ≤ As) (hBs : 1 ≤ Bs)
      (hq hr hs : ℝ),
      ⟪u₁, shearWaveguide L (fun _ => hq) (Aq - 1) (Bq - 1) x⟫_ℝ *
      ⟪shearWaveguide L (fun _ => hr) (Ar - 1) (Br - 1) x,
       shearWaveguide L (fun _ => hs) (As - 1) (Bs - 1) x⟫_ℝ =
      (h₁ * hq * hr * hs) * ((1 / 64 : ℝ) *
        ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
          (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 Aq Bq sa.1 sb.1) *
           dot2 (shearPol2 Ar Br sa.2.1 sb.2.1)
             (shearPol2 As Bs (bMul sa.2.1 sa.2.2) (bMul sb.2.1 sb.2.2))) *
          Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (Aq : ℝ) +
            boolSign sa.2.1 * (Ar : ℝ) + boolSign (bMul sa.2.1 sa.2.2) * (As : ℝ)) *
            (x 1 + L / 2) / L) *
          Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (Bq : ℝ) +
            boolSign sb.2.1 * (Br : ℝ) + boolSign (bMul sb.2.1 sb.2.2) * (Bs : ℝ)) *
            (x 2 + L / 2) / L)) := by
    intro Aq Bq Ar Br As Bs hAq hBq hAr hBr hAs hBs hq hr hs
    rw [shear_pair_inner_eq hA₁ hB₁ hAq hBq h₁ hq x,
      shear_pair_inner_eq hAr hBr hAs hBs hr hs x]
    have hpull : ∀ a b S₁ S₂ : ℝ,
        (a * ((-1 / 4 : ℝ) * S₁)) * (b * ((-1 / 4 : ℝ) * S₂)) =
          (a * b) * ((1 / 16 : ℝ) * (S₁ * S₂)) := fun _ _ _ _ => by ring
    rw [hpull, show h₁ * hq * (hr * hs) = h₁ * hq * hr * hs by ring]
    congr 1
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul_sum]
    have h16 : (1 / 16 : ℝ) *
        (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
          (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 Aq Bq i k) *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign i * (Aq : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign k * (Bq : ℝ)) * (x 2 + L / 2) / L)) *
          (dot2 (shearPol2 Ar Br true true) (shearPol2 As Bs j l) *
            Real.cos (Real.pi * ((Ar : ℝ) + boolSign j * (As : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((Br : ℝ) + boolSign l * (Bs : ℝ)) * (x 2 + L / 2) / L))) =
        (1 / 64 : ℝ) *
          ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
            (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 Aq Bq sa.1 sb.1) *
             dot2 (shearPol2 Ar Br sa.2.1 sb.2.1)
               (shearPol2 As Bs (bMul sa.2.1 sa.2.2) (bMul sb.2.1 sb.2.2))) *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (Aq : ℝ) +
              boolSign sa.2.1 * (Ar : ℝ) + boolSign (bMul sa.2.1 sa.2.2) * (As : ℝ)) *
              (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (Bq : ℝ) +
              boolSign sb.2.1 * (Br : ℝ) + boolSign (bMul sb.2.1 sb.2.2) * (Bs : ℝ)) *
              (x 2 + L / 2) / L) := by
      -- Group `cos * cos` in `x 1` and `cos * cos` in `x 2` via `cos_mul_cos_bool`:
      have hterm : ∀ i j k l : Bool,
          (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 Aq Bq i k) *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign i * (Aq : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign k * (Bq : ℝ)) * (x 2 + L / 2) / L)) *
          (dot2 (shearPol2 Ar Br true true) (shearPol2 As Bs j l) *
            Real.cos (Real.pi * ((Ar : ℝ) + boolSign j * (As : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((Br : ℝ) + boolSign l * (Bs : ℝ)) * (x 2 + L / 2) / L)) =
          (1 / 4 : ℝ) * ∑ pa : Bool, ∑ pb : Bool,
            (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 Aq Bq i k) *
             dot2 (shearPol2 Ar Br pa pb) (shearPol2 As Bs (bMul pa j) (bMul pb l))) *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign i * (Aq : ℝ) +
              boolSign pa * (Ar : ℝ) + boolSign (bMul pa j) * (As : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign k * (Bq : ℝ) +
              boolSign pb * (Br : ℝ) + boolSign (bMul pb l) * (Bs : ℝ)) * (x 2 + L / 2) / L) := by
        intro i j k l
        have hreord : ∀ d1 c1a c1b d2 c2a c2b : ℝ,
            (d1 * c1a * c1b) * (d2 * c2a * c2b) = (d1 * d2) * (c1a * c2a) * (c1b * c2b) :=
          fun _ _ _ _ _ _ => by ring
        rw [hreord, cos_mul_cos_bool, cos_mul_cos_bool]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        -- Expand `Fintype.sum_bool` for `pa, pb` (only 4 terms) and apply `dot2_bMul_cancel`:
        simp only [Fintype.sum_bool]
        simp_rw [← dot2_bMul_cancel Ar Br As Bs _ _ j l, boolSign_bMul]
        have ha1 : ∀ p : Bool,
            Real.pi * ((A₁ : ℝ) + boolSign i * (Aq : ℝ)) * (x 1 + L / 2) / L +
              boolSign p * (Real.pi * ((Ar : ℝ) + boolSign j * (As : ℝ)) * (x 1 + L / 2) / L) =
            Real.pi * ((A₁ : ℝ) + boolSign i * (Aq : ℝ) + boolSign p * (Ar : ℝ) +
              (boolSign p * boolSign j) * (As : ℝ)) * (x 1 + L / 2) / L := fun _ => by ring
        have hb1 : ∀ p : Bool,
            Real.pi * ((B₁ : ℝ) + boolSign k * (Bq : ℝ)) * (x 2 + L / 2) / L +
              boolSign p * (Real.pi * ((Br : ℝ) + boolSign l * (Bs : ℝ)) * (x 2 + L / 2) / L) =
            Real.pi * ((B₁ : ℝ) + boolSign k * (Bq : ℝ) + boolSign p * (Br : ℝ) +
              (boolSign p * boolSign l) * (Bs : ℝ)) * (x 2 + L / 2) / L := fun _ => by ring
        rw [ha1 true, ha1 false, hb1 true, hb1 false]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← mul_assoc, show (1 / 16 : ℝ) * (1 / 4 : ℝ) = 1 / 64 by norm_num]
      congr 1
      -- Both sides are sums over the exact 6 Booleans `(i, pa, j)` and `(k, pb, l)`:
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      ring
    exact h16
  -- Apply `hpair_prod` to all 3 pairings and re-index by `equivPair1`, `equivPair2`, `equivPair3`:
  have hP1 := hpair_prod A₂ B₂ A₃ B₃ A₄ B₄ hA₂ hB₂ hA₃ hB₃ hA₄ hB₄ h₂ h₃ h₄
  have hP2 := hpair_prod A₃ B₃ A₂ B₂ A₄ B₄ hA₃ hB₃ hA₂ hB₂ hA₄ hB₄ h₃ h₂ h₄
  have hP3 := hpair_prod A₄ B₄ A₂ B₂ A₃ B₃ hA₄ hB₄ hA₂ hB₂ hA₃ hB₃ h₄ h₂ h₃
  have hmul3 : ⟪u₂, u₃⟫_ℝ * ⟪u₁, u₄⟫_ℝ = ⟪u₁, u₄⟫_ℝ * ⟪u₂, u₃⟫_ℝ := mul_comm _ _
  dsimp only [u₁, u₂, u₃, u₄] at hP1 hP2 hP3 ⊢
  rw [hmul3, hP1, hP2, hP3]
  -- Re-index `hP1` via `equivPair1`, `hP2` via `equivPair2`, `hP3` via `equivPair3`:
  have hre1 : (∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ sa.1 sb.1) *
       dot2 (shearPol2 A₃ B₃ sa.2.1 sb.2.1)
         (shearPol2 A₄ B₄ (bMul sa.2.1 sa.2.2) (bMul sb.2.1 sb.2.2))) *
      Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
        boolSign sa.2.1 * (A₃ : ℝ) + boolSign (bMul sa.2.1 sa.2.2) * (A₄ : ℝ)) *
        (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
        boolSign sb.2.1 * (B₃ : ℝ) + boolSign (bMul sb.2.1 sb.2.2) * (B₄ : ℝ)) *
        (x 2 + L / 2) / L)) =
    ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₂ B₂ sa.1 sb.1) *
       dot2 (shearPol2 A₃ B₃ sa.2.1 sb.2.1) (shearPol2 A₄ B₄ sa.2.2 sb.2.2)) *
      Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
        boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
        boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L) := by
    rw [← equivPair1.symm.sum_comp]
    refine Finset.sum_congr rfl fun sa _ => ?_
    rw [← equivPair1.symm.sum_comp]
    refine Finset.sum_congr rfl fun sb _ => ?_
    obtain ⟨a2, a3, a4⟩ := sa; obtain ⟨b2, b3, b4⟩ := sb
    simp [equivPair1, bMul_self_left]
  have hre2 : (∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₃ B₃ sa.1 sb.1) *
       dot2 (shearPol2 A₂ B₂ sa.2.1 sb.2.1)
         (shearPol2 A₄ B₄ (bMul sa.2.1 sa.2.2) (bMul sb.2.1 sb.2.2))) *
      Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₃ : ℝ) +
        boolSign sa.2.1 * (A₂ : ℝ) + boolSign (bMul sa.2.1 sa.2.2) * (A₄ : ℝ)) *
        (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₃ : ℝ) +
        boolSign sb.2.1 * (B₂ : ℝ) + boolSign (bMul sb.2.1 sb.2.2) * (B₄ : ℝ)) *
        (x 2 + L / 2) / L)) =
    ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₃ B₃ sa.2.1 sb.2.1) *
       dot2 (shearPol2 A₂ B₂ sa.1 sb.1) (shearPol2 A₄ B₄ sa.2.2 sb.2.2)) *
      Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
        boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
        boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L) := by
    rw [← equivPair2.symm.sum_comp]
    refine Finset.sum_congr rfl fun sa _ => ?_
    rw [← equivPair2.symm.sum_comp]
    refine Finset.sum_congr rfl fun sb _ => ?_
    obtain ⟨a2, a3, a4⟩ := sa; obtain ⟨b2, b3, b4⟩ := sb
    simp only [equivPair2, Equiv.coe_fn_symm_mk, bMul_self_left]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have hre3 : (∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      (dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₄ B₄ sa.1 sb.1) *
       dot2 (shearPol2 A₂ B₂ sa.2.1 sb.2.1)
         (shearPol2 A₃ B₃ (bMul sa.2.1 sa.2.2) (bMul sb.2.1 sb.2.2))) *
      Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₄ : ℝ) +
        boolSign sa.2.1 * (A₂ : ℝ) + boolSign (bMul sa.2.1 sa.2.2) * (A₃ : ℝ)) *
        (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₄ : ℝ) +
        boolSign sb.2.1 * (B₂ : ℝ) + boolSign (bMul sb.2.1 sb.2.2) * (B₃ : ℝ)) *
        (x 2 + L / 2) / L)) =
    ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      (dot2 (shearPol2 A₂ B₂ sa.1 sb.1) (shearPol2 A₃ B₃ sa.2.1 sb.2.1) *
       dot2 (shearPol2 A₁ B₁ true true) (shearPol2 A₄ B₄ sa.2.2 sb.2.2)) *
      Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
        boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
        boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L) := by
    rw [← equivPair3.symm.sum_comp]
    refine Finset.sum_congr rfl fun sa _ => ?_
    rw [← equivPair3.symm.sum_comp]
    refine Finset.sum_congr rfl fun sb _ => ?_
    obtain ⟨a2, a3, a4⟩ := sa; obtain ⟨b2, b3, b4⟩ := sb
    simp only [equivPair3, Equiv.coe_fn_symm_mk, bMul_self_left]
    rw [mul_comm (dot2 (shearPol2 A₁ B₁ true true) _)]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rw [hre1, hre2, hre3]
  have hcomb : ∀ S1 S2 S3 : ℝ,
      2 * ((h₁ * h₂ * h₃ * h₄) * ((1 / 64 : ℝ) * S1) +
           (h₁ * h₃ * h₂ * h₄) * ((1 / 64 : ℝ) * S2) +
           (h₁ * h₄ * h₂ * h₃) * ((1 / 64 : ℝ) * S3)) =
        (h₁ * h₂ * h₃ * h₄) * ((1 / 32 : ℝ) * (S1 + S2 + S3)) := fun _ _ _ => by ring
  rw [hcomb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun sa _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun sb _ => ?_
  unfold shearRaw64
  ring

/-- Resonant sign tuple `sa_res = (true, false, true)` (`+A₁ + A₂ - A₃ + A₄`) and
`sb_res = (false, true, false)` (`+B₁ - B₂ + B₃ - B₄`). -/
def saRes : Bool × Bool × Bool := (true, false, true)
def sbRes : Bool × Bool × Bool := (false, true, false)

/-- **Constructive Lower Bound `1 / 5 ≤ shearRaw64 ... saRes sbRes`** directly from the public
bounds of `odd_prop_exists_quad`! -/
lemma one_fifth_le_shearRaw64_res {R_k : ℝ} (hRk : (200000 : ℝ) ≤ R_k)
    {N₀ P Q A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : ℕ}
    (hN_le : (N₀ : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (_hQ_le : (Q : ℝ) ≤ R_k ^ ((1 : ℝ) / 5))
    (hA1 : 1 ≤ A₁) (hA2 : 1 ≤ A₂) (hB1 : 1 ≤ B₁) (hB2 : 1 ≤ B₂)
    (hA_res : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ) = (P : ℝ))
    (h1_sq : (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 ≤ R_k ^ 2)
    (h2_sq : (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 ≤ R_k ^ 2)
    (h3_sq : (A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2 ≤ R_k ^ 2)
    (h4_sq : (A₄ : ℝ) ^ 2 + (B₄ : ℝ) ^ 2 ≤ R_k ^ 2)
    (hA3_lo : (848 / 1000 : ℝ) * R_k ≤ (A₃ : ℝ))
    (hA3_hi : (A₃ : ℝ) ≤ (868 / 1000 : ℝ) * R_k)
    (hB3_lo : (399 / 1000 : ℝ) * R_k ≤ (B₃ : ℝ))
    (hB3_hi : (B₃ : ℝ) ≤ (406 / 1000 : ℝ) * R_k)
    (hA4_lo : (349 / 1000 : ℝ) * R_k ≤ (A₄ : ℝ))
    (hA4_hi : (A₄ : ℝ) ≤ (351 / 1000 : ℝ) * R_k)
    (hB4_lo : (399 / 1000 : ℝ) * R_k ≤ (B₄ : ℝ))
    (hB4_hi : (B₄ : ℝ) ≤ (401 / 1000 : ℝ) * R_k)
    (hw1_lo : (17 / 100 : ℝ) * R_k ≤ Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2))
    (hw2_lo : (14 / 100 : ℝ) * R_k ≤ Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2))
    (hw3_lo : (28 / 100 : ℝ) * R_k ≤ Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2))
    (hw4_hi : Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) ≤ (86 / 100 : ℝ) * R_k)
    (hres : |Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) - (N₀ : ℝ)| ≤ 400 / Real.sqrt R_k) :
    (1 / 5 : ℝ) ≤ shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes := by
  have ⟨hsq_ge, _, _, hcut_R⟩ := dfh_Rk_basic_bounds hRk
  have hsq_pos : 0 < Real.sqrt R_k := by linarith only [hsq_ge]
  have hres1 : |Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) +
      Real.sqrt (R_k ^ 2 - (A₃ : ℝ) ^ 2 - (B₃ : ℝ) ^ 2) -
      Real.sqrt (R_k ^ 2 - (A₄ : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) - (N₀ : ℝ)| ≤ 1 :=
    hres.trans ((div_le_one hsq_pos).mpr (by linarith only [hsq_ge]))
  have hN_R : (N₀ : ℝ) ≤ R_k / 8000 := by linarith only [hN_le, hcut_R]
  have hP_R : (P : ℝ) ≤ R_k / 8000 := by linarith only [hP_le, hcut_R]
  have hw1_hi : Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) ≤ (45 / 100 : ℝ) * R_k := by
    linarith only [(abs_le.mp hres1).2, hw2_lo, hw3_lo, hw4_hi, hN_R, hRk]
  have hw2_hi : Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) ≤ (42 / 100 : ℝ) * R_k := by
    linarith only [(abs_le.mp hres1).2, hw1_lo, hw3_lo, hw4_hi, hN_R, hRk]
  have hr1_sq_lo : (79 / 100 : ℝ) * R_k ^ 2 ≤ (A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2 := by
    have hsq : Real.sqrt (R_k ^ 2 - (A₁ : ℝ) ^ 2 - (B₁ : ℝ) ^ 2) ^ 2 ≤
        ((45 / 100 : ℝ) * R_k) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hw1_hi 2
    rw [Real.sq_sqrt (by linarith only [h1_sq])] at hsq
    nlinarith only [hsq, hRk]
  have hr2_sq_lo : (82 / 100 : ℝ) * R_k ^ 2 ≤ (A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2 := by
    have hsq : Real.sqrt (R_k ^ 2 - (A₂ : ℝ) ^ 2 - (B₂ : ℝ) ^ 2) ^ 2 ≤
        ((42 / 100 : ℝ) * R_k) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hw2_hi 2
    rw [Real.sq_sqrt (by linarith only [h2_sq])] at hsq
    nlinarith only [hsq, hRk]
  have hA1_nn : (0 : ℝ) ≤ (A₁ : ℝ) := Nat.cast_nonneg _
  have hA2_nn : (0 : ℝ) ≤ (A₂ : ℝ) := Nat.cast_nonneg _
  have hB1_nn : (0 : ℝ) ≤ (B₁ : ℝ) := Nat.cast_nonneg _
  have hB2_nn : (0 : ℝ) ≤ (B₂ : ℝ) := Nat.cast_nonneg _
  have hA12_sum : (A₁ : ℝ) + (A₂ : ℝ) ≤ (52 / 100 : ℝ) * R_k := by
    linarith only [hA_res, hA3_hi, hA4_lo, hP_R]
  have hA1_hi : (A₁ : ℝ) ≤ (52 / 100 : ℝ) * R_k := by linarith only [hA12_sum, hA2_nn]
  have hA2_hi : (A₂ : ℝ) ≤ (52 / 100 : ℝ) * R_k := by linarith only [hA12_sum, hA1_nn]
  have hB1_lo : (72 / 100 : ℝ) * R_k ≤ (B₁ : ℝ) := by
    have hsq : ((72 / 100 : ℝ) * R_k) ^ 2 ≤ (B₁ : ℝ) ^ 2 := by
      nlinarith only [hr1_sq_lo, hA1_nn, hA1_hi]
    nlinarith only [hsq, hB1_nn, hRk]
  have hB2_lo : (74 / 100 : ℝ) * R_k ≤ (B₂ : ℝ) := by
    have hsq : ((74 / 100 : ℝ) * R_k) ^ 2 ≤ (B₂ : ℝ) ^ 2 := by
      nlinarith only [hr2_sq_lo, hA2_nn, hA2_hi]
    nlinarith only [hsq, hB2_nn, hRk]
  have hB1_hi : (B₁ : ℝ) ≤ R_k := by nlinarith only [h1_sq, sq_nonneg (A₁ : ℝ), hB1_nn, hRk]
  have hB2_hi : (B₂ : ℝ) ≤ R_k := by nlinarith only [h2_sq, sq_nonneg (A₂ : ℝ), hB2_nn, hRk]
  set r1 := Real.sqrt ((A₁ : ℝ) ^ 2 + (B₁ : ℝ) ^ 2)
  set r2 := Real.sqrt ((A₂ : ℝ) ^ 2 + (B₂ : ℝ) ^ 2)
  set r3 := Real.sqrt ((A₃ : ℝ) ^ 2 + (B₃ : ℝ) ^ 2)
  set r4 := Real.sqrt ((A₄ : ℝ) ^ 2 + (B₄ : ℝ) ^ 2)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (by
    have : (1 : ℝ) ≤ (A₁ : ℝ) := by exact_mod_cast hA1
    positivity)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by
    have : (1 : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA2
    positivity)
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by nlinarith only [hA3_lo, hRk])
  have hr4_pos : 0 < r4 := Real.sqrt_pos.mpr (by nlinarith only [hA4_lo, hRk])
  have hr1_le : r1 ≤ R_k := by
    rw [← Real.sqrt_sq (by linarith only [hRk] : (0 : ℝ) ≤ R_k)]; exact Real.sqrt_le_sqrt h1_sq
  have hr2_le : r2 ≤ R_k := by
    rw [← Real.sqrt_sq (by linarith only [hRk] : (0 : ℝ) ≤ R_k)]; exact Real.sqrt_le_sqrt h2_sq
  have hr3_le : r3 ≤ R_k := by
    rw [← Real.sqrt_sq (by linarith only [hRk] : (0 : ℝ) ≤ R_k)]; exact Real.sqrt_le_sqrt h3_sq
  have hr4_le : r4 ≤ R_k := by
    rw [← Real.sqrt_sq (by linarith only [hRk] : (0 : ℝ) ≤ R_k)]; exact Real.sqrt_le_sqrt h4_sq
  have hprod_le : r1 * r2 * r3 * r4 ≤ R_k ^ 4 := by
    calc r1 * r2 * r3 * r4
        ≤ R_k * R_k * R_k * R_k :=
          mul_le_mul (mul_le_mul (mul_le_mul hr1_le hr2_le hr2_pos.le (by positivity))
            hr3_le hr3_pos.le (by positivity)) hr4_le hr4_pos.le (by positivity)
      _ = R_k ^ 4 := by ring
  have hfrac_id : ∀ (a1 b1 a2 b2 a3 b3 a4 b4 d1 d2 d3 d4 : ℝ),
      (a1 / d1 * (a2 / d2) + b1 / d1 * (-b2 / d2)) *
        (-a3 / d3 * (a4 / d4) + b3 / d3 * (-b4 / d4)) +
      (a1 / d1 * (-a3 / d3) + b1 / d1 * (b3 / d3)) *
        (a2 / d2 * (a4 / d4) + -b2 / d2 * (-b4 / d4)) +
      (a2 / d2 * (-a3 / d3) + -b2 / d2 * (b3 / d3)) *
        (a1 / d1 * (a4 / d4) + b1 / d1 * (-b4 / d4)) =
      (b1 * b2 * (a3 * a4 + 3 * b3 * b4) -
        a1 * a2 * (3 * a3 * a4 + b3 * b4) -
        (a1 * b2 - a2 * b1) * (a3 * b4 + b3 * a4)) /
        (d1 * d2 * d3 * d4) := by
    intro a1 b1 a2 b2 a3 b3 a4 b4 d1 d2 d3 d4
    have hpair : ∀ x1 y1 x2 y2 u v : ℝ,
        x1 / u * (x2 / v) + y1 / u * (y2 / v) = (x1 * x2 + y1 * y2) / (u * v) :=
      fun x1 y1 x2 y2 u v => by rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
    rw [hpair, hpair, hpair, hpair, hpair, hpair,
      div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      show (d1 * d2) * (d3 * d4) = d1 * d2 * d3 * d4 by ring,
      show (d1 * d3) * (d2 * d4) = d1 * d2 * d3 * d4 by ring,
      show (d2 * d3) * (d1 * d4) = d1 * d2 * d3 * d4 by ring,
      ← add_div, ← add_div]
    congr 1
    ring
  unfold shearRaw64 saRes sbRes shearPol2 dot2
  simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  change (1 / 5 : ℝ) ≤
    ((A₁ : ℝ) / r1 * ((A₂ : ℝ) / r2) + (B₁ : ℝ) / r1 * (-(B₂ : ℝ) / r2)) *
      (-(A₃ : ℝ) / r3 * ((A₄ : ℝ) / r4) + (B₃ : ℝ) / r3 * (-(B₄ : ℝ) / r4)) +
    ((A₁ : ℝ) / r1 * (-(A₃ : ℝ) / r3) + (B₁ : ℝ) / r1 * ((B₃ : ℝ) / r3)) *
      ((A₂ : ℝ) / r2 * ((A₄ : ℝ) / r4) + -(B₂ : ℝ) / r2 * (-(B₄ : ℝ) / r4)) +
    ((A₂ : ℝ) / r2 * (-(A₃ : ℝ) / r3) + -(B₂ : ℝ) / r2 * ((B₃ : ℝ) / r3)) *
      ((A₁ : ℝ) / r1 * ((A₄ : ℝ) / r4) + (B₁ : ℝ) / r1 * (-(B₄ : ℝ) / r4))
  rw [hfrac_id (A₁ : ℝ) (B₁ : ℝ) (A₂ : ℝ) (B₂ : ℝ) (A₃ : ℝ) (B₃ : ℝ) (A₄ : ℝ) (B₄ : ℝ)
    r1 r2 r3 r4, le_div_iff₀ (by positivity)]
  -- Coupled linear lower bounds on `B₁` and `B₂` from `A₁² + B₁² ≥ 0.79 R_k²` and
  -- `A₂² + B₂² ≥ 0.82 R_k²`:
  have hB1_lin : (88 / 100 : ℝ) * R_k - (33 / 100 : ℝ) * (A₁ : ℝ) ≤ (B₁ : ℝ) := by
    have hp : 0 ≤ (A₁ : ℝ) * ((52 / 100 : ℝ) * R_k - (A₁ : ℝ)) :=
      mul_nonneg hA1_nn (by linarith only [hA1_hi])
    have hsq : ((88 / 100 : ℝ) * R_k - (33 / 100 : ℝ) * (A₁ : ℝ)) ^ 2 ≤ (B₁ : ℝ) ^ 2 := by
      nlinarith only [hr1_sq_lo, hp, hA1_nn, hRk]
    nlinarith only [hsq, hB1_nn, hA1_hi, hRk]
  have hB2_lin : (90 / 100 : ℝ) * R_k - (33 / 100 : ℝ) * (A₂ : ℝ) ≤ (B₂ : ℝ) := by
    have hp : 0 ≤ (A₂ : ℝ) * ((52 / 100 : ℝ) * R_k - (A₂ : ℝ)) :=
      mul_nonneg hA2_nn (by linarith only [hA2_hi])
    have hsq : ((90 / 100 : ℝ) * R_k - (33 / 100 : ℝ) * (A₂ : ℝ)) ^ 2 ≤ (B₂ : ℝ) ^ 2 := by
      nlinarith only [hr2_sq_lo, hp, hA2_nn, hRk]
    nlinarith only [hsq, hB2_nn, hA2_hi, hRk]
  have hB12_lin :
      (792 / 1000 : ℝ) * R_k ^ 2 - (30 / 100 : ℝ) * R_k * (A₁ : ℝ) -
        (30 / 100 : ℝ) * R_k * (A₂ : ℝ) ≤ (B₁ : ℝ) * (B₂ : ℝ) := by
    have hmul := mul_le_mul hB1_lin hB2_lin (by linarith only [hA2_hi, hRk]) hB1_nn
    have hRk_nn : (0 : ℝ) ≤ R_k := by linarith only [hRk]
    nlinarith only [hmul, mul_nonneg hA1_nn hA2_nn,
      mul_nonneg hRk_nn hA1_nn, mul_nonneg hRk_nn hA2_nn]
  have hc34_lo : (77 / 100 : ℝ) * R_k ^ 2 ≤
      (A₃ : ℝ) * (A₄ : ℝ) + 3 * (B₃ : ℝ) * (B₄ : ℝ) := by
    nlinarith only [hA3_lo, hA4_lo, hB3_lo, hB4_lo, hRk]
  have hT1 :
      ((77 / 100 : ℝ) * R_k ^ 2) *
        ((792 / 1000 : ℝ) * R_k ^ 2 - (30 / 100 : ℝ) * R_k * (A₁ : ℝ) -
          (30 / 100 : ℝ) * R_k * (A₂ : ℝ)) ≤
      (B₁ : ℝ) * (B₂ : ℝ) * ((A₃ : ℝ) * (A₄ : ℝ) + 3 * (B₃ : ℝ) * (B₄ : ℝ)) := by
    have hmul := mul_le_mul hB12_lin hc34_lo (by positivity) (mul_nonneg hB1_nn hB2_nn)
    linarith only [hmul]
  have hc34_hi :
      3 * (A₃ : ℝ) * (A₄ : ℝ) + (B₃ : ℝ) * (B₄ : ℝ) ≤ (110 / 100 : ℝ) * R_k ^ 2 := by
    nlinarith only [hA3_hi, hA4_hi, hB3_hi, hB4_hi, hA3_lo, hA4_lo, hB3_lo, hB4_lo, hRk]
  have hT2 :
      (A₁ : ℝ) * (A₂ : ℝ) * (3 * (A₃ : ℝ) * (A₄ : ℝ) + (B₃ : ℝ) * (B₄ : ℝ)) ≤
        (A₁ : ℝ) * (A₂ : ℝ) * ((110 / 100 : ℝ) * R_k ^ 2) :=
    mul_le_mul_of_nonneg_left hc34_hi (mul_nonneg hA1_nn hA2_nn)
  have hcross34_nn : 0 ≤ (A₃ : ℝ) * (B₄ : ℝ) + (B₃ : ℝ) * (A₄ : ℝ) := by
    nlinarith only [hA3_lo, hB4_lo, hB3_lo, hA4_lo, hRk]
  have hcross34_hi :
      (A₃ : ℝ) * (B₄ : ℝ) + (B₃ : ℝ) * (A₄ : ℝ) ≤ (50 / 100 : ℝ) * R_k ^ 2 := by
    nlinarith only [hA3_hi, hB4_hi, hB3_hi, hA4_hi, hA3_lo, hB4_lo, hB3_lo, hA4_lo, hRk]
  by_cases hcr : (A₁ : ℝ) * (B₂ : ℝ) - (A₂ : ℝ) * (B₁ : ℝ) ≤ 0
  · have hT3_le0 :
        ((A₁ : ℝ) * (B₂ : ℝ) - (A₂ : ℝ) * (B₁ : ℝ)) *
          ((A₃ : ℝ) * (B₄ : ℝ) + (B₃ : ℝ) * (A₄ : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcr hcross34_nn
    have ha12 : (A₁ : ℝ) * (A₂ : ℝ) ≤ (68 / 1000 : ℝ) * R_k ^ 2 := by
      nlinarith only [sq_nonneg ((A₁ : ℝ) - (A₂ : ℝ)), hA12_sum, hA1_nn, hA2_nn]
    have hT2_raw : (A₁ : ℝ) * (A₂ : ℝ) * ((110 / 100 : ℝ) * R_k ^ 2) ≤
        (8 / 100 : ℝ) * R_k ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right ha12
        (by positivity : (0 : ℝ) ≤ (110 / 100 : ℝ) * R_k ^ 2)
      nlinarith only [hm]
    have hT1_raw : (48 / 100 : ℝ) * R_k ^ 4 ≤
        ((77 / 100 : ℝ) * R_k ^ 2) *
          ((792 / 1000 : ℝ) * R_k ^ 2 - (30 / 100 : ℝ) * R_k * (A₁ : ℝ) -
            (30 / 100 : ℝ) * R_k * (A₂ : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hA12_sum
        (by positivity : (0 : ℝ) ≤ (77 / 100 : ℝ) * (30 / 100 : ℝ) * R_k ^ 3)
      nlinarith only [hm]
    nlinarith only [hT1, hT1_raw, hT2, hT2_raw, hT3_le0, hprod_le]
  · push Not at hcr
    have hcr_hi :
        (A₁ : ℝ) * (B₂ : ℝ) - (A₂ : ℝ) * (B₁ : ℝ) ≤
          (A₁ : ℝ) * R_k - (72 / 100 : ℝ) * R_k * (A₂ : ℝ) := by
      have h1 : (A₁ : ℝ) * (B₂ : ℝ) ≤ (A₁ : ℝ) * R_k :=
        mul_le_mul_of_nonneg_left hB2_hi hA1_nn
      have h2 : (72 / 100 : ℝ) * R_k * (A₂ : ℝ) ≤ (A₂ : ℝ) * (B₁ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hB1_lo hA2_nn; linarith only [this]
      linarith only [h1, h2]
    have hT3 :
        ((A₁ : ℝ) * (B₂ : ℝ) - (A₂ : ℝ) * (B₁ : ℝ)) *
          ((A₃ : ℝ) * (B₄ : ℝ) + (B₃ : ℝ) * (A₄ : ℝ)) ≤
        ((A₁ : ℝ) * R_k - (72 / 100 : ℝ) * R_k * (A₂ : ℝ)) * ((50 / 100 : ℝ) * R_k ^ 2) :=
      mul_le_mul hcr_hi hcross34_hi hcross34_nn (by linarith only [hcr, hcr_hi])
    have hslack :
        0 ≤ ((731 / 1000 : ℝ) * R_k + (110 / 100 : ℝ) * (A₂ : ℝ)) *
          ((52 / 100 : ℝ) * R_k - (A₁ : ℝ) - (A₂ : ℝ)) * R_k ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith only [hA12_sum])) (sq_nonneg R_k)
    have hRk_nn : (0 : ℝ) ≤ R_k := by linarith only [hRk]
    nlinarith only [hT1, hT2, hT3, hslack, hprod_le,
      mul_nonneg (sq_nonneg R_k) (sq_nonneg (A₂ : ℝ)),
      mul_nonneg (pow_nonneg hRk_nn 3) hA2_nn, pow_nonneg hRk_nn 4]

/-- Helper indexing of `Fin 8` matching `odd_prop_axial_step`. -/
private def j2Fin8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : Fin 8 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3
  | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5
  | ⟨6, _⟩ => x6
  | ⟨7, _⟩ => x7

private lemma prop_axial_spurious_freq_ge {L R_s w1 w2 w3 w4 : ℝ}
    (hL : 0 < L) (hRs : (200000 : ℝ) ≤ R_s) (hsq_le : Real.sqrt R_s ≤ R_s / 400)
    (hw1 : (17 / 100 : ℝ) * R_s ≤ w1) (hw2 : (14 / 100 : ℝ) * R_s ≤ w2)
    (hw3 : (28 / 100 : ℝ) * R_s ≤ w3) (hw4 : (83 / 100 : ℝ) * R_s ≤ w4)
    (h2 : (20 / 100 : ℝ) * R_s ≤ |w1 + w2 - w3 - w4|)
    (h3 : (20 / 100 : ℝ) * R_s ≤ |w1 + w2 - w3 + w4|)
    (h4 : (20 / 100 : ℝ) * R_s ≤ |w1 - w2 + w3 - w4|)
    (h5 : (20 / 100 : ℝ) * R_s ≤ |w1 - w2 + w3 + w4|)
    (h6 : (20 / 100 : ℝ) * R_s ≤ |w1 - w2 - w3 - w4|)
    (h7 : (20 / 100 : ℝ) * R_s ≤ |w1 - w2 - w3 + w4|)
    {j : Fin 8} (hj : j ≠ 0) :
    let ω₁ := (Real.pi / L) * w1
    let ω₂ := (Real.pi / L) * w2
    let ω₃ := (Real.pi / L) * w3
    let ω₄ := (Real.pi / L) * w4
    Real.pi * Real.sqrt R_s / L ≤
      |j2Fin8 (ω₁ + ω₂ + ω₃ - ω₄) (ω₁ + ω₂ + ω₃ + ω₄)
        (ω₁ + ω₂ - ω₃ - ω₄) (ω₁ + ω₂ - ω₃ + ω₄)
        (ω₁ - ω₂ + ω₃ - ω₄) (ω₁ - ω₂ + ω₃ + ω₄)
        (ω₁ - ω₂ - ω₃ - ω₄) (ω₁ - ω₂ - ω₃ + ω₄) j| := by
  intro ω₁ ω₂ ω₃ ω₄
  have h20 : Real.sqrt R_s ≤ (20 / 100 : ℝ) * R_s := by linarith only [hsq_le, hRs]
  have hsc : ∀ c : ℝ, |(Real.pi / L) * c| * (L / Real.pi) = |c| := fun c => by
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
    field_simp [hL.ne', Real.pi_pos.ne']
  have hraw : (20 / 100 : ℝ) * R_s ≤
      |j2Fin8 (ω₁ + ω₂ + ω₃ - ω₄) (ω₁ + ω₂ + ω₃ + ω₄)
        (ω₁ + ω₂ - ω₃ - ω₄) (ω₁ + ω₂ - ω₃ + ω₄)
        (ω₁ - ω₂ + ω₃ - ω₄) (ω₁ - ω₂ + ω₃ + ω₄)
        (ω₁ - ω₂ - ω₃ - ω₄) (ω₁ - ω₂ - ω₃ + ω₄) j| * (L / Real.pi) := by
    match j with
    | ⟨0, _⟩ => exact absurd rfl hj
    | ⟨1, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 + (Real.pi / L) * w2 +
            (Real.pi / L) * w3 + (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 + w2 + w3 + w4) by ring, hsc,
        abs_of_nonneg (by linarith only [hw1, hw2, hw3, hw4, hRs])]
      linarith only [hw1, hw2, hw3, hw4, hRs]
    | ⟨2, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 + (Real.pi / L) * w2 -
            (Real.pi / L) * w3 - (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 + w2 - w3 - w4) by ring, hsc]
      exact h2
    | ⟨3, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 + (Real.pi / L) * w2 -
            (Real.pi / L) * w3 + (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 + w2 - w3 + w4) by ring, hsc]
      exact h3
    | ⟨4, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 - (Real.pi / L) * w2 +
            (Real.pi / L) * w3 - (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 - w2 + w3 - w4) by ring, hsc]
      exact h4
    | ⟨5, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 - (Real.pi / L) * w2 +
            (Real.pi / L) * w3 + (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 - w2 + w3 + w4) by ring, hsc]
      exact h5
    | ⟨6, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 - (Real.pi / L) * w2 -
            (Real.pi / L) * w3 - (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 - w2 - w3 - w4) by ring, hsc]
      exact h6
    | ⟨7, _⟩ =>
      dsimp only [j2Fin8, ω₁, ω₂, ω₃, ω₄]
      rw [show (Real.pi / L) * w1 - (Real.pi / L) * w2 -
            (Real.pi / L) * w3 + (Real.pi / L) * w4 =
          (Real.pi / L) * (w1 - w2 - w3 + w4) by ring, hsc]
      exact h7
    | ⟨_ + 8, h⟩ => omega
  have h1 := h20.trans hraw
  rw [div_le_iff₀ hL]
  have hmul := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have hcan : ∀ z : ℝ, Real.pi * (z * (L / Real.pi)) = z * L := fun z => by
    field_simp [Real.pi_pos.ne']
  rwa [hcan] at hmul

private noncomputable def propShearHtr (L : ℝ) (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ) (x : R3) : ℝ :=
  (1 / 32 : ℝ) *
    ∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb *
        Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
          boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
          boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)

private lemma propShearHtr_continuous (L : ℝ) (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ) :
    Continuous (propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄) := by
  unfold propShearHtr
  refine continuous_const.mul (sl_cont_finset_sum Finset.univ fun sa _ =>
    sl_cont_finset_sum Finset.univ fun sb _ => ?_)
  exact (continuous_const.mul
    (Real.continuous_cos.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L))).mul
    (Real.continuous_cos.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
        continuous_const)).div_const L))

private lemma abs_propShearHtr_le_six (L : ℝ) (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ) (x : R3) :
    |propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ x| ≤ 6 := by
  unfold propShearHtr
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
  have hcard8 : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  have h1 : |∑ sa : Bool × Bool × Bool, ∑ sb : Bool × Bool × Bool,
      shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb *
        Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
          boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
          boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)| ≤
      64 * 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ sa : Bool × Bool × Bool,
        |∑ sb : Bool × Bool × Bool,
          shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb *
            Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
              boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
              boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)| ≤
        8 * 3 := fun sa => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _sb : Bool × Bool × Bool, (3 : ℝ) := by
            refine Finset.sum_le_sum fun sb _ => ?_
            rw [abs_mul, abs_mul]
            calc _ ≤ 3 * 1 * 1 := mul_le_mul
                  (mul_le_mul (abs_shearRaw64_le_three A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb)
                    (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
              _ = 3 := by ring
        _ = 8 * 3 := by rw [Finset.sum_const, hcard8, nsmul_eq_mul]; norm_num
    calc _ ≤ ∑ _sa : Bool × Bool × Bool, (8 * 3 : ℝ) :=
          Finset.sum_le_sum fun sa _ => hinner sa
      _ = 64 * 3 := by rw [Finset.sum_const, hcard8, nsmul_eq_mul]; norm_num
  linarith only [h1]

private lemma propShearHtr_indep0 (L : ℝ) (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : ℕ)
    (y : Fin 2 → ℝ) (t : ℝ) :
    propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ (boxPoint b3 0 t y) =
      propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ (boxPoint b3 0 0 y) := by
  have h1 : ∀ s : ℝ, (boxPoint b3 0 s y) (1 : Fin 3) = y 0 := fun s => by
    have h01 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
    rw [← sl_inner_b3, ← h01, boxPoint_inner_succAbove]
  have h2 : ∀ s : ℝ, (boxPoint b3 0 s y) (2 : Fin 3) = y 1 := fun s => by
    have h02 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    rw [← sl_inner_b3, ← h02, boxPoint_inner_succAbove]
  unfold propShearHtr; simp_rw [h1 t, h1 0, h2 t, h2 0]

private lemma prop_transverse64_isolate
    {L R_s M_q M_dq B_ax : ℝ}
    (hL : 0 < L) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) (hsq_pos : 0 < Real.sqrt R_s)
    {W fax : R3 → ℝ}
    (hqp_cd1 : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_q)
    (hdqp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j W x| ≤ M_dq)
    (hfax_c : Continuous fax)
    (hfax_b : ∀ x : R3, |fax x| ≤ 1)
    (hfax_indep1 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      fax (boxPoint b3 1 t y) = fax (boxPoint b3 1 0 y))
    (hfax_indep2 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      fax (boxPoint b3 2 t y) = fax (boxPoint b3 2 0 y))
    {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ P Q : ℕ}
    (hA_res : (A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ) = (P : ℝ))
    (hB_res : (B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ) = (Q : ℝ))
    (htA1 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)|)
    (htA2 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) + (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)|)
    (htA3 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) + (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)|)
    (htA4 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) + (A₄ : ℝ)|)
    (htA5 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) - (A₂ : ℝ) + (A₃ : ℝ) - (A₄ : ℝ)|)
    (htA6 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) + (A₄ : ℝ)|)
    (htA7 : 3 * Real.sqrt R_s ≤ |(A₁ : ℝ) - (A₂ : ℝ) - (A₃ : ℝ) - (A₄ : ℝ)|)
    (htB1 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)|)
    (htB2 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) + (B₂ : ℝ) + (B₃ : ℝ) - (B₄ : ℝ)|)
    (htB3 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)|)
    (htB4 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) + (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)|)
    (htB5 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) - (B₂ : ℝ) + (B₃ : ℝ) + (B₄ : ℝ)|)
    (htB6 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) + (B₄ : ℝ)|)
    (htB7 : 3 * Real.sqrt R_s ≤ |(B₁ : ℝ) - (B₂ : ℝ) - (B₃ : ℝ) - (B₄ : ℝ)|)
    (hraw_ge : (1 / 5 : ℝ) ≤ shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes)
    (hax_N0 : |∫ x in boxSetND b3 L, W x * propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ x * fax x| ≤
      B_ax) :
    let E_ibp := L ^ 3 * (4 * M_q + L * M_dq) / (Real.pi * Real.sqrt R_s)
    |∫ x in boxSetND b3 L, W x *
        (Real.cos (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
         Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) * fax x| ≤
      5 * (32 * B_ax + 189 * E_ibp) := by
  intro E_ibp
  set H_PQ : R3 → ℝ := fun x =>
    Real.cos (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have htr_spurious : ∀ p : (Bool × Bool × Bool) × (Bool × Bool × Bool),
      p ≠ (saRes, sbRes) →
      |shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ p.1 p.2 *
        ∫ x in boxSetND b3 L, W x *
          (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign p.1.1 * (A₂ : ℝ) +
            boolSign p.1.2.1 * (A₃ : ℝ) + boolSign p.1.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
           Real.cos (Real.pi * ((B₁ : ℝ) + boolSign p.2.1 * (B₂ : ℝ) +
            boolSign p.2.2.1 * (B₃ : ℝ) + boolSign p.2.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
          fax x| ≤ 3 * E_ibp := by
    intro ⟨sa, sb⟩ hp_ne
    rw [abs_mul]
    have hraw3 := abs_shearRaw64_le_three A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ sa sb
    suffices hint_le : |∫ x in boxSetND b3 L, W x *
        (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) +
          boolSign sa.2.1 * (A₃ : ℝ) + boolSign sa.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
         Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
          boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
        fax x| ≤ E_ibp by
      exact mul_le_mul hraw3 hint_le (abs_nonneg _) (by positivity)
    by_cases hsa : sa ≠ saRes
    · set fA := (A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) + boolSign sa.2.1 * (A₃ : ℝ) +
        boolSign sa.2.2 * (A₄ : ℝ)
      have hfA_ge : Real.sqrt R_s ≤ |fA| := by
        have h3 : 3 * Real.sqrt R_s ≤ |fA| := by
          rcases sa with ⟨s2, s3, s4⟩
          cases s2 <;> cases s3 <;> cases s4
          · dsimp only [fA, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htA7 using 2; ring
          · dsimp only [fA, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htA6 using 2; ring
          · dsimp only [fA, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htA5 using 2; ring
          · dsimp only [fA, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htA4 using 2; ring
          · dsimp only [fA, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htA3 using 2; ring
          · exact absurd rfl hsa
          · dsimp only [fA, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htA2 using 2; ring
          · dsimp only [fA, boolSign]; simp only [↓reduceIte]
            convert htA1 using 2; ring
        linarith only [h3, hsq_pos]
      set ΩA := Real.pi * fA / L
      have hΩA_ge : Real.pi * Real.sqrt R_s / L ≤ |ΩA| := by
        dsimp only [ΩA]
        rw [show Real.pi * fA / L = (Real.pi / L) * fA by ring, abs_mul,
          abs_of_pos (div_pos Real.pi_pos hL),
          show Real.pi * Real.sqrt R_s / L = (Real.pi / L) * Real.sqrt R_s by ring]
        exact mul_le_mul_of_nonneg_left hfA_ge (by positivity)
      have hΩA_ne : ΩA ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hΩA_ge
        have hpos : 0 < Real.pi * Real.sqrt R_s / L := by positivity
        linarith only [hΩA_ge, hpos]
      set H1 : R3 → ℝ := fun x =>
        Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
          boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L) * fax x
      have hH1_c : Continuous H1 :=
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
            continuous_const)).div_const L)).mul hfax_c
      have hH1_b : ∀ x ∈ closedBox3 L, |H1 x| ≤ 1 := fun x _ => by
        dsimp only [H1]; rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (hfax_b x)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hH1_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
          H1 (boxPoint b3 1 t y) = H1 (boxPoint b3 1 0 y) := fun y t => by
        have h2 : ∀ s : ℝ, (boxPoint b3 1 s y) (2 : Fin 3) = y 1 := fun s => by
          have h12 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
          rw [← sl_inner_b3, ← h12, boxPoint_inner_succAbove]
        dsimp only [H1]; rw [h2 t, h2 0, hfax_indep1 y t]
      have hrew : (∫ x in boxSetND b3 L, W x *
          (Real.cos (Real.pi * fA * (x 1 + L / 2) / L) *
           Real.cos (Real.pi * ((B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) +
            boolSign sb.2.1 * (B₃ : ℝ) + boolSign sb.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
          fax x) =
          ∫ x in boxSetND b3 L, W x * H1 x * Real.cos (ΩA * (x 1 + L / 2) + 0) := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        dsimp only [H1, ΩA]
        rw [add_zero, show Real.pi * fA / L * (x 1 + L / 2) =
          Real.pi * fA * (x 1 + L / 2) / L by ring]
        ring
      rw [hrew]
      refine ((abs_boxIntegral_mul_cos_coord_le hL (by positivity : 0 ≤ 2 * M_q) hMdq
        zero_le_one hΩA_ne 1 hqp_cd1 hH1_c hH1_indep hH1_b hW_b (hdqp_b 1) (φ := 0)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hΩA_ge)).trans_eq ?_
      dsimp only [E_ibp]; rw [div_div_eq_mul_div]; ring
    · push Not at hsa
      have hsb : sb ≠ sbRes := fun h => hp_ne (Prod.ext hsa h)
      set fA := (A₁ : ℝ) + boolSign sa.1 * (A₂ : ℝ) + boolSign sa.2.1 * (A₃ : ℝ) +
        boolSign sa.2.2 * (A₄ : ℝ)
      set fB := (B₁ : ℝ) + boolSign sb.1 * (B₂ : ℝ) + boolSign sb.2.1 * (B₃ : ℝ) +
        boolSign sb.2.2 * (B₄ : ℝ)
      have hfB_ge : Real.sqrt R_s ≤ |fB| := by
        have h3 : 3 * Real.sqrt R_s ≤ |fB| := by
          rcases sb with ⟨s2, s3, s4⟩
          cases s2 <;> cases s3 <;> cases s4
          · dsimp only [fB, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htB7 using 2; ring
          · dsimp only [fB, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htB6 using 2; ring
          · exact absurd rfl hsb
          · dsimp only [fB, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htB5 using 2; ring
          · dsimp only [fB, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htB4 using 2; ring
          · dsimp only [fB, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htB3 using 2; ring
          · dsimp only [fB, boolSign]; simp only [Bool.false_eq_true, ↓reduceIte]
            convert htB2 using 2; ring
          · dsimp only [fB, boolSign]; simp only [↓reduceIte]
            convert htB1 using 2; ring
        linarith only [h3, hsq_pos]
      set ΩB := Real.pi * fB / L
      have hΩB_ge : Real.pi * Real.sqrt R_s / L ≤ |ΩB| := by
        dsimp only [ΩB]
        rw [show Real.pi * fB / L = (Real.pi / L) * fB by ring, abs_mul,
          abs_of_pos (div_pos Real.pi_pos hL),
          show Real.pi * Real.sqrt R_s / L = (Real.pi / L) * Real.sqrt R_s by ring]
        exact mul_le_mul_of_nonneg_left hfB_ge (by positivity)
      have hΩB_ne : ΩB ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hΩB_ge
        have hpos : 0 < Real.pi * Real.sqrt R_s / L := by positivity
        linarith only [hΩB_ge, hpos]
      set H2 : R3 → ℝ := fun x => Real.cos (Real.pi * fA * (x 1 + L / 2) / L) * fax x
      have hH2_c : Continuous H2 :=
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
            continuous_const)).div_const L)).mul hfax_c
      have hH2_b : ∀ x ∈ closedBox3 L, |H2 x| ≤ 1 := fun x _ => by
        dsimp only [H2]; rw [abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one _) (hfax_b x)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hH2_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ),
          H2 (boxPoint b3 2 t y) = H2 (boxPoint b3 2 0 y) := fun y t => by
        have h1 : ∀ s : ℝ, (boxPoint b3 2 s y) (1 : Fin 3) = y 1 := fun s => by
          have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
          rw [← sl_inner_b3, ← h21, boxPoint_inner_succAbove]
        dsimp only [H2]; rw [h1 t, h1 0, hfax_indep2 y t]
      have hrew : (∫ x in boxSetND b3 L, W x *
          (Real.cos (Real.pi * fA * (x 1 + L / 2) / L) *
           Real.cos (Real.pi * fB * (x 2 + L / 2) / L)) * fax x) =
          ∫ x in boxSetND b3 L, W x * H2 x * Real.cos (ΩB * (x 2 + L / 2) + 0) := by
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        dsimp only [H2, ΩB]
        rw [add_zero, show Real.pi * fB / L * (x 2 + L / 2) =
          Real.pi * fB * (x 2 + L / 2) / L by ring]
        ring
      rw [hrew]
      refine ((abs_boxIntegral_mul_cos_coord_le hL (by positivity : 0 ≤ 2 * M_q) hMdq
        zero_le_one hΩB_ne 2 hqp_cd1 hH2_c hH2_indep hH2_b hW_b (hdqp_b 2) (φ := 0)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hΩB_ge)).trans_eq ?_
      dsimp only [E_ibp]; rw [div_div_eq_mul_div]; ring
  have h64_int :
      (∫ x in boxSetND b3 L, W x * propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ x * fax x) =
      (1 / 32 : ℝ) *
        (shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes *
          (∫ x in boxSetND b3 L, W x * H_PQ x * fax x) +
         ∑ p ∈ (Finset.univ : Finset ((Bool × Bool × Bool) × (Bool × Bool × Bool))).erase
            (saRes, sbRes),
          shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ p.1 p.2 *
            (∫ x in boxSetND b3 L, W x *
              (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign p.1.1 * (A₂ : ℝ) +
                boolSign p.1.2.1 * (A₃ : ℝ) + boolSign p.1.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
               Real.cos (Real.pi * ((B₁ : ℝ) + boolSign p.2.1 * (B₂ : ℝ) +
                boolSign p.2.2.1 * (B₃ : ℝ) + boolSign p.2.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
              fax x)) := by
    have hp_int : ∀ p : (Bool × Bool × Bool) × (Bool × Bool × Bool),
        IntegrableOn (fun x : R3 =>
          shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ p.1 p.2 *
            (W x *
              (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign p.1.1 * (A₂ : ℝ) +
                boolSign p.1.2.1 * (A₃ : ℝ) + boolSign p.1.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
               Real.cos (Real.pi * ((B₁ : ℝ) + boolSign p.2.1 * (B₂ : ℝ) +
                boolSign p.2.2.1 * (B₃ : ℝ) + boolSign p.2.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
              fax x)) (boxSetND b3 L) volume := fun p =>
      integrableOn_boxSetND_of_continuousR b3 L <|
        continuous_const.mul ((hqp_cd1.continuous.mul
          ((Real.continuous_cos.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
              continuous_const)).div_const L)).mul
          (Real.continuous_cos.comp ((continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
              continuous_const)).div_const L)))).mul hfax_c)
    have hpt : ∀ x : R3,
        W x * propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ x * fax x =
        (1 / 32 : ℝ) *
          ∑ p : (Bool × Bool × Bool) × (Bool × Bool × Bool),
            shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ p.1 p.2 *
              (W x *
                (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign p.1.1 * (A₂ : ℝ) +
                  boolSign p.1.2.1 * (A₃ : ℝ) + boolSign p.1.2.2 * (A₄ : ℝ)) *
                  (x 1 + L / 2) / L) *
                 Real.cos (Real.pi * ((B₁ : ℝ) + boolSign p.2.1 * (B₂ : ℝ) +
                  boolSign p.2.2.1 * (B₃ : ℝ) + boolSign p.2.2.2 * (B₄ : ℝ)) *
                  (x 2 + L / 2) / L)) * fax x) := fun x => by
      unfold propShearHtr
      have h32 : ∀ s : ℝ, W x * ((1 / 32 : ℝ) * s) * fax x = (1 / 32 : ℝ) * (W x * s * fax x) :=
        fun s => by ring
      rw [h32]
      congr 1
      rw [Fintype.sum_prod_type (α₁ := Bool × Bool × Bool) (α₂ := Bool × Bool × Bool)]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun sa _ => Finset.sum_congr rfl fun sb _ => by ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      sl_integral_finset_sum Finset.univ (fun p _ => hp_int p)]
    congr 1
    simp_rw [MeasureTheory.integral_const_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (saRes, sbRes))]
    congr 1
    congr 1
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [saRes, sbRes, boolSign, H_PQ]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    have hP_eq : (A₁ : ℝ) + (A₂ : ℝ) + -(A₃ : ℝ) + (A₄ : ℝ) = (P : ℝ) := by linarith only [hA_res]
    have hQ_eq : (B₁ : ℝ) + -(B₂ : ℝ) + (B₃ : ℝ) + -(B₄ : ℝ) = (Q : ℝ) := by linarith only [hB_res]
    rw [hP_eq, hQ_eq]
  rw [h64_int, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at hax_N0
  have hrest63 : |∑ p ∈ (Finset.univ : Finset ((Bool × Bool × Bool) × (Bool × Bool × Bool))).erase
      (saRes, sbRes),
      shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ p.1 p.2 *
        (∫ x in boxSetND b3 L, W x *
          (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign p.1.1 * (A₂ : ℝ) +
            boolSign p.1.2.1 * (A₃ : ℝ) + boolSign p.1.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
           Real.cos (Real.pi * ((B₁ : ℝ) + boolSign p.2.1 * (B₂ : ℝ) +
            boolSign p.2.2.1 * (B₃ : ℝ) + boolSign p.2.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
          fax x)| ≤ 63 * (3 * E_ibp) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _p ∈ (Finset.univ : Finset ((Bool × Bool × Bool) × (Bool × Bool × Bool))).erase
          (saRes, sbRes), (3 * E_ibp) :=
          Finset.sum_le_sum fun p hp => htr_spurious p (Finset.ne_of_mem_erase hp)
      _ = 63 * (3 * E_ibp) := by
          rw [Finset.sum_const,
            show ((Finset.univ : Finset ((Bool × Bool × Bool) × (Bool × Bool × Bool))).erase
              (saRes, sbRes)).card = 63 by decide,
            nsmul_eq_mul]
          ring
  have hres_raw_bd :
      |shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes *
        (∫ x in boxSetND b3 L, W x * H_PQ x * fax x)| ≤
      32 * B_ax + 189 * E_ibp := by
    have htri := abs_sub_le
      (shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes *
        (∫ x in boxSetND b3 L, W x * H_PQ x * fax x))
      (-(∑ p ∈ (Finset.univ : Finset ((Bool × Bool × Bool) × (Bool × Bool × Bool))).erase
        (saRes, sbRes),
        shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ p.1 p.2 *
          (∫ x in boxSetND b3 L, W x *
            (Real.cos (Real.pi * ((A₁ : ℝ) + boolSign p.1.1 * (A₂ : ℝ) +
              boolSign p.1.2.1 * (A₃ : ℝ) + boolSign p.1.2.2 * (A₄ : ℝ)) * (x 1 + L / 2) / L) *
             Real.cos (Real.pi * ((B₁ : ℝ) + boolSign p.2.1 * (B₂ : ℝ) +
              boolSign p.2.2.1 * (B₃ : ℝ) + boolSign p.2.2.2 * (B₄ : ℝ)) * (x 2 + L / 2) / L)) *
            fax x))) 0
    simp only [sub_neg_eq_add, sub_zero, abs_neg] at htri
    linarith only [htri, hax_N0, hrest63]
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hraw_ge)] at hres_raw_bd
  have h1 : (1 / 5 : ℝ) * |∫ x in boxSetND b3 L, W x * H_PQ x * fax x| ≤
      shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes *
        |∫ x in boxSetND b3 L, W x * H_PQ x * fax x| :=
    mul_le_mul_of_nonneg_right hraw_ge (abs_nonneg _)
  linarith only [hres_raw_bd, h1]

/-- **Propagating `neuCosCoeff` Bound via Divergence-Free Shear Waveguides (`F_+ × F_-`):**
For `R_s = (ω / √μ) * L / π ≥ 200000` and every low mode `(N₀, P, Q)` with
`N₀, P, Q ≤ R_s^{1/5}`, bounds `|neuCosCoeff L (q₁ - p₁) ![N₀, P, Q]|` by data + remainder +
`O(ω^{-1/2})` stationary-phase error! -/
theorem navier_disjoint_prop_neuCosCoeff_bound
    {L lam mu ω M_q M_dq δ ε : ℝ} {N : ℕ}
    (hL : 0 < L) (hg : IsNavierLameSpectralGap L lam mu ω)
    (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hε_rad : 3 * ε ≤ navierPolyRadius L lam mu M_q N ω)
    (hN1 : 1 ≤ N)
    (hRs : (200000 : ℝ) ≤ (ω / Real.sqrt mu) * L / Real.pi)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
    (hqp_cd1 : ContDiff ℝ 1 (fun x => q 1 x - p 1 x))
    (hdqp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (fun y => q 1 y - p 1 y) x| ≤ M_dq)
    (hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
      (hg_c : Continuous g)
      (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
      (_hg_top : NavierDataOffTopFace L lam mu g)
      (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
      (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
      (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
      (_hw'_bot : NavierDataOffBotFace L lam mu w'),
      |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
        weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
          hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
        δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖)
    {N₀ P Q : ℕ}
    (hN_le : (N₀ : ℝ) ≤ ((ω / Real.sqrt mu) * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hP_le : (P : ℝ) ≤ ((ω / Real.sqrt mu) * L / Real.pi) ^ ((1 : ℝ) / 5))
    (hQ_le : (Q : ℝ) ≤ ((ω / Real.sqrt mu) * L / Real.pi) ^ ((1 : ℝ) / 5)) :
    let ks := ω / Real.sqrt mu
    let R_s := ks * L / Real.pi
    let E_ext := (δ * (Real.sqrt (L ^ 3) * (1 + 3 * ks))) / ε ^ 3 +
      L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
        (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ 5 * ε ^ 2
    let E_ibp := L ^ 3 * (4 * M_q + L * M_dq) / (Real.pi * Real.sqrt R_s)
    |neuCosCoeff L (fun x => q 1 x - p 1 x) ![N₀, P, Q]| ≤
      Real.sqrt (2 / L) ^ 3 *
        (5120 * E_ext + 400000 * E_ibp +
          3072000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s) := by
  intro ks R_s E_ext E_ibp
  have hmu : 0 < mu := hg.2.1
  have hω : 0 < ω := hg.1
  have hks_pos : 0 < ks := div_pos hω (Real.sqrt_pos.mpr hmu)
  have ⟨hsq_ge, hsq_le, _, _⟩ := dfh_Rk_basic_bounds hRs
  have hRs_pos : 0 < R_s := by linarith only [hRs]
  have hsq_pos : 0 < Real.sqrt R_s := by linarith only [hsq_ge]
  set W : R3 → ℝ := fun x => q 1 x - p 1 x
  have hm1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_q := fun x hx => by
    dsimp only [W]; have := abs_sub (q 1 x) (p 1 x); linarith [hq_b 1 hm1 x hx, hp_b 1 hm1 x hx]
  set H_PQ : R3 → ℝ := fun x =>
    Real.cos (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hHPQ_c : Continuous H_PQ :=
    (Real.continuous_cos.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 :=
        ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L)).mul
    (Real.continuous_cos.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hHPQ_b : ∀ x ∈ closedBox3 L, |H_PQ x| ≤ 1 := fun x _ => by
    dsimp only [H_PQ]; rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set I_c : ℝ := ∫ x in boxSetND b3 L,
    W x * H_PQ x * Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2))
  set I_s : ℝ := ∫ x in boxSetND b3 L,
    W x * H_PQ x * Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2))
  set B₄ : ℕ := Nat.floor ((40 / 100 : ℝ) * R_s)
  set A₄0 : ℕ := Nat.floor ((35 / 100 : ℝ) * R_s)
  -- Per-phase bound on `|I_c * cos(ω₄(phase) * L) - I_s * sin(ω₄(phase) * L)|`:
  have hphase_bd : ∀ phase : Fin 2,
      |I_c * Real.cos (wgPropFreq L ks (A₄0 + phase.1 - 1) (B₄ - 1) * L) -
       I_s * Real.sin (wgPropFreq L ks (A₄0 + phase.1 - 1) (B₄ - 1) * L)| ≤
      1280 * E_ext + 100000 * E_ibp +
        768000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s := by
    intro phase
    set M_step : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.sqrt R_s)
    set A₀ : ℕ := Nat.floor ((25 / 100 : ℝ) * R_s)
    set A₄ : ℕ := A₄0 + phase.1
    set A₃ : ℕ := 2 * A₀ + 14 * M_step + A₄ - P
    set B₃ : ℕ := B₄ + 4 * M_step + Q
    obtain ⟨A₁, A₂, B₁, B₂, hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4,
      hA_res, hB_res, h1_sq, h2_sq, h3_sq, h4_sq,
      hw1_lo, hw2_lo, hw3_lo, hw4_lo, hw4_hi, hres,
      hwsum_le, hax2, hax3, hax4, hax5, hax6, hax7,
      htA1, htA2, htA3, htA4, htA5, htA6, htA7,
      htB1, htB2, htB3, htB4, htB5, htB6, htB7⟩ :=
      odd_prop_exists_quad hRs hN_le hP_le hQ_le phase
    -- Extract box bounds on `A₃, B₃, A₄, B₄` needed for `one_fifth_le_shearRaw64_res`:
    have hM_le : (M_step : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt R_s := Nat.floor_le (by positivity)
    have hM_lo : (49 / 100 : ℝ) * Real.sqrt R_s ≤ (M_step : ℝ) := by
      dsimp only [M_step]; have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * Real.sqrt R_s)
      linarith only [this, hsq_ge]
    have hM_R : (M_step : ℝ) ≤ R_s / 800 := by linarith only [hM_le, hsq_le]
    have ⟨_, _, hcut_sq, hcut_R⟩ := dfh_Rk_basic_bounds hRs
    have hP_R : (P : ℝ) ≤ R_s / 8000 := by linarith only [hP_le, hcut_R]
    have hQ_R : (Q : ℝ) ≤ R_s / 8000 := by linarith only [hQ_le, hcut_R]
    have hA0_le : (A₀ : ℝ) ≤ (25 / 100 : ℝ) * R_s := Nat.floor_le (by positivity)
    have hA0_ge : (25 / 100 : ℝ) * R_s - 1 < (A₀ : ℝ) := by
      dsimp only [A₀]; have := Nat.lt_floor_add_one ((25 / 100 : ℝ) * R_s); linarith only [this]
    have hB4_le : (B₄ : ℝ) ≤ (40 / 100 : ℝ) * R_s := Nat.floor_le (by positivity)
    have hB4_ge : (40 / 100 : ℝ) * R_s - 1 < (B₄ : ℝ) := by
      dsimp only [B₄]; have := Nat.lt_floor_add_one ((40 / 100 : ℝ) * R_s); linarith only [this]
    have hph_le : (phase.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : phase.1 ≤ 1)
    have hph_nn : (0 : ℝ) ≤ (phase.1 : ℝ) := Nat.cast_nonneg _
    have hA4_raw : (A₄ : ℝ) ≤ (35 / 100 : ℝ) * R_s + 1 := by
      dsimp only [A₄, A₄0]; push_cast
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (35 / 100 : ℝ) * R_s)
      linarith only [this, hph_le]
    have hA4_hi : (A₄ : ℝ) ≤ (351 / 1000 : ℝ) * R_s := by linarith only [hA4_raw, hRs]
    have hA4_lo : (349 / 1000 : ℝ) * R_s ≤ (A₄ : ℝ) := by
      dsimp only [A₄, A₄0]; push_cast
      have := Nat.lt_floor_add_one ((35 / 100 : ℝ) * R_s)
      linarith only [this, hph_nn, hRs]
    have hB4_lo : (399 / 1000 : ℝ) * R_s ≤ (B₄ : ℝ) := by linarith only [hB4_ge, hRs]
    have hB4_hi : (B₄ : ℝ) ≤ (401 / 1000 : ℝ) * R_s := by linarith only [hB4_le, hRs]
    have hP_le_14M : P ≤ 14 * M_step := by
      have : (P : ℝ) ≤ 14 * (M_step : ℝ) := by linarith only [hP_le, hcut_sq, hM_lo, hsq_ge]
      exact_mod_cast this
    have hA3_c : (A₃ : ℝ) = 2 * (A₀ : ℝ) + 14 * (M_step : ℝ) + (A₄ : ℝ) - (P : ℝ) := by
      dsimp only [A₃]; rw [Nat.cast_sub (by omega : P ≤ 2 * A₀ + 14 * M_step + A₄)]; push_cast; ring
    have hB3_c : (B₃ : ℝ) = (B₄ : ℝ) + 4 * (M_step : ℝ) + (Q : ℝ) := by
      dsimp only [B₃]; push_cast; ring
    have hA3_lo : (848 / 1000 : ℝ) * R_s ≤ (A₃ : ℝ) := by
      linarith only [hA3_c, hA0_ge, hM_lo, hsq_ge, hA4_lo, hP_R, hRs]
    have hA3_hi : (A₃ : ℝ) ≤ (868 / 1000 : ℝ) * R_s := by
      linarith only [hA3_c, hA0_le, hM_R, hA4_raw, Nat.cast_nonneg (α := ℝ) P, hRs]
    have hB3_lo : (399 / 1000 : ℝ) * R_s ≤ (B₃ : ℝ) := by
      linarith only [hB3_c, hB4_ge, Nat.cast_nonneg (α := ℝ) M_step,
        Nat.cast_nonneg (α := ℝ) Q, hRs]
    have hB3_hi : (B₃ : ℝ) ≤ (406 / 1000 : ℝ) * R_s := by
      linarith only [hB3_c, hB4_le, hM_R, hQ_R]
    have hraw_ge : (1 / 5 : ℝ) ≤ shearRaw64 A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ saRes sbRes :=
      one_fifth_le_shearRaw64_res hRs hN_le hP_le hQ_le hA1 hA2 hB1 hB2 hA_res
        h1_sq h2_sq h3_sq h4_sq hA3_lo hA3_hi hB3_lo hB3_hi hA4_lo hA4_hi hB4_lo hB4_hi
        hw1_lo hw2_lo hw3_lo hw4_hi hres
    -- Propagating condition `wgTransFreq^2 ≤ ks^2` for all 4 shear waveguides:
    have hp1 : wgTransFreq L (A₁ - 1) (B₁ - 1) ^ 2 ≤ ks ^ 2 :=
      wgTransFreq_sq_le_of_scaled hL hA1 hB1 h1_sq
    have hp2 : wgTransFreq L (A₂ - 1) (B₂ - 1) ^ 2 ≤ ks ^ 2 :=
      wgTransFreq_sq_le_of_scaled hL hA2 hB2 h2_sq
    have hp3 : wgTransFreq L (A₃ - 1) (B₃ - 1) ^ 2 ≤ ks ^ 2 :=
      wgTransFreq_sq_le_of_scaled hL hA3 hB3 h3_sq
    have hp4 : wgTransFreq L (A₄ - 1) (B₄ - 1) ^ 2 ≤ ks ^ 2 :=
      wgTransFreq_sq_le_of_scaled hL hA4 hB4 h4_sq
    set u₁ := topFaceShearProp L mu ω (A₁ - 1) (B₁ - 1)
    set u₂ := topFaceShearProp L mu ω (A₂ - 1) (B₂ - 1)
    set u₃ := topFaceShearProp L mu ω (A₃ - 1) (B₃ - 1)
    set w₄ := botFaceShearProp L mu ω (A₄ - 1) (B₄ - 1)
    -- Apply `navier_disjoint_cubic_polarize`:
    have hpol : |∫ x in boxSetND b3 L, W x *
        (2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w₄ x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w₄ x⟫_ℝ +
          ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w₄ x⟫_ℝ))| ≤ E_ext :=
      (navier_disjoint_cubic_polarize hL hg hMq hδ hε hε_rad hN1 hq_c hq_b hp_c hp_b
        (topFaceShearProp_contDiff L mu ω (A₁ - 1) (B₁ - 1))
        (topFaceShearProp_contDiff L mu ω (A₂ - 1) (B₂ - 1))
        (topFaceShearProp_contDiff L mu ω (A₃ - 1) (B₃ - 1))
        (fun x _ => navierLameOp_topFaceShearProp_zero hL lam hmu hp1 x)
        (fun x _ => navierLameOp_topFaceShearProp_zero hL lam hmu hp2 x)
        (fun x _ => navierLameOp_topFaceShearProp_zero hL lam hmu hp3 x)
        (topFaceShearProp_dataOffTopFace hL lam mu ω (A₁ - 1) (B₁ - 1))
        (topFaceShearProp_dataOffTopFace hL lam mu ω (A₂ - 1) (B₂ - 1))
        (topFaceShearProp_dataOffTopFace hL lam mu ω (A₃ - 1) (B₃ - 1))
        (fun x _ => norm_topFaceShearProp_le_one L mu ω (A₁ - 1) (B₁ - 1) x)
        (fun x _ => norm_topFaceShearProp_le_one L mu ω (A₂ - 1) (B₂ - 1) x)
        (fun x _ => norm_topFaceShearProp_le_one L mu ω (A₃ - 1) (B₃ - 1) x)
        (botFaceShearProp_contDiff L mu ω (A₄ - 1) (B₄ - 1))
        (fun x _ => navierLameOp_botFaceShearProp_zero hL lam hmu hp4 x)
        (botFaceShearProp_dataOffBotFace hL lam mu ω (A₄ - 1) (B₄ - 1))
        (fun x _ => norm_botFaceShearProp_le_one L mu ω (A₄ - 1) (B₄ - 1) x)
        hdata).trans (add_le_add
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_embH1Vec_botFaceShearProp_le hL hmu hω.le hp4) hδ)
            (by positivity)) le_rfl)
    -- Rewrite integrand via `shear_four_polarization_eq_sum64` + `sin_mul_four_eq`:
    set ω₁ := wgPropFreq L ks (A₁ - 1) (B₁ - 1)
    set ω₂ := wgPropFreq L ks (A₂ - 1) (B₂ - 1)
    set ω₃ := wgPropFreq L ks (A₃ - 1) (B₃ - 1)
    set ω₄ := wgPropFreq L ks (A₄ - 1) (B₄ - 1)
    set H_tr : R3 → ℝ := propShearHtr L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄
    have hHtr_eq : ∀ x : R3,
        2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w₄ x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w₄ x⟫_ℝ +
          ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w₄ x⟫_ℝ) =
        H_tr x * (Real.sin (ω₁ * (x 0 + L / 2)) * Real.sin (ω₂ * (x 0 + L / 2)) *
          Real.sin (ω₃ * (x 0 + L / 2)) * Real.sin (ω₄ * (L / 2 - x 0))) := fun x => by
      have h64 := shear_four_polarization_eq_sum64 (L := L) hA1 hB1 hA2 hB2 hA3 hB3 hA4 hB4
        (Real.sin (ω₁ * (x 0 + L / 2))) (Real.sin (ω₂ * (x 0 + L / 2)))
        (Real.sin (ω₃ * (x 0 + L / 2))) (Real.sin (ω₄ * (L / 2 - x 0))) x
      have hu1_x : u₁ x = shearWaveguide L
          (fun _ => Real.sin (ω₁ * (x 0 + L / 2))) (A₁ - 1) (B₁ - 1) x := rfl
      have hu2_x : u₂ x = shearWaveguide L
          (fun _ => Real.sin (ω₂ * (x 0 + L / 2))) (A₂ - 1) (B₂ - 1) x := rfl
      have hu3_x : u₃ x = shearWaveguide L
          (fun _ => Real.sin (ω₃ * (x 0 + L / 2))) (A₃ - 1) (B₃ - 1) x := rfl
      have hw4_x : w₄ x = shearWaveguide L
          (fun _ => Real.sin (ω₄ * (L / 2 - x 0))) (A₄ - 1) (B₄ - 1) x := rfl
      rw [hu1_x, hu2_x, hu3_x, hw4_x, h64]
      dsimp only [H_tr]; unfold propShearHtr
      ring
    have hHtr_c : Continuous H_tr := propShearHtr_continuous L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄
    have hHtr_b : ∀ x : R3, |H_tr x| ≤ 6 := abs_propShearHtr_le_six L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄
    have hHtr_indep0 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        H_tr (boxPoint b3 0 t y) = H_tr (boxPoint b3 0 0 y) :=
      propShearHtr_indep0 L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄
    -- Step 1 (Axial 8-term isolation):
    let Ω_vec : Fin 8 → ℝ := j2Fin8
      (ω₁ + ω₂ + ω₃ - ω₄) (ω₁ + ω₂ + ω₃ + ω₄) (ω₁ + ω₂ - ω₃ - ω₄) (ω₁ + ω₂ - ω₃ + ω₄)
      (ω₁ - ω₂ + ω₃ - ω₄) (ω₁ - ω₂ + ω₃ + ω₄) (ω₁ - ω₂ - ω₃ - ω₄) (ω₁ - ω₂ - ω₃ + ω₄)
    let φ_vec : Fin 8 → ℝ := j2Fin8
      (ω₄ * L) (-ω₄ * L) (ω₄ * L) (-ω₄ * L) (ω₄ * L) (-ω₄ * L) (ω₄ * L) (-ω₄ * L)
    let sgn8 : Fin 8 → ℝ := j2Fin8 1 (-1) (-1) 1 (-1) 1 1 (-1)
    have hω1_eq := wgPropFreq_eq_scaled (k := ks) hL hA1 hB1
    have hω2_eq := wgPropFreq_eq_scaled (k := ks) hL hA2 hB2
    have hω3_eq := wgPropFreq_eq_scaled (k := ks) hL hA3 hB3
    have hω4_eq := wgPropFreq_eq_scaled (k := ks) hL hA4 hB4
    have hax_id : ∀ x : R3,
        W x * (2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w₄ x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w₄ x⟫_ℝ +
          ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w₄ x⟫_ℝ)) =
        (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j *
          (W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)) := fun x => by
      rw [hHtr_eq, ← mul_assoc (W x) (H_tr x), sin_mul_four_eq, Fin.sum_univ_eight]
      dsimp only [sgn8, Ω_vec, φ_vec, j2Fin8]
      have a0 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have a1 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ + ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      have a2 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ - ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have a3 : ω₁ * (x 0 + L / 2) + ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ + ω₂ - ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      have a4 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have a5 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) + ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ + ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      have a6 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) +
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ - ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L := by ring
      have a7 : ω₁ * (x 0 + L / 2) - ω₂ * (x 0 + L / 2) - ω₃ * (x 0 + L / 2) -
          ω₄ * (L / 2 - x 0) = (ω₁ - ω₂ - ω₃ + ω₄) * (x 0 + L / 2) + -ω₄ * L := by ring
      rw [a0, a1, a2, a3, a4, a5, a6, a7]
      ring
    -- Non-resonant axial modes `j ≠ 0` have `|Ω_vec j| ≥ (20/100) * (π R_s / L) ≥ (π √R_s / L)`:
    have hax_spurious : ∀ j : Fin 8, j ≠ 0 →
        |sgn8 j * ∫ x in boxSetND b3 L,
          W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)| ≤ 6 * E_ibp := by
      intro j hj
      have hsgn_abs : |sgn8 j| = 1 := by
        match j with
        | ⟨0, _⟩ => exact abs_one
        | ⟨1, _⟩ => exact abs_neg (1 : ℝ) |>.trans abs_one
        | ⟨2, _⟩ => exact abs_neg (1 : ℝ) |>.trans abs_one
        | ⟨3, _⟩ => exact abs_one
        | ⟨4, _⟩ => exact abs_neg (1 : ℝ) |>.trans abs_one
        | ⟨5, _⟩ => exact abs_one
        | ⟨6, _⟩ => exact abs_one
        | ⟨7, _⟩ => exact abs_neg (1 : ℝ) |>.trans abs_one
        | ⟨_ + 8, h⟩ => omega
      rw [abs_mul, hsgn_abs, one_mul]
      have hΩ_ge : Real.pi * Real.sqrt R_s / L ≤ |Ω_vec j| := by
        have hfg := prop_axial_spurious_freq_ge hL hRs hsq_le hw1_lo hw2_lo hw3_lo hw4_lo
          hax2 hax3 hax4 hax5 hax6 hax7 hj
        dsimp only [Ω_vec, ω₁, ω₂, ω₃, ω₄]
        rwa [hω1_eq, hω2_eq, hω3_eq, hω4_eq]
      have hΩ_ne : Ω_vec j ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hΩ_ge
        have hpos : 0 < Real.pi * Real.sqrt R_s / L := by positivity
        linarith only [hΩ_ge, hpos]
      have hibp := (abs_boxIntegral_mul_cos_coord_le hL (by positivity : 0 ≤ 2 * M_q) hMdq
        (by norm_num : (0 : ℝ) ≤ 6) hΩ_ne 0 hqp_cd1 hHtr_c hHtr_indep0
        (fun x _ => hHtr_b x) hW_b (hdqp_b 0) (φ := φ_vec j)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hΩ_ge)
      refine hibp.trans_eq ?_
      dsimp only [E_ibp]
      rw [div_div_eq_mul_div]
      ring
    -- Isolate `j = 0` axial mode:
    have hax0_bd :
        |∫ x in boxSetND b3 L, W x * H_tr x *
          Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L)| ≤
        8 * E_ext + 42 * E_ibp := by
      have hint_j : ∀ j : Fin 8, IntegrableOn (fun x : R3 =>
          sgn8 j * (W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)))
          (boxSetND b3 L) volume := fun j =>
        integrableOn_boxSetND_of_continuousR b3 L <|
          continuous_const.mul ((hqp_cd1.continuous.mul hHtr_c).mul
            (Real.continuous_cos.comp ((continuous_const.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
              continuous_const)))
      have hsum_int :
          (∫ x in boxSetND b3 L, W x *
            (2 * (⟪u₁ x, u₂ x⟫_ℝ * ⟪u₃ x, w₄ x⟫_ℝ + ⟪u₁ x, u₃ x⟫_ℝ * ⟪u₂ x, w₄ x⟫_ℝ +
              ⟪u₂ x, u₃ x⟫_ℝ * ⟪u₁ x, w₄ x⟫_ℝ))) =
          (1 / 8 : ℝ) * ∑ j : Fin 8, sgn8 j *
            ∫ x in boxSetND b3 L, W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j) := by
        simp_rw [hax_id]
        rw [MeasureTheory.integral_const_mul,
          sl_integral_finset_sum Finset.univ (fun j _ => hint_j j)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
      rw [hsum_int, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at hpol
      have hsplit8 : (∑ j : Fin 8, sgn8 j *
          ∫ x in boxSetND b3 L, W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)) =
          (∫ x in boxSetND b3 L, W x * H_tr x *
            Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L)) +
          ∑ j ∈ (Finset.univ : Finset (Fin 8)).erase 0, sgn8 j *
            ∫ x in boxSetND b3 L, W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))]
        simp [sgn8, Ω_vec, φ_vec, j2Fin8]
      rw [hsplit8] at hpol
      have hrest : |∑ j ∈ (Finset.univ : Finset (Fin 8)).erase 0, sgn8 j *
          ∫ x in boxSetND b3 L, W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j)| ≤
          7 * (6 * E_ibp) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 8)).erase 0, (6 * E_ibp) :=
              Finset.sum_le_sum fun j hj => hax_spurious j (Finset.ne_of_mem_erase hj)
          _ = 7 * (6 * E_ibp) := by
              rw [Finset.sum_const,
                show ((Finset.univ : Finset (Fin 8)).erase 0).card = 7 by decide, nsmul_eq_mul]
              ring
      have htri := abs_sub_le
        (∫ x in boxSetND b3 L, W x * H_tr x *
          Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L))
        (-(∑ j ∈ (Finset.univ : Finset (Fin 8)).erase 0, sgn8 j *
          ∫ x in boxSetND b3 L, W x * H_tr x * Real.cos (Ω_vec j * (x 0 + L / 2) + φ_vec j))) 0
      simp only [sub_neg_eq_add, sub_zero, abs_neg] at htri
      linarith only [hpol, hrest, htri]
    -- Shift `(ω₁ + ω₂ + ω₃ - ω₄)` to `π N₀ / L` via `abs_boxIntegral_trig_freq_shift_cos_le`:
    let E_sp : ℝ := Real.pi * L ^ 3 * M_q / Real.sqrt R_s
    set fax : R3 → ℝ := fun x => Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) + ω₄ * L)
    have hfax_c : Continuous fax :=
      Real.continuous_cos.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)).add
        continuous_const)
    have hshift :
        |(∫ x in boxSetND b3 L, W x * H_tr x * fax x) -
         (∫ x in boxSetND b3 L, W x * H_tr x *
          Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L))| ≤
        4800 * E_sp := by
      rw [abs_sub_comm]
      refine (abs_boxIntegral_trig_freq_shift_cos_le hL (by positivity : 0 ≤ 2 * M_q)
        (by norm_num : (0 : ℝ) ≤ 6) hqp_cd1.continuous hHtr_c hW_b (fun x _ => hHtr_b x)).trans ?_
      have hdiff : |(ω₁ + ω₂ + ω₃ - ω₄) - Real.pi * (N₀ : ℝ) / L| ≤
          (Real.pi / L) * (400 / Real.sqrt R_s) := by
        have hfac : ∀ a b c d e : ℝ,
            (Real.pi / L) * a + (Real.pi / L) * b + (Real.pi / L) * c - (Real.pi / L) * d -
              Real.pi * e / L = (Real.pi / L) * (a + b + c - d - e) :=
          fun a b c d e => by ring
        dsimp only [ω₁, ω₂, ω₃, ω₄]
        rw [hω1_eq, hω2_eq, hω3_eq, hω4_eq, hfac,
          abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
        exact mul_le_mul_of_nonneg_left hres (by positivity)
      calc L ^ 4 * (2 * M_q) * 6 * |(ω₁ + ω₂ + ω₃ - ω₄) - Real.pi * (N₀ : ℝ) / L|
          ≤ L ^ 4 * (2 * M_q) * 6 * ((Real.pi / L) * (400 / Real.sqrt R_s)) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (L * L⁻¹) * (4800 * E_sp) := by dsimp only [E_sp]; ring
        _ = 4800 * E_sp := by rw [mul_inv_cancel₀ hL.ne', one_mul]
    have hax_N0 :
        |∫ x in boxSetND b3 L, W x * H_tr x * fax x| ≤
        8 * E_ext + 42 * E_ibp + 4800 * E_sp := by
      have htri := abs_sub_le
        (∫ x in boxSetND b3 L, W x * H_tr x * fax x)
        (∫ x in boxSetND b3 L, W x * H_tr x *
          Real.cos ((ω₁ + ω₂ + ω₃ - ω₄) * (x 0 + L / 2) + ω₄ * L)) 0
      simp only [sub_zero] at htri
      linarith only [htri, hshift, hax0_bd]
    -- Step 2 (Transverse 64-term isolation of `(saRes, sbRes)`):
    have hfax_indep1 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        fax (boxPoint b3 1 t y) = fax (boxPoint b3 1 0 y) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 1 s y) (0 : Fin 3) = y 0 := fun s => by
        have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h10, boxPoint_inner_succAbove]
      dsimp only [fax]; rw [h0 t, h0 0]
    have hfax_indep2 : ∀ (y : Fin 2 → ℝ) (t : ℝ),
        fax (boxPoint b3 2 t y) = fax (boxPoint b3 2 0 y) := fun y t => by
      have h0 : ∀ s : ℝ, (boxPoint b3 2 s y) (0 : Fin 3) = y 0 := fun s => by
        have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
        rw [← sl_inner_b3, ← h20, boxPoint_inner_succAbove]
      dsimp only [fax]; rw [h0 t, h0 0]
    have hdiv5_raw : |∫ x in boxSetND b3 L, W x * H_PQ x * fax x| ≤
        5 * (32 * (8 * E_ext + 42 * E_ibp + 4800 * E_sp) + 189 * E_ibp) :=
      prop_transverse64_isolate hL hMq hMdq hsq_pos hqp_cd1 hW_b hdqp_b hfax_c
        (fun x => Real.abs_cos_le_one _) hfax_indep1 hfax_indep2
        hA_res hB_res htA1 htA2 htA3 htA4 htA5 htA6 htA7
        htB1 htB2 htB3 htB4 htB5 htB6 htB7 hraw_ge hax_N0
    have hdiv5 : |∫ x in boxSetND b3 L, W x * H_PQ x * fax x| ≤
        5 * (256 * E_ext + 1533 * E_ibp + 153600 * E_sp) := by
      linarith only [hdiv5_raw]
    have hfax_expand : (∫ x in boxSetND b3 L, W x * H_PQ x * fax x) =
        I_c * Real.cos (ω₄ * L) - I_s * Real.sin (ω₄ * L) := by
      have hpt : ∀ x : R3,
          W x * H_PQ x * fax x =
          Real.cos (ω₄ * L) * (W x * H_PQ x * Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2))) -
          Real.sin (ω₄ * L) * (W x * H_PQ x * Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 +
            L / 2))) :=
        fun x => by dsimp only [fax]; rw [Real.cos_add]; ring
      simp_rw [hpt]
      have hi_c : IntegrableOn (fun x : R3 =>
          Real.cos (ω₄ * L) * (W x * H_PQ x * Real.cos ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2))))
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L <|
          continuous_const.mul ((hqp_cd1.continuous.mul hHPQ_c).mul
            (Real.continuous_cos.comp (continuous_const.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))))
      have hi_s : IntegrableOn (fun x : R3 =>
          Real.sin (ω₄ * L) * (W x * H_PQ x * Real.sin ((Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2))))
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L <|
          continuous_const.mul ((hqp_cd1.continuous.mul hHPQ_c).mul
            (Real.continuous_sin.comp (continuous_const.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))))
      rw [MeasureTheory.integral_sub hi_c hi_s, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
      dsimp only [I_c, I_s]
      ring
    rw [hfax_expand] at hdiv5
    dsimp only [ω₄, A₄] at hdiv5
    have hE_ibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
    have h768 : 768000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s = 768000 * E_sp := by
      dsimp only [E_sp]; ring
    rw [h768]
    linarith only [hdiv5, hE_ibp_nn]
  -- Step 3 (2-Phase `2 × 2` Determinant Elimination of `I_s`, isolating `I_c`):
  have hdet_raw := odd_prop_phase_det hRs
  have hA40_ge1 : 1 ≤ A₄0 := by
    have h1 : (35 / 100 : ℝ) * R_s - 1 < (A₄0 : ℝ) := by
      dsimp only [A₄0]; have := Nat.lt_floor_add_one ((35 / 100 : ℝ) * R_s); linarith only [this]
    have h2 : (1 : ℝ) ≤ (A₄0 : ℝ) := by linarith only [h1, hRs]
    exact_mod_cast h2
  have hB4_ge1 : 1 ≤ B₄ := by
    have h1 : (40 / 100 : ℝ) * R_s - 1 < (B₄ : ℝ) := by
      dsimp only [B₄]; have := Nat.lt_floor_add_one ((40 / 100 : ℝ) * R_s); linarith only [this]
    have h2 : (1 : ℝ) ≤ (B₄ : ℝ) := by linarith only [h1, hRs]
    exact_mod_cast h2
  have hph0_eq : wgPropFreq L ks (A₄0 + (0 : Fin 2).1 - 1) (B₄ - 1) * L =
      Real.pi * Real.sqrt (R_s ^ 2 - (A₄0 : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) := by
    change wgPropFreq L ks (A₄0 - 1) (B₄ - 1) * L = _
    rw [wgPropFreq_eq_scaled (k := ks) hL hA40_ge1 hB4_ge1]
    change (Real.pi / L) * Real.sqrt (R_s ^ 2 - (A₄0 : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) * L = _
    rw [mul_right_comm, div_mul_cancel₀ _ hL.ne']
  have hph1_eq : wgPropFreq L ks (A₄0 + (1 : Fin 2).1 - 1) (B₄ - 1) * L =
      Real.pi * Real.sqrt (R_s ^ 2 - ((A₄0 + 1 : ℕ) : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) := by
    have hA41 : 1 ≤ A₄0 + 1 := by omega
    change wgPropFreq L ks (A₄0 + 1 - 1) (B₄ - 1) * L = _
    rw [wgPropFreq_eq_scaled (k := ks) hL hA41 hB4_ge1]
    change (Real.pi / L) * Real.sqrt (R_s ^ 2 - ((A₄0 + 1 : ℕ) : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) * L = _
    rw [mul_right_comm, div_mul_cancel₀ _ hL.ne']
  have hdet : (1 / 2 : ℝ) ≤
      |Real.sin (wgPropFreq L ks (A₄0 + (1 : Fin 2).1 - 1) (B₄ - 1) * L -
        wgPropFreq L ks (A₄0 + (0 : Fin 2).1 - 1) (B₄ - 1) * L)| := by
    rw [hph1_eq, hph0_eq]
    have hneg : Real.pi * Real.sqrt (R_s ^ 2 - ((A₄0 + 1 : ℕ) : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) -
        Real.pi * Real.sqrt (R_s ^ 2 - (A₄0 : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) =
        -(Real.pi * (Real.sqrt (R_s ^ 2 - (A₄0 : ℝ) ^ 2 - (B₄ : ℝ) ^ 2) -
          Real.sqrt (R_s ^ 2 - ((A₄0 + 1 : ℕ) : ℝ) ^ 2 - (B₄ : ℝ) ^ 2))) := by ring
    rw [hneg, Real.sin_neg, abs_neg]
    exact hdet_raw
  have hE_tot_nn : 0 ≤ 1280 * E_ext + 100000 * E_ibp +
      768000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s := by
    have h1 : 0 ≤ E_ext := by
      dsimp only [E_ext]
      have hG := navierGreenBoundConst_nonneg hL hg.2.1 hg.2.2.1 hω.le
      positivity
    have h2 : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
    positivity
  have hIc_bd : |I_c| ≤
      4 * (1280 * E_ext + 100000 * E_ibp +
        768000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s) :=
    abs_le_of_phase_cos_pair hE_tot_nn hdet (hphase_bd 0) (hphase_bd 1)
  -- Connect `neuCosCoeff L W ![N₀, P, Q]` to `I_c`:
  have hcoeff_eq : neuCosCoeff L W ![N₀, P, Q] =
      (Real.sqrt (neuWeight N₀ / L) * Real.sqrt (neuWeight P / L) *
        Real.sqrt (neuWeight Q / L)) * I_c := by
    unfold neuCosCoeff
    dsimp only [I_c]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    unfold neuCos3D neuCos1D
    dsimp only [H_PQ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [show (Real.pi * (N₀ : ℝ) / L) * (x 0 + L / 2) =
      Real.pi * (N₀ : ℝ) * (x 0 + L / 2) / L by ring]
    ring
  rw [hcoeff_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hwN : Real.sqrt (neuWeight N₀ / L) ≤ Real.sqrt (2 / L) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two N₀) hL.le)
  have hwP : Real.sqrt (neuWeight P / L) ≤ Real.sqrt (2 / L) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two P) hL.le)
  have hwQ : Real.sqrt (neuWeight Q / L) ≤ Real.sqrt (2 / L) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two Q) hL.le)
  have hw3 : Real.sqrt (neuWeight N₀ / L) * Real.sqrt (neuWeight P / L) *
      Real.sqrt (neuWeight Q / L) ≤ Real.sqrt (2 / L) ^ 3 := by
    calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul hwN hwP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            hwQ (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt (2 / L) ^ 3 := by ring
  calc _ ≤ Real.sqrt (2 / L) ^ 3 *
        (4 * (1280 * E_ext + 100000 * E_ibp +
          768000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s)) :=
        mul_le_mul hw3 hIc_bd (abs_nonneg _) (by positivity)
    _ = Real.sqrt (2 / L) ^ 3 *
        (5120 * E_ext + 400000 * E_ibp +
          3072000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s) := by ring

/-! ### Section 4: Headline Theorem 1 — Disjoint Opposite-Face (`F_+ × F_-`) Propagating Stability
-/

/-- **Headline Theorem 1
(`disjointFace_nonlinear_navier_lame_propagating_increasing_stability_3D`):**
Unweighted `H⁻¹(Q_L)` propagating increasing stability (`C₁ (1 + ω)⁵ δ^{2/5} + C₂ / ω^{1/5}`)
for the cubic nonlinearity `q₁ - p₁` of the 3D isotropic Navier–Lamé system from disjoint
opposite-face (`F_+ × F_-`) weak-`H¹` Navier-slip Cauchy data (`g` supported on `F_+`, `w`
supported on `F_-`, both exact `C²` linear Navier–Lamé PDE solutions). -/
theorem disjointFace_nonlinear_navier_lame_propagating_increasing_stability_3D
    {L lam mu M_q M_dq : ℝ} (hL : 0 < L) (hmu : 0 < mu) (hl2m : 0 < lam + 2 * mu)
    (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (ω δ : ℝ) (hg : IsNavierLameSpectralGap L lam mu ω)
        (_hω_lo : Real.sqrt mu * Real.pi / L ≤ ω)
        (_hδ_pos : 0 < δ) (_hδ_le1 : δ ≤ 1)
        (q p : ℕ → R3 → ℝ)
        (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q j))
        (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q j x| ≤ M_q)
        (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p j))
        (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p j x| ≤ M_q)
        (_hqp_cd1 : ContDiff ℝ 1 (fun x => q 1 x - p 1 x))
        (_hdqp_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
          |dirDerivR b3 j (fun y => q 1 y - p 1 y) x| ≤ M_dq)
        (_hdata : ∀ (g : R3 → R3) (hg2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => g x d))
          (hg_c : Continuous g)
          (_hg_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω g x = 0)
          (_hg_top : NavierDataOffTopFace L lam mu g)
          (hsmall : ‖restrictBox3Vec L g hg_c‖ ≤ navierPolyRadius L lam mu M_q N ω)
          (w' : R3 → R3) (hw'2 : ∀ d : Fin 3, ContDiff ℝ 2 (fun x => w' x d))
          (_hw'_sol : ∀ x ∈ boxSetND b3 L, navierLameOp lam mu ω w' x = 0)
          (_hw'_bot : NavierDataOffBotFace L lam mu w'),
          |weakNavierCauchyMap hL hg hMq hq_c hq_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num)) -
            weakNavierCauchyMap hL hg hMq hp_c hp_b g (fun d => (hg2 d).of_le (by norm_num))
              hg_c hsmall w' (fun d => (hw'2 d).of_le (by norm_num))| ≤
            δ * ‖embH1Vec L hL w' (fun d => (hw'2 d).of_le (by norm_num))‖)
        {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
        |∫ x in boxSetND b3 L, (q 1 x - p 1 x) * φ x| ≤
          (C₁ * (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) + C₂ / ω ^ ((1 : ℝ) / 5)) *
            ‖embH1 L hL φ hφ‖ := by
  obtain ⟨c_R, hcR_pos, hcR⟩ := exists_navierPolyRadius_poly_lower hL hmu hl2m hMq N
  obtain ⟨C_G, hCG_pos, hCG⟩ := exists_navierGreenBoundConst_poly hL hmu hl2m
  let s_mu : ℝ := Real.sqrt mu
  have hsmu_pos : 0 < s_mu := Real.sqrt_pos.mpr hmu
  obtain ⟨c_eps, hceps_pos, hceps_eq⟩ : ∃ x : ℝ, 0 < x ∧ x = c_R / 3 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_ks, hCks_pos, hCks_eq⟩ : ∃ x : ℝ, 0 < x ∧ x = 1 + 3 / s_mu :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_rem0, hCrem0_pos, hCrem0_eq⟩ : ∃ x : ℝ, 0 < x ∧
      x = L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 * (C_G + 1)) *
        (3 : ℝ) ^ 5 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_ext0, hCext0_pos, hCext0_eq⟩ : ∃ x : ℝ, 0 < x ∧
      x = Real.sqrt (L ^ 3) * C_ks / c_eps ^ 3 + C_rem0 * c_eps ^ 2 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_Rs_scale, hCRs_pos, hCRs_eq⟩ : ∃ x : ℝ, 0 < x ∧
      x = 1 + L / (s_mu * Real.pi) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C₁, hC1_pos, hC1_eq⟩ : ∃ x : ℝ, 0 < x ∧
      x = Real.sqrt (2 / L) ^ 3 * 5120 * C_ext0 * C_Rs_scale + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_ibp, hKibp_nn, hKibp_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = Real.sqrt (2 / L) ^ 3 *
        (400000 * (L ^ 3 * (4 * M_q + L * M_dq) / Real.pi) + 3072000 * Real.pi * L ^ 3 * M_q) +
        (2 * L / Real.pi) * (2 * M_q) * Real.sqrt (L ^ 3) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C₂, hC2_pos, hC2_eq⟩ : ∃ x : ℝ, 0 < x ∧
      x = K_ibp * (s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) +
        (2 * M_q * Real.sqrt (L ^ 3)) * (200000 * s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) + 1 :=
    ⟨_, by positivity, rfl⟩
  refine ⟨C₁, C₂, hC1_pos, hC2_pos, ?_⟩
  intro ω δ hg hω_lo hδ_pos hδ_le1 q p hq_c hq_b hp_c hp_b hqp_cd1 hdqp_b hdata φ hφ hφ_bdry
  have hω_pos : 0 < ω := hg.1
  set W : R3 → ℝ := fun x => q 1 x - p 1 x
  have hm1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_q := fun x hx => by
    dsimp only [W]; have := abs_sub (q 1 x) (p 1 x); linarith [hq_b 1 hm1 x hx, hp_b 1 hm1 x hx]
  let ks : ℝ := ω / s_mu
  let R_s : ℝ := ks * L / Real.pi
  have hRs_ge1 : (1 : ℝ) ≤ R_s := by
    have h1 : s_mu * Real.pi ≤ ω * L := (div_le_iff₀ hL).mp hω_lo
    have h2 : Real.pi ≤ ks * L := by
      dsimp only [ks]
      rw [div_mul_eq_mul_div, le_div_iff₀ hsmu_pos]
      linarith only [h1]
    dsimp only [R_s]
    exact (one_le_div Real.pi_pos).mpr h2
  have hRs_pos : 0 < R_s := by linarith only [hRs_ge1]
  by_cases hRs_big : (200000 : ℝ) ≤ R_s
  · -- High-frequency propagating regime `R_s ≥ 200000`:
    set M_cut : ℕ := Nat.floor (R_s ^ ((1 : ℝ) / 5))
    have hRs15_ge : (11 : ℝ) ≤ R_s ^ ((1 : ℝ) / 5) := by
      have hpow : (11 : ℝ) ^ 5 ≤ (R_s ^ ((1 : ℝ) / 5)) ^ 5 := by
        rw [← Real.rpow_natCast (R_s ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul hRs_pos.le]
        norm_num; linarith only [hRs_big]
      exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
    have hMcut_le : (M_cut : ℝ) ≤ R_s ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    have hMcut_gt : R_s ^ ((1 : ℝ) / 5) - 1 < (M_cut : ℝ) := by
      dsimp only [M_cut]; have := Nat.lt_floor_add_one (R_s ^ ((1 : ℝ) / 5)); linarith only [this]
    have hMcut_half : (1 / 2 : ℝ) * R_s ^ ((1 : ℝ) / 5) ≤ (M_cut : ℝ) := by
      linarith only [hMcut_gt, hRs15_ge]
    have hMcut_ge1 : 1 ≤ M_cut := by
      have : (1 : ℝ) ≤ (M_cut : ℝ) := by linarith only [hMcut_gt, hRs15_ge]
      exact_mod_cast this
    have hMcut_pos : (0 : ℝ) < (M_cut : ℝ) := by exact_mod_cast (by omega : 0 < M_cut)
    have hM32_le : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ R_s ^ ((3 : ℝ) / 10) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M_cut : ℝ) 3, ← Real.rpow_mul hMcut_pos.le]
      calc (M_cut : ℝ) ^ ((3 : ℝ) * (1 / 2))
          ≤ (R_s ^ ((1 : ℝ) / 5)) ^ ((3 : ℝ) * (1 / 2)) :=
            Real.rpow_le_rpow hMcut_pos.le hMcut_le (by norm_num)
        _ = R_s ^ ((3 : ℝ) / 10) := by rw [← Real.rpow_mul hRs_pos.le]; congr 1; norm_num
    -- Optimal perturbation scale `ε = (c_eps / (1 + ω)) * δ ^ (1 / 5)`:
    obtain ⟨ε, hε_pos, hε_eq⟩ : ∃ x : ℝ, 0 < x ∧ x = (c_eps / (1 + ω)) * δ ^ ((1 : ℝ) / 5) :=
      ⟨_, by positivity, rfl⟩
    have hδ15_le1 : δ ^ ((1 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le1 (by norm_num)
    have hε_rad : 3 * ε ≤ navierPolyRadius L lam mu M_q N ω := by
      have h1 : 3 * ε ≤ c_R / (1 + ω) := by
        rw [hε_eq, hceps_eq]
        calc 3 * (c_R / 3 / (1 + ω) * δ ^ ((1 : ℝ) / 5))
            ≤ 3 * (c_R / 3 / (1 + ω) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hδ15_le1 (by positivity)) (by norm_num)
          _ = c_R / (1 + ω) := by ring
      exact h1.trans (hcR ω hω_pos.le)
    let E_ext : ℝ := (δ * (Real.sqrt (L ^ 3) * (1 + 3 * ks))) / ε ^ 3 +
      L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
        (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ 5 * ε ^ 2
    let E_ibp : ℝ := L ^ 3 * (4 * M_q + L * M_dq) / (Real.pi * Real.sqrt R_s)
    let E_low : ℝ := Real.sqrt (2 / L) ^ 3 *
      (5120 * E_ext + 400000 * E_ibp + 3072000 * Real.pi * L ^ 3 * M_q / Real.sqrt R_s)
    have hEext_nn : 0 ≤ E_ext := by
      dsimp only [E_ext, ks]
      have hG := navierGreenBoundConst_nonneg hL hmu hl2m hω_pos.le
      positivity
    have hElow_nn : 0 ≤ E_low := by
      dsimp only [E_low, E_ibp]
      positivity
    have hlow_all : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M_cut) → |neuCosCoeff L W n| ≤ E_low := by
      intro n hn
      have hn_eq : n = ![n 0, n 1, n 2] := by ext j; fin_cases j <;> rfl
      rw [hn_eq]
      have hle_j : ∀ j : Fin 3, (n j : ℝ) ≤ R_s ^ ((1 : ℝ) / 5) := fun j =>
        (Nat.cast_le.mpr (le_of_lt (hn j))).trans hMcut_le
      exact navier_disjoint_prop_neuCosCoeff_bound hL hg hMq hMdq hδ_pos.le hε_pos hε_rad hN1
        hRs_big hq_c hq_b hp_c hp_b hqp_cd1 hdqp_b hdata (hle_j 0) (hle_j 1) (hle_j 2)
    have hdual := abs_boxIntegral_le_of_neuCosCoeff_bound hL (by positivity : 0 ≤ 2 * M_q)
      hElow_nn hqp_cd1.continuous hW_b M_cut hMcut_ge1 hlow_all hφ hφ_bdry
    refine hdual.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    -- Bound `E_ext ≤ C_ext0 * (1 + ω) ^ 4 * δ ^ (2 / 5)`:
    have hEext_le : E_ext ≤ C_ext0 * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5) := by
      have h1ω : 1 ≤ 1 + ω := by linarith only [hω_pos]
      have h1ω_pos : 0 < 1 + ω := by linarith only [hω_pos]
      have hks_le : 1 + 3 * ks ≤ C_ks * (1 + ω) := by
        dsimp only [ks]
        rw [hCks_eq]
        have h3 : 3 * (ω / s_mu) = (3 / s_mu) * ω := by ring
        have h3_nn : 0 ≤ 3 / s_mu := by positivity
        nlinarith only [h3, h3_nn, hω_pos]
      have hδ_div : δ / (δ ^ ((1 : ℝ) / 5)) ^ 3 = δ ^ ((2 : ℝ) / 5) := by
        have h35 : (δ ^ ((1 : ℝ) / 5)) ^ 3 = δ ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
          congr 1; norm_num
        rw [h35]
        nth_rw 1 [← Real.rpow_one δ]
        rw [← Real.rpow_sub hδ_pos]
        congr 1; norm_num
      have hδ_sq : (δ ^ ((1 : ℝ) / 5)) ^ 2 = δ ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_natCast (δ ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul hδ_pos.le]
        congr 1; norm_num
      have hterm1 : (δ * (Real.sqrt (L ^ 3) * (1 + 3 * ks))) / ε ^ 3 ≤
          (Real.sqrt (L ^ 3) * C_ks / c_eps ^ 3) * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5) := by
        have hnum : δ * (Real.sqrt (L ^ 3) * (1 + 3 * ks)) ≤
            δ * (Real.sqrt (L ^ 3) * (C_ks * (1 + ω))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hks_le (Real.sqrt_nonneg _)) hδ_pos.le
        have hrat : (δ * (Real.sqrt (L ^ 3) * (C_ks * (1 + ω)))) / ε ^ 3 =
            (Real.sqrt (L ^ 3) * C_ks / c_eps ^ 3) * (1 + ω) ^ 4 *
              (δ / (δ ^ ((1 : ℝ) / 5)) ^ 3) := by
          rw [hε_eq]
          have hd15_ne : (δ ^ ((1 : ℝ) / 5)) ≠ 0 :=
            (Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / 5)).ne'
          field_simp [hceps_pos.ne', h1ω_pos.ne', hd15_ne]
        calc (δ * (Real.sqrt (L ^ 3) * (1 + 3 * ks))) / ε ^ 3
            ≤ (δ * (Real.sqrt (L ^ 3) * (C_ks * (1 + ω)))) / ε ^ 3 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (Real.sqrt (L ^ 3) * C_ks / c_eps ^ 3) * (1 + ω) ^ 4 *
                (δ / (δ ^ ((1 : ℝ) / 5)) ^ 3) := hrat
          _ = (Real.sqrt (L ^ 3) * C_ks / c_eps ^ 3) * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5) := by
              rw [hδ_div]
      have hG1 : navierGreenBoundConst L lam mu ω + 1 ≤ (C_G + 1) * (1 + ω) ^ 2 := by
        have hG := hCG ω hω_pos.le
        have h1sq : (1 : ℝ) ≤ (1 + ω) ^ 2 := by nlinarith only [hω_pos]
        nlinarith only [hG, h1sq]
      have hterm2 : L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
            (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ 5 * ε ^ 2 ≤
          (C_rem0 * c_eps ^ 2) * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5) := by
        have hstep1 : L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ 5 * ε ^ 2 ≤
            L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              ((C_G + 1) * (1 + ω) ^ 2)) * (3 : ℝ) ^ 5 * ε ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hG1 (by positivity))
                (by positivity))
              (by positivity))
            (by positivity)
        have hstep2 : L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              ((C_G + 1) * (1 + ω) ^ 2)) * (3 : ℝ) ^ 5 * ε ^ 2 =
            (C_rem0 * c_eps ^ 2) * (δ ^ ((1 : ℝ) / 5)) ^ 2 := by
          rw [hCrem0_eq, hε_eq]
          field_simp [h1ω_pos.ne']
        have h14 : (1 : ℝ) ≤ (1 + ω) ^ 4 := one_le_pow₀ h1ω
        calc L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
              (navierGreenBoundConst L lam mu ω + 1)) * (3 : ℝ) ^ 5 * ε ^ 2
            ≤ L ^ 3 * (4 ^ 4 * ((N : ℝ) * (2 * (N : ℝ) + 1) * M_q + 1) ^ 2 *
                ((C_G + 1) * (1 + ω) ^ 2)) * (3 : ℝ) ^ 5 * ε ^ 2 := hstep1
          _ = (C_rem0 * c_eps ^ 2) * (δ ^ ((1 : ℝ) / 5)) ^ 2 := hstep2
          _ = (C_rem0 * c_eps ^ 2) * 1 * δ ^ ((2 : ℝ) / 5) := by rw [hδ_sq]; ring
          _ ≤ (C_rem0 * c_eps ^ 2) * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h14 (by positivity)) (by positivity)
      dsimp only [E_ext]
      rw [hCext0_eq]
      linarith only [hterm1, hterm2]
    -- Bound `R_s ^ (3 / 10) ≤ R_s ≤ C_Rs_scale * (1 + ω)`:
    have hRs310_le : R_s ^ ((3 : ℝ) / 10) ≤ C_Rs_scale * (1 + ω) := by
      have h1 : R_s ^ ((3 : ℝ) / 10) ≤ R_s ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hRs_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      have h2 : R_s ≤ C_Rs_scale * (1 + ω) := by
        dsimp only [R_s, ks]
        rw [hCRs_eq]
        have heq : ω / s_mu * L / Real.pi = (L / (s_mu * Real.pi)) * ω := by
          rw [div_mul_eq_mul_div, div_div]; ring
        rw [heq]
        have hc_nn : 0 ≤ L / (s_mu * Real.pi) := by positivity
        nlinarith only [hc_nn, hω_pos]
      exact h1.trans h2
    -- Bound `(1 / √R_s) * R_s ^ (3 / 10) = 1 / R_s ^ (1 / 5)`:
    have hRs_decay : (1 / Real.sqrt R_s) * R_s ^ ((3 : ℝ) / 10) = 1 / R_s ^ ((1 : ℝ) / 5) := by
      have h1 : R_s ^ ((3 : ℝ) / 10) * R_s ^ ((1 : ℝ) / 5) = Real.sqrt R_s := by
        rw [← Real.rpow_add hRs_pos, show (3 : ℝ) / 10 + (1 : ℝ) / 5 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
      have h2 : Real.sqrt R_s ≠ 0 := (Real.sqrt_pos.mpr hRs_pos).ne'
      have h3 : R_s ^ ((1 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hRs_pos _).ne'
      rw [eq_div_iff h3, one_div_mul_eq_div, div_mul_eq_mul_div, h1, div_self h2]
    have hRs_to_ω : 1 / R_s ^ ((1 : ℝ) / 5) =
        (s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) / ω ^ ((1 : ℝ) / 5) := by
      have hRs_eq : R_s = ω / (s_mu * Real.pi / L) := by
        dsimp only [R_s, ks]
        rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
      rw [hRs_eq, Real.div_rpow hω_pos.le (by positivity), one_div_div]
    have htail_le : (L / (Real.pi * (M_cut : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3) ≤
        ((2 * L / Real.pi) * (2 * M_q) * Real.sqrt (L ^ 3)) * (1 / R_s ^ ((1 : ℝ) / 5)) := by
      have hdiv : L / (Real.pi * (M_cut : ℝ)) ≤
          L / (Real.pi * ((1 / 2 : ℝ) * R_s ^ ((1 : ℝ) / 5))) :=
        div_le_div_of_nonneg_left hL.le (by positivity)
          (mul_le_mul_of_nonneg_left hMcut_half Real.pi_pos.le)
      calc (L / (Real.pi * (M_cut : ℝ))) * (2 * M_q) * Real.sqrt (L ^ 3)
          ≤ (L / (Real.pi * ((1 / 2 : ℝ) * R_s ^ ((1 : ℝ) / 5)))) * (2 * M_q) *
              Real.sqrt (L ^ 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiv (by positivity)) (Real.sqrt_nonneg _)
        _ = ((2 * L / Real.pi) * (2 * M_q) * Real.sqrt (L ^ 3)) * (1 / R_s ^ ((1 : ℝ) / 5)) := by
            have hrp_ne : R_s ^ ((1 : ℝ) / 5) ≠ 0 :=
              (Real.rpow_pos_of_pos hRs_pos ((1 : ℝ) / 5)).ne'
            field_simp [Real.pi_pos.ne', hrp_ne]
    obtain ⟨K_ibp0, hKibp0_nn, hKibp0_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
        x = Real.sqrt (2 / L) ^ 3 *
          (400000 * (L ^ 3 * (4 * M_q + L * M_dq) / Real.pi) +
            3072000 * Real.pi * L ^ 3 * M_q) :=
      ⟨_, by positivity, rfl⟩
    have hKibp_split : K_ibp = K_ibp0 + (2 * L / Real.pi) * (2 * M_q) * Real.sqrt (L ^ 3) := by
      rw [hKibp_eq, hKibp0_eq]
    have hlow_prod : E_low * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
        (Real.sqrt (2 / L) ^ 3 * 5120 * C_ext0 * C_Rs_scale) *
          (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) +
        K_ibp0 * (1 / R_s ^ ((1 : ℝ) / 5)) := by
      have hsplit : E_low * R_s ^ ((3 : ℝ) / 10) =
          (Real.sqrt (2 / L) ^ 3 * 5120) * E_ext * R_s ^ ((3 : ℝ) / 10) +
          K_ibp0 * ((1 / Real.sqrt R_s) * R_s ^ ((3 : ℝ) / 10)) := by
        dsimp only [E_low, E_ibp]
        rw [hKibp0_eq]
        have hsqRs_ne : Real.sqrt R_s ≠ 0 := (Real.sqrt_pos.mpr hRs_pos).ne'
        field_simp [Real.pi_pos.ne', hsqRs_ne]
        ring
      have hprod1 : (Real.sqrt (2 / L) ^ 3 * 5120) * E_ext * R_s ^ ((3 : ℝ) / 10) ≤
          (Real.sqrt (2 / L) ^ 3 * 5120) * (C_ext0 * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5)) *
            (C_Rs_scale * (1 + ω)) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hEext_le (by positivity))
          hRs310_le (by positivity) (by positivity)
      calc E_low * Real.sqrt ((M_cut : ℝ) ^ 3)
          ≤ E_low * R_s ^ ((3 : ℝ) / 10) := mul_le_mul_of_nonneg_left hM32_le hElow_nn
        _ = (Real.sqrt (2 / L) ^ 3 * 5120) * E_ext * R_s ^ ((3 : ℝ) / 10) +
            K_ibp0 * ((1 / Real.sqrt R_s) * R_s ^ ((3 : ℝ) / 10)) := hsplit
        _ ≤ (Real.sqrt (2 / L) ^ 3 * 5120) * (C_ext0 * (1 + ω) ^ 4 * δ ^ ((2 : ℝ) / 5)) *
              (C_Rs_scale * (1 + ω)) +
            K_ibp0 * (1 / R_s ^ ((1 : ℝ) / 5)) := by
            rw [hRs_decay]
            exact add_le_add hprod1 le_rfl
        _ = (Real.sqrt (2 / L) ^ 3 * 5120 * C_ext0 * C_Rs_scale) *
              (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) +
            K_ibp0 * (1 / R_s ^ ((1 : ℝ) / 5)) := by ring
    have hcomb := add_le_add hlow_prod htail_le
    refine hcomb.trans ?_
    have hpart1 : (Real.sqrt (2 / L) ^ 3 * 5120 * C_ext0 * C_Rs_scale) *
        (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) ≤ C₁ * (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) := by
      rw [hC1_eq]
      have hpos_r : 0 ≤ (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) := by positivity
      nlinarith only [hpos_r]
    have hpart2 : K_ibp * (1 / R_s ^ ((1 : ℝ) / 5)) ≤ C₂ / ω ^ ((1 : ℝ) / 5) := by
      rw [hRs_to_ω, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [hC2_eq]
      have h2_nn : 0 ≤ (2 * M_q * Real.sqrt (L ^ 3)) *
          (200000 * s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) := by positivity
      linarith only [h2_nn]
    rw [hKibp_split] at hpart2
    linarith only [hpart1, hpart2]
  · -- Moderate/low-frequency fallback `R_s < 200000`:
    push Not at hRs_big
    have hω_lt : ω ≤ 200000 * s_mu * Real.pi / L := by
      have h1 : ks * L / Real.pi ≤ 200000 := hRs_big.le
      have h2 := (div_le_iff₀ Real.pi_pos).mp h1
      have h3 : ks ≤ 200000 * Real.pi / L := (le_div_iff₀ hL).mpr (by linarith only [h2])
      dsimp only [ks] at h3
      have h4 := (div_le_iff₀ hsmu_pos).mp h3
      calc ω ≤ 200000 * Real.pi / L * s_mu := h4
        _ = 200000 * s_mu * Real.pi / L := by ring
    have htriv := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_q)
      hqp_cd1.continuous hW_b hφ hφ_bdry
    refine htriv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1_le : (1 : ℝ) ≤ (200000 * s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) / ω ^ ((1 : ℝ) / 5) := by
      rw [one_le_div (Real.rpow_pos_of_pos hω_pos _)]
      exact Real.rpow_le_rpow hω_pos.le hω_lt (by norm_num)
    have h2 : 2 * M_q * Real.sqrt (L ^ 3) ≤ C₂ / ω ^ ((1 : ℝ) / 5) := by
      calc 2 * M_q * Real.sqrt (L ^ 3)
          ≤ (2 * M_q * Real.sqrt (L ^ 3)) *
              ((200000 * s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) / ω ^ ((1 : ℝ) / 5)) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = ((2 * M_q * Real.sqrt (L ^ 3)) * (200000 * s_mu * Real.pi / L) ^ ((1 : ℝ) / 5)) /
              ω ^ ((1 : ℝ) / 5) := by ring
        _ ≤ C₂ / ω ^ ((1 : ℝ) / 5) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [hC2_eq]
            have h1_nn : 0 ≤ K_ibp * (s_mu * Real.pi / L) ^ ((1 : ℝ) / 5) := by positivity
            linarith only [h1_nn]
    have hnoise_nn : 0 ≤ C₁ * (1 + ω) ^ 5 * δ ^ ((2 : ℝ) / 5) := by positivity
    linarith only [h2, hnoise_nn]

end DisjointFaceNonlinearNavierLameElasticity3D
end MathlibExt.Analysis.Scattering
