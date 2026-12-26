/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzProp3D

/-!
# Disjoint Single-Face (`F_+ × F_-`) Evanescent, Hybrid Increasing Stability & Uniqueness
for the 3D Polynomial Nonlinear Helmholtz / Kerr Problem

Continuation of `DisjointFaceNonlinearHelmholtzProp3D` (Sections 1–5):

- **Section 6:** Zero-filler `m`-mode evanescent frequency tuning, transverse sign gap,
  axial `sinh` kernel replacement, and unweighted Laplace-Fourier moment bounds for all `m ≥ 2`.
- **Section 7:** 100% unweighted `O((log log(1/δ))^{-1/5})` evanescent stability
  (`disjointFace_nonlinear_helmholtz_evanescent_stability_3D`) and uniform-in-`(k, δ)` hybrid
  increasing stability (`disjointFace_nonlinear_helmholtz_hybrid_increasing_stability_3D` +
  unweighted cubic Kerr corollary `disjointFace_kerr_hybrid_increasing_stability_3D`).
- **Section 8:** Zero-`C¹` exact simultaneous inductive uniqueness for arbitrary continuous
  nonlinearities (`disjointFace_nonlinear_helmholtz_simultaneous_uniqueness_3D`) and a
  non-vacuous disjoint-face 3D cubic Kerr witness
  (`concrete_disjointFace_nonlinear_helmholtz_kerr_witness_3D`).
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology Polynomial
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D

/-! ### Section 6: Zero-Filler `m`-Mode Evanescent Resonance (100% Unweighted for ALL `m ≥ 2`) -/

/-! #### Section 6.1: Axial `sinh` Kernel Replacement (`L¹` Error, Zero `C¹` Needed) -/

private lemma one_sub_one_sub_pow_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) :
    1 - (1 - a) ^ m ≤ (m : ℝ) * a := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1a0 : 0 ≤ 1 - a := by linarith
    have h1a1 : 1 - a ≤ 1 := by linarith
    have hpk1 : (1 - a) ^ k ≤ 1 := pow_le_one₀ h1a0 h1a1
    have hstep : 1 - (1 - a) ^ (k + 1) = (1 - (1 - a) ^ k) + (1 - a) ^ k * a := by
      rw [pow_succ]; ring
    have hmul : (1 - a) ^ k * a ≤ a := (mul_le_mul_of_nonneg_right hpk1 ha0).trans_eq (one_mul a)
    push_cast; linarith

private lemma abs_exp_sub_exp_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ |u - v| * Real.exp M := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
      Real.continuous_exp.continuousOn (fun _ _ =>
        Real.differentiableAt_exp.differentiableWithinAt)
    rw [Real.deriv_exp] at hslope
    have hdiff : Real.exp v - Real.exp u = Real.exp c * (v - u) := by
      have hne : v - u ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hslope).symm
    rw [abs_sub_comm, hdiff, abs_mul, abs_of_pos (Real.exp_pos c),
      abs_of_pos (by linarith : 0 < v - u), abs_of_neg (by linarith : u - v < 0)]
    have hcM : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (hc.2.le.trans hv)
    calc Real.exp c * (v - u) ≤ Real.exp M * (v - u) :=
          mul_le_mul_of_nonneg_right hcM (by linarith)
      _ = -(u - v) * Real.exp M := by ring
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hgt
      Real.continuous_exp.continuousOn (fun _ _ =>
        Real.differentiableAt_exp.differentiableWithinAt)
    rw [Real.deriv_exp] at hslope
    have hdiff : Real.exp u - Real.exp v = Real.exp c * (u - v) := by
      have hne : u - v ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hslope).symm
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c), abs_of_pos (by linarith : 0 < u - v)]
    have hcM : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (hc.2.le.trans hu)
    calc Real.exp c * (u - v) ≤ Real.exp M * (u - v) :=
          mul_le_mul_of_nonneg_right hcM (by linarith)
      _ = (u - v) * Real.exp M := mul_comm _ _

/-- **`L¹` Axial Replacement of `2^(m+1) exp(-γs L) sinh(γ₁ (t+L/2))^m sinh(γs (L/2-t))` by
`exp(r (t + L/2))`:** explicit `O(L² |m γ₁ - γs - r| + m / (2 γ₁) + 1 / (2 γs))` bound. -/
lemma integral_abs_evan_sinh_kernel_sub_exp_le {L γ₁ γs r R : ℝ} {m : ℕ}
    (hL : 0 < L) (hγ1 : 0 < γ₁) (hγs : 0 < γs) (_hm : 1 ≤ m)
    (hr : r ≤ R) (hR : 0 ≤ R) :
    ∫ t in (-L / 2)..(L / 2),
      |(2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)) -
        Real.exp (r * (t + L / 2))| ≤
      (L ^ 2 * |(m : ℝ) * γ₁ - γs - r| + (m : ℝ) / (2 * γ₁) + 1 / (2 * γs)) *
        Real.exp ((R + |(m : ℝ) * γ₁ - γs - r|) * L) := by
  set u : ℝ := (m : ℝ) * γ₁ - γs
  set E : ℝ := |u - r|
  set M_exp : ℝ := Real.exp ((R + E) * L)
  have hE_nn : 0 ≤ E := abs_nonneg _
  have hM_pos : 0 < M_exp := Real.exp_pos _
  have hu_le : u ≤ R + E := by
    have h1 : u - r ≤ E := le_abs_self _
    linarith
  have hr_le : r ≤ R + E := by linarith
  have hker_eq : ∀ t : ℝ,
      (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)) =
      Real.exp (u * (t + L / 2)) *
        (1 - Real.exp (-2 * γ₁ * (t + L / 2))) ^ m *
        (1 - Real.exp (-2 * γs * (L / 2 - t))) := fun t => by
    have hsinh_id : ∀ z : ℝ, 2 * Real.sinh z = Real.exp z * (1 - Real.exp (-2 * z)) := fun z => by
      rw [Real.sinh_eq]
      have h1 : Real.exp z * (1 - Real.exp (-2 * z)) =
          Real.exp z - Real.exp z * Real.exp (-2 * z) := by ring
      rw [h1, ← Real.exp_add, show z + -2 * z = -z by ring]; ring
    have hs1 := hsinh_id (γ₁ * (t + L / 2))
    have hs2 := hsinh_id (γs * (L / 2 - t))
    have hpow : (2 : ℝ) ^ (m + 1) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
        Real.sinh (γs * (L / 2 - t)) =
        (2 * Real.sinh (γ₁ * (t + L / 2))) ^ m * (2 * Real.sinh (γs * (L / 2 - t))) := by
      rw [pow_succ, mul_pow]; ring
    have hexp_comb : Real.exp (-γs * L) * Real.exp (γ₁ * (t + L / 2)) ^ m *
        Real.exp (γs * (L / 2 - t)) = Real.exp (u * (t + L / 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [u]; ring
    calc (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t))
        = Real.exp (-γs * L) * ((2 : ℝ) ^ (m + 1) * Real.sinh (γ₁ * (t + L / 2)) ^ m *
            Real.sinh (γs * (L / 2 - t))) := by ring
      _ = Real.exp (-γs * L) * ((Real.exp (γ₁ * (t + L / 2)) *
            (1 - Real.exp (-2 * (γ₁ * (t + L / 2))))) ^ m *
            (Real.exp (γs * (L / 2 - t)) * (1 - Real.exp (-2 * (γs * (L / 2 - t)))))) := by
          rw [hpow, hs1, hs2]
      _ = (Real.exp (-γs * L) * Real.exp (γ₁ * (t + L / 2)) ^ m * Real.exp (γs * (L / 2 - t))) *
            (1 - Real.exp (-2 * γ₁ * (t + L / 2))) ^ m *
            (1 - Real.exp (-2 * γs * (L / 2 - t))) := by
          rw [mul_pow, show -2 * (γ₁ * (t + L / 2)) = -2 * γ₁ * (t + L / 2) by ring,
            show -2 * (γs * (L / 2 - t)) = -2 * γs * (L / 2 - t) by ring]; ring
      _ = _ := by rw [hexp_comb]
  have hpt : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      |(2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)) -
        Real.exp (r * (t + L / 2))| ≤
      M_exp * (L * E + (m : ℝ) * Real.exp (-2 * γ₁ * (t + L / 2)) +
        Real.exp (-2 * γs * (L / 2 - t))) := fun t ht => by
    rw [hker_eq t]
    have hs_nn : 0 ≤ t + L / 2 := by linarith [ht.1]
    have hs_le : t + L / 2 ≤ L := by linarith [ht.2]
    have hms_nn : 0 ≤ L / 2 - t := by linarith [ht.2]
    set a : ℝ := Real.exp (-2 * γ₁ * (t + L / 2))
    set b : ℝ := Real.exp (-2 * γs * (L / 2 - t))
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hγ1, hs_nn])
    have hb0 : 0 ≤ b := (Real.exp_pos _).le
    have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hγs, hms_nn])
    have hsplit : Real.exp (u * (t + L / 2)) * (1 - a) ^ m * (1 - b) -
          Real.exp (r * (t + L / 2)) =
        (Real.exp (u * (t + L / 2)) - Real.exp (r * (t + L / 2))) -
        Real.exp (u * (t + L / 2)) * (1 - (1 - a) ^ m * (1 - b)) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    have huM : u * (t + L / 2) ≤ (R + E) * L := by
      calc u * (t + L / 2) ≤ (R + E) * (t + L / 2) := mul_le_mul_of_nonneg_right hu_le hs_nn
        _ ≤ (R + E) * L := mul_le_mul_of_nonneg_left hs_le (by linarith)
    have hrM : r * (t + L / 2) ≤ (R + E) * L := by
      calc r * (t + L / 2) ≤ (R + E) * (t + L / 2) := mul_le_mul_of_nonneg_right hr_le hs_nn
        _ ≤ (R + E) * L := mul_le_mul_of_nonneg_left hs_le (by linarith)
    have hpiece1 : |Real.exp (u * (t + L / 2)) - Real.exp (r * (t + L / 2))| ≤
        M_exp * (L * E) := by
      refine (abs_exp_sub_exp_le huM hrM).trans ?_
      have harg : |u * (t + L / 2) - r * (t + L / 2)| ≤ L * E := by
        rw [show u * (t + L / 2) - r * (t + L / 2) = (t + L / 2) * (u - r) by ring,
          abs_mul, abs_of_nonneg hs_nn]
        exact mul_le_mul_of_nonneg_right hs_le hE_nn
      calc |u * (t + L / 2) - r * (t + L / 2)| * M_exp ≤ (L * E) * M_exp :=
            mul_le_mul_of_nonneg_right harg hM_pos.le
        _ = M_exp * (L * E) := mul_comm _ _
    have hprod_le1 : (1 - a) ^ m * (1 - b) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ (by linarith) (by linarith)) (by linarith : 1 - b ≤ 1)
        (by linarith) zero_le_one).trans_eq (one_mul 1)
    have hbern : 1 - (1 - a) ^ m * (1 - b) ≤ (m : ℝ) * a + b := by
      have h1 := one_sub_one_sub_pow_le ha0 ha1 m
      have h2 : 1 - (1 - a) ^ m * (1 - b) = (1 - (1 - a) ^ m) + (1 - a) ^ m * b := by ring
      have h3 : (1 - a) ^ m * b ≤ b :=
        (mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) hb0).trans_eq
          (one_mul b)
      linarith
    have hpiece2 : |Real.exp (u * (t + L / 2)) * (1 - (1 - a) ^ m * (1 - b))| ≤
        M_exp * ((m : ℝ) * a + b) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith)]
      exact mul_le_mul (Real.exp_le_exp.mpr huM) hbern (by linarith) hM_pos.le
    linarith
  have hi_lhs : IntervalIntegrable (fun t =>
      |(2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)) -
        Real.exp (r * (t + L / 2))|) volume (-L / 2) (L / 2) := by
    refine Continuous.intervalIntegrable (by fun_prop) _ _
  have hi_e1 : IntervalIntegrable (fun t => Real.exp (-2 * γ₁ * (t + L / 2)))
      volume (-L / 2) (L / 2) :=
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id : Continuous fun t : ℝ => t).add
        continuous_const))).intervalIntegrable _ _
  have hi_e2 : IntervalIntegrable (fun t => Real.exp (-2 * γs * (L / 2 - t)))
      volume (-L / 2) (L / 2) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub
        (continuous_id : Continuous fun t : ℝ => t)))).intervalIntegrable _ _
  have hi_rhs : IntervalIntegrable (fun t => M_exp * (L * E + (m : ℝ) *
      Real.exp (-2 * γ₁ * (t + L / 2)) + Real.exp (-2 * γs * (L / 2 - t))))
      volume (-L / 2) (L / 2) :=
    ((intervalIntegrable_const.add (hi_e1.const_mul _)).add hi_e2).const_mul _
  refine (intervalIntegral.integral_mono_on (by linarith) hi_lhs hi_rhs hpt).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_const.add (hi_e1.const_mul _)) hi_e2,
    intervalIntegral.integral_add intervalIntegrable_const (hi_e1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    show L / 2 - -L / 2 = L by ring]
  have hint1 : ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γ₁ * (t + L / 2)) ≤ 1 / (2 * γ₁) := by
    have hd : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => -Real.exp (-2 * γ₁ * (s + L / 2)) / (2 * γ₁))
          (Real.exp (-2 * γ₁ * (t + L / 2))) t := fun t _ => by
      have ha : HasDerivAt (fun s => -2 * γ₁ * (s + L / 2)) (-2 * γ₁) t := by
        simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (-2 * γ₁)
      have h1 := (ha.exp.neg).div_const (2 * γ₁)
      refine h1.congr_deriv ?_
      field_simp [hγ1.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_e1]
    have h0 : -2 * γ₁ * (-L / 2 + L / 2) = 0 := by ring
    rw [h0, Real.exp_zero, neg_div, neg_div, sub_neg_eq_add]
    have hdiv_pos : 0 < Real.exp (-2 * γ₁ * (L / 2 + L / 2)) / (2 * γ₁) := by positivity
    linarith
  have hint2 : ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γs * (L / 2 - t)) ≤ 1 / (2 * γs) := by
    have hd : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => Real.exp (-2 * γs * (L / 2 - s)) / (2 * γs))
          (Real.exp (-2 * γs * (L / 2 - t))) t := fun t _ => by
      have hsub : HasDerivAt (fun s => L / 2 - s) (-1) t :=
        ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have ha : HasDerivAt (fun s => -2 * γs * (L / 2 - s)) (2 * γs) t :=
        (hsub.const_mul (-2 * γs)).congr_deriv (by ring)
      have h1 := ha.exp.div_const (2 * γs)
      refine h1.congr_deriv ?_
      field_simp [hγs.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_e2]
    have h0 : -2 * γs * (L / 2 - L / 2) = 0 := by ring
    rw [h0, Real.exp_zero]
    have hdiv_pos : 0 < Real.exp (-2 * γs * (L / 2 - -L / 2)) / (2 * γs) := by positivity
    linarith
  have hsum_le : L * (L * E) + (m : ℝ) * (∫ t in (-L / 2)..(L / 2),
        Real.exp (-2 * γ₁ * (t + L / 2))) +
      ∫ t in (-L / 2)..(L / 2), Real.exp (-2 * γs * (L / 2 - t)) ≤
      L ^ 2 * E + (m : ℝ) / (2 * γ₁) + 1 / (2 * γs) := by
    have h1 := mul_le_mul_of_nonneg_left hint1 (Nat.cast_nonneg m)
    linarith [show L * (L * E) = L ^ 2 * E by ring,
      show (m : ℝ) * (1 / (2 * γ₁)) = (m : ℝ) / (2 * γ₁) by ring]
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le hM_pos.le).trans_eq (mul_comm _ _)

/-! #### Section 6.2: Zero-Filler `m`-Mode Evanescent Frequency Tuning & Transverse Sign Gap -/

/-- Dimensionless evanescent curvature coefficient
`evanAlpha m = ((m : ℝ)^2 - (m % 2 : ℝ)) / (4 * m * √2) > 0` for all `m ≥ 2`. -/
noncomputable def evanAlpha (m : ℕ) : ℝ :=
  ((m : ℝ) ^ 2 - ((m % 2 : ℕ) : ℝ)) / (4 * (m : ℝ) * Real.sqrt 2)

lemma evanAlpha_pos {m : ℕ} (hm : 2 ≤ m) : 0 < evanAlpha m := by
  unfold evanAlpha
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmod : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m % 2 ≤ 1)
  have hnum : 0 < (m : ℝ) ^ 2 - ((m % 2 : ℕ) : ℝ) := by nlinarith
  have hden : 0 < 4 * (m : ℝ) * Real.sqrt 2 := by positivity
  exact div_pos hnum hden

lemma evanAlpha_ge {m : ℕ} (hm : 2 ≤ m) : (1 : ℝ) / 8 ≤ evanAlpha m := by
  unfold evanAlpha
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmod : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m % 2 ≤ 1)
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
  nlinarith

/-- Dimensionless frequency shift parameter `c` matching `m γ₁ - γs ≈ 1 + n`. -/
noncomputable def evanRateC (L : ℝ) (m P Q n : ℕ) : ℝ :=
  Real.sqrt (((L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2) / evanAlpha m)

lemma evanRateC_nonneg (L : ℝ) (m P Q n : ℕ) : 0 ≤ evanRateC L m P Q n :=
  Real.sqrt_nonneg _

lemma evanRateC_sq {L : ℝ} (hL : 0 < L) {m P Q n : ℕ} (hm : 2 ≤ m) :
    evanRateC L m P Q n ^ 2 =
      ((L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2) / evanAlpha m := by
  unfold evanRateC
  exact Real.sq_sqrt (div_nonneg (by positivity) (evanAlpha_pos hm).le)

lemma evanRateC_le {L : ℝ} (hL : 0 < L) {m P Q n : ℕ} (hm : 2 ≤ m) :
    evanRateC L m P Q n ≤
      4 * ((L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ))) + 4 := by
  set S : ℝ := (L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ))
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv2 : ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2 ≤ (P : ℝ) + (Q : ℝ) :=
    div_le_self (by positivity) hsq2
  have hnum : (L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2 ≤ S := by
    dsimp only [S]; linarith
  have hα := evanAlpha_ge hm
  have hquot : ((L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2) /
      evanAlpha m ≤ 8 * S := by
    rw [div_le_iff₀ (evanAlpha_pos hm)]; nlinarith [hα, hnum, hS_nn]
  have h8 : 8 * S ≤ (4 * S + 4) ^ 2 := by nlinarith [hS_nn]
  unfold evanRateC
  calc Real.sqrt (((L / Real.pi) * (1 + (n : ℝ)) + ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2) /
          evanAlpha m)
      ≤ Real.sqrt ((4 * S + 4) ^ 2) := Real.sqrt_le_sqrt (hquot.trans h8)
    _ = 4 * S + 4 := Real.sqrt_sq (by linarith)

/-- Step 1 of zero-filler evanescent frequency tuning: basic monotonicity and evanescence bounds
(takes plain `ℕ` arguments `D, K, As, Bs` with zero `Nat.floor` terms in scope!). -/
private lemma evan_zeroFiller_basic_bounds {L k c : ℝ} {m P Q N D K p₁ p₂ As Bs : ℕ}
    (hL : 0 < L) (hk : 0 ≤ k) (hm : 2 ≤ m) (hN16 : 16 ≤ N)
    (_hc_nn : 0 ≤ c) (hc_le : c ≤ Real.sqrt (N : ℝ) / 4)
    (hPQ_le : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N : ℝ) / 4)
    (hp1_eq : p₁ = (m + 1) / 2) (hp2_eq : p₂ = m / 2)
    (hD_le_r : (D : ℝ) ≤ c * Real.sqrt (N : ℝ))
    (hK_eq : K = N - D)
    (hAs_eq : As = p₁ * N + p₂ * K + P) (hBs_eq : Bs = p₂ * N + p₁ * K + Q) :
    1 ≤ K ∧ K ≤ N ∧ 3 * N ≤ 4 * K ∧ 1 ≤ As ∧ 1 ≤ Bs ∧
    k ^ 2 ≤ wgTransFreq L (N - 1) (K - 1) ^ 2 ∧
    k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 ∧
    (N : ℝ) * (Real.pi / L) ≤ wgEvanFreq L k (N - 1) (K - 1) ∧
    (m : ℝ) * (N : ℝ) * (Real.pi / L) ≤ wgEvanFreq L k (As - 1) (Bs - 1) ∧
    wgEvanFreq L k (N - 1) (K - 1) ≤ wgEvanFreq L k (As - 1) (Bs - 1) ∧
    wgEvanFreq L k (N - 1) (K - 1) ≤ 2 * (N : ℝ) * (Real.pi / L) ∧
    wgEvanFreq L k (As - 1) (Bs - 1) ≤ 2 * (m : ℝ) * (N : ℝ) * (Real.pi / L) ∧
    wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (m : ℝ) * (N : ℝ) * (Real.pi / L) := by
  set R_k : ℝ := k * L / Real.pi
  have hRk_nn : 0 ≤ R_k := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqN2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hD_le_N4 : (D : ℝ) ≤ (N : ℝ) / 4 := by nlinarith only [hD_le_r, hc_le, hsqN2, hsqN_pos]
  have h4D_le_N : 4 * D ≤ N := by exact_mod_cast (by linarith : (4 * D : ℝ) ≤ (N : ℝ))
  have hD_le_N : D ≤ N := by omega
  have hK1 : 1 ≤ K := by omega
  have hKN : K ≤ N := by omega
  have h3N : 3 * N ≤ 4 * K := by omega
  have hp1_ge1 : 1 ≤ p₁ := by omega
  have hp2_ge1 : 1 ≤ p₂ := by omega
  have hA1 : 1 ≤ As := by
    have h1 : 1 ≤ p₁ * N := Nat.mul_pos hp1_ge1 (by omega)
    omega
  have hB1 : 1 ≤ Bs := by
    have h1 : 1 ≤ p₂ * N := Nat.mul_pos hp2_ge1 (by omega)
    omega
  have hK_c : (K : ℝ) = (N : ℝ) - (D : ℝ) := by rw [hK_eq, Nat.cast_sub hD_le_N]
  have hK_lo : (3 / 4 : ℝ) * (N : ℝ) ≤ (K : ℝ) := by linarith only [hK_c, hD_le_N4]
  have hK_hi : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sum : p₁ + p₂ = m := by omega
  have hm_r : (p₁ : ℝ) + (p₂ : ℝ) = (m : ℝ) := by exact_mod_cast hm_sum
  have hA_c : (As : ℝ) = (p₁ : ℝ) * (N : ℝ) + (p₂ : ℝ) * (K : ℝ) + (P : ℝ) := by
    rw [hAs_eq]; push_cast; ring
  have hB_c : (Bs : ℝ) = (p₂ : ℝ) * (N : ℝ) + (p₁ : ℝ) * (K : ℝ) + (Q : ℝ) := by
    rw [hBs_eq]; push_cast; ring
  have hp1_nn : (0 : ℝ) ≤ (p₁ : ℝ) := Nat.cast_nonneg p₁
  have hp2_nn : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg p₂
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hA_lo : (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) ≤ (As : ℝ) := by
    have h1 : (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₁ : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hp1_nn
    have h2 : (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₂ : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hK_lo hp2_nn
    have h3 : (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) + (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) =
        (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by rw [← add_mul, hm_r]; ring
    linarith only [hA_c, h1, h2, h3, hP_nn]
  have hB_lo : (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) ≤ (Bs : ℝ) := by
    have h1 : (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₂ : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hp2_nn
    have h2 : (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₁ : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hK_lo hp1_nn
    have h3 : (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) + (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) =
        (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by rw [← add_mul, add_comm, hm_r]; ring
    linarith only [hB_c, h1, h2, h3, hQ_nn]
  have hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 16 := by
    nlinarith only [hPQ_le, hsqN_ge4, hsqN2]
  have hRk_N : R_k ≤ (N : ℝ) / 16 := by nlinarith only [hRk_le, hsqN_ge4, hsqN2]
  have hA_hi : (As : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by
    have h1 : (p₂ : ℝ) * (K : ℝ) ≤ (p₂ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hK_hi hp2_nn
    have h2 : (p₁ : ℝ) * (N : ℝ) + (p₂ : ℝ) * (N : ℝ) = (m : ℝ) * (N : ℝ) := by
      rw [← add_mul, hm_r]
    nlinarith only [hA_c, h1, h2, hPQ_N, hQ_nn, hm_ge2, hN_pos]
  have hB_hi : (Bs : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by
    have h1 : (p₁ : ℝ) * (K : ℝ) ≤ (p₁ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hK_hi hp1_nn
    have h2 : (p₂ : ℝ) * (N : ℝ) + (p₁ : ℝ) * (N : ℝ) = (m : ℝ) * (N : ℝ) := by
      rw [← add_mul, add_comm, hm_r]
    nlinarith only [hB_c, h1, h2, hPQ_N, hP_nn, hm_ge2, hN_pos]
  have hγ_scale : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      wgEvanFreq L k (a - 1) (b - 1) =
        (Real.pi / L) * Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - R_k ^ 2) := fun a b ha hb => by
    unfold wgEvanFreq; rw [wgTransFreq_sq]
    have ha' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (by omega : a - 1 + 1 = a)
    have hb' : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (by omega : b - 1 + 1 = b)
    rw [ha', hb']
    have hrad : (Real.pi * (a : ℝ) / L) ^ 2 + (Real.pi * (b : ℝ) / L) ^ 2 - k ^ 2 =
        (Real.pi / L) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - R_k ^ 2) := by
      dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hγ1_eq := hγ_scale N K (by omega) hK1
  have hγs_eq := hγ_scale As Bs hA1 hB1
  have hA2_ge : (9 / 16 : ℝ) * ((m : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ (As : ℝ) ^ 2 := by
    have : ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA_lo 2
    linarith [show ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
      (9 / 16 : ℝ) * ((m : ℝ) ^ 2 * (N : ℝ) ^ 2) by ring]
  have hB2_ge : (9 / 16 : ℝ) * ((m : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ (Bs : ℝ) ^ 2 := by
    have : ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 ≤ (Bs : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB_lo 2
    linarith [show ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
      (9 / 16 : ℝ) * ((m : ℝ) ^ 2 * (N : ℝ) ^ 2) by ring]
  have hRk2_le : R_k ^ 2 ≤ (1 / 256 : ℝ) * (N : ℝ) ^ 2 := by
    have : R_k ^ 2 ≤ ((N : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hRk_nn hRk_N 2
    linarith [show ((N : ℝ) / 16) ^ 2 = (1 / 256 : ℝ) * (N : ℝ) ^ 2 by ring]
  have hK2_ge : (9 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
    have : ((3 / 4 : ℝ) * (N : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hK_lo 2
    linarith [show ((3 / 4 : ℝ) * (N : ℝ)) ^ 2 = (9 / 16 : ℝ) * (N : ℝ) ^ 2 by ring]
  have hN2_pos : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hm2_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge2]
  have hm2N2_ge : (4 : ℝ) * (N : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hm2_ge4 hN2_pos.le
  have hrad1_lo : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 := by
    linarith only [hK2_ge, hRk2_le, hN2_pos]
  have hradS_lo : ((m : ℝ) * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2 := by
    have : ((m : ℝ) * (N : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := mul_pow _ _ _
    linarith only [hA2_ge, hB2_ge, hRk2_le, hm2N2_ge, hN2_pos, this]
  have hg1_lo : (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2) :=
    (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt hrad1_lo)
  have hg1_hi : Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2) ≤ 2 * (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (N : ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith only [hK_hi, hK_nn, hN_pos, sq_nonneg R_k])
  have hgs_lo : (m : ℝ) * (N : ℝ) ≤ Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2) :=
    (Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) * (N : ℝ))).symm.trans_le
      (Real.sqrt_le_sqrt hradS_lo)
  have hgs_hi : Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2) ≤ 2 * (m : ℝ) * (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (m : ℝ) * (N : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    have hA2_hi : (As : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 := by
      have : (As : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hA_hi 2
      linarith [show ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
        (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    have hB2_hi : (Bs : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 := by
      have : (Bs : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB_hi 2
      linarith [show ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
        (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    have : (2 * (m : ℝ) * (N : ℝ)) ^ 2 = 4 * ((m : ℝ) * (N : ℝ)) ^ 2 := by ring
    linarith only [hA2_hi, hB2_hi, sq_nonneg R_k, this, sq_nonneg ((m : ℝ) * (N : ℝ))]
  have hμs_hi : wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (m : ℝ) * (N : ℝ) * (Real.pi / L) := by
    rw [← Real.sqrt_sq (wgTransFreq_pos hL (As - 1) (Bs - 1)).le, wgTransFreq_sq,
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * (m : ℝ) * (N : ℝ) * (Real.pi / L))]
    refine Real.sqrt_le_sqrt ?_
    have hAc : ((As - 1 : ℕ) : ℝ) + 1 = (As : ℝ) := by exact_mod_cast (by omega : As - 1 + 1 = As)
    have hBc : ((Bs - 1 : ℕ) : ℝ) + 1 = (Bs : ℝ) := by exact_mod_cast (by omega : Bs - 1 + 1 = Bs)
    rw [hAc, hBc]
    have hA2_hi : (As : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 := by
      have : (As : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hA_hi 2
      linarith [show ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
        (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    have hB2_hi : (Bs : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 := by
      have : (Bs : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB_hi 2
      linarith [show ((5 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
        (25 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    have hfact : (Real.pi * (As : ℝ) / L) ^ 2 + (Real.pi * (Bs : ℝ) / L) ^ 2 =
        (Real.pi / L) ^ 2 * ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) := by ring
    have hrfact : (2 * (m : ℝ) * (N : ℝ) * (Real.pi / L)) ^ 2 =
        (Real.pi / L) ^ 2 * (4 * ((m : ℝ) * (N : ℝ)) ^ 2) := by ring
    rw [hfact, hrfact]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hA2_hi, hB2_hi, sq_nonneg ((m : ℝ) * (N : ℝ))])
      (by positivity)
  have hevan1 : k ^ 2 ≤ wgTransFreq L (N - 1) (K - 1) ^ 2 := by
    rw [wgTransFreq_sq]
    have hNc : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
    have hKc : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : K - 1 + 1 = K)
    rw [hNc, hKc]
    have hfact : (Real.pi * (N : ℝ) / L) ^ 2 + (Real.pi * (K : ℝ) / L) ^ 2 - k ^ 2 =
        (Real.pi / L) ^ 2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2) := by
      dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
    linarith [mul_nonneg (sq_nonneg (Real.pi / L)) (by linarith only [hrad1_lo, hN2_pos] :
      0 ≤ (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2)]
  have hevanS : k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 := by
    rw [wgTransFreq_sq]
    have hAc : ((As - 1 : ℕ) : ℝ) + 1 = (As : ℝ) := by exact_mod_cast (by omega : As - 1 + 1 = As)
    have hBc : ((Bs - 1 : ℕ) : ℝ) + 1 = (Bs : ℝ) := by exact_mod_cast (by omega : Bs - 1 + 1 = Bs)
    rw [hAc, hBc]
    have hfact : (Real.pi * (As : ℝ) / L) ^ 2 + (Real.pi * (Bs : ℝ) / L) ^ 2 - k ^ 2 =
        (Real.pi / L) ^ 2 * ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2) := by
      dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
    linarith [mul_nonneg (sq_nonneg (Real.pi / L))
      (by linarith only [hradS_lo, sq_nonneg ((m : ℝ) * (N : ℝ))] :
        0 ≤ (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2)]
  have hpiL : 0 < Real.pi / L := by positivity
  refine ⟨hK1, hKN, h3N, hA1, hB1, hevan1, hevanS, ?_, ?_, ?_, ?_, ?_, hμs_hi⟩
  · rw [hγ1_eq]; exact (mul_le_mul_of_nonneg_left hg1_lo hpiL.le).trans_eq' (mul_comm _ _)
  · rw [hγs_eq]; exact (mul_le_mul_of_nonneg_left hgs_lo hpiL.le).trans_eq' (mul_comm _ _)
  · rw [hγ1_eq, hγs_eq]
    have hle : Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2) ≤
        Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2) :=
      hg1_hi.trans ((by nlinarith only [hm_ge2, hN_pos] : 2 * (N : ℝ) ≤ (m : ℝ) * (N : ℝ)).trans
        hgs_lo)
    exact mul_le_mul_of_nonneg_left hle hpiL.le
  · rw [hγ1_eq]; exact (mul_le_mul_of_nonneg_left hg1_hi hpiL.le).trans_eq (mul_comm _ _)
  · rw [hγs_eq]; exact (mul_le_mul_of_nonneg_left hgs_hi hpiL.le).trans_eq (mul_comm _ _)

/-- Pure real arithmetic bound combining the numerator and denominator perturbations in
`evan_zeroFiller_rate_gap` (isolated from `Nat`/`Real.sqrt` coercions for low heartbeats). -/
private lemma evan_rate_quotient_bound
    {m_r N_r sqN D_r PQ c R_k T_tgt Num Den D0 mg1_sub_gs : ℝ}
    (hm_ge2 : (2 : ℝ) ≤ m_r) (hsqN_ge4 : (4 : ℝ) ≤ sqN) (hsqN2 : sqN ^ 2 = N_r)
    (hc_nn : 0 ≤ c) (hc_le : c ≤ sqN / 4)
    (hD_nn : 0 ≤ D_r) (hD_le : D_r ≤ c * sqN)
    (hPQ_nn : 0 ≤ PQ) (hPQ_le : PQ ≤ sqN / 4)
    (hT_nn : 0 ≤ T_tgt) (hT_le : T_tgt ≤ m_r * c ^ 2 / 4)
    (hdiff_eq : mg1_sub_gs = Num / Den)
    (hDen_lo : 2 * m_r * N_r ≤ Den)
    (hden_err : |Den - D0| ≤ 2 * m_r * D_r + 2 * PQ + 2 * m_r * R_k ^ 2 / N_r)
    (hNum_diff : |Num - T_tgt * D0| ≤
      m_r ^ 2 * (c * sqN + 1) + m_r * D_r * PQ + D_r * PQ + PQ ^ 2 + m_r ^ 2 * R_k ^ 2) :
    |mg1_sub_gs - T_tgt| ≤
      (16 * m_r * (c + 1) ^ 3 + 16 * (PQ + 1) ^ 2) / sqN + m_r * R_k ^ 2 / N_r := by
  have hm_pos : 0 < m_r := by linarith only [hm_ge2]
  have hsqN_pos : 0 < sqN := by linarith only [hsqN_ge4]
  have hN_pos : 0 < N_r := by nlinarith only [hsqN_pos, hsqN2]
  have hDen_pos : 0 < Den := by nlinarith only [hDen_lo, hm_pos, hN_pos]
  have hsp : mg1_sub_gs - T_tgt = ((Num - T_tgt * D0) - T_tgt * (Den - D0)) / Den := by
    rw [hdiff_eq]; field_simp [hDen_pos.ne']; ring
  rw [hsp, abs_div, abs_of_pos hDen_pos]
  have hT_den : T_tgt * |Den - D0| ≤
      m_r ^ 2 * c ^ 3 * sqN / 2 + m_r * c ^ 2 * PQ / 2 + m_r ^ 2 * c ^ 2 * R_k ^ 2 / (2 * N_r) := by
    have h1 := mul_le_mul hT_le hden_err (abs_nonneg _) (by positivity)
    have h2 : (m_r * c ^ 2 / 4) * (2 * m_r * D_r) ≤ m_r ^ 2 * c ^ 3 * sqN / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ m_r ^ 2 * c ^ 2 / 2)
      linarith only [h3,
        show (m_r * c ^ 2 / 4) * (2 * m_r * D_r) = (m_r ^ 2 * c ^ 2 / 2) * D_r by ring,
        show (m_r ^ 2 * c ^ 2 / 2) * (c * sqN) = m_r ^ 2 * c ^ 3 * sqN / 2 by ring]
    linarith only [h1, h2,
      show (m_r * c ^ 2 / 4) * (2 * m_r * D_r + 2 * PQ + 2 * m_r * R_k ^ 2 / N_r) =
        (m_r * c ^ 2 / 4) * (2 * m_r * D_r) + m_r * c ^ 2 * PQ / 2 +
        m_r ^ 2 * c ^ 2 * R_k ^ 2 / (2 * N_r) by ring]
  have hnum_tot : |(Num - T_tgt * D0) - T_tgt * (Den - D0)| ≤
      (2 * m_r * N_r) *
        ((16 * m_r * (c + 1) ^ 3 + 16 * (PQ + 1) ^ 2) / sqN + m_r * R_k ^ 2 / N_r) := by
    have htri : |(Num - T_tgt * D0) - T_tgt * (Den - D0)| ≤
        |Num - T_tgt * D0| + T_tgt * |Den - D0| := by
      have := abs_sub (Num - T_tgt * D0) (T_tgt * (Den - D0))
      rwa [abs_mul, abs_of_nonneg hT_nn] at this
    have hrhs_eq : (2 * m_r * N_r) *
        ((16 * m_r * (c + 1) ^ 3 + 16 * (PQ + 1) ^ 2) / sqN + m_r * R_k ^ 2 / N_r) =
        32 * m_r ^ 2 * (c + 1) ^ 3 * sqN + 32 * m_r * (PQ + 1) ^ 2 * sqN +
        2 * m_r ^ 2 * R_k ^ 2 := by
      have hN_sq : N_r / sqN = sqN := by
        rw [← hsqN2, sq, mul_div_cancel_right₀ _ hsqN_pos.ne']
      calc (2 * m_r * N_r) *
            ((16 * m_r * (c + 1) ^ 3 + 16 * (PQ + 1) ^ 2) / sqN + m_r * R_k ^ 2 / N_r)
          = 2 * m_r * (16 * m_r * (c + 1) ^ 3 + 16 * (PQ + 1) ^ 2) * (N_r / sqN) +
            2 * m_r ^ 2 * R_k ^ 2 * (N_r / N_r) := by ring
        _ = _ := by rw [hN_sq, div_self hN_pos.ne']; ring
    rw [hrhs_eq]
    have h1 : m_r ^ 2 * (c * sqN + 1) ≤ m_r ^ 2 * (c + 1) ^ 3 * sqN := by
      have hc1 : c + 1 ≤ (c + 1) ^ 3 := by nlinarith only [hc_nn, sq_nonneg (c + 1)]
      have h2 : c * sqN + 1 ≤ (c + 1) * sqN := by nlinarith only [hsqN_ge4]
      have h3 : (c + 1) * sqN ≤ (c + 1) ^ 3 * sqN := mul_le_mul_of_nonneg_right hc1 hsqN_pos.le
      have h4 : m_r ^ 2 * (c * sqN + 1) ≤ m_r ^ 2 * ((c + 1) ^ 3 * sqN) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)
      linarith only [h4, show m_r ^ 2 * ((c + 1) ^ 3 * sqN) = m_r ^ 2 * (c + 1) ^ 3 * sqN by ring]
    have h2 : (m_r + 1) * D_r * PQ ≤
        (2 * m_r ^ 2 * (c + 1) ^ 3 + 2 * m_r * (PQ + 1) ^ 2) * sqN := by
      have hprod : (m_r + 1) * D_r * PQ ≤ 2 * m_r * (c * PQ) * sqN := by
        have h1' : (m_r + 1) * D_r ≤ 2 * m_r * (c * sqN) :=
          mul_le_mul (by linarith only [hm_ge2]) hD_le hD_nn (by positivity)
        have h2' := mul_le_mul_of_nonneg_right h1' hPQ_nn
        linarith only [h2',
          show 2 * m_r * (c * sqN) * PQ = 2 * m_r * (c * PQ) * sqN by ring]
      have hcPQ : c * PQ ≤ (c + 1) ^ 3 + (PQ + 1) ^ 2 := by
        nlinarith only [sq_nonneg (c - PQ), hc_nn, hPQ_nn, sq_nonneg (c + 1)]
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcPQ (by positivity : 0 ≤ 2 * m_r)) hsqN_pos.le
      have hge : 2 * m_r * (c + 1) ^ 3 * sqN ≤ 2 * m_r ^ 2 * (c + 1) ^ 3 * sqN := by
        have : m_r ≤ m_r ^ 2 := by nlinarith only [hm_ge2]
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * (c + 1) ^ 3 * sqN)
        linarith only [this,
          show m_r * (2 * (c + 1) ^ 3 * sqN) = 2 * m_r * (c + 1) ^ 3 * sqN by ring,
          show m_r ^ 2 * (2 * (c + 1) ^ 3 * sqN) = 2 * m_r ^ 2 * (c + 1) ^ 3 * sqN by ring]
      linarith only [hprod, hstep, hge,
        show 2 * m_r * ((c + 1) ^ 3 + (PQ + 1) ^ 2) * sqN =
          2 * m_r * (c + 1) ^ 3 * sqN + 2 * m_r * (PQ + 1) ^ 2 * sqN by ring,
        show (2 * m_r ^ 2 * (c + 1) ^ 3 + 2 * m_r * (PQ + 1) ^ 2) * sqN =
          2 * m_r ^ 2 * (c + 1) ^ 3 * sqN + 2 * m_r * (PQ + 1) ^ 2 * sqN by ring]
    have h3 : PQ ^ 2 ≤ m_r * (PQ + 1) ^ 2 * sqN := by
      have h1' : PQ ^ 2 ≤ (PQ + 1) ^ 2 := by nlinarith only [hPQ_nn]
      have h2' : (1 : ℝ) ≤ m_r * sqN := by nlinarith only [hm_ge2, hsqN_ge4]
      nlinarith only [h1', h2', sq_nonneg (PQ + 1)]
    have h4 : m_r ^ 2 * c ^ 3 * sqN / 2 ≤ m_r ^ 2 * (c + 1) ^ 3 * sqN := by
      have hc3 : c ^ 3 ≤ (c + 1) ^ 3 := pow_le_pow_left₀ hc_nn (by linarith only []) 3
      have h4' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc3 (sq_nonneg m_r)) hsqN_pos.le
      have hnn : 0 ≤ m_r ^ 2 * (c + 1) ^ 3 * sqN := by positivity
      linarith only [h4', hnn]
    have h5 : m_r * c ^ 2 * PQ / 2 ≤ (m_r ^ 2 * (c + 1) ^ 3 + m_r * (PQ + 1) ^ 2) * sqN := by
      have hc2PQ : c ^ 2 * PQ ≤ (c + 1) ^ 3 + (PQ + 1) ^ 2 * sqN := by
        have hPQ_s : PQ ≤ sqN := by linarith only [hPQ_le, hsqN_pos]
        by_cases hcp : c ≤ PQ
        · have h1' : c ^ 2 * PQ ≤ PQ ^ 2 * sqN :=
            mul_le_mul (pow_le_pow_left₀ hc_nn hcp 2) hPQ_s hPQ_nn (sq_nonneg PQ)
          have h2' : PQ ^ 2 * sqN ≤ (PQ + 1) ^ 2 * sqN :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hPQ_nn]) hsqN_pos.le
          have h3' : 0 ≤ (c + 1) ^ 3 := by positivity
          linarith only [h1', h2', h3']
        · push Not at hcp
          have h1' : c ^ 2 * PQ ≤ c ^ 3 := by nlinarith only [sq_nonneg c, hcp]
          have h2' : c ^ 3 ≤ (c + 1) ^ 3 := pow_le_pow_left₀ hc_nn (by linarith only []) 3
          have h3' : 0 ≤ (PQ + 1) ^ 2 * sqN := by positivity
          linarith only [h1', h2', h3']
      have h1' := mul_le_mul_of_nonneg_left hc2PQ hm_pos.le
      have h2' : m_r * (c + 1) ^ 3 ≤ m_r ^ 2 * (c + 1) ^ 3 * sqN := by
        have : m_r ≤ m_r ^ 2 * sqN := by nlinarith only [hm_ge2, hsqN_ge4]
        exact (mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (c + 1) ^ 3)).trans_eq
          (by ring)
      have hnn : 0 ≤ m_r * (c ^ 2 * PQ) := by positivity
      linarith only [h1', h2', hnn,
        show m_r * (c ^ 2 * PQ) = m_r * c ^ 2 * PQ by ring,
        show m_r * ((c + 1) ^ 3 + (PQ + 1) ^ 2 * sqN) =
          m_r * (c + 1) ^ 3 + m_r * (PQ + 1) ^ 2 * sqN by ring,
        show (m_r ^ 2 * (c + 1) ^ 3 + m_r * (PQ + 1) ^ 2) * sqN =
          m_r ^ 2 * (c + 1) ^ 3 * sqN + m_r * (PQ + 1) ^ 2 * sqN by ring]
    have h6 : m_r ^ 2 * c ^ 2 * R_k ^ 2 / (2 * N_r) ≤ m_r ^ 2 * R_k ^ 2 := by
      have hc2N : c ^ 2 ≤ N_r := by nlinarith only [hc_le, hsqN2, hc_nn, hsqN_pos]
      have h1' : c ^ 2 / (2 * N_r) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hc2N, hN_pos]
      have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ m_r ^ 2 * R_k ^ 2 by positivity)
      linarith only [h2',
        show m_r ^ 2 * R_k ^ 2 * (c ^ 2 / (2 * N_r)) =
          m_r ^ 2 * c ^ 2 * R_k ^ 2 / (2 * N_r) by ring]
    have hnnA : 0 ≤ m_r ^ 2 * (c + 1) ^ 3 * sqN := by positivity
    have hnnB : 0 ≤ m_r * (PQ + 1) ^ 2 * sqN := by positivity
    have hsplit_D : m_r * D_r * PQ + D_r * PQ = (m_r + 1) * D_r * PQ := by ring
    linarith only [htri, hNum_diff, hT_den, h1, h2, h3, h4, h5, h6, hnnA, hnnB, hsplit_D,
      show (2 * m_r ^ 2 * (c + 1) ^ 3 + 2 * m_r * (PQ + 1) ^ 2) * sqN =
        2 * m_r ^ 2 * (c + 1) ^ 3 * sqN + 2 * m_r * (PQ + 1) ^ 2 * sqN by ring,
      show (m_r ^ 2 * (c + 1) ^ 3 + m_r * (PQ + 1) ^ 2) * sqN =
        m_r ^ 2 * (c + 1) ^ 3 * sqN + m_r * (PQ + 1) ^ 2 * sqN by ring]
  rw [div_le_iff₀ hDen_pos]
  have hrhs_nn : 0 ≤ (16 * m_r * (c + 1) ^ 3 + 16 * (PQ + 1) ^ 2) / sqN + m_r * R_k ^ 2 / N_r := by
    positivity
  exact hnum_tot.trans ((mul_le_mul_of_nonneg_right hDen_lo hrhs_nn).trans_eq (mul_comm _ _))

/-- Pure real arithmetic numerator difference bound for `evan_zeroFiller_rate_gap`. -/
private lemma evan_num_diff_bound
    {m_r N_r sqN K_r D_r P_r Q_r par c R_k T_tgt Num D0 : ℝ}
    (hm_ge2 : (2 : ℝ) ≤ m_r) (hsqN_pos : 0 < sqN) (hsqN2 : sqN ^ 2 = N_r)
    (hc_nn : 0 ≤ c) (hD_nn : 0 ≤ D_r)
    (hD_le : D_r ≤ c * sqN) (hD_ge : c * sqN - 1 ≤ D_r)
    (hK_c : K_r = N_r - D_r) (hP_nn : 0 ≤ P_r) (hQ_nn : 0 ≤ Q_r)
    (hpar_nn : 0 ≤ par) (hpar_le1 : par ≤ 1)
    (hT_D0 : T_tgt * D0 = ((m_r ^ 2 - par) * (c ^ 2 * N_r)) / 2 - 2 * m_r * N_r * (P_r + Q_r))
    (hNum_eq : Num = ((m_r ^ 2 - par) * D_r ^ 2) / 2 - m_r * (N_r + K_r) * (P_r + Q_r) -
      par * D_r * (P_r - Q_r) - (P_r ^ 2 + Q_r ^ 2) - (m_r ^ 2 - 1) * R_k ^ 2) :
    |Num - T_tgt * D0| ≤
      m_r ^ 2 * (c * sqN + 1) + m_r * D_r * (P_r + Q_r) + D_r * (P_r + Q_r) +
      (P_r + Q_r) ^ 2 + m_r ^ 2 * R_k ^ 2 := by
  have hD2_diff : |D_r ^ 2 - c ^ 2 * N_r| ≤ 2 * c * sqN + 1 := by
    have h1 : |D_r - c * sqN| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hD_ge], by linarith only [hD_le]⟩
    have h2 : |D_r + c * sqN| ≤ 2 * c * sqN := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hD_le]
    have hsp : D_r ^ 2 - c ^ 2 * N_r = (D_r - c * sqN) * (D_r + c * sqN) := by
      have : (c * sqN) ^ 2 = c ^ 2 * N_r := by rw [mul_pow, hsqN2]
      nlinarith only [this]
    rw [hsp, abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (by linarith only [hc_nn, hsqN_pos])
  have hsp : Num - T_tgt * D0 =
      ((m_r ^ 2 - par) / 2) * (D_r ^ 2 - c ^ 2 * N_r) +
      (m_r * D_r * (P_r + Q_r) - par * D_r * (P_r - Q_r) - (P_r ^ 2 + Q_r ^ 2) -
        (m_r ^ 2 - 1) * R_k ^ 2) := by
    rw [hNum_eq, hT_D0, hK_c]; ring
  rw [hsp]
  have h1 : |((m_r ^ 2 - par) / 2) * (D_r ^ 2 - c ^ 2 * N_r)| ≤ m_r ^ 2 * (c * sqN + 1) := by
    have hm2p : 0 ≤ (m_r ^ 2 - par) / 2 := by nlinarith only [hm_ge2, hpar_le1]
    rw [abs_mul, abs_of_nonneg hm2p]
    calc ((m_r ^ 2 - par) / 2) * |D_r ^ 2 - c ^ 2 * N_r|
        ≤ (m_r ^ 2 / 2) * (2 * c * sqN + 1) :=
          mul_le_mul (by linarith only [hpar_nn]) hD2_diff (abs_nonneg _) (by positivity)
      _ ≤ m_r ^ 2 * (c * sqN + 1) := by nlinarith only [sq_nonneg m_r]
  have h2 : |par * D_r * (P_r - Q_r)| ≤ D_r * (P_r + Q_r) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hpar_nn, abs_of_nonneg hD_nn]
    have hpq : |P_r - Q_r| ≤ P_r + Q_r :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hP_nn, abs_of_nonneg hQ_nn])
    exact mul_le_mul (mul_le_of_le_one_left hD_nn hpar_le1) hpq (abs_nonneg _) hD_nn
  have h3 : |P_r ^ 2 + Q_r ^ 2| ≤ (P_r + Q_r) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith only [hP_nn, hQ_nn]
  have h4 : |(m_r ^ 2 - 1) * R_k ^ 2| ≤ m_r ^ 2 * R_k ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by nlinarith only [hm_ge2]), abs_of_nonneg (sq_nonneg R_k)]
    nlinarith only [sq_nonneg R_k]
  have h5 : |m_r * D_r * (P_r + Q_r)| = m_r * D_r * (P_r + Q_r) := abs_of_nonneg (by positivity)
  have htri1 := abs_add_le (((m_r ^ 2 - par) / 2) * (D_r ^ 2 - c ^ 2 * N_r))
    (m_r * D_r * (P_r + Q_r) - par * D_r * (P_r - Q_r) - (P_r ^ 2 + Q_r ^ 2) -
      (m_r ^ 2 - 1) * R_k ^ 2)
  have htri2 := abs_sub (m_r * D_r * (P_r + Q_r) - par * D_r * (P_r - Q_r) -
    (P_r ^ 2 + Q_r ^ 2)) ((m_r ^ 2 - 1) * R_k ^ 2)
  have htri3 := abs_sub (m_r * D_r * (P_r + Q_r) - par * D_r * (P_r - Q_r)) (P_r ^ 2 + Q_r ^ 2)
  have htri4 := abs_sub (m_r * D_r * (P_r + Q_r)) (par * D_r * (P_r - Q_r))
  linarith only [htri1, htri2, htri3, htri4, h1, h2, h3, h4, h5]

/-- Step 2 of zero-filler evanescent frequency tuning: exact `O(1 / √N) + O(m R_k² / N)` rate gap
(takes plain `ℕ` `N, D, K, As, Bs` with ZERO `Nat.floor` terms in scope!). -/
private lemma evan_zeroFiller_rate_gap {L k : ℝ} {m P Q n N D K p₁ p₂ As Bs : ℕ}
    (hL : 0 < L) (hk : 0 ≤ k) (hm : 2 ≤ m) (hN16 : 16 ≤ N)
    (hc_le : evanRateC L m P Q n ≤ Real.sqrt (N : ℝ) / 4)
    (hPQ_le : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N : ℝ) / 4)
    (hp1_eq : p₁ = (m + 1) / 2) (hp2_eq : p₂ = m / 2)
    (hD_le_r : (D : ℝ) ≤ evanRateC L m P Q n * Real.sqrt (N : ℝ))
    (hD_gt_r : evanRateC L m P Q n * Real.sqrt (N : ℝ) - 1 < (D : ℝ))
    (hK_eq : K = N - D)
    (hAs_eq : As = p₁ * N + p₂ * K + P) (hBs_eq : Bs = p₂ * N + p₁ * K + Q)
    (hK1 : 1 ≤ K) (hA1 : 1 ≤ As) (hB1 : 1 ≤ Bs) :
    |(m : ℝ) * wgEvanFreq L k (N - 1) (K - 1) - wgEvanFreq L k (As - 1) (Bs - 1) - (1 + (n : ℝ))| ≤
      (Real.pi / L) * (16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N : ℝ) +
      (Real.pi / L) * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N : ℝ) := by
  set c : ℝ := evanRateC L m P Q n
  set R_k : ℝ := k * L / Real.pi
  have hRk_nn : 0 ≤ R_k := by positivity
  have hc_nn : 0 ≤ c := evanRateC_nonneg L m P Q n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge4 : (4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqN2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hD_le_N4 : (D : ℝ) ≤ (N : ℝ) / 4 := by nlinarith only [hD_le_r, hc_le, hsqN2, hsqN_pos]
  have hD_le_N : D ≤ N := by exact_mod_cast (by linarith : (D : ℝ) ≤ (N : ℝ))
  have hK_c : (K : ℝ) = (N : ℝ) - (D : ℝ) := by rw [hK_eq, Nat.cast_sub hD_le_N]
  have hK_lo : (3 / 4 : ℝ) * (N : ℝ) ≤ (K : ℝ) := by linarith only [hK_c, hD_le_N4]
  have hK_hi : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K ≤ N)
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_r : (p₁ : ℝ) + (p₂ : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : p₁ + p₂ = m)
  set par : ℝ := ((m % 2 : ℕ) : ℝ)
  have hpar_r : (p₁ : ℝ) - (p₂ : ℝ) = par := by
    have hnat : p₁ = p₂ + m % 2 := by omega
    have hcast : (p₁ : ℝ) = (p₂ : ℝ) + ((m % 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp only [par]; linarith only [hcast]
  have hpar_nn : 0 ≤ par := Nat.cast_nonneg _
  have hpar_le1 : par ≤ 1 := by dsimp only [par]; exact_mod_cast (by omega : m % 2 ≤ 1)
  have hA_c : (As : ℝ) = (p₁ : ℝ) * (N : ℝ) + (p₂ : ℝ) * (K : ℝ) + (P : ℝ) := by
    rw [hAs_eq]; push_cast; ring
  have hB_c : (Bs : ℝ) = (p₂ : ℝ) * (N : ℝ) + (p₁ : ℝ) * (K : ℝ) + (Q : ℝ) := by
    rw [hBs_eq]; push_cast; ring
  have hp1_nn : (0 : ℝ) ≤ (p₁ : ℝ) := Nat.cast_nonneg p₁
  have hp2_nn : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg p₂
  have hPQ_N : (P : ℝ) + (Q : ℝ) ≤ (N : ℝ) / 16 := by nlinarith only [hPQ_le, hsqN_ge4, hsqN2]
  have hRk_N : R_k ≤ (N : ℝ) / 16 := by nlinarith only [hRk_le, hsqN_ge4, hsqN2]
  have hA_lo : (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) ≤ (As : ℝ) := by
    have h1 : (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₁ : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hp1_nn
    have h2 : (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₂ : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hK_lo hp2_nn
    have h3 : (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) + (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) =
        (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by rw [← add_mul, hm_r]; ring
    linarith only [hA_c, h1, h2, h3, hP_nn]
  have hB_lo : (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) ≤ (Bs : ℝ) := by
    have h1 : (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₂ : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hp2_nn
    have h2 : (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) ≤ (p₁ : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hK_lo hp1_nn
    have h3 : (p₂ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) + (p₁ : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) =
        (3 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by rw [← add_mul, add_comm, hm_r]; ring
    linarith only [hB_c, h1, h2, h3, hQ_nn]
  have hA_hi : (As : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by
    have h1 : (p₂ : ℝ) * (K : ℝ) ≤ (p₂ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hK_hi hp2_nn
    have h2 : (p₁ : ℝ) * (N : ℝ) + (p₂ : ℝ) * (N : ℝ) = (m : ℝ) * (N : ℝ) := by
      rw [← add_mul, hm_r]
    nlinarith only [hA_c, h1, h2, hPQ_N, hQ_nn, hm_ge2, hN_pos]
  have hB_hi : (Bs : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by
    have h1 : (p₁ : ℝ) * (K : ℝ) ≤ (p₁ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hK_hi hp1_nn
    have h2 : (p₂ : ℝ) * (N : ℝ) + (p₁ : ℝ) * (N : ℝ) = (m : ℝ) * (N : ℝ) := by
      rw [← add_mul, add_comm, hm_r]
    nlinarith only [hB_c, h1, h2, hPQ_N, hP_nn, hm_ge2, hN_pos]
  -- Scaled square roots `g1, gs`
  set g1 : ℝ := Real.sqrt ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2)
  set gs : ℝ := Real.sqrt ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2)
  have hγ_scale : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      wgEvanFreq L k (a - 1) (b - 1) =
        (Real.pi / L) * Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - R_k ^ 2) := fun a b ha hb => by
    unfold wgEvanFreq; rw [wgTransFreq_sq]
    have ha' : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (by omega : a - 1 + 1 = a)
    have hb' : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (by omega : b - 1 + 1 = b)
    rw [ha', hb']
    have hrad : (Real.pi * (a : ℝ) / L) ^ 2 + (Real.pi * (b : ℝ) / L) ^ 2 - k ^ 2 =
        (Real.pi / L) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - R_k ^ 2) := by
      dsimp only [R_k]; field_simp [hL.ne', Real.pi_ne_zero]
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hγ1_eq : wgEvanFreq L k (N - 1) (K - 1) = (Real.pi / L) * g1 := hγ_scale N K (by omega) hK1
  have hγs_eq : wgEvanFreq L k (As - 1) (Bs - 1) = (Real.pi / L) * gs := hγ_scale As Bs hA1 hB1
  have hrad1_nn : 0 ≤ (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 := by
    have hRk2 : R_k ^ 2 ≤ (1 / 256 : ℝ) * (N : ℝ) ^ 2 := by
      have : R_k ^ 2 ≤ ((N : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hRk_nn hRk_N 2
      linarith [show ((N : ℝ) / 16) ^ 2 = (1 / 256 : ℝ) * (N : ℝ) ^ 2 by ring]
    nlinarith only [hRk2, sq_nonneg (K : ℝ), hN_pos]
  have hradS_nn : ((m : ℝ) * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2 := by
    have hA2 : (9 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 := by
      have : ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 ≤ (As : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA_lo 2
      linarith [show ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
        (9 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    have hB2 : (9 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 ≤ (Bs : ℝ) ^ 2 := by
      have : ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 ≤ (Bs : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB_lo 2
      linarith [show ((3 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) ^ 2 =
        (9 / 16 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    have hRk2 : R_k ^ 2 ≤ (1 / 256 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 := by
      have h1 : R_k ≤ (m : ℝ) * (N : ℝ) / 16 := by nlinarith only [hRk_N, hm_ge2, hN_pos]
      have h2 : R_k ^ 2 ≤ ((m : ℝ) * (N : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hRk_nn h1 2
      linarith [show ((m : ℝ) * (N : ℝ) / 16) ^ 2 = (1 / 256 : ℝ) * ((m : ℝ) * (N : ℝ)) ^ 2 by ring]
    linarith only [hA2, hB2, hRk2, sq_nonneg ((m : ℝ) * (N : ℝ))]
  have hg1_lo : (N : ℝ) ≤ g1 := by
    have hK2 : (9 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have : ((3 / 4 : ℝ) * (N : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hK_lo 2
      linarith only [this, show ((3 / 4 : ℝ) * (N : ℝ)) ^ 2 = (9 / 16 : ℝ) * (N : ℝ) ^ 2 by ring]
    have hRk2 : R_k ^ 2 ≤ (1 / 256 : ℝ) * (N : ℝ) ^ 2 := by
      have : R_k ^ 2 ≤ ((N : ℝ) / 16) ^ 2 := pow_le_pow_left₀ hRk_nn hRk_N 2
      linarith only [this, show ((N : ℝ) / 16) ^ 2 = (1 / 256 : ℝ) * (N : ℝ) ^ 2 by ring]
    exact (Real.sqrt_sq hN_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith only [hK2, hRk2, sq_nonneg (N : ℝ)]))
  have hgs_lo : (m : ℝ) * (N : ℝ) ≤ gs :=
    (Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) * (N : ℝ))).symm.trans_le
      (Real.sqrt_le_sqrt hradS_nn)
  -- Target `T_tgt = (1 + n) * L / π`
  set T_tgt : ℝ := evanAlpha m * c ^ 2 - ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2
  have hT_eq : (Real.pi / L) * T_tgt = 1 + (n : ℝ) := by
    dsimp only [T_tgt, c]
    rw [evanRateC_sq hL hm, mul_div_cancel₀ _ (evanAlpha_pos hm).ne', add_sub_cancel_right]
    field_simp [hL.ne', Real.pi_ne_zero]
  have hT_pos : 0 < T_tgt := by
    have : 0 < (Real.pi / L) * T_tgt := by rw [hT_eq]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  have hT_le : T_tgt ≤ (m : ℝ) * c ^ 2 / 4 := by
    have hα_le : evanAlpha m ≤ (m : ℝ) / 4 := by
      unfold evanAlpha
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hsq2, hpar_nn, hm_ge2]
    dsimp only [T_tgt]
    have h1 : evanAlpha m * c ^ 2 ≤ ((m : ℝ) / 4) * c ^ 2 :=
      mul_le_mul_of_nonneg_right hα_le (sq_nonneg c)
    have h2 : 0 ≤ ((P : ℝ) + (Q : ℝ)) / Real.sqrt 2 := by positivity
    linarith
  -- Exact algebraic identity for `2 * (m^2 * (N^2 + K^2) - (As^2 + Bs^2))`
  have hAB_sum : (As : ℝ) + (Bs : ℝ) = (m : ℝ) * ((N : ℝ) + (K : ℝ)) + ((P : ℝ) + (Q : ℝ)) := by
    rw [hA_c, hB_c, ← hm_r]; ring
  have hAB_diff : (As : ℝ) - (Bs : ℝ) = par * (D : ℝ) + ((P : ℝ) - (Q : ℝ)) := by
    rw [hA_c, hB_c, hK_c, ← hpar_r]; ring
  have hcomb : 2 * ((m : ℝ) ^ 2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) - ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2)) =
      ((m : ℝ) ^ 2 - par ^ 2) * (D : ℝ) ^ 2 -
      2 * (m : ℝ) * ((N : ℝ) + (K : ℝ)) * ((P : ℝ) + (Q : ℝ)) -
      2 * par * (D : ℝ) * ((P : ℝ) - (Q : ℝ)) - 2 * ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) := by
    have hsq : 2 * ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) =
        ((As : ℝ) + (Bs : ℝ)) ^ 2 + ((As : ℝ) - (Bs : ℝ)) ^ 2 := by ring
    have hNK : 2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) = ((N : ℝ) + (K : ℝ)) ^ 2 + (D : ℝ) ^ 2 := by
      rw [hK_c]; ring
    calc 2 * ((m : ℝ) ^ 2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) - ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2))
        = (m : ℝ) ^ 2 * (2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2)) - 2 * ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2) := by
          ring
      _ = (m : ℝ) ^ 2 * (((N : ℝ) + (K : ℝ)) ^ 2 + (D : ℝ) ^ 2) -
            (((As : ℝ) + (Bs : ℝ)) ^ 2 + ((As : ℝ) - (Bs : ℝ)) ^ 2) := by rw [hNK, hsq]
      _ = _ := by rw [hAB_sum, hAB_diff]; ring
  have hpar2 : par ^ 2 = par := by
    have h01 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h01 with h | h <;> simp [par, h]
  set Num : ℝ := (m : ℝ) ^ 2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2) -
    ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2)
  set Den : ℝ := (m : ℝ) * g1 + gs
  set D0 : ℝ := 2 * (m : ℝ) * Real.sqrt 2 * (N : ℝ)
  have hDen_lo : 2 * (m : ℝ) * (N : ℝ) ≤ Den := by
    dsimp only [Den]; nlinarith only [hg1_lo, hgs_lo, hm_pos]
  have hDen_pos : 0 < Den := by nlinarith only [hDen_lo, hm_pos, hN_pos]
  have hdiff_eq : (m : ℝ) * g1 - gs = Num / Den := by
    rw [eq_div_iff hDen_pos.ne']
    have h1 : g1 ^ 2 = (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 := Real.sq_sqrt hrad1_nn
    have h2 : gs ^ 2 = (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2 :=
      Real.sq_sqrt (le_trans (sq_nonneg _) hradS_nn)
    calc ((m : ℝ) * g1 - gs) * Den = (m : ℝ) ^ 2 * g1 ^ 2 - gs ^ 2 := by dsimp only [Den]; ring
      _ = Num := by rw [h1, h2]
  -- Bound `|Den - D0|`
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2_14 : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hg1_err : |g1 - Real.sqrt 2 * (N : ℝ)| ≤ (D : ℝ) + R_k ^ 2 / (N : ℝ) := by
    have hp : 0 < g1 + Real.sqrt 2 * (N : ℝ) := by nlinarith only [hg1_lo, hsq2_ge1, hN_pos]
    have hnum : g1 ^ 2 - (Real.sqrt 2 * (N : ℝ)) ^ 2 =
        -(2 * (N : ℝ) * (D : ℝ) - (D : ℝ) ^ 2 + R_k ^ 2) := by
      have h1 : g1 ^ 2 = (N : ℝ) ^ 2 + (K : ℝ) ^ 2 - R_k ^ 2 := Real.sq_sqrt hrad1_nn
      have h2 : (Real.sqrt 2 * (N : ℝ)) ^ 2 = 2 * (N : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
      rw [h1, h2, hK_c]; ring
    have heq : g1 - Real.sqrt 2 * (N : ℝ) =
        -(2 * (N : ℝ) * (D : ℝ) - (D : ℝ) ^ 2 + R_k ^ 2) / (g1 + Real.sqrt 2 * (N : ℝ)) := by
      rw [eq_div_iff hp.ne', ← hnum]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
    have hab : |2 * (N : ℝ) * (D : ℝ) - (D : ℝ) ^ 2 + R_k ^ 2| ≤
        2 * (N : ℝ) * (D : ℝ) + R_k ^ 2 := by
      rw [abs_of_nonneg (by nlinarith only [hD_le_N4, hD_nn, hN_pos, sq_nonneg R_k])]
      nlinarith only [sq_nonneg (D : ℝ)]
    have hden_ge : 2 * (N : ℝ) ≤ g1 + Real.sqrt 2 * (N : ℝ) := by
      nlinarith only [hg1_lo, hsq2_ge1, hN_pos]
    have hrk : R_k ^ 2 / (N : ℝ) * (2 * (N : ℝ)) = 2 * R_k ^ 2 := by field_simp [hN_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hden_ge
      (show 0 ≤ (D : ℝ) + R_k ^ 2 / (N : ℝ) by positivity)
    nlinarith only [hab, hmul, hrk, hD_nn, hN_pos, sq_nonneg R_k]
  have hgs_err : |gs - (m : ℝ) * Real.sqrt 2 * (N : ℝ)| ≤
      (m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) + R_k ^ 2 / (N : ℝ) := by
    have hp : 0 < gs + (m : ℝ) * Real.sqrt 2 * (N : ℝ) := by
      have hmN : 0 < (m : ℝ) * (N : ℝ) := mul_pos hm_pos hN_pos
      nlinarith only [hgs_lo, hsq2_ge1, hmN]
    have hnum : gs ^ 2 - ((m : ℝ) * Real.sqrt 2 * (N : ℝ)) ^ 2 =
        ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) - R_k ^ 2 := by
      have h1 : gs ^ 2 = (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - R_k ^ 2 :=
        Real.sq_sqrt (le_trans (sq_nonneg _) hradS_nn)
      have h2 : ((m : ℝ) * Real.sqrt 2 * (N : ℝ)) ^ 2 = 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      rw [h1, h2]; ring
    have heq : gs - (m : ℝ) * Real.sqrt 2 * (N : ℝ) =
        (((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) - R_k ^ 2) /
          (gs + (m : ℝ) * Real.sqrt 2 * (N : ℝ)) := by
      rw [eq_div_iff hp.ne', ← hnum]; ring
    rw [heq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have hA_d : |(As : ℝ) - (m : ℝ) * (N : ℝ)| ≤ (p₂ : ℝ) * (D : ℝ) + (P : ℝ) := by
      have h1 : (As : ℝ) - (m : ℝ) * (N : ℝ) = -(p₂ : ℝ) * (D : ℝ) + (P : ℝ) := by
        rw [hA_c, hK_c, ← hm_r]; ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg hp2_nn, abs_of_nonneg hD_nn, abs_of_nonneg hP_nn]
    have hB_d : |(Bs : ℝ) - (m : ℝ) * (N : ℝ)| ≤ (p₁ : ℝ) * (D : ℝ) + (Q : ℝ) := by
      have h1 : (Bs : ℝ) - (m : ℝ) * (N : ℝ) = -(p₁ : ℝ) * (D : ℝ) + (Q : ℝ) := by
        rw [hB_c, hK_c, ← hm_r]; ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg hp1_nn, abs_of_nonneg hD_nn, abs_of_nonneg hQ_nn]
    have hA_s : |(As : ℝ) + (m : ℝ) * (N : ℝ)| ≤ (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hA_hi]
    have hB_s : |(Bs : ℝ) + (m : ℝ) * (N : ℝ)| ≤ (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hB_hi]
    have hsq_bd : |(As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2| ≤
        (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ) + ((P : ℝ) + (Q : ℝ))) := by
      have hsplit : (As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2 =
          ((As : ℝ) - (m : ℝ) * (N : ℝ)) * ((As : ℝ) + (m : ℝ) * (N : ℝ)) +
          ((Bs : ℝ) - (m : ℝ) * (N : ℝ)) * ((Bs : ℝ) + (m : ℝ) * (N : ℝ)) := by ring
      rw [hsplit]
      have h1 := mul_le_mul hA_d hA_s (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hB_d hB_s (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hsum : ((p₂ : ℝ) * (D : ℝ) + (P : ℝ)) * ((9 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) +
          ((p₁ : ℝ) * (D : ℝ) + (Q : ℝ)) * ((9 / 4 : ℝ) * (m : ℝ) * (N : ℝ)) =
          (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ) + ((P : ℝ) + (Q : ℝ))) := by
        rw [← hm_r]; ring
      linarith only [h1, h2, hsum]
    have hnum_bd : |((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 * (N : ℝ) ^ 2) - R_k ^ 2| ≤
        (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ) + ((P : ℝ) + (Q : ℝ))) + R_k ^ 2 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg R_k)]; linarith only [hsq_bd])
    have hden_ge : (24 / 10 : ℝ) * (m : ℝ) * (N : ℝ) ≤ gs + (m : ℝ) * Real.sqrt 2 * (N : ℝ) := by
      have hmN : 0 < (m : ℝ) * (N : ℝ) := mul_pos hm_pos hN_pos
      nlinarith only [hgs_lo, hsq2_14, hmN]
    have hrk : R_k ^ 2 / (N : ℝ) * ((24 / 10 : ℝ) * (m : ℝ) * (N : ℝ)) =
        (24 / 10 : ℝ) * (m : ℝ) * R_k ^ 2 := by field_simp [hN_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hden_ge
      (show 0 ≤ (m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) + R_k ^ 2 / (N : ℝ) by positivity)
    have hterm1 : (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ) + ((P : ℝ) + (Q : ℝ))) ≤
        ((m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ))) * ((24 / 10 : ℝ) * (m : ℝ) * (N : ℝ)) := by
      have hA : 0 ≤ (m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ)) := by positivity
      have hB : 0 ≤ (m : ℝ) * (N : ℝ) * ((P : ℝ) + (Q : ℝ)) := by positivity
      linarith only [hA, hB, show (9 / 4 : ℝ) * (m : ℝ) * (N : ℝ) *
        ((m : ℝ) * (D : ℝ) + ((P : ℝ) + (Q : ℝ))) =
        (9 / 4 : ℝ) * ((m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ))) +
        (9 / 4 : ℝ) * ((m : ℝ) * (N : ℝ) * ((P : ℝ) + (Q : ℝ))) by ring,
        show ((m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ))) * ((24 / 10 : ℝ) * (m : ℝ) * (N : ℝ)) =
        (24 / 10 : ℝ) * ((m : ℝ) * (N : ℝ) * ((m : ℝ) * (D : ℝ))) +
        (48 / 10 : ℝ) * ((m : ℝ) * (N : ℝ) * ((P : ℝ) + (Q : ℝ))) by ring]
    have hterm2 : R_k ^ 2 ≤ (24 / 10 : ℝ) * (m : ℝ) * R_k ^ 2 := by
      nlinarith only [hm_ge2, sq_nonneg R_k]
    linarith only [hnum_bd, hmul, hrk, hterm1, hterm2,
      show ((m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) + R_k ^ 2 / (N : ℝ)) *
        ((24 / 10 : ℝ) * (m : ℝ) * (N : ℝ)) =
        ((m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ))) * ((24 / 10 : ℝ) * (m : ℝ) * (N : ℝ)) +
        R_k ^ 2 / (N : ℝ) * ((24 / 10 : ℝ) * (m : ℝ) * (N : ℝ)) by ring]
  have hden_err : |Den - D0| ≤
      2 * (m : ℝ) * (D : ℝ) + 2 * ((P : ℝ) + (Q : ℝ)) + 2 * (m : ℝ) * R_k ^ 2 / (N : ℝ) := by
    have hsp : Den - D0 = (m : ℝ) * (g1 - Real.sqrt 2 * (N : ℝ)) +
        (gs - (m : ℝ) * Real.sqrt 2 * (N : ℝ)) := by dsimp only [Den, D0]; ring
    rw [hsp]
    have h1 : |(m : ℝ) * (g1 - Real.sqrt 2 * (N : ℝ))| ≤
        (m : ℝ) * ((D : ℝ) + R_k ^ 2 / (N : ℝ)) := by
      rw [abs_mul, abs_of_pos hm_pos]
      exact mul_le_mul_of_nonneg_left hg1_err hm_pos.le
    have h2 : R_k ^ 2 / (N : ℝ) ≤ (m : ℝ) * (R_k ^ 2 / (N : ℝ)) := by
      have hnn : 0 ≤ R_k ^ 2 / (N : ℝ) := by positivity
      nlinarith only [hnn, hm_ge2]
    have htri := (abs_add_le _ _).trans (add_le_add h1 hgs_err)
    linarith only [htri, h2, show (m : ℝ) * ((D : ℝ) + R_k ^ 2 / (N : ℝ)) =
      (m : ℝ) * (D : ℝ) + (m : ℝ) * (R_k ^ 2 / (N : ℝ)) by ring,
      show 2 * (m : ℝ) * R_k ^ 2 / (N : ℝ) = 2 * ((m : ℝ) * (R_k ^ 2 / (N : ℝ))) by ring]
  -- Bound `|Num - T_tgt * D0|`
  have hT_D0 : T_tgt * D0 =
      (((m : ℝ) ^ 2 - par) * (c ^ 2 * (N : ℝ))) / 2 -
      2 * (m : ℝ) * (N : ℝ) * ((P : ℝ) + (Q : ℝ)) := by
    dsimp only [T_tgt, D0, evanAlpha]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hm_pos.ne', hsq2_ne]; ring
  have hNum_eq : Num = (((m : ℝ) ^ 2 - par) * (D : ℝ) ^ 2) / 2 -
      (m : ℝ) * ((N : ℝ) + (K : ℝ)) * ((P : ℝ) + (Q : ℝ)) -
      par * (D : ℝ) * ((P : ℝ) - (Q : ℝ)) - ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) -
      ((m : ℝ) ^ 2 - 1) * R_k ^ 2 := by
    have hNum0 : Num = ((m : ℝ) ^ 2 * ((N : ℝ) ^ 2 + (K : ℝ) ^ 2) - ((As : ℝ) ^ 2 + (Bs : ℝ) ^ 2)) -
        ((m : ℝ) ^ 2 - 1) * R_k ^ 2 := by dsimp only [Num]; ring
    rw [hNum0]; rw [hpar2] at hcomb; linarith only [hcomb]
  have hNum_diff : |Num - T_tgt * D0| ≤
      (m : ℝ) ^ 2 * (c * Real.sqrt (N : ℝ) + 1) +
      (m : ℝ) * (D : ℝ) * ((P : ℝ) + (Q : ℝ)) + (D : ℝ) * ((P : ℝ) + (Q : ℝ)) +
      ((P : ℝ) + (Q : ℝ)) ^ 2 + (m : ℝ) ^ 2 * R_k ^ 2 :=
    evan_num_diff_bound hm_ge2 hsqN_pos hsqN2 hc_nn hD_nn hD_le_r (le_of_lt hD_gt_r)
      hK_c hP_nn hQ_nn hpar_nn hpar_le1 hT_D0 hNum_eq
  have hmain_dimless : |(m : ℝ) * g1 - gs - T_tgt| ≤
      (16 * (m : ℝ) * (c + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N : ℝ) +
      (m : ℝ) * R_k ^ 2 / (N : ℝ) :=
    evan_rate_quotient_bound hm_ge2 hsqN_ge4 hsqN2 hc_nn hc_le hD_nn hD_le_r
      (by positivity) hPQ_le hT_pos.le hT_le hdiff_eq hDen_lo hden_err hNum_diff
  rw [hγ1_eq, hγs_eq, ← hT_eq]
  have hfact : (m : ℝ) * ((Real.pi / L) * g1) - (Real.pi / L) * gs - (Real.pi / L) * T_tgt =
      (Real.pi / L) * ((m : ℝ) * g1 - gs - T_tgt) := by ring
  rw [hfact, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
  exact (mul_le_mul_of_nonneg_left hmain_dimless (by positivity)).trans_eq (by ring)

/-- **Zero-Filler `m`-Mode Evanescent Rate Accuracy Lemma (All `m ≥ 2`, Any Wavenumber `k`):** -/
lemma evan_zeroFiller_rate_bounds {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    {m P Q n N : ℕ} (hm : 2 ≤ m) (hN16 : 16 ≤ N)
    (hc_le : evanRateC L m P Q n ≤ Real.sqrt (N : ℝ) / 4)
    (hPQ_le : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N : ℝ) / 4) :
    let c : ℝ := evanRateC L m P Q n
    let D : ℕ := Nat.floor (c * Real.sqrt (N : ℝ))
    let K : ℕ := N - D
    let p₁ : ℕ := (m + 1) / 2
    let p₂ : ℕ := m / 2
    let As : ℕ := p₁ * N + p₂ * K + P
    let Bs : ℕ := p₂ * N + p₁ * K + Q
    let γ₁ : ℝ := wgEvanFreq L k (N - 1) (K - 1)
    let γs : ℝ := wgEvanFreq L k (As - 1) (Bs - 1)
    1 ≤ K ∧ K ≤ N ∧ 3 * N ≤ 4 * K ∧ 1 ≤ As ∧ 1 ≤ Bs ∧
    k ^ 2 ≤ wgTransFreq L (N - 1) (K - 1) ^ 2 ∧
    k ^ 2 ≤ wgTransFreq L (As - 1) (Bs - 1) ^ 2 ∧
    (N : ℝ) * (Real.pi / L) ≤ γ₁ ∧ (m : ℝ) * (N : ℝ) * (Real.pi / L) ≤ γs ∧
    γ₁ ≤ γs ∧ γ₁ ≤ 2 * (N : ℝ) * (Real.pi / L) ∧
    γs ≤ 2 * (m : ℝ) * (N : ℝ) * (Real.pi / L) ∧
    wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (m : ℝ) * (N : ℝ) * (Real.pi / L) ∧
    |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))| ≤
      (Real.pi / L) * (16 * (m : ℝ) * (c + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) /
        Real.sqrt (N : ℝ) +
      (Real.pi / L) * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N : ℝ) := by
  intro c D K p₁ p₂ As Bs γ₁ γs
  have hc_nn : 0 ≤ c := evanRateC_nonneg L m P Q n
  have hD_le : (D : ℝ) ≤ c * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
  have hD_gt : c * Real.sqrt (N : ℝ) - 1 < (D : ℝ) := by
    have := Nat.lt_floor_add_one (c * Real.sqrt (N : ℝ)); dsimp only [D]; linarith
  obtain ⟨hK1, hKN, h3N, hA1, hB1, he1, heS, hγ1_lo, hγs_lo, hle, hγ1_hi, hγs_hi, hμs_hi⟩ :=
    evan_zeroFiller_basic_bounds hL hk hm hN16 hc_nn hc_le hPQ_le hRk_le rfl rfl hD_le rfl rfl rfl
  have hgap := evan_zeroFiller_rate_gap hL hk hm hN16 hc_le hPQ_le hRk_le rfl rfl hD_le hD_gt
    rfl rfl rfl hK1 hA1 hB1
  exact ⟨hK1, hKN, h3N, hA1, hB1, he1, heS, hγ1_lo, hγs_lo, hle, hγ1_hi, hγs_hi, hμs_hi, hgap⟩

/-- **Universal Transverse Sign-Gap Lemma (`m + 1` frequencies):**
For any `g : Fin m → ℕ` with `∀ i, K ≤ g i` and `3 * N ≤ 4 * K` (so `N ≤ 2 * K`), setting the
last frequency to `(∑ j, g j) + P`:
- The two canonical sign patterns `σ_res` (`+` on `< m`, `-` on `m`) and `σ_neg` (`-` on `< m`,
  `+` on `m`) sum to `-P` and `+P`, with products `-1` and `(-1)^m`;
- EVERY OTHER sign pattern `σ ∉ {σ_res, σ_neg}` satisfies `|∑ σ_i freq_i| ≥ N`! -/
lemma evan_transverse_sign_gap {m N K P : ℕ} (g : Fin m → ℕ)
    (hg_ge : ∀ i : Fin m, K ≤ g i) (h3N : 3 * N ≤ 4 * K) (hN1 : 1 ≤ N) :
    let freq : Fin (m + 1) → ℝ := fun i =>
      if h : i.1 < m then (g ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin m, g j) + P : ℕ) : ℝ)
    let σ_res : Fin (m + 1) → Bool := fun i => decide (i.1 < m)
    let σ_neg : Fin (m + 1) → Bool := fun i => decide (¬ (i.1 < m))
    (∑ i : Fin (m + 1), boolSign (σ_res i) * freq i = -(P : ℝ)) ∧
    (∑ i : Fin (m + 1), boolSign (σ_neg i) * freq i = (P : ℝ)) ∧
    (∏ i : Fin (m + 1), boolSign (σ_res i) = -1) ∧
    (∏ i : Fin (m + 1), boolSign (σ_neg i) = (-1 : ℝ) ^ m) ∧
    σ_res ≠ σ_neg ∧
    ∀ σ : Fin (m + 1) → Bool, σ ≠ σ_res → σ ≠ σ_neg →
      (N : ℝ) ≤ |∑ i : Fin (m + 1), boolSign (σ i) * freq i| := by
  intro freq σ_res σ_neg
  have hfreq_split : ∑ i ∈ Finset.univ.erase (Fin.last m), freq i = ∑ j : Fin m, (g j : ℝ) := by
    have h1 : ∑ i : Fin (m + 1), freq i =
        (∑ i ∈ Finset.univ.erase (Fin.last m), freq i) + freq (Fin.last m) :=
      (Finset.add_sum_erase Finset.univ freq (Finset.mem_univ _)).symm.trans (add_comm _ _)
    have h2 : ∑ i : Fin (m + 1), freq i = (∑ j : Fin m, (g j : ℝ)) + freq (Fin.last m) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [freq, Fin.val_castSucc]; simp [j.2]
    linarith
  have hlast : freq (Fin.last m) = (∑ j : Fin m, (g j : ℝ)) + (P : ℝ) := by
    dsimp only [freq]; simp [Nat.cast_sum]
  have hres_sum : ∑ i : Fin (m + 1), boolSign (σ_res i) * freq i = -(P : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
    have hL0 : boolSign (σ_res (Fin.last m)) * freq (Fin.last m) = -freq (Fin.last m) := by
      simp [σ_res, boolSign]
    have hrest : ∑ i ∈ Finset.univ.erase (Fin.last m), boolSign (σ_res i) * freq i =
        ∑ i ∈ Finset.univ.erase (Fin.last m), freq i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
      have hlt : i.1 < m := by have := i.2; have : i.1 ≠ m := fun h => hne (Fin.ext h); omega
      simp [σ_res, boolSign, hlt]
    rw [hL0, hrest, hfreq_split, hlast]; ring
  have hneg_eq : ∀ i : Fin (m + 1), boolSign (σ_neg i) = -boolSign (σ_res i) := fun i => by
    dsimp only [σ_neg, σ_res, boolSign]
    by_cases h : i.1 < m <;> simp [h]
  have hneg_sum : ∑ i : Fin (m + 1), boolSign (σ_neg i) * freq i = (P : ℝ) := by
    have h1 : ∑ i : Fin (m + 1), boolSign (σ_neg i) * freq i =
        -(∑ i : Fin (m + 1), boolSign (σ_res i) * freq i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hneg_eq i]; ring
    rw [h1, hres_sum, neg_neg]
  have hres_prod : ∏ i : Fin (m + 1), boolSign (σ_res i) = -1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
    have hL0 : boolSign (σ_res (Fin.last m)) = -1 := by simp [σ_res, boolSign]
    have hrest : ∏ i ∈ Finset.univ.erase (Fin.last m), boolSign (σ_res i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
        have hlt : i.1 < m := by have := i.2; have : i.1 ≠ m := fun h => hne (Fin.ext h); omega
        simp [σ_res, boolSign, hlt]
    rw [hL0, hrest, mul_one]
  have hneg_prod : ∏ i : Fin (m + 1), boolSign (σ_neg i) = (-1 : ℝ) ^ m := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
    have hL0 : boolSign (σ_neg (Fin.last m)) = 1 := by simp [σ_neg, boolSign]
    have hrest : ∏ i ∈ Finset.univ.erase (Fin.last m), boolSign (σ_neg i) = (-1 : ℝ) ^ m := by
      have hpc : ∏ i ∈ Finset.univ.erase (Fin.last m), boolSign (σ_neg i) =
          ∏ _i ∈ Finset.univ.erase (Fin.last m), (-1 : ℝ) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
          have hlt : i.1 < m := by have := i.2; have : i.1 ≠ m := fun h => hne (Fin.ext h); omega
          simp [σ_neg, boolSign, hlt]
      rw [hpc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      simp
    rw [hL0, hrest, one_mul]
  have hne_rn : σ_res ≠ σ_neg := fun h => by
    have := congrFun h (Fin.last m); simp [σ_res, σ_neg] at this
  refine ⟨hres_sum, hneg_sum, hres_prod, hneg_prod, hne_rn, ?_⟩
  intro σ hne_r hne_n
  have h2K : (N : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * K)
  have hfreq_ge_K : ∀ i ∈ Finset.univ.erase (Fin.last m), (K : ℝ) ≤ freq i := fun i hi => by
    have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
    have hlt : i.1 < m := by have := i.2; have : i.1 ≠ m := fun h => hne (Fin.ext h); omega
    dsimp only [freq]; simp only [hlt, ↓reduceDIte]; exact_mod_cast hg_ge ⟨i.1, hlt⟩
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  cases hσm : σ (Fin.last m)
  · have hex : ∃ j ∈ Finset.univ.erase (Fin.last m), σ j = false := by
      by_contra hall; push Not at hall
      apply hne_r; ext i
      by_cases hlt : i.1 < m
      · have hi_mem : i ∈ Finset.univ.erase (Fin.last m) :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
            Finset.mem_univ _⟩
        have ht : σ i = true := by
          cases hsi : σ i
          · exfalso; exact hall i hi_mem hsi
          · rfl
        simp [σ_res, hlt, ht]
      · have heq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
        subst heq; simp [σ_res, hσm]
    obtain ⟨j, hj_mem, hj_f⟩ := hex
    have hdiff : ∑ i : Fin (m + 1), boolSign (σ i) * freq i =
        (∑ i ∈ Finset.univ.erase (Fin.last m), (boolSign (σ i) - 1) * freq i) - (P : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m)), hσm]
      have hsf : boolSign false = -1 := rfl
      have hsub : ∑ i ∈ Finset.univ.erase (Fin.last m), (boolSign (σ i) - 1) * freq i =
          (∑ i ∈ Finset.univ.erase (Fin.last m), boolSign (σ i) * freq i) -
          (∑ i ∈ Finset.univ.erase (Fin.last m), freq i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsf, neg_one_mul, hlast, ← hfreq_split, hsub]; ring
    have hneg : ∑ i ∈ Finset.univ.erase (Fin.last m), (boolSign (σ i) - 1) * freq i ≤ -(N : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hj_term : (boolSign (σ j) - 1) * freq j ≤ -2 * (K : ℝ) := by
        rw [hj_f]; simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
        have := hfreq_ge_K j hj_mem; linarith
      have hrest_le : ∑ i ∈ (Finset.univ.erase (Fin.last m)).erase j,
          (boolSign (σ i) - 1) * freq i ≤ 0 :=
        Finset.sum_nonpos fun i hi => by
          have hf_nn : 0 ≤ freq i := le_trans (Nat.cast_nonneg K)
            (hfreq_ge_K i (Finset.mem_erase.mp hi).2)
          cases σ i <;> simp only [boolSign, Bool.false_eq_true, ↓reduceIte] <;>
            nlinarith only [hf_nn]
      linarith
    rw [hdiff, abs_of_neg (by linarith only [hneg, hN_pos, hP_nn])]
    linarith only [hneg, hN_pos, hP_nn]
  · have hex : ∃ j ∈ Finset.univ.erase (Fin.last m), σ j = true := by
      by_contra hall; push Not at hall
      apply hne_n; ext i
      by_cases hlt : i.1 < m
      · have hi_mem : i ∈ Finset.univ.erase (Fin.last m) :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
            Finset.mem_univ _⟩
        have hf : σ i = false := by
          cases hsi : σ i
          · rfl
          · exfalso; exact hall i hi_mem hsi
        simp [σ_neg, hlt, hf]
      · have heq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
        subst heq; simp [σ_neg, hσm]
    obtain ⟨j, hj_mem, hj_t⟩ := hex
    have hdiff : ∑ i : Fin (m + 1), boolSign (σ i) * freq i =
        (∑ i ∈ Finset.univ.erase (Fin.last m), (boolSign (σ i) + 1) * freq i) + (P : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last m)), hσm]
      have hst : boolSign true = 1 := rfl
      have hadd : ∑ i ∈ Finset.univ.erase (Fin.last m), (boolSign (σ i) + 1) * freq i =
          (∑ i ∈ Finset.univ.erase (Fin.last m), boolSign (σ i) * freq i) +
          (∑ i ∈ Finset.univ.erase (Fin.last m), freq i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hst, one_mul, hlast, ← hfreq_split, hadd]; ring
    have hpos : (N : ℝ) ≤ ∑ i ∈ Finset.univ.erase (Fin.last m), (boolSign (σ i) + 1) * freq i := by
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hj_term : 2 * (K : ℝ) ≤ (boolSign (σ j) + 1) * freq j := by
        rw [hj_t]; simp only [boolSign, ↓reduceIte]
        have := hfreq_ge_K j hj_mem; linarith
      have hrest_ge : 0 ≤ ∑ i ∈ (Finset.univ.erase (Fin.last m)).erase j,
          (boolSign (σ i) + 1) * freq i :=
        Finset.sum_nonneg fun i hi => by
          have hf_nn : 0 ≤ freq i := le_trans (Nat.cast_nonneg K)
            (hfreq_ge_K i (Finset.mem_erase.mp hi).2)
          cases σ i <;> simp only [boolSign, Bool.false_eq_true, ↓reduceIte] <;>
            nlinarith only [hf_nn]
      linarith
    rw [hdiff, abs_of_pos (by linarith only [hpos, hN_pos, hP_nn])]
    linarith only [hpos, hN_pos, hP_nn]

/-! #### Section 6.3: Rescaled Evanescent DtN Bound and Unweighted Laplace Moment Recovery -/

/-- Explicit prefactor for rescaled zero-filler `m`-mode evanescent DtN linearization. -/
noncomputable def dfhEvanLinConst (L M_a : ℝ) (N m : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 * m + 1) / (m.factorial : ℝ)) *
    ((1 + (m : ℝ) * (2 / L) * (4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1))) ^ m *
        (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) +
      L ^ 3 * (2 / L) * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * (2 / L)) ^ (m + 1))

lemma dfhEvanLinConst_nonneg {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N m : ℕ) :
    0 ≤ dfhEvanLinConst L M_a N m := by
  unfold dfhEvanLinConst
  have h1 := helmGreenPolyCoeff_nonneg L
  have h2 := helmErrPolyCoeff_nonneg (L := L) hMa N
  positivity

lemma wgTransFreq_comm (L : ℝ) (a b : ℕ) : wgTransFreq L a b = wgTransFreq L b a := by
  unfold wgTransFreq; ring_nf

lemma wgEvanFreq_comm (L k : ℝ) (a b : ℕ) : wgEvanFreq L k a b = wgEvanFreq L k b a := by
  unfold wgEvanFreq; rw [wgTransFreq_comm]

/-- **Rescaled Evanescent Multilinear DtN Bound:**
Rescales `f i = exp(-γ₁ L) * topFaceHelmEvan` and `f₀ = exp(-γs L) * botFaceHelmEvan` so that BOTH
have uniform `O(2 / L)` sup-norm independent of `N_idx`, giving single-exponential
`exp((2 (m + 1) π + 1) N_idx)` amplification and polynomial `(1 + k)^(2 m)` wavenumber growth! -/
lemma dfHelm_multilinear_evan_bound
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N m N_idx : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) (hN1 : 1 ≤ N_idx)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {n₁ n₂ : Fin m → ℕ} {m₁ m₂ : ℕ} {γ₁ : ℝ}
    (hγ1_eq : ∀ i : Fin m, wgEvanFreq L k (n₁ i) (n₂ i) = γ₁)
    (hγ1_le : γ₁ ≤ 2 * (N_idx : ℝ) * (Real.pi / L))
    (hevan_f : ∀ i : Fin m, k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2)
    (hevan_0 : k ^ 2 ≤ wgTransFreq L m₁ m₂ ^ 2)
    (hμ0_le : wgTransFreq L m₁ m₂ ≤ 2 * (m : ℝ) * (N_idx : ℝ) * (Real.pi / L)) :
    (2 : ℝ) ^ (m + 1) * Real.exp (-wgEvanFreq L k m₁ m₂ * L) *
      |∫ x in boxSetND b3 L, (a m x - b m x) * botFaceHelmEvan L k m₁ m₂ x *
        ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x| ≤
      dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
        Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
        δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  have hk_nn : 0 ≤ k := hk.1.le
  have h1k : (1 : ℝ) ≤ 1 + k := by linarith
  have h1k2 : (1 : ℝ) ≤ (1 + k) ^ 2 := by nlinarith only [h1k]
  set γs : ℝ := wgEvanFreq L k m₁ m₂
  have hγ1_nn : 0 ≤ γ₁ := by
    have i0 : Fin m := ⟨0, by omega⟩
    rw [← hγ1_eq i0]; exact Real.sqrt_nonneg _
  set B : ℝ := 2 / L
  set H₀ : ℝ := (4 * Real.sqrt L) * (1 + 2 * (m : ℝ) * (Real.pi / L)) * (N_idx : ℝ)
  let f : Fin m → R3 → ℝ := fun i x => Real.exp (-γ₁ * L) * topFaceHelmEvan L k (n₁ i) (n₂ i) x
  let f₀ : R3 → ℝ := fun x => Real.exp (-γs * L) * botFaceHelmEvan L k m₁ m₂ x
  have hf_cd : ∀ i, ContDiff ℝ 2 (f i) := fun i =>
    contDiff_const.mul (contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i))
  have hf0_cd : ContDiff ℝ 2 f₀ := contDiff_const.mul (contDiff_botFaceHelmEvan L k m₁ m₂)
  have hf_top : ∀ i, VanishesOffTopFace L (f i) := fun i x hx => by
    dsimp only [f]
    rw [topFaceHelmEvan_vanishesOffTopFace (k := k) hL (n₁ i) (n₂ i) x hx, mul_zero]
  have hf0_bot : VanishesOffBotFace L f₀ := fun x hx => by
    dsimp only [f₀]; rw [botFaceHelmEvan_vanishesOffBotFace (k := k) hL m₁ m₂ x hx, mul_zero]
  have hhelm_smul : ∀ (c : ℝ) {u : R3 → ℝ}, ContDiff ℝ 2 u → ∀ x,
      helmOpR k (fun y => c * u y) x = c * helmOpR k u x := fun c u hu x => by
    have hdir : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun z => c * u z)) x =
        c * dirDerivR b3 j (dirDerivR b3 j u) x := fun j => by
      have hd1 : dirDerivR b3 j (fun z => c * u z) = fun z => c * dirDerivR b3 j u z := by
        ext z; unfold dirDerivR
        have hfd := (hu.differentiable (by norm_num) z).hasFDerivAt.const_mul c
        rw [hfd.fderiv]; simp
      rw [hd1]
      have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j u) := by
        unfold dirDerivR
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp (hu.fderiv_right (by norm_num))
      have hfd2 := (hcd1.differentiable (by norm_num) x).hasFDerivAt.const_mul c
      change (fderiv ℝ (fun z => c * dirDerivR b3 j u z) x) (b3 j) = _
      rw [hfd2.fderiv]; simp [dirDerivR]
    unfold helmOpR laplacianR
    simp_rw [hdir, ← Finset.mul_sum]; ring
  have hf_helm : ∀ i, ∀ x ∈ closedBox3 L, helmOpR k (f i) x = 0 := fun i x _ => by
    dsimp only [f]; rw [hhelm_smul _ (contDiff_topFaceHelmEvan L k (n₁ i) (n₂ i)),
      helmOpR_topFaceHelmEvan_eq_zero (hevan_f i) x, mul_zero]
  have hf0_helm : ∀ x ∈ closedBox3 L, helmOpR k f₀ x = 0 := fun x _ => by
    dsimp only [f₀]; rw [hhelm_smul _ (contDiff_botFaceHelmEvan L k m₁ m₂),
      helmOpR_botFaceHelmEvan_eq_zero hevan_0 x, mul_zero]
  have hf_b : ∀ i, ∀ x ∈ closedBox3 L, |f i x| ≤ B := fun i x hx => by
    dsimp only [f, B]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_topFaceHelmEvan_le (k := k) hL (n₁ i) (n₂ i) hx
    rw [hγ1_eq i] at h1
    calc Real.exp (-γ₁ * L) * |topFaceHelmEvan L k (n₁ i) (n₂ i) x|
        ≤ Real.exp (-γ₁ * L) * ((2 / L) * Real.exp (γ₁ * L)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (2 / L) * (Real.exp (-γ₁ * L) * Real.exp (γ₁ * L)) := by ring
      _ = 2 / L := by rw [← Real.exp_add, show -γ₁ * L + γ₁ * L = 0 by ring, Real.exp_zero, mul_one]
  have hf0_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B := fun x hx => by
    dsimp only [f₀, B]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_botFaceHelmEvan_le (k := k) hL m₁ m₂ hx
    calc Real.exp (-γs * L) * |botFaceHelmEvan L k m₁ m₂ x|
        ≤ Real.exp (-γs * L) * ((2 / L) * Real.exp (γs * L)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (2 / L) * (Real.exp (-γs * L) * Real.exp (γs * L)) := by ring
      _ = 2 / L := by rw [← Real.exp_add, show -γs * L + γs * L = 0 by ring, Real.exp_zero, mul_one]
  have hf0_H1 : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ ≤ H₀ := by
    have hsc : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ =
        Real.exp (-γs * L) * ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
          ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖ := by
      have hsq1 := norm_embH1_sq_eq hL (hf0_cd.of_le (by norm_num))
      have hsq2 := norm_embH1_sq_eq hL ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))
      have hd : ∀ j : Fin 3, ∀ x : R3, dirDerivR b3 j f₀ x =
          Real.exp (-γs * L) * dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x := fun j x => by
        unfold dirDerivR; dsimp only [f₀]
        have hfd := ((contDiff_botFaceHelmEvan L k m₁ m₂).differentiable
          (by norm_num) x).hasFDerivAt.const_mul (Real.exp (-γs * L))
        rw [hfd.fderiv]; simp
      have hsq_eq : ‖embH1 L hL f₀ (hf0_cd.of_le (by norm_num))‖ ^ 2 =
          (Real.exp (-γs * L) * ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
            ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖) ^ 2 := by
        rw [hsq1, mul_pow, hsq2, mul_add]
        have ht1 : (∫ x in boxSetND b3 L, f₀ x ^ 2) =
            Real.exp (-γs * L) ^ 2 * ∫ x in boxSetND b3 L, botFaceHelmEvan L k m₁ m₂ x ^ 2 := by
          rw [← integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
            dsimp only [f₀]; rw [mul_pow])
        have ht2 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 j f₀ x ^ 2) =
            Real.exp (-γs * L) ^ 2 *
              ∑ j : Fin 3, ∫ x in boxSetND b3 L,
                dirDerivR b3 j (botFaceHelmEvan L k m₁ m₂) x ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_const_mul]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
            dsimp only; rw [hd j x, mul_pow])
        rw [ht1, ht2]
      have hsqrt := congrArg Real.sqrt hsq_eq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    rw [hsc]
    have hnb := norm_embH1_botFaceHelmEvan_le hL hevan_0
    have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
    have hμ_bd : 1 + wgTransFreq L m₁ m₂ ≤ (1 + 2 * (m : ℝ) * (Real.pi / L)) * (N_idx : ℝ) := by
      have : 1 + wgTransFreq L m₁ m₂ ≤ 1 + 2 * (m : ℝ) * (N_idx : ℝ) * (Real.pi / L) := by
        linarith
      nlinarith only [this, hN_ge1, show 2 * (m : ℝ) * (N_idx : ℝ) * (Real.pi / L) =
        (2 * (m : ℝ) * (Real.pi / L)) * (N_idx : ℝ) by ring]
    calc Real.exp (-γs * L) * ‖embH1 L hL (botFaceHelmEvan L k m₁ m₂)
            ((contDiff_botFaceHelmEvan L k m₁ m₂).of_le (by norm_num))‖
        ≤ Real.exp (-γs * L) * ((4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) *
            Real.exp (γs * L)) := mul_le_mul_of_nonneg_left hnb (Real.exp_pos _).le
      _ = (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) *
            (Real.exp (-γs * L) * Real.exp (γs * L)) := by ring
      _ = (4 * Real.sqrt L) * (1 + wgTransFreq L m₁ m₂) := by
            rw [← Real.exp_add, show -γs * L + γs * L = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (4 * Real.sqrt L) * ((1 + 2 * (m : ℝ) * (Real.pi / L)) * (N_idx : ℝ)) :=
            mul_le_mul_of_nonneg_left hμ_bd (by positivity)
      _ = H₀ := by dsimp only [H₀]; ring
  have hbase := dfHelm_multilinear_bound_of_DtN hL hk hMa hδ_pos hδ_le1
    (B := B) (H₀ := H₀) (by dsimp only [B]; positivity) (by dsimp only [H₀]; positivity)
    hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN hf_cd hf0_cd hf_top hf0_bot
    hf_helm hf0_helm hf_b hf0_b hf0_H1
  -- Pull out `Real.exp (-γs * L) * Real.exp (-γ₁ * L) ^ m` from the integral on the LHS:
  have hpull : (∫ x in boxSetND b3 L, (a m x - b m x) * f₀ x * ∏ i : Fin m, f i x) =
      Real.exp (-γs * L) * Real.exp (-γ₁ * L) ^ m *
        ∫ x in boxSetND b3 L, (a m x - b m x) * botFaceHelmEvan L k m₁ m₂ x *
          ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [f, f₀]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hpull, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos (Real.exp_pos _) m)]
    at hbase
  -- Multiply both sides by `2^(m + 1) * exp(m * γ₁ * L)`!
  have hcancel : Real.exp ((m : ℝ) * γ₁ * L) * Real.exp (-γ₁ * L) ^ m = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, show (m : ℝ) * γ₁ * L + (m : ℝ) * (-γ₁ * L) = 0 by ring,
      Real.exp_zero]
  have hstep := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ (2 : ℝ) ^ (m + 1) * Real.exp ((m : ℝ) * γ₁ * L) by positivity)
  have hlhs_eq : (2 : ℝ) ^ (m + 1) * Real.exp ((m : ℝ) * γ₁ * L) *
      (Real.exp (-γs * L) * Real.exp (-γ₁ * L) ^ m *
        |∫ x in boxSetND b3 L, (a m x - b m x) * botFaceHelmEvan L k m₁ m₂ x *
          ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x|) =
      (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        |∫ x in boxSetND b3 L, (a m x - b m x) * botFaceHelmEvan L k m₁ m₂ x *
          ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x| := by
    calc _ = (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          (Real.exp ((m : ℝ) * γ₁ * L) * Real.exp (-γ₁ * L) ^ m) *
          |∫ x in boxSetND b3 L, (a m x - b m x) * botFaceHelmEvan L k m₁ m₂ x *
            ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x| := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hlhs_eq] at hstep
  refine hstep.trans ?_
  -- Absorb `(1 + k)^(2 m)` and `N_idx ≤ exp(N_idx)` and `exp(m * γ₁ * L) ≤ exp(2 m π N_idx)`:
  have hinv := helmPolyRadius_inv_le_poly hL hMa hk_nn N
  have herr := helmErrConst_le_poly hL hMa hk_nn N
  set P_R : ℝ := 4 * ((N : ℝ) + 1) ^ 2 * (helmGreenPolyCoeff L * M_a + 1)
  have hPR_nn : 0 ≤ P_R := by have := helmGreenPolyCoeff_nonneg L; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hterm1 : (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ^ m * H₀ ≤
      (1 + k) ^ (2 * m) * ((1 + (m : ℝ) * B * P_R) ^ m *
        (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L)))) * Real.exp (N_idx : ℝ) := by
    have hD_le : 1 + (m : ℝ) * B / helmPolyRadius L M_a N k ≤
        (1 + (m : ℝ) * B * P_R) * (1 + k) ^ 2 := by
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ (m : ℝ) * B by positivity)
      nlinarith only [hmul, h1k, hPR_nn, hB_pos, hm_ge2]
    have hpow1 : (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ^ m ≤
        (1 + k) ^ (2 * m) * (1 + (m : ℝ) * B * P_R) ^ m := by
      have hp := pow_le_pow_left₀
        (by have := helmPolyRadius_pos (L := L) hMa hk_nn N; positivity) hD_le m
      rw [mul_pow, ← pow_mul] at hp
      exact hp.trans_eq (mul_comm _ _)
    have hN_exp : (N_idx : ℝ) ≤ Real.exp (N_idx : ℝ) := by
      linarith only [Real.add_one_le_exp (N_idx : ℝ)]
    have hH0_le : H₀ ≤ (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) *
        Real.exp (N_idx : ℝ) :=
      mul_le_mul_of_nonneg_left hN_exp (by positivity)
    calc (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ^ m * H₀
        ≤ ((1 + k) ^ (2 * m) * (1 + (m : ℝ) * B * P_R) ^ m) *
          ((4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) * Real.exp (N_idx : ℝ)) :=
          mul_le_mul hpow1 hH0_le (by dsimp only [H₀]; positivity) (by positivity)
      _ = _ := by ring
  have hterm2 : L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) ≤
      (1 + k) ^ (2 * m) *
        (L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
        Real.exp (N_idx : ℝ) := by
    have h1k2m : (1 + k) ^ 2 ≤ (1 + k) ^ (2 * m) := pow_le_pow_right₀ h1k (by omega)
    have hE_le : helmErrConst L M_a N k ≤ helmErrPolyCoeff L M_a N * (1 + k) ^ (2 * m) :=
      herr.trans (mul_le_mul_of_nonneg_left h1k2m (helmErrPolyCoeff_nonneg hMa N))
    have hexp1 : (1 : ℝ) ≤ Real.exp (N_idx : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    calc L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)
        ≤ L ^ 3 * B * (helmErrPolyCoeff L M_a N * (1 + k) ^ (2 * m)) *
            (2 * (m : ℝ) * B) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hE_le (by positivity)) (by positivity)
      _ = (1 + k) ^ (2 * m) *
            (L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) := by ring
      _ ≤ (1 + k) ^ (2 * m) *
            (L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
            Real.exp (N_idx : ℝ) :=
          le_mul_of_one_le_right
            (by have := helmErrPolyCoeff_nonneg (L := L) hMa N; positivity) hexp1
  have hexp_comb : Real.exp ((m : ℝ) * γ₁ * L) * Real.exp (N_idx : ℝ) ≤
      Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h1 : γ₁ * L ≤ 2 * (N_idx : ℝ) * Real.pi := by
      have := mul_le_mul_of_nonneg_right hγ1_le hL.le
      calc γ₁ * L ≤ 2 * (N_idx : ℝ) * (Real.pi / L) * L := this
        _ = 2 * (N_idx : ℝ) * Real.pi := by field_simp [hL.ne']
    have h2 : (m : ℝ) * γ₁ * L ≤ 2 * (m : ℝ) * Real.pi * (N_idx : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
      linarith only [this,
        show (m : ℝ) * (γ₁ * L) = (m : ℝ) * γ₁ * L by ring,
        show (m : ℝ) * (2 * (N_idx : ℝ) * Real.pi) = 2 * (m : ℝ) * Real.pi * (N_idx : ℝ) by ring]
    have h3 : (0 : ℝ) ≤ 2 * Real.pi * (N_idx : ℝ) := by positivity
    linarith only [h2, h3,
      show (2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ) =
        2 * (m : ℝ) * Real.pi * (N_idx : ℝ) + 2 * Real.pi * (N_idx : ℝ) + (N_idx : ℝ) by ring]
  have h2pow : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hsum_bd : (1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ^ m * H₀ +
      L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1) ≤
      ((1 + (m : ℝ) * B * P_R) ^ m *
          (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) +
        L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
        (1 + k) ^ (2 * m) * Real.exp (N_idx : ℝ) := by
    linarith only [hterm1, hterm2,
      show ((1 + (m : ℝ) * B * P_R) ^ m *
            (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) +
          L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
          (1 + k) ^ (2 * m) * Real.exp (N_idx : ℝ) =
        (1 + k) ^ (2 * m) * ((1 + (m : ℝ) * B * P_R) ^ m *
            (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L)))) * Real.exp (N_idx : ℝ) +
        (1 + k) ^ (2 * m) *
          (L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
          Real.exp (N_idx : ℝ) by ring]
  have hC_nn : 0 ≤ (1 + (m : ℝ) * B * P_R) ^ m *
      (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) +
      L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1) := by
    have := helmErrPolyCoeff_nonneg (L := L) hMa N; positivity
  calc (2 : ℝ) ^ (m + 1) * Real.exp ((m : ℝ) * γ₁ * L) *
        ((2 : ℝ) ^ m / (m.factorial : ℝ) *
          ((1 + (m : ℝ) * B / helmPolyRadius L M_a N k) ^ m * H₀ +
            L ^ 3 * B * helmErrConst L M_a N k * (2 * (m : ℝ) * B) ^ (m + 1)) *
          δ ^ ((1 : ℝ) / ((m : ℝ) + 1)))
      ≤ (2 : ℝ) ^ (m + 1) * Real.exp ((m : ℝ) * γ₁ * L) *
        ((2 : ℝ) ^ m / (m.factorial : ℝ) *
          (((1 + (m : ℝ) * B * P_R) ^ m *
              (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) +
            L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
            (1 + k) ^ (2 * m) * Real.exp (N_idx : ℝ)) *
          δ ^ ((1 : ℝ) / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_bd (by positivity)) (by positivity))
          (by positivity)
    _ = ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m) / (m.factorial : ℝ) *
          ((1 + (m : ℝ) * B * P_R) ^ m *
              (4 * Real.sqrt L * (1 + 2 * (m : ℝ) * (Real.pi / L))) +
            L ^ 3 * B * helmErrPolyCoeff L M_a N * (2 * (m : ℝ) * B) ^ (m + 1)) *
          (1 + k) ^ (2 * m) * (Real.exp ((m : ℝ) * γ₁ * L) * Real.exp (N_idx : ℝ)) *
          δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by ring
    _ = dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
          (Real.exp ((m : ℝ) * γ₁ * L) * Real.exp (N_idx : ℝ)) *
          δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
        rw [h2pow]; unfold dfhEvanLinConst; dsimp only [B, P_R]
    _ ≤ dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
          Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
          δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_comb
            (mul_nonneg (dfhEvanLinConst_nonneg hL hMa N m) (by positivity)))
          (by positivity)

/-- Pointwise factorization of the zero-filler evanescent integrand into axial `sinh` product
times `H₁(x 1) * H₂(x 2)`. -/
lemma evan_zeroFiller_integrand_eq {L k : ℝ} {m N_idx K P Q : ℕ}
    (hL : 0 < L) (_hK1 : 1 ≤ K) (hAs1 : 1 ≤ (m + 1) / 2 * N_idx + m / 2 * K + P)
    (hBs1 : 1 ≤ m / 2 * N_idx + (m + 1) / 2 * K + Q) (_hN1 : 1 ≤ N_idx) (x : R3) :
    let p₁ : ℕ := (m + 1) / 2
    let p₂ : ℕ := m / 2
    let As : ℕ := p₁ * N_idx + p₂ * K + P
    let Bs : ℕ := p₂ * N_idx + p₁ * K + Q
    let n₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx - 1 else K - 1
    let n₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K - 1 else N_idx - 1
    let γ₁ : ℝ := wgEvanFreq L k (N_idx - 1) (K - 1)
    let γs : ℝ := wgEvanFreq L k (As - 1) (Bs - 1)
    (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      (botFaceHelmEvan L k (As - 1) (Bs - 1) x *
        ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
    (2 / L) ^ (m + 1) *
      ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ m) *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L))) := by
  intro p₁ p₂ As Bs n₁ n₂ γ₁ γs
  have hγ_i : ∀ i : Fin m, wgEvanFreq L k (n₁ i) (n₂ i) = γ₁ := fun i => by
    dsimp only [n₁, n₂, γ₁]; split_ifs
    · rfl
    · exact wgEvanFreq_comm L k (K - 1) (N_idx - 1)
  have hAs_c : (((As - 1 : ℕ) : ℝ) + 1) = (As : ℝ) := by
    have : As - 1 + 1 = As := by dsimp only [As, p₁, p₂]; omega
    exact_mod_cast this
  have hBs_c : (((Bs - 1 : ℕ) : ℝ) + 1) = (Bs : ℝ) := by
    have : Bs - 1 + 1 = Bs := by dsimp only [Bs, p₁, p₂]; omega
    exact_mod_cast this
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hbot : botFaceHelmEvan L k (As - 1) (Bs - 1) x =
      (2 / L) * Real.sinh (γs * (L / 2 - x 0)) *
        Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) := by
    unfold botFaceHelmEvan dirSine1D; rw [hAs_c, hBs_c]
    calc Real.sinh (γs * (L / 2 - x 0)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.sinh (γs * (L / 2 - x 0)) *
          Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) := by ring
      _ = _ := by rw [hsq]
  have htop : ∀ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x =
      (2 / L) * Real.sinh (γ₁ * (x 0 + L / 2)) *
        (Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L)) := fun i => by
    unfold topFaceHelmEvan dirSine1D; rw [hγ_i i]; push_cast
    calc Real.sinh (γ₁ * (x 0 + L / 2)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((n₁ i : ℝ) + 1) * (x 1 + L / 2) / L)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((n₂ i : ℝ) + 1) * (x 2 + L / 2) / L))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.sinh (γ₁ * (x 0 + L / 2)) *
          (Real.sin (Real.pi * ((n₁ i : ℝ) + 1) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * ((n₂ i : ℝ) + 1) * (x 2 + L / 2) / L)) := by ring
      _ = _ := by rw [hsq]
  have hprod : ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x =
      (2 / L) ^ m * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m *
        ((∏ i : Fin m, Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L)) *
          (∏ i : Fin m, Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L))) := by
    have hpc : ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x =
        ∏ i : Fin m, ((2 / L) * Real.sinh (γ₁ * (x 0 + L / 2))) *
          (Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L)) :=
      Finset.prod_congr rfl fun i _ => htop i
    rw [hpc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_pow, Finset.prod_mul_distrib]
  rw [hbot, hprod, pow_succ]; ring

/-- 3D box integral bound for replacing the axial `sinh` kernel by `exp(r * (x 0 + L / 2))`,
for any continuous `G` with `|G| ≤ M_G` and continuous `H` with `|H| ≤ 1` (ZERO `C¹` needed!). -/
private lemma abs_boxIntegral_evan_axial_replace_le {L γ₁ γs r R M_G : ℝ} {m : ℕ}
    (hL : 0 < L) (hγ1 : 0 < γ₁) (hγs : 0 < γs) (hm : 1 ≤ m)
    (hr : r ≤ R) (hR : 0 ≤ R) (hMG : 0 ≤ M_G)
    {G H : R3 → ℝ} (hG_c : Continuous G) (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hH_c : Continuous H) (hH_b : ∀ x : R3, |H x| ≤ 1) :
    |(∫ x in boxSetND b3 L, G x *
        ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * H x) -
      (∫ x in boxSetND b3 L, G x * Real.exp (r * (x 0 + L / 2)) * H x)| ≤
      M_G * L ^ 2 *
        (L ^ 2 * |(m : ℝ) * γ₁ - γs - r| + (m : ℝ) / (2 * γ₁) + 1 / (2 * γs)) *
        Real.exp ((R + |(m : ℝ) * γ₁ - γs - r|) * L) := by
  let ker : ℝ → ℝ := fun t =>
    (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      Real.sinh (γ₁ * (t + L / 2)) ^ m * Real.sinh (γs * (L / 2 - t)) -
    Real.exp (r * (t + L / 2))
  have hker_c : Continuous ker := by dsimp only [ker]; fun_prop
  have h1c : Continuous (fun x : R3 => G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * H x) := by
    have h0 : Continuous (fun x : R3 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    fun_prop
  have h2c : Continuous (fun x : R3 => G x * Real.exp (r * (x 0 + L / 2)) * H x) :=
    (hG_c.mul (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))).mul hH_c
  have hsub : (∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * H x) -
      (∫ x in boxSetND b3 L, G x * Real.exp (r * (x 0 + L / 2)) * H x) =
      ∫ x in boxSetND b3 L, G x * ker (x 0) * H x := by
    rw [← integral_sub (integrableOn_boxSetND_of_continuousR b3 L h1c)
      (integrableOn_boxSetND_of_continuousR b3 L h2c)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only [ker]; ring)
  rw [hsub]
  have hcont : Continuous (fun x : R3 => G x * ker (x 0) * H x) :=
    (hG_c.mul (hker_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul hH_c
  have h1 : |∫ x in boxSetND b3 L, G x * ker (x 0) * H x| ≤
      ∫ x in boxSetND b3 L, M_G * |ker (x 0)| := by
    have hnorm : |∫ x in boxSetND b3 L, G x * ker (x 0) * H x| ≤
        ∫ x in boxSetND b3 L, |G x * ker (x 0) * H x| := by
      simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (f := fun x : R3 => G x * ker (x 0) * H x) (μ := volume.restrict (boxSetND b3 L))
    refine hnorm.trans (MeasureTheory.setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hcont.abs)
      (integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (hker_c.abs.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)))
      (measurableSet_boxSetND b3 L) fun x hx => ?_)
    have hxcl := dfh_boxSetND_subset_closedBox3 hx
    rw [abs_mul, abs_mul]
    calc |G x| * |ker (x 0)| * |H x|
        ≤ M_G * |ker (x 0)| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hG_b x hxcl) (abs_nonneg _))
            (hH_b x) (abs_nonneg _) (by positivity)
      _ = M_G * |ker (x 0)| := mul_one _
  have h2 : ∫ x in boxSetND b3 L, M_G * |ker (x 0)| =
      M_G * L ^ 2 * ∫ t in (-L / 2)..(L / 2), |ker t| := by
    rw [integral_const_mul]
    have hprod := boxIntegral_sep3 hL (f0 := fun t => |ker t|) (f1 := fun _ => (1 : ℝ))
      (f2 := fun _ => (1 : ℝ))
    have hrew : (∫ x in boxSetND b3 L, |ker (x 0)|) =
        ∫ x in boxSetND b3 L, |ker (x 0)| * 1 * 1 := by simp
    rw [hrew, hprod]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show L / 2 - -L / 2 = L by ring]
    ring
  refine h1.trans ?_
  rw [h2]
  exact (mul_le_mul_of_nonneg_left
    (integral_abs_evan_sinh_kernel_sub_exp_le hL hγ1 hγs hm hr hR) (by positivity)).trans_eq
    (by ring)

/-- **Shared Transverse Peeling Step (Even `m = 2 * d`, Sine Product):**
Peels `∏_{i : Fin (2 * d + 1)} sin(π freq_i (x j + L/2) / L)` along coordinate `j ∈ {1, 2}`
into the single resonant `sin(π P (x j + L/2) / L)` mode plus `O(2^(2d) * E_ibp)` IBP error! -/
private lemma evan_transverse_peel_sin {L M_G M_dG M_H : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H)
    {d N_idx K P : ℕ} (h3N : 3 * N_idx ≤ 4 * K) (hN1 : 1 ≤ N_idx)
    (j : Fin 3) (g : Fin (2 * d) → ℕ) (hg_ge : ∀ i : Fin (2 * d), K ≤ g i)
    {G H : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG)
    (hH_c : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 j t y) = H (boxPoint b3 j 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H) :
    let As : ℕ := (∑ i : Fin (2 * d), g i) + P
    |∫ x in boxSetND b3 L, G x * H x * Real.sin (Real.pi * (P : ℝ) * (x j + L / 2) / L)| ≤
      (2 : ℝ) ^ (2 * d) *
        (|∫ x in boxSetND b3 L, G x * H x *
          (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
            ∏ i : Fin (2 * d), Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))| +
          L ^ 3 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ))) := by
  intro As
  let m : ℕ := 2 * d
  set E_ibp : ℝ := L ^ 3 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ))
  have hEibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
  set freq : Fin (m + 1) → ℝ := fun i =>
    if h : i.1 < m then (g ⟨i.1, h⟩ : ℝ) else (As : ℝ)
  have hgap := evan_transverse_sign_gap (m := 2 * d) g hg_ge h3N hN1 (P := P)
  obtain ⟨hsum_res, hsum_neg, hprod_res, hprod_neg, hne_rn, hspur⟩ := hgap
  set σ_res : Fin (m + 1) → Bool := fun i => decide (i.1 < m)
  set σ_neg : Fin (m + 1) → Bool := fun i => decide (¬ (i.1 < m))
  set Ω : (Fin (m + 1) → Bool) → ℝ := fun σ => ∑ i : Fin (m + 1), boolSign (σ i) * freq i
  let T : (Fin (m + 1) → Bool) → R3 → ℝ := fun σ x =>
    (∏ i : Fin (m + 1), boolSign (σ i)) *
      (G x * H x * Real.sin (Real.pi * Ω σ * (x j + L / 2) / L))
  have hprod_eq : ∀ x : R3,
      Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool,
        (∏ i : Fin (m + 1), boolSign (σ i)) * Real.sin (Real.pi * Ω σ * (x j + L / 2) / L) := by
    intro x
    have h1 := prod_sin_odd_eq d (fun i : Fin (2 * d + 1) =>
      Real.pi * freq i * (x j + L / 2) / L)
    have hprod_f : ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * freq i * (x j + L / 2) / L) =
        Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin (2 * d), Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L) := by
      rw [Fin.prod_univ_castSucc]
      have hlast : freq (Fin.last (2 * d)) = (As : ℝ) := by dsimp only [freq, m]; simp
      have hcast : ∀ i : Fin (2 * d), freq (Fin.castSucc i) = (g i : ℝ) := fun i => by
        dsimp only [freq, m]; simp [i.2]
      rw [hlast, Finset.prod_congr rfl fun i _ => by rw [hcast i], mul_comm]
    have harg : ∀ σ : Fin (2 * d + 1) → Bool,
        (∑ i : Fin (2 * d + 1), boolSign (σ i) * (Real.pi * freq i * (x j + L / 2) / L)) =
        Real.pi * Ω σ * (x j + L / 2) / L := fun σ => by
      dsimp only [Ω]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [harg] at h1
    rw [← hprod_f, h1]
  have hiT : ∀ σ ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)),
      IntegrableOn (T σ) (boxSetND b3 L) volume := fun σ _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul ((hG_cd1.continuous.mul hH_c).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const)).div_const L))))
  have hsplit : (∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))) =
      ((-1 : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool,
        ∫ x in boxSetND b3 L, T σ x := by
    have hpt : ∀ x : R3, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L)) =
        ((-1 : ℝ) ^ d / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool, T σ x := fun x => by
      rw [hprod_eq x, mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun σ _ => by dsimp only [T]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := T) hiT]
  set I_tgt : ℝ := ∫ x in boxSetND b3 L, G x * H x *
    Real.sin (Real.pi * (P : ℝ) * (x j + L / 2) / L)
  have hTres : (∫ x in boxSetND b3 L, T σ_res x) = I_tgt := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [T]; rw [hprod_res]
    have hΩ : Ω σ_res = -(P : ℝ) := hsum_res
    rw [hΩ, show Real.pi * -(P : ℝ) * (x j + L / 2) / L =
      -(Real.pi * (P : ℝ) * (x j + L / 2) / L) by ring, Real.sin_neg]; ring
  have hTneg : (∫ x in boxSetND b3 L, T σ_neg x) = I_tgt := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [T]; rw [hprod_neg]
    have hpow : (-1 : ℝ) ^ m = 1 := by dsimp only [m]; rw [pow_mul]; norm_num
    have hΩ : Ω σ_neg = (P : ℝ) := hsum_neg
    rw [hpow, hΩ, one_mul]
  set S_sp : Finset (Fin (m + 1) → Bool) := (Finset.univ.erase σ_res).erase σ_neg
  have hneg_mem : σ_neg ∈ Finset.univ.erase σ_res :=
    Finset.mem_erase.mpr ⟨hne_rn.symm, Finset.mem_univ _⟩
  have hsum_sp : ∑ σ : Fin (m + 1) → Bool, (∫ x in boxSetND b3 L, T σ x) =
      2 * I_tgt + ∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ_res),
      ← Finset.add_sum_erase _ _ hneg_mem, hTres, hTneg]
    ring
  have hsp_bd : ∀ σ ∈ S_sp, |∫ x in boxSetND b3 L, T σ x| ≤ E_ibp := fun σ hσ => by
    have hne_n : σ ≠ σ_neg := (Finset.mem_erase.mp hσ).1
    have hne_r : σ ≠ σ_res := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1
    have hprod_abs : |∏ i : Fin (m + 1), boolSign (σ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    dsimp only [T]; rw [integral_const_mul, abs_mul, hprod_abs, one_mul]
    have hΩ_ge : (N_idx : ℝ) ≤ |Ω σ| := hspur σ hne_r hne_n
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
    have hω_ge : Real.pi * (N_idx : ℝ) / L ≤ |Real.pi * Ω σ / L| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_ge Real.pi_pos.le) hL.le
    have hω_ne : Real.pi * Ω σ / L ≠ 0 := by
      have : (0 : ℝ) < |Real.pi * Ω σ / L| := lt_of_lt_of_le (by positivity) hω_ge
      exact abs_pos.mp this
    have hrew : (∫ x in boxSetND b3 L, G x * H x * Real.sin (Real.pi * Ω σ * (x j + L / 2) / L)) =
        ∫ x in boxSetND b3 L, G x * H x *
          Real.sin ((Real.pi * Ω σ / L) * (x j + L / 2) + 0) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [add_zero]; congr 2; ring)
    rw [hrew]
    have hibp := abs_boxIntegral_mul_sin_coord_le hL hMG hMdG hMH hω_ne j hG_cd1 hH_c hH_indep
      hH_b hG_b hdG_b (φ := 0)
    refine hibp.trans ?_
    calc L ^ 2 * M_H * (2 * M_G + L * M_dG) / |Real.pi * Ω σ / L|
        ≤ L ^ 2 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ) / L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hω_ge
      _ = E_ibp := by dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']
  have hsp_sum : |∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x| ≤ (2 : ℝ) ^ (m + 1) * E_ibp := by
    have hcard : (S_sp.card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have h1 : S_sp.card ≤ Fintype.card (Fin (m + 1) → Bool) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin (m + 1) → Bool) = 2 ^ (m + 1) := by simp
      rw [h2] at h1; exact_mod_cast h1
    calc _ ≤ ∑ σ ∈ S_sp, |∫ x in boxSetND b3 L, T σ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ S_sp, E_ibp := Finset.sum_le_sum hsp_bd
      _ = (S_sp.card : ℝ) * E_ibp := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (m + 1) * E_ibp := mul_le_mul_of_nonneg_right hcard hEibp_nn
  have htot : |2 * I_tgt + ∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x| =
      (2 : ℝ) ^ (m + 1) * |∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))| := by
    rw [hsplit, hsum_sp, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
    field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
  have htri := abs_sub_abs_le_abs_add (2 * I_tgt) (∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), htot] at htri
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [h2m1] at htri hsp_sum
  linarith only [htri, hsp_sum]

/-- **Shared Transverse Peeling Step (Odd `m = 2 * d + 1`, Cosine Product):**
Peels `∏_{i : Fin (2 * d + 2)} sin(π freq_i (x j + L/2) / L)` along coordinate `j ∈ {1, 2}`
into the single resonant `cos(π P (x j + L/2) / L)` mode plus `O(2^(2d+1) * E_ibp)` IBP error! -/
private lemma evan_transverse_peel_cos {L M_G M_dG M_H : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hMH : 0 ≤ M_H)
    {d N_idx K P : ℕ} (h3N : 3 * N_idx ≤ 4 * K) (hN1 : 1 ≤ N_idx)
    (j : Fin 3) (g : Fin (2 * d + 1) → ℕ) (hg_ge : ∀ i : Fin (2 * d + 1), K ≤ g i)
    {G H : R3 → ℝ} (hG_cd1 : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ M_dG)
    (hH_c : Continuous H)
    (hH_indep : ∀ (y : Fin 2 → ℝ) (t : ℝ), H (boxPoint b3 j t y) = H (boxPoint b3 j 0 y))
    (hH_b : ∀ x ∈ closedBox3 L, |H x| ≤ M_H) :
    let As : ℕ := (∑ i : Fin (2 * d + 1), g i) + P
    |∫ x in boxSetND b3 L, G x * H x * Real.cos (Real.pi * (P : ℝ) * (x j + L / 2) / L)| ≤
      (2 : ℝ) ^ (2 * d + 1) *
        (|∫ x in boxSetND b3 L, G x * H x *
          (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
            ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))| +
          L ^ 3 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ))) := by
  intro As
  let m : ℕ := 2 * d + 1
  set E_ibp : ℝ := L ^ 3 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ))
  have hEibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
  set freq : Fin (m + 1) → ℝ := fun i =>
    if h : i.1 < m then (g ⟨i.1, h⟩ : ℝ) else (As : ℝ)
  have hgap := evan_transverse_sign_gap (m := 2 * d + 1) g hg_ge h3N hN1 (P := P)
  obtain ⟨hsum_res, hsum_neg, hprod_res, hprod_neg, hne_rn, hspur⟩ := hgap
  set σ_res : Fin (m + 1) → Bool := fun i => decide (i.1 < m)
  set σ_neg : Fin (m + 1) → Bool := fun i => decide (¬ (i.1 < m))
  set Ω : (Fin (m + 1) → Bool) → ℝ := fun σ => ∑ i : Fin (m + 1), boolSign (σ i) * freq i
  let T : (Fin (m + 1) → Bool) → R3 → ℝ := fun σ x =>
    (∏ i : Fin (m + 1), boolSign (σ i)) *
      (G x * H x * Real.cos (Real.pi * Ω σ * (x j + L / 2) / L))
  have hprod_eq : ∀ x : R3,
      Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L) =
      ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool,
        (∏ i : Fin (m + 1), boolSign (σ i)) * Real.cos (Real.pi * Ω σ * (x j + L / 2) / L) := by
    intro x
    have h1 := prod_sin_even_eq (d + 1) (fun i : Fin (2 * (d + 1)) =>
      Real.pi * freq i * (x j + L / 2) / L)
    have hprod_f : ∏ i : Fin (2 * (d + 1)), Real.sin (Real.pi * freq i * (x j + L / 2) / L) =
        Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L) := by
      have hlast : freq (Fin.last (2 * d + 1)) = (As : ℝ) := by dsimp only [freq, m]; simp
      have hcast : ∀ i : Fin (2 * d + 1), freq (Fin.castSucc i) = (g i : ℝ) := fun i => by
        dsimp only [freq, m]; simp [i.2]
      change ∏ i : Fin ((2 * d + 1) + 1), Real.sin (Real.pi * freq i * (x j + L / 2) / L) = _
      rw [Fin.prod_univ_castSucc, hlast, Finset.prod_congr rfl fun i _ => by rw [hcast i],
        mul_comm]
    have harg : ∀ σ : Fin (2 * (d + 1)) → Bool,
        (∑ i : Fin (2 * (d + 1)), boolSign (σ i) * (Real.pi * freq i * (x j + L / 2) / L)) =
        Real.pi * Ω σ * (x j + L / 2) / L := fun σ => by
      dsimp only [Ω]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [harg] at h1
    rw [← hprod_f, h1]; rfl
  have hiT : ∀ σ ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)),
      IntegrableOn (T σ) (boxSetND b3 L) volume := fun σ _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul ((hG_cd1.continuous.mul hH_c).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const)).div_const L))))
  have hsplit : (∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))) =
      ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool,
        ∫ x in boxSetND b3 L, T σ x := by
    have hpt : ∀ x : R3, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L)) =
        ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (m + 1)) * ∑ σ : Fin (m + 1) → Bool, T σ x := fun x => by
      rw [hprod_eq x, mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun σ _ => by dsimp only [T]; ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := T) hiT]
  set I_tgt : ℝ := ∫ x in boxSetND b3 L, G x * H x *
    Real.cos (Real.pi * (P : ℝ) * (x j + L / 2) / L)
  have hTres : (∫ x in boxSetND b3 L, T σ_res x) = -I_tgt := by
    rw [← integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [T]; rw [hprod_res]
    have hΩ : Ω σ_res = -(P : ℝ) := hsum_res
    rw [hΩ, show Real.pi * -(P : ℝ) * (x j + L / 2) / L =
      -(Real.pi * (P : ℝ) * (x j + L / 2) / L) by ring, Real.cos_neg]; ring
  have hTneg : (∫ x in boxSetND b3 L, T σ_neg x) = -I_tgt := by
    rw [← integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [T]; rw [hprod_neg]
    have hpow : (-1 : ℝ) ^ m = -1 := by dsimp only [m]; rw [pow_succ, pow_mul]; norm_num
    have hΩ : Ω σ_neg = (P : ℝ) := hsum_neg
    rw [hpow, hΩ]; ring
  set S_sp : Finset (Fin (m + 1) → Bool) := (Finset.univ.erase σ_res).erase σ_neg
  have hneg_mem : σ_neg ∈ Finset.univ.erase σ_res :=
    Finset.mem_erase.mpr ⟨hne_rn.symm, Finset.mem_univ _⟩
  have hsum_sp : ∑ σ : Fin (m + 1) → Bool, (∫ x in boxSetND b3 L, T σ x) =
      -(2 * I_tgt) + ∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ_res),
      ← Finset.add_sum_erase _ _ hneg_mem, hTres, hTneg]
    ring
  have hsp_bd : ∀ σ ∈ S_sp, |∫ x in boxSetND b3 L, T σ x| ≤ E_ibp := fun σ hσ => by
    have hne_n : σ ≠ σ_neg := (Finset.mem_erase.mp hσ).1
    have hne_r : σ ≠ σ_res := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ).2).1
    have hprod_abs : |∏ i : Fin (m + 1), boolSign (σ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    dsimp only [T]; rw [integral_const_mul, abs_mul, hprod_abs, one_mul]
    have hΩ_ge : (N_idx : ℝ) ≤ |Ω σ| := hspur σ hne_r hne_n
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
    have hω_ge : Real.pi * (N_idx : ℝ) / L ≤ |Real.pi * Ω σ / L| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_ge Real.pi_pos.le) hL.le
    have hω_ne : Real.pi * Ω σ / L ≠ 0 := by
      have : (0 : ℝ) < |Real.pi * Ω σ / L| := lt_of_lt_of_le (by positivity) hω_ge
      exact abs_pos.mp this
    have hrew : (∫ x in boxSetND b3 L, G x * H x * Real.cos (Real.pi * Ω σ * (x j + L / 2) / L)) =
        ∫ x in boxSetND b3 L, G x * H x *
          Real.cos ((Real.pi * Ω σ / L) * (x j + L / 2) + 0) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [add_zero]; congr 2; ring)
    rw [hrew]
    have hibp := abs_boxIntegral_mul_cos_coord_le hL hMG hMdG hMH hω_ne j hG_cd1 hH_c hH_indep
      hH_b hG_b hdG_b (φ := 0)
    refine hibp.trans ?_
    calc L ^ 2 * M_H * (2 * M_G + L * M_dG) / |Real.pi * Ω σ / L|
        ≤ L ^ 2 * M_H * (2 * M_G + L * M_dG) / (Real.pi * (N_idx : ℝ) / L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hω_ge
      _ = E_ibp := by dsimp only [E_ibp]; field_simp [hL.ne', Real.pi_ne_zero, hN_pos.ne']
  have hsp_sum : |∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x| ≤ (2 : ℝ) ^ (m + 1) * E_ibp := by
    have hcard : (S_sp.card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have h1 : S_sp.card ≤ Fintype.card (Fin (m + 1) → Bool) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin (m + 1) → Bool) = 2 ^ (m + 1) := by simp
      rw [h2] at h1; exact_mod_cast h1
    calc _ ≤ ∑ σ ∈ S_sp, |∫ x in boxSetND b3 L, T σ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ S_sp, E_ibp := Finset.sum_le_sum hsp_bd
      _ = (S_sp.card : ℝ) * E_ibp := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (m + 1) * E_ibp := mul_le_mul_of_nonneg_right hcard hEibp_nn
  have htot : |-(2 * I_tgt) + ∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x| =
      (2 : ℝ) ^ (m + 1) * |∫ x in boxSetND b3 L, G x * H x *
        (Real.sin (Real.pi * (As : ℝ) * (x j + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g i : ℝ) * (x j + L / 2) / L))| := by
    rw [hsplit, hsum_sp, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
    field_simp [show (2 : ℝ) ^ (m + 1) ≠ 0 by positivity]
  have htri := abs_sub_abs_le_abs_add (-(2 * I_tgt)) (∑ σ ∈ S_sp, ∫ x in boxSetND b3 L, T σ x)
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), htot] at htri
  have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [h2m1] at htri hsp_sum
  linarith only [htri, hsp_sum]

private lemma sum_split_fin_even_odd {m N_idx K : ℕ} (_hK1 : 1 ≤ K) (_hN1 : 1 ≤ N_idx) :
    let p₁ : ℕ := (m + 1) / 2
    let p₂ : ℕ := m / 2
    (∑ i : Fin m, (if i.1 < p₁ then N_idx else K)) = p₁ * N_idx + p₂ * K ∧
    (∑ i : Fin m, (if i.1 < p₁ then K else N_idx)) = p₂ * N_idx + p₁ * K := by
  intro p₁ p₂
  have hc1 : (Finset.univ.filter (fun i : Fin m => i.1 < p₁)).card = p₁ := by
    refine (Finset.card_bij (fun i _ => i.1)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans
      (Finset.card_range p₁)
  have hc2 : (Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁)).card = p₂ := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m => i.1 < p₁)
    rw [hc1, Finset.card_univ, Fintype.card_fin] at htot; omega
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < p₁)]
    have ha : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p₁),
        if i.1 < p₁ then N_idx else K) = p₁ * N_idx := by
      have hpc : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p₁),
          if i.1 < p₁ then N_idx else K) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p₁), N_idx :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hpc, Finset.sum_const, hc1, smul_eq_mul]
    have hb : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁),
        if i.1 < p₁ then N_idx else K) = p₂ * K := by
      have hpc : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁),
          if i.1 < p₁ then N_idx else K) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁), K :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hpc, Finset.sum_const, hc2, smul_eq_mul]
    rw [ha, hb]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < p₁)]
    have ha : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p₁),
        if i.1 < p₁ then K else N_idx) = p₁ * K := by
      have hpc : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p₁),
          if i.1 < p₁ then K else N_idx) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.1 < p₁), K :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hpc, Finset.sum_const, hc1, smul_eq_mul]
    have hb : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁),
        if i.1 < p₁ then K else N_idx) = p₂ * N_idx := by
      have hpc : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁),
          if i.1 < p₁ then K else N_idx) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < p₁), N_idx :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hpc, Finset.sum_const, hc2, smul_eq_mul]
    rw [ha, hb, add_comm]

/-- Shared evanescent exponential-kernel integral bound for any `m ≥ 2`, isolating the
`dfHelm_multilinear_evan_bound` + `abs_boxIntegral_evan_axial_replace_le` chain from transverse
peeling for fast, low-heartbeat elaboration. -/
private lemma evan_exp_integral_bound_of_DtN
    {L M_a k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N m n P Q N_idx : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) (hN16 : 16 ≤ N_idx)
    (hc_le : evanRateC L m P Q n ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hPQ_le : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hE_le1 : (Real.pi / L) * (16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤ 1)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let D : ℕ := Nat.floor (evanRateC L m P Q n * Real.sqrt (N_idx : ℝ))
    let K : ℕ := N_idx - D
    let p₁ : ℕ := (m + 1) / 2
    let p₂ : ℕ := m / 2
    let As : ℕ := p₁ * N_idx + p₂ * K + P
    let Bs : ℕ := p₂ * N_idx + p₁ * K + Q
    let g₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx else K
    let g₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K else N_idx
    let H₁ : R3 → ℝ := fun x => Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
      ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)
    let H₂ : R3 → ℝ := fun x => Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
      ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)
    let E_rate : ℝ := (Real.pi / L) * (16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)
    1 ≤ K ∧ K ≤ N_idx ∧ 3 * N_idx ≤ 4 * K ∧
    (∑ i : Fin m, g₁ i) + P = As ∧ (∑ i : Fin m, g₂ i) + Q = Bs ∧
    |∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        (H₁ x * H₂ x)| ≤
      (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
        Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
        δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
      2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) := by
  intro D K p₁ p₂ As Bs g₁ g₂ H₁ H₂ E_rate
  have hN1 : 1 ≤ N_idx := by omega
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
  have hrb := evan_zeroFiller_rate_bounds hL hk.1.le hm2 hN16 hc_le hPQ_le hRk_le
  obtain ⟨hK1, hKN, h3N, hA1, hB1, hevan1, hevanS, hγ1_lo, hγs_lo, hγ1_le_γs,
    hγ1_hi, _, hμs_hi, hrate⟩ := hrb
  change 1 ≤ K at hK1; change K ≤ N_idx at hKN; change 3 * N_idx ≤ 4 * K at h3N
  change 1 ≤ As at hA1; change 1 ≤ Bs at hB1
  set γ₁ : ℝ := wgEvanFreq L k (N_idx - 1) (K - 1)
  set γs : ℝ := wgEvanFreq L k (As - 1) (Bs - 1)
  change (N_idx : ℝ) * (Real.pi / L) ≤ γ₁ at hγ1_lo
  change (m : ℝ) * (N_idx : ℝ) * (Real.pi / L) ≤ γs at hγs_lo
  change γ₁ ≤ γs at hγ1_le_γs
  change γ₁ ≤ 2 * (N_idx : ℝ) * (Real.pi / L) at hγ1_hi
  change wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (m : ℝ) * (N_idx : ℝ) * (Real.pi / L) at hμs_hi
  change |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))| ≤ E_rate at hrate
  have hγ1_pos : 0 < γ₁ := lt_of_lt_of_le (by positivity) hγ1_lo
  have hγs_pos : 0 < γs := lt_of_lt_of_le hγ1_pos hγ1_le_γs
  have ⟨hsum_g1, hsum_g2⟩ := sum_split_fin_even_odd (m := m) hK1 hN1
  have hAs_sum : (∑ i : Fin m, g₁ i) + P = As := by
    dsimp only [g₁, p₁, As, p₂]; rw [hsum_g1]
  have hBs_sum : (∑ i : Fin m, g₂ i) + Q = Bs := by
    dsimp only [g₂, p₁, Bs, p₂]; rw [hsum_g2]
  refine ⟨hK1, hKN, h3N, hAs_sum, hBs_sum, ?_⟩
  set G : R3 → ℝ := fun x => a m x - b m x
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hG_c : Continuous G := (ha_c m hm_mem).sub (hb_c m hm_mem)
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  let n₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx - 1 else K - 1
  let n₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K - 1 else N_idx - 1
  have hgn1 : ∀ i : Fin m, n₁ i + 1 = g₁ i := fun i => by
    dsimp only [n₁, g₁]; split_ifs <;> omega
  have hgn2 : ∀ i : Fin m, n₂ i + 1 = g₂ i := fun i => by
    dsimp only [n₂, g₂]; split_ifs <;> omega
  have hγ_i : ∀ i : Fin m, wgEvanFreq L k (n₁ i) (n₂ i) = γ₁ := fun i => by
    dsimp only [n₁, n₂, γ₁]; split_ifs
    · rfl
    · exact wgEvanFreq_comm L k (K - 1) (N_idx - 1)
  have hevan_f : ∀ i : Fin m, k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2 := fun i => by
    dsimp only [n₁, n₂]; split_ifs
    · exact hevan1
    · rw [wgTransFreq_comm]; exact hevan1
  have hDtN_bd := dfHelm_multilinear_evan_bound hL hk hMa hδ_pos hδ_le1 hm2 hmN hN1
    ha_c hb_c ha_b hb_b hagree hDtN hγ_i hγ1_hi hevan_f hevanS hμs_hi
  have hH1_c : Continuous H₁ := by
    dsimp only [H₁]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH2_c : Continuous H₂ := by
    dsimp only [H₂]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH1_b : ∀ x : R3, |H₁ x| ≤ 1 := fun x => by
    dsimp only [H₁]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hH2_b : ∀ x : R3, |H₂ x| ≤ 1 := fun x => by
    dsimp only [H₂]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set E_lin : ℝ := (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
    Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1))
  set I_exp : ℝ := ∫ x in boxSetND b3 L,
    G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * (H₁ x * H₂ x)
  have hraw_eq : (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      (∫ x in boxSetND b3 L, G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
        ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
      (2 / L) ^ (m + 1) * ∫ x in boxSetND b3 L,
        G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) *
        (H₁ x * H₂ x) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hid := evan_zeroFiller_integrand_eq (L := L) (k := k) (m := m) (N_idx := N_idx)
      (K := K) (P := P) (Q := Q) hL hK1 hA1 hB1 hN1 x
    have hH1_eq : Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L) = H₁ x := by
      dsimp only [H₁]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hgn1 i]
    have hH2_eq : Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L) = H₂ x := by
      dsimp only [H₂]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hgn2 i]
    dsimp only at hid
    rw [hH1_eq, hH2_eq] at hid
    calc (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          (G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
            ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x)
        = G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          (botFaceHelmEvan L k (As - 1) (Bs - 1) x *
            ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x)) := by ring
      _ = _ := by rw [hid]; ring
  have hI_raw : |∫ x in boxSetND b3 L, G x *
      ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) *
      (H₁ x * H₂ x)| ≤ E_lin := by
    rw [← abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L)),
      ← abs_mul, hraw_eq, abs_mul, abs_of_pos (by positivity : 0 < (2 / L) ^ (m + 1))] at hDtN_bd
    have hmul := mul_le_mul_of_nonneg_left hDtN_bd (show 0 ≤ (L / 2) ^ (m + 1) by positivity)
    have hcancel : (L / 2) ^ (m + 1) * (2 / L) ^ (m + 1) = 1 := by
      rw [← mul_pow]; field_simp [hL.ne']; norm_num
    linarith only [hmul, show (L / 2) ^ (m + 1) * ((2 / L) ^ (m + 1) *
      |∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * (H₁ x * H₂ x)|) =
      |∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * (H₁ x * H₂ x)| by
        rw [← mul_assoc, hcancel, one_mul],
      show (L / 2) ^ (m + 1) * (dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
        Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
        δ ^ ((1 : ℝ) / ((m : ℝ) + 1))) = E_lin by dsimp only [E_lin]; ring]
  have hrep := abs_boxIntegral_evan_axial_replace_le hL hγ1_pos hγs_pos (by omega : 1 ≤ m)
    (r := 1 + (n : ℝ)) (R := (n : ℝ) + 1) (M_G := 2 * M_a) (by linarith only []) (by positivity)
    (by positivity) hG_c hG_b (hH1_c.mul hH2_c)
    (fun x => by dsimp only [Pi.mul_apply]; rw [abs_mul]; exact (mul_le_mul (hH1_b x) (hH2_b x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hgam : (m : ℝ) / (2 * γ₁) + 1 / (2 * γs) ≤
      ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ)) := by
    have h1 : (m : ℝ) / (2 * γ₁) ≤ (m : ℝ) * L / (2 * Real.pi * (N_idx : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg m)
        (by positivity : 0 < 2 * ((N_idx : ℝ) * (Real.pi / L)))
        (by linarith only [hγ1_lo] : 2 * ((N_idx : ℝ) * (Real.pi / L)) ≤ 2 * γ₁)
      exact hdiv.trans_eq (by field_simp [hL.ne', Real.pi_ne_zero])
    have h2 : 1 / (2 * γs) ≤ L / (2 * Real.pi * (N_idx : ℝ)) := by
      have hlo : (N_idx : ℝ) * (Real.pi / L) ≤ γs := le_trans hγ1_lo hγ1_le_γs
      have hdiv := div_le_div_of_nonneg_left zero_le_one
        (by positivity : 0 < 2 * ((N_idx : ℝ) * (Real.pi / L)))
        (by linarith only [hlo] : 2 * ((N_idx : ℝ) * (Real.pi / L)) ≤ 2 * γs)
      exact hdiv.trans_eq (by field_simp [hL.ne', Real.pi_ne_zero])
    linarith only [h1, h2,
      show (m : ℝ) * L / (2 * Real.pi * (N_idx : ℝ)) + L / (2 * Real.pi * (N_idx : ℝ)) =
        ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ)) by ring]
  have hrep_bd : 2 * M_a * L ^ 2 *
      (L ^ 2 * |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))| + (m : ℝ) / (2 * γ₁) + 1 / (2 * γs)) *
      Real.exp (((n : ℝ) + 1 + |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))|) * L) ≤
      2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) *
      Real.exp (((n : ℝ) + 2) * L) := by
    have hexp_le : Real.exp (((n : ℝ) + 1 + |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))|) * L) ≤
        Real.exp (((n : ℝ) + 2) * L) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [hrate.trans hE_le1]) hL.le)
    have hErate_nn : 0 ≤ E_rate := le_trans (abs_nonneg _) hrate
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith only [mul_le_mul_of_nonneg_left hrate (sq_nonneg L), hgam]) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity)
  have htri := abs_sub_abs_le_abs_sub I_exp
    (∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      Real.sinh (γs * (L / 2 - x 0)) * Real.sinh (γ₁ * (x 0 + L / 2)) ^ m) * (H₁ x * H₂ x))
  dsimp only [Pi.mul_apply] at hrep
  rw [abs_sub_comm] at hrep
  linarith only [htri, hI_raw, hrep, hrep_bd]

/-- **Unweighted Even-`m` Zero-Filler Laplace Moment Bound (`dirSine1D`, ALL Even `m ≥ 2`):** -/
lemma evan_laplace_moment_even_bound
    {L M_a M_d k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N d n p q N_idx : ℕ} (hd : 1 ≤ d) (hmN : 2 * d ≤ N) (hN16 : 16 ≤ N_idx)
    (hc_le : evanRateC L (2 * d) (p + 1) (q + 1) n ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hPQ_le : ((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hE_le1 : (Real.pi / L) * (16 * ((2 * d : ℕ) : ℝ) *
        (evanRateC L (2 * d) (p + 1) (q + 1) n + 1) ^ 3 +
        16 * (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * ((2 * d : ℕ) : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤ 1)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd1 : ContDiff ℝ 1 (a (2 * d))) (hb_cd1 : ContDiff ℝ 1 (b (2 * d)))
    (ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a (2 * d)) x| ≤ M_d)
    (hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b (2 * d)) x| ≤ M_d)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < 2 * d → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let m : ℕ := 2 * d
    let c : ℝ := evanRateC L m (p + 1) (q + 1) n
    let E_rate : ℝ := (Real.pi / L) *
      (16 * (m : ℝ) * (c + 1) ^ 3 + 16 * (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1) ^ 2) /
        Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)
    |∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
      (2 / L) * (4 : ℝ) ^ m *
        ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
            Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
            δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
          (2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
            2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
            Real.exp (((n : ℝ) + 2) * L)) := by
  intro m c E_rate
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hN1 : 1 ≤ N_idx := by omega
  set P : ℕ := p + 1
  set Q : ℕ := q + 1
  have hcore := evan_exp_integral_bound_of_DtN hL hk hMa hδ_pos hδ_le1 hm2 hmN hN16
    hc_le hPQ_le hRk_le hE_le1 ha_c hb_c ha_b hb_b hagree hDtN
  obtain ⟨hK1, hKN, h3N, hAs_sum, hBs_sum, hI_exp_bd⟩ := hcore
  set D : ℕ := Nat.floor (c * Real.sqrt (N_idx : ℝ))
  set K : ℕ := N_idx - D
  set p₁ : ℕ := (m + 1) / 2
  set p₂ : ℕ := m / 2
  set As : ℕ := p₁ * N_idx + p₂ * K + P
  set Bs : ℕ := p₂ * N_idx + p₁ * K + Q
  set G : R3 → ℝ := fun x => a m x - b m x
  have hG_cd1 : ContDiff ℝ 1 G := ha_cd1.sub hb_cd1
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  have hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ 2 * M_d := fun j x hx => by
    have hdsub : dirDerivR b3 j G x = dirDerivR b3 j (a m) x - dirDerivR b3 j (b m) x := by
      unfold dirDerivR; dsimp only [G, m]
      have hfd := (ha_cd1.differentiable (by norm_num) x).hasFDerivAt.sub
        (hb_cd1.differentiable (by norm_num) x).hasFDerivAt
      change (fderiv ℝ (a (2 * d) - b (2 * d)) x) (b3 j) = _
      rw [hfd.fderiv]; simp
    rw [hdsub]
    exact (abs_sub _ _).trans (by linarith only [ha_db j x hx, hb_db j x hx])
  let g₁ : Fin (2 * d) → ℕ := fun i => if i.1 < p₁ then N_idx else K
  let g₂ : Fin (2 * d) → ℕ := fun i => if i.1 < p₁ then K else N_idx
  let H₁ : R3 → ℝ := fun x => Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
    ∏ i : Fin (2 * d), Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)
  let H₂ : R3 → ℝ := fun x => Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
    ∏ i : Fin (2 * d), Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)
  have hH1_c : Continuous H₁ := by
    dsimp only [H₁]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH1_b : ∀ x : R3, |H₁ x| ≤ 1 := fun x => by
    dsimp only [H₁]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set E_lin : ℝ := (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
    Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1))
  set I_exp : ℝ := ∫ x in boxSetND b3 L,
    G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * (H₁ x * H₂ x)
  change |I_exp| ≤ E_lin +
      2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) at hI_exp_bd
  -- Peel `j = 2` (`H₂`) then `j = 1` (`H₁`) via `evan_transverse_peel_sin`!
  have hex0_b : ∀ x ∈ closedBox3 L, |Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))| ≤
      Real.exp (((n : ℝ) + 2) * L) := fun x hx => by
    rw [abs_of_pos (Real.exp_pos _)]
    have hx0 := dfh_mem_closedBox3_coord hx 0
    exact Real.exp_le_exp.mpr (by nlinarith [hx0.2, hL, show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hex0_c : Continuous (fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hpeel2 := evan_transverse_peel_sin (P := Q)
    (H := fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x)
    hL (by positivity : 0 ≤ 2 * M_a)
    (by positivity : 0 ≤ 2 * M_d) (Real.exp_pos (((n : ℝ) + 2) * L)).le h3N hN1 2 g₂
    (fun i => by dsimp only [g₂]; split_ifs <;> omega) hG_cd1 hG_b (hdG_b 2)
    (hex0_c.mul hH1_c)
    (fun y t => by
      dsimp only [H₁]
      have h0 : boxPoint b3 2 t y 0 = boxPoint b3 2 0 y 0 := by
        change boxPoint b3 2 t y ((2 : Fin 3).succAbove 0) =
          boxPoint b3 2 0 y ((2 : Fin 3).succAbove 0)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 2 t y 0,
          boxPoint_inner_succAbove b3 2 0 y 0]
      have h1 : boxPoint b3 2 t y 1 = boxPoint b3 2 0 y 1 := by
        change boxPoint b3 2 t y ((2 : Fin 3).succAbove 1) =
          boxPoint b3 2 0 y ((2 : Fin 3).succAbove 1)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 2 t y 1,
          boxPoint_inner_succAbove b3 2 0 y 1]
      rw [h0, h1])
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hex0_b x hx) (hH1_b x) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_one _))
  dsimp only at hpeel2; rw [hBs_sum] at hpeel2
  have hIQ_eq : (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
      H₂ x) = I_exp :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hpeel1 := evan_transverse_peel_sin (P := P)
    (H := fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L))
    hL (by positivity : 0 ≤ 2 * M_a)
    (by positivity : 0 ≤ 2 * M_d) (Real.exp_pos (((n : ℝ) + 2) * L)).le h3N hN1 1 g₁
    (fun i => by dsimp only [g₁]; split_ifs <;> omega) hG_cd1 hG_b (hdG_b 1)
    (hex0_c.mul (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)))
    (fun y t => by
      have h0 : boxPoint b3 1 t y 0 = boxPoint b3 1 0 y 0 := by
        change boxPoint b3 1 t y ((1 : Fin 3).succAbove 0) =
          boxPoint b3 1 0 y ((1 : Fin 3).succAbove 0)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 1 t y 0,
          boxPoint_inner_succAbove b3 1 0 y 0]
      have h2 : boxPoint b3 1 t y 2 = boxPoint b3 1 0 y 2 := by
        change boxPoint b3 1 t y ((1 : Fin 3).succAbove 1) =
          boxPoint b3 1 0 y ((1 : Fin 3).succAbove 1)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 1 t y 1,
          boxPoint_inner_succAbove b3 1 0 y 1]
      rw [h0, h2])
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hex0_b x hx) (Real.abs_sin_le_one _) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _))
  dsimp only at hpeel1; rw [hAs_sum] at hpeel1
  have hmid_eq : (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) * H₁ x) =
      ∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  set E_ibp : ℝ := L ^ 3 * Real.exp (((n : ℝ) + 2) * L) * (2 * (2 * M_a) + L * (2 * M_d)) /
    (Real.pi * (N_idx : ℝ))
  have hEibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
  have hIPQ_bd : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)| ≤
      (4 : ℝ) ^ m * (|I_exp| + 2 * E_ibp) := by
    have h4m : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    have h2le4 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hp1 : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)| ≤
        (2 : ℝ) ^ m * (|∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          H₁ x) * Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)| + E_ibp) := by
      rw [← hmid_eq]; exact hpeel1
    have hp2 : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)| ≤ (2 : ℝ) ^ m * (|I_exp| + E_ibp) := by
      rw [← hIQ_eq]; exact hpeel2
    calc _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (|I_exp| + E_ibp) + E_ibp) :=
          hp1.trans (mul_le_mul_of_nonneg_left (add_le_add hp2 le_rfl) (by positivity))
      _ = (4 : ℝ) ^ m * (|I_exp| + E_ibp) + (2 : ℝ) ^ m * E_ibp := by
          rw [mul_add, ← mul_assoc, h4m]
      _ ≤ (4 : ℝ) ^ m * (|I_exp| + E_ibp) + (4 : ℝ) ^ m * E_ibp :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right h2le4 hEibp_nn)
      _ = (4 : ℝ) ^ m * (|I_exp| + 2 * E_ibp) := by ring
  have hgoal_eq : (∫ x in boxSetND b3 L, G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
      (2 / L) * (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) *
        Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold dirSine1D; dsimp only [P, Q]; push_cast
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L)) *
            Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L)) := by ring
      _ = _ := by rw [hsq]
  rw [show (∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
      (∫ x in boxSetND b3 L, G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)) from rfl,
    hgoal_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / L)]
  have htot : |I_exp| + 2 * E_ibp ≤ E_lin +
      (2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
      Real.exp (((n : ℝ) + 2) * L) := by
    have hE_eq : 2 * E_ibp = (2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) := by dsimp only [E_ibp]; ring
    linarith [hI_exp_bd, hE_eq]
  exact (mul_le_mul_of_nonneg_left
    (hIPQ_bd.trans (mul_le_mul_of_nonneg_left htot (by positivity)))
    (by positivity : (0 : ℝ) ≤ 2 / L)).trans_eq (by dsimp only [E_lin]; ring)

/-- **Unweighted Odd-`m` Zero-Filler Laplace Moment Bound (`neuCos1D`, ALL Odd `m ≥ 3`):** -/
lemma evan_laplace_moment_odd_bound
    {L M_a M_d k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N d n p q N_idx : ℕ} (hd : 1 ≤ d) (hmN : 2 * d + 1 ≤ N) (hN16 : 16 ≤ N_idx)
    (hc_le : evanRateC L (2 * d + 1) p q n ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hPQ_le : (p : ℝ) + (q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hRk_le : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4)
    (hE_le1 : (Real.pi / L) * (16 * ((2 * d + 1 : ℕ) : ℝ) *
        (evanRateC L (2 * d + 1) p q n + 1) ^ 3 +
        16 * ((p : ℝ) + (q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * ((2 * d + 1 : ℕ) : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤ 1)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd1 : ContDiff ℝ 1 (a (2 * d + 1))) (hb_cd1 : ContDiff ℝ 1 (b (2 * d + 1)))
    (ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a (2 * d + 1)) x| ≤ M_d)
    (hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b (2 * d + 1)) x| ≤ M_d)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < 2 * d + 1 → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let m : ℕ := 2 * d + 1
    let c : ℝ := evanRateC L m p q n
    let E_rate : ℝ := (Real.pi / L) *
      (16 * (m : ℝ) * (c + 1) ^ 3 + 16 * ((p : ℝ) + (q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      (Real.pi / L) * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)
    |∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        neuCos1D L p (x 1) * neuCos1D L q (x 2)| ≤
      (2 / L) * (4 : ℝ) ^ m *
        ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
            Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
            δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
          (2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
            2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
            Real.exp (((n : ℝ) + 2) * L)) := by
  intro m c E_rate
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hN1 : 1 ≤ N_idx := by omega
  have hcore := evan_exp_integral_bound_of_DtN hL hk hMa hδ_pos hδ_le1 hm2 hmN hN16
    hc_le hPQ_le hRk_le hE_le1 ha_c hb_c ha_b hb_b hagree hDtN
  obtain ⟨hK1, hKN, h3N, hAs_sum, hBs_sum, hI_exp_bd⟩ := hcore
  set D : ℕ := Nat.floor (c * Real.sqrt (N_idx : ℝ))
  set K : ℕ := N_idx - D
  set p₁ : ℕ := (m + 1) / 2
  set p₂ : ℕ := m / 2
  set As : ℕ := p₁ * N_idx + p₂ * K + p
  set Bs : ℕ := p₂ * N_idx + p₁ * K + q
  set G : R3 → ℝ := fun x => a m x - b m x
  have hG_cd1 : ContDiff ℝ 1 G := ha_cd1.sub hb_cd1
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  have hdG_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j G x| ≤ 2 * M_d := fun j x hx => by
    have hdsub : dirDerivR b3 j G x = dirDerivR b3 j (a m) x - dirDerivR b3 j (b m) x := by
      unfold dirDerivR; dsimp only [G, m]
      have hfd := (ha_cd1.differentiable (by norm_num) x).hasFDerivAt.sub
        (hb_cd1.differentiable (by norm_num) x).hasFDerivAt
      change (fderiv ℝ (a (2 * d + 1) - b (2 * d + 1)) x) (b3 j) = _
      rw [hfd.fderiv]; simp
    rw [hdsub]
    exact (abs_sub _ _).trans (by linarith only [ha_db j x hx, hb_db j x hx])
  let g₁ : Fin (2 * d + 1) → ℕ := fun i => if i.1 < p₁ then N_idx else K
  let g₂ : Fin (2 * d + 1) → ℕ := fun i => if i.1 < p₁ then K else N_idx
  let H₁ : R3 → ℝ := fun x => Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
    ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)
  let H₂ : R3 → ℝ := fun x => Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
    ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)
  have hH1_c : Continuous H₁ := by
    dsimp only [H₁]
    exact (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
        continuous_const)).div_const L)).mul
      (continuous_finsetProd _ fun i _ => Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const L))
  have hH1_b : ∀ x : R3, |H₁ x| ≤ 1 := fun x => by
    dsimp only [H₁]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun i _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  set E_lin : ℝ := (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
    Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1))
  set I_exp : ℝ := ∫ x in boxSetND b3 L,
    G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * (H₁ x * H₂ x)
  change |I_exp| ≤ E_lin +
      2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) at hI_exp_bd
  have hex0_b : ∀ x ∈ closedBox3 L, |Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))| ≤
      Real.exp (((n : ℝ) + 2) * L) := fun x hx => by
    rw [abs_of_pos (Real.exp_pos _)]
    have hx0 := dfh_mem_closedBox3_coord hx 0
    exact Real.exp_le_exp.mpr (by nlinarith [hx0.2, hL, show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hex0_c : Continuous (fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hpeel2 := evan_transverse_peel_cos (P := q)
    (H := fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x)
    hL (by positivity : 0 ≤ 2 * M_a)
    (by positivity : 0 ≤ 2 * M_d) (Real.exp_pos (((n : ℝ) + 2) * L)).le h3N hN1 2 g₂
    (fun i => by dsimp only [g₂]; split_ifs <;> omega) hG_cd1 hG_b (hdG_b 2)
    (hex0_c.mul hH1_c)
    (fun y t => by
      dsimp only [H₁]
      have h0 : boxPoint b3 2 t y 0 = boxPoint b3 2 0 y 0 := by
        change boxPoint b3 2 t y ((2 : Fin 3).succAbove 0) =
          boxPoint b3 2 0 y ((2 : Fin 3).succAbove 0)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 2 t y 0,
          boxPoint_inner_succAbove b3 2 0 y 0]
      have h1 : boxPoint b3 2 t y 1 = boxPoint b3 2 0 y 1 := by
        change boxPoint b3 2 t y ((2 : Fin 3).succAbove 1) =
          boxPoint b3 2 0 y ((2 : Fin 3).succAbove 1)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 2 t y 1,
          boxPoint_inner_succAbove b3 2 0 y 1]
      rw [h0, h1])
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hex0_b x hx) (hH1_b x) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_one _))
  dsimp only at hpeel2; rw [hBs_sum] at hpeel2
  have hIQ_eq : (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
      H₂ x) = I_exp :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hpeel1 := evan_transverse_peel_cos (P := p)
    (H := fun x : R3 => Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L))
    hL (by positivity : 0 ≤ 2 * M_a)
    (by positivity : 0 ≤ 2 * M_d) (Real.exp_pos (((n : ℝ) + 2) * L)).le h3N hN1 1 g₁
    (fun i => by dsimp only [g₁]; split_ifs <;> omega) hG_cd1 hG_b (hdG_b 1)
    (hex0_c.mul (Real.continuous_cos.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const L)))
    (fun y t => by
      have h0 : boxPoint b3 1 t y 0 = boxPoint b3 1 0 y 0 := by
        change boxPoint b3 1 t y ((1 : Fin 3).succAbove 0) =
          boxPoint b3 1 0 y ((1 : Fin 3).succAbove 0)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 1 t y 0,
          boxPoint_inner_succAbove b3 1 0 y 0]
      have h2 : boxPoint b3 1 t y 2 = boxPoint b3 1 0 y 2 := by
        change boxPoint b3 1 t y ((1 : Fin 3).succAbove 1) =
          boxPoint b3 1 0 y ((1 : Fin 3).succAbove 1)
        rw [← sl_inner_b3, ← sl_inner_b3, boxPoint_inner_succAbove b3 1 t y 1,
          boxPoint_inner_succAbove b3 1 0 y 1]
      rw [h0, h2])
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hex0_b x hx) (Real.abs_cos_le_one _) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _))
  dsimp only at hpeel1; rw [hAs_sum] at hpeel1
  have hmid_eq : (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)) * H₁ x) =
      ∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
        Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  set E_ibp : ℝ := L ^ 3 * Real.exp (((n : ℝ) + 2) * L) * (2 * (2 * M_a) + L * (2 * M_d)) /
    (Real.pi * (N_idx : ℝ))
  have hEibp_nn : 0 ≤ E_ibp := by dsimp only [E_ibp]; positivity
  have hIPQ_bd : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)) *
      Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L)| ≤
      (4 : ℝ) ^ m * (|I_exp| + 2 * E_ibp) := by
    have h4m : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    have h2le4 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hp1 : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)) *
        Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L)| ≤
        (2 : ℝ) ^ m * (|∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          H₁ x) * Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)| + E_ibp) := by
      rw [← hmid_eq]; exact hpeel1
    have hp2 : |∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * H₁ x) *
        Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)| ≤ (2 : ℝ) ^ m * (|I_exp| + E_ibp) := by
      rw [← hIQ_eq]; exact hpeel2
    calc _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (|I_exp| + E_ibp) + E_ibp) :=
          hp1.trans (mul_le_mul_of_nonneg_left (add_le_add hp2 le_rfl) (by positivity))
      _ = (4 : ℝ) ^ m * (|I_exp| + E_ibp) + (2 : ℝ) ^ m * E_ibp := by
          rw [mul_add, ← mul_assoc, h4m]
      _ ≤ (4 : ℝ) ^ m * (|I_exp| + E_ibp) + (4 : ℝ) ^ m * E_ibp :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right h2le4 hEibp_nn)
      _ = (4 : ℝ) ^ m * (|I_exp| + 2 * E_ibp) := by ring
  have hgoal_eq : (∫ x in boxSetND b3 L, G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      neuCos1D L p (x 1) * neuCos1D L q (x 2)) =
      (Real.sqrt (neuWeight p / L) * Real.sqrt (neuWeight q / L)) *
        (∫ x in boxSetND b3 L, G x * (Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)) *
          Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold neuCos1D; ring
  have hw_le : Real.sqrt (neuWeight p / L) * Real.sqrt (neuWeight q / L) ≤ 2 / L := by
    have h1 : Real.sqrt (neuWeight p / L) ≤ Real.sqrt (2 / L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two p) hL.le)
    have h2 : Real.sqrt (neuWeight q / L) ≤ Real.sqrt (2 / L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two q) hL.le)
    calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 / L := Real.mul_self_sqrt (by positivity)
  rw [show (∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      neuCos1D L p (x 1) * neuCos1D L q (x 2)) =
      (∫ x in boxSetND b3 L, G x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        neuCos1D L p (x 1) * neuCos1D L q (x 2)) from rfl,
    hgoal_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (neuWeight p / L) *
      Real.sqrt (neuWeight q / L))]
  have htot : |I_exp| + 2 * E_ibp ≤ E_lin +
      (2 * M_a * L ^ 2 * (L ^ 2 * E_rate + ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
      Real.exp (((n : ℝ) + 2) * L) := by
    have hE_eq : 2 * E_ibp = (2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) := by dsimp only [E_ibp]; ring
    linarith [hI_exp_bd, hE_eq]
  have hstep1 := mul_le_mul hw_le
    (hIPQ_bd.trans (mul_le_mul_of_nonneg_left htot (by positivity)))
    (abs_nonneg _) (by positivity)
  exact hstep1.trans_eq (by dsimp only [E_lin]; ring)

/-! ### Section 7: Bernstein Real Laplace Inversion, Unweighted Evanescent Stability,
and Uniform Hybrid Increasing Stability -/

/-! #### Section 7.1: Bernstein Polynomial Engine (`[1, e^L]`) for `dirSine1D` & `neuCos1D` -/


/-- Weighted `ℓ¹` polynomial majorant norm `‖p‖_R = ∑_{n ∈ p.support} |p.coeff n| * R^n`. -/
noncomputable def polyMajorantNorm (p : ℝ[X]) (R : ℝ) : ℝ :=
  ∑ n ∈ p.support, |p.coeff n| * R ^ n

lemma polyMajorantNorm_eq_sum_range (p : ℝ[X]) (R : ℝ) {M : ℕ} (hM : p.natDegree < M) :
    polyMajorantNorm p R = ∑ n ∈ Finset.range M, |p.coeff n| * R ^ n := by
  unfold polyMajorantNorm
  refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
    (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp n hn) hM)) fun n _ hn => ?_
  rw [Polynomial.notMem_support_iff.mp hn, abs_zero, zero_mul]

lemma polyMajorantNorm_nonneg (p : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ polyMajorantNorm p R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hR _)

lemma polyMajorantNorm_zero (R : ℝ) : polyMajorantNorm 0 R = 0 := by
  simp [polyMajorantNorm]

lemma polyMajorantNorm_one (R : ℝ) : polyMajorantNorm 1 R = 1 := by
  rw [polyMajorantNorm_eq_sum_range (1 : ℝ[X]) R (by simp : (1 : ℝ[X]).natDegree < 1)]
  simp

lemma polyMajorantNorm_C (c R : ℝ) : polyMajorantNorm (Polynomial.C c) R = |c| := by
  by_cases hc : c = 0
  · subst hc; simp [polyMajorantNorm]
  · unfold polyMajorantNorm
    rw [Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero, pow_zero, mul_one]

lemma polyMajorantNorm_X {R : ℝ} (_hR : 0 ≤ R) : polyMajorantNorm Polynomial.X R = R := by
  rw [polyMajorantNorm_eq_sum_range Polynomial.X R (by simp : Polynomial.X.natDegree < 2)]
  simp [Finset.sum_range_succ]

lemma polyMajorantNorm_add_le (p q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyMajorantNorm (p + q) R ≤ polyMajorantNorm p R + polyMajorantNorm q R := by
  set M : ℕ := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < M := by dsimp only [M]; omega
  have hq : q.natDegree < M := by dsimp only [M]; omega
  have hpq : (p + q).natDegree < M := lt_of_le_of_lt (Polynomial.natDegree_add_le p q)
    (by dsimp only [M]; omega)
  rw [polyMajorantNorm_eq_sum_range (p + q) R hpq, polyMajorantNorm_eq_sum_range p R hp,
    polyMajorantNorm_eq_sum_range q R hq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Polynomial.coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hR n)

lemma polyMajorantNorm_neg (p : ℝ[X]) (R : ℝ) : polyMajorantNorm (-p) R = polyMajorantNorm p R := by
  unfold polyMajorantNorm
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun n _ => by rw [Polynomial.coeff_neg, abs_neg]

lemma polyMajorantNorm_sub_le (p q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyMajorantNorm (p - q) R ≤ polyMajorantNorm p R + polyMajorantNorm q R := by
  rw [sub_eq_add_neg]
  exact (polyMajorantNorm_add_le p (-q) hR).trans_eq (by rw [polyMajorantNorm_neg])

lemma polyMajorantNorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {R : ℝ}
    (hR : 0 ≤ R) :
    polyMajorantNorm (∑ i ∈ s, f i) R ≤ ∑ i ∈ s, polyMajorantNorm (f i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyMajorantNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyMajorantNorm_add_le (f a) (∑ i ∈ s, f i) hR).trans (add_le_add le_rfl ih)

lemma polyMajorantNorm_mul_le (p q : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    polyMajorantNorm (p * q) R ≤ polyMajorantNorm p R * polyMajorantNorm q R := by
  classical
  set M : ℕ := p.natDegree + q.natDegree + 1
  have hp : p.natDegree < M := by dsimp only [M]; omega
  have hq : q.natDegree < M := by dsimp only [M]; omega
  have hpq : (p * q).natDegree < M := lt_of_le_of_lt Polynomial.natDegree_mul_le
    (by dsimp only [M]; omega)
  rw [polyMajorantNorm_eq_sum_range (p * q) R hpq, polyMajorantNorm_eq_sum_range p R hp,
    polyMajorantNorm_eq_sum_range q R hq]
  have hstep : ∑ n ∈ Finset.range M, |(p * q).coeff n| * R ^ n ≤
      ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1),
        (|p.coeff i| * R ^ i) * (|q.coeff (n - i)| * R ^ (n - i)) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b) n]
    have htri : |∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i)| ≤
        ∑ i ∈ Finset.range (n + 1), |p.coeff i| * |q.coeff (n - i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ => abs_mul _ _
    refine (mul_le_mul_of_nonneg_right htri (pow_nonneg hR n)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : R ^ n = R ^ i * R ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [hpow]; ring
  refine hstep.trans ?_
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun ab => ab.1 + ab.2 < M)
  have heq : ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1),
        (|p.coeff i| * R ^ i) * (|q.coeff (n - i)| * R ^ (n - i)) =
      ∑ ab ∈ S, (|p.coeff ab.1| * R ^ ab.1) * (|q.coeff ab.2| * R ^ ab.2) := by
    have hsig : ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1),
          (|p.coeff i| * R ^ i) * (|q.coeff (n - i)| * R ^ (n - i)) =
        ∑ x ∈ (Finset.range M).sigma (fun n => Finset.range (n + 1)),
          (|p.coeff x.2| * R ^ x.2) * (|q.coeff (x.1 - x.2)| * R ^ (x.1 - x.2)) :=
      (Finset.sum_sigma (Finset.range M) (fun n => Finset.range (n + 1))
        (fun x : Σ _ : ℕ, ℕ => (|p.coeff x.2| * R ^ x.2) *
          (|q.coeff (x.1 - x.2)| * R ^ (x.1 - x.2)))).symm
    rw [hsig]
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨n, i⟩ hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ⟨n₁, i₁⟩ hx₁ ⟨n₂, i₂⟩ hx₂ heq'
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      dsimp only at hx₁ hx₂ heq'
      rcases Prod.mk.inj heq' with ⟨rfl, hsub⟩
      have hn : n₁ = n₂ := by omega
      subst hn; rfl
    · intro ⟨a, b⟩ hab
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only
        exact ⟨hab.2, by omega⟩
      · ext <;> simp
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ab _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hR _))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hR _))

lemma polyMajorantNorm_pow_le (p : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    polyMajorantNorm (p ^ k) R ≤ polyMajorantNorm p R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, polyMajorantNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyMajorantNorm_mul_le (p ^ k) p hR).trans
      (mul_le_mul_of_nonneg_right ih (polyMajorantNorm_nonneg p hR))

/-- Degree-`K` Bernstein polynomial approximation of `h` on `[1, e^L]`:
`bernsteinPoly L K h =`
`∑_{j=0}^K h(1 + (e^L-1) j/K) C(K,j) ((X-1)/(e^L-1))^j ((e^L-X)/(e^L-1))^{K-j}`. -/
noncomputable def bernsteinPoly (L : ℝ) (K : ℕ) (h : ℝ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (K + 1),
    Polynomial.C (h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) * (Nat.choose K j : ℝ)) *
      ((Polynomial.C (1 / (Real.exp L - 1)) * (Polynomial.X - Polynomial.C 1)) ^ j *
        (Polynomial.C (1 / (Real.exp L - 1)) * (Polynomial.C (Real.exp L) - Polynomial.X)) ^
          (K - j))

/-- Degree bound for `bernsteinPoly L K h`: `(bernsteinPoly L K h).natDegree ≤ K`. -/
lemma natDegree_bernsteinPoly_le (L : ℝ) (K : ℕ) (h : ℝ → ℝ) :
    (bernsteinPoly L K h).natDegree ≤ K := by
  unfold bernsteinPoly
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hd1 : (Polynomial.C (1 / (Real.exp L - 1)) *
      (Polynomial.X - Polynomial.C 1)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hd2 : (Polynomial.C (1 / (Real.exp L - 1)) *
      (Polynomial.C (Real.exp L) - Polynomial.X)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine Polynomial.natDegree_mul_le.trans ?_
  have hp1 := Polynomial.natDegree_pow_le (p := Polynomial.C (1 / (Real.exp L - 1)) *
    (Polynomial.X - Polynomial.C 1)) (n := j)
  have hp2 := Polynomial.natDegree_pow_le (p := Polynomial.C (1 / (Real.exp L - 1)) *
    (Polynomial.C (Real.exp L) - Polynomial.X)) (n := K - j)
  have h1 : j * (Polynomial.C (1 / (Real.exp L - 1)) *
      (Polynomial.X - Polynomial.C 1)).natDegree ≤ j :=
    by nlinarith
  have h2 : (K - j) * (Polynomial.C (1 / (Real.exp L - 1)) *
      (Polynomial.C (Real.exp L) - Polynomial.X)).natDegree ≤ K - j := by nlinarith
  omega

/-- **Single-Exponential Majorant Norm Bound for `bernsteinPoly L K h` at `R = e^L`:**
If `|h u| ≤ M_h` for all `u ∈ [1, e^L]`, then
`polyMajorantNorm (bernsteinPoly L K h) (exp L) ≤ M_h * ((3 exp L + 1) / (exp L - 1)) ^ K`! -/
lemma polyMajorantNorm_bernsteinPoly_le {L M_h : ℝ} (hL : 0 < L) (hMh : 0 ≤ M_h)
    {K : ℕ} (hK : 1 ≤ K) {h : ℝ → ℝ} (hh : ∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), |h u| ≤ M_h) :
    polyMajorantNorm (bernsteinPoly L K h) (Real.exp L) ≤
      M_h * ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
  have heL_gt1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hden_pos : 0 < Real.exp L - 1 := by linarith
  have hR_nn : 0 ≤ Real.exp L := (Real.exp_pos L).le
  set p1 : ℝ[X] := Polynomial.C (1 / (Real.exp L - 1)) * (Polynomial.X - Polynomial.C 1)
  set p2 : ℝ[X] := Polynomial.C (1 / (Real.exp L - 1)) * (Polynomial.C (Real.exp L) - Polynomial.X)
  have hp1_le : polyMajorantNorm p1 (Real.exp L) ≤ (Real.exp L + 1) / (Real.exp L - 1) := by
    dsimp only [p1]
    refine (polyMajorantNorm_mul_le _ _ hR_nn).trans ?_
    rw [polyMajorantNorm_C, abs_of_pos (by positivity)]
    have hsub := polyMajorantNorm_sub_le Polynomial.X (Polynomial.C 1) hR_nn
    rw [polyMajorantNorm_X hR_nn, polyMajorantNorm_C, abs_one] at hsub
    calc (1 / (Real.exp L - 1)) * polyMajorantNorm (Polynomial.X - Polynomial.C 1) (Real.exp L)
        ≤ (1 / (Real.exp L - 1)) * (Real.exp L + 1) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (Real.exp L + 1) / (Real.exp L - 1) := by ring
  have hp2_le : polyMajorantNorm p2 (Real.exp L) ≤ (2 * Real.exp L) / (Real.exp L - 1) := by
    dsimp only [p2]
    refine (polyMajorantNorm_mul_le _ _ hR_nn).trans ?_
    rw [polyMajorantNorm_C, abs_of_pos (by positivity)]
    have hsub := polyMajorantNorm_sub_le (Polynomial.C (Real.exp L)) Polynomial.X hR_nn
    rw [polyMajorantNorm_C, abs_of_pos (Real.exp_pos L), polyMajorantNorm_X hR_nn] at hsub
    calc (1 / (Real.exp L - 1)) *
          polyMajorantNorm (Polynomial.C (Real.exp L) - Polynomial.X) (Real.exp L)
        ≤ (1 / (Real.exp L - 1)) * (Real.exp L + Real.exp L) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (2 * Real.exp L) / (Real.exp L - 1) := by ring
  unfold bernsteinPoly
  refine (polyMajorantNorm_finset_sum_le _ _ hR_nn).trans ?_
  have hterm : ∀ j ∈ Finset.range (K + 1),
      polyMajorantNorm
        (Polynomial.C (h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) * (Nat.choose K j : ℝ)) *
          (p1 ^ j * p2 ^ (K - j))) (Real.exp L) ≤
      M_h * (((Real.exp L + 1) / (Real.exp L - 1)) ^ j *
        ((2 * Real.exp L) / (Real.exp L - 1)) ^ (K - j) * (Nat.choose K j : ℝ)) := fun j hj => by
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_mem : 1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp L) := by
      constructor
      · have : 0 ≤ (Real.exp L - 1) * (j : ℝ) / (K : ℝ) := by positivity
        linarith
      · have hjK_r : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
        have hdiv : (Real.exp L - 1) * (j : ℝ) / (K : ℝ) ≤ Real.exp L - 1 := by
          rw [div_le_iff₀ hK_pos]; exact mul_le_mul_of_nonneg_left hjK_r hden_pos.le
        linarith
    have hh_b := hh _ hu_mem
    refine (polyMajorantNorm_mul_le _ _ hR_nn).trans ?_
    rw [polyMajorantNorm_C, abs_mul, Nat.abs_cast]
    have hprod : polyMajorantNorm (p1 ^ j * p2 ^ (K - j)) (Real.exp L) ≤
        ((Real.exp L + 1) / (Real.exp L - 1)) ^ j *
          ((2 * Real.exp L) / (Real.exp L - 1)) ^ (K - j) :=
      (polyMajorantNorm_mul_le _ _ hR_nn).trans (mul_le_mul
        ((polyMajorantNorm_pow_le p1 hR_nn j).trans
          (pow_le_pow_left₀ (polyMajorantNorm_nonneg p1 hR_nn) hp1_le j))
        ((polyMajorantNorm_pow_le p2 hR_nn (K - j)).trans
          (pow_le_pow_left₀ (polyMajorantNorm_nonneg p2 hR_nn) hp2_le (K - j)))
        (polyMajorantNorm_nonneg _ hR_nn) (by positivity))
    calc |h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ))| * (Nat.choose K j : ℝ) *
            polyMajorantNorm (p1 ^ j * p2 ^ (K - j)) (Real.exp L)
        ≤ (M_h * (Nat.choose K j : ℝ)) *
            (((Real.exp L + 1) / (Real.exp L - 1)) ^ j *
              ((2 * Real.exp L) / (Real.exp L - 1)) ^ (K - j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hh_b (Nat.cast_nonneg _)) hprod
            (polyMajorantNorm_nonneg _ hR_nn) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← add_pow]
  have hsum_eq : (Real.exp L + 1) / (Real.exp L - 1) + (2 * Real.exp L) / (Real.exp L - 1) =
      (3 * Real.exp L + 1) / (Real.exp L - 1) := by ring
  rw [hsum_eq]

private lemma bernstein_moment_zero (K : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (K + 1), t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) = 1 := by
  rw [← add_pow]; simp

private lemma bernstein_moment_one {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    ∑ j ∈ Finset.range (K + 1), (j : ℝ) * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) =
      (K : ℝ) * t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((j + 1 : ℕ) : ℝ) * t ^ (j + 1) * (1 - t) ^ (m + 1 - (j + 1)) *
        (Nat.choose (m + 1) (j + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * t * (t ^ j * (1 - t) ^ (m - j) * (Nat.choose m j : ℝ)) := fun j _ => by
    have hch : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
      have := Nat.add_one_mul_choose_eq m j; linarith
    have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by exact_mod_cast hch
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub, pow_succ]
    calc ((j + 1 : ℕ) : ℝ) * (t ^ j * t) * (1 - t) ^ (m - j) * (Nat.choose (m + 1) (j + 1) : ℝ)
        = (((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
            (t * (t ^ j * (1 - t) ^ (m - j))) := by ring
      _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) *
            (t * (t ^ j * (1 - t) ^ (m - j))) := by rw [hchR]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernstein_moment_zero m t, mul_one]

private lemma bernstein_moment_two_fall {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    ∑ j ∈ Finset.range (K + 1),
        (j : ℝ) * ((j : ℝ) - 1) * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) =
      (K : ℝ) * ((K : ℝ) - 1) * t ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hKeq : m + 2 + 1 = m + 1 + 2 := by omega
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, zero_mul, sub_self, mul_zero, add_zero]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * t ^ (j + 2) *
        (1 - t) ^ (m + 2 - (j + 2)) * (Nat.choose (m + 2) (j + 2) : ℝ) =
      ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * t ^ 2 *
        (t ^ j * (1 - t) ^ (m - j) * (Nat.choose m j : ℝ)) := fun j _ => by
    have hch1 : (j + 2) * Nat.choose (m + 2) (j + 2) = (m + 2) * Nat.choose (m + 1) (j + 1) := by
      have := Nat.add_one_mul_choose_eq (m + 1) (j + 1); linarith
    have hch2 : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
      have := Nat.add_one_mul_choose_eq m j; linarith
    have hch : (j + 2) * (j + 1) * Nat.choose (m + 2) (j + 2) =
        (m + 2) * (m + 1) * Nat.choose m j := by
      calc (j + 2) * (j + 1) * Nat.choose (m + 2) (j + 2)
          = (j + 1) * ((j + 2) * Nat.choose (m + 2) (j + 2)) := by ring
        _ = (j + 1) * ((m + 2) * Nat.choose (m + 1) (j + 1)) := by rw [hch1]
        _ = (m + 2) * ((j + 1) * Nat.choose (m + 1) (j + 1)) := by ring
        _ = (m + 2) * ((m + 1) * Nat.choose m j) := by rw [hch2]
        _ = _ := by ring
    have hchR : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (Nat.choose (m + 2) (j + 2) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (Nat.choose m j : ℝ) := by
      have hcast : (((j + 2) * (j + 1) * Nat.choose (m + 2) (j + 2) : ℕ) : ℝ) =
          (((m + 2) * (m + 1) * Nat.choose m j : ℕ) : ℝ) := by exact_mod_cast hch
      push_cast at hcast ⊢; linarith
    have hsub : m + 2 - (j + 2) = m - j := by omega
    rw [hsub, pow_add]
    calc ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (t ^ j * t ^ 2) * (1 - t) ^ (m - j) *
            (Nat.choose (m + 2) (j + 2) : ℝ)
        = (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * (Nat.choose (m + 2) (j + 2) : ℝ)) *
            (t ^ 2 * (t ^ j * (1 - t) ^ (m - j))) := by ring
      _ = (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (Nat.choose m j : ℝ)) *
            (t ^ 2 * (t ^ j * (1 - t) ^ (m - j))) := by rw [hchR]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernstein_moment_zero m t, mul_one]

/-- Exact Bernstein variance identity on `[0, 1]`:
`∑_{j=0}^K (j / K - t)² * t^j (1 - t)^{K - j} C(K, j) = t (1 - t) / K ≤ 1 / (4 K)`. -/
lemma bernstein_variance_le {K : ℕ} (hK : 2 ≤ K) {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    ∑ j ∈ Finset.range (K + 1),
        ((j : ℝ) / (K : ℝ) - t) ^ 2 * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) ≤
      1 / (4 * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 := bernstein_moment_zero K t
  have hm1 := bernstein_moment_one (by omega : 1 ≤ K) t
  have hm2 := bernstein_moment_two_fall hK t
  have hexp : ∑ j ∈ Finset.range (K + 1),
        ((j : ℝ) / (K : ℝ) - t) ^ 2 * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) =
      t * (1 - t) / (K : ℝ) := by
    have hpt : ∀ j ∈ Finset.range (K + 1),
        ((j : ℝ) / (K : ℝ) - t) ^ 2 * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) =
        (1 / (K : ℝ) ^ 2) *
          ((j : ℝ) * ((j : ℝ) - 1) * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) +
        ((1 - 2 * (K : ℝ) * t) / (K : ℝ) ^ 2) *
          ((j : ℝ) * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) +
        t ^ 2 * (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := fun j _ => by
      field_simp [hK_pos.ne']; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm2, hm1, hm0]
    field_simp [hK_pos.ne']; ring
  rw [hexp]
  have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  calc t * (1 - t) / (K : ℝ) ≤ (1 / 4) / (K : ℝ) := div_le_div_of_nonneg_right hq hK_pos.le
    _ = 1 / (4 * (K : ℝ)) := by ring

/-- Exact 1D second-order Taylor remainder on `[a, b]` for any `C²` function with `|h''| ≤ M_2`. -/
private lemma abs_sub_linear_le_of_second_deriv_le {a b M_2 : ℝ} (_hM2 : 0 ≤ M_2)
    {h h' h'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt h' (h'' x) x)
    (hbd2 : ∀ x ∈ Set.Icc a b, |h'' x| ≤ M_2)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    |h y - h x - h' x * (y - x)| ≤ (M_2 / 2) * (y - x) ^ 2 := by
  set g_pos : ℝ → ℝ := fun w => (M_2 / 2) * (w - x) ^ 2 - (h w - h x - h' x * (w - x))
  set g_neg : ℝ → ℝ := fun w => (M_2 / 2) * (w - x) ^ 2 + (h w - h x - h' x * (w - x))
  have hcont_h : ContinuousOn h (Set.Icc x y) := fun w hw =>
    (hd1 w ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩).continuousAt.continuousWithinAt
  have hcont_r : ContinuousOn (fun w => h w - h x - h' x * (w - x)) (Set.Icc x y) :=
    (hcont_h.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hcont_q : ContinuousOn (fun w => (M_2 / 2) * (w - x) ^ 2) (Set.Icc x y) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
  have hd_q : ∀ w : ℝ, HasDerivAt (fun t : ℝ => (M_2 / 2) * (t - x) ^ 2) (M_2 * (w - x)) w :=
    fun w => by
      have h1 := ((hasDerivAt_pow 2 (w - x)).comp w ((hasDerivAt_id w).sub_const x)).const_mul
        (M_2 / 2)
      refine h1.congr_deriv ?_; ring
  have hd_r : ∀ w ∈ Set.Icc a b,
      HasDerivAt (fun t : ℝ => h t - h x - h' x * (t - x)) (h' w - h' x) w := fun w hw => by
    have h1 := ((hd1 w hw).sub_const (h x)).sub
      (((hasDerivAt_id w).sub_const x).const_mul (h' x))
    refine h1.congr_deriv ?_; ring
  have hmono_p : MonotoneOn g_pos (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) (hcont_q.sub hcont_r) ?_ ?_
    · intro w hw; rw [interior_Icc] at hw
      have hw' : w ∈ Set.Icc a b := ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
      exact ((hd_q w).sub (hd_r w hw')).differentiableAt.differentiableWithinAt
    · intro w hw; rw [interior_Icc] at hw
      have hw' : w ∈ Set.Icc a b := ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
      dsimp only [g_pos]
      rw [show (fun t : ℝ => (M_2 / 2) * (t - x) ^ 2 - (h t - h x - h' x * (t - x))) =
        (fun t : ℝ => (M_2 / 2) * (t - x) ^ 2) - (fun t : ℝ => h t - h x - h' x * (t - x))
        from rfl, ((hd_q w).sub (hd_r w hw')).deriv]
      have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b)
        (f := h') (f' := h'') (C := M_2) (fun z hz => (hd2 z hz).hasDerivWithinAt)
        (fun z hz => by simpa [Real.norm_eq_abs] using hbd2 z hz) (convex_Icc a b) hx hw'
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.1.le)] at hseg
      linarith [(le_abs_self (h' w - h' x)).trans hseg]
  have hmono_n : MonotoneOn g_neg (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y) (hcont_q.add hcont_r) ?_ ?_
    · intro w hw; rw [interior_Icc] at hw
      have hw' : w ∈ Set.Icc a b := ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
      exact ((hd_q w).add (hd_r w hw')).differentiableAt.differentiableWithinAt
    · intro w hw; rw [interior_Icc] at hw
      have hw' : w ∈ Set.Icc a b := ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
      dsimp only [g_neg]
      rw [show (fun t : ℝ => (M_2 / 2) * (t - x) ^ 2 + (h t - h x - h' x * (t - x))) =
        (fun t : ℝ => (M_2 / 2) * (t - x) ^ 2) + (fun t : ℝ => h t - h x - h' x * (t - x))
        from rfl, ((hd_q w).add (hd_r w hw')).deriv]
      have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b)
        (f := h') (f' := h'') (C := M_2) (fun z hz => (hd2 z hz).hasDerivWithinAt)
        (fun z hz => by simpa [Real.norm_eq_abs] using hbd2 z hz) (convex_Icc a b) hx hw'
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.1.le)] at hseg
      linarith [(neg_le_abs (h' w - h' x)).trans hseg]
  have hp := hmono_p ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hn := hmono_n ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  simp only [g_pos, g_neg, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, add_zero] at hp hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_sub_linear_le_of_second_deriv {a b M_2 : ℝ} (hM2 : 0 ≤ M_2) {h h' h'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt h (h' x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt h' (h'' x) x)
    (hbd2 : ∀ x ∈ Set.Icc a b, |h'' x| ≤ M_2)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    |h v - h u - h' u * (v - u)| ≤ (M_2 / 2) * (v - u) ^ 2 := by
  rcases le_total u v with huv | hvu
  · exact abs_sub_linear_le_of_second_deriv_le hM2 hd1 hd2 hbd2 hu hv huv
  · set r : ℝ → ℝ := fun w => h (-w)
    set r' : ℝ → ℝ := fun w => -h' (-w)
    set r'' : ℝ → ℝ := fun w => h'' (-w)
    have hr1 : ∀ x ∈ Set.Icc (-b) (-a), HasDerivAt r (r' x) x := fun x hx => by
      have h1 := (hd1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (hasDerivAt_neg x)
      exact h1.congr_deriv (by dsimp only [r']; ring)
    have hr2 : ∀ x ∈ Set.Icc (-b) (-a), HasDerivAt r' (r'' x) x := fun x hx => by
      have h1 := ((hd2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (hasDerivAt_neg x)).neg
      exact h1.congr_deriv (by dsimp only [r'']; ring)
    have hrbd : ∀ x ∈ Set.Icc (-b) (-a), |r'' x| ≤ M_2 := fun x hx =>
      hbd2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hres := abs_sub_linear_le_of_second_deriv_le hM2 hr1 hr2 hrbd
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ (by linarith : -u ≤ -v)
    dsimp only [r, r'] at hres
    simp only [neg_neg] at hres
    have h1 : h v - h u - -h' u * (-v - -u) = h v - h u - h' u * (v - u) := by ring
    have h2 : (-v - -u) ^ 2 = (v - u) ^ 2 := by ring
    rwa [h1, h2] at hres

/-- **Explicit Uniform Approximation Bound for `bernsteinPoly L K h` on `[1, e^L]`:**
For any `C²` function `h` on `[1, e^L]` with `|h'' u| ≤ M_2` and any `K ≥ 2`:
`|(bernsteinPoly L K h).eval u - h u| ≤ (exp L - 1)² * M_2 / (8 * K)` for all `u ∈ [1, e^L]`! -/
lemma abs_eval_bernsteinPoly_sub_le {L M_2 : ℝ} (hL : 0 < L) (hM2 : 0 ≤ M_2) {K : ℕ} (hK : 2 ≤ K)
    {h h' h'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp L), HasDerivAt h (h' x) x)
    (hd2 : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp L), HasDerivAt h' (h'' x) x)
    (hbd2 : ∀ x ∈ Set.Icc (1 : ℝ) (Real.exp L), |h'' x| ≤ M_2)
    {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) (Real.exp L)) :
    |(bernsteinPoly L K h).eval u - h u| ≤ (Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ)) := by
  have heL_gt1 : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hden_pos : 0 < Real.exp L - 1 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℝ := (u - 1) / (Real.exp L - 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hu.1]) hden_pos.le
  have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hu.2])
  have h1mt : 1 - t = (Real.exp L - u) / (Real.exp L - 1) := by
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have heval : (bernsteinPoly L K h).eval u =
      ∑ j ∈ Finset.range (K + 1),
        h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := by
    unfold bernsteinPoly
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    have ht_eq : 1 / (Real.exp L - 1) * (u - 1) = t := by dsimp only [t]; ring
    have h1mt_eq : 1 / (Real.exp L - 1) * (Real.exp L - u) = 1 - t := by rw [h1mt]; ring
    rw [ht_eq, h1mt_eq]; ring
  have hlin_zero : ∑ j ∈ Finset.range (K + 1),
      (h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)) *
        (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) = 0 := by
    have hpt : ∀ j ∈ Finset.range (K + 1),
        (h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) =
        (h' u * (Real.exp L - 1) / (K : ℝ)) *
          ((j : ℝ) * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) -
        (h' u * (Real.exp L - 1) * t) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := fun j _ => by
      have hu_eq : (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u =
          (Real.exp L - 1) * ((j : ℝ) / (K : ℝ) - t) := by
        dsimp only [t]; field_simp [hden_pos.ne', hK_pos.ne']; ring
      rw [hu_eq]; field_simp [hK_pos.ne']
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      bernstein_moment_one (by omega : 1 ≤ K) t, bernstein_moment_zero K t]
    field_simp [hK_pos.ne']; ring
  have hdiff : (bernsteinPoly L K h).eval u - h u =
      ∑ j ∈ Finset.range (K + 1),
        (h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - h u -
          h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := by
    rw [heval]
    have hhu : h u = ∑ j ∈ Finset.range (K + 1),
        h u * (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := by
      rw [← Finset.mul_sum, bernstein_moment_zero K t, mul_one]
    have hsub : ∀ j ∈ Finset.range (K + 1),
        (h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - h u -
          h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) =
        h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) -
        h u * (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) -
        (h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)) *
          (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := fun j _ => by ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlin_zero,
      sub_zero, ← hhu]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (K + 1),
      |(h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - h u -
        h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)) *
        (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ))| ≤
      ((M_2 / 2) * (Real.exp L - 1) ^ 2) *
        (((j : ℝ) / (K : ℝ) - t) ^ 2 * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hv_mem : 1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp L) := by
      constructor
      · have : 0 ≤ (Real.exp L - 1) * (j : ℝ) / (K : ℝ) := by positivity
        linarith
      · have hjK_r : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
        have hdiv : (Real.exp L - 1) * (j : ℝ) / (K : ℝ) ≤ Real.exp L - 1 := by
          rw [div_le_iff₀ hK_pos]; exact mul_le_mul_of_nonneg_left hjK_r hden_pos.le
        linarith
    have hrem := abs_sub_linear_le_of_second_deriv hM2 hd1 hd2 hbd2 hu hv_mem
    have hbw_nn : 0 ≤ t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg ht0 j) (pow_nonneg (by linarith) (K - j)))
        (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hbw_nn]
    have hdiff_eq : (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ) - u) ^ 2 =
        (Real.exp L - 1) ^ 2 * ((j : ℝ) / (K : ℝ) - t) ^ 2 := by
      have hu_eq : u = 1 + (Real.exp L - 1) * t := by
        dsimp only [t]; field_simp [hden_pos.ne']; ring
      rw [hu_eq]; ring
    calc |h (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - h u -
            h' u * ((1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ)) - u)| *
            (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ))
        ≤ ((M_2 / 2) * (1 + (Real.exp L - 1) * (j : ℝ) / (K : ℝ) - u) ^ 2) *
            (t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)) :=
          mul_le_mul_of_nonneg_right hrem hbw_nn
      _ = _ := by rw [hdiff_eq]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  calc ((M_2 / 2) * (Real.exp L - 1) ^ 2) *
          ∑ j ∈ Finset.range (K + 1),
            ((j : ℝ) / (K : ℝ) - t) ^ 2 * t ^ j * (1 - t) ^ (K - j) * (Nat.choose K j : ℝ)
      ≤ ((M_2 / 2) * (Real.exp L - 1) ^ 2) * (1 / (4 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (bernstein_variance_le hK ht0 ht1) (by positivity)
    _ = (Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ)) := by ring



/-- Exact `C²` derivative bounds on `[1, e^L]` for `h(u) = dirSine1D L m₀ (log u - L / 2) / u`:
`exp(s) * h(exp s) = dirSine1D L m₀ (s - L / 2)`, `|h u| ≤ √(2 / L)`, and
`|h'' u| ≤ √(2 / L) * (ω² + 3 ω + 2)` where `ω = π (m₀ + 1) / L`. -/
lemma dirSine1D_log_div_deriv_bounds {L : ℝ} (hL : 0 < L) (m₀ : ℕ) :
    let ω : ℝ := Real.pi * ((m₀ : ℝ) + 1) / L
    let h : ℝ → ℝ := fun u => dirSine1D L m₀ (Real.log u - L / 2) / u
    let h' : ℝ → ℝ := fun u =>
      (deriv (dirSine1D L m₀) (Real.log u - L / 2) - dirSine1D L m₀ (Real.log u - L / 2)) / u ^ 2
    let h'' : ℝ → ℝ := fun u =>
      (-ω ^ 2 * dirSine1D L m₀ (Real.log u - L / 2) -
        3 * deriv (dirSine1D L m₀) (Real.log u - L / 2) +
        2 * dirSine1D L m₀ (Real.log u - L / 2)) / u ^ 3
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), |h u| ≤ Real.sqrt (2 / L)) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), HasDerivAt h (h' u) u) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), HasDerivAt h' (h'' u) u) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L),
      |h'' u| ≤ Real.sqrt (2 / L) * (ω ^ 2 + 3 * ω + 2)) := by
  intro ω h h' h''
  have hg_b : ∀ s : ℝ, |dirSine1D L m₀ s| ≤ Real.sqrt (2 / L) := fun s => by
    unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hg'_eq : ∀ s : ℝ, deriv (dirSine1D L m₀) s =
      Real.sqrt (2 / L) * ω * Real.cos (Real.pi * ((m₀ : ℝ) + 1) * (s + L / 2) / L) := fun s =>
    (dirSine1D_hasDerivAt_first L m₀ s).deriv
  have hg'_b : ∀ s : ℝ, |deriv (dirSine1D L m₀) s| ≤ Real.sqrt (2 / L) * ω := fun s => by
    rw [hg'_eq s, abs_mul, abs_of_nonneg (by dsimp only [ω]; positivity)]
    exact mul_le_of_le_one_right (by dsimp only [ω]; positivity) (Real.abs_cos_le_one _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    dsimp only [h]; rw [abs_div, abs_of_pos hu_pos]
    exact (div_le_self (abs_nonneg _) hu.1).trans (hg_b _)
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hlog : HasDerivAt (fun x : ℝ => Real.log x - L / 2) u⁻¹ u :=
      (Real.hasDerivAt_log hu_pos.ne').sub_const (L / 2)
    have hg1 : HasDerivAt (fun x : ℝ => dirSine1D L m₀ (Real.log x - L / 2))
        (deriv (dirSine1D L m₀) (Real.log u - L / 2) * u⁻¹) u := by
      have hd : HasDerivAt (dirSine1D L m₀) (deriv (dirSine1D L m₀) (Real.log u - L / 2))
          (Real.log u - L / 2) :=
        ((dirSine1D_contDiff L m₀).differentiable (by simp) (Real.log u - L / 2)).hasDerivAt
      have hc : HasDerivAt (dirSine1D L m₀ ∘ fun x : ℝ => Real.log x - L / 2)
          (deriv (dirSine1D L m₀) (Real.log u - L / 2) * u⁻¹) u := hd.comp u hlog
      exact hc
    have hdiv := hg1.div (hasDerivAt_id u) hu_pos.ne'
    refine hdiv.congr_deriv ?_
    dsimp only [h', id]; field_simp [hu_pos.ne']
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log x - L / 2) u⁻¹ u :=
      (Real.hasDerivAt_log hu_pos.ne').sub_const (L / 2)
    have hg1 : HasDerivAt (fun x : ℝ => dirSine1D L m₀ (Real.log x - L / 2))
        (deriv (dirSine1D L m₀) (Real.log u - L / 2) * u⁻¹) u := by
      have hd : HasDerivAt (dirSine1D L m₀) (deriv (dirSine1D L m₀) (Real.log u - L / 2))
          (Real.log u - L / 2) :=
        ((dirSine1D_contDiff L m₀).differentiable (by simp) (Real.log u - L / 2)).hasDerivAt
      have hc : HasDerivAt (dirSine1D L m₀ ∘ fun x : ℝ => Real.log x - L / 2)
          (deriv (dirSine1D L m₀) (Real.log u - L / 2) * u⁻¹) u := hd.comp u hlog
      exact hc
    have hg2 : HasDerivAt (fun x : ℝ => deriv (dirSine1D L m₀) (Real.log x - L / 2))
        ((-ω ^ 2 * dirSine1D L m₀ (Real.log u - L / 2)) * u⁻¹) u := by
      have hd := dirSine1D_hasDerivAt_second L m₀ (Real.log u - L / 2)
      have hc : HasDerivAt (deriv (dirSine1D L m₀) ∘ fun x : ℝ => Real.log x - L / 2)
          ((-(Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 * dirSine1D L m₀ (Real.log u - L / 2)) *
            u⁻¹) u := hd.comp u hlog
      exact hc
    have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      have := hasDerivAt_pow 2 u
      simpa using this
    have hdiv := (hg2.sub hg1).div hpow2 hu2_ne
    refine hdiv.congr_deriv ?_
    dsimp only [h'', Pi.sub_apply]; field_simp [hu_pos.ne']; ring
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu3_ge1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu.1
    dsimp only [h'']; rw [abs_div, abs_of_pos (pow_pos hu_pos 3)]
    refine (div_le_self (abs_nonneg _) hu3_ge1).trans ?_
    have htri : |-ω ^ 2 * dirSine1D L m₀ (Real.log u - L / 2) -
          3 * deriv (dirSine1D L m₀) (Real.log u - L / 2) +
          2 * dirSine1D L m₀ (Real.log u - L / 2)| ≤
        |-ω ^ 2 * dirSine1D L m₀ (Real.log u - L / 2)| +
          |3 * deriv (dirSine1D L m₀) (Real.log u - L / 2)| +
          |2 * dirSine1D L m₀ (Real.log u - L / 2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h1 : |-ω ^ 2 * dirSine1D L m₀ (Real.log u - L / 2)| ≤
        Real.sqrt (2 / L) * ω ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ω)]
      calc ω ^ 2 * |dirSine1D L m₀ (Real.log u - L / 2)|
          ≤ ω ^ 2 * Real.sqrt (2 / L) := mul_le_mul_of_nonneg_left (hg_b _) (sq_nonneg ω)
        _ = Real.sqrt (2 / L) * ω ^ 2 := mul_comm _ _
    have h2 : |3 * deriv (dirSine1D L m₀) (Real.log u - L / 2)| ≤
        Real.sqrt (2 / L) * (3 * ω) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |deriv (dirSine1D L m₀) (Real.log u - L / 2)|
          ≤ 3 * (Real.sqrt (2 / L) * ω) := mul_le_mul_of_nonneg_left (hg'_b _) (by norm_num)
        _ = Real.sqrt (2 / L) * (3 * ω) := by ring
    have h3 : |2 * dirSine1D L m₀ (Real.log u - L / 2)| ≤ Real.sqrt (2 / L) * 2 := by
      rw [abs_mul, abs_two]
      calc 2 * |dirSine1D L m₀ (Real.log u - L / 2)|
          ≤ 2 * Real.sqrt (2 / L) := mul_le_mul_of_nonneg_left (hg_b _) zero_le_two
        _ = Real.sqrt (2 / L) * 2 := mul_comm _ _
    linarith

/-- **Quantitative 3D Real Laplace Inversion via Bernstein Polynomials on `[1, e^L]`:**
Given uniform bounds on
`|∫_{Q_L} W(x) exp((1 + n) (x 0 + L / 2)) dirSine1D L p (x 1) dirSine1D L q (x 2)|`
`≤ η * exp((n + 2) * L)` for `0 ≤ n ≤ K` (`K ≥ 2`), recovers an explicit upper bound on the 3D
Dirichlet-sine mode `|dirSineCoeff L W ![m₀, p, q]|` with polynomial `O((m₀ + 1)² / K)` Bernstein
error and single-exponential `((3 e^L + 1) / (e^L - 1))^K * η` moment amplification. -/
lemma abs_dirSineCoeff_le_of_laplace_moments
    {L M_W η : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hη : 0 ≤ η)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (m₀ p q K : ℕ) (hK : 2 ≤ K)
    (hmom : ∀ n : ℕ, n ≤ K →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
        η * Real.exp (((n : ℝ) + 2) * L)) :
    |dirSineCoeff L W ![m₀, p, q]| ≤
      (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
        ((Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2)) /
        (8 * (K : ℝ)) +
      η * Real.exp (2 * L) * Real.sqrt (2 / L) *
        ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
  set ω : ℝ := Real.pi * ((m₀ : ℝ) + 1) / L
  set h : ℝ → ℝ := fun u => dirSine1D L m₀ (Real.log u - L / 2) / u
  have ⟨hh_b, hd1, hd2, hh2_b⟩ := dirSine1D_log_div_deriv_bounds hL m₀
  set P : ℝ[X] := bernsteinPoly L K h
  set M_2 : ℝ := Real.sqrt (2 / L) * (ω ^ 2 + 3 * ω + 2)
  have hM2_nn : 0 ≤ M_2 := by dsimp only [M_2, ω]; positivity
  have hdeg : P.natDegree ≤ K := natDegree_bernsteinPoly_le L K h
  -- Rewrite `dirSine3D L ![m₀, p, q] x` via `exp(x 0 + L / 2) * h(exp(x 0 + L / 2))`:
  have hh_exp : ∀ x : R3, Real.exp (x 0 + L / 2) * h (Real.exp (x 0 + L / 2)) =
      dirSine1D L m₀ (x 0) := fun x => by
    dsimp only [h]
    rw [Real.log_exp, add_sub_cancel_right, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hS_cont : Continuous (fun x : R3 => dirSine1D L p (x 1) * dirSine1D L q (x 2)) :=
    ((dirSine1D_contDiff L p).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
      ((dirSine1D_contDiff L q).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hexp0_c : Continuous (fun x : R3 => Real.exp (x 0 + L / 2)) :=
    Real.continuous_exp.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)
  have hP_c : Continuous (fun x : R3 => P.eval (Real.exp (x 0 + L / 2))) :=
    P.continuous.comp hexp0_c
  have hsplit : dirSineCoeff L W ![m₀, p, q] =
      (∫ x in boxSetND b3 L, W x *
        (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (dirSine1D L p (x 1) * dirSine1D L q (x 2))) +
      (∫ x in boxSetND b3 L, W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (dirSine1D L p (x 1) * dirSine1D L q (x 2))) := by
    have hi1 : IntegrableOn (fun x : R3 => W x *
        (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (dirSine1D L p (x 1) * dirSine1D L q (x 2))) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((hW.mul (((dirSine1D_contDiff L m₀).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub
          (hexp0_c.mul hP_c))).mul hS_cont)
    have hi2 : IntegrableOn (fun x : R3 => W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (dirSine1D L p (x 1) * dirSine1D L q (x 2))) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L ((hW.mul (hexp0_c.mul hP_c)).mul hS_cont)
    rw [← integral_add hi1 hi2]
    unfold dirSineCoeff dirSine3D
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  -- Term 1: Bernstein approximation error over `boxSetND b3 L`:
  have hterm1 : |∫ x in boxSetND b3 L, W x *
        (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
      (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * M_2) / (8 * (K : ℝ)) := by
    set C_err : ℝ := M_W * Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ))) * (2 / L)
    have hnorm : |∫ x in boxSetND b3 L, W x *
          (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          (dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
        ∫ _x in boxSetND b3 L, C_err := by
      have h1 : |∫ x in boxSetND b3 L, W x *
            (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
            (dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
          ∫ x in boxSetND b3 L, |W x *
            (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
            (dirSine1D L p (x 1) * dirSine1D L q (x 2))| := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
          (f := fun x : R3 => W x *
            (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
            (dirSine1D L p (x 1) * dirSine1D L q (x 2)))
          (μ := volume.restrict (boxSetND b3 L))
      have hi_abs : IntegrableOn (fun x : R3 => |W x *
            (dirSine1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
            (dirSine1D L p (x 1) * dirSine1D L q (x 2))|) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L
          ((hW.mul (((dirSine1D_contDiff L m₀).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub
            (hexp0_c.mul hP_c))).mul hS_cont).abs
      have hi_c : IntegrableOn (fun _ : R3 => C_err) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L continuous_const
      refine h1.trans (MeasureTheory.setIntegral_mono_on hi_abs hi_c
        (measurableSet_boxSetND b3 L) fun x hx => ?_)
      have hxcl : x ∈ closedBox3 L := dfh_boxSetND_subset_closedBox3 hx
      have h0 := dfh_mem_closedBox3_coord hxcl 0
      have hu_mem : Real.exp (x 0 + L / 2) ∈ Set.Icc (1 : ℝ) (Real.exp L) :=
        ⟨Real.one_le_exp (by linarith [h0.1]), Real.exp_le_exp.mpr (by linarith [h0.2])⟩
      have hbern := abs_eval_bernsteinPoly_sub_le hL hM2_nn hK hd1 hd2 hh2_b hu_mem
      have hdiff_eq : dirSine1D L m₀ (x 0) -
            Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2)) =
          Real.exp (x 0 + L / 2) *
            (h (Real.exp (x 0 + L / 2)) - P.eval (Real.exp (x 0 + L / 2))) := by
        rw [← hh_exp x]; ring
      have hS_b : |dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤ 2 / L := by
        rw [abs_mul]
        have hds : ∀ (m : ℕ) (t : ℝ), |dirSine1D L m t| ≤ Real.sqrt (2 / L) := fun m t => by
          unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
        calc |dirSine1D L p (x 1)| * |dirSine1D L q (x 2)|
            ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (hds _ _) (hds _ _) (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 / L := Real.mul_self_sqrt (by positivity)
      rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
      have hmid : |W x| * (Real.exp (x 0 + L / 2) *
            |P.eval (Real.exp (x 0 + L / 2)) - h (Real.exp (x 0 + L / 2))|) ≤
          M_W * (Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ)))) :=
        mul_le_mul (hW_b x hxcl)
          (mul_le_mul hu_mem.2 hbern (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity) hMW
      calc |W x| * (Real.exp (x 0 + L / 2) *
              |P.eval (Real.exp (x 0 + L / 2)) - h (Real.exp (x 0 + L / 2))|) *
              |dirSine1D L p (x 1) * dirSine1D L q (x 2)|
          ≤ (M_W * (Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ))))) * (2 / L) :=
            mul_le_mul hmid hS_b (abs_nonneg _) (by positivity)
        _ = C_err := by dsimp only [C_err]; ring
    have hconst : ∫ _x in boxSetND b3 L, C_err =
        (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * M_2) / (8 * (K : ℝ)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
      dsimp only [C_err]; field_simp [hL.ne']
    exact hnorm.trans_eq hconst
  -- Term 2: Polynomial moment sum bounded by `polyMajorantNorm P (exp L)`:
  have hterm2 : |∫ x in boxSetND b3 L, W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
      η * Real.exp (2 * L) * Real.sqrt (2 / L) *
        ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
    have hP_sum : ∀ x : R3, W x * (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          (dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
        ∑ n ∈ Finset.range (K + 1), P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirSine1D L q (x 2)) := fun x => by
      have hev : P.eval (Real.exp (x 0 + L / 2)) =
          ∑ n ∈ Finset.range (K + 1), P.coeff n * (Real.exp (x 0 + L / 2)) ^ n :=
        Polynomial.eval_eq_sum_range' (by omega : P.natDegree < K + 1) _
      rw [hev, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hexp_n : Real.exp (x 0 + L / 2) * (Real.exp (x 0 + L / 2)) ^ n =
          Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      calc W x * (Real.exp (x 0 + L / 2) * (P.coeff n * (Real.exp (x 0 + L / 2)) ^ n)) *
            (dirSine1D L p (x 1) * dirSine1D L q (x 2))
          = P.coeff n * (W x * (Real.exp (x 0 + L / 2) * (Real.exp (x 0 + L / 2)) ^ n) *
              dirSine1D L p (x 1) * dirSine1D L q (x 2)) := by ring
        _ = _ := by rw [hexp_n]
    have hint_n : ∀ n ∈ Finset.range (K + 1), IntegrableOn (fun x : R3 => P.coeff n *
        (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2))) (boxSetND b3 L) volume := fun n _ =>
      integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul
        (((hW.mul (Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))).mul
          ((dirSine1D_contDiff L p).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          ((dirSine1D_contDiff L q).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hP_sum),
      sl_integral_finset_sum (Finset.range (K + 1)) hint_n]
    have hsum_abs : |∑ n ∈ Finset.range (K + 1), ∫ x in boxSetND b3 L, P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
        η * Real.exp (2 * L) * polyMajorantNorm P (Real.exp L) := by
      have h1 := Finset.abs_sum_le_sum_abs (fun n => ∫ x in boxSetND b3 L, P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirSine1D L q (x 2))) (Finset.range (K + 1))
      have h2 : ∑ n ∈ Finset.range (K + 1), |∫ x in boxSetND b3 L, P.coeff n *
            (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
              dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
          ∑ n ∈ Finset.range (K + 1),
            η * Real.exp (2 * L) * (|P.coeff n| * (Real.exp L) ^ n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [integral_const_mul, abs_mul]
        have hexp_eq : Real.exp (((n : ℝ) + 2) * L) = Real.exp (2 * L) * (Real.exp L) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        calc |P.coeff n| * |∫ x in boxSetND b3 L, W x *
                Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
                dirSine1D L p (x 1) * dirSine1D L q (x 2)|
            ≤ |P.coeff n| * (η * Real.exp (((n : ℝ) + 2) * L)) :=
              mul_le_mul_of_nonneg_left (hmom n hnK) (abs_nonneg _)
          _ = η * Real.exp (2 * L) * (|P.coeff n| * (Real.exp L) ^ n) := by
              rw [hexp_eq]; ring
      rw [← Finset.mul_sum, ← polyMajorantNorm_eq_sum_range P (Real.exp L)
        (by omega : P.natDegree < K + 1)] at h2
      exact h1.trans h2
    have hmaj := polyMajorantNorm_bernsteinPoly_le hL (Real.sqrt_nonneg _) (by omega : 1 ≤ K) hh_b
    calc _ ≤ η * Real.exp (2 * L) * polyMajorantNorm P (Real.exp L) := hsum_abs
      _ ≤ η * Real.exp (2 * L) *
            (Real.sqrt (2 / L) * ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K) :=
          mul_le_mul_of_nonneg_left hmaj (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  dsimp only [M_2, ω]; ring



private lemma neuCos1D_hasDerivAt_first (L : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (neuCos1D L n)
      (-Real.sqrt (neuWeight n / L) * (Real.pi * (n : ℝ) / L) *
        Real.sin (Real.pi * (n : ℝ) * (s + L / 2) / L)) s := by
  unfold neuCos1D
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * (n : ℝ) * (t + L / 2) / L)
      (Real.pi * (n : ℝ) / L) s := by
    have h0 : HasDerivAt (fun t : ℝ => t + L / 2) 1 s := (hasDerivAt_id s).add_const (L / 2)
    have hm := (h0.const_mul (Real.pi * (n : ℝ))).div_const L
    refine hm.congr_deriv ?_; ring
  have h2 := (Real.hasDerivAt_cos _).comp s h1
  have h3 := h2.const_mul (Real.sqrt (neuWeight n / L))
  refine h3.congr_deriv ?_; ring

private lemma neuCos1D_hasDerivAt_second (L : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (deriv (neuCos1D L n))
      (-(Real.pi * (n : ℝ) / L) ^ 2 * neuCos1D L n s) s := by
  have heq : deriv (neuCos1D L n) = fun t =>
      -Real.sqrt (neuWeight n / L) * (Real.pi * (n : ℝ) / L) *
        Real.sin (Real.pi * (n : ℝ) * (t + L / 2) / L) :=
    funext fun t => (neuCos1D_hasDerivAt_first L n t).deriv
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * (n : ℝ) * (t + L / 2) / L)
      (Real.pi * (n : ℝ) / L) s := by
    have h0 : HasDerivAt (fun t : ℝ => t + L / 2) 1 s := (hasDerivAt_id s).add_const (L / 2)
    have hm := (h0.const_mul (Real.pi * (n : ℝ))).div_const L
    refine hm.congr_deriv ?_; ring
  have h2 := (Real.hasDerivAt_sin _).comp s h1
  have h3 := h2.const_mul (-Real.sqrt (neuWeight n / L) * (Real.pi * (n : ℝ) / L))
  refine h3.congr_deriv ?_
  unfold neuCos1D; ring

/-- Derivatives and `C²` bound for `h(u) = neuCos1D L m₀ (log u - L / 2) / u` on `[1, e^L]`. -/
lemma neuCos1D_log_div_deriv_bounds {L : ℝ} (hL : 0 < L) (m₀ : ℕ) :
    let ω : ℝ := Real.pi * (m₀ : ℝ) / L
    let h : ℝ → ℝ := fun u => neuCos1D L m₀ (Real.log u - L / 2) / u
    let h' : ℝ → ℝ := fun u =>
      (deriv (neuCos1D L m₀) (Real.log u - L / 2) - neuCos1D L m₀ (Real.log u - L / 2)) / u ^ 2
    let h'' : ℝ → ℝ := fun u =>
      (-ω ^ 2 * neuCos1D L m₀ (Real.log u - L / 2) -
        3 * deriv (neuCos1D L m₀) (Real.log u - L / 2) +
        2 * neuCos1D L m₀ (Real.log u - L / 2)) / u ^ 3
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), |h u| ≤ Real.sqrt (2 / L)) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), HasDerivAt h (h' u) u) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L), HasDerivAt h' (h'' u) u) ∧
    (∀ u ∈ Set.Icc (1 : ℝ) (Real.exp L),
      |h'' u| ≤ Real.sqrt (2 / L) * (ω ^ 2 + 3 * ω + 2)) := by
  intro ω h h' h''
  have hsq_le : Real.sqrt (neuWeight m₀ / L) ≤ Real.sqrt (2 / L) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (neuWeight_le_two m₀) hL.le)
  have hg_b : ∀ s : ℝ, |neuCos1D L m₀ s| ≤ Real.sqrt (2 / L) := fun s =>
    abs_neuCos1D_le hL m₀ s
  have hg'_eq : ∀ s : ℝ, deriv (neuCos1D L m₀) s =
      -Real.sqrt (neuWeight m₀ / L) * ω * Real.sin (Real.pi * (m₀ : ℝ) * (s + L / 2) / L) :=
    fun s => (neuCos1D_hasDerivAt_first L m₀ s).deriv
  have hω_nn : 0 ≤ ω := by dsimp only [ω]; positivity
  have hg'_b : ∀ s : ℝ, |deriv (neuCos1D L m₀) s| ≤ Real.sqrt (2 / L) * ω := fun s => by
    rw [hg'_eq s, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg hω_nn]
    calc Real.sqrt (neuWeight m₀ / L) * ω * |Real.sin (Real.pi * (m₀ : ℝ) * (s + L / 2) / L)|
        ≤ Real.sqrt (2 / L) * ω * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsq_le hω_nn) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by positivity)
      _ = Real.sqrt (2 / L) * ω := mul_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    dsimp only [h]; rw [abs_div, abs_of_pos hu_pos]
    exact (div_le_self (abs_nonneg _) hu.1).trans (hg_b _)
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hlog : HasDerivAt (fun x : ℝ => Real.log x - L / 2) u⁻¹ u :=
      (Real.hasDerivAt_log hu_pos.ne').sub_const (L / 2)
    have hg1 : HasDerivAt (fun x : ℝ => neuCos1D L m₀ (Real.log x - L / 2))
        (deriv (neuCos1D L m₀) (Real.log u - L / 2) * u⁻¹) u := by
      have hd : HasDerivAt (neuCos1D L m₀) (deriv (neuCos1D L m₀) (Real.log u - L / 2))
          (Real.log u - L / 2) :=
        ((neuCos1D_contDiff L m₀).differentiable (by simp) (Real.log u - L / 2)).hasDerivAt
      have hcomp := HasDerivAt.comp u hd hlog
      exact hcomp
    have hdiv := hg1.div (hasDerivAt_id u) hu_pos.ne'
    refine hdiv.congr_deriv ?_
    dsimp only [h', id]; field_simp [hu_pos.ne']
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log x - L / 2) u⁻¹ u :=
      (Real.hasDerivAt_log hu_pos.ne').sub_const (L / 2)
    have hg1 : HasDerivAt (fun x : ℝ => neuCos1D L m₀ (Real.log x - L / 2))
        (deriv (neuCos1D L m₀) (Real.log u - L / 2) * u⁻¹) u := by
      have hd : HasDerivAt (neuCos1D L m₀) (deriv (neuCos1D L m₀) (Real.log u - L / 2))
          (Real.log u - L / 2) :=
        ((neuCos1D_contDiff L m₀).differentiable (by simp) (Real.log u - L / 2)).hasDerivAt
      have hcomp := HasDerivAt.comp u hd hlog
      exact hcomp
    have hg2 : HasDerivAt (fun x : ℝ => deriv (neuCos1D L m₀) (Real.log x - L / 2))
        ((-ω ^ 2 * neuCos1D L m₀ (Real.log u - L / 2)) * u⁻¹) u := by
      have hcomp :=
        HasDerivAt.comp u (neuCos1D_hasDerivAt_second L m₀ (Real.log u - L / 2)) hlog
      exact hcomp
    have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      have := hasDerivAt_pow 2 u; simpa using this
    have hdiv := (hg2.sub hg1).div hpow2 hu2_ne
    refine hdiv.congr_deriv ?_
    dsimp only [h'', Pi.sub_apply]; field_simp [hu_pos.ne']; ring
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu3_ge1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu.1
    dsimp only [h'']; rw [abs_div, abs_of_pos (pow_pos hu_pos 3)]
    refine (div_le_self (abs_nonneg _) hu3_ge1).trans ?_
    have htri : |-ω ^ 2 * neuCos1D L m₀ (Real.log u - L / 2) -
          3 * deriv (neuCos1D L m₀) (Real.log u - L / 2) +
          2 * neuCos1D L m₀ (Real.log u - L / 2)| ≤
        |-ω ^ 2 * neuCos1D L m₀ (Real.log u - L / 2)| +
          |3 * deriv (neuCos1D L m₀) (Real.log u - L / 2)| +
          |2 * neuCos1D L m₀ (Real.log u - L / 2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h1 : |-ω ^ 2 * neuCos1D L m₀ (Real.log u - L / 2)| ≤
        Real.sqrt (2 / L) * ω ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ω)]
      calc ω ^ 2 * |neuCos1D L m₀ (Real.log u - L / 2)|
          ≤ ω ^ 2 * Real.sqrt (2 / L) := mul_le_mul_of_nonneg_left (hg_b _) (sq_nonneg ω)
        _ = Real.sqrt (2 / L) * ω ^ 2 := mul_comm _ _
    have h2 : |3 * deriv (neuCos1D L m₀) (Real.log u - L / 2)| ≤
        Real.sqrt (2 / L) * (3 * ω) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |deriv (neuCos1D L m₀) (Real.log u - L / 2)|
          ≤ 3 * (Real.sqrt (2 / L) * ω) := mul_le_mul_of_nonneg_left (hg'_b _) (by norm_num)
        _ = Real.sqrt (2 / L) * (3 * ω) := by ring
    have h3 : |2 * neuCos1D L m₀ (Real.log u - L / 2)| ≤ Real.sqrt (2 / L) * 2 := by
      rw [abs_mul, abs_two]
      calc 2 * |neuCos1D L m₀ (Real.log u - L / 2)|
          ≤ 2 * Real.sqrt (2 / L) := mul_le_mul_of_nonneg_left (hg_b _) zero_le_two
        _ = Real.sqrt (2 / L) * 2 := mul_comm _ _
    linarith

/-- **Quantitative 3D Real Laplace Inversion via Bernstein Polynomials (Neumann-Cosine Basis):**
Mirror of `abs_dirSineCoeff_le_of_laplace_moments` for `neuCosCoeff L W ![m₀, p, q]`. -/
lemma abs_neuCosCoeff_le_of_laplace_moments
    {L M_W η : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hη : 0 ≤ η)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (m₀ p q K : ℕ) (hK : 2 ≤ K)
    (hmom : ∀ n : ℕ, n ≤ K →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          neuCos1D L p (x 1) * neuCos1D L q (x 2)| ≤
        η * Real.exp (((n : ℝ) + 2) * L)) :
    |neuCosCoeff L W ![m₀, p, q]| ≤
      (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
        ((Real.pi * (m₀ : ℝ) / L) ^ 2 + 3 * (Real.pi * (m₀ : ℝ) / L) + 2)) /
        (8 * (K : ℝ)) +
      η * Real.exp (2 * L) * Real.sqrt (2 / L) *
        ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
  set ω : ℝ := Real.pi * (m₀ : ℝ) / L
  set h : ℝ → ℝ := fun u => neuCos1D L m₀ (Real.log u - L / 2) / u
  have ⟨hh_b, hd1, hd2, hh2_b⟩ := neuCos1D_log_div_deriv_bounds hL m₀
  set P : ℝ[X] := bernsteinPoly L K h
  set M_2 : ℝ := Real.sqrt (2 / L) * (ω ^ 2 + 3 * ω + 2)
  have hM2_nn : 0 ≤ M_2 := by dsimp only [M_2, ω]; positivity
  have hdeg : P.natDegree ≤ K := natDegree_bernsteinPoly_le L K h
  have hh_exp : ∀ x : R3, Real.exp (x 0 + L / 2) * h (Real.exp (x 0 + L / 2)) =
      neuCos1D L m₀ (x 0) := fun x => by
    dsimp only [h]
    rw [Real.log_exp, add_sub_cancel_right, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hS_cont : Continuous (fun x : R3 => neuCos1D L p (x 1) * neuCos1D L q (x 2)) :=
    ((neuCos1D_contDiff L p).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
      ((neuCos1D_contDiff L q).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hexp0_c : Continuous (fun x : R3 => Real.exp (x 0 + L / 2)) :=
    Real.continuous_exp.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)
  have hP_c : Continuous (fun x : R3 => P.eval (Real.exp (x 0 + L / 2))) :=
    P.continuous.comp hexp0_c
  have hsplit : neuCosCoeff L W ![m₀, p, q] =
      (∫ x in boxSetND b3 L, W x *
        (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))) +
      (∫ x in boxSetND b3 L, W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))) := by
    have hpt : ∀ x : R3, W x * neuCos3D L ![m₀, p, q] x =
        (W x * (neuCos1D L m₀ (x 0) -
          Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          (neuCos1D L p (x 1) * neuCos1D L q (x 2))) +
        (W x * (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          (neuCos1D L p (x 1) * neuCos1D L q (x 2))) := fun x => by
      unfold neuCos3D
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hi1 : IntegrableOn (fun x : R3 => W x *
        (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((hW.mul (((neuCos1D_contDiff L m₀).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub (hexp0_c.mul hP_c))).mul
          hS_cont)
    have hi2 : IntegrableOn (fun x : R3 => W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L ((hW.mul (hexp0_c.mul hP_c)).mul hS_cont)
    unfold neuCosCoeff
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hi1 hi2]
  have hterm1 : |∫ x in boxSetND b3 L, W x *
      (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
      (neuCos1D L p (x 1) * neuCos1D L q (x 2))| ≤
      L ^ 3 * (M_W * (Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ)))) * (2 / L)) := by
    have hnorm : |∫ x in boxSetND b3 L, W x *
        (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))| ≤
        ∫ x in boxSetND b3 L, |W x *
        (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))| := by
      simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (f := fun x : R3 => W x *
          (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
          (neuCos1D L p (x 1) * neuCos1D L q (x 2)))
        (μ := volume.restrict (boxSetND b3 L))
    have hc1 : Continuous (fun x : R3 => |W x *
        (neuCos1D L m₀ (x 0) - Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2))|) :=
      ((hW.mul (((neuCos1D_contDiff L m₀).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub (hexp0_c.mul hP_c))).mul
        hS_cont).abs
    refine hnorm.trans ((MeasureTheory.setIntegral_mono_on
      (g := fun _ : R3 => M_W * (Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ)))) *
        (2 / L))
      (integrableOn_boxSetND_of_continuousR b3 L hc1)
      (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
      (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_)
    · have hxcl := dfh_boxSetND_subset_closedBox3 hx
      have hx0 := dfh_mem_closedBox3_coord hxcl 0
      set u : ℝ := Real.exp (x 0 + L / 2)
      have hu_mem : u ∈ Set.Icc (1 : ℝ) (Real.exp L) := by
        dsimp only [u]
        exact ⟨Real.one_le_exp (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
      have hdiff_eq : neuCos1D L m₀ (x 0) - u * P.eval u = u * (h u - P.eval u) := by
        rw [← hh_exp x]; ring
      have hbern := abs_eval_bernsteinPoly_sub_le hL hM2_nn hK hd1 hd2 hh2_b hu_mem
      have hdiff_le : |neuCos1D L m₀ (x 0) - u * P.eval u| ≤
          Real.exp L * ((Real.exp L - 1) ^ 2 * M_2 / (8 * (K : ℝ))) := by
        rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
        exact mul_le_mul hu_mem.2 hbern (abs_nonneg _) (Real.exp_pos L).le
      have hS_le : |neuCos1D L p (x 1) * neuCos1D L q (x 2)| ≤ 2 / L := by
        rw [abs_mul]
        calc |neuCos1D L p (x 1)| * |neuCos1D L q (x 2)|
            ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (abs_neuCos1D_le hL p (x 1)) (abs_neuCos1D_le hL q (x 2))
                (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 / L := Real.mul_self_sqrt (by positivity)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hW_b x hxcl) hdiff_le (abs_nonneg _) hMW)
        hS_le (abs_nonneg _) (by positivity)
    · rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
        volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity)]
  have hterm2 : |∫ x in boxSetND b3 L, W x *
      (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
      (neuCos1D L p (x 1) * neuCos1D L q (x 2))| ≤
      η * Real.exp (2 * L) * Real.sqrt (2 / L) *
        ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K := by
    have hP_sum : ∀ x : R3, W x *
        (Real.exp (x 0 + L / 2) * P.eval (Real.exp (x 0 + L / 2))) *
        (neuCos1D L p (x 1) * neuCos1D L q (x 2)) =
        ∑ n ∈ Finset.range (K + 1), P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            neuCos1D L p (x 1) * neuCos1D L q (x 2)) := fun x => by
      have hev : P.eval (Real.exp (x 0 + L / 2)) =
          ∑ n ∈ Finset.range (K + 1), P.coeff n * (Real.exp (x 0 + L / 2)) ^ n :=
        Polynomial.eval_eq_sum_range' (by omega : P.natDegree < K + 1) _
      rw [hev, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hexp_n : Real.exp (x 0 + L / 2) * (Real.exp (x 0 + L / 2)) ^ n =
          Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      calc W x * (Real.exp (x 0 + L / 2) * (P.coeff n * (Real.exp (x 0 + L / 2)) ^ n)) *
            (neuCos1D L p (x 1) * neuCos1D L q (x 2))
          = P.coeff n * (W x * (Real.exp (x 0 + L / 2) * (Real.exp (x 0 + L / 2)) ^ n) *
              neuCos1D L p (x 1) * neuCos1D L q (x 2)) := by ring
        _ = _ := by rw [hexp_n]
    have hint_n : ∀ n ∈ Finset.range (K + 1), IntegrableOn (fun x : R3 => P.coeff n *
        (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          neuCos1D L p (x 1) * neuCos1D L q (x 2))) (boxSetND b3 L) volume := fun n _ =>
      integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul
        (((hW.mul (Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))).mul
          ((neuCos1D_contDiff L p).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          ((neuCos1D_contDiff L q).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hP_sum),
      sl_integral_finset_sum (Finset.range (K + 1)) hint_n]
    have hsum_abs : |∑ n ∈ Finset.range (K + 1), ∫ x in boxSetND b3 L, P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            neuCos1D L p (x 1) * neuCos1D L q (x 2))| ≤
        η * Real.exp (2 * L) * polyMajorantNorm P (Real.exp L) := by
      have h1 := Finset.abs_sum_le_sum_abs (fun n => ∫ x in boxSetND b3 L, P.coeff n *
          (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            neuCos1D L p (x 1) * neuCos1D L q (x 2))) (Finset.range (K + 1))
      have h2 : ∑ n ∈ Finset.range (K + 1), |∫ x in boxSetND b3 L, P.coeff n *
            (W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
              neuCos1D L p (x 1) * neuCos1D L q (x 2))| ≤
          ∑ n ∈ Finset.range (K + 1),
            η * Real.exp (2 * L) * (|P.coeff n| * (Real.exp L) ^ n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnK : n ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [integral_const_mul, abs_mul]
        have hexp_eq : Real.exp (((n : ℝ) + 2) * L) = Real.exp (2 * L) * (Real.exp L) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        calc |P.coeff n| * |∫ x in boxSetND b3 L, W x *
                Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
                neuCos1D L p (x 1) * neuCos1D L q (x 2)|
            ≤ |P.coeff n| * (η * Real.exp (((n : ℝ) + 2) * L)) :=
              mul_le_mul_of_nonneg_left (hmom n hnK) (abs_nonneg _)
          _ = η * Real.exp (2 * L) * (|P.coeff n| * (Real.exp L) ^ n) := by
              rw [hexp_eq]; ring
      rw [← Finset.mul_sum, ← polyMajorantNorm_eq_sum_range P (Real.exp L)
        (by omega : P.natDegree < K + 1)] at h2
      exact h1.trans h2
    have hmaj := polyMajorantNorm_bernsteinPoly_le hL (Real.sqrt_nonneg _) (by omega : 1 ≤ K) hh_b
    calc _ ≤ η * Real.exp (2 * L) * polyMajorantNorm P (Real.exp L) := hsum_abs
      _ ≤ η * Real.exp (2 * L) *
            (Real.sqrt (2 / L) * ((3 * Real.exp L + 1) / (Real.exp L - 1)) ^ K) :=
          mul_le_mul_of_nonneg_left hmaj (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  dsimp only [M_2, ω]; field_simp [hL.ne']


/-! #### Section 7.2: Evanescent Stability Core + Headline Theorems 2 & 3 -/

private lemma exp_three_lt_27 : Real.exp 3 < 27 := by
  have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he3]
  have h1 : Real.exp 1 ^ 3 < (2.8 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  linarith [h1, show (2.8 : ℝ) ^ 3 = 21.952 by norm_num]

private lemma log_log_gt_one_of_le_inv27 {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    3 < Real.log (1 / δ) ∧ 1 < Real.log (Real.log (1 / δ)) := by
  have h1 : (27 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]; linarith
  have h2 : Real.exp 3 < 1 / δ := lt_of_lt_of_le exp_three_lt_27 h1
  have hS : 3 < Real.log (1 / δ) := by
    have := Real.log_lt_log (Real.exp_pos 3) h2
    rwa [Real.log_exp] at this
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hT : 1 < Real.log (Real.log (1 / δ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) (lt_trans he1 hS)
    rwa [Real.log_exp] at this
  exact ⟨hS, hT⟩

private lemma bernstein_base_gt_three {L : ℝ} (hL : 0 < L) :
    3 < (3 * Real.exp L + 1) / (Real.exp L - 1) ∧
    1 < Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1)) := by
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hden : 0 < Real.exp L - 1 := by linarith
  have hB3 : 3 < (3 * Real.exp L + 1) / (Real.exp L - 1) := by
    rw [lt_div_iff₀ hden]; linarith
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : 1 < Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1)) := by
    have := Real.log_lt_log (Real.exp_pos 1) (lt_trans he1 hB3)
    rwa [Real.log_exp] at this
  exact ⟨hB3, hlog⟩

/-- Opaque Bernstein base `B(L) = (3 e^L + 1) / (e^L - 1) > 3`. -/
private noncomputable def dfhEvanB (L : ℝ) : ℝ :=
  (3 * Real.exp L + 1) / (Real.exp L - 1)

/-- Opaque DtN exponential rate `C₀(m) = 2 (m + 1) π + 1`. -/
private noncomputable def dfhEvanC0 (m : ℕ) : ℝ :=
  2 * ((m : ℝ) + 1) * Real.pi + 1

/-- Opaque divisor `D_N(m) = 2 (m + 1) C₀(m)`. -/
private noncomputable def dfhEvanDN (m : ℕ) : ℝ :=
  2 * ((m : ℝ) + 1) * dfhEvanC0 m

/-- Opaque rate-coefficient constant `C_c(L) = 8 (L / π) + 12`. -/
private noncomputable def dfhEvanCc (L : ℝ) : ℝ :=
  8 * (L / Real.pi) + 12

/-- Opaque model-error constant `C_E(L, m)`. -/
private noncomputable def dfhEvanCE (L : ℝ) (m : ℕ) : ℝ :=
  (Real.pi / L) *
    (16 * (m : ℝ) * (dfhEvanCc L + 1) ^ 3 + 16 * 9 + (m : ℝ) * (L / Real.pi) ^ 2)

/-- Opaque threshold `T₀(L, m) > 1` for uniform evanescent stability. -/
private noncomputable def dfhEvanT0 (L : ℝ) (m : ℕ) : ℝ :=
  max 100 (max (8 * Real.log (dfhEvanB L)) (max (4 * dfhEvanCc L)
    (max (4 * (L / Real.pi)) (max (2 * dfhEvanDN m)
      (max (1000 * Real.sqrt (2 * dfhEvanDN m) * dfhEvanCE L m)
        (1000 * Real.sqrt (2 * dfhEvanDN m)))))))

private lemma dfhEvan_pos_props {L : ℝ} {m : ℕ} (hL : 0 < L) (hm2 : 2 ≤ m) :
    3 < dfhEvanB L ∧ 1 < Real.log (dfhEvanB L) ∧ 1 < dfhEvanC0 m ∧ 1 < dfhEvanDN m ∧
      0 < dfhEvanCc L ∧ 0 < dfhEvanCE L m ∧ 1 < dfhEvanT0 L m := by
  have ⟨hB3, hlogB1⟩ := bernstein_base_gt_three hL
  change 3 < dfhEvanB L at hB3
  change 1 < Real.log (dfhEvanB L) at hlogB1
  have hC0 : 1 < dfhEvanC0 m := by
    unfold dfhEvanC0
    have : (0 : ℝ) < ((m : ℝ) + 1) * Real.pi := by positivity
    linarith only [this]
  have hDN : 1 < dfhEvanDN m := by
    unfold dfhEvanDN
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith only [this]
    nlinarith only [hC0, hm1]
  have hCc : 0 < dfhEvanCc L := by unfold dfhEvanCc; positivity
  have hCE : 0 < dfhEvanCE L m := by
    unfold dfhEvanCE
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hT0 : 1 < dfhEvanT0 L m := by
    unfold dfhEvanT0; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact ⟨hB3, hlogB1, hC0, hDN, hCc, hCE, hT0⟩

/-- Part 1 of evanescent parameter bounds: cutoff integer bounds and lower bounds on `√N_idx`. -/
private lemma evan_param_bounds_core {L k δ : ℝ} {m : ℕ}
    (hL : 0 < L) (_hk_nn : 0 ≤ k) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) (hm2 : 2 ≤ m)
    (hT0 : dfhEvanT0 L m ≤ Real.log (Real.log (1 / δ))) :
    let B : ℝ := dfhEvanB L
    let D_N : ℝ := dfhEvanDN m
    let C_c : ℝ := dfhEvanCc L
    let C_E : ℝ := dfhEvanCE L m
    let S : ℝ := Real.log (1 / δ)
    let T : ℝ := Real.log S
    let u : ℝ := T ^ ((1 : ℝ) / 5)
    let N_idx : ℕ := Nat.floor (S / D_N)
    let K : ℕ := Nat.floor (T / (4 * Real.log B))
    let M_cut : ℕ := Nat.floor u
    (16 ≤ N_idx ∧ 2 ≤ K ∧ 2 ≤ M_cut) ∧
    (u ^ 5 = T ∧ 2 ≤ u ∧ u / 2 ≤ (M_cut : ℝ) ∧ (M_cut : ℝ) ≤ u ∧ (M_cut : ℝ) ≤ T ∧
      Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2) ∧
    (T / (8 * Real.log B) ≤ (K : ℝ) ∧ (K : ℝ) ≤ T / (4 * Real.log B) ∧ (K : ℝ) ≤ T ∧
      B ^ K ≤ Real.exp (T / 4)) ∧
    (100 ≤ T ∧ S / (2 * D_N) ≤ (N_idx : ℝ) ∧ (N_idx : ℝ) ≤ S / D_N ∧
      Real.exp (T / 2) / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ) ∧
      (4 * C_c) * T ≤ Real.sqrt (N_idx : ℝ) ∧
      8 * T ≤ Real.sqrt (N_idx : ℝ) ∧
      4 * (L / Real.pi) * T ≤ Real.sqrt (N_idx : ℝ) ∧
      C_E * T ^ 3 / Real.sqrt (N_idx : ℝ) ≤ 1) := by
  intro B D_N C_c C_E S T u N_idx K M_cut
  have ⟨hS3, hT1⟩ := log_log_gt_one_of_le_inv27 hδ_pos hδ_le
  have ⟨hB3, hlogB1, _, hDN_gt1, _, hCE_pos, _⟩ := dfhEvan_pos_props hL hm2
  have hB_pos : 0 < B := by linarith only [hB3]
  have hlogB_pos : 0 < Real.log B := by linarith only [hlogB1]
  have hDN_pos : 0 < D_N := by linarith only [hDN_gt1]
  have hT_100 : 100 ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this; exact le_trans (le_max_left _ _) this
  have hT_pos : 0 < T := by linarith only [hT_100]
  have hS_pos : 0 < S := by linarith only [hS3]
  have hT_8logB : 8 * Real.log B ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) this
  have hT_4Cc : 4 * C_c ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      this
  have hT_4Lp : 4 * (L / Real.pi) ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) this
  have hT_2DN : 2 * D_N ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) this
  have hT_CE : 1000 * Real.sqrt (2 * D_N) * C_E ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this
    exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) this
  have hT_sqDN : 1000 * Real.sqrt (2 * D_N) ≤ T := by
    have : dfhEvanT0 L m ≤ T := hT0
    unfold dfhEvanT0 at this
    exact le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) this
  have hexpT : Real.exp T = S := Real.exp_log hS_pos
  have hexp_half : Real.exp (T / 2) ^ 2 = S := by
    rw [← Real.exp_nat_mul]; push_cast; rw [show (2 : ℝ) * (T / 2) = T by ring, hexpT]
  have hexpT2_ge_T4 : T ^ 4 / 384 ≤ Real.exp (T / 2) := by
    have hp := Real.pow_div_factorial_le_exp (T / 2) (by linarith only [hT_pos]) 4
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hf4] at hp
    linarith only [hp, show (T / 2) ^ 4 / 24 = T ^ 4 / 384 by ring]
  have hS_ge_T3 : T ^ 3 / 6 ≤ S := by
    have hp := Real.pow_div_factorial_le_exp T hT_pos.le 3
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hexpT, hf3] at hp; exact hp
  have hS_div_DN_ge32 : 32 ≤ S / D_N := by
    rw [le_div_iff₀ hDN_pos]
    have h1 : 32 * D_N ≤ 16 * T := by linarith only [hT_2DN]
    have hT2 : 10000 ≤ T ^ 2 := by nlinarith only [hT_100]
    have h2 : 16 * T ≤ T ^ 3 / 6 := by nlinarith only [hT2, hT_100]
    linarith only [h1, h2, hS_ge_T3]
  have hN_ge_half : S / (2 * D_N) ≤ (N_idx : ℝ) := by
    have hlt : S / D_N < (N_idx : ℝ) + 1 := Nat.lt_floor_add_one (S / D_N)
    have h1 : S / (2 * D_N) = (S / D_N) / 2 := by ring
    linarith only [hlt, h1, hS_div_DN_ge32]
  have hN_le : (N_idx : ℝ) ≤ S / D_N := Nat.floor_le (by positivity)
  have hN16 : 16 ≤ N_idx := by
    have h1 : S / (2 * D_N) = (S / D_N) / 2 := by ring
    have h16 : (16 : ℝ) ≤ (N_idx : ℝ) := by linarith only [hN_ge_half, h1, hS_div_DN_ge32]
    exact_mod_cast h16
  have hsqN_ge : Real.exp (T / 2) / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ) := by
    have hsq := Real.sqrt_le_sqrt hN_ge_half
    rw [Real.sqrt_div hS_pos.le, ← hexp_half, Real.sqrt_sq (Real.exp_pos _).le] at hsq
    exact hsq
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hT_pos _
  have hu5 : u ^ 5 = T := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt; push Not at hlt
    have h5 : u ^ 5 < 2 ^ 5 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    rw [hu5] at h5; linarith only [h5, hT_100]
  have hu_le_T : u ≤ T := by
    have h1 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith only [hu_ge2])
    have h2 : u ≤ u ^ 5 := by nlinarith only [h1, hu_pos]
    rwa [hu5] at h2
  have hM_le_u : (M_cut : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hM_ge_half : u / 2 ≤ (M_cut : ℝ) := by
    have hlt : u < (M_cut : ℝ) + 1 := Nat.lt_floor_add_one u
    linarith only [hlt, hu_ge2]
  have hM_ge2 : 2 ≤ M_cut := Nat.le_floor hu_ge2
  have hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2 := by
    have h1 : (M_cut : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_u 3
    have h2 : u ^ 3 ≤ (u ^ 2) ^ 2 := by
      have : (1 : ℝ) ≤ u := by linarith only [hu_ge2]
      calc u ^ 3 = u ^ 3 * 1 := (mul_one _).symm
        _ ≤ u ^ 3 * u := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (u ^ 2) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq (Real.sqrt_sq (sq_nonneg u))
  have hK_le : (K : ℝ) ≤ T / (4 * Real.log B) := Nat.floor_le (by positivity)
  have hK_ge_half : T / (8 * Real.log B) ≤ (K : ℝ) := by
    have hlt : T / (4 * Real.log B) < (K : ℝ) + 1 := Nat.lt_floor_add_one (T / (4 * Real.log B))
    have hge1 : 1 ≤ T / (8 * Real.log B) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT_8logB]
    have heq : T / (4 * Real.log B) = 2 * (T / (8 * Real.log B)) := by ring
    linarith only [hlt, hge1, heq]
  have hK_ge2 : 2 ≤ K := by
    have h2 : (2 : ℝ) ≤ T / (4 * Real.log B) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hT_8logB]
    exact Nat.le_floor h2
  have hK_le_T : (K : ℝ) ≤ T := by
    have h1 : T / (4 * Real.log B) ≤ T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hlogB1, hT_100]
    exact hK_le.trans h1
  have hBK_le : B ^ K ≤ Real.exp (T / 4) := by
    have h1 : B ^ K = Real.exp ((K : ℝ) * Real.log B) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos]; ring_nf
    rw [h1]; apply Real.exp_le_exp.mpr
    calc (K : ℝ) * Real.log B ≤ (T / (4 * Real.log B)) * Real.log B :=
          mul_le_mul_of_nonneg_right hK_le hlogB_pos.le
      _ = T / 4 := by field_simp [hlogB_pos.ne']
  have hsq2DN_pos : 0 < Real.sqrt (2 * D_N) := Real.sqrt_pos.mpr (by positivity)
  have hT3_div_sqDN : T ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 384 * Real.sqrt (2 * D_N) ≤ T := by linarith only [hT_sqDN, hsq2DN_pos]
    have h2 : T ^ 3 * Real.sqrt (2 * D_N) ≤ T ^ 4 / 384 := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T ^ 3)
      linarith only [hm, show T ^ 3 * T = T ^ 4 by ring]
    have h3 : T ^ 3 ≤ Real.exp (T / 2) / Real.sqrt (2 * D_N) := by
      rw [le_div_iff₀ hsq2DN_pos]; linarith only [h2, hexpT2_ge_T4]
    exact h3.trans hsqN_ge
  have hT23 : T ^ 2 ≤ T ^ 3 := by nlinarith only [hT_100, sq_nonneg T]
  have h4CcT : 4 * C_c * T ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 4 * C_c * T ≤ T ^ 2 := by
      exact (mul_le_mul_of_nonneg_right hT_4Cc hT_pos.le).trans_eq (by ring)
    exact (h1.trans hT23).trans hT3_div_sqDN
  have h8T : 8 * T ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 8 * T ≤ T ^ 2 := by nlinarith only [hT_100]
    exact (h1.trans hT23).trans hT3_div_sqDN
  have h4LpT : 4 * (L / Real.pi) * T ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : 4 * (L / Real.pi) * T ≤ T ^ 2 := by
      exact (mul_le_mul_of_nonneg_right hT_4Lp hT_pos.le).trans_eq (by ring)
    exact (h1.trans hT23).trans hT3_div_sqDN
  have hCE_le1 : C_E * T ^ 3 / Real.sqrt (N_idx : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N_idx)))]
    have h1 : 384 * Real.sqrt (2 * D_N) * C_E ≤ T := by
      have hnn : 0 ≤ Real.sqrt (2 * D_N) * C_E := mul_nonneg hsq2DN_pos.le hCE_pos.le
      linarith only [hT_CE, hnn]
    have h2 : C_E * T ^ 3 * Real.sqrt (2 * D_N) ≤ T ^ 4 / 384 := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T ^ 3)
      linarith only [hm,
        show T ^ 3 * (384 * Real.sqrt (2 * D_N) * C_E) =
          384 * (C_E * T ^ 3 * Real.sqrt (2 * D_N)) by ring,
        show T ^ 3 * T = T ^ 4 by ring]
    have h3 : C_E * T ^ 3 ≤ Real.exp (T / 2) / Real.sqrt (2 * D_N) := by
      rw [le_div_iff₀ hsq2DN_pos]; linarith only [h2, hexpT2_ge_T4]
    exact h3.trans hsqN_ge
  exact ⟨⟨hN16, hK_ge2, hM_ge2⟩,
    ⟨hu5, hu_ge2, hM_ge_half, hM_le_u, hM_le_u.trans hu_le_T, hM_sq3⟩,
    ⟨hK_ge_half, hK_le, hK_le_T, hBK_le⟩,
    ⟨hT_100, hN_ge_half, hN_le, hsqN_ge, h4CcT, h8T, h4LpT, hCE_le1⟩⟩

/-- Part 2 of evanescent parameter bounds: exponential DtN cancellation and `O(1/T)` error decay
(takes opaque parameters so `whnf` never unfolds `dfhEvan*` constants). -/
private lemma evan_param_bounds_decay
    {k δ B C₀ D_N S T u : ℝ} {m N_idx K M_cut : ℕ}
    (hk_nn : 0 ≤ k) (hδ_pos : 0 < δ) (hB_pos : 0 < B)
    (hS_eq : S = Real.log (1 / δ)) (hT_eq : T = Real.log S)
    (hS3 : 3 < S) (hT100 : 100 ≤ T) (hkT : k ≤ T)
    (hC0_pos : 0 < C₀) (hDN_eq : D_N = 2 * ((m : ℝ) + 1) * C₀) (hDN_pos : 0 < D_N)
    (hN16 : 16 ≤ N_idx) (hN_ge : S / (2 * D_N) ≤ (N_idx : ℝ)) (hN_le : (N_idx : ℝ) ≤ S / D_N)
    (hsqN_ge : Real.exp (T / 2) / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ))
    (hBK_le : B ^ K ≤ Real.exp (T / 4)) (hu5 : u ^ 5 = T) (hu_ge2 : 2 ≤ u)
    (hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2) :
    (Real.exp (C₀ * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≤
      Real.exp (-S / (2 * ((m : ℝ) + 1)))) ∧
    (B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ)) ≤
      4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T) ∧
    (B ^ K * (1 / (N_idx : ℝ)) ≤
      2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T) ∧
    (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
      Real.exp (-S / (2 * ((m : ℝ) + 1))) ≤
      2 ^ (2 * m) * (2 * ((m : ℝ) + 1)) ^ (2 * m + 3) *
        (Nat.factorial (2 * m + 3) : ℝ) / T) := by
  have hS_pos : 0 < S := by linarith only [hS3]
  have hT_pos : 0 < T := by linarith only [hT100]
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsq2DN_pos : 0 < Real.sqrt (2 * D_N) := Real.sqrt_pos.mpr (by positivity)
  have hexpT : Real.exp T = S := by rw [hT_eq, Real.exp_log hS_pos]
  have hT_le_S : T ≤ S := by have := Real.add_one_le_exp T; linarith only [this, hexpT]
  have hdtn_exp : Real.exp (C₀ * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≤
      Real.exp (-S / (2 * ((m : ℝ) + 1))) := by
    have hδ_eq : δ = Real.exp (-S) := by
      rw [hS_eq, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hδ_pow : δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) = Real.exp (-S / ((m : ℝ) + 1)) := by
      rw [hδ_eq, ← Real.exp_mul]; congr 1; ring
    rw [hδ_pow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hCN : C₀ * (N_idx : ℝ) ≤ S / (2 * ((m : ℝ) + 1)) := by
      calc C₀ * (N_idx : ℝ) ≤ C₀ * (S / D_N) := mul_le_mul_of_nonneg_left hN_le hC0_pos.le
        _ = S / (2 * ((m : ℝ) + 1)) := by
          rw [hDN_eq]; field_simp [hC0_pos.ne', show ((m : ℝ) + 1) ≠ 0 by positivity]
    have heq : S / (2 * ((m : ℝ) + 1)) + -S / ((m : ℝ) + 1) = -S / (2 * ((m : ℝ) + 1)) := by
      field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]; ring
    linarith only [hCN, heq]
  have hmod1 : B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ)) ≤
      4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T := by
    have hinvN : 1 / Real.sqrt (N_idx : ℝ) ≤ Real.sqrt (2 * D_N) / Real.exp (T / 2) := by
      rw [div_le_div_iff₀ hsqN_pos (Real.exp_pos _)]
      have hmul := (div_le_iff₀ hsq2DN_pos).mp hsqN_ge
      linarith only [hmul]
    have hexp_q : Real.exp (T / 4) / Real.exp (T / 2) = (Real.exp (T / 4))⁻¹ := by
      rw [← Real.exp_sub, show T / 4 - T / 2 = -(T / 4) by ring, Real.exp_neg]
    have hp4 := Real.pow_div_factorial_le_exp (T / 4) (by linarith only [hT_pos]) 4
    have hT4_inv : T ^ 4 * (Real.exp (T / 4))⁻¹ ≤ 4 ^ 4 * (Nat.factorial 4 : ℝ) := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have hf4_ne : (Nat.factorial 4 : ℝ) ≠ 0 := by positivity
      calc T ^ 4 = 4 ^ 4 * (Nat.factorial 4 : ℝ) * ((T / 4) ^ 4 / (Nat.factorial 4 : ℝ)) := by
            field_simp [hf4_ne]
        _ ≤ 4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.exp (T / 4) :=
            mul_le_mul_of_nonneg_left hp4 (by positivity)
    calc B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ))
        = B ^ K * T ^ 3 * (1 / Real.sqrt (N_idx : ℝ)) := by ring
      _ ≤ Real.exp (T / 4) * T ^ 3 * (Real.sqrt (2 * D_N) / Real.exp (T / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBK_le (by positivity)) hinvN
            (by positivity) (by positivity)
      _ = Real.sqrt (2 * D_N) * (T ^ 3 * (Real.exp (T / 4) / Real.exp (T / 2))) := by ring
      _ = Real.sqrt (2 * D_N) * (T ^ 4 * (Real.exp (T / 4))⁻¹) / T := by
          rw [hexp_q]; field_simp [hT_pos.ne']
      _ ≤ Real.sqrt (2 * D_N) * (4 ^ 4 * (Nat.factorial 4 : ℝ)) / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT4_inv hsq2DN_pos.le) hT_pos.le
      _ = 4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T := by ring
  have hmod2 : B ^ K * (1 / (N_idx : ℝ)) ≤ 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T := by
    have hinvN : 1 / (N_idx : ℝ) ≤ 2 * D_N / S := by
      rw [div_le_div_iff₀ hN_pos hS_pos]
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * D_N)).mp hN_ge
      linarith only [hmul, show (N_idx : ℝ) * (2 * D_N) = 2 * D_N * (N_idx : ℝ) by ring]
    have hexp_q : Real.exp (T / 4) / S ≤ (Real.exp (T / 4))⁻¹ := by
      rw [← hexpT, ← Real.exp_sub, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr; linarith only [hT_pos]
    have hp2 := Real.pow_div_factorial_le_exp (T / 4) (by linarith only [hT_pos]) 2
    have hT2_inv : T * (Real.exp (T / 4))⁻¹ ≤ 4 ^ 2 * (Nat.factorial 2 : ℝ) := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have h1 : T ≤ T ^ 2 := by nlinarith only [hT100]
      have hf2_ne : (Nat.factorial 2 : ℝ) ≠ 0 := by positivity
      calc T ≤ T ^ 2 := h1
        _ = 4 ^ 2 * (Nat.factorial 2 : ℝ) * ((T / 4) ^ 2 / (Nat.factorial 2 : ℝ)) := by
            field_simp [hf2_ne]
        _ ≤ 4 ^ 2 * (Nat.factorial 2 : ℝ) * Real.exp (T / 4) :=
            mul_le_mul_of_nonneg_left hp2 (by positivity)
    calc B ^ K * (1 / (N_idx : ℝ))
        ≤ Real.exp (T / 4) * (2 * D_N / S) :=
          mul_le_mul hBK_le hinvN (by positivity) (Real.exp_pos _).le
      _ = 2 * D_N * (Real.exp (T / 4) / S) := by ring
      _ ≤ 2 * D_N * (Real.exp (T / 4))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_q (by positivity)
      _ = 2 * D_N * (T * (Real.exp (T / 4))⁻¹) / T := by field_simp [hT_pos.ne']
      _ ≤ 2 * D_N * (4 ^ 2 * (Nat.factorial 2 : ℝ)) / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT2_inv (by positivity)) hT_pos.le
      _ = 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T := by ring
  have hnoise : Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
      Real.exp (-S / (2 * ((m : ℝ) + 1))) ≤
      2 ^ (2 * m) * (2 * ((m : ℝ) + 1)) ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) / T := by
    have hM_le_S : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ S := by
      have hu2_le_T : u ^ 2 ≤ T := by
        have h1 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ (by linarith only [hu_ge2])
        have h2 : u ^ 2 ≤ u ^ 5 := by nlinarith only [h1, sq_nonneg u]
        rwa [hu5] at h2
      exact hM_sq3.trans (hu2_le_T.trans hT_le_S)
    have hBK_le_S : B ^ K ≤ S :=
      hBK_le.trans ((Real.exp_le_exp.mpr (by linarith only [hT_pos])).trans_eq hexpT)
    have h1k_le : (1 + k) ^ (2 * m) ≤ (2 * S) ^ (2 * m) :=
      pow_le_pow_left₀ (by linarith only [hk_nn]) (by linarith only [hkT, hT_le_S, hS3]) (2 * m)
    have hpre : Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) ≤
        2 ^ (2 * m) * S ^ (2 * m + 2) := by
      calc Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m)
          ≤ S * S * (2 * S) ^ (2 * m) :=
            mul_le_mul (mul_le_mul hM_le_S hBK_le_S (by positivity) hS_pos.le) h1k_le
              (by positivity) (by positivity)
        _ = 2 ^ (2 * m) * S ^ (2 * m + 2) := by rw [mul_pow]; ring
    set A_m : ℝ := 2 * ((m : ℝ) + 1)
    have hAm_pos : 0 < A_m := by dsimp only [A_m]; positivity
    have hp := Real.pow_div_factorial_le_exp (S / A_m) (by positivity) (2 * m + 3)
    have hS_exp : S ^ (2 * m + 3) * Real.exp (-S / A_m) ≤
        A_m ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) := by
      rw [show -S / A_m = -(S / A_m) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have h1 : S ^ (2 * m + 3) = A_m ^ (2 * m + 3) * (S / A_m) ^ (2 * m + 3) := by
        rw [div_pow]; field_simp [hAm_pos.ne']
      rw [h1]
      have hfac_ne : (Nat.factorial (2 * m + 3) : ℝ) ≠ 0 := by positivity
      calc A_m ^ (2 * m + 3) * (S / A_m) ^ (2 * m + 3)
          = A_m ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) *
            ((S / A_m) ^ (2 * m + 3) / (Nat.factorial (2 * m + 3) : ℝ)) := by
            field_simp [hfac_ne]
        _ ≤ A_m ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) * Real.exp (S / A_m) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
    have hS22 : S ^ (2 * m + 2) * Real.exp (-S / A_m) ≤
        A_m ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) / T := by
      have h1 : S ^ (2 * m + 2) * Real.exp (-S / A_m) =
          (S ^ (2 * m + 3) * Real.exp (-S / A_m)) / S := by
        have : S ^ (2 * m + 3) = S ^ (2 * m + 2) * S := by ring
        rw [this]; field_simp [hS_pos.ne']
      rw [h1]
      exact (div_le_div_of_nonneg_right hS_exp hS_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hT_pos hT_le_S)
    calc Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
            Real.exp (-S / (2 * ((m : ℝ) + 1)))
        ≤ (2 ^ (2 * m) * S ^ (2 * m + 2)) * Real.exp (-S / A_m) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = 2 ^ (2 * m) * (S ^ (2 * m + 2) * Real.exp (-S / A_m)) := by ring
      _ ≤ 2 ^ (2 * m) * (A_m ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) / T) :=
          mul_le_mul_of_nonneg_left hS22 (by positivity)
      _ = _ := by dsimp only [A_m]; ring
  exact ⟨hdtn_exp, hmod1, hmod2, hnoise⟩

/-- Shared per-mode rate-condition helper for `core_even` and `core_odd` (low-heartbeat). -/
private lemma evan_core_mode_bounds {L k T : ℝ} {m P Q n N_idx : ℕ}
    (hL : 0 < L) (hk_nn : 0 ≤ k) (hm2 : 2 ≤ m) (hN16 : 16 ≤ N_idx)
    (hT1 : 1 < T) (hkT : k ≤ T)
    (hP : (P : ℝ) ≤ T) (hQ : (Q : ℝ) ≤ T) (hn : (n : ℝ) ≤ T)
    (h4CcT : 4 * dfhEvanCc L * T ≤ Real.sqrt (N_idx : ℝ))
    (h8T : 8 * T ≤ Real.sqrt (N_idx : ℝ))
    (h4LpT : 4 * (L / Real.pi) * T ≤ Real.sqrt (N_idx : ℝ)) :
    evanRateC L m P Q n ≤ Real.sqrt (N_idx : ℝ) / 4 ∧
    (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4 ∧
    k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4 ∧
    (Real.pi / L * (16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
      dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ)) := by
  have hc_le_CcT : evanRateC L m P Q n ≤ dfhEvanCc L * T := by
    refine (evanRateC_le hL hm2).trans ?_
    unfold dfhEvanCc
    have h2 : (L / Real.pi) * (1 + (n : ℝ)) ≤ 2 * (L / Real.pi) * T := by
      have h1 : 1 + (n : ℝ) ≤ 2 * T := by linarith only [hn, hT1]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L / Real.pi)
      linarith only [hm]
    linarith only [h2, hP, hQ, hT1]
  have hc_le_sq : evanRateC L m P Q n ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hc_le_CcT, h4CcT]
  have hPQ_le_sq : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hP, hQ, h8T]
  have hRk_le_T : k * L / Real.pi ≤ (L / Real.pi) * T := by
    have hm := mul_le_mul_of_nonneg_left hkT (by positivity : 0 ≤ L / Real.pi)
    linarith only [hm, show (L / Real.pi) * k = k * L / Real.pi by ring]
  have hRk_le_sq : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    linarith only [hRk_le_T, h4LpT]
  have hE_le_CE : Real.pi / L *
        (16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
          16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
      Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
      dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ) := by
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by exact_mod_cast (by omega : 0 < N_idx)
    have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hc1_3 : (evanRateC L m P Q n + 1) ^ 3 ≤ (dfhEvanCc L + 1) ^ 3 * T ^ 3 := by
      have h1 : evanRateC L m P Q n + 1 ≤ (dfhEvanCc L + 1) * T := by
        linarith only [hc_le_CcT, hT1]
      have hnn : 0 ≤ evanRateC L m P Q n + 1 := by
        have := evanRateC_nonneg L m P Q n; linarith only [this]
      calc (evanRateC L m P Q n + 1) ^ 3
          ≤ ((dfhEvanCc L + 1) * T) ^ 3 := pow_le_pow_left₀ hnn h1 3
        _ = (dfhEvanCc L + 1) ^ 3 * T ^ 3 := mul_pow _ _ _
    have hPQ1_2 : ((P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ 9 * T ^ 3 := by
      have h1 : (P : ℝ) + (Q : ℝ) + 1 ≤ 3 * T := by linarith only [hP, hQ, hT1]
      have h2 : ((P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤ (3 * T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith only [h2, hT1, sq_nonneg T]
    have hRk2_div : (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
        (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) := by
      have h1 : (k * L / Real.pi) ^ 2 ≤ (L / Real.pi) ^ 2 * T ^ 2 := by
        calc (k * L / Real.pi) ^ 2 ≤ ((L / Real.pi) * T) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hRk_le_T 2
          _ = (L / Real.pi) ^ 2 * T ^ 2 := mul_pow _ _ _
      have hsq_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
        have h16 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_idx)
        calc Real.sqrt (N_idx : ℝ) ≤ Real.sqrt ((N_idx : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [h16])
          _ = (N_idx : ℝ) := Real.sqrt_sq hN_pos.le
      have hT23 : T ^ 2 ≤ T ^ 3 := by nlinarith only [hT1, sq_nonneg T]
      calc (k * L / Real.pi) ^ 2 / (N_idx : ℝ)
          ≤ ((L / Real.pi) ^ 2 * T ^ 3) / (N_idx : ℝ) :=
            div_le_div_of_nonneg_right
              (h1.trans (mul_le_mul_of_nonneg_left hT23 (by positivity))) hN_pos.le
        _ ≤ ((L / Real.pi) ^ 2 * T ^ 3) / Real.sqrt (N_idx : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqN_pos hsq_le_N
    have htermA : Real.pi / L *
          (16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
            16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) ≤
        Real.pi / L * (16 * (m : ℝ) * (dfhEvanCc L + 1) ^ 3 + 16 * 9) * T ^ 3 /
          Real.sqrt (N_idx : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hcomb : 16 * (m : ℝ) * (evanRateC L m P Q n + 1) ^ 3 +
          16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2 ≤
          (16 * (m : ℝ) * (dfhEvanCc L + 1) ^ 3 + 16 * 9) * T ^ 3 := by
        nlinarith only [hc1_3, hPQ1_2, hm_nn]
      exact (mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.pi / L)).trans_eq
        (by ring)
    have htermB : Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
        Real.pi / L * (m : ℝ) * (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hRk2_div (by positivity : 0 ≤ Real.pi / L * (m : ℝ))
      linarith only [hm,
        show Real.pi / L * (m : ℝ) * ((k * L / Real.pi) ^ 2 / (N_idx : ℝ)) =
          Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) by ring,
        show Real.pi / L * (m : ℝ) * ((L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ)) =
          Real.pi / L * (m : ℝ) * (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) by ring]
    calc _ ≤ Real.pi / L * (16 * (m : ℝ) * (dfhEvanCc L + 1) ^ 3 + 16 * 9) * T ^ 3 /
          Real.sqrt (N_idx : ℝ) +
          Real.pi / L * (m : ℝ) * (L / Real.pi) ^ 2 * T ^ 3 / Real.sqrt (N_idx : ℝ) :=
        add_le_add htermA htermB
      _ = dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ) := by unfold dfhEvanCE; ring
  exact ⟨hc_le_sq, hPQ_le_sq, hRk_le_sq, hE_le_CE⟩

/-- Opaque uniform constant `C_core(L, M_a, M_d, N, m) > 0` for evanescent stability. -/
private noncomputable def dfhEvanCoreConst (L M_a M_d : ℝ) (N m : ℕ) : ℝ :=
  let B : ℝ := dfhEvanB L
  let D_N : ℝ := dfhEvanDN m
  let C_E : ℝ := dfhEvanCE L m
  let K_bern : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
    Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log B
  let K_pref : ℝ := Real.exp (2 * L) * Real.sqrt (2 / L) * (2 / L) * (4 : ℝ) ^ m
  let K_noise : ℝ := K_pref * (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m *
    (2 ^ (2 * m) * (2 * ((m : ℝ) + 1)) ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ))
  let K_mod1 : ℝ := K_pref * (2 * M_a * L ^ 4 * C_E) *
    (4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N))
  let K_mod2 : ℝ := K_pref *
    (2 * M_a * L ^ 2 * (((m : ℝ) + 1) * L / (2 * Real.pi)) +
      2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
    (2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ))
  let K_tail : ℝ := (2 * L / Real.pi) * (2 * M_a) * Real.sqrt (L ^ 3)
  K_bern + K_noise + K_mod1 + K_mod2 + K_tail + 1

private lemma dfhEvanCoreConst_pos {L M_a M_d : ℝ} {N m : ℕ}
    (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d) (hm2 : 2 ≤ m) :
    0 < dfhEvanCoreConst L M_a M_d N m := by
  have ⟨_, hlogB1, _, hDN_gt1, _, hCE_pos, _⟩ := dfhEvan_pos_props hL hm2
  have hlin := dfhEvanLinConst_nonneg hL hMa N m
  have hexp1 : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
  have hlogB_nn : 0 ≤ Real.log (dfhEvanB L) := by linarith only [hlogB1]
  have hDN_nn : 0 ≤ dfhEvanDN m := by linarith only [hDN_gt1]
  have hCE_nn : 0 ≤ dfhEvanCE L m := hCE_pos.le
  unfold dfhEvanCoreConst
  positivity

/-- Pure real arithmetic final assembly for `disjointFace_evanescent_core_even_3D` and
`disjointFace_evanescent_core_odd_3D` (isolated for fast, low-heartbeat elaboration). -/
private lemma evan_core_final_combine
    {L M_a M_d k B D_N C_E S T u : ℝ} {N m N_idx K M_cut : ℕ}
    (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    (hB3 : 3 < B) (hlogB1 : 1 < Real.log B) (hT1 : 1 < T)
    (hK_ge : T / (8 * Real.log B) ≤ (K : ℝ)) (hK_pos : 0 < (K : ℝ))
    (hM_ge : u / 2 ≤ (M_cut : ℝ)) (hM_pos : 0 < (M_cut : ℝ))
    (hM_sq3 : Real.sqrt ((M_cut : ℝ) ^ 3) ≤ u ^ 2)
    (hu_pos : 0 < u) (hu5 : u ^ 5 = T) (hu_ge1 : 1 ≤ u)
    (hDN_pos : 0 < D_N) (hCE_nn : 0 ≤ C_E)
    (hnoise : Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
        Real.exp (-S / (2 * ((m : ℝ) + 1))) ≤
      2 ^ (2 * m) * (2 * ((m : ℝ) + 1)) ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ) / T)
    (hmod1 : B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ)) ≤
      4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T)
    (hmod2 : B ^ K * (1 / (N_idx : ℝ)) ≤ 2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T) :
    let K_bern : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log B
    let K_pref : ℝ := Real.exp (2 * L) * Real.sqrt (2 / L) * (2 / L) * (4 : ℝ) ^ m
    let K_noise : ℝ := K_pref * (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m *
      (2 ^ (2 * m) * (2 * ((m : ℝ) + 1)) ^ (2 * m + 3) * (Nat.factorial (2 * m + 3) : ℝ))
    let K_mod1 : ℝ := K_pref * (2 * M_a * L ^ 4 * C_E) *
      (4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N))
    let K_mod2 : ℝ := K_pref *
      (2 * M_a * L ^ 2 * (((m : ℝ) + 1) * L / (2 * Real.pi)) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
      (2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ))
    let K_tail : ℝ := (2 * L / Real.pi) * (2 * M_a) * Real.sqrt (L ^ 3)
    let C_core : ℝ := K_bern + K_noise + K_mod1 + K_mod2 + K_tail + 1
    let η : ℝ := 2 / L * (4 : ℝ) ^ m *
      ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
          Real.exp (-S / (2 * ((m : ℝ) + 1))) +
        (2 * M_a * L ^ 2 * (L ^ 2 * (C_E * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
            ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))))
    let E_low : ℝ := (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
        (8 * (K : ℝ)) +
      η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K
    E_low * Real.sqrt ((M_cut : ℝ) ^ 3) +
      (L / (Real.pi * (M_cut : ℝ))) * (2 * M_a) * Real.sqrt (L ^ 3) ≤ C_core / u := by
  intro K_bern K_pref K_noise K_mod1 K_mod2 K_tail C_core η E_low
  have hT_pos : 0 < T := by linarith only [hT1]
  have hlogB_pos : 0 < Real.log B := by linarith only [hlogB1]
  have hB_pos : 0 < B := by linarith only [hB3]
  have hexpL_sub : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
  have hinvT_le : 1 / T ≤ 1 / u := by
    refine div_le_div_of_nonneg_left zero_le_one hu_pos ?_
    have h1 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu_ge1
    have h2 : u ≤ u ^ 5 := by nlinarith only [h1, hu_pos]
    rwa [hu5] at h2
  have hu2T : u ^ 2 / T ≤ 1 / u := by
    have h1 : u ^ 2 / T = 1 / u ^ 3 := by rw [← hu5]; field_simp [hu_pos.ne']
    rw [h1]
    have h2 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ hu_ge1
    refine div_le_div_of_nonneg_left zero_le_one hu_pos ?_
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h2 hu_pos.le
      _ = u ^ 3 := by ring
  have hbern_bd : ((2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
        (8 * (K : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤ K_bern / u := by
    have hK_inv : 1 / (8 * (K : ℝ)) ≤ Real.log B / T := by
      rw [div_le_div_iff₀ (by positivity) hT_pos]
      have hmul := (div_le_iff₀ (by positivity : 0 < 8 * Real.log B)).mp hK_ge
      linarith only [hmul,
        show (K : ℝ) * (8 * Real.log B) = Real.log B * (8 * (K : ℝ)) by ring,
        show 1 * T = T by ring]
    have hpre_nn : 0 ≤ 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) := by positivity
    have hu4T : u ^ 2 * u ^ 2 / T = 1 / u := by
      rw [← hu5]; field_simp [hu_pos.ne']
    calc _ = (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
            Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2)) *
            (u ^ 2 * Real.sqrt ((M_cut : ℝ) ^ 3)) * (1 / (8 * (K : ℝ))) := by ring
      _ ≤ (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
            Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2)) *
            (u ^ 2 * u ^ 2) * (Real.log B / T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM_sq3 (sq_nonneg u)) hpre_nn) hK_inv
            (by positivity) (by positivity)
      _ = K_bern * (u ^ 2 * u ^ 2 / T) := by dsimp only [K_bern]; ring
      _ = K_bern / u := by rw [hu4T]; ring
  have hη_bd : (η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K) *
        Real.sqrt ((M_cut : ℝ) ^ 3) ≤ (K_noise + K_mod1 + K_mod2) / u := by
    have hKpref_nn : 0 ≤ K_pref := by dsimp only [K_pref]; positivity
    have h1 : K_pref * ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m *
          (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
            Real.exp (-S / (2 * ((m : ℝ) + 1))))) ≤ K_noise / u := by
      have hnn : 0 ≤ K_pref * ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m) := by
        have := dfhEvanLinConst_nonneg hL hMa N m; positivity
      calc _ ≤ K_pref * ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m) *
            (2 ^ (2 * m) * (2 * ((m : ℝ) + 1)) ^ (2 * m + 3) *
              (Nat.factorial (2 * m + 3) : ℝ) / T) := by
            have hm := mul_le_mul_of_nonneg_left hnoise hnn
            linarith only [hm,
              show K_pref * ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m *
                (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
                  Real.exp (-S / (2 * ((m : ℝ) + 1))))) =
                K_pref * ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m) *
                (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
                  Real.exp (-S / (2 * ((m : ℝ) + 1)))) by ring]
        _ = K_noise * (1 / T) := by dsimp only [K_noise]; ring
        _ ≤ K_noise * (1 / u) := mul_le_mul_of_nonneg_left hinvT_le (by
            have := dfhEvanLinConst_nonneg hL hMa N m; dsimp only [K_noise]; positivity)
        _ = K_noise / u := by ring
    have h2 : K_pref * (2 * M_a * L ^ 4 * C_E) *
          (B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤
          K_mod1 / u := by
      have hnn : 0 ≤ K_pref * (2 * M_a * L ^ 4 * C_E) := by positivity
      calc _ ≤ K_pref * (2 * M_a * L ^ 4 * C_E) *
            (4 ^ 4 * (Nat.factorial 4 : ℝ) * Real.sqrt (2 * D_N) / T) * u ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmod1 hnn) hM_sq3
              (Real.sqrt_nonneg _) (by positivity)
        _ = K_mod1 * (u ^ 2 / T) := by dsimp only [K_mod1]; ring
        _ ≤ K_mod1 * (1 / u) := mul_le_mul_of_nonneg_left hu2T (by dsimp only [K_mod1]; positivity)
        _ = K_mod1 / u := by ring
    have h3 : K_pref * (2 * M_a * L ^ 2 * (((m : ℝ) + 1) * L / (2 * Real.pi)) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
          (B ^ K * (1 / (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) ≤ K_mod2 / u := by
      have hnn : 0 ≤ K_pref * (2 * M_a * L ^ 2 * (((m : ℝ) + 1) * L / (2 * Real.pi)) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) := by positivity
      calc _ ≤ K_pref * (2 * M_a * L ^ 2 * (((m : ℝ) + 1) * L / (2 * Real.pi)) +
            2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
            (2 * D_N * 4 ^ 2 * (Nat.factorial 2 : ℝ) / T) * u ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmod2 hnn) hM_sq3
              (Real.sqrt_nonneg _) (by positivity)
        _ = K_mod2 * (u ^ 2 / T) := by dsimp only [K_mod2]; ring
        _ ≤ K_mod2 * (1 / u) := mul_le_mul_of_nonneg_left hu2T (by dsimp only [K_mod2]; positivity)
        _ = K_mod2 / u := by ring
    have hdecomp : (η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K) *
          Real.sqrt ((M_cut : ℝ) ^ 3) =
        K_pref * ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m *
          (Real.sqrt ((M_cut : ℝ) ^ 3) * B ^ K * (1 + k) ^ (2 * m) *
            Real.exp (-S / (2 * ((m : ℝ) + 1))))) +
        K_pref * (2 * M_a * L ^ 4 * C_E) *
          (B ^ K * (T ^ 3 / Real.sqrt (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) +
        K_pref * (2 * M_a * L ^ 2 * (((m : ℝ) + 1) * L / (2 * Real.pi)) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / Real.pi) *
          (B ^ K * (1 / (N_idx : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) := by
      dsimp only [η, K_pref]; ring
    rw [hdecomp]
    linarith only [h1, h2, h3,
      show (K_noise + K_mod1 + K_mod2) / u = K_noise / u + K_mod1 / u + K_mod2 / u by ring]
  have htail_bd : (L / (Real.pi * (M_cut : ℝ))) * (2 * M_a) * Real.sqrt (L ^ 3) ≤ K_tail / u := by
    have h1 : 1 / (M_cut : ℝ) ≤ 2 / u := by
      rw [div_le_div_iff₀ hM_pos hu_pos]; linarith only [hM_ge]
    calc (L / (Real.pi * (M_cut : ℝ))) * (2 * M_a) * Real.sqrt (L ^ 3)
        = (L / Real.pi * (2 * M_a) * Real.sqrt (L ^ 3)) * (1 / (M_cut : ℝ)) := by ring
      _ ≤ (L / Real.pi * (2 * M_a) * Real.sqrt (L ^ 3)) * (2 / u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K_tail / u := by dsimp only [K_tail]; ring
  have h1u : (0 : ℝ) ≤ 1 / u := by positivity
  have hsplit_E : E_low * Real.sqrt ((M_cut : ℝ) ^ 3) =
      ((2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
        Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
        (8 * (K : ℝ))) * Real.sqrt ((M_cut : ℝ) ^ 3) +
      (η * Real.exp (2 * L) * Real.sqrt (2 / L) * B ^ K) * Real.sqrt ((M_cut : ℝ) ^ 3) := by
    dsimp only [E_low]; ring
  have hCsplit : C_core / u =
      K_bern / u + (K_noise + K_mod1 + K_mod2) / u + K_tail / u + 1 / u := by
    dsimp only [C_core]; ring
  linarith only [hsplit_E, hbern_bd, hη_bd, htail_bd, h1u, hCsplit]

/-- Core unweighted evanescent stability for even `m = 2 * d` in the regime `T ≥ T₀, k ≤ T`. -/
private lemma disjointFace_evanescent_core_even_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N d : ℕ} (hd : 1 ≤ d) (hmN : 2 * d ≤ N) :
    ∃ T₀ C_core : ℝ, 1 < T₀ ∧ 0 < C_core ∧
      ∀ {k δ : ℝ},
        (hk : IsHelmholtzSpectralGap L k) →
        0 < δ → δ ≤ 1 / 27 →
        T₀ ≤ Real.log (Real.log (1 / δ)) →
        k ≤ Real.log (Real.log (1 / δ)) →
        ∀ {a b : ℕ → R3 → ℝ}
          (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
          (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
          (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
          (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
          (_ha_cd1 : ContDiff ℝ 1 (a (2 * d))) (_hb_cd1 : ContDiff ℝ 1 (b (2 * d)))
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a (2 * d)) x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b (2 * d)) x| ≤ M_d)
          (_hagree : ∀ j : ℕ, 2 ≤ j → j < 2 * d → ∀ x ∈ closedBox3 L, a j x = b j x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
            VanishesOffTopFace L g → VanishesOffBotFace L h →
            ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤
              helmPolyRadius L M_a N k),
            |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a (2 * d) x - b (2 * d) x) * φ x| ≤
            (C_core / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  let m : ℕ := 2 * d
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have ⟨hB3, hlogB1, hC0_gt1, hDN_gt1, _, hCE_pos, hT0_gt1⟩ := dfhEvan_pos_props hL hm2
  refine ⟨dfhEvanT0 L m, dfhEvanCoreConst L M_a M_d N m, hT0_gt1,
    dfhEvanCoreConst_pos hL hMa hMd hm2, ?_⟩
  intro k δ hk hδ_pos hδ_le hT0 hkT a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := by linarith only [hδ_le]
  have ⟨hS3, hT1⟩ := log_log_gt_one_of_le_inv27 hδ_pos hδ_le
  set S : ℝ := Real.log (1 / δ)
  set T : ℝ := Real.log S
  set u : ℝ := T ^ ((1 : ℝ) / 5)
  set N_idx : ℕ := Nat.floor (S / dfhEvanDN m)
  set K : ℕ := Nat.floor (T / (4 * Real.log (dfhEvanB L)))
  set M_cut : ℕ := Nat.floor u
  have ⟨⟨hN16, hK2, hM2⟩, ⟨hu5, hu_ge2, hM_ge, hM_le_u, hM_le_T, hM_sq3⟩,
    ⟨hK_ge, _, hK_le_T, hBK_le⟩,
    ⟨hT100, hN_ge, hN_le, hsqN_ge, h4CcT, h8T, h4LpT, hCE_le1⟩⟩ :=
    evan_param_bounds_core hL hk.1.le hδ_pos hδ_le hm2 hT0
  have ⟨hdtn_exp, hmod1, hmod2, hnoise⟩ :=
    evan_param_bounds_decay (C₀ := dfhEvanC0 m) (m := m)
      hk.1.le hδ_pos (by linarith only [hB3]) rfl rfl hS3 hT100 hkT
      (by linarith only [hC0_gt1]) (by unfold dfhEvanDN; rfl) (by linarith only [hDN_gt1])
      hN16 hN_ge hN_le hsqN_ge hBK_le hu5 hu_ge2 hM_sq3
  have hu_pos : 0 < u := by linarith only [hu_ge2]
  have hu_ge1 : 1 ≤ u := by linarith only [hu_ge2]
  set W : R3 → ℝ := fun x => a m x - b m x
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hW_c : Continuous W := (ha_c m hm_mem).sub (hb_c m hm_mem)
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  set η : ℝ := 2 / L * (4 : ℝ) ^ m *
    ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
        Real.exp (-S / (2 * ((m : ℝ) + 1))) +
      (2 * M_a * L ^ 2 * (L ^ 2 * (dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
          ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))))
  have hη_nn : 0 ≤ η := by
    have := dfhEvanLinConst_nonneg hL hMa N m; have := hk.1.le; have := hCE_pos.le
    dsimp only [η]; positivity
  set E_low : ℝ := (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
      (8 * (K : ℝ)) +
    η * Real.exp (2 * L) * Real.sqrt (2 / L) * dfhEvanB L ^ K
  have hElow_nn : 0 ≤ E_low := by
    have : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
    have : 0 < dfhEvanB L := by linarith only [hB3]
    dsimp only [E_low]; positivity
  have hlow : ∀ idx : Fin 3 → ℕ, (∀ j : Fin 3, idx j < M_cut) →
      |dirSineCoeff L W idx| ≤ E_low := by
    intro idx hidx
    set m₀ := idx 0; set p := idx 1; set q := idx 2
    have hidx_eq : idx = ![m₀, p, q] := by ext j; fin_cases j <;> rfl
    rw [hidx_eq]
    have hm0_le : ((m₀ : ℝ) + 1) ≤ u := by
      have h1 : ((m₀ + 1 : ℕ) : ℝ) ≤ (M_cut : ℝ) := Nat.cast_le.mpr (hidx 0)
      push_cast at h1; exact h1.trans hM_le_u
    have hp_le : ((p + 1 : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr (hidx 1)).trans hM_le_T
    have hq_le : ((q + 1 : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr (hidx 2)).trans hM_le_T
    have hmom : ∀ n : ℕ, n ≤ K →
        |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
          η * Real.exp (((n : ℝ) + 2) * L) := by
      intro n hnK
      have hn_le_T : (n : ℝ) ≤ T := (Nat.cast_le.mpr hnK).trans hK_le_T
      have ⟨hc_le_sq, hPQ_le_sq, hRk_le_sq, hE_le_CE⟩ :=
        evan_core_mode_bounds hL hk.1.le hm2 hN16 hT1 hkT hp_le hq_le hn_le_T h4CcT h8T h4LpT
      have hraw := evan_laplace_moment_even_bound hL hk hMa hMd hδ_pos hδ_le1 hd hmN hN16
        hc_le_sq hPQ_le_sq hRk_le_sq (hE_le_CE.trans hCE_le1)
        ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db hagree hDtN
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
      have hpart1 : (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
            Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
            δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≤
          (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
            Real.exp (-S / (2 * ((m : ℝ) + 1))) * Real.exp (((n : ℝ) + 2) * L) := by
        have hnn : 0 ≤ (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) := by
          have := dfhEvanLinConst_nonneg hL hMa N m; have := hk.1.le; positivity
        calc _ = ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m)) *
              (Real.exp (dfhEvanC0 m * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
              unfold dfhEvanC0; ring
          _ ≤ ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m)) *
              Real.exp (-S / (2 * ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left hdtn_exp hnn
          _ ≤ ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
              Real.exp (-S / (2 * ((m : ℝ) + 1)))) * Real.exp (((n : ℝ) + 2) * L) :=
              le_mul_of_one_le_right (by positivity) hexp_ge1
      have hpart2 : (2 * M_a * L ^ 2 * (L ^ 2 *
            (Real.pi / L * (16 * (m : ℝ) * (evanRateC L m (p + 1) (q + 1) n + 1) ^ 3 +
              16 * (((p + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
              Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)) +
            ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) ≤
          (2 * M_a * L ^ 2 * (L ^ 2 * (dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
            ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hm := mul_le_mul_of_nonneg_left hE_le_CE (by positivity : 0 ≤ 2 * M_a * L ^ 2 * L ^ 2)
        linarith only [hm]
      refine hraw.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)).trans_eq ?_)
      dsimp only [η]; ring
    have hcoeff := abs_dirSineCoeff_le_of_laplace_moments hL (by positivity : 0 ≤ 2 * M_a) hη_nn
      hW_c hW_b m₀ p q K hK2 hmom
    refine hcoeff.trans (add_le_add ?_ le_rfl)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hω_le : (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2 ≤
        ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2 := by
      have h1 : (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 = (Real.pi / L) ^ 2 * ((m₀ : ℝ) + 1) ^ 2 := by
        ring
      have h2 : ((m₀ : ℝ) + 1) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hm0_le 2
      have h3 : (m₀ : ℝ) + 1 ≤ u ^ 2 := hm0_le.trans (by nlinarith only [hu_ge1])
      have h4 : (1 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_ge1]
      rw [h1]
      have ha := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Real.pi / L) ^ 2)
      have hb := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * (Real.pi / L))
      linarith only [ha, hb, h4,
        show 3 * (Real.pi / L) * ((m₀ : ℝ) + 1) = 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) by ring]
    have hexp1 : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
    exact mul_le_mul_of_nonneg_left hω_le (by positivity)
  have hmain := abs_boxIntegral_le_of_dirSineCoeff_bound hL (by positivity : 0 ≤ 2 * M_a) hElow_nn
    hW_c hW_b M_cut (le_trans (by norm_num) hM2) hlow hφ hφ_bdry
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact evan_core_final_combine hL hMa hMd hB3 hlogB1 hT1 hK_ge
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hK2) hM_ge
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hM2)
    hM_sq3 hu_pos hu5 hu_ge1 (by linarith only [hDN_gt1]) hCE_pos.le hnoise hmod1 hmod2

/-- Core unweighted evanescent stability for odd `m = 2 * d + 1` in the regime `T ≥ T₀, k ≤ T`. -/
private lemma disjointFace_evanescent_core_odd_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N d : ℕ} (hd : 1 ≤ d) (hmN : 2 * d + 1 ≤ N) :
    ∃ T₀ C_core : ℝ, 1 < T₀ ∧ 0 < C_core ∧
      ∀ {k δ : ℝ},
        (hk : IsHelmholtzSpectralGap L k) →
        0 < δ → δ ≤ 1 / 27 →
        T₀ ≤ Real.log (Real.log (1 / δ)) →
        k ≤ Real.log (Real.log (1 / δ)) →
        ∀ {a b : ℕ → R3 → ℝ}
          (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
          (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
          (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
          (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
          (_ha_cd1 : ContDiff ℝ 1 (a (2 * d + 1))) (_hb_cd1 : ContDiff ℝ 1 (b (2 * d + 1)))
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a (2 * d + 1)) x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b (2 * d + 1)) x| ≤ M_d)
          (_hagree : ∀ j : ℕ, 2 ≤ j → j < 2 * d + 1 → ∀ x ∈ closedBox3 L, a j x = b j x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
            VanishesOffTopFace L g → VanishesOffBotFace L h →
            ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤
              helmPolyRadius L M_a N k),
            |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a (2 * d + 1) x - b (2 * d + 1) x) * φ x| ≤
            (C_core / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  let m : ℕ := 2 * d + 1
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have ⟨hB3, hlogB1, hC0_gt1, hDN_gt1, _, hCE_pos, hT0_gt1⟩ := dfhEvan_pos_props hL hm2
  refine ⟨dfhEvanT0 L m, dfhEvanCoreConst L M_a M_d N m, hT0_gt1,
    dfhEvanCoreConst_pos hL hMa hMd hm2, ?_⟩
  intro k δ hk hδ_pos hδ_le hT0 hkT a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := by linarith only [hδ_le]
  have ⟨hS3, hT1⟩ := log_log_gt_one_of_le_inv27 hδ_pos hδ_le
  set S : ℝ := Real.log (1 / δ)
  set T : ℝ := Real.log S
  set u : ℝ := T ^ ((1 : ℝ) / 5)
  set N_idx : ℕ := Nat.floor (S / dfhEvanDN m)
  set K : ℕ := Nat.floor (T / (4 * Real.log (dfhEvanB L)))
  set M_cut : ℕ := Nat.floor u
  have ⟨⟨hN16, hK2, hM2⟩, ⟨hu5, hu_ge2, hM_ge, hM_le_u, hM_le_T, hM_sq3⟩,
    ⟨hK_ge, _, hK_le_T, hBK_le⟩,
    ⟨hT100, hN_ge, hN_le, hsqN_ge, h4CcT, h8T, h4LpT, hCE_le1⟩⟩ :=
    evan_param_bounds_core hL hk.1.le hδ_pos hδ_le hm2 hT0
  have ⟨hdtn_exp, hmod1, hmod2, hnoise⟩ :=
    evan_param_bounds_decay (C₀ := dfhEvanC0 m) (m := m)
      hk.1.le hδ_pos (by linarith only [hB3]) rfl rfl hS3 hT100 hkT
      (by linarith only [hC0_gt1]) (by unfold dfhEvanDN; rfl) (by linarith only [hDN_gt1])
      hN16 hN_ge hN_le hsqN_ge hBK_le hu5 hu_ge2 hM_sq3
  have hu_pos : 0 < u := by linarith only [hu_ge2]
  have hu_ge1 : 1 ≤ u := by linarith only [hu_ge2]
  set W : R3 → ℝ := fun x => a m x - b m x
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  have hW_c : Continuous W := (ha_c m hm_mem).sub (hb_c m hm_mem)
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith only [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  set η : ℝ := 2 / L * (4 : ℝ) ^ m *
    ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
        Real.exp (-S / (2 * ((m : ℝ) + 1))) +
      (2 * M_a * L ^ 2 * (L ^ 2 * (dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
          ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
        2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))))
  have hη_nn : 0 ≤ η := by
    have := dfhEvanLinConst_nonneg hL hMa N m; have := hk.1.le; have := hCE_pos.le
    dsimp only [η]; positivity
  set E_low : ℝ := (2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) * (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2)) /
      (8 * (K : ℝ)) +
    η * Real.exp (2 * L) * Real.sqrt (2 / L) * dfhEvanB L ^ K
  have hElow_nn : 0 ≤ E_low := by
    have : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
    have : 0 < dfhEvanB L := by linarith only [hB3]
    dsimp only [E_low]; positivity
  have hlow : ∀ idx : Fin 3 → ℕ, (∀ j : Fin 3, idx j < M_cut) →
      |neuCosCoeff L W idx| ≤ E_low := by
    intro idx hidx
    set m₀ := idx 0; set p := idx 1; set q := idx 2
    have hidx_eq : idx = ![m₀, p, q] := by ext j; fin_cases j <;> rfl
    rw [hidx_eq]
    have hm0_le : (m₀ : ℝ) ≤ u := (Nat.cast_le.mpr (le_of_lt (hidx 0))).trans hM_le_u
    have hp_le : (p : ℝ) ≤ T := (Nat.cast_le.mpr (le_of_lt (hidx 1))).trans hM_le_T
    have hq_le : (q : ℝ) ≤ T := (Nat.cast_le.mpr (le_of_lt (hidx 2))).trans hM_le_T
    have hmom : ∀ n : ℕ, n ≤ K →
        |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            neuCos1D L p (x 1) * neuCos1D L q (x 2)| ≤
          η * Real.exp (((n : ℝ) + 2) * L) := by
      intro n hnK
      have hn_le_T : (n : ℝ) ≤ T := (Nat.cast_le.mpr hnK).trans hK_le_T
      have ⟨hc_le_sq, hPQ_le_sq, hRk_le_sq, hE_le_CE⟩ :=
        evan_core_mode_bounds hL hk.1.le hm2 hN16 hT1 hkT hp_le hq_le hn_le_T h4CcT h8T h4LpT
      have hraw := evan_laplace_moment_odd_bound hL hk hMa hMd hδ_pos hδ_le1 hd hmN hN16
        hc_le_sq hPQ_le_sq hRk_le_sq (hE_le_CE.trans hCE_le1)
        ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db hagree hDtN
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
      have hpart1 : (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
            Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) *
            δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≤
          (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
            Real.exp (-S / (2 * ((m : ℝ) + 1))) * Real.exp (((n : ℝ) + 2) * L) := by
        have hnn : 0 ≤ (L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) := by
          have := dfhEvanLinConst_nonneg hL hMa N m; have := hk.1.le; positivity
        calc _ = ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m)) *
              (Real.exp (dfhEvanC0 m * (N_idx : ℝ)) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
              unfold dfhEvanC0; ring
          _ ≤ ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m)) *
              Real.exp (-S / (2 * ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left hdtn_exp hnn
          _ ≤ ((L / 2) ^ (m + 1) * dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
              Real.exp (-S / (2 * ((m : ℝ) + 1)))) * Real.exp (((n : ℝ) + 2) * L) :=
              le_mul_of_one_le_right (by positivity) hexp_ge1
      have hpart2 : (2 * M_a * L ^ 2 * (L ^ 2 *
            (Real.pi / L * (16 * (m : ℝ) * (evanRateC L m p q n + 1) ^ 3 +
              16 * ((p : ℝ) + (q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
              Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ)) +
            ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) ≤
          (2 * M_a * L ^ 2 * (L ^ 2 * (dfhEvanCE L m * T ^ 3 / Real.sqrt (N_idx : ℝ)) +
            ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ))) +
          2 * L ^ 3 * (4 * M_a + 2 * L * M_d) / (Real.pi * (N_idx : ℝ))) *
          Real.exp (((n : ℝ) + 2) * L) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hm := mul_le_mul_of_nonneg_left hE_le_CE (by positivity : 0 ≤ 2 * M_a * L ^ 2 * L ^ 2)
        linarith only [hm]
      refine hraw.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)).trans_eq ?_)
      dsimp only [η]; ring
    have hcoeff := abs_neuCosCoeff_le_of_laplace_moments hL (by positivity : 0 ≤ 2 * M_a) hη_nn
      hW_c hW_b m₀ p q K hK2 hmom
    refine hcoeff.trans (add_le_add ?_ le_rfl)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hω_le : (Real.pi * (m₀ : ℝ) / L) ^ 2 + 3 * (Real.pi * (m₀ : ℝ) / L) + 2 ≤
        ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * u ^ 2 := by
      have h1 : (Real.pi * (m₀ : ℝ) / L) ^ 2 = (Real.pi / L) ^ 2 * (m₀ : ℝ) ^ 2 := by ring
      have h2 : (m₀ : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le 2
      have h3 : (m₀ : ℝ) ≤ u ^ 2 := hm0_le.trans (by nlinarith only [hu_ge1])
      have h4 : (1 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_ge1]
      rw [h1]
      have ha := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Real.pi / L) ^ 2)
      have hb := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * (Real.pi / L))
      linarith only [ha, hb, h4,
        show 3 * (Real.pi / L) * (m₀ : ℝ) = 3 * (Real.pi * (m₀ : ℝ) / L) by ring]
    have hexp1 : 0 ≤ Real.exp L - 1 := by linarith only [Real.one_lt_exp_iff.mpr hL]
    exact mul_le_mul_of_nonneg_left hω_le (by positivity)
  have hmain := abs_boxIntegral_le_of_neuCosCoeff_bound hL (by positivity : 0 ≤ 2 * M_a) hElow_nn
    hW_c hW_b M_cut (le_trans (by norm_num) hM2) hlow hφ hφ_bdry
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact evan_core_final_combine hL hMa hMd hB3 hlogB1 hT1 hK_ge
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hK2) hM_ge
    (by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hM2)
    hM_sq3 hu_pos hu5 hu_ge1 (by linarith only [hDN_gt1]) hCE_pos.le hnoise hmod1 hmod2

/-- Unified unweighted evanescent core for ALL `m ≥ 2` in the regime `T ≥ T₀`, `k ≤ T`. -/
private lemma disjointFace_evanescent_core_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    ∃ T₀ C_core : ℝ, 1 < T₀ ∧ 0 < C_core ∧
      ∀ {k δ : ℝ},
        (hk : IsHelmholtzSpectralGap L k) →
        0 < δ → δ ≤ 1 / 27 →
        T₀ ≤ Real.log (Real.log (1 / δ)) →
        k ≤ Real.log (Real.log (1 / δ)) →
        ∀ {a b : ℕ → R3 → ℝ}
          (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
          (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
          (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
          (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
          (_ha_cd1 : ContDiff ℝ 1 (a m)) (_hb_cd1 : ContDiff ℝ 1 (b m))
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a m) x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b m) x| ≤ M_d)
          (_hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
            VanishesOffTopFace L g → VanishesOffBotFace L h →
            ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤
              helmPolyRadius L M_a N k),
            |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a m x - b m x) * φ x| ≤
            (C_core / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
  rcases Nat.even_or_odd m with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
  · have hm_eq : m = 2 * d := by omega
    subst hm_eq
    exact disjointFace_evanescent_core_even_3D hL hMa hMd (by omega) hmN
  · subst hd_eq
    exact disjointFace_evanescent_core_odd_3D hL hMa hMd (by omega) hmN

/-- **HEADLINE THEOREM 2 (100% Unweighted Disjoint-Face Evanescent Stability for ALL `m ≥ 2`):**
For EVERY polynomial degree `m ≥ 2` (`m ≤ N`) — with **ZERO** interior weight (`W ≡ 1`!) —
and EVERY spectral-gap wavenumber `k > 0` and noise level `0 < δ ≤ 1/27`,
`δ`-close disjoint opposite-face (`F_+ × F_-`) nonlinear Helmholtz DtN maps enforce the
explicit `H⁻¹` stability estimate
`|∫_{Q_L} (a_m - b_m) φ| ≤ C_ev * (1 + k)^{1/5} / (log log (1/δ))^{1/5} * ‖φ‖_{H¹}`,
with `C_ev` completely independent of `k` and `δ`. -/
theorem disjointFace_nonlinear_helmholtz_evanescent_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    ∃ C_ev : ℝ, 0 < C_ev ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k),
        0 < δ → δ ≤ 1 / 27 →
        ∀ {a b : ℕ → R3 → ℝ}
          (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
          (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
          (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
          (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
          (_ha_cd1 : ContDiff ℝ 1 (a m)) (_hb_cd1 : ContDiff ℝ 1 (b m))
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a m) x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b m) x| ≤ M_d)
          (_hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
            VanishesOffTopFace L g → VanishesOffBotFace L h →
            ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
            |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a m x - b m x) * φ x| ≤
            (C_ev * (1 + k) ^ ((1 : ℝ) / 5) / (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5)) *
              ‖embH1 L hL φ hφ‖ := by
  obtain ⟨T₀, C_core, hT0_gt1, hC_core, hcore⟩ :=
    disjointFace_evanescent_core_3D hL hMa hMd hm2 hmN
  set C_ev : ℝ := max C_core (2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5) + 1)
  have hCev_pos : 0 < C_ev := lt_of_lt_of_le hC_core (le_max_left _ _)
  refine ⟨C_ev, hCev_pos, ?_⟩
  intro k δ hk hδ_pos hδ_le a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  have ⟨_, hT1⟩ := log_log_gt_one_of_le_inv27 hδ_pos hδ_le
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_pos : 0 < T := by linarith
  have hT5_pos : 0 < T ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hT_pos _
  have h1k_ge1 : (1 : ℝ) ≤ 1 + k := by linarith [hk.1]
  have h1k5_ge1 : (1 : ℝ) ≤ (1 + k) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow h1k_ge1 (by norm_num)
  by_cases hreg : T₀ ≤ T ∧ k ≤ T
  · have hc := hcore hk hδ_pos hδ_le hreg.1 hreg.2 ha_c hb_c ha_b hb_b ha_cd1 hb_cd1
      ha_db hb_db hagree hDtN hφ hφ_bdry
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine div_le_div_of_nonneg_right ?_ hT5_pos.le
    calc C_core ≤ C_ev := le_max_left _ _
      _ ≤ C_ev * (1 + k) ^ ((1 : ℝ) / 5) := le_mul_of_one_le_right hCev_pos.le h1k5_ge1
  · have hT_le : T ≤ (T₀ + 1) * (1 + k) := by
      rw [not_and_or] at hreg
      rcases hreg with h1 | h2
      · push Not at h1; nlinarith [hk.1, hT0_gt1]
      · push Not at h2; nlinarith [hk.1, hT0_gt1]
    have hT5_le : T ^ ((1 : ℝ) / 5) ≤ (T₀ + 1) ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5) := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      exact Real.rpow_le_rpow hT_pos.le hT_le (by norm_num)
    have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
    have hL2 := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_a)
      ((ha_c m hm_mem).sub (hb_c m hm_mem))
      (fun x hx => (abs_sub _ _).trans (by linarith [ha_b m hm_mem x hx, hb_b m hm_mem x hx]))
      hφ hφ_bdry
    refine hL2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [le_div_iff₀ hT5_pos]
    have hC2 : 2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5) ≤ C_ev := by
      have : 2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5) + 1 ≤ C_ev := le_max_right _ _
      linarith
    calc 2 * M_a * Real.sqrt (L ^ 3) * T ^ ((1 : ℝ) / 5)
        ≤ 2 * M_a * Real.sqrt (L ^ 3) * ((T₀ + 1) ^ ((1 : ℝ) / 5) * (1 + k) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left hT5_le (by positivity)
      _ = (2 * M_a * Real.sqrt (L ^ 3) * (T₀ + 1) ^ ((1 : ℝ) / 5)) * (1 + k) ^ ((1 : ℝ) / 5) := by
          ring
      _ ≤ C_ev * (1 + k) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hC2 (by positivity)

/-- **HEADLINE THEOREM 3 (Uniform Hybrid Increasing Stability on Disjoint Faces `F_+ × F_-`):**
Unifies the high-wavenumber propagating regime (Headline Theorem 1) and the zero-filler evanescent
regime (Headline Theorem 2) into a **SINGLE UNIFORM** bound valid across **ALL** spectral-gap
wavenumbers `k ≥ π / L` AND **ALL** noise levels `0 < δ ≤ 1 / 27`, with constants `C₁, C₃ > 0`
completely independent of BOTH `k` and `δ`:
`|∫_{Q_L} dfhPropWeight L m * (a_m - b_m) * φ|`
`≤ (C₁ * (1 + k)^{2m+2} * δ^{1/(m+1)} + C₃ / (k^{1/5} + (log log (1/δ))^{1/5})) * ‖φ‖_{H¹}`.
- Fixed `k`, `δ → 0`: decays at `O((log log(1/δ))^{-1/5})` (evanescent regime takes over);
- Large `k`, `δ` small: decays at `O(k^{-1/5})` (propagating increasing-stability regime);
- For `m = 2` and `m = 3` (cubic Kerr), `dfhPropWeight L m ≡ 1` (**100% UNWEIGHTED**)! -/
theorem disjointFace_nonlinear_helmholtz_hybrid_increasing_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k),
        Real.pi / L ≤ k → 0 < δ → δ ≤ 1 / 27 →
        ∀ {a b : ℕ → R3 → ℝ}
          (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
          (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
          (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
          (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
          (_ha_cd1 : ContDiff ℝ 1 (a m)) (_hb_cd1 : ContDiff ℝ 1 (b m))
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a m) x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b m) x| ≤ M_d)
          (_hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
            VanishesOffTopFace L g → VanishesOffBotFace L h →
            ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
            |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, dfhPropWeight L m x * (a m x - b m x) * φ x| ≤
            (C₁ * (1 + k) ^ (2 * m + 2) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) +
              C₃ / (k ^ ((1 : ℝ) / 5) + (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5))) *
              ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C₁, C₃_p, hC1, hC3p, hprop⟩ :=
    disjointFace_nonlinear_helmholtz_propagating_increasing_stability_3D hL hMa hMd hm2 hmN
  obtain ⟨T₀, C_core, hT0_gt1, hC_core, hcore⟩ :=
    disjointFace_evanescent_core_3D hL hMa hMd hm2 hmN
  set r : ℕ := (m - 2) / 2
  set C_W : ℝ := (2 / L) ^ (2 * r) * (2 + 6 * (r : ℝ) * (Real.pi / L))
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  set C₃ : ℝ := max (2 * C₃_p) (max (2 * C_core * C_W)
    (4 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) + 1))
  have hC3_pos : 0 < C₃ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, C₃, hC1, hC3_pos, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  have hδ_le1 : δ ≤ 1 := by linarith
  have ⟨_, hT1⟩ := log_log_gt_one_of_le_inv27 hδ_pos hδ_le
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hk_pos : 0 < k := hk.1
  have hT_pos : 0 < T := by linarith
  have hk5_pos : 0 < k ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hk_pos _
  have hT5_pos : 0 < T ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hT_pos _
  have hsum_pos : 0 < k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5) := by linarith
  have hdtn_nn : 0 ≤ C₁ * (1 + k) ^ (2 * m + 2) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
    have := hk_pos.le; positivity
  by_cases hTk : T ≤ k
  · -- Regime 1 (`T ≤ k`): propagating increasing stability dominates!
    have hp := hprop hk hk_lo hδ_pos hδ_le1 ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
      hagree hDtN hφ hφ_bdry
    refine hp.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (norm_nonneg _))
    have hT5_le : T ^ ((1 : ℝ) / 5) ≤ k ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hT_pos.le hTk (by norm_num)
    have h2C : 2 * C₃_p ≤ C₃ := le_max_left _ _
    rw [div_le_div_iff₀ hk5_pos hsum_pos]
    nlinarith [hT5_le, h2C, hk5_pos, hC3p]
  · push Not at hTk
    have hk5_le : k ^ ((1 : ℝ) / 5) ≤ T ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow hk_pos.le hTk.le (by norm_num)
    by_cases hT0 : T₀ ≤ T
    · -- Regime 2 (`k < T` and `T ≥ T₀`): evanescent core applied to `φ̃ = dfhPropWeight L m * φ`!
      have hφw_cd : ContDiff ℝ 1 (fun x => dfhPropWeight L m x * φ x) :=
        ((dfhFillerWeight_contDiff L r).of_le (by norm_num)).mul hφ
      have hφw_bdry : VanishesBoxBdryR L (fun x => dfhPropWeight L m x * φ x) :=
        vanishesBoxBdryR_mul_dfhFillerWeight r hφ_bdry
      have hev := hcore hk hδ_pos hδ_le hT0 hTk.le ha_c hb_c ha_b hb_b ha_cd1 hb_cd1
        ha_db hb_db hagree hDtN hφw_cd hφw_bdry
      have hint_eq : (∫ x in boxSetND b3 L, dfhPropWeight L m x * (a m x - b m x) * φ x) =
          ∫ x in boxSetND b3 L, (a m x - b m x) * (dfhPropWeight L m x * φ x) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      rw [hint_eq]
      have hnorm_w := norm_embH1_mul_dfhFillerWeight_le hL r hφ
      have hstep1 : |∫ x in boxSetND b3 L, (a m x - b m x) * (dfhPropWeight L m x * φ x)| ≤
          (C_core * C_W / T ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by
        calc _ ≤ (C_core / T ^ ((1 : ℝ) / 5)) *
              ‖embH1 L hL (fun x => dfhPropWeight L m x * φ x) hφw_cd‖ := hev
          _ ≤ (C_core / T ^ ((1 : ℝ) / 5)) * (C_W * ‖embH1 L hL φ hφ‖) :=
              mul_le_mul_of_nonneg_left hnorm_w (by positivity)
          _ = (C_core * C_W / T ^ ((1 : ℝ) / 5)) * ‖embH1 L hL φ hφ‖ := by ring
      refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h2C : 2 * C_core * C_W ≤ C₃ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hdiv : C_core * C_W / T ^ ((1 : ℝ) / 5) ≤
          C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        rw [div_le_div_iff₀ hT5_pos hsum_pos]
        nlinarith [hk5_le, h2C, hT5_pos, hC_core, hCW_pos]
      linarith
    · -- Regime 3 (`k < T < T₀`): bounded regime, direct `L²-H¹` bound!
      push Not at hT0
      have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
      set G : R3 → ℝ := fun x => dfhPropWeight L m x * (a m x - b m x)
      have hG_c : Continuous G :=
        ((dfhFillerWeight_contDiff L r).continuous).mul ((ha_c m hm_mem).sub (hb_c m hm_mem))
      have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a * (2 / L) ^ (2 * r) := fun x hx => by
        dsimp only [G]; rw [abs_mul]
        calc |dfhPropWeight L m x| * |a m x - b m x|
            ≤ (2 / L) ^ (2 * r) * (2 * M_a) :=
              mul_le_mul (abs_dfhFillerWeight_le hL r x)
                ((abs_sub _ _).trans (by linarith [ha_b m hm_mem x hx, hb_b m hm_mem x hx]))
                (abs_nonneg _) (by positivity)
          _ = 2 * M_a * (2 / L) ^ (2 * r) := by ring
      have hL2 := abs_boxIntegral_le_L2_embH1 hL (by positivity : 0 ≤ 2 * M_a * (2 / L) ^ (2 * r))
        hG_c hG_b hφ hφ_bdry
      refine hL2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hT5_T0 : T ^ ((1 : ℝ) / 5) ≤ T₀ ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow hT_pos.le hT0.le (by norm_num)
      have hC3_b : 4 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) ≤ C₃ := by
        have h1 := le_trans (le_max_right _ _) (le_max_right _ _ :
          max (2 * C_core * C_W)
            (4 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) + 1) ≤ C₃)
        linarith
      have hdiv : 2 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) ≤
          C₃ / (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5)) := by
        rw [le_div_iff₀ hsum_pos]
        have hsum_le : k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5) ≤ 2 * T₀ ^ ((1 : ℝ) / 5) := by
          linarith
        calc 2 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) *
              (k ^ ((1 : ℝ) / 5) + T ^ ((1 : ℝ) / 5))
            ≤ 2 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) * (2 * T₀ ^ ((1 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 4 * M_a * (2 / L) ^ (2 * r) * Real.sqrt (L ^ 3) * T₀ ^ ((1 : ℝ) / 5) := by ring
          _ ≤ C₃ := hC3_b
      linarith

/-- **UNWEIGHTED CUBIC KERR COROLLARY OF HEADLINE THEOREM 3 (`m = 3`, `W ≡ 1`!):** -/
theorem disjointFace_kerr_hybrid_increasing_stability_3D
    {L M_a M_d : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMd : 0 ≤ M_d)
    {N : ℕ} (h3N : 3 ≤ N) :
    ∃ C₁ C₃ : ℝ, 0 < C₁ ∧ 0 < C₃ ∧
      ∀ {k δ : ℝ} (hk : IsHelmholtzSpectralGap L k),
        Real.pi / L ≤ k → 0 < δ → δ ≤ 1 / 27 →
        ∀ {a b : ℕ → R3 → ℝ}
          (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
          (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
          (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
          (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
          (_ha_cd1 : ContDiff ℝ 1 (a 3)) (_hb_cd1 : ContDiff ℝ 1 (b 3))
          (_ha_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (a 3) x| ≤ M_d)
          (_hb_db : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 j (b 3) x| ≤ M_d)
          (_hagree : ∀ x ∈ closedBox3 L, a 2 x = b 2 x)
          (_hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
            VanishesOffTopFace L g → VanishesOffBotFace L h →
            ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
            |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
          {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (_hφ_bdry : VanishesBoxBdryR L φ),
          |∫ x in boxSetND b3 L, (a 3 x - b 3 x) * φ x| ≤
            (C₁ * (1 + k) ^ 8 * δ ^ ((1 : ℝ) / 4) +
              C₃ / (k ^ ((1 : ℝ) / 5) + (Real.log (Real.log (1 / δ))) ^ ((1 : ℝ) / 5))) *
              ‖embH1 L hL φ hφ‖ := by
  obtain ⟨C₁, C₃, hC1, hC3, hmain⟩ :=
    disjointFace_nonlinear_helmholtz_hybrid_increasing_stability_3D
      (m := 3) hL hMa hMd (by omega) h3N
  refine ⟨C₁, C₃, hC1, hC3, ?_⟩
  intro k δ hk hk_lo hδ_pos hδ_le a b ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    hagree hDtN φ hφ hφ_bdry
  have hspec := hmain hk hk_lo hδ_pos hδ_le ha_c hb_c ha_b hb_b ha_cd1 hb_cd1 ha_db hb_db
    (fun j hj2 hj3 x hx => by
      have hj : j = 2 := by omega
      rw [hj]; exact hagree x hx)
    hDtN hφ hφ_bdry
  have h31 : (3 : ℝ) + 1 = 4 := by norm_num
  simpa [dfhPropWeight_three, h31] using hspec


/-! ### Section 8: Exact Zero-`C¹` Simultaneous Uniqueness & Concrete Disjoint-Face Kerr Witness -/

/-- Continuous function with zero `L²` integral on `boxSetND b3 L` vanishes on `closedBox3 L`. -/
private lemma eq_zero_on_closedBox3_of_boxIntegral_sq_eq_zero {L : ℝ} (hL : 0 < L)
    {f : R3 → ℝ} (hf : Continuous f)
    (hsq : (∫ x in boxSetND b3 L, f x ^ 2) = 0) :
    ∀ x ∈ closedBox3 L, f x = 0 := by
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrableOn_boxSetND_of_continuousR b3 L (hf.pow 2))).mp hsq
  have hae0 : ∀ᵐ x ∂volume.restrict (boxSetND b3 L), f x = 0 :=
    hae.mono fun x hx => sq_eq_zero_iff.mp hx
  refine eq_zero_on_closedBox3_of_boxFourier_eq_zero hL hf fun ξ => ?_
  exact MeasureTheory.integral_eq_zero_of_ae (hae0.mono fun x hx => by simp [hx])

/-- 2D Riemann–Lebesgue decay via Bessel's inequality for `dirSine1D` (zero `C¹` hypothesis!). -/
private lemma exists_bound_2d_sin_small {L : ℝ} (hL : 0 < L) {F : R3 → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ a b : ℕ, R ≤ max a b →
      |∫ x in boxSetND b3 L, F x *
          Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)| ≤ ε := by
  let φ : ℕ × ℕ → R3 → ℝ := fun p x =>
    (1 / Real.sqrt L) * dirSine1D L p.1 (x 1) * dirSine1D L p.2 (x 2)
  have hφ_c : ∀ p : ℕ × ℕ, Continuous (φ p) := fun p =>
    (continuous_const.mul ((dirSine1D_contDiff L p.1).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L p.2).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have horth : ∀ p q : ℕ × ℕ,
      (∫ x in boxSetND b3 L, φ p x * φ q x) = if p = q then 1 else 0 := fun p q => by
    have hpt : ∀ x : R3, φ p x * φ q x =
        (1 / L) * (dirSine1D L p.1 (x 1) * dirSine1D L q.1 (x 1)) *
        (dirSine1D L p.2 (x 2) * dirSine1D L q.2 (x 2)) := fun x => by
      dsimp only [φ]
      have hsq : (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hL.le]
      calc (1 / Real.sqrt L * dirSine1D L p.1 (x 1) * dirSine1D L p.2 (x 2)) *
            (1 / Real.sqrt L * dirSine1D L q.1 (x 1) * dirSine1D L q.2 (x 2))
          = ((1 / Real.sqrt L) * (1 / Real.sqrt L)) *
            (dirSine1D L p.1 (x 1) * dirSine1D L q.1 (x 1)) *
            (dirSine1D L p.2 (x 2) * dirSine1D L q.2 (x 2)) := by ring
        _ = _ := by rw [hsq]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      boxIntegral_sep3 hL (f0 := fun _ => 1 / L)
        (f1 := fun t => dirSine1D L p.1 t * dirSine1D L q.1 t)
        (f2 := fun t => dirSine1D L p.2 t * dirSine1D L q.2 t),
      intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring,
      mul_one_div_cancel hL.ne', one_mul,
      integral_dirSine1D_mul hL p.1 q.1, integral_dirSine1D_mul hL p.2 q.2]
    rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have hsum : Summable (fun p : ℕ × ℕ => (∫ x in boxSetND b3 L, F x * φ p x) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun s =>
      bessel_finite_box hL s φ (fun p _ => hφ_c p) (fun p _ q _ => horth p q) hF
  have htend := hsum.tendsto_cofinite_zero
  set δ₀ : ℝ := (ε * 2 / (L * Real.sqrt L)) ^ 2
  have hδ0_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hfin : {p : ℕ × ℕ | δ₀ ≤ (∫ x in boxSetND b3 L, F x * φ p x) ^ 2}.Finite := by
    have hev := htend.eventually (gt_mem_nhds hδ0_pos)
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hp ⊢; exact hp
  refine ⟨hfin.toFinset.sup (fun p => max p.1 p.2) + 1, fun a b hab => ?_⟩
  have hnot : (a, b) ∉ hfin.toFinset := fun hmem => by
    have hle : max a b ≤ hfin.toFinset.sup (fun p => max p.1 p.2) :=
      Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hmem
    omega
  have hlt : (∫ x in boxSetND b3 L, F x * φ (a, b) x) ^ 2 < δ₀ := by
    by_contra hge; push Not at hge
    exact hnot (hfin.mem_toFinset.mpr hge)
  have habs_lt : |∫ x in boxSetND b3 L, F x * φ (a, b) x| ≤ ε * 2 / (L * Real.sqrt L) := by
    have h1 := Real.sqrt_le_sqrt hlt.le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hrel : (∫ x in boxSetND b3 L, F x * φ (a, b) x) =
      (2 / (L * Real.sqrt L)) * (∫ x in boxSetND b3 L, F x *
        Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [φ]; unfold dirSine1D
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc F x * (1 / Real.sqrt L *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L)) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)))
        = (1 / Real.sqrt L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (F x * Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)) := by ring
      _ = _ := by rw [hsq]; ring
  rw [hrel, abs_mul, abs_of_pos (by positivity : 0 < 2 / (L * Real.sqrt L))] at habs_lt
  have hpos : (0 : ℝ) < 2 / (L * Real.sqrt L) := by positivity
  have : 2 / (L * Real.sqrt L) * |∫ x in boxSetND b3 L, F x *
        Real.sin (Real.pi * ((a : ℝ) + 1) * (x 1 + L / 2) / L) *
        Real.sin (Real.pi * ((b : ℝ) + 1) * (x 2 + L / 2) / L)| ≤
      2 / (L * Real.sqrt L) * ε := by
    linarith [show ε * 2 / (L * Real.sqrt L) = 2 / (L * Real.sqrt L) * ε by ring]
  exact le_of_mul_le_mul_left this hpos

/-- 2D Riemann–Lebesgue decay via Bessel's inequality for `neuCos1D` (zero `C¹` hypothesis!). -/
private lemma exists_bound_2d_cos_small {L : ℝ} (hL : 0 < L) {F : R3 → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ a b : ℕ, R ≤ max a b →
      |∫ x in boxSetND b3 L, F x *
          Real.cos (Real.pi * (a : ℝ) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * (b : ℝ) * (x 2 + L / 2) / L)| ≤ ε := by
  let φ : ℕ × ℕ → R3 → ℝ := fun p x =>
    (1 / Real.sqrt L) * neuCos1D L p.1 (x 1) * neuCos1D L p.2 (x 2)
  have hφ_c : ∀ p : ℕ × ℕ, Continuous (φ p) := fun p =>
    (continuous_const.mul ((neuCos1D_contDiff L p.1).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((neuCos1D_contDiff L p.2).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have horth : ∀ p q : ℕ × ℕ,
      (∫ x in boxSetND b3 L, φ p x * φ q x) = if p = q then 1 else 0 := fun p q => by
    have hpt : ∀ x : R3, φ p x * φ q x =
        (1 / L) * (neuCos1D L p.1 (x 1) * neuCos1D L q.1 (x 1)) *
        (neuCos1D L p.2 (x 2) * neuCos1D L q.2 (x 2)) := fun x => by
      dsimp only [φ]
      have hsq : (1 / Real.sqrt L) * (1 / Real.sqrt L) = 1 / L := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hL.le]
      calc (1 / Real.sqrt L * neuCos1D L p.1 (x 1) * neuCos1D L p.2 (x 2)) *
            (1 / Real.sqrt L * neuCos1D L q.1 (x 1) * neuCos1D L q.2 (x 2))
          = ((1 / Real.sqrt L) * (1 / Real.sqrt L)) *
            (neuCos1D L p.1 (x 1) * neuCos1D L q.1 (x 1)) *
            (neuCos1D L p.2 (x 2) * neuCos1D L q.2 (x 2)) := by ring
        _ = _ := by rw [hsq]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      boxIntegral_sep3 hL (f0 := fun _ => 1 / L)
        (f1 := fun t => neuCos1D L p.1 t * neuCos1D L q.1 t)
        (f2 := fun t => neuCos1D L p.2 t * neuCos1D L q.2 t),
      intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring,
      mul_one_div_cancel hL.ne', one_mul,
      integral_neuCos1D_mul hL p.1 q.1, integral_neuCos1D_mul hL p.2 q.2]
    rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
  have hsum : Summable (fun p : ℕ × ℕ => (∫ x in boxSetND b3 L, F x * φ p x) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun s =>
      bessel_finite_box hL s φ (fun p _ => hφ_c p) (fun p _ q _ => horth p q) hF
  have htend := hsum.tendsto_cofinite_zero
  set δ₀ : ℝ := (ε / (L * Real.sqrt L)) ^ 2
  have hδ0_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hfin : {p : ℕ × ℕ | δ₀ ≤ (∫ x in boxSetND b3 L, F x * φ p x) ^ 2}.Finite := by
    have hev := htend.eventually (gt_mem_nhds hδ0_pos)
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hp ⊢; exact hp
  refine ⟨hfin.toFinset.sup (fun p => max p.1 p.2) + 1, fun a b hab => ?_⟩
  have hnot : (a, b) ∉ hfin.toFinset := fun hmem => by
    have hle : max a b ≤ hfin.toFinset.sup (fun p => max p.1 p.2) :=
      Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hmem
    omega
  have hlt : (∫ x in boxSetND b3 L, F x * φ (a, b) x) ^ 2 < δ₀ := by
    by_contra hge; push Not at hge
    exact hnot (hfin.mem_toFinset.mpr hge)
  have habs_lt : |∫ x in boxSetND b3 L, F x * φ (a, b) x| ≤ ε / (L * Real.sqrt L) := by
    have h1 := Real.sqrt_le_sqrt hlt.le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    exact h1
  set c_ab : ℝ := (1 / Real.sqrt L) * Real.sqrt (neuWeight a / L) * Real.sqrt (neuWeight b / L)
  have hwa_ge1 : (1 : ℝ) ≤ neuWeight a := by unfold neuWeight; split_ifs <;> norm_num
  have hwb_ge1 : (1 : ℝ) ≤ neuWeight b := by unfold neuWeight; split_ifs <;> norm_num
  have hcab_ge : 1 / (L * Real.sqrt L) ≤ c_ab := by
    have h1 : Real.sqrt (1 / L) ≤ Real.sqrt (neuWeight a / L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hwa_ge1 hL.le)
    have h2 : Real.sqrt (1 / L) ≤ Real.sqrt (neuWeight b / L) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hwb_ge1 hL.le)
    have hsq : Real.sqrt (1 / L) * Real.sqrt (1 / L) = 1 / L := Real.mul_self_sqrt (by positivity)
    dsimp only [c_ab]
    calc 1 / (L * Real.sqrt L) = (1 / Real.sqrt L) * (Real.sqrt (1 / L) * Real.sqrt (1 / L)) := by
          rw [hsq]; ring
      _ ≤ (1 / Real.sqrt L) * (Real.sqrt (neuWeight a / L) * Real.sqrt (neuWeight b / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (by positivity)
      _ = _ := by ring
  have hrel : (∫ x in boxSetND b3 L, F x * φ (a, b) x) =
      c_ab * (∫ x in boxSetND b3 L, F x *
        Real.cos (Real.pi * (a : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (b : ℝ) * (x 2 + L / 2) / L)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [φ, c_ab]; unfold neuCos1D; ring
  have hcab_pos : 0 < c_ab := lt_of_lt_of_le (by positivity) hcab_ge
  rw [hrel, abs_mul, abs_of_pos hcab_pos] at habs_lt
  have hpos : (0 : ℝ) < 1 / (L * Real.sqrt L) := by positivity
  have hmul : (1 / (L * Real.sqrt L)) * |∫ x in boxSetND b3 L, F x *
        Real.cos (Real.pi * (a : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (b : ℝ) * (x 2 + L / 2) / L)| ≤
      (1 / (L * Real.sqrt L)) * ε := by
    calc _ ≤ c_ab * |∫ x in boxSetND b3 L, F x *
          Real.cos (Real.pi * (a : ℝ) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * (b : ℝ) * (x 2 + L / 2) / L)| :=
          mul_le_mul_of_nonneg_right hcab_ge (abs_nonneg _)
      _ ≤ ε / (L * Real.sqrt L) := habs_lt
      _ = (1 / (L * Real.sqrt L)) * ε := by ring
  exact le_of_mul_le_mul_left hmul hpos

/-- **Shared Zero-`C¹` Axial Reduction for Equal `F_+ × F_-` DtN Maps (ALL `m ≥ 2`):**
Given merely continuous `a_j, b_j` with equal disjoint-face DtN maps at ANY single spectral-gap
`k > 0`, produces arbitrarily large `N_idx ≥ R_min` and `K` (`3 N_idx ≤ 4 K`) such that
`|∫ (a_m - b_m) * exp((1+n)(x 0 + L/2)) * H₁(x 1) * H₂(x 2)| ≤ ε`. -/
private lemma zero_evan_exp_integral_small
    {L M_a k ε : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a) (hε : 0 < ε)
    {N m n P Q R_min : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∃ N_idx K : ℕ, R_min ≤ N_idx ∧ 1 ≤ N_idx ∧ 1 ≤ K ∧ K ≤ N_idx ∧ 3 * N_idx ≤ 4 * K ∧
      let p₁ : ℕ := (m + 1) / 2
      let p₂ : ℕ := m / 2
      let As : ℕ := p₁ * N_idx + p₂ * K + P
      let Bs : ℕ := p₂ * N_idx + p₁ * K + Q
      let g₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx else K
      let g₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K else N_idx
      |∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
            ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
          (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
            ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)))| ≤ ε := by
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  set G : R3 → ℝ := fun x => a m x - b m x
  have hG_c : Continuous G := (ha_c m hm_mem).sub (hb_c m hm_mem)
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ 2 * M_a := fun x hx =>
    (abs_sub _ _).trans (by linarith [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
  set c : ℝ := evanRateC L m P Q n
  have hc_nn : 0 ≤ c := evanRateC_nonneg L m P Q n
  set E_num : ℝ := Real.pi / L * (16 * (m : ℝ) * (c + 1) ^ 3 + 16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) +
    Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2
  set C_ax : ℝ := 2 * M_a * L ^ 2 *
    (L ^ 2 * E_num + ((m : ℝ) + 1) * L / (2 * Real.pi)) * Real.exp (((n : ℝ) + 2) * L)
  set R_big : ℝ := max 16 (max (4 * c) (max (4 * ((P : ℝ) + (Q : ℝ)))
    (max (4 * (k * L / Real.pi)) (max (E_num + 1) (max (C_ax / ε + 1) ((R_min : ℝ) + 1))))))
  set N_idx : ℕ := Nat.ceil (R_big ^ 2) + 16
  have hRbig_ge16 : 16 ≤ R_big := le_max_left _ _
  have hN16 : 16 ≤ N_idx := by omega
  have hN1 : 1 ≤ N_idx := by omega
  have hsqN_ge_Rbig : R_big ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : R_big ^ 2 ≤ (N_idx : ℝ) := by
      have hc := Nat.le_ceil (R_big ^ 2)
      have h2 : (Nat.ceil (R_big ^ 2) : ℝ) ≤ (N_idx : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (R_big ^ 2) ≤ N_idx)
      exact hc.trans h2
    calc R_big = Real.sqrt (R_big ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (N_idx : ℝ) := Real.sqrt_le_sqrt h1
  have hN_ge_Rmin : R_min ≤ N_idx := by
    have h1 : (R_min : ℝ) + 1 ≤ R_big :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have h2 : R_big ≤ (N_idx : ℝ) := by
      have : R_big ≤ R_big ^ 2 := by nlinarith [hRbig_ge16]
      have hc := Nat.le_ceil (R_big ^ 2)
      have h3 : (Nat.ceil (R_big ^ 2) : ℝ) ≤ (N_idx : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (R_big ^ 2) ≤ N_idx)
      linarith
    exact_mod_cast (by linarith : (R_min : ℝ) ≤ (N_idx : ℝ))
  set D : ℕ := Nat.floor (c * Real.sqrt (N_idx : ℝ))
  set K : ℕ := N_idx - D
  set p₁ : ℕ := (m + 1) / 2
  set p₂ : ℕ := m / 2
  set As : ℕ := p₁ * N_idx + p₂ * K + P
  set Bs : ℕ := p₂ * N_idx + p₁ * K + Q
  set n₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx - 1 else K - 1
  set n₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K - 1 else N_idx - 1
  set g₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx else K
  set g₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K else N_idx
  set γ₁ : ℝ := wgEvanFreq L k (N_idx - 1) (K - 1)
  set γs : ℝ := wgEvanFreq L k (As - 1) (Bs - 1)
  have hc_le_sq : c ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    have : 4 * c ≤ R_big := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [this, hsqN_ge_Rbig]
  have hPQ_le_sq : (P : ℝ) + (Q : ℝ) ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    have : 4 * ((P : ℝ) + (Q : ℝ)) ≤ R_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [this, hsqN_ge_Rbig]
  have hRk_le_sq : k * L / Real.pi ≤ Real.sqrt (N_idx : ℝ) / 4 := by
    have : 4 * (k * L / Real.pi) ≤ R_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith [this, hsqN_ge_Rbig]
  obtain ⟨hK1, hKN, h3N, hA1, hB1, hevan1, hevans, hγ1_ge, hγs_ge, hγ_le, hγ1_le, _,
    hμs_le, hgap⟩ :=
    evan_zeroFiller_rate_bounds hL hk.1.le hm2 hN16 hc_le_sq hPQ_le_sq hRk_le_sq
  change 1 ≤ K at hK1; change 3 * N_idx ≤ 4 * K at h3N
  change 1 ≤ As at hA1; change 1 ≤ Bs at hB1
  change (N_idx : ℝ) * (Real.pi / L) ≤ γ₁ at hγ1_ge
  change (m : ℝ) * (N_idx : ℝ) * (Real.pi / L) ≤ γs at hγs_ge
  change γ₁ ≤ γs at hγ_le
  change γ₁ ≤ 2 * (N_idx : ℝ) * (Real.pi / L) at hγ1_le
  change wgTransFreq L (As - 1) (Bs - 1) ≤ 2 * (m : ℝ) * (N_idx : ℝ) * (Real.pi / L) at hμs_le
  have hγ1_pos : 0 < γ₁ := lt_of_lt_of_le (by positivity) hγ1_ge
  have hγs_pos : 0 < γs := lt_of_lt_of_le hγ1_pos hγ_le
  refine ⟨N_idx, K, hN_ge_Rmin, hN1, hK1, hKN, h3N, ?_⟩
  -- Exact zero of the evanescent multilinear integral (`δ → 0+` in `dfHelm_multilinear_evan_bound`)
  have hev_zero : (∫ x in boxSetND b3 L, G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
      ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x) = 0 := by
    by_contra hne0
    set J := |∫ x in boxSetND b3 L, G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
      ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x|
    have hJ_pos : 0 < J := abs_pos.mpr hne0
    set M_lin : ℝ := dfhEvanLinConst L M_a N m * (1 + k) ^ (2 * m) *
      Real.exp ((2 * ((m : ℝ) + 1) * Real.pi + 1) * (N_idx : ℝ)) + 1
    have hMlin_pos : 0 < M_lin := by
      have := dfhEvanLinConst_nonneg hL hMa N m; have := hk.1.le; dsimp only [M_lin]; positivity
    set c_scale : ℝ := 2 ^ (m + 1) * Real.exp (-γs * L)
    have hcs_pos : 0 < c_scale := by dsimp only [c_scale]; positivity
    set δ : ℝ := min 1 ((c_scale * J / (2 * M_lin)) ^ (m + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hDtN_δ : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
        VanishesOffTopFace L g → VanishesOffBotFace L h →
        ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
        |weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
          weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun g h hg hh hgt hhb hsm => by
      rw [hDtN g h hg hh hgt hhb hsm, sub_self, abs_zero]; positivity
    have hγ1_eq : ∀ i : Fin m, wgEvanFreq L k (n₁ i) (n₂ i) = γ₁ := fun i => by
      dsimp only [n₁, n₂, γ₁]; split_ifs
      · rfl
      · exact wgEvanFreq_comm L k (K - 1) (N_idx - 1)
    have hevan_f : ∀ i : Fin m, k ^ 2 ≤ wgTransFreq L (n₁ i) (n₂ i) ^ 2 := fun i => by
      dsimp only [n₁, n₂]; split_ifs
      · exact hevan1
      · rw [wgTransFreq_comm]; exact hevan1
    have hbd := dfHelm_multilinear_evan_bound hL hk hMa hδ_pos hδ_le1 hm2 hmN hN1
      ha_c hb_c ha_b hb_b hagree hDtN_δ (n₁ := n₁) (n₂ := n₂) (m₁ := As - 1) (m₂ := Bs - 1)
      (γ₁ := γ₁) hγ1_eq hγ1_le hevan_f hevans hμs_le
    have hδ_pow : δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) ≤ c_scale * J / (2 * M_lin) := by
      have h1 : δ ≤ (c_scale * J / (2 * M_lin)) ^ (m + 1) := min_le_right _ _
      calc δ ^ ((1 : ℝ) / ((m : ℝ) + 1))
          ≤ ((c_scale * J / (2 * M_lin)) ^ (m + 1)) ^ ((1 : ℝ) / ((m : ℝ) + 1)) :=
            Real.rpow_le_rpow hδ_pos.le h1 (by positivity)
        _ = (c_scale * J / (2 * M_lin)) ^ (((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((m : ℝ) + 1))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        _ = c_scale * J / (2 * M_lin) := by
            push_cast; rw [mul_one_div_cancel (by positivity : ((m : ℝ) + 1) ≠ 0), Real.rpow_one]
    have hlt : c_scale * J < c_scale * J := by
      calc c_scale * J ≤ (M_lin - 1) * δ ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
            dsimp only [c_scale, J, M_lin, G, γs]; linarith [hbd]
        _ ≤ M_lin * (c_scale * J / (2 * M_lin)) :=
            mul_le_mul (by linarith) hδ_pow (by positivity) hMlin_pos.le
        _ = c_scale * J / 2 := by field_simp [hMlin_pos.ne']
        _ < c_scale * J := by linarith [mul_pos hcs_pos hJ_pos]
    exact lt_irrefl _ hlt
  let H₁ : R3 → ℝ := fun x => Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
    ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)
  let H₂ : R3 → ℝ := fun x => Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
    ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)
  have hgn1 : ∀ i : Fin m, n₁ i + 1 = g₁ i := fun i => by dsimp only [n₁, g₁]; split_ifs <;> omega
  have hgn2 : ∀ i : Fin m, n₂ i + 1 = g₂ i := fun i => by dsimp only [n₂, g₂]; split_ifs <;> omega
  have hH1_c : Continuous H₁ :=
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const
        L)).mul (continuous_finsetProd _ fun i _ =>
      Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add continuous_const)).div_const
          L))
  have hH2_c : Continuous H₂ :=
    (Real.continuous_sin.comp ((continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const
        L)).mul (continuous_finsetProd _ fun i _ =>
      Real.continuous_sin.comp ((continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)).div_const
          L))
  have hH1_b : ∀ x : R3, |H₁ x| ≤ 1 := fun x => by
    dsimp only [H₁]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hH2_b : ∀ x : R3, |H₂ x| ≤ 1 := fun x => by
    dsimp only [H₂]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (Real.abs_sin_le_one _)
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_one _))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hI_raw_zero : (∫ x in boxSetND b3 L, G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
      Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ m) *
      (H₁ x * H₂ x)) = 0 := by
    have hax_eq : ∀ x : R3, (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
        (G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
          ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x) =
        (2 / L) ^ (m + 1) * (G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ m) *
          (H₁ x * H₂ x)) := fun x => by
      have hid := evan_zeroFiller_integrand_eq hL hK1 hA1 hB1 hN1 (k := k) (m := m) (x := x)
      have hH1_eq : (Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * ((n₁ i + 1 : ℕ) : ℝ) * (x 1 + L / 2) / L)) = H₁ x := by
        dsimp only [H₁]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hgn1 i]
      have hH2_eq : (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * ((n₂ i + 1 : ℕ) : ℝ) * (x 2 + L / 2) / L)) = H₂ x := by
        dsimp only [H₂]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hgn2 i]
      dsimp only at hid
      rw [hH1_eq, hH2_eq] at hid
      calc (2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
            (G x * botFaceHelmEvan L k (As - 1) (Bs - 1) x *
              ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x)
          = G x * ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
            (botFaceHelmEvan L k (As - 1) (Bs - 1) x *
              ∏ i : Fin m, topFaceHelmEvan L k (n₁ i) (n₂ i) x)) := by ring
        _ = _ := by rw [hid]; ring
    have hmul0 : (2 / L) ^ (m + 1) * (∫ x in boxSetND b3 L, G x *
        ((2 : ℝ) ^ (m + 1) * Real.exp (-γs * L) *
          Real.sinh (γs * (L / 2 - x 0)) * (Real.sinh (γ₁ * (x 0 + L / 2))) ^ m) *
        (H₁ x * H₂ x)) = 0 := by
      rw [← integral_const_mul,
        ← MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hax_eq),
        integral_const_mul, hev_zero, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  have hrep := abs_boxIntegral_evan_axial_replace_le hL hγ1_pos hγs_pos (by omega : 1 ≤ m)
    (r := 1 + (n : ℝ)) (R := (n : ℝ) + 1) (M_G := 2 * M_a) (by linarith) (by positivity)
    (by positivity) hG_c hG_b (hH1_c.mul hH2_c)
    (fun x => by
      dsimp only [Pi.mul_apply]; rw [abs_mul]
      exact (mul_le_mul (hH1_b x) (hH2_b x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  dsimp only [Pi.mul_apply] at hrep
  rw [hI_raw_zero, zero_sub, abs_neg] at hrep
  refine hrep.trans ?_
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
    calc Real.sqrt (N_idx : ℝ) ≤ Real.sqrt ((N_idx : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N_idx : ℝ) := Real.sqrt_sq (by positivity)
  have hgap_En : |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))| ≤ E_num / Real.sqrt (N_idx : ℝ) := by
    have h2 := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2) hsqN_pos hsq_le_N
    have hcomb : Real.pi / L * (16 * (m : ℝ) * (c + 1) ^ 3 +
          16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
        Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / (N_idx : ℝ) ≤
        E_num / Real.sqrt (N_idx : ℝ) := by
      dsimp only [E_num]; linarith [show (Real.pi / L * (16 * (m : ℝ) * (c + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) + Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2) /
        Real.sqrt (N_idx : ℝ) = Real.pi / L * (16 * (m : ℝ) * (c + 1) ^ 3 +
        16 * ((P : ℝ) + (Q : ℝ) + 1) ^ 2) / Real.sqrt (N_idx : ℝ) +
        Real.pi / L * (m : ℝ) * (k * L / Real.pi) ^ 2 / Real.sqrt (N_idx : ℝ) by ring]
    exact hgap.trans hcomb
  have hEn_le1 : E_num / Real.sqrt (N_idx : ℝ) ≤ 1 := by
    rw [div_le_one hsqN_pos]
    have : E_num + 1 ≤ R_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    linarith [this, hsqN_ge_Rbig]
  have hgam_sum : (m : ℝ) / (2 * γ₁) + 1 / (2 * γs) ≤
      ((m : ℝ) + 1) * L / (2 * Real.pi * Real.sqrt (N_idx : ℝ)) := by
    have h1 : (m : ℝ) / (2 * γ₁) ≤ (m : ℝ) * L / (2 * Real.pi * (N_idx : ℝ)) := by
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg m)
        (by positivity : 0 < 2 * ((N_idx : ℝ) * (Real.pi / L)))
        (by linarith only [hγ1_ge] : 2 * ((N_idx : ℝ) * (Real.pi / L)) ≤ 2 * γ₁)
      exact this.trans_eq (by field_simp [hL.ne', Real.pi_ne_zero])
    have h2 : 1 / (2 * γs) ≤ L / (2 * Real.pi * (N_idx : ℝ)) := by
      have hlo : (N_idx : ℝ) * (Real.pi / L) ≤ γs := le_trans hγ1_ge hγ_le
      have := div_le_div_of_nonneg_left zero_le_one
        (by positivity : 0 < 2 * ((N_idx : ℝ) * (Real.pi / L)))
        (by linarith only [hlo] : 2 * ((N_idx : ℝ) * (Real.pi / L)) ≤ 2 * γs)
      exact this.trans_eq (by field_simp [hL.ne', Real.pi_ne_zero])
    have h3 : ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ)) ≤
        ((m : ℝ) + 1) * L / (2 * Real.pi * Real.sqrt (N_idx : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsq_le_N (by positivity))
    linarith [show (m : ℝ) * L / (2 * Real.pi * (N_idx : ℝ)) + L / (2 * Real.pi * (N_idx : ℝ)) =
      ((m : ℝ) + 1) * L / (2 * Real.pi * (N_idx : ℝ)) by ring]
  have hexp_le : Real.exp (((n : ℝ) + 1 + |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))|) * L) ≤
      Real.exp (((n : ℝ) + 2) * L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hgap_En.trans hEn_le1]) hL.le)
  have hCax_div : C_ax / Real.sqrt (N_idx : ℝ) ≤ ε := by
    rw [div_le_iff₀ hsqN_pos]
    have h1 : C_ax / ε + 1 ≤ R_big :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have h2 : C_ax / ε ≤ Real.sqrt (N_idx : ℝ) := by linarith [h1, hsqN_ge_Rbig]
    exact ((div_le_iff₀ hε).mp h2).trans_eq (mul_comm _ _)
  calc 2 * M_a * L ^ 2 *
        (L ^ 2 * |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))| + (m : ℝ) / (2 * γ₁) + 1 / (2 * γs)) *
        Real.exp (((n : ℝ) + 1 + |(m : ℝ) * γ₁ - γs - (1 + (n : ℝ))|) * L)
      ≤ 2 * M_a * L ^ 2 *
        (L ^ 2 * (E_num / Real.sqrt (N_idx : ℝ)) +
          ((m : ℝ) + 1) * L / (2 * Real.pi * Real.sqrt (N_idx : ℝ))) *
        Real.exp (((n : ℝ) + 2) * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left hgap_En (sq_nonneg L), hgam_sum])
          (by positivity))
          hexp_le (Real.exp_pos _).le (by positivity)
    _ = C_ax / Real.sqrt (N_idx : ℝ) := by dsimp only [C_ax]; ring
    _ ≤ ε := hCax_div

/-- Zero-`C¹` exact vanishing of all even-`m` Laplace moments from equal `F_+ × F_-` DtN maps. -/
private lemma zero_laplace_moment_even_of_equal_df_DtN
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {N d n p q : ℕ} (hd : 1 ≤ d) (hmN : 2 * d ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < 2 * d → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    (∫ x in boxSetND b3 L, (a (2 * d) x - b (2 * d) x) *
      Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) = 0 := by
  set m : ℕ := 2 * d
  set P : ℕ := p + 1
  set Q : ℕ := q + 1
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  set F : R3 → ℝ := fun x => (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))
  have hF_c : Continuous F := ((ha_c m hm_mem).sub (hb_c m hm_mem)).mul
    (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))
  suffices hsin_zero : (∫ x in boxSetND b3 L, F x *
      Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) = 0 by
    have hrel : (∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
        (2 / L) * (∫ x in boxSetND b3 L, F x *
          Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)) := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [F, P, Q]; unfold dirSine1D
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
      push_cast
      calc (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            (Real.sqrt (2 / L) * Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L)) *
            (Real.sqrt (2 / L) * Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            ((a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
              Real.sin (Real.pi * ((p : ℝ) + 1) * (x 1 + L / 2) / L) *
              Real.sin (Real.pi * ((q : ℝ) + 1) * (x 2 + L / 2) / L)) := by ring
        _ = _ := by rw [hsq]
    rw [hrel, hsin_zero, mul_zero]
  by_contra hne
  set I_tgt : ℝ := ∫ x in boxSetND b3 L, F x *
    Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) *
    Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L)
  have hI_pos : 0 < |I_tgt| := abs_pos.mpr hne
  set ε : ℝ := |I_tgt| / (8 * (4 : ℝ) ^ m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨R_rl, hRL⟩ := exists_bound_2d_sin_small hL hF_c hε_pos
  obtain ⟨N_idx, K, hN_ge_Rrl, hN1, hK1, hKN, h3N, hI_exp_le⟩ :=
    zero_evan_exp_integral_small hL hk hMa hε_pos (m := m) (n := n) (P := P) (Q := Q)
      (R_min := R_rl + 1) hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN
  set p₁ : ℕ := (m + 1) / 2
  set p₂ : ℕ := m / 2
  set As : ℕ := p₁ * N_idx + p₂ * K + P
  set Bs : ℕ := p₂ * N_idx + p₁ * K + Q
  set g₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx else K
  set g₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K else N_idx
  have ⟨hsum_g1, hsum_g2⟩ := sum_split_fin_even_odd (m := m) hK1 hN1
  set freq₁ : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then g₁ ⟨i.1, h⟩ else As
  set freq₂ : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then g₂ ⟨i.1, h⟩ else Bs
  have hgap1 := evan_transverse_sign_gap g₁ (fun i => by dsimp only [g₁]; split_ifs <;> omega)
    h3N hN1 (P := P)
  have hgap2 := evan_transverse_sign_gap g₂ (fun i => by dsimp only [g₂]; split_ifs <;> omega)
    h3N hN1 (P := Q)
  set σ_res : Fin (m + 1) → Bool := fun i => decide (i.1 < m)
  set σ_neg : Fin (m + 1) → Bool := fun i => decide (¬ (i.1 < m))
  rcases hgap1 with ⟨hres_sum1, hneg_sum1, hres_prod1, hneg_prod1, hres_ne_neg, hspur1⟩
  rcases hgap2 with ⟨hres_sum2, hneg_sum2, _, _, _, hspur2⟩
  let Ω₁ : (Fin (m + 1) → Bool) → ℤ := fun σ =>
    ∑ i : Fin (m + 1), (if σ i then (1 : ℤ) else -1) * (freq₁ i : ℤ)
  let Ω₂ : (Fin (m + 1) → Bool) → ℤ := fun σ =>
    ∑ i : Fin (m + 1), (if σ i then (1 : ℤ) else -1) * (freq₂ i : ℤ)
  have hΩ1_cast : ∀ σ, ((Ω₁ σ : ℤ) : ℝ) =
      ∑ i : Fin (m + 1), boolSign (σ i) *
        (if h : i.1 < m then (g₁ ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin m, g₁ j) + P : ℕ) : ℝ)) :=
    fun σ => by
      dsimp only [Ω₁]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : (if σ i = true then (1 : ℝ) else -1) = boolSign (σ i) := by
        cases σ i <;> simp [boolSign]
      rw [hb]; dsimp only [freq₁]
      by_cases hlt : i.1 < m
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]; congr 2; dsimp only [As, p₁, p₂, g₁]
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum_g1]
  have hΩ2_cast : ∀ σ, ((Ω₂ σ : ℤ) : ℝ) =
      ∑ i : Fin (m + 1), boolSign (σ i) *
        (if h : i.1 < m then (g₂ ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin m, g₂ j) + Q : ℕ) : ℝ)) :=
    fun σ => by
      dsimp only [Ω₂]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : (if σ i = true then (1 : ℝ) else -1) = boolSign (σ i) := by
        cases σ i <;> simp [boolSign]
      rw [hb]; dsimp only [freq₂]
      by_cases hlt : i.1 < m
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]; congr 2; dsimp only [Bs, p₁, p₂, g₂]
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum_g2]
  let Tpair : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → R3 → ℝ := fun ⟨σ₁, σ₂⟩ x =>
    (∏ i : Fin (m + 1), boolSign (σ₁ i)) * (∏ i : Fin (m + 1), boolSign (σ₂ i)) *
    (F x * Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
      Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L))
  have hH_prod : ∀ x : R3, F x *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L))) =
      (1 / (4 : ℝ) ^ (m + 1)) * ∑ p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool), Tpair p x := by
    intro x
    have h1 := prod_sin_odd_eq d (fun i : Fin (2 * d + 1) =>
      Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L)
    have h2 := prod_sin_odd_eq d (fun i : Fin (2 * d + 1) =>
      Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L)
    have hH1_eq : Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
        ∏ i : Fin (2 * d), Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L) =
        ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L) := by
      have hlast : freq₁ (Fin.last (2 * d)) = As := by dsimp only [freq₁, m]; simp
      have hcast : ∀ i : Fin (2 * d), freq₁ (Fin.castSucc i) = g₁ i := fun i => by
        dsimp only [freq₁, m]; simp [i.2]
      symm; rw [Fin.prod_univ_castSucc, hlast,
        Finset.prod_congr rfl fun i _ => by rw [hcast i], mul_comm]
    have hH2_eq : Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
        ∏ i : Fin (2 * d), Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L) =
        ∏ i : Fin (2 * d + 1), Real.sin (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L) := by
      have hlast : freq₂ (Fin.last (2 * d)) = Bs := by dsimp only [freq₂, m]; simp
      have hcast : ∀ i : Fin (2 * d), freq₂ (Fin.castSucc i) = g₂ i := fun i => by
        dsimp only [freq₂, m]; simp [i.2]
      symm; rw [Fin.prod_univ_castSucc, hlast,
        Finset.prod_congr rfl fun i _ => by rw [hcast i], mul_comm]
    have hsum1 : ∀ σ : Fin (2 * d + 1) → Bool,
        (∑ i : Fin (2 * d + 1), boolSign (σ i) * (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L)) =
        Real.pi * (Ω₁ σ : ℝ) * (x 1 + L / 2) / L := fun σ => by
      have hΩ : (Ω₁ σ : ℝ) = ∑ i : Fin (2 * d + 1), boolSign (σ i) * (freq₁ i : ℝ) := by
        dsimp only [Ω₁]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
      rw [hΩ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : ∀ σ : Fin (2 * d + 1) → Bool,
        (∑ i : Fin (2 * d + 1), boolSign (σ i) * (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L)) =
        Real.pi * (Ω₂ σ : ℝ) * (x 2 + L / 2) / L := fun σ => by
      have hΩ : (Ω₂ σ : ℝ) = ∑ i : Fin (2 * d + 1), boolSign (σ i) * (freq₂ i : ℝ) := by
        dsimp only [Ω₂]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
      rw [hΩ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hsum1] at h1; simp_rw [hsum2] at h2
    rw [hH1_eq, hH2_eq, h1, h2]
    have hcoef : ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) * ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) =
        1 / (4 : ℝ) ^ (m + 1) := by
      have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      have h4 : (2 : ℝ) ^ (2 * d + 1) * (2 : ℝ) ^ (2 * d + 1) = (4 : ℝ) ^ (m + 1) := by
        dsimp only [m]; rw [← mul_pow]; norm_num
      calc _ = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) / ((2 : ℝ) ^ (2 * d + 1) * (2 : ℝ) ^ (2 * d + 1)) := by
            ring
        _ = 1 / (4 : ℝ) ^ (m + 1) := by rw [hsq, h4]
    rw [Fintype.sum_prod_type]
    have hprod_sum : (∑ σ₁, (∏ i, boolSign (σ₁ i)) *
          Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
        (∑ σ₂, (∏ i, boolSign (σ₂ i)) *
          Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) =
        ∑ σ₁, ∑ σ₂, (∏ i, boolSign (σ₁ i)) * (∏ i, boolSign (σ₂ i)) *
          (Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ₂ _ => by ring
    calc F x * (((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1) * _) *
          ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1) * _))
        = (((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1)) * ((-1 : ℝ) ^ d / (2 : ℝ) ^ (2 * d + 1))) *
          (F x * ((∑ σ₁, (∏ i, boolSign (σ₁ i)) *
            Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
          (∑ σ₂, (∏ i, boolSign (σ₂ i)) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)))) := by ring
      _ = (1 / (4 : ℝ) ^ (m + 1)) * (F x * ∑ σ₁, ∑ σ₂, (∏ i, boolSign (σ₁ i)) *
            (∏ i, boolSign (σ₂ i)) * (Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L))) := by rw [hcoef, hprod_sum]
      _ = (1 / (4 : ℝ) ^ (m + 1)) * ∑ σ₁, ∑ σ₂, Tpair (σ₁, σ₂) x := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ₂ _ => by dsimp only [Tpair]; ring
  have hiT : ∀ p ∈ (Finset.univ : Finset ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool))),
      IntegrableOn (Tpair p) (boxSetND b3 L) volume := fun ⟨σ₁, σ₂⟩ _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul ((hF_c.mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul (Real.continuous_sin.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const)).div_const L))))
  let Rset : Finset ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :=
    {(σ_res, σ_res), (σ_res, σ_neg), (σ_neg, σ_res), (σ_neg, σ_neg)}
  have hR_val : ∀ r ∈ Rset, (∫ x in boxSetND b3 L, Tpair r x) = I_tgt := fun r hr => by
    have hΩr1 : (Ω₁ σ_res : ℝ) = -(P : ℝ) := by rw [hΩ1_cast]; exact hres_sum1
    have hΩn1 : (Ω₁ σ_neg : ℝ) = (P : ℝ) := by rw [hΩ1_cast]; exact hneg_sum1
    have hΩr2 : (Ω₂ σ_res : ℝ) = -(Q : ℝ) := by rw [hΩ2_cast]; exact hres_sum2
    have hΩn2 : (Ω₂ σ_neg : ℝ) = (Q : ℝ) := by rw [hΩ2_cast]; exact hneg_sum2
    have hpr_neg : (∏ i : Fin (m + 1), boolSign (σ_neg i)) = 1 := by
      rw [hneg_prod1]; dsimp only [m]; rw [pow_mul]; norm_num
    simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, hΩr1, hΩr2]
      have hs1 : Real.sin (Real.pi * -(P : ℝ) * (x 1 + L / 2) / L) =
          -Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) := by
        rw [show Real.pi * -(P : ℝ) * (x 1 + L / 2) / L =
          -(Real.pi * (P : ℝ) * (x 1 + L / 2) / L) by ring, Real.sin_neg]
      have hs2 : Real.sin (Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L) =
          -Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L =
          -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) by ring, Real.sin_neg]
      rw [hs1, hs2]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, hpr_neg, hΩr1, hΩn2]
      have hs1 : Real.sin (Real.pi * -(P : ℝ) * (x 1 + L / 2) / L) =
          -Real.sin (Real.pi * (P : ℝ) * (x 1 + L / 2) / L) := by
        rw [show Real.pi * -(P : ℝ) * (x 1 + L / 2) / L =
          -(Real.pi * (P : ℝ) * (x 1 + L / 2) / L) by ring, Real.sin_neg]
      rw [hs1]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hpr_neg, hres_prod1, hΩn1, hΩr2]
      have hs2 : Real.sin (Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L) =
          -Real.sin (Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show Real.pi * -(Q : ℝ) * (x 2 + L / 2) / L =
          -(Real.pi * (Q : ℝ) * (x 2 + L / 2) / L) by ring, Real.sin_neg]
      rw [hs2]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hpr_neg, hΩn1, hΩn2]; ring
  have hR_card : Rset.card = 4 := by
    dsimp only [Rset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [hres_ne_neg, hres_ne_neg.symm]
  have hnonR_bd : ∀ r ∈ Finset.univ \ Rset, |∫ x in boxSetND b3 L, Tpair r x| ≤ ε := by
    intro ⟨σ₁, σ₂⟩ hr
    have hnot : (σ₁, σ₂) ∉ Rset := (Finset.mem_sdiff.mp hr).2
    have hprod1_abs : |∏ i : Fin (m + 1), boolSign (σ₁ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    have hprod2_abs : |∏ i : Fin (m + 1), boolSign (σ₂ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    have hstrip : |∫ x in boxSetND b3 L, Tpair (σ₁, σ₂) x| =
        |∫ x in boxSetND b3 L, F x *
          Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
          Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)| := by
      dsimp only [Tpair]
      rw [integral_const_mul, abs_mul, abs_mul, hprod1_abs, hprod2_abs, one_mul, one_mul]
    rw [hstrip]
    by_cases h0 : Ω₁ σ₁ = 0 ∨ Ω₂ σ₂ = 0
    · rcases h0 with hz | hz <;> simp [hz, hε_pos.le]
    · push Not at h0
      have ha_pos : 1 ≤ (Ω₁ σ₁).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h0.1)
      have hb_pos : 1 ≤ (Ω₂ σ₂).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h0.2)
      set a₀ := (Ω₁ σ₁).natAbs - 1
      set b₀ := (Ω₂ σ₂).natAbs - 1
      have hmax : R_rl ≤ max a₀ b₀ := by
        have hbad : (σ₁ ≠ σ_res ∧ σ₁ ≠ σ_neg) ∨ (σ₂ ≠ σ_res ∧ σ₂ ≠ σ_neg) := by
          by_cases h1r : σ₁ = σ_res
          · by_cases h2r : σ₂ = σ_res
            · exfalso; apply hnot; subst h1r; subst h2r; simp [Rset]
            · by_cases h2n : σ₂ = σ_neg
              · exfalso; apply hnot; subst h1r; subst h2n; simp [Rset]
              · exact Or.inr ⟨h2r, h2n⟩
          · by_cases h1n : σ₁ = σ_neg
            · by_cases h2r : σ₂ = σ_res
              · exfalso; apply hnot; subst h1n; subst h2r; simp [Rset]
              · by_cases h2n : σ₂ = σ_neg
                · exfalso; apply hnot; subst h1n; subst h2n; simp [Rset]
                · exact Or.inr ⟨h2r, h2n⟩
            · exact Or.inl ⟨h1r, h1n⟩
        rcases hbad with ⟨h1r, h1n⟩ | ⟨h2r, h2n⟩
        · have hg := hspur1 σ₁ h1r h1n
          rw [← hΩ1_cast σ₁] at hg
          have hna : N_idx ≤ (Ω₁ σ₁).natAbs := by
            have : (N_idx : ℝ) ≤ ((Ω₁ σ₁).natAbs : ℝ) := by
              have hcast : ((Ω₁ σ₁).natAbs : ℝ) = |(Ω₁ σ₁ : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rwa [hcast]
            exact_mod_cast this
          have : R_rl ≤ a₀ := by omega
          exact this.trans (le_max_left _ _)
        · have hg := hspur2 σ₂ h2r h2n
          rw [← hΩ2_cast σ₂] at hg
          have hnb : N_idx ≤ (Ω₂ σ₂).natAbs := by
            have : (N_idx : ℝ) ≤ ((Ω₂ σ₂).natAbs : ℝ) := by
              have hcast : ((Ω₂ σ₂).natAbs : ℝ) = |(Ω₂ σ₂ : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rwa [hcast]
            exact_mod_cast this
          have : R_rl ≤ b₀ := by omega
          exact this.trans (le_max_right _ _)
      have habs_sin : |∫ x in boxSetND b3 L, F x *
            Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)| =
          |∫ x in boxSetND b3 L, F x *
            Real.sin (Real.pi * ((a₀ : ℝ) + 1) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * ((b₀ : ℝ) + 1) * (x 2 + L / 2) / L)| := by
        have h1 : ∀ z : ℤ, z ≠ 0 → ∃ s : ℝ, |s| = 1 ∧
            ∀ θ : ℝ, Real.sin (Real.pi * (z : ℝ) * θ / L) =
              s * Real.sin (Real.pi * (((z.natAbs - 1 : ℕ) : ℝ) + 1) * θ / L) := fun z hz => by
          have hna : (((z.natAbs - 1 : ℕ) : ℝ) + 1) = (z.natAbs : ℝ) := by
            have : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)
            exact_mod_cast (by omega : z.natAbs - 1 + 1 = z.natAbs)
          rw [hna]
          rcases Int.natAbs_eq z with hpos | hneg
          · refine ⟨1, by norm_num, fun θ => by
              have hzr : (z : ℝ) = (z.natAbs : ℝ) :=
                (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast _)
              rw [one_mul, hzr]⟩
          · refine ⟨-1, by norm_num, fun θ => ?_⟩
            have hzr : (z : ℝ) = -(z.natAbs : ℝ) :=
              (congrArg (Int.cast : ℤ → ℝ) hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
            rw [hzr, show Real.pi * -(z.natAbs : ℝ) * θ / L =
              -(Real.pi * (z.natAbs : ℝ) * θ / L) by ring, Real.sin_neg]; ring
        obtain ⟨s₁, hs1, hsin1⟩ := h1 (Ω₁ σ₁) h0.1
        obtain ⟨s₂, hs2, hsin2⟩ := h1 (Ω₂ σ₂) h0.2
        have hrew : (∫ x in boxSetND b3 L, F x *
            Real.sin (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.sin (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) =
            (s₁ * s₂) * (∫ x in boxSetND b3 L, F x *
              Real.sin (Real.pi * ((a₀ : ℝ) + 1) * (x 1 + L / 2) / L) *
              Real.sin (Real.pi * ((b₀ : ℝ) + 1) * (x 2 + L / 2) / L)) := by
          rw [← integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [hsin1, hsin2]; ring
        rw [hrew, abs_mul, abs_mul, hs1, hs2, one_mul, one_mul]
      rw [habs_sin]
      exact hRL a₀ b₀ hmax
  have hsum_eq : (∫ x in boxSetND b3 L, F x *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)))) =
      (1 / (4 : ℝ) ^ (m + 1)) * (4 * I_tgt +
        ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hH_prod), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := Tpair) hiT]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ Rset), add_comm]
    congr 1
    rw [Finset.sum_congr rfl hR_val, Finset.sum_const, hR_card, nsmul_eq_mul]; norm_num
  have hcard_sdiff : ((Finset.univ \ Rset).card : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
    have hle : (Finset.univ \ Rset).card ≤
        Fintype.card ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) := Finset.card_le_univ _
    have hcard_eq : Fintype.card ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) =
        4 ^ (m + 1) := by
      simp [Fintype.card_prod, Fintype.card_bool, ← mul_pow]
    rw [hcard_eq] at hle; exact_mod_cast hle
  have hrem_bd : |∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| ≤
      (4 : ℝ) ^ (m + 1) * ε := by
    calc _ ≤ ∑ r ∈ Finset.univ \ Rset, |∫ x in boxSetND b3 L, Tpair r x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.univ \ Rset, ε := Finset.sum_le_sum hnonR_bd
      _ = ((Finset.univ \ Rset).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ (m + 1) * ε := mul_le_mul_of_nonneg_right hcard_sdiff hε_pos.le
  dsimp only [F] at hsum_eq
  dsimp only at hI_exp_le
  rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 : ℝ) ^ (m + 1))] at hI_exp_le
  have h4I_le : 4 * |I_tgt| ≤ 2 * (4 : ℝ) ^ (m + 1) * ε := by
    have h1 : |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| ≤
        (4 : ℝ) ^ (m + 1) * ε := by
      have := mul_le_mul_of_nonneg_left hI_exp_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1))
      have hcancel : (4 : ℝ) ^ (m + 1) * (1 / (4 : ℝ) ^ (m + 1)) = 1 := by
        field_simp [show (4 : ℝ) ^ (m + 1) ≠ 0 by positivity]
      linarith [show (4 : ℝ) ^ (m + 1) * (1 / (4 : ℝ) ^ (m + 1) *
        |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x|) =
        |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| by
          rw [← mul_assoc, hcancel, one_mul]]
    have htri := abs_sub_abs_le_abs_add (4 * I_tgt)
      (∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    linarith
  have hval : 2 * (4 : ℝ) ^ (m + 1) * ε = |I_tgt| := by
    dsimp only [ε]; rw [pow_succ]; field_simp [show (4 : ℝ) ^ m ≠ 0 by positivity]; ring
  linarith

/-- Zero-`C¹` exact vanishing of all odd-`m` Laplace moments from equal `F_+ × F_-` DtN maps. -/
private lemma zero_laplace_moment_odd_of_equal_df_DtN
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    {N d n p q : ℕ} (hd : 1 ≤ d) (hmN : 2 * d + 1 ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < 2 * d + 1 → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    (∫ x in boxSetND b3 L, (a (2 * d + 1) x - b (2 * d + 1) x) *
      Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      neuCos1D L p (x 1) * neuCos1D L q (x 2)) = 0 := by
  set m : ℕ := 2 * d + 1
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hm_mem : m ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hm2, hmN⟩
  set F : R3 → ℝ := fun x => (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2))
  have hF_c : Continuous F := ((ha_c m hm_mem).sub (hb_c m hm_mem)).mul
    (Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))
  suffices hcos_zero : (∫ x in boxSetND b3 L, F x *
      Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)) = 0 by
    have hrel : (∫ x in boxSetND b3 L, (a m x - b m x) * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          neuCos1D L p (x 1) * neuCos1D L q (x 2)) =
        (Real.sqrt (neuWeight p / L) * Real.sqrt (neuWeight q / L)) *
        (∫ x in boxSetND b3 L, F x *
          Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)) := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [F]; unfold neuCos1D; ring
    rw [hrel, hcos_zero, mul_zero]
  by_contra hne
  set I_tgt : ℝ := ∫ x in boxSetND b3 L, F x *
    Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) *
    Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L)
  have hI_pos : 0 < |I_tgt| := abs_pos.mpr hne
  set ε : ℝ := |I_tgt| / (8 * (4 : ℝ) ^ m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨R_rl, hRL⟩ := exists_bound_2d_cos_small hL hF_c hε_pos
  obtain ⟨N_idx, K, hN_ge_Rrl, hN1, hK1, hKN, h3N, hI_exp_le⟩ :=
    zero_evan_exp_integral_small hL hk hMa hε_pos (m := m) (n := n) (P := p) (Q := q)
      (R_min := R_rl) hm2 hmN ha_c hb_c ha_b hb_b hagree hDtN
  set p₁ : ℕ := (m + 1) / 2
  set p₂ : ℕ := m / 2
  set As : ℕ := p₁ * N_idx + p₂ * K + p
  set Bs : ℕ := p₂ * N_idx + p₁ * K + q
  set g₁ : Fin m → ℕ := fun i => if i.1 < p₁ then N_idx else K
  set g₂ : Fin m → ℕ := fun i => if i.1 < p₁ then K else N_idx
  have ⟨hsum_g1, hsum_g2⟩ := sum_split_fin_even_odd (m := m) hK1 hN1
  set freq₁ : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then g₁ ⟨i.1, h⟩ else As
  set freq₂ : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then g₂ ⟨i.1, h⟩ else Bs
  have hgap1 := evan_transverse_sign_gap g₁ (fun i => by dsimp only [g₁]; split_ifs <;> omega)
    h3N hN1 (P := p)
  have hgap2 := evan_transverse_sign_gap g₂ (fun i => by dsimp only [g₂]; split_ifs <;> omega)
    h3N hN1 (P := q)
  set σ_res : Fin (m + 1) → Bool := fun i => decide (i.1 < m)
  set σ_neg : Fin (m + 1) → Bool := fun i => decide (¬ (i.1 < m))
  rcases hgap1 with ⟨hres_sum1, hneg_sum1, hres_prod1, hneg_prod1, hres_ne_neg, hspur1⟩
  rcases hgap2 with ⟨hres_sum2, hneg_sum2, _, _, _, hspur2⟩
  let Ω₁ : (Fin (m + 1) → Bool) → ℤ := fun σ =>
    ∑ i : Fin (m + 1), (if σ i then (1 : ℤ) else -1) * (freq₁ i : ℤ)
  let Ω₂ : (Fin (m + 1) → Bool) → ℤ := fun σ =>
    ∑ i : Fin (m + 1), (if σ i then (1 : ℤ) else -1) * (freq₂ i : ℤ)
  have hΩ1_cast : ∀ σ, ((Ω₁ σ : ℤ) : ℝ) =
      ∑ i : Fin (m + 1), boolSign (σ i) *
        (if h : i.1 < m then (g₁ ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin m, g₁ j) + p : ℕ) : ℝ)) :=
    fun σ => by
      dsimp only [Ω₁]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : (if σ i = true then (1 : ℝ) else -1) = boolSign (σ i) := by
        cases σ i <;> simp [boolSign]
      rw [hb]; dsimp only [freq₁]
      by_cases hlt : i.1 < m
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]; congr 2; dsimp only [As, p₁, p₂, g₁]
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum_g1]
  have hΩ2_cast : ∀ σ, ((Ω₂ σ : ℤ) : ℝ) =
      ∑ i : Fin (m + 1), boolSign (σ i) *
        (if h : i.1 < m then (g₂ ⟨i.1, h⟩ : ℝ) else (((∑ j : Fin m, g₂ j) + q : ℕ) : ℝ)) :=
    fun σ => by
      dsimp only [Ω₂]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb : (if σ i = true then (1 : ℝ) else -1) = boolSign (σ i) := by
        cases σ i <;> simp [boolSign]
      rw [hb]; dsimp only [freq₂]
      by_cases hlt : i.1 < m
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]; congr 2; dsimp only [Bs, p₁, p₂, g₂]
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum_g2]
  let Tpair : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → R3 → ℝ := fun ⟨σ₁, σ₂⟩ x =>
    (∏ i : Fin (m + 1), boolSign (σ₁ i)) * (∏ i : Fin (m + 1), boolSign (σ₂ i)) *
    (F x * Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
      Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L))
  have hH_prod : ∀ x : R3, F x *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L))) =
      (1 / (4 : ℝ) ^ (m + 1)) * ∑ p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool), Tpair p x := by
    intro x
    have h1 := prod_sin_even_eq (d + 1) (fun i : Fin (2 * (d + 1)) =>
      Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L)
    have h2 := prod_sin_even_eq (d + 1) (fun i : Fin (2 * (d + 1)) =>
      Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L)
    have hH1_eq : Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L) =
        ∏ i : Fin (2 * (d + 1)), Real.sin (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L) := by
      have hlast : freq₁ (Fin.last m) = As := by dsimp only [freq₁, m]; simp
      have hcast : ∀ i : Fin m, freq₁ (Fin.castSucc i) = g₁ i := fun i => by
        dsimp only [freq₁]; simp [i.2]
      symm
      change ∏ i : Fin (m + 1), Real.sin (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L) = _
      rw [Fin.prod_univ_castSucc, hlast,
        Finset.prod_congr rfl fun i _ => by rw [hcast i], mul_comm]
    have hH2_eq : Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
        ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L) =
        ∏ i : Fin (2 * (d + 1)), Real.sin (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L) := by
      have hlast : freq₂ (Fin.last m) = Bs := by dsimp only [freq₂, m]; simp
      have hcast : ∀ i : Fin m, freq₂ (Fin.castSucc i) = g₂ i := fun i => by
        dsimp only [freq₂]; simp [i.2]
      symm
      change ∏ i : Fin (m + 1), Real.sin (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L) = _
      rw [Fin.prod_univ_castSucc, hlast,
        Finset.prod_congr rfl fun i _ => by rw [hcast i], mul_comm]
    have hsum1 : ∀ σ : Fin (2 * (d + 1)) → Bool,
        (∑ i : Fin (2 * (d + 1)), boolSign (σ i) * (Real.pi * (freq₁ i : ℝ) * (x 1 + L / 2) / L)) =
        Real.pi * (Ω₁ σ : ℝ) * (x 1 + L / 2) / L := fun σ => by
      have hΩ : (Ω₁ σ : ℝ) = ∑ i : Fin (2 * (d + 1)), boolSign (σ i) * (freq₁ i : ℝ) := by
        dsimp only [Ω₁]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
      rw [hΩ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : ∀ σ : Fin (2 * (d + 1)) → Bool,
        (∑ i : Fin (2 * (d + 1)), boolSign (σ i) * (Real.pi * (freq₂ i : ℝ) * (x 2 + L / 2) / L)) =
        Real.pi * (Ω₂ σ : ℝ) * (x 2 + L / 2) / L := fun σ => by
      have hΩ : (Ω₂ σ : ℝ) = ∑ i : Fin (2 * (d + 1)), boolSign (σ i) * (freq₂ i : ℝ) := by
        dsimp only [Ω₂]; push_cast
        exact Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [boolSign]
      rw [hΩ, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hsum1] at h1; simp_rw [hsum2] at h2
    rw [hH1_eq, hH2_eq, h1, h2]
    have hcoef : ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + 1))) *
        ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + 1))) = 1 / (4 : ℝ) ^ (m + 1) := by
      have hsq : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1) = 1 := by rw [← mul_pow]; norm_num
      have h4 : (2 : ℝ) ^ (2 * (d + 1)) * (2 : ℝ) ^ (2 * (d + 1)) = (4 : ℝ) ^ (m + 1) := by
        have hm_eq : 2 * (d + 1) = m + 1 := by dsimp only [m]; omega
        rw [hm_eq, ← mul_pow]; norm_num
      calc _ = ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1)) /
            ((2 : ℝ) ^ (2 * (d + 1)) * (2 : ℝ) ^ (2 * (d + 1))) := by ring
        _ = 1 / (4 : ℝ) ^ (m + 1) := by rw [hsq, h4]
    rw [Fintype.sum_prod_type]
    have hprod_sum : (∑ σ₁, (∏ i, boolSign (σ₁ i)) *
          Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
        (∑ σ₂, (∏ i, boolSign (σ₂ i)) *
          Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) =
        ∑ σ₁, ∑ σ₂, (∏ i, boolSign (σ₁ i)) * (∏ i, boolSign (σ₂ i)) *
          (Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ₂ _ => by ring
    calc F x * (((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + 1)) *
            ∑ σ₁ : Fin (m + 1) → Bool, (∏ i, boolSign (σ₁ i)) *
              Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
          ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + 1)) *
            ∑ σ₂ : Fin (m + 1) → Bool, (∏ i, boolSign (σ₂ i)) *
              Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)))
        = (((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + 1))) *
            ((-1 : ℝ) ^ (d + 1) / (2 : ℝ) ^ (2 * (d + 1)))) *
          (F x * ((∑ σ₁ : Fin (m + 1) → Bool, (∏ i, boolSign (σ₁ i)) *
            Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L)) *
          (∑ σ₂ : Fin (m + 1) → Bool, (∏ i, boolSign (σ₂ i)) *
            Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)))) := by ring
      _ = (1 / (4 : ℝ) ^ (m + 1)) * (F x * ∑ σ₁, ∑ σ₂, (∏ i, boolSign (σ₁ i)) *
            (∏ i, boolSign (σ₂ i)) * (Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
            Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L))) := by rw [hcoef, hprod_sum]
      _ = (1 / (4 : ℝ) ^ (m + 1)) * ∑ σ₁, ∑ σ₂, Tpair (σ₁, σ₂) x := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ₂ _ => by dsimp only [Tpair]; ring
  have hiT : ∀ p ∈ (Finset.univ : Finset ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool))),
      IntegrableOn (Tpair p) (boxSetND b3 L) volume := fun ⟨σ₁, σ₂⟩ _ =>
    integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const.mul ((hF_c.mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.add
          continuous_const)).div_const L))).mul (Real.continuous_cos.comp
        ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const)).div_const L))))
  let Rset : Finset ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :=
    {(σ_res, σ_res), (σ_res, σ_neg), (σ_neg, σ_res), (σ_neg, σ_neg)}
  have hR_val : ∀ r ∈ Rset, (∫ x in boxSetND b3 L, Tpair r x) = I_tgt := fun r hr => by
    have hΩr1 : (Ω₁ σ_res : ℝ) = -(p : ℝ) := by rw [hΩ1_cast]; exact hres_sum1
    have hΩn1 : (Ω₁ σ_neg : ℝ) = (p : ℝ) := by rw [hΩ1_cast]; exact hneg_sum1
    have hΩr2 : (Ω₂ σ_res : ℝ) = -(q : ℝ) := by rw [hΩ2_cast]; exact hres_sum2
    have hΩn2 : (Ω₂ σ_neg : ℝ) = (q : ℝ) := by rw [hΩ2_cast]; exact hneg_sum2
    have hpr_neg : (∏ i : Fin (m + 1), boolSign (σ_neg i)) = -1 := by
      rw [hneg_prod1]; dsimp only [m]; rw [pow_succ, pow_mul]; norm_num
    simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, hΩr1, hΩr2]
      have hc1 : Real.cos (Real.pi * -(p : ℝ) * (x 1 + L / 2) / L) =
          Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) := by
        rw [show Real.pi * -(p : ℝ) * (x 1 + L / 2) / L =
          -(Real.pi * (p : ℝ) * (x 1 + L / 2) / L) by ring, Real.cos_neg]
      have hc2 : Real.cos (Real.pi * -(q : ℝ) * (x 2 + L / 2) / L) =
          Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show Real.pi * -(q : ℝ) * (x 2 + L / 2) / L =
          -(Real.pi * (q : ℝ) * (x 2 + L / 2) / L) by ring, Real.cos_neg]
      rw [hc1, hc2]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hres_prod1, hpr_neg, hΩr1, hΩn2]
      have hc1 : Real.cos (Real.pi * -(p : ℝ) * (x 1 + L / 2) / L) =
          Real.cos (Real.pi * (p : ℝ) * (x 1 + L / 2) / L) := by
        rw [show Real.pi * -(p : ℝ) * (x 1 + L / 2) / L =
          -(Real.pi * (p : ℝ) * (x 1 + L / 2) / L) by ring, Real.cos_neg]
      rw [hc1]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hpr_neg, hres_prod1, hΩn1, hΩr2]
      have hc2 : Real.cos (Real.pi * -(q : ℝ) * (x 2 + L / 2) / L) =
          Real.cos (Real.pi * (q : ℝ) * (x 2 + L / 2) / L) := by
        rw [show Real.pi * -(q : ℝ) * (x 2 + L / 2) / L =
          -(Real.pi * (q : ℝ) * (x 2 + L / 2) / L) by ring, Real.cos_neg]
      rw [hc2]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [Tpair]; rw [hpr_neg, hΩn1, hΩn2]; ring
  have hR_card : Rset.card = 4 := by
    dsimp only [Rset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [hres_ne_neg, hres_ne_neg.symm]
  have hnonR_bd : ∀ r ∈ Finset.univ \ Rset, |∫ x in boxSetND b3 L, Tpair r x| ≤ ε := by
    intro ⟨σ₁, σ₂⟩ hr
    have hnot : (σ₁, σ₂) ∉ Rset := (Finset.mem_sdiff.mp hr).2
    have hprod1_abs : |∏ i : Fin (m + 1), boolSign (σ₁ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    have hprod2_abs : |∏ i : Fin (m + 1), boolSign (σ₂ i)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_boolSign _
    have hstrip : |∫ x in boxSetND b3 L, Tpair (σ₁, σ₂) x| =
        |∫ x in boxSetND b3 L, F x *
          Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)| := by
      dsimp only [Tpair]
      rw [integral_const_mul, abs_mul, abs_mul, hprod1_abs, hprod2_abs, one_mul, one_mul]
    rw [hstrip]
    have hmax : R_rl ≤ max (Ω₁ σ₁).natAbs (Ω₂ σ₂).natAbs := by
      have hbad : (σ₁ ≠ σ_res ∧ σ₁ ≠ σ_neg) ∨ (σ₂ ≠ σ_res ∧ σ₂ ≠ σ_neg) := by
        by_cases h1r : σ₁ = σ_res
        · by_cases h2r : σ₂ = σ_res
          · exfalso; apply hnot; subst h1r; subst h2r; simp [Rset]
          · by_cases h2n : σ₂ = σ_neg
            · exfalso; apply hnot; subst h1r; subst h2n; simp [Rset]
            · exact Or.inr ⟨h2r, h2n⟩
        · by_cases h1n : σ₁ = σ_neg
          · by_cases h2r : σ₂ = σ_res
            · exfalso; apply hnot; subst h1n; subst h2r; simp [Rset]
            · by_cases h2n : σ₂ = σ_neg
              · exfalso; apply hnot; subst h1n; subst h2n; simp [Rset]
              · exact Or.inr ⟨h2r, h2n⟩
          · exact Or.inl ⟨h1r, h1n⟩
      rcases hbad with ⟨h1r, h1n⟩ | ⟨h2r, h2n⟩
      · have hg := hspur1 σ₁ h1r h1n
        rw [← hΩ1_cast σ₁] at hg
        have hna : N_idx ≤ (Ω₁ σ₁).natAbs := by
          have : (N_idx : ℝ) ≤ ((Ω₁ σ₁).natAbs : ℝ) := by
            have hcast : ((Ω₁ σ₁).natAbs : ℝ) = |(Ω₁ σ₁ : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rwa [hcast]
          exact_mod_cast this
        exact (hN_ge_Rrl.trans hna).trans (le_max_left _ _)
      · have hg := hspur2 σ₂ h2r h2n
        rw [← hΩ2_cast σ₂] at hg
        have hnb : N_idx ≤ (Ω₂ σ₂).natAbs := by
          have : (N_idx : ℝ) ≤ ((Ω₂ σ₂).natAbs : ℝ) := by
            have hcast : ((Ω₂ σ₂).natAbs : ℝ) = |(Ω₂ σ₂ : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rwa [hcast]
          exact_mod_cast this
        exact (hN_ge_Rrl.trans hnb).trans (le_max_right _ _)
    have hcos_abs : ∀ z : ℤ, ∀ θ : ℝ,
        Real.cos (Real.pi * (z : ℝ) * θ / L) = Real.cos (Real.pi * (z.natAbs : ℝ) * θ / L) :=
      fun z θ => by
        rcases Int.natAbs_eq z with hpos | hneg
        · have hzr : (z : ℝ) = (z.natAbs : ℝ) :=
            (congrArg (Int.cast : ℤ → ℝ) hpos).trans (Int.cast_natCast _)
          rw [hzr]
        · have hzr : (z : ℝ) = -(z.natAbs : ℝ) :=
            (congrArg (Int.cast : ℤ → ℝ) hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
          rw [hzr, show Real.pi * -(z.natAbs : ℝ) * θ / L =
            -(Real.pi * (z.natAbs : ℝ) * θ / L) by ring, Real.cos_neg]
    have hrew : (∫ x in boxSetND b3 L, F x *
        Real.cos (Real.pi * (Ω₁ σ₁ : ℝ) * (x 1 + L / 2) / L) *
        Real.cos (Real.pi * (Ω₂ σ₂ : ℝ) * (x 2 + L / 2) / L)) =
        ∫ x in boxSetND b3 L, F x *
          Real.cos (Real.pi * ((Ω₁ σ₁).natAbs : ℝ) * (x 1 + L / 2) / L) *
          Real.cos (Real.pi * ((Ω₂ σ₂).natAbs : ℝ) * (x 2 + L / 2) / L) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        dsimp only; rw [hcos_abs (Ω₁ σ₁), hcos_abs (Ω₂ σ₂)])
    rw [hrew]
    exact hRL (Ω₁ σ₁).natAbs (Ω₂ σ₂).natAbs hmax
  have hsum_eq : (∫ x in boxSetND b3 L, F x *
      ((Real.sin (Real.pi * (As : ℝ) * (x 1 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₁ i : ℝ) * (x 1 + L / 2) / L)) *
        (Real.sin (Real.pi * (Bs : ℝ) * (x 2 + L / 2) / L) *
          ∏ i : Fin m, Real.sin (Real.pi * (g₂ i : ℝ) * (x 2 + L / 2) / L)))) =
      (1 / (4 : ℝ) ^ (m + 1)) * (4 * I_tgt +
        ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hH_prod), integral_const_mul,
      sl_integral_finset_sum Finset.univ (f := Tpair) hiT]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ Rset), add_comm]
    congr 1
    rw [Finset.sum_congr rfl hR_val, Finset.sum_const, hR_card, nsmul_eq_mul]; norm_num
  have hcard_sdiff : ((Finset.univ \ Rset).card : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
    have hle : (Finset.univ \ Rset).card ≤
        Fintype.card ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) := Finset.card_le_univ _
    have hcard_eq : Fintype.card ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) =
        4 ^ (m + 1) := by
      simp [Fintype.card_prod, Fintype.card_bool, ← mul_pow]
    rw [hcard_eq] at hle; exact_mod_cast hle
  have hrem_bd : |∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| ≤
      (4 : ℝ) ^ (m + 1) * ε := by
    calc _ ≤ ∑ r ∈ Finset.univ \ Rset, |∫ x in boxSetND b3 L, Tpair r x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.univ \ Rset, ε := Finset.sum_le_sum hnonR_bd
      _ = ((Finset.univ \ Rset).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ (m + 1) * ε := mul_le_mul_of_nonneg_right hcard_sdiff hε_pos.le
  dsimp only [F] at hsum_eq
  dsimp only at hI_exp_le
  rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 : ℝ) ^ (m + 1))] at hI_exp_le
  have h4I_le : 4 * |I_tgt| ≤ 2 * (4 : ℝ) ^ (m + 1) * ε := by
    have h1 : |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| ≤
        (4 : ℝ) ^ (m + 1) * ε := by
      have := mul_le_mul_of_nonneg_left hI_exp_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1))
      have hcancel : (4 : ℝ) ^ (m + 1) * (1 / (4 : ℝ) ^ (m + 1)) = 1 := by
        field_simp [show (4 : ℝ) ^ (m + 1) ≠ 0 by positivity]
      linarith [show (4 : ℝ) ^ (m + 1) * (1 / (4 : ℝ) ^ (m + 1) *
        |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x|) =
        |4 * I_tgt + ∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x| by
          rw [← mul_assoc, hcancel, one_mul]]
    have htri := abs_sub_abs_le_abs_add (4 * I_tgt)
      (∑ r ∈ Finset.univ \ Rset, ∫ x in boxSetND b3 L, Tpair r x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
    linarith
  have hval : 2 * (4 : ℝ) ^ (m + 1) * ε = |I_tgt| := by
    dsimp only [ε]; rw [pow_succ]; field_simp [show (4 : ℝ) ^ m ≠ 0 by positivity]; ring
  linarith

/-- **HEADLINE THEOREM 4 (Zero-`C¹` Simultaneous Disjoint-Face Uniqueness at Any Single `k > 0`):**
If two arbitrary **merely continuous** (`Continuous`, ZERO `C¹` regularity!) polynomial Helmholtz
nonlinearities `∑_{j=2}^N a_j u^j` and `∑_{j=2}^N b_j u^j` on `Q_L` have identical weak `H¹`
Helmholtz DtN maps restricted to **disjoint opposite faces `F_+ × F_-`** at ANY single spectral-gap
wavenumber `k > 0`, then `a_j = b_j` on `closedBox3 L` simultaneously for EVERY `j ∈ {2, …, N}`! -/
theorem disjointFace_nonlinear_helmholtz_simultaneous_uniqueness_3D
    {L M_a k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (hMa : 0 ≤ M_a)
    (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace L g → VanishesOffBotFace L h →
      ∀ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius L M_a N k),
      weakHelmPolyDtN hL hk hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
        weakHelmPolyDtN hL hk hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ m ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a m x = b m x := by
  intro m hm_mem
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm_mem).2
    have hagree : ∀ j : ℕ, 2 ≤ j → j < m → ∀ x ∈ closedBox3 L, a j x = b j x := fun j hj2 hjm =>
      ih j hjm (Finset.mem_Icc.mpr ⟨hj2, by omega⟩)
    set W : R3 → ℝ := fun x => a m x - b m x
    have hW_c : Continuous W := (ha_c m hm_mem).sub (hb_c m hm_mem)
    have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ 2 * M_a := fun x hx =>
      (abs_sub _ _).trans (by linarith [ha_b m hm_mem x hx, hb_b m hm_mem x hx])
    have hsq_zero : (∫ x in boxSetND b3 L, W x ^ 2) = 0 := by
      rcases Nat.even_or_odd m with ⟨d, hd_eq⟩ | ⟨d, hd_eq⟩
      · have hm_eq : m = 2 * d := by omega
        have hd : 1 ≤ d := by omega
        have hcoeff_zero : ∀ idx : Fin 3 → ℕ, dirSineCoeff L W idx = 0 := fun idx => by
          set m₀ := idx 0; set p := idx 1; set q := idx 2
          have hidx : idx = ![m₀, p, q] := by ext j; fin_cases j <;> rfl
          rw [hidx]
          have hmom0 : ∀ n : ℕ, (∫ x in boxSetND b3 L, W x *
              Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
              dirSine1D L p (x 1) * dirSine1D L q (x 2)) = 0 := fun n => by
            dsimp only [W]; rw [hm_eq]
            exact zero_laplace_moment_even_of_equal_df_DtN hL hk hMa hd (by omega)
              ha_c hb_c ha_b hb_b (by simpa [hm_eq] using hagree) hDtN
          by_contra hne
          set C_b : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
            Real.sqrt (2 / L) *
            ((Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2)
          have hCb_nn : 0 ≤ C_b := by
            have : 0 ≤ Real.exp L - 1 := by linarith [Real.one_lt_exp_iff.mpr hL]
            dsimp only [C_b]; positivity
          set K : ℕ := Nat.ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|) + 2
          have hK2 : 2 ≤ K := by omega
          have hbd := abs_dirSineCoeff_le_of_laplace_moments hL (by positivity : 0 ≤ 2 * M_a)
            le_rfl hW_c hW_b m₀ p q K hK2 (fun n _ => by rw [hmom0 n, abs_zero]; simp)
          simp only [zero_mul, add_zero] at hbd
          have hK_gt : C_b / |dirSineCoeff L W ![m₀, p, q]| < 8 * (K : ℝ) := by
            have hc := Nat.le_ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|)
            have hK_ge : (Nat.ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|) : ℝ) + 2 ≤ (K : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil (C_b / |dirSineCoeff L W ![m₀, p, q]|) + 2 ≤ K)
            have hnn : 0 ≤ C_b / |dirSineCoeff L W ![m₀, p, q]| := div_nonneg hCb_nn (abs_nonneg _)
            linarith
          have hlt : C_b / (8 * (K : ℝ)) < |dirSineCoeff L W ![m₀, p, q]| := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (K : ℝ))]
            have := (div_lt_iff₀ (abs_pos.mpr hne)).mp hK_gt
            linarith
          exact not_lt_of_ge hbd hlt
        have hpars := dirSine3D_bessel hL hW_c
        have hzero : (fun n : Fin 3 → ℕ => dirSineCoeff L W n ^ 2) = fun _ => 0 :=
          funext fun n => by rw [hcoeff_zero n]; ring
        rw [hzero] at hpars
        exact hpars.unique hasSum_zero
      · have hd : 1 ≤ d := by omega
        have hcoeff_zero : ∀ idx : Fin 3 → ℕ, neuCosCoeff L W idx = 0 := fun idx => by
          set m₀ := idx 0; set p := idx 1; set q := idx 2
          have hidx : idx = ![m₀, p, q] := by ext j; fin_cases j <;> rfl
          rw [hidx]
          have hmom0 : ∀ n : ℕ, (∫ x in boxSetND b3 L, W x *
              Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
              neuCos1D L p (x 1) * neuCos1D L q (x 2)) = 0 := fun n => by
            dsimp only [W]; rw [hd_eq]
            exact zero_laplace_moment_odd_of_equal_df_DtN hL hk hMa hd (by omega)
              ha_c hb_c ha_b hb_b (by simpa [hd_eq] using hagree) hDtN
          by_contra hne
          set C_b : ℝ := 2 * L ^ 2 * (2 * M_a) * Real.exp L * (Real.exp L - 1) ^ 2 *
            Real.sqrt (2 / L) *
            ((Real.pi * (m₀ : ℝ) / L) ^ 2 + 3 * (Real.pi * (m₀ : ℝ) / L) + 2)
          have hCb_nn : 0 ≤ C_b := by
            have : 0 ≤ Real.exp L - 1 := by linarith [Real.one_lt_exp_iff.mpr hL]
            dsimp only [C_b]; positivity
          set K : ℕ := Nat.ceil (C_b / |neuCosCoeff L W ![m₀, p, q]|) + 2
          have hK2 : 2 ≤ K := by omega
          have hbd := abs_neuCosCoeff_le_of_laplace_moments hL (by positivity : 0 ≤ 2 * M_a)
            le_rfl hW_c hW_b m₀ p q K hK2 (fun n _ => by rw [hmom0 n, abs_zero]; simp)
          simp only [zero_mul, add_zero] at hbd
          have hK_gt : C_b / |neuCosCoeff L W ![m₀, p, q]| < 8 * (K : ℝ) := by
            have hc := Nat.le_ceil (C_b / |neuCosCoeff L W ![m₀, p, q]|)
            have hK_ge : (Nat.ceil (C_b / |neuCosCoeff L W ![m₀, p, q]|) : ℝ) + 2 ≤ (K : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil (C_b / |neuCosCoeff L W ![m₀, p, q]|) + 2 ≤ K)
            have hnn : 0 ≤ C_b / |neuCosCoeff L W ![m₀, p, q]| := div_nonneg hCb_nn (abs_nonneg _)
            linarith
          have hlt : C_b / (8 * (K : ℝ)) < |neuCosCoeff L W ![m₀, p, q]| := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (K : ℝ))]
            have := (div_lt_iff₀ (abs_pos.mpr hne)).mp hK_gt
            linarith
          exact not_lt_of_ge hbd hlt
        have hpars : HasSum (fun n : Fin 3 → ℕ => neuCosCoeff L W n ^ 2)
            (∫ x in boxSetND b3 L, W x ^ 2) := by
          simpa [sq] using neuCos3D_parseval hL hW_c hW_c
        have hzero : (fun n : Fin 3 → ℕ => neuCosCoeff L W n ^ 2) = fun _ => 0 :=
          funext fun n => by rw [hcoeff_zero n]; ring
        rw [hzero] at hpars
        exact hpars.unique hasSum_zero
    intro x hx
    have h0 := eq_zero_on_closedBox3_of_boxIntegral_sq_eq_zero hL hW_c hsq_zero x hx
    dsimp only [W] at h0; linarith

/-- **HEADLINE THEOREM 5 (Concrete Non-Vacuous 3D Disjoint-Face Cubic Kerr Witness, ALL `k_M`):**
For EVERY `M : ℕ`, at the unbounded spectral-gap wavenumber `k_M = halfIntWavenumber 1 M ≥ π √M` on
`Q_1`, comparing the cubic Kerr medium `a_3 = slBump3D` against `b_3 = 0`:
1. `π √M ≤ k_M`, `a 3 0 = 1`, `b 3 0 = 0`;
2. There exists a nonzero `C²` top-face-supported boundary datum `g` (`VanishesOffTopFace 1 g`)
   admitting a realizable weak `H¹(Q_1) ∩ C(closedBox3 1)` Kerr solution with full weak-`H¹`
   uniqueness;
3. The two nonlinearities produce **DISTINCT** weak `H¹` Helmholtz DtN maps restricted to the
   **disjoint opposite faces `F_+ × F_-`** at EVERY `k_M`! -/
theorem concrete_disjointFace_nonlinear_helmholtz_kerr_witness_3D (M : ℕ) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let hMa : (0 : ℝ) ≤ 1 := by norm_num
    let a : ℕ → R3 → ℝ := fun j => if j = 3 then slBump3D else fun _ => 0
    let b : ℕ → R3 → ℝ := fun _ _ => 0
    let ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
      dsimp only [a]; split_ifs
      · exact slBump3D_contDiff.continuous
      · exact continuous_const
    let hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun _ _ => continuous_const
    let hsl_b : ∀ x ∈ closedBox3 1, |slBump3D x| ≤ 1 := fun x _ => by
      unfold slBump3D
      have h0 : 0 ≤ slBump1D (x 0) := slBump1D.nonneg
      have h1 : 0 ≤ slBump1D (x 1) := slBump1D.nonneg
      have h2 : 0 ≤ slBump1D (x 2) := slBump1D.nonneg
      have l0 : slBump1D (x 0) ≤ 1 := slBump1D.le_one
      have l1 : slBump1D (x 1) ≤ 1 := slBump1D.le_one
      have l2 : slBump1D (x 2) ≤ 1 := slBump1D.le_one
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2
        (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
    let ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |a j x| ≤ 1 := fun j _ x hx => by
      dsimp only [a]; split_ifs
      · exact hsl_b x hx
      · simp
    let hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 1, |b j x| ≤ 1 := fun _ _ _ _ => by simp [b]
    (Real.pi * Real.sqrt (M : ℝ) ≤ k ∧ a 3 0 = 1 ∧ b 3 0 = 0) ∧
    (∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      VanishesOffTopFace 1 g ∧
      ∃ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius 1 1 3 k),
        weakHelmPolySolH1 hL hk hMa 3 ha_c ha_b hg hsm -
          embH1 1 hL g (hg.of_le (by norm_num)) ∈ H10Box3 1 hL ∧
        ∀ (w : H1Box3 1) (v : C(closedBox3 1, ℝ)),
          ‖v‖ ≤ 2 * helmPolyRadius 1 1 3 k →
          w - embH1 1 hL g (hg.of_le (by norm_num)) ∈ H10Box3 1 hL →
          h1ValLp 1 w =
            (memLp_two_μBox3_of_continuous 1 (continuous_extBox3 hL v)).toLp (extBox3 hL v) →
          (∀ φ : H10Box3 1 hL,
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪(memLp_two_μBox3_of_continuous 1
                (continuous_polyNonlin ha_c (continuous_extBox3 hL v))).toLp
                (polyNonlin 3 a (extBox3 hL v)), h1ValLp 1 φ.1⟫_ℝ = 0) →
          v = weakHelmPolySolC hL hk hMa 3 ha_c ha_b hg hsm ∧
          w = weakHelmPolySolH1 hL hk hMa 3 ha_c ha_b hg hsm) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOffTopFace 1 g ∧ VanishesOffBotFace 1 h ∧
      ∃ (hsm : ‖weakHelmLiftCB hL hk g hg‖ ≤ helmPolyRadius 1 1 3 k),
        weakHelmPolyDtN hL hk hMa 3 ha_c ha_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num))) ≠
          weakHelmPolyDtN hL hk hMa 3 hb_c hb_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk hMa a b ha_c hb_c hsl_b ha_b hb_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have hw0 : slBump3D 0 = 1 := by
    unfold slBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  have hk_ge : Real.pi * Real.sqrt (M : ℝ) ≤ k := by
    simpa [k] using halfIntWavenumber_ge_sqrt hL M
  refine ⟨⟨hk_ge, by simp [a, hw0], by simp [b]⟩, ?_, ?_⟩
  · -- Part 2: Realizable weak `H¹` Kerr solution for an explicit `F_+`-supported evanescent trace!
    set n_f : ℕ := 2 * M + 2
    set g₀ : R3 → ℝ := topFaceHelmEvan 1 k n_f n_f
    have hg0_cd : ContDiff ℝ 2 g₀ := contDiff_topFaceHelmEvan 1 k n_f n_f
    have hg0_top : VanishesOffTopFace 1 g₀ := topFaceHelmEvan_vanishesOffTopFace hL n_f n_f
    set M₀ : ℝ := ‖weakHelmLiftCB hL hk g₀ hg0_cd‖
    set R₀ : ℝ := helmPolyRadius 1 1 3 k
    have hR₀_pos : 0 < R₀ := helmPolyRadius_pos hMa hk.1.le 3
    set c : ℝ := R₀ / (M₀ + 1)
    have hc_pos : 0 < c :=
      div_pos hR₀_pos (by linarith [norm_nonneg (weakHelmLiftCB hL hk g₀ hg0_cd)])
    have hgc : ContDiff ℝ 2 (fun x : R3 => c * g₀ x) := contDiff_const.mul hg0_cd
    have hgc_top : VanishesOffTopFace 1 (fun x : R3 => c * g₀ x) := fun y hy => by
      dsimp only; rw [hg0_top y hy, mul_zero]
    have hsm : ‖weakHelmLiftCB hL hk (fun x : R3 => c * g₀ x) hgc‖ ≤ R₀ := by
      have hscale : weakHelmLiftCB hL hk (fun x : R3 => c * g₀ x) hgc =
          c • weakHelmLiftCB hL hk g₀ hg0_cd := by
        ext x
        simp only [weakHelmLiftCB, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, weakHelmLiftC]
        have hop : helmOpR k (fun y : R3 => c * g₀ y) = fun y => c * helmOpR k g₀ y := by
          ext y
          have hdir : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun z => c * g₀ z)) y =
              c * dirDerivR b3 j (dirDerivR b3 j g₀) y := fun j => by
            have hd1 : dirDerivR b3 j (fun z => c * g₀ z) = fun z => c * dirDerivR b3 j g₀ z := by
              ext z; unfold dirDerivR
              have hfd := (hg0_cd.differentiable (by norm_num) z).hasFDerivAt.const_mul c
              rw [hfd.fderiv]; simp
            rw [hd1]
            have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j g₀) := by
              unfold dirDerivR
              exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
                (hg0_cd.fderiv_right (by norm_num))
            have hfd2 := (hcd1.differentiable (by norm_num) y).hasFDerivAt.const_mul c
            change (fderiv ℝ (fun z => c * dirDerivR b3 j g₀ z) y) (b3 j) = _
            rw [hfd2.fderiv]; simp [dirDerivR]
          unfold helmOpR laplacianR
          simp_rw [hdir, ← Finset.mul_sum]; ring
        rw [hop, helmGreenC_smul]; ring
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c, M₀]
      have hM_nn : 0 ≤ ‖weakHelmLiftCB hL hk g₀ hg0_cd‖ := norm_nonneg _
      have hle : R₀ / (‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1) *
            ‖weakHelmLiftCB hL hk g₀ hg0_cd‖ ≤
          R₀ / (‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1) *
            (‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hR₀_pos.le (by linarith))
      rwa [div_mul_cancel₀ _
        (by linarith : ‖weakHelmLiftCB hL hk g₀ hg0_cd‖ + 1 ≠ 0)] at hle
    exact ⟨fun x => c * g₀ x, hgc, hgc_top, hsm,
      weakHelmPolySolH1_sub_mem hL hk hMa 3 ha_c ha_b hgc hsm,
      fun w v hv hw_tr hw_val hw_pde =>
        weakHelmPolySolH1_unique_of_weak_pde hL hk hMa 3 ha_c ha_b hgc hsm hv hw_tr hw_val hw_pde⟩
  · -- Part 3: Distinct disjoint-face (`F_+ × F_-`) nonlinear DtN maps via Headline Theorem 4!
    by_contra hall
    push Not at hall
    have huniq := disjointFace_nonlinear_helmholtz_simultaneous_uniqueness_3D hL hk hMa 3
      ha_c hb_c ha_b hb_b hall 3 (by decide)
    have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      boxSetND_subset_closedBox3 1 (fun j => by simp [b3]; norm_num)
    have h0_eq := huniq 0 h0_mem
    simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.DisjointFaceNonlinearHelmholtzIncreasingStability3D
