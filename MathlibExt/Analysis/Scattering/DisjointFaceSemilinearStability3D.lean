/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D

/-!
# Quantitative Double-Logarithmic Stability for Disjoint Single-Face (`F_+ × F_-`) 3D Polynomial
# Semilinear Calderón

**Track F (`DISJOINT-FACE-SEMILINEAR-CAL-3D`) Rung 2 — Explicit `O((log log(1/δ))^{-1/5})`
Weighted `H⁻¹(Q_L)` Stability for Disjoint Opposite Single-Face (`F_+ ∩ F_- = ∅`, `dist = L > 0`)
3D Polynomial Semilinear Elliptic Calderón `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0`**

Stacked on Track F Rung 1 (`DisjointFaceSemilinearCalderon3D`), this module upgrades disjoint
single-face simultaneous uniqueness to an **explicit quantitative double-logarithmic `H⁻¹(Q_L)`
stability estimate** (the sharp Heck–Wang / Caro–Sjöstrand–Uhlmann double-log regime for separated
source and receiver boundary patches) with **ZERO CGOs**, **ZERO Carleman estimates**, and
**ZERO Runge approximation**:

1. **Explicit `H¹(Q_L)` norm bound for `botFaceHarm L m₁ m₂`:**
   `‖embH1 (botFaceHarm L m₁ m₂)‖ ≤ √(L³) * (2 / L) * (1 + 2 λ(m₁, m₂)) * exp(λ(m₁, m₂) L)`.
2. **Quantitative 1D Dirichlet-sine IBP decay (`intervalIntegral_mul_dirSine1D_le`):**
   `|∫_{-L/2}^{L/2} f(t) dirSine1D L m t dt| ≤ √(2/L) (L / (π (m + 1))) (2 M_f + L M_f')` for all
   `C¹` `f` and all `m : ℕ` (controlling all 15 non-resonant tangential modes at rate `O(1 / N)`).
3. **Quantitative `x 0` resonance kernel `L¹` error (`integral_abs_rescaled_sinh_kernel_sub_exp_le`)
   & explicit symmetric-angle frequency error (`abs_sym_plus_freq_diff_sub_rate_le`):**
   Explicit `O(e^{R L} (1 + p + q + n)² / √N)` error bound for the Laplace moments on `[0, L]`.
4. **Explicit Bernstein Polynomial Quantitative Real Laplace Inversion on `[1, e^L]`:**
   Degree-`K` Bernstein polynomials `B_K(h)` achieve uniform error `≤ (e^L - 1)² ‖h''‖_∞ / (8 K)`
   with single-exponential polynomial majorant `‖B_K(h)‖_{e^L} ≤ ‖h‖_∞ ((3 e^L + 1)/(e^L - 1))^K`,
   yielding explicit decay on every 3D Dirichlet sine coefficient `dirSineCoeff L W m`!
5. **Headline Theorem 1 (`disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D`)** &
   **Headline Theorem 2 (`concrete_disjointFace_poly_semilinear_stability_witness_3D`)**.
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
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)

namespace MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D

private lemma dfs_boxSetND_subset_closedBox3 {L : ℝ} {x : R3} (hx : x ∈ boxSetND b3 L) :
    x ∈ closedBox3 L :=
  boxSetND_subset_closedBox3 L hx

private lemma dfs_integrable_finset_sum {ι : Type*} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hpt : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hk
    rw [hpt]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))


/-! ### Section 1: Explicit `H¹(Q_L)` Bound for `botFaceHarm` & 1D Dirichlet-Sine IBP -/

private lemma dfs_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

private lemma dfs_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨c, hc, rfl⟩
  have h1 := hc j trivial
  have h2 : (boxCoordEquiv b3 c) j = c j := by rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rwa [h2]

private lemma dfs_sinh_le_exp {u : ℝ} (_hu : 0 ≤ u) : Real.sinh u ≤ Real.exp u := by
  rw [Real.sinh_eq]
  have h1 : 0 < Real.exp (-u) := Real.exp_pos _
  have h2 : 0 < Real.exp u := Real.exp_pos _
  linarith

private lemma dfs_cosh_le_exp {u : ℝ} (hu : 0 ≤ u) : Real.cosh u ≤ Real.exp u := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Explicit `H¹(Q_L)` norm bound for `botFaceHarm L m₁ m₂`:
`‖embH1 (botFaceHarm L m₁ m₂)‖ ≤ √(L³) * (2 / L) * (1 + 2 λ(m₁, m₂)) * exp(λ(m₁, m₂) L)`. -/
lemma norm_embH1_botFaceHarm_le {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) :
    ‖embH1 L hL (botFaceHarm L m₁ m₂)
        ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num))‖ ≤
      Real.sqrt (L ^ 3) * (2 / L) * (1 + 2 * faceHarmFreq L m₁ m₂) *
        Real.exp (faceHarmFreq L m₁ m₂ * L) := by
  set lam : ℝ := faceHarmFreq L m₁ m₂
  set E : ℝ := (2 / L) * Real.exp (lam * L)
  set f : R3 → ℝ := botFaceHarm L m₁ m₂
  have hf1 : ContDiff ℝ 1 f := (contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num)
  have hlam_pos : 0 < lam := faceHarmFreq_pos hL m₁ m₂
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  have hpt_sq : ∀ x ∈ boxSetND b3 L,
      f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2 ≤ ((1 + 2 * lam) * E) ^ 2 := fun x hx => by
    have hcl := boxSetND_subset_closedBox3 L hx
    have h0 := dfs_mem_closedBox3_coord hcl 0
    have harg_nn : 0 ≤ lam * (L / 2 - x 0) := mul_nonneg hlam_pos.le (by linarith [h0.2])
    have harg_le : lam * (L / 2 - x 0) ≤ lam * L :=
      mul_le_mul_of_nonneg_left (by linarith [h0.1]) hlam_pos.le
    have hsh : |Real.sinh (lam * (L / 2 - x 0))| ≤ Real.exp (lam * L) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn)]
      exact (dfs_sinh_le_exp harg_nn).trans (Real.exp_le_exp.mpr harg_le)
    have hch : |Real.cosh (lam * (L / 2 - x 0))| ≤ Real.exp (lam * L) := by
      rw [abs_of_pos (Real.cosh_pos _)]
      exact (dfs_cosh_le_exp harg_nn).trans (Real.exp_le_exp.mpr harg_le)
    have hs_b : ∀ (n : ℕ) (t : ℝ), |dirSine1D L n t| ≤ Real.sqrt (2 / L) := fun n t => by
      unfold dirSine1D
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _)
    have hds_b : ∀ (n : ℕ) (t : ℝ),
        |deriv (dirSine1D L n) t| ≤ Real.sqrt (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) := by
      intro n t
      rw [(dirSine1D_hasDerivAt_first L n t).deriv, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
    have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    have hfx : |f x| ≤ E := by
      dsimp only [f, E]; unfold botFaceHarm
      rw [abs_mul, abs_mul]
      calc |Real.sinh (lam * (L / 2 - x 0))| * |dirSine1D L m₁ (x 1)| * |dirSine1D L m₂ (x 2)|
          ≤ Real.exp (lam * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul hsh (hs_b _ _) (abs_nonneg _) (Real.exp_pos _).le)
              (hs_b _ _) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (lam * L) := by ring
        _ = (2 / L) * Real.exp (lam * L) := by rw [hsq2L]
    have hgrad_line : ∀ j : Fin 3, gradVec f x j = deriv (fun t : ℝ => f (x + t • b3 j)) 0 := by
      intro j
      have h1 : gradVec f x j = dirDerivR b3 j f x := by
        simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      rw [h1]
      have hline : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
      have hfd0 : HasFDerivAt f (fderiv ℝ f (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
        simpa using (hf1.differentiable (by norm_num) x).hasFDerivAt
      unfold dirDerivR
      simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
    have hg0 : |gradVec f x 0| ≤ lam * E := by
      rw [hgrad_line 0]
      have hline : (fun t : ℝ => f (x + t • b3 0)) =
          fun t => Real.sinh (lam * (L / 2 - (x 0 + t))) *
            (dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)) := by
        ext t; dsimp only [f]; unfold botFaceHarm
        simp [b3, EuclideanSpace.basisFun_apply]; ring
      rw [hline]
      have hadd : HasDerivAt (fun t : ℝ => lam * (L / 2 - (x 0 + t))) (-lam) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => L / 2 - (x 0 + t)) (-1) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_sub (L / 2)
          simpa using this
        simpa using h1.const_mul lam
      have hd : HasDerivAt (fun t : ℝ => Real.sinh (lam * (L / 2 - (x 0 + t))) *
            (dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)))
          ((-lam * Real.cosh (lam * (L / 2 - x 0))) *
            (dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2))) 0 := by
        have hsh_d := ((Real.hasDerivAt_sinh _).comp (0 : ℝ) hadd).mul_const
          (dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2))
        simpa [Function.comp_def] using hsh_d.congr_deriv (by simp only [add_zero]; ring)
      rw [hd.deriv, abs_mul, abs_mul, abs_neg, abs_of_pos hlam_pos, abs_mul]
      calc lam * |Real.cosh (lam * (L / 2 - x 0))| *
            (|dirSine1D L m₁ (x 1)| * |dirSine1D L m₂ (x 2)|)
          ≤ lam * Real.exp (lam * L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hch hlam_pos.le)
              (mul_le_mul (hs_b _ _) (hs_b _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
              (by positivity) (by positivity)
        _ = lam * E := by rw [hsq2L]; dsimp only [E]; ring
    have hg1 : |gradVec f x 1| ≤ (Real.pi * ((m₁ : ℝ) + 1) / L) * E := by
      rw [hgrad_line 1]
      have hline : (fun t : ℝ => f (x + t • b3 1)) =
          fun t => (Real.sinh (lam * (L / 2 - x 0)) * dirSine1D L m₂ (x 2)) *
            dirSine1D L m₁ (x 1 + t) := by
        ext t; dsimp only [f]; unfold botFaceHarm
        simp [b3, EuclideanSpace.basisFun_apply]; ring
      rw [hline]
      have hadd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
      have hd1 : HasDerivAt (fun t : ℝ => dirSine1D L m₁ (x 1 + t))
          (deriv (dirSine1D L m₁) (x 1)) 0 := by
        have h1 : HasDerivAt (dirSine1D L m₁) (deriv (dirSine1D L m₁) (x 1)) (x 1 + 0) := by
          simpa using ((dirSine1D_contDiff L m₁).differentiable (by simp) (x 1)).hasDerivAt
        exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
      rw [(hd1.const_mul _).deriv, abs_mul, abs_mul]
      calc |Real.sinh (lam * (L / 2 - x 0))| * |dirSine1D L m₂ (x 2)| *
            |deriv (dirSine1D L m₁) (x 1)|
          ≤ Real.exp (lam * L) * Real.sqrt (2 / L) *
              (Real.sqrt (2 / L) * (Real.pi * ((m₁ : ℝ) + 1) / L)) :=
            mul_le_mul (mul_le_mul hsh (hs_b _ _) (abs_nonneg _) (Real.exp_pos _).le)
              (hds_b _ _) (abs_nonneg _) (by positivity)
        _ = (Real.pi * ((m₁ : ℝ) + 1) / L) *
              ((Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (lam * L)) := by ring
        _ = (Real.pi * ((m₁ : ℝ) + 1) / L) * E := by rw [hsq2L]
    have hg2 : |gradVec f x 2| ≤ (Real.pi * ((m₂ : ℝ) + 1) / L) * E := by
      rw [hgrad_line 2]
      have hline : (fun t : ℝ => f (x + t • b3 2)) =
          fun t => (Real.sinh (lam * (L / 2 - x 0)) * dirSine1D L m₁ (x 1)) *
            dirSine1D L m₂ (x 2 + t) := by
        ext t; dsimp only [f, lam]; unfold botFaceHarm
        have hc0 : (x + t • b3 2) 0 = x 0 := by simp [b3, EuclideanSpace.basisFun_apply]
        have hc1 : (x + t • b3 2) 1 = x 1 := by simp [b3, EuclideanSpace.basisFun_apply]
        have hc2 : (x + t • b3 2) 2 = x 2 + t := by simp [b3, EuclideanSpace.basisFun_apply]
        rw [hc0, hc1, hc2]
      rw [hline]
      have hadd : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
      have hd2 : HasDerivAt (fun t : ℝ => dirSine1D L m₂ (x 2 + t))
          (deriv (dirSine1D L m₂) (x 2)) 0 := by
        have h1 : HasDerivAt (dirSine1D L m₂) (deriv (dirSine1D L m₂) (x 2)) (x 2 + 0) := by
          simpa using ((dirSine1D_contDiff L m₂).differentiable (by simp) (x 2)).hasDerivAt
        exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
      rw [(hd2.const_mul _).deriv, abs_mul, abs_mul]
      calc |Real.sinh (lam * (L / 2 - x 0))| * |dirSine1D L m₁ (x 1)| *
            |deriv (dirSine1D L m₂) (x 2)|
          ≤ Real.exp (lam * L) * Real.sqrt (2 / L) *
              (Real.sqrt (2 / L) * (Real.pi * ((m₂ : ℝ) + 1) / L)) :=
            mul_le_mul (mul_le_mul hsh (hs_b _ _) (abs_nonneg _) (Real.exp_pos _).le)
              (hds_b _ _) (abs_nonneg _) (by positivity)
        _ = (Real.pi * ((m₂ : ℝ) + 1) / L) *
              ((Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (lam * L)) := by ring
        _ = (Real.pi * ((m₂ : ℝ) + 1) / L) * E := by rw [hsq2L]
    have hfx2 : f x ^ 2 ≤ E ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hfx 2
    have hg02 : gradVec f x 0 ^ 2 ≤ lam ^ 2 * E ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hg0 2
    have hg12 : gradVec f x 1 ^ 2 ≤ (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 * E ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hg1 2
    have hg22 : gradVec f x 2 ^ 2 ≤ (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 * E ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hg2 2
    have hlam_sq : lam ^ 2 = (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 +
        (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 := faceHarmFreq_sq m₁ m₂
    rw [Fin.sum_univ_three]
    have hsum : f x ^ 2 + (gradVec f x 0 ^ 2 + gradVec f x 1 ^ 2 + gradVec f x 2 ^ 2) ≤
        (1 + 2 * lam ^ 2) * E ^ 2 := by
      have h12 : gradVec f x 1 ^ 2 + gradVec f x 2 ^ 2 ≤ lam ^ 2 * E ^ 2 := by
        rw [hlam_sq]; linarith
      linarith
    have hquad : (1 + 2 * lam ^ 2) * E ^ 2 ≤ ((1 + 2 * lam) * E) ^ 2 := by
      have hnn : 0 ≤ (4 * lam + 2 * lam ^ 2) * E ^ 2 := by positivity
      nlinarith
    exact hsum.trans hquad
  have hsq_le : ‖embH1 L hL f hf1‖ ^ 2 ≤ (Real.sqrt (L ^ 3) * (1 + 2 * lam) * E) ^ 2 := by
    rw [h1_norm_sq_embH1 L hL f hf1]
    have hc_l : Continuous (fun x => f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2) := by
      refine (hf1.continuous.pow 2).add ?_
      have hrew : (fun x => ∑ j : Fin 3, gradVec f x j ^ 2) =
          fun x => gradVec f x 0 ^ 2 + gradVec f x 1 ^ 2 + gradVec f x 2 ^ 2 :=
        funext fun x => by simp [Fin.sum_univ_three]
      rw [hrew]
      have hgc : ∀ j : Fin 3, Continuous (fun x => gradVec f x j) := fun j => by
        have hrewj : (fun x => gradVec f x j) = fun x => fderiv ℝ f x (b3 j) :=
          funext fun x => by simp [gradVec, b3, EuclideanSpace.basisFun_apply]
        rw [hrewj]
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hf1.continuous_fderiv (by norm_num))
      exact (((hgc 0).pow 2).add ((hgc 1).pow 2)).add ((hgc 2).pow 2)
    have hvol : ∫ _x in boxSetND b3 L, ((1 + 2 * lam) * E) ^ 2 =
        L ^ 3 * ((1 + 2 * lam) * E) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    calc ∫ x in boxSetND b3 L, (f x ^ 2 + ∑ j : Fin 3, gradVec f x j ^ 2)
        ≤ ∫ _x in boxSetND b3 L, ((1 + 2 * lam) * E) ^ 2 :=
          setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hc_l)
            (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
            (measurableSet_boxSetND b3 L) hpt_sq
      _ = L ^ 3 * ((1 + 2 * lam) * E) ^ 2 := hvol
      _ = (Real.sqrt (L ^ 3) * (1 + 2 * lam) * E) ^ 2 := by
          rw [mul_assoc (Real.sqrt (L ^ 3)), mul_pow (Real.sqrt (L ^ 3)),
            Real.sq_sqrt (by positivity)]
  have hmain : ‖embH1 L hL f hf1‖ ≤ Real.sqrt (L ^ 3) * (1 + 2 * lam) * E := by
    calc ‖embH1 L hL f hf1‖ = Real.sqrt (‖embH1 L hL f hf1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * (1 + 2 * lam) * E) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (L ^ 3) * (1 + 2 * lam) * E := Real.sqrt_sq (by positivity)
  exact hmain.trans_eq (by dsimp only [E]; ring)

/-- **Quantitative 1D Dirichlet-Sine Integration by Parts:**
For ANY `C¹` function `f` on `[-L/2, L/2]` with `|f t| ≤ M_f` and `|f' t| ≤ M_f'`, and ANY `m : ℕ`:
`|∫_{-L/2}^{L/2} f(t) dirSine1D L m t dt| ≤ √(2/L) * (L / (π (m + 1))) * (2 M_f + L M_f')`. -/
lemma intervalIntegral_mul_dirSine1D_le {L M_f M_f' : ℝ} (hL : 0 < L)
    (hMf : 0 ≤ M_f) (hMf' : 0 ≤ M_f') (m : ℕ) {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.uIcc (-L / 2) (L / 2)))
    (hf_bd : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f t| ≤ M_f)
    (hf'_bd : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f' t| ≤ M_f') :
    |∫ t in (-L / 2)..(L / 2), f t * dirSine1D L m t| ≤
      Real.sqrt (2 / L) * (L / (Real.pi * ((m : ℝ) + 1))) * (2 * M_f + L * M_f') := by
  set ω : ℝ := Real.pi * ((m : ℝ) + 1) / L
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  set v : ℝ → ℝ := fun t => -Real.sqrt (2 / L) / ω * Real.cos (ω * (t + L / 2))
  have hv_deriv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt v (dirSine1D L m t) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => ω * (s + L / 2)) ω t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul ω
    have h2 := ((Real.hasDerivAt_cos (ω * (t + L / 2))).comp t h1).const_mul
      (-Real.sqrt (2 / L) / ω)
    have h3 : -Real.sqrt (2 / L) / ω * (-Real.sin (ω * (t + L / 2)) * ω) = dirSine1D L m t := by
      unfold dirSine1D; dsimp only [ω]
      have harg : Real.pi * ((m : ℝ) + 1) / L * (t + L / 2) =
          Real.pi * ((m : ℝ) + 1) * (t + L / 2) / L := by ring
      rw [harg]; field_simp [hω_pos.ne', hL.ne', Real.pi_pos.ne']
    exact h2.congr_deriv h3
  have hv_bd : ∀ t : ℝ, |v t| ≤ Real.sqrt (2 / L) * (L / (Real.pi * ((m : ℝ) + 1))) := fun t => by
    dsimp only [v]
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hω_pos]
    have h1 : Real.sqrt (2 / L) / ω * |Real.cos (ω * (t + L / 2))| ≤ Real.sqrt (2 / L) / ω :=
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
    exact h1.trans_eq (by dsimp only [ω]; rw [div_div_eq_mul_div, mul_div_assoc])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv hv_deriv
    (hf'_cont.intervalIntegrable)
    ((dirSine1D_contDiff L m).continuous.continuousOn.intervalIntegrable)
  rw [hibp]
  have hbd_top : |f (L / 2) * v (L / 2)| ≤
      M_f * (Real.sqrt (2 / L) * (L / (Real.pi * ((m : ℝ) + 1)))) := by
    rw [abs_mul]
    exact mul_le_mul (hf_bd (L / 2) ⟨by linarith, le_rfl⟩) (hv_bd _) (abs_nonneg _) hMf
  have hbd_bot : |f (-L / 2) * v (-L / 2)| ≤
      M_f * (Real.sqrt (2 / L) * (L / (Real.pi * ((m : ℝ) + 1)))) := by
    rw [abs_mul]
    exact mul_le_mul (hf_bd (-L / 2) ⟨le_rfl, by linarith⟩) (hv_bd _) (abs_nonneg _) hMf
  have hbd_int : |∫ t in (-L / 2)..(L / 2), f' t * v t| ≤
      L * (M_f' * (Real.sqrt (2 / L) * (L / (Real.pi * ((m : ℝ) + 1))))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : -L / 2 ≤ L / 2)).trans ?_
    have hv_c : ContinuousOn v (Set.uIcc (-L / 2) (L / 2)) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.add continuous_const)))).continuousOn
    have hmono := intervalIntegral.integral_mono_on (by linarith : -L / 2 ≤ L / 2)
      ((hf'_cont.mul hv_c).abs.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (μ := volume) (c := M_f' * (Real.sqrt (2 / L) *
        (L / (Real.pi * ((m : ℝ) + 1)))))) fun t ht => by
        rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hf'_bd t ht) (hv_bd t) (abs_nonneg _) hMf'
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hL2 : L / 2 - -L / 2 = L := by ring
    rw [hL2]
  have htri : |f (L / 2) * v (L / 2) - f (-L / 2) * v (-L / 2) -
        ∫ t in (-L / 2)..(L / 2), f' t * v t| ≤
      |f (L / 2) * v (L / 2)| + |f (-L / 2) * v (-L / 2)| +
        |∫ t in (-L / 2)..(L / 2), f' t * v t| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith [htri, hbd_top, hbd_bot, hbd_int]

/-! ### Section 2: Polynomial Majorant Norm & Bernstein Laplace Inversion on `[1, e^L]` -/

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

/-! ### Section 3: Quantitative `x 0` Kernel `L¹` Error, Rate Error, and 3D Sine IBP -/

private lemma dfs_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L) (j : Fin 3)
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

private lemma dfs_continuous_boxPoint_coord (j : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 j t y) := by
  have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
    funext fun t => boxPoint_eq_add_smul b3 j t y
  rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma dfs_continuous_boxPoint_pair (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) := by
  have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) =
      fun p => boxPoint b3 j 0 p.1 + p.2 • b3 j :=
    funext fun p => boxPoint_eq_add_smul b3 j p.2 p.1
  rw [hfun]
  exact ((continuous_boxPoint b3 j 0).comp continuous_fst).add
    (continuous_snd.smul continuous_const)

private lemma dfs_abs_dirSine1D_le {L : ℝ} (n : ℕ) (t : ℝ) :
    |dirSine1D L n t| ≤ Real.sqrt (2 / L) := by
  unfold dirSine1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- **Quantitative 3D Box Dirichlet-Sine IBP along Coordinate `1`:**
For any `C¹` function `G : R3 → ℝ` with `|G x| ≤ M_G` and `|dirDerivR b3 1 G x| ≤ M_dG` on
`closedBox3 L`, and ANY `j₁, j₂ : ℕ`:
`|∫_{Q_L} G(x) dirSine1D L j₁ (x 1) dirSine1D L j₂ (x 2) dx| ≤`
`(2 * L ^ 2 / (Real.pi * (j₁ + 1))) * (2 * M_G + L * M_dG)`. -/
lemma boxIntegral_mul_dirSine1D_coord1_le {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_bd : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG) (j₁ j₂ : ℕ) :
    |∫ x in boxSetND b3 L, G x * dirSine1D L j₁ (x 1) * dirSine1D L j₂ (x 2)| ≤
      (2 * L ^ 2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by
  have hfc : Continuous (fun x : R3 => G x * dirSine1D L j₁ (x 1) * dirSine1D L j₂ (x 2)) :=
    (hG.continuous.mul ((dirSine1D_contDiff L j₁).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L j₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  rw [dfs_integral_boxSetND_eq_iterated_real hL 1 hfc]
  have hslice_eq : ∀ y : Fin 2 → ℝ,
      (∫ u in (-L / 2)..(L / 2),
        G (boxPoint b3 1 u y) * dirSine1D L j₁ ((boxPoint b3 1 u y) 1) *
          dirSine1D L j₂ ((boxPoint b3 1 u y) 2)) =
      dirSine1D L j₂ (y 1) *
        (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u) := fun y => by
    have hc1 : ∀ u : ℝ, (boxPoint b3 1 u y) 1 = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 1 u y
    have hc2 : ∀ u : ℝ, (boxPoint b3 1 u y) 2 = y 1 := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 1 u y 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [hc1 u, hc2 u]; ring
  simp_rw [hslice_eq]
  have hslice_bd : ∀ y ∈ boxCube 2 L,
      |dirSine1D L j₂ (y 1) *
        ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u| ≤
      (2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := fun y hy => by
    rw [abs_mul]
    have hderiv : ∀ u ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun t : ℝ => G (boxPoint b3 1 t y))
          (dirDerivR b3 1 G (boxPoint b3 1 u y)) u := fun u _ => by
      have hline : HasDerivAt (fun t : ℝ => boxPoint b3 1 t y) (b3 1) u := by
        have heq : (fun t : ℝ => boxPoint b3 1 t y) = fun t => boxPoint b3 1 0 y + t • b3 1 :=
          funext fun t => boxPoint_eq_add_smul b3 1 t y
        rw [heq]; simpa using ((hasDerivAt_id u).smul_const (b3 1)).const_add (boxPoint b3 1 0 y)
      exact ((hG.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt u hline
    have hf'_c : ContinuousOn (fun u : ℝ => dirDerivR b3 1 G (boxPoint b3 1 u y))
        (Set.uIcc (-L / 2) (L / 2)) := by
      have hd_c : Continuous (dirDerivR b3 1 G) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hG.continuous_fderiv (by norm_num))
      exact (hd_c.comp (dfs_continuous_boxPoint_coord 1 y)).continuousOn
    have hcl : ∀ u ∈ Set.Icc (-L / 2) (L / 2), boxPoint b3 1 u y ∈ closedBox3 L := fun u hu =>
      dfs_mem_closedBox3_of_coord fun i => by
        rw [← sl_inner_b3 i]
        by_cases hi : i = 1
        · subst hi; rw [boxPoint_inner_same b3 1 u y]; exact hu
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          rw [boxPoint_inner_succAbove b3 1 u y r]
          have hyr := hy r trivial; exact ⟨hyr.1.le, hyr.2⟩
    have hibp := intervalIntegral_mul_dirSine1D_le hL hMG hMdG j₁ hderiv hf'_c
      (fun u hu => hG_bd _ (hcl u hu)) (fun u hu => hdG_bd _ (hcl u hu))
    have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc |dirSine1D L j₂ (y 1)| *
          |∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u|
        ≤ Real.sqrt (2 / L) *
            (Real.sqrt (2 / L) * (L / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG)) :=
          mul_le_mul (dfs_abs_dirSine1D_le j₂ (y 1)) hibp (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            (L / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by ring
      _ = (2 / L) * (L / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by rw [hsq2L]
      _ = (2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by field_simp [hL.ne']
  have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
    unfold boxCube; rw [volume_pi_pi]
    have hL2 : L / 2 - -L / 2 = L := by ring
    simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
  have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
  have hint_c : Continuous (fun y : Fin 2 → ℝ =>
      ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u) := by
    refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        G (boxPoint b3 1 p.2 p.1) * dirSine1D L j₁ p.2) :=
      (hG.continuous.comp (dfs_continuous_boxPoint_pair 1)).mul
        ((dirSine1D_contDiff L j₁).continuous.comp continuous_snd)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall y₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hPhi_c.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun y =>
        (hPhi_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at hu
        exact hB (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hPhi_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
      |dirSine1D L j₂ (y 1) *
        ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u|)
      (boxCube 2 L) volume :=
    ((((dirSine1D_contDiff L j₂).continuous.comp (continuous_apply 1)).mul
        hint_c).abs.continuousOn.integrableOn_compact
      hK2).mono_set hsub2
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ =>
      (2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG)) (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on hL_int hconst_i (measurableSet_boxCube 2 L) hslice_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Quantitative 3D Box Dirichlet-Sine IBP along Coordinate `2`** (symmetric counterpart). -/
lemma boxIntegral_mul_dirSine1D_coord2_le {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_bd : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG) (j₁ j₂ : ℕ) :
    |∫ x in boxSetND b3 L, G x * dirSine1D L j₁ (x 1) * dirSine1D L j₂ (x 2)| ≤
      (2 * L ^ 2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by
  have hfc : Continuous (fun x : R3 => G x * dirSine1D L j₁ (x 1) * dirSine1D L j₂ (x 2)) :=
    (hG.continuous.mul ((dirSine1D_contDiff L j₁).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L j₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  rw [dfs_integral_boxSetND_eq_iterated_real hL 2 hfc]
  have hslice_eq : ∀ y : Fin 2 → ℝ,
      (∫ u in (-L / 2)..(L / 2),
        G (boxPoint b3 2 u y) * dirSine1D L j₁ ((boxPoint b3 2 u y) 1) *
          dirSine1D L j₂ ((boxPoint b3 2 u y) 2)) =
      dirSine1D L j₁ (y 1) *
        (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u) := fun y => by
    have hc2 : ∀ u : ℝ, (boxPoint b3 2 u y) 2 = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 2 u y
    have hc1 : ∀ u : ℝ, (boxPoint b3 2 u y) 1 = y 1 := fun u => by
      have h1 : (Fin.succAbove (2 : Fin 3) (1 : Fin 2)) = (1 : Fin 3) := by decide
      rw [← h1]
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 2 u y 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [hc1 u, hc2 u]; ring
  simp_rw [hslice_eq]
  have hslice_bd : ∀ y ∈ boxCube 2 L,
      |dirSine1D L j₁ (y 1) *
        ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u| ≤
      (2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := fun y hy => by
    rw [abs_mul]
    have hderiv : ∀ u ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun t : ℝ => G (boxPoint b3 2 t y))
          (dirDerivR b3 2 G (boxPoint b3 2 u y)) u := fun u _ => by
      have hline : HasDerivAt (fun t : ℝ => boxPoint b3 2 t y) (b3 2) u := by
        have heq : (fun t : ℝ => boxPoint b3 2 t y) = fun t => boxPoint b3 2 0 y + t • b3 2 :=
          funext fun t => boxPoint_eq_add_smul b3 2 t y
        rw [heq]; simpa using ((hasDerivAt_id u).smul_const (b3 2)).const_add (boxPoint b3 2 0 y)
      exact ((hG.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt u hline
    have hf'_c : ContinuousOn (fun u : ℝ => dirDerivR b3 2 G (boxPoint b3 2 u y))
        (Set.uIcc (-L / 2) (L / 2)) := by
      have hd_c : Continuous (dirDerivR b3 2 G) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hG.continuous_fderiv (by norm_num))
      exact (hd_c.comp (dfs_continuous_boxPoint_coord 2 y)).continuousOn
    have hcl : ∀ u ∈ Set.Icc (-L / 2) (L / 2), boxPoint b3 2 u y ∈ closedBox3 L := fun u hu =>
      dfs_mem_closedBox3_of_coord fun i => by
        rw [← sl_inner_b3 i]
        by_cases hi : i = 2
        · subst hi; rw [boxPoint_inner_same b3 2 u y]; exact hu
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          rw [boxPoint_inner_succAbove b3 2 u y r]
          have hyr := hy r trivial; exact ⟨hyr.1.le, hyr.2⟩
    have hibp := intervalIntegral_mul_dirSine1D_le hL hMG hMdG j₂ hderiv hf'_c
      (fun u hu => hG_bd _ (hcl u hu)) (fun u hu => hdG_bd _ (hcl u hu))
    have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc |dirSine1D L j₁ (y 1)| *
          |∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u|
        ≤ Real.sqrt (2 / L) *
            (Real.sqrt (2 / L) * (L / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG)) :=
          mul_le_mul (dfs_abs_dirSine1D_le j₁ (y 1)) hibp (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            (L / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by ring
      _ = (2 / L) * (L / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by rw [hsq2L]
      _ = (2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by field_simp [hL.ne']
  have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
    unfold boxCube; rw [volume_pi_pi]
    have hL2 : L / 2 - -L / 2 = L := by ring
    simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
  have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
  have hint_c : Continuous (fun y : Fin 2 → ℝ =>
      ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u) := by
    refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        G (boxPoint b3 2 p.2 p.1) * dirSine1D L j₂ p.2) :=
      (hG.continuous.comp (dfs_continuous_boxPoint_pair 2)).mul
        ((dirSine1D_contDiff L j₂).continuous.comp continuous_snd)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall y₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hPhi_c.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun y =>
        (hPhi_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at hu
        exact hB (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hPhi_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
      |dirSine1D L j₁ (y 1) *
        ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u|)
      (boxCube 2 L) volume :=
    ((((dirSine1D_contDiff L j₁).continuous.comp (continuous_apply 1)).mul
        hint_c).abs.continuousOn.integrableOn_compact
      hK2).mono_set hsub2
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ =>
      (2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG)) (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on hL_int hconst_i (measurableSet_boxCube 2 L) hslice_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Quantitative `L¹(0, L)` Error Bound for the Rescaled `x 0` Kernel:**
`∫ s in 0..L, |8 exp(-lam0 L) sinh(lam1 s)² sinh(lam0 (L - s)) - exp(r s)|`
`≤ L² exp(R L) |2 lam1 - lam0 - r| + (6 + exp(R L)) / lam0`. -/
lemma integral_abs_rescaled_sinh_kernel_sub_exp_le {lam1 lam0 L r R : ℝ}
    (hL : 0 < L) (hlam1 : 0 < lam1) (hlam0 : 0 < lam0)
    (hR_nn : 0 ≤ R) (hr_le : r ≤ R) (hd_le : 2 * lam1 - lam0 ≤ R) :
    ∫ s in (0 : ℝ)..L,
        |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) ^ 2 * Real.sinh (lam0 * (L - s)) -
          Real.exp (r * s)| ≤
      L ^ 2 * Real.exp (R * L) * |2 * lam1 - lam0 - r| + (6 + Real.exp (R * L)) / lam0 := by
  have hint_exp_neg : ∀ (a : ℝ), 0 < a →
      ∫ s in (0 : ℝ)..L, Real.exp (-a * s) ≤ 1 / a := fun a ha => by
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * s)) s := fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) s := by
        simpa using (hasDerivAt_id s).const_mul (-a)
      have h2 := (((Real.hasDerivAt_exp _).comp s h1).neg).div_const a
      refine h2.congr_deriv ?_; field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)]
    rw [mul_zero, Real.exp_zero]
    have hpos : 0 < Real.exp (-a * L) / a := div_pos (Real.exp_pos _) ha
    have heq : -Real.exp (-a * L) / a - -(1 : ℝ) / a = 1 / a - Real.exp (-a * L) / a := by ring
    linarith
  have hint_exp_rev : ∀ (a : ℝ), 0 < a →
      ∫ s in (0 : ℝ)..L, Real.exp (-a * (L - s)) ≤ 1 / a := fun a ha => by
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => Real.exp (-a * (L - t)) / a) (Real.exp (-a * (L - s))) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => -a * (L - t)) a s := by
        have := ((hasDerivAt_id s).const_sub L).const_mul (-a)
        refine this.congr_deriv ?_; ring
      have h2 := ((Real.hasDerivAt_exp _).comp s h1).div_const a
      refine h2.congr_deriv ?_; field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).intervalIntegrable 0 L)]
    rw [sub_self, mul_zero, Real.exp_zero]
    have hpos : 0 < Real.exp (-a * (L - 0)) / a := div_pos (Real.exp_pos _) ha
    linarith
  have hexp_lip : ∀ s ∈ Set.Icc (0 : ℝ) L,
      |Real.exp ((2 * lam1 - lam0) * s) - Real.exp (r * s)| ≤
        L * Real.exp (R * L) * |2 * lam1 - lam0 - r| := fun s hs => by
    have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Iic (R * L)) (f := Real.exp) (f' := Real.exp) (C := Real.exp (R * L))
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr hx)
      (convex_Iic (R * L))
      (show r * s ≤ R * L from (mul_le_mul_of_nonneg_right hr_le hs.1).trans
        (mul_le_mul_of_nonneg_left hs.2 hR_nn))
      (show (2 * lam1 - lam0) * s ≤ R * L from (mul_le_mul_of_nonneg_right hd_le hs.1).trans
        (mul_le_mul_of_nonneg_left hs.2 hR_nn))
    simp only [Real.norm_eq_abs] at hseg
    have hsub : |(2 * lam1 - lam0) * s - r * s| = s * |2 * lam1 - lam0 - r| := by
      rw [show (2 * lam1 - lam0) * s - r * s = s * (2 * lam1 - lam0 - r) by ring, abs_mul,
        abs_of_nonneg hs.1]
    rw [hsub] at hseg
    calc |Real.exp ((2 * lam1 - lam0) * s) - Real.exp (r * s)|
        ≤ Real.exp (R * L) * (s * |2 * lam1 - lam0 - r|) := hseg
      _ ≤ Real.exp (R * L) * (L * |2 * lam1 - lam0 - r|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _))
            (Real.exp_pos _).le
      _ = L * Real.exp (R * L) * |2 * lam1 - lam0 - r| := by ring
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) L,
      |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) ^ 2 * Real.sinh (lam0 * (L - s)) -
          Real.exp (r * s)| ≤
      L * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
      2 * Real.exp (-lam0 * s) +
      Real.exp (-lam0 * s) +
      Real.exp (R * L) * Real.exp (-lam0 * (L - s)) +
      2 * Real.exp (-lam0 * (L - s)) +
      Real.exp (-lam0 * s) := fun s hs => by
    rw [rescaled_sinh_kernel_eq]
    have hrearr : Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
          Real.exp (-(2 * lam1 + lam0) * s) -
          Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) +
          2 * Real.exp (-lam0 * (2 * L - s)) -
          Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s)) - Real.exp (r * s) =
        (Real.exp ((2 * lam1 - lam0) * s) - Real.exp (r * s)) - 2 * Real.exp (-lam0 * s) +
          Real.exp (-(2 * lam1 + lam0) * s) -
          Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) +
          2 * Real.exp (-lam0 * (2 * L - s)) -
          Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s)) := by ring
    rw [hrearr]
    have hp : ∀ a : ℝ, |Real.exp a| = Real.exp a := fun a => abs_of_pos (Real.exp_pos a)
    have ht3 : Real.exp (-(2 * lam1 + lam0) * s) ≤ Real.exp (-lam0 * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have ht4 : Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) ≤
        Real.exp (R * L) * Real.exp (-lam0 * (L - s)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 : (2 * lam1 - lam0) * s ≤ R * L :=
        (mul_le_mul_of_nonneg_right hd_le hs.1).trans (mul_le_mul_of_nonneg_left hs.2 hR_nn)
      nlinarith [hs.2]
    have ht5 : Real.exp (-lam0 * (2 * L - s)) ≤ Real.exp (-lam0 * (L - s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have ht6 : Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s)) ≤ Real.exp (-lam0 * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    have hlead := hexp_lip s hs
    have htri : ∀ a b c d e f : ℝ,
        |a - b + c - d + e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
      have s1 := abs_sub (a - b + c - d + e) f
      have s2 := abs_add_le (a - b + c - d) e
      have s3 := abs_sub (a - b + c) d
      have s4 := abs_add_le (a - b) c
      have s5 := abs_sub a b
      linarith
    refine (htri _ _ _ _ _ _).trans ?_
    rw [abs_mul, abs_two, hp, hp, hp, abs_mul, abs_two, hp, hp]
    linarith
  have hc_lhs : Continuous (fun s : ℝ =>
      |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) ^ 2 * Real.sinh (lam0 * (L - s)) -
        Real.exp (r * s)|) :=
    (((continuous_const.mul
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)).mul
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).abs
  have hc_e1 : Continuous (fun s : ℝ => Real.exp (-lam0 * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hc_e2 : Continuous (fun s : ℝ => Real.exp (-lam0 * (L - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_rhs : IntervalIntegrable (fun s : ℝ =>
      L * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
        2 * Real.exp (-lam0 * s) + Real.exp (-lam0 * s) +
        Real.exp (R * L) * Real.exp (-lam0 * (L - s)) +
        2 * Real.exp (-lam0 * (L - s)) + Real.exp (-lam0 * s)) volume 0 L :=
    ((((((continuous_const.add (continuous_const.mul hc_e1)).add hc_e1).add
      (continuous_const.mul hc_e2)).add (continuous_const.mul hc_e2)).add hc_e1).intervalIntegrable
      (μ := volume) 0 L)
  have hmono := intervalIntegral.integral_mono_on hL.le
    (hc_lhs.intervalIntegrable (μ := volume) 0 L) hint_rhs hpt
  have hrew : (∫ s in (0 : ℝ)..L,
        (L * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
          2 * Real.exp (-lam0 * s) + Real.exp (-lam0 * s) +
          Real.exp (R * L) * Real.exp (-lam0 * (L - s)) +
          2 * Real.exp (-lam0 * (L - s)) + Real.exp (-lam0 * s))) =
      L ^ 2 * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
      4 * (∫ s in (0 : ℝ)..L, Real.exp (-lam0 * s)) +
      (Real.exp (R * L) + 2) * (∫ s in (0 : ℝ)..L, Real.exp (-lam0 * (L - s))) := by
    have hpt2 : (fun s : ℝ =>
        L * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
          2 * Real.exp (-lam0 * s) + Real.exp (-lam0 * s) +
          Real.exp (R * L) * Real.exp (-lam0 * (L - s)) +
          2 * Real.exp (-lam0 * (L - s)) + Real.exp (-lam0 * s)) =
        fun s => (L * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
          4 * Real.exp (-lam0 * s)) + (Real.exp (R * L) + 2) * Real.exp (-lam0 * (L - s)) :=
      funext fun s => by ring
    rw [hpt2]
    have hi1 : IntervalIntegrable (fun _ : ℝ => L * Real.exp (R * L) * |2 * lam1 - lam0 - r|)
        volume 0 L := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun s : ℝ => 4 * Real.exp (-lam0 * s)) volume 0 L :=
      (continuous_const.mul hc_e1).intervalIntegrable 0 L
    have hi3 : IntervalIntegrable (fun s : ℝ =>
        (Real.exp (R * L) + 2) * Real.exp (-lam0 * (L - s))) volume 0 L :=
      (continuous_const.mul hc_e2).intervalIntegrable 0 L
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hrew] at hmono
  have hb1 := hint_exp_neg lam0 hlam0
  have hb2 := hint_exp_rev lam0 hlam0
  have h1 : 4 * (∫ s in (0 : ℝ)..L, Real.exp (-lam0 * s)) ≤ 4 / lam0 := by
    calc _ ≤ 4 * (1 / lam0) := mul_le_mul_of_nonneg_left hb1 (by norm_num)
      _ = 4 / lam0 := by ring
  have h2 : (Real.exp (R * L) + 2) * (∫ s in (0 : ℝ)..L, Real.exp (-lam0 * (L - s))) ≤
      (Real.exp (R * L) + 2) / lam0 := by
    calc _ ≤ (Real.exp (R * L) + 2) * (1 / lam0) := mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = (Real.exp (R * L) + 2) / lam0 := by ring
  have hsum_eq : 4 / lam0 + (Real.exp (R * L) + 2) / lam0 = (6 + Real.exp (R * L)) / lam0 := by ring
  linarith

/-! ### Section 4: Shifted Symmetric-Angle Frequency Error (`r₀ = 1`) & Laplace Moments -/

/-- Exact 3-sine product identity with shifted upper index `d = a + c + p + 2`:
`dirSine1D L a t * dirSine1D L c t * dirSine1D L (a + c + p + 2) t` decomposes into
`-dirSine1D L p t` plus three strictly high-frequency modes `2a+p+2`, `2c+p+2`, `2a+2c+p+4`,
with zero `ℕ` subtraction side-conditions. -/
lemma dirSine1D_mul_three_plus {L : ℝ} (hL : 0 < L) (a c p : ℕ) (t : ℝ) :
    dirSine1D L a t * dirSine1D L c t * dirSine1D L (a + c + p + 2) t =
      (1 / (2 * L)) * (-dirSine1D L p t +
        dirSine1D L (2 * a + p + 2) t +
        dirSine1D L (2 * c + p + 2) t -
        dirSine1D L (2 * a + 2 * c + p + 4) t) := by
  unfold dirSine1D
  set θ : ℝ := Real.pi * (t + L / 2) / L
  set A : ℝ := ((a : ℝ) + 1) * θ
  set C : ℝ := ((c : ℝ) + 1) * θ
  set D : ℝ := (((a + c + p + 2 : ℕ) : ℝ) + 1) * θ
  have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have hA : Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L = A := by dsimp only [A, θ]; ring
  have hC : Real.pi * ((c : ℝ) + 1) * (t + L / 2) / L = C := by dsimp only [C, θ]; ring
  have hD : Real.pi * (((a + c + p + 2 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D := by
    dsimp only [D, θ]; ring
  have h1 : Real.pi * ((p : ℝ) + 1) * (t + L / 2) / L = D - A - C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h2 : Real.pi * (((2 * a + p + 2 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D + A - C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h3 : Real.pi * (((2 * c + p + 2 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D - A + C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h4 : Real.pi * (((2 * a + 2 * c + p + 4 : ℕ) : ℝ) + 1) * (t + L / 2) / L =
      D + A + C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  rw [hA, hC, hD, h1, h2, h3, h4]
  have htrig : 4 * (Real.sin A * Real.sin C * Real.sin D) =
      -Real.sin (D - A - C) + Real.sin (D + A - C) +
        Real.sin (D - A + C) - Real.sin (D + A + C) := by
    have hAC : 2 * Real.sin A * Real.sin C = Real.cos (A - C) - Real.cos (A + C) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have hc1 : 2 * Real.cos (A - C) * Real.sin D =
        Real.sin (D + A - C) + Real.sin (D - A + C) := by
      have ha : D + A - C = D + (A - C) := by ring
      have hb : D - A + C = D - (A - C) := by ring
      rw [ha, hb, Real.sin_add D (A - C), Real.sin_sub D (A - C)]; ring
    have hc2 : 2 * Real.cos (A + C) * Real.sin D =
        Real.sin (D + A + C) + Real.sin (D - A - C) := by
      have ha : D + A + C = D + (A + C) := by ring
      have hb : D - A - C = D - (A + C) := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    calc 4 * (Real.sin A * Real.sin C * Real.sin D)
        = (2 * Real.sin A * Real.sin C) * (2 * Real.sin D) := by ring
      _ = (Real.cos (A - C) - Real.cos (A + C)) * (2 * Real.sin D) := by rw [hAC]
      _ = 2 * Real.cos (A - C) * Real.sin D - 2 * Real.cos (A + C) * Real.sin D := by ring
      _ = (Real.sin (D + A - C) + Real.sin (D - A + C)) -
          (Real.sin (D + A + C) + Real.sin (D - A - C)) := by rw [hc1, hc2]
      _ = _ := by ring
  calc Real.sqrt (2 / L) * Real.sin A * (Real.sqrt (2 / L) * Real.sin C) *
        (Real.sqrt (2 / L) * Real.sin D)
      = (Real.sqrt (2 / L) ^ 2 / 4) * Real.sqrt (2 / L) *
          (4 * (Real.sin A * Real.sin C * Real.sin D)) := by ring
    _ = ((2 / L) / 4) * Real.sqrt (2 / L) *
          (-Real.sin (D - A - C) + Real.sin (D + A - C) +
            Real.sin (D - A + C) - Real.sin (D + A + C)) := by rw [hsq, htrig]
    _ = _ := by ring

/-- Shifted symmetric-angle asymptotic Laplace rate `(π / (2 √2 L)) * (c² - 2 (p + q + 2))`
achieved by `topFaceHarm L N K * topFaceHarm L K N * botFaceHarm L (N+K+p+2) (N+K+q+2)`. -/
noncomputable def symLaplaceRatePlus (L c : ℝ) (p q : ℕ) : ℝ :=
  (Real.pi / (2 * Real.sqrt 2 * L)) * (c ^ 2 - 2 * ((p : ℝ) + (q : ℝ) + 2))

/-- Choice of symmetric-angle offset parameter `c` tuning `symLaplaceRatePlus L c p q` to the
`(p, q)`-independent integer Laplace exponent `1 + n`! -/
noncomputable def symRateParam (L : ℝ) (p q n : ℕ) : ℝ :=
  Real.sqrt (2 * ((p : ℝ) + (q : ℝ) + 2) + (2 * Real.sqrt 2 * L / Real.pi) * (1 + (n : ℝ)))

lemma symRateParam_nonneg (L : ℝ) (p q n : ℕ) : 0 ≤ symRateParam L p q n :=
  Real.sqrt_nonneg _

lemma symLaplaceRatePlus_symRateParam {L : ℝ} (hL : 0 < L) (p q n : ℕ) :
    symLaplaceRatePlus L (symRateParam L p q n) p q = 1 + (n : ℝ) := by
  unfold symLaplaceRatePlus symRateParam
  have hnn : 0 ≤ 2 * ((p : ℝ) + (q : ℝ) + 2) +
      (2 * Real.sqrt 2 * L / Real.pi) * (1 + (n : ℝ)) := by positivity
  rw [Real.sq_sqrt hnn]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hL0 : L ≠ 0 := hL.ne'
  field_simp [hpi, hsq2, hL0]; ring

lemma symRateParam_le {L : ℝ} (hL : 0 < L) (p q n : ℕ) :
    symRateParam L p q n ≤ (p : ℝ) + (q : ℝ) + (n : ℝ) + L + 2 := by
  unfold symRateParam
  have h2sq2_lt_pi : 2 * Real.sqrt 2 ≤ Real.pi := by
    have h1 : 2 * Real.sqrt 2 ≤ 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith [Real.pi_gt_three]
  have hratio : 2 * Real.sqrt 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr h2sq2_lt_pi
  have hterm : (2 * Real.sqrt 2 * L / Real.pi) * (1 + (n : ℝ)) ≤ L * (1 + (n : ℝ)) := by
    have h1 : 2 * Real.sqrt 2 * L / Real.pi = (2 * Real.sqrt 2 / Real.pi) * L := by ring
    rw [h1]
    have h2 : (2 * Real.sqrt 2 / Real.pi) * L ≤ 1 * L :=
      mul_le_mul_of_nonneg_right hratio hL.le
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ))]
  have hsq : 2 * ((p : ℝ) + (q : ℝ) + 2) + (2 * Real.sqrt 2 * L / Real.pi) * (1 + (n : ℝ)) ≤
      ((p : ℝ) + (q : ℝ) + (n : ℝ) + L + 2) ^ 2 := by
    have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [sq_nonneg ((p : ℝ) + (q : ℝ)), sq_nonneg ((n : ℝ) + L)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma abs_sym_plus_den_err_le {c : ℝ} (hc : 0 ≤ c) (p q N : ℕ)
    (hN1 : 1 ≤ N) (hΔ_le : 4 * symDelta c N ≤ N) (hpq_le : 4 * (p + q + 3) ≤ N) :
    let S1 : ℝ := Real.sqrt (((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2)
    let S0 : ℝ := Real.sqrt ((((N + symK c N + p + 2 : ℕ) : ℝ) + 1) ^ 2 +
      (((N + symK c N + q + 2 : ℕ) : ℝ) + 1) ^ 2)
    |(2 * S1 + S0) / (N : ℝ) - 4 * Real.sqrt 2| ≤
      7 * (c + (p : ℝ) + (q : ℝ) + 4) / Real.sqrt (N : ℝ) := by
  intro S1 S0
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith only [hN1r]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hdN : symDelta c N ≤ N := by omega
  have hK_cast : (symK c N : ℝ) = (N : ℝ) - (symDelta c N : ℝ) := Nat.cast_sub hdN
  have hp_cast : ((N + symK c N + p + 2 : ℕ) : ℝ) =
      2 * (N : ℝ) - (symDelta c N : ℝ) + (p : ℝ) + 2 := by
    push_cast; rw [hK_cast]; ring
  have hq_cast : ((N + symK c N + q + 2 : ℕ) : ℝ) =
      2 * (N : ℝ) - (symDelta c N : ℝ) + (q : ℝ) + 2 := by
    push_cast; rw [hK_cast]; ring
  set d_r : ℝ := (symDelta c N : ℝ) / (N : ℝ)
  set invN : ℝ := 1 / (N : ℝ)
  have hd_nn : 0 ≤ d_r := by dsimp only [d_r]; positivity
  have hinv_nn : 0 ≤ invN := by dsimp only [invN]; positivity
  have hd_le_q : d_r ≤ 1 / 4 := by
    dsimp only [d_r]; rw [div_le_iff₀ hN_pos]
    have : 4 * (symDelta c N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hΔ_le
    linarith
  have hd_le_csq : d_r ≤ c / Real.sqrt (N : ℝ) := by
    dsimp only [d_r]
    have hfl : (symDelta c N : ℝ) ≤ c * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_div_iff₀ hN_pos hsqN_pos]
    calc (symDelta c N : ℝ) * Real.sqrt (N : ℝ)
        ≤ (c * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right hfl hsqN_pos.le
      _ = c * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = c * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  have hinvN_le : invN ≤ 1 / Real.sqrt (N : ℝ) := by
    dsimp only [invN]; exact div_le_div_of_nonneg_left zero_le_one hsqN_pos hsqN_le_N
  have hinvN_le_12 : invN ≤ 1 / 12 := by
    dsimp only [invN]; rw [div_le_iff₀ hN_pos]
    have : (12 : ℝ) ≤ (N : ℝ) := by
      have : 12 ≤ N := by omega
      exact_mod_cast this
    linarith
  have hpq_r : ((p : ℝ) + (q : ℝ) + 3) ≤ (N : ℝ) / 4 := by
    have : 4 * ((p : ℝ) + (q : ℝ) + 3) ≤ (N : ℝ) := by exact_mod_cast hpq_le
    linarith
  have hS1_ge : (N : ℝ) ≤ S1 := by
    have h : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2 := by
      nlinarith only [hN_pos, sq_nonneg ((symK c N : ℝ) + 1)]
    exact (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt h)
  have hS0_ge : 2 * (N : ℝ) ≤ S0 := by
    have hd : (symDelta c N : ℝ) ≤ (N : ℝ) / 4 := by
      have : 4 * (symDelta c N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hΔ_le
      linarith
    have ha : (7 / 4 : ℝ) * (N : ℝ) ≤ ((N + symK c N + p + 2 : ℕ) : ℝ) + 1 := by
      rw [hp_cast]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
    have hb : (7 / 4 : ℝ) * (N : ℝ) ≤ ((N + symK c N + q + 2 : ℕ) : ℝ) + 1 := by
      rw [hq_cast]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    have hsq : (2 * (N : ℝ)) ^ 2 ≤ (((N + symK c N + p + 2 : ℕ) : ℝ) + 1) ^ 2 +
        (((N + symK c N + q + 2 : ℕ) : ℝ) + 1) ^ 2 := by
      have ha2 := pow_le_pow_left₀ (by positivity) ha 2
      have hb2 := pow_le_pow_left₀ (by positivity) hb 2
      nlinarith only [ha2, hb2, sq_nonneg (N : ℝ)]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hS1_d : |S1 / (N : ℝ) - Real.sqrt 2| ≤ (2 * c + 5) / Real.sqrt (N : ℝ) := by
    have h1 : (S1 / (N : ℝ)) ^ 2 - 2 = (1 + invN) ^ 2 + (1 - d_r + invN) ^ 2 - 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hK_cast]
      dsimp only [d_r, invN]; field_simp [hN_pos.ne']
    have hfac : (S1 / (N : ℝ) - Real.sqrt 2) * (S1 / (N : ℝ) + Real.sqrt 2) =
        (S1 / (N : ℝ)) ^ 2 - 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination -hsq2
    have hsum_ge2 : 2 ≤ S1 / (N : ℝ) + Real.sqrt 2 := by
      have h1' : 1 ≤ S1 / (N : ℝ) := (one_le_div hN_pos).mpr hS1_ge
      have h2' : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
      linarith
    have hsq_b : |(1 + invN) ^ 2 + (1 - d_r + invN) ^ 2 - 2| ≤
        (4 * c + 10) / Real.sqrt (N : ℝ) := by
      have hexp : (1 + invN) ^ 2 + (1 - d_r + invN) ^ 2 - 2 =
          4 * invN + 2 * invN ^ 2 - 2 * d_r + d_r ^ 2 - 2 * d_r * invN := by ring
      rw [hexp]
      have hi2 : invN ^ 2 ≤ invN := by nlinarith only [hinv_nn, hinvN_le_12]
      have hd2 : d_r ^ 2 ≤ d_r := by nlinarith only [hd_nn, hd_le_q]
      have hdi : 2 * d_r * invN ≤ 2 * d_r := by nlinarith only [hd_nn, hinv_nn, hinvN_le_12]
      have habs : |4 * invN + 2 * invN ^ 2 - 2 * d_r + d_r ^ 2 - 2 * d_r * invN| ≤
          6 * invN + 4 * d_r := abs_le.mpr
        ⟨by nlinarith only [hinv_nn, hd_nn, hi2, hd2, hdi],
         by nlinarith only [hinv_nn, hd_nn, hi2, hd2, hdi]⟩
      have hstep : 6 * invN + 4 * d_r ≤ (4 * c + 10) / Real.sqrt (N : ℝ) := by
        have h1' : 6 * (1 / Real.sqrt (N : ℝ)) + 4 * (c / Real.sqrt (N : ℝ)) =
            (4 * c + 6) / Real.sqrt (N : ℝ) := by ring
        have hpos : (4 * c + 6) / Real.sqrt (N : ℝ) ≤ (4 * c + 10) / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hsqN_pos.le
        linarith [mul_le_mul_of_nonneg_left hinvN_le (by norm_num : (0 : ℝ) ≤ 6),
          mul_le_mul_of_nonneg_left hd_le_csq (by norm_num : (0 : ℝ) ≤ 4)]
      exact habs.trans hstep
    have hdiv_eq : |S1 / (N : ℝ) - Real.sqrt 2| =
        |(S1 / (N : ℝ)) ^ 2 - 2| / (S1 / (N : ℝ) + Real.sqrt 2) := by
      have hpos : 0 < S1 / (N : ℝ) + Real.sqrt 2 := by linarith
      rw [← hfac, abs_mul, abs_of_pos hpos, mul_div_cancel_right₀ _ hpos.ne']
    rw [hdiv_eq, h1]
    calc |(1 + invN) ^ 2 + (1 - d_r + invN) ^ 2 - 2| / (S1 / (N : ℝ) + Real.sqrt 2)
        ≤ ((4 * c + 10) / Real.sqrt (N : ℝ)) / 2 :=
          (div_le_div_of_nonneg_right hsq_b (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) zero_lt_two hsum_ge2)
      _ = (2 * c + 5) / Real.sqrt (N : ℝ) := by ring
  have hS0_d : |S0 / (N : ℝ) - 2 * Real.sqrt 2| ≤
      (3 * c + 2 * (p : ℝ) + 2 * (q : ℝ) + 8) / Real.sqrt (N : ℝ) := by
    have h1 : (S0 / (N : ℝ)) ^ 2 - 8 =
        (2 - d_r + ((p : ℝ) + 3) * invN) ^ 2 + (2 - d_r + ((q : ℝ) + 3) * invN) ^ 2 - 8 := by
      rw [div_pow, Real.sq_sqrt (by positivity), hp_cast, hq_cast]
      dsimp only [d_r, invN]; field_simp [hN_pos.ne']; ring
    have hfac : (S0 / (N : ℝ) - 2 * Real.sqrt 2) * (S0 / (N : ℝ) + 2 * Real.sqrt 2) =
        (S0 / (N : ℝ)) ^ 2 - 8 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination -4 * hsq2
    have hsum_ge4 : 4 ≤ S0 / (N : ℝ) + 2 * Real.sqrt 2 := by
      have h1' : 2 ≤ S0 / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hS0_ge
      have h2' : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
      linarith
    have hsq_b : |(2 - d_r + ((p : ℝ) + 3) * invN) ^ 2 +
          (2 - d_r + ((q : ℝ) + 3) * invN) ^ 2 - 8| ≤
        (12 * c + 8 * (p : ℝ) + 8 * (q : ℝ) + 32) / Real.sqrt (N : ℝ) := by
      set u1 : ℝ := -d_r + ((p : ℝ) + 3) * invN
      set u2 : ℝ := -d_r + ((q : ℝ) + 3) * invN
      have hu1_b : |u1| ≤ (c + (p : ℝ) + 3) / Real.sqrt (N : ℝ) := by
        dsimp only [u1]
        have h1' : |((p : ℝ) + 3) * invN| ≤ ((p : ℝ) + 3) / Real.sqrt (N : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          calc ((p : ℝ) + 3) * invN ≤ ((p : ℝ) + 3) * (1 / Real.sqrt (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hinvN_le (by positivity)
            _ = _ := by ring
        have hd' : |-d_r| ≤ c / Real.sqrt (N : ℝ) := by
          rw [abs_neg, abs_of_nonneg hd_nn]; exact hd_le_csq
        exact (abs_add_le _ _).trans (by rw [add_assoc c (p : ℝ) 3, add_div]; linarith)
      have hu2_b : |u2| ≤ (c + (q : ℝ) + 3) / Real.sqrt (N : ℝ) := by
        dsimp only [u2]
        have h1' : |((q : ℝ) + 3) * invN| ≤ ((q : ℝ) + 3) / Real.sqrt (N : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          calc ((q : ℝ) + 3) * invN ≤ ((q : ℝ) + 3) * (1 / Real.sqrt (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hinvN_le (by positivity)
            _ = _ := by ring
        have hd' : |-d_r| ≤ c / Real.sqrt (N : ℝ) := by
          rw [abs_neg, abs_of_nonneg hd_nn]; exact hd_le_csq
        exact (abs_add_le _ _).trans (by rw [add_assoc c (q : ℝ) 3, add_div]; linarith)
      have hu1_le1 : |u1| ≤ 1 := by
        dsimp only [u1]
        have hp_inv : ((p : ℝ) + 3) * invN ≤ 1 / 4 := by
          dsimp only [invN]; rw [mul_one_div, div_le_iff₀ hN_pos]
          linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
        exact (abs_add_le _ _).trans (by
          rw [abs_neg, abs_of_nonneg hd_nn, abs_of_nonneg (by positivity)]; linarith)
      have hu2_le1 : |u2| ≤ 1 := by
        dsimp only [u2]
        have hq_inv : ((q : ℝ) + 3) * invN ≤ 1 / 4 := by
          dsimp only [invN]; rw [mul_one_div, div_le_iff₀ hN_pos]
          linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
        exact (abs_add_le _ _).trans (by
          rw [abs_neg, abs_of_nonneg hd_nn, abs_of_nonneg (by positivity)]; linarith)
      have hexp : (2 - d_r + ((p : ℝ) + 3) * invN) ^ 2 +
            (2 - d_r + ((q : ℝ) + 3) * invN) ^ 2 - 8 =
          u1 * (4 + u1) + u2 * (4 + u2) := by dsimp only [u1, u2]; ring
      rw [hexp]
      have hb1 : |u1 * (4 + u1)| ≤ 5 * |u1| := by
        rw [abs_mul]
        have h41 : |4 + u1| ≤ 5 := (abs_add_le 4 u1).trans (by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
        calc |u1| * |4 + u1| ≤ |u1| * 5 := mul_le_mul_of_nonneg_left h41 (abs_nonneg _)
          _ = 5 * |u1| := mul_comm _ _
      have hb2 : |u2 * (4 + u2)| ≤ 5 * |u2| := by
        rw [abs_mul]
        have h42 : |4 + u2| ≤ 5 := (abs_add_le 4 u2).trans (by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
        calc |u2| * |4 + u2| ≤ |u2| * 5 := mul_le_mul_of_nonneg_left h42 (abs_nonneg _)
          _ = 5 * |u2| := mul_comm _ _
      have hsum_num : 5 * (c + (p : ℝ) + 3) + 5 * (c + (q : ℝ) + 3) ≤
          12 * c + 8 * (p : ℝ) + 8 * (q : ℝ) + 32 := by
        linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)),
          (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
      have hstep : 5 * |u1| + 5 * |u2| ≤
          (12 * c + 8 * (p : ℝ) + 8 * (q : ℝ) + 32) / Real.sqrt (N : ℝ) := by
        have hmul : 5 * ((c + (p : ℝ) + 3) / Real.sqrt (N : ℝ)) +
            5 * ((c + (q : ℝ) + 3) / Real.sqrt (N : ℝ)) =
            (5 * (c + (p : ℝ) + 3) + 5 * (c + (q : ℝ) + 3)) / Real.sqrt (N : ℝ) := by ring
        have hdiv := div_le_div_of_nonneg_right hsum_num hsqN_pos.le
        linarith [mul_le_mul_of_nonneg_left hu1_b (by norm_num : (0 : ℝ) ≤ 5),
          mul_le_mul_of_nonneg_left hu2_b (by norm_num : (0 : ℝ) ≤ 5)]
      exact (abs_add_le _ _).trans (by linarith)
    have hdiv_eq : |S0 / (N : ℝ) - 2 * Real.sqrt 2| =
        |(S0 / (N : ℝ)) ^ 2 - 8| / (S0 / (N : ℝ) + 2 * Real.sqrt 2) := by
      have hpos : 0 < S0 / (N : ℝ) + 2 * Real.sqrt 2 := by linarith
      rw [← hfac, abs_mul, abs_of_pos hpos, mul_div_cancel_right₀ _ hpos.ne']
    rw [hdiv_eq, h1]
    calc |(2 - d_r + ((p : ℝ) + 3) * invN) ^ 2 +
          (2 - d_r + ((q : ℝ) + 3) * invN) ^ 2 - 8| / (S0 / (N : ℝ) + 2 * Real.sqrt 2)
        ≤ ((12 * c + 8 * (p : ℝ) + 8 * (q : ℝ) + 32) / Real.sqrt (N : ℝ)) / 4 :=
          (div_le_div_of_nonneg_right hsq_b (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hsum_ge4)
      _ = (3 * c + 2 * (p : ℝ) + 2 * (q : ℝ) + 8) / Real.sqrt (N : ℝ) := by ring
  have hsplit : (2 * S1 + S0) / (N : ℝ) - 4 * Real.sqrt 2 =
      2 * (S1 / (N : ℝ) - Real.sqrt 2) + (S0 / (N : ℝ) - 2 * Real.sqrt 2) := by ring
  rw [hsplit]
  have h1' : |2 * (S1 / (N : ℝ) - Real.sqrt 2)| ≤ (4 * c + 10) / Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_two]
    calc 2 * |S1 / (N : ℝ) - Real.sqrt 2|
        ≤ 2 * ((2 * c + 5) / Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hS1_d zero_le_two
      _ = (4 * c + 10) / Real.sqrt (N : ℝ) := by ring
  have hnum_le : (4 * c + 10) + (3 * c + 2 * (p : ℝ) + 2 * (q : ℝ) + 8) ≤
      7 * (c + (p : ℝ) + (q : ℝ) + 4) := by
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)), (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
  calc |2 * (S1 / (N : ℝ) - Real.sqrt 2) + (S0 / (N : ℝ) - 2 * Real.sqrt 2)|
      ≤ |2 * (S1 / (N : ℝ) - Real.sqrt 2)| + |S0 / (N : ℝ) - 2 * Real.sqrt 2| := abs_add_le _ _
    _ ≤ (4 * c + 10) / Real.sqrt (N : ℝ) +
        (3 * c + 2 * (p : ℝ) + 2 * (q : ℝ) + 8) / Real.sqrt (N : ℝ) := add_le_add h1' hS0_d
    _ = ((4 * c + 10) + (3 * c + 2 * (p : ℝ) + 2 * (q : ℝ) + 8)) / Real.sqrt (N : ℝ) := by ring
    _ ≤ 7 * (c + (p : ℝ) + (q : ℝ) + 4) / Real.sqrt (N : ℝ) :=
        div_le_div_of_nonneg_right hnum_le hsqN_pos.le

private lemma abs_sym_plus_num_err_le {c : ℝ} (hc : 0 ≤ c) (p q N : ℕ)
    (hN1 : 1 ≤ N) :
    let d_r : ℝ := (symDelta c N : ℝ) / (N : ℝ)
    let invN : ℝ := 1 / (N : ℝ)
    let num : ℝ := 2 * ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 -
      2 * (2 - d_r) * ((p : ℝ) + (q : ℝ) + 2) +
      (8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2) * invN
    let numS : ℝ := 2 * c ^ 2 - 4 * ((p : ℝ) + (q : ℝ) + 2)
    |num - numS| ≤ 3 * (c + (p : ℝ) + (q : ℝ) + 4) ^ 2 / Real.sqrt (N : ℝ) := by
  intro d_r invN num numS
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith only [hN1r]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hd_nn : 0 ≤ d_r := by dsimp only [d_r]; positivity
  have hinv_nn : 0 ≤ invN := by dsimp only [invN]; positivity
  have hd_le_csq : d_r ≤ c / Real.sqrt (N : ℝ) := by
    dsimp only [d_r]
    have hfl : (symDelta c N : ℝ) ≤ c * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_div_iff₀ hN_pos hsqN_pos]
    calc (symDelta c N : ℝ) * Real.sqrt (N : ℝ)
        ≤ (c * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right hfl hsqN_pos.le
      _ = c * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = c * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  have hinvN_le : invN ≤ 1 / Real.sqrt (N : ℝ) := by
    dsimp only [invN]; exact div_le_div_of_nonneg_left zero_le_one hsqN_pos hsqN_le_N
  set M : ℝ := c + (p : ℝ) + (q : ℝ) + 4
  have h1 : |((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2| ≤
      2 * c / Real.sqrt (N : ℝ) := by
    have hfl_le : (symDelta c N : ℝ) / Real.sqrt (N : ℝ) ≤ c := by
      rw [div_le_iff₀ hsqN_pos]; exact Nat.floor_le (by positivity)
    have hfl_ge : c - 1 / Real.sqrt (N : ℝ) ≤ (symDelta c N : ℝ) / Real.sqrt (N : ℝ) := by
      have hlt := Nat.lt_floor_add_one (c * Real.sqrt (N : ℝ))
      have hsub : c * Real.sqrt (N : ℝ) - 1 ≤ (symDelta c N : ℝ) := by
        dsimp only [symDelta]; linarith
      calc c - 1 / Real.sqrt (N : ℝ) = (c * Real.sqrt (N : ℝ) - 1) / Real.sqrt (N : ℝ) := by
            field_simp [hsqN_pos.ne']
        _ ≤ (symDelta c N : ℝ) / Real.sqrt (N : ℝ) :=
            div_le_div_of_nonneg_right hsub hsqN_pos.le
    have hdiff_le : |((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) - c| ≤ 1 / Real.sqrt (N : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum_le : |((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) + c| ≤ 2 * c := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hfac : ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2 =
        (((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) - c) *
          (((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) + c) := by ring
    rw [hfac, abs_mul]
    calc _ ≤ (1 / Real.sqrt (N : ℝ)) * (2 * c) :=
          mul_le_mul hdiff_le hsum_le (abs_nonneg _) (by positivity)
      _ = 2 * c / Real.sqrt (N : ℝ) := by ring
  have hrew : num - numS =
      2 * (((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2) +
      2 * d_r * ((p : ℝ) + (q : ℝ) + 2) +
      (8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2) * invN := by
    dsimp only [num, numS]; ring
  rw [hrew]
  have htri : |2 * (((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2) +
        2 * d_r * ((p : ℝ) + (q : ℝ) + 2) +
        (8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2) * invN| ≤
      |2 * (((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2)| +
        |2 * d_r * ((p : ℝ) + (q : ℝ) + 2)| +
        |(8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2) * invN| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ha : |2 * (((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2)| ≤
      4 * c / Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_two]
    calc 2 * |((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 - c ^ 2|
        ≤ 2 * (2 * c / Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = 4 * c / Real.sqrt (N : ℝ) := by ring
  have hb : |2 * d_r * ((p : ℝ) + (q : ℝ) + 2)| ≤
      2 * c * ((p : ℝ) + (q : ℝ) + 2) / Real.sqrt (N : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    calc 2 * d_r * ((p : ℝ) + (q : ℝ) + 2)
        ≤ 2 * (c / Real.sqrt (N : ℝ)) * ((p : ℝ) + (q : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_csq zero_le_two)
            (by positivity)
      _ = _ := by ring
  have hc3 : |(8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2) * invN| ≤
      (((p : ℝ) + 3) ^ 2 + ((q : ℝ) + 3) ^ 2) / Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hinv_nn]
    have hneg : 8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2 ≤ 0 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith only [hp0, hq0]
    have habs : |8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2| ≤
        ((p : ℝ) + 3) ^ 2 + ((q : ℝ) + 3) ^ 2 := by
      rw [abs_of_nonpos hneg]; linarith
    calc _ ≤ (((p : ℝ) + 3) ^ 2 + ((q : ℝ) + 3) ^ 2) * (1 / Real.sqrt (N : ℝ)) :=
          mul_le_mul habs hinvN_le hinv_nn (by positivity)
      _ = _ := by ring
  have hpoly : 4 * c + 2 * c * ((p : ℝ) + (q : ℝ) + 2) +
      (((p : ℝ) + 3) ^ 2 + ((q : ℝ) + 3) ^ 2) ≤ 3 * M ^ 2 := by
    dsimp only [M]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith only [hc, hp0, hq0]
  have hcomb : 4 * c / Real.sqrt (N : ℝ) +
      2 * c * ((p : ℝ) + (q : ℝ) + 2) / Real.sqrt (N : ℝ) +
      (((p : ℝ) + 3) ^ 2 + ((q : ℝ) + 3) ^ 2) / Real.sqrt (N : ℝ) ≤
      3 * M ^ 2 / Real.sqrt (N : ℝ) := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hpoly hsqN_pos.le
  linarith [htri, ha, hb, hc3, hcomb]

/-- **Explicit Shifted Symmetric-Angle Frequency Discrepancy Bound:**
Whenever `1 ≤ N`, `4 * symDelta c N ≤ N`, `4 * (p + q + 3) ≤ N`, and
`0 ≤ symLaplaceRatePlus L c p q`,
`|2 λ(N, K) - λ(N + K + p + 2, N + K + q + 2) - symLaplaceRatePlus L c p q| ≤`
`(2 * π / L) * (c + p + q + 4) ^ 3 / √N`. -/
lemma abs_sym_plus_freq_diff_sub_rate_le {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (p q N : ℕ)
    (hN1 : 1 ≤ N) (hΔ_le : 4 * symDelta c N ≤ N) (hpq_le : 4 * (p + q + 3) ≤ N)
    (hrate_nn : 0 ≤ symLaplaceRatePlus L c p q) :
    |2 * faceHarmFreq L N (symK c N) -
        faceHarmFreq L (N + symK c N + p + 2) (N + symK c N + q + 2) -
        symLaplaceRatePlus L c p q| ≤
      (2 * Real.pi / L) * (c + (p : ℝ) + (q : ℝ) + 4) ^ 3 / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hdN : symDelta c N ≤ N := by omega
  have hK_cast : (symK c N : ℝ) = (N : ℝ) - (symDelta c N : ℝ) := Nat.cast_sub hdN
  have hp_cast : ((N + symK c N + p + 2 : ℕ) : ℝ) =
      2 * (N : ℝ) - (symDelta c N : ℝ) + (p : ℝ) + 2 := by
    push_cast; rw [hK_cast]; ring
  have hq_cast : ((N + symK c N + q + 2 : ℕ) : ℝ) =
      2 * (N : ℝ) - (symDelta c N : ℝ) + (q : ℝ) + 2 := by
    push_cast; rw [hK_cast]; ring
  set S1 : ℝ := Real.sqrt (((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2)
  set S0 : ℝ := Real.sqrt ((((N + symK c N + p + 2 : ℕ) : ℝ) + 1) ^ 2 +
    (((N + symK c N + q + 2 : ℕ) : ℝ) + 1) ^ 2)
  have hS1_pos : 0 < S1 := Real.sqrt_pos.mpr (by positivity)
  have hS0_pos : 0 < S0 := Real.sqrt_pos.mpr (by positivity)
  set d_r : ℝ := (symDelta c N : ℝ) / (N : ℝ)
  set invN : ℝ := 1 / (N : ℝ)
  have hd_nn : 0 ≤ d_r := by dsimp only [d_r]; positivity
  have hinv_nn : 0 ≤ invN := by dsimp only [invN]; positivity
  have hd_le_q : d_r ≤ 1 / 4 := by
    dsimp only [d_r]; rw [div_le_iff₀ hN_pos]
    have : 4 * (symDelta c N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hΔ_le
    linarith
  have hd_le_csq : d_r ≤ c / Real.sqrt (N : ℝ) := by
    dsimp only [d_r]
    have hfl : (symDelta c N : ℝ) ≤ c * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_div_iff₀ hN_pos hsqN_pos]
    calc (symDelta c N : ℝ) * Real.sqrt (N : ℝ)
        ≤ (c * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right hfl hsqN_pos.le
      _ = c * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = c * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  have hinvN_le : invN ≤ 1 / Real.sqrt (N : ℝ) := by
    dsimp only [invN]; exact div_le_div_of_nonneg_left zero_le_one hsqN_pos hsqN_le_N
  have hinvN_le_12 : invN ≤ 1 / 12 := by
    dsimp only [invN]; rw [div_le_iff₀ hN_pos]
    have : (12 : ℝ) ≤ (N : ℝ) := by
      have : 12 ≤ N := by omega
      exact_mod_cast this
    linarith
  have hpq_r : ((p : ℝ) + (q : ℝ) + 3) ≤ (N : ℝ) / 4 := by
    have : 4 * ((p : ℝ) + (q : ℝ) + 3) ≤ (N : ℝ) := by exact_mod_cast hpq_le
    linarith
  set num : ℝ := 2 * ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 -
    2 * (2 - d_r) * ((p : ℝ) + (q : ℝ) + 2) +
    (8 - ((p : ℝ) + 3) ^ 2 - ((q : ℝ) + 3) ^ 2) * invN
  set den : ℝ := (2 * S1 + S0) / (N : ℝ)
  set numS : ℝ := 2 * c ^ 2 - 4 * ((p : ℝ) + (q : ℝ) + 2)
  set denS : ℝ := 4 * Real.sqrt 2
  have hratio_eq : 2 * faceHarmFreq L N (symK c N) -
        faceHarmFreq L (N + symK c N + p + 2) (N + symK c N + q + 2) =
      (Real.pi / L) * (num / den) := by
    have hnum_eq : num = ((2 * S1) ^ 2 - S0 ^ 2) / (N : ℝ) := by
      have hS1_sq : S1 ^ 2 = ((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hS0_sq : S0 ^ 2 = (((N + symK c N + p + 2 : ℕ) : ℝ) + 1) ^ 2 +
          (((N + symK c N + q + 2 : ℕ) : ℝ) + 1) ^ 2 := Real.sq_sqrt (by positivity)
      have hdsq : ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 =
          (symDelta c N : ℝ) ^ 2 / (N : ℝ) := by rw [div_pow, Real.sq_sqrt hN_pos.le]
      dsimp only [num, d_r, invN]
      rw [hdsq, mul_pow, hS1_sq, hS0_sq, hK_cast, hp_cast, hq_cast]
      field_simp [hN_pos.ne']; ring
    have h2S_ne : 2 * S1 + S0 ≠ 0 := by linarith
    have hdiff_eq : (2 * S1) ^ 2 - S0 ^ 2 = (2 * S1 - S0) * (2 * S1 + S0) := by ring
    unfold faceHarmFreq
    rw [hnum_eq, div_div_div_cancel_right₀ hN_pos.ne', hdiff_eq, mul_div_cancel_right₀ _ h2S_ne]
    dsimp only [S1, S0]; ring
  have hrate_eq : symLaplaceRatePlus L c p q = (Real.pi / L) * (numS / denS) := by
    unfold symLaplaceRatePlus; dsimp only [numS, denS]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2]; ring
  have hnumS_nn : 0 ≤ numS := by
    rw [hrate_eq] at hrate_nn
    have h1 : 0 < Real.pi / L := by positivity
    have h2 : 0 < denS := by dsimp only [denS]; positivity
    have hdiv : 0 ≤ numS / denS := nonneg_of_mul_nonneg_right hrate_nn h1
    exact (div_nonneg_iff.mp hdiv).elim (fun h => h.1) (fun h => by linarith)
  have hS1_ge : (N : ℝ) ≤ S1 := by
    have h : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg ((symK c N : ℝ) + 1)]
    exact (Real.sqrt_sq hN_pos.le).symm.trans_le (Real.sqrt_le_sqrt h)
  have hS0_ge : 2 * (N : ℝ) ≤ S0 := by
    have hd : (symDelta c N : ℝ) ≤ (N : ℝ) / 4 := by
      have : 4 * (symDelta c N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hΔ_le
      linarith
    have ha : (7 / 4 : ℝ) * (N : ℝ) ≤ ((N + symK c N + p + 2 : ℕ) : ℝ) + 1 := by
      rw [hp_cast]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
    have hb : (7 / 4 : ℝ) * (N : ℝ) ≤ ((N + symK c N + q + 2 : ℕ) : ℝ) + 1 := by
      rw [hq_cast]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    have hsq : (2 * (N : ℝ)) ^ 2 ≤ (((N + symK c N + p + 2 : ℕ) : ℝ) + 1) ^ 2 +
        (((N + symK c N + q + 2 : ℕ) : ℝ) + 1) ^ 2 := by
      have ha2 := pow_le_pow_left₀ (by positivity) ha 2
      have hb2 := pow_le_pow_left₀ (by positivity) hb 2
      nlinarith
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hden_ge4 : 4 ≤ den := by
    dsimp only [den]; rw [le_div_iff₀ hN_pos]; linarith
  have hden_pos : 0 < den := by linarith
  have hdenS_ge4 : 4 ≤ denS := by
    dsimp only [denS]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    linarith
  have hdenS_le6 : denS ≤ 6 := by
    dsimp only [denS]
    have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hdenS_pos : 0 < denS := by linarith
  set M : ℝ := c + (p : ℝ) + (q : ℝ) + 4
  have hM_ge4 : 4 ≤ M := by
    dsimp only [M]
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)), (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
  have hnumS_le : numS ≤ 2 * M ^ 2 := by
    dsimp only [numS, M]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith only [hc, hp0, hq0]
  -- Bound `|num - numS| ≤ 3 * M ^ 2 / √N`:
  have hnum_err : |num - numS| ≤ 3 * M ^ 2 / Real.sqrt (N : ℝ) := by
    dsimp only [num, numS, M, d_r, invN]
    exact abs_sym_plus_num_err_le hc p q N hN1
  -- Bound `|den - denS| ≤ 7 * M / √N`:
  have hden_err : |den - denS| ≤ 7 * M / Real.sqrt (N : ℝ) := by
    dsimp only [den, denS, M, S1, S0]
    exact abs_sym_plus_den_err_le hc p q N hN1 hΔ_le hpq_le
  -- Combine `|num / den - numS / denS| ≤ 2 * M ^ 3 / √N`:
  rw [hratio_eq, hrate_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / L)]
  have hquot : |num / den - numS / denS| ≤ 2 * M ^ 3 / Real.sqrt (N : ℝ) := by
    have hsub_eq : num / den - numS / denS =
        ((num - numS) * denS + numS * (denS - den)) / (den * denS) := by
      field_simp [hden_pos.ne', hdenS_pos.ne']; ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hden_pos hdenS_pos)]
    have hnum_b : |(num - numS) * denS + numS * (denS - den)| ≤
        32 * M ^ 3 / Real.sqrt (N : ℝ) := by
      have ha : |(num - numS) * denS| ≤ 18 * M ^ 2 / Real.sqrt (N : ℝ) := by
        rw [abs_mul, abs_of_pos hdenS_pos]
        have h3M2_nn : 0 ≤ 3 * M ^ 2 / Real.sqrt (N : ℝ) :=
          div_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hsqN_pos.le
        calc |num - numS| * denS ≤ (3 * M ^ 2 / Real.sqrt (N : ℝ)) * 6 :=
              mul_le_mul hnum_err hdenS_le6 hdenS_pos.le h3M2_nn
          _ = 18 * M ^ 2 / Real.sqrt (N : ℝ) := by ring
      have hb : |numS * (denS - den)| ≤ 14 * M ^ 3 / Real.sqrt (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg hnumS_nn, abs_sub_comm]
        have h2M2_nn : 0 ≤ 2 * M ^ 2 := mul_nonneg zero_le_two (sq_nonneg M)
        calc numS * |den - denS| ≤ (2 * M ^ 2) * (7 * M / Real.sqrt (N : ℝ)) :=
              mul_le_mul hnumS_le hden_err (abs_nonneg _) h2M2_nn
          _ = 14 * M ^ 3 / Real.sqrt (N : ℝ) := by ring
      have hpoly : 18 * M ^ 2 + 14 * M ^ 3 ≤ 32 * M ^ 3 := by
        have hM1 : 1 ≤ M := by linarith only [hM_ge4]
        nlinarith only [hM1, sq_nonneg M]
      calc |(num - numS) * denS + numS * (denS - den)|
          ≤ |(num - numS) * denS| + |numS * (denS - den)| := abs_add_le _ _
        _ ≤ 18 * M ^ 2 / Real.sqrt (N : ℝ) + 14 * M ^ 3 / Real.sqrt (N : ℝ) := add_le_add ha hb
        _ = (18 * M ^ 2 + 14 * M ^ 3) / Real.sqrt (N : ℝ) := by ring
        _ ≤ 32 * M ^ 3 / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right hpoly hsqN_pos.le
    have hdd : 16 ≤ den * denS := by nlinarith only [hden_ge4, hdenS_ge4]
    have h32M3_nn : 0 ≤ 32 * M ^ 3 / Real.sqrt (N : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hM_ge4]) 3)) hsqN_pos.le
    calc |(num - numS) * denS + numS * (denS - den)| / (den * denS)
        ≤ (32 * M ^ 3 / Real.sqrt (N : ℝ)) / 16 :=
          (div_le_div_of_nonneg_right hnum_b (mul_pos hden_pos hdenS_pos).le).trans
            (div_le_div_of_nonneg_left h32M3_nn (by norm_num) hdd)
      _ = 2 * M ^ 3 / Real.sqrt (N : ℝ) := by ring
  calc (Real.pi / L) * |num / den - numS / denS|
      ≤ (Real.pi / L) * (2 * M ^ 3 / Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = (2 * Real.pi / L) * M ^ 3 / Real.sqrt (N : ℝ) := by ring

/-- Explicit linearization constant for disjoint opposite-face `F_+ × F_-` higher-order
linearization at order `k` with `ε = c₀ * δ ^ (1 / (k + 1)) / B ^ 2`. -/
noncomputable def disjointLinConst (L M_a : ℝ) (N k : ℕ) : ℝ :=
  let c₀ : ℝ := min 1 (polySemilinearRadius L M_a N / ((k : ℝ) + 1))
  2 * ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
    ((1 / c₀ ^ k) * (16 * Real.sqrt (L ^ 3) / L) +
      L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))

lemma disjointLinConst_nonneg {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N k : ℕ) :
    0 ≤ disjointLinConst L M_a N k := by
  unfold disjointLinConst
  have hc₀ : 0 < min 1 (polySemilinearRadius L M_a N / ((k : ℝ) + 1)) :=
    lt_min zero_lt_one (div_pos (polySemilinearRadius_pos hMa N) (by positivity))
  have hpe : 0 ≤ polyErrConst L M_a N := polyErrConst_nonneg hMa N
  positivity

lemma faceHarmFreq_comm (L : ℝ) (a b : ℕ) : faceHarmFreq L a b = faceHarmFreq L b a := by
  unfold faceHarmFreq; rw [add_comm]

lemma faceHarmFreq_zero_zero_le {L : ℝ} (hL : 0 < L) (a b : ℕ) :
    faceHarmFreq L 0 0 ≤ faceHarmFreq L a b := by
  unfold faceHarmFreq
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have ha : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))]
  have hb : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]
  have ha2 := pow_le_pow_left₀ zero_le_one ha 2
  have hb2 := pow_le_pow_left₀ zero_le_one hb 2
  simp only [Nat.cast_zero, zero_add]
  linarith

lemma abs_topFaceHarm_le {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) {x : R3} (hx : x ∈ closedBox3 L) :
    |topFaceHarm L n₁ n₂ x| ≤ (2 / L) * Real.exp (faceHarmFreq L n₁ n₂ * L) := by
  unfold topFaceHarm
  have h0 : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := dfs_mem_closedBox3_coord hx 0
  have hlam : 0 < faceHarmFreq L n₁ n₂ := faceHarmFreq_pos hL n₁ n₂
  have hs0 : 0 ≤ faceHarmFreq L n₁ n₂ * (x 0 + L / 2) := mul_nonneg hlam.le (by linarith)
  have hsL : faceHarmFreq L n₁ n₂ * (x 0 + L / 2) ≤ faceHarmFreq L n₁ n₂ * L :=
    mul_le_mul_of_nonneg_left (by linarith) hlam.le
  have hsinh : |Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2))| ≤
      Real.exp (faceHarmFreq L n₁ n₂ * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hs0), Real.sinh_eq]
    have h1 : Real.exp (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) ≤
        Real.exp (faceHarmFreq L n₁ n₂ * L) := Real.exp_le_exp.mpr hsL
    have h2 : 0 < Real.exp (-(faceHarmFreq L n₁ n₂ * (x 0 + L / 2))) := Real.exp_pos _
    have h3 : 0 < Real.exp (faceHarmFreq L n₁ n₂ * L) := Real.exp_pos _
    linarith
  have hd1 : |dirSine1D L n₁ (x 1)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hd2 : |dirSine1D L n₂ (x 2)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  rw [abs_mul, abs_mul]
  calc |Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2))| * |dirSine1D L n₁ (x 1)| *
        |dirSine1D L n₂ (x 2)|
      ≤ Real.exp (faceHarmFreq L n₁ n₂ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul hsinh hd1 (abs_nonneg _) (Real.exp_pos _).le)
          hd2 (abs_nonneg _) (by positivity)
    _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (faceHarmFreq L n₁ n₂ * L) := by ring
    _ = (2 / L) * Real.exp (faceHarmFreq L n₁ n₂ * L) := by rw [Real.mul_self_sqrt (by positivity)]

lemma abs_botFaceHarm_le {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) {x : R3} (hx : x ∈ closedBox3 L) :
    |botFaceHarm L m₁ m₂ x| ≤ (2 / L) * Real.exp (faceHarmFreq L m₁ m₂ * L) := by
  unfold botFaceHarm
  have h0 : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := dfs_mem_closedBox3_coord hx 0
  have hlam : 0 < faceHarmFreq L m₁ m₂ := faceHarmFreq_pos hL m₁ m₂
  have hs0 : 0 ≤ faceHarmFreq L m₁ m₂ * (L / 2 - x 0) := mul_nonneg hlam.le (by linarith)
  have hsL : faceHarmFreq L m₁ m₂ * (L / 2 - x 0) ≤ faceHarmFreq L m₁ m₂ * L :=
    mul_le_mul_of_nonneg_left (by linarith) hlam.le
  have hsinh : |Real.sinh (faceHarmFreq L m₁ m₂ * (L / 2 - x 0))| ≤
      Real.exp (faceHarmFreq L m₁ m₂ * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hs0), Real.sinh_eq]
    have h1 : Real.exp (faceHarmFreq L m₁ m₂ * (L / 2 - x 0)) ≤
        Real.exp (faceHarmFreq L m₁ m₂ * L) := Real.exp_le_exp.mpr hsL
    have h2 : 0 < Real.exp (-(faceHarmFreq L m₁ m₂ * (L / 2 - x 0))) := Real.exp_pos _
    have h3 : 0 < Real.exp (faceHarmFreq L m₁ m₂ * L) := Real.exp_pos _
    linarith
  have hd1 : |dirSine1D L m₁ (x 1)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hd2 : |dirSine1D L m₂ (x 2)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  rw [abs_mul, abs_mul]
  calc |Real.sinh (faceHarmFreq L m₁ m₂ * (L / 2 - x 0))| * |dirSine1D L m₁ (x 1)| *
        |dirSine1D L m₂ (x 2)|
      ≤ Real.exp (faceHarmFreq L m₁ m₂ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul hsinh hd1 (abs_nonneg _) (Real.exp_pos _).le)
          hd2 (abs_nonneg _) (by positivity)
    _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (faceHarmFreq L m₁ m₂ * L) := by ring
    _ = (2 / L) * Real.exp (faceHarmFreq L m₁ m₂ * L) := by rw [Real.mul_self_sqrt (by positivity)]

/-- **Disjoint Single-Face Quantitative Higher-Order Linearization Bound:**
Given a noisy disjoint opposite-face `F_+ × F_-` weak `H¹` DtN discrepancy `≤ δ * ‖h‖_{H¹}`
(`0 < δ ≤ 1`), rescaling `f₀ = 8 exp(-λ₀ L) * botFaceHarm L m₁ m₂` cancels `exp(±λ₀ L)` in
`‖f₀‖_{H¹}`, yielding a purely polynomial factor `(1 + λ₀)` and explicit `B^{2k} * δ^{1/(k+1)}`
control on the rescaled multilinear integral. -/
lemma disjointFace_multilinear_bound_of_DtN
    {L M_a δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_disjoint : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (n₁ n₂ m₁ m₂ : ℕ) :
    |8 * Real.exp (-faceHarmFreq L m₁ m₂ * L) *
      ∫ x in boxSetND b3 L, ((a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)) *
        topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x| ≤
      disjointLinConst L M_a N k * (1 + faceHarmFreq L m₁ m₂) *
        (max 1 (16 / L) * Real.exp (faceHarmFreq L n₁ n₂ * L)) ^ (2 * k) *
        δ ^ (1 / ((k : ℝ) + 1)) := by
  set lam1 : ℝ := faceHarmFreq L n₁ n₂
  set lam0 : ℝ := faceHarmFreq L m₁ m₂
  have hlam1_pos : 0 < lam1 := faceHarmFreq_pos hL n₁ n₂
  have hlam0_pos : 0 < lam0 := faceHarmFreq_pos hL m₁ m₂
  set α : ℝ := 8 * Real.exp (-lam0 * L)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set B : ℝ := max 1 (16 / L) * Real.exp (lam1 * L)
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) ≤ max 1 (16 / L) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ Real.exp (lam1 * L) := Real.one_le_exp (by positivity)
    nlinarith
  have hB_pos : 0 < B := by linarith
  set c₀ : ℝ := min 1 (polySemilinearRadius L M_a N / ((k : ℝ) + 1))
  have hc₀_pos : 0 < c₀ :=
    lt_min zero_lt_one (div_pos (polySemilinearRadius_pos hMa N) (by positivity))
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀_le_r : c₀ ≤ polySemilinearRadius L M_a N / ((k : ℝ) + 1) := min_le_right _ _
  set ε : ℝ := c₀ * δ ^ (1 / ((k : ℝ) + 1)) / B ^ 2
  have hδr_pos : 0 < δ ^ (1 / ((k : ℝ) + 1)) := Real.rpow_pos_of_pos hδ_pos _
  have hδr_le1 : δ ^ (1 / ((k : ℝ) + 1)) ≤ 1 :=
    Real.rpow_le_one hδ_pos.le hδ_le1 (by positivity)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hsmall_eps : ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hc₀k : c₀ * (k : ℝ) ≤ polySemilinearRadius L M_a N := by
      calc c₀ * (k : ℝ) ≤ (polySemilinearRadius L M_a N / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
            mul_le_mul hc₀_le_r hk_le (Nat.cast_nonneg k)
              (div_nonneg (polySemilinearRadius_pos hMa N).le (by positivity))
        _ = polySemilinearRadius L M_a N := div_mul_cancel₀ _ (by positivity)
    have hBinv : δ ^ (1 / ((k : ℝ) + 1)) / B ≤ 1 :=
      (div_le_one hB_pos).mpr (hδr_le1.trans hB_ge1)
    have hrew : ε * (k : ℝ) * B = (c₀ * (k : ℝ)) * (δ ^ (1 / ((k : ℝ) + 1)) / B) := by
      dsimp only [ε]; field_simp [hB_pos.ne']
    rw [hrew]
    calc (c₀ * (k : ℝ)) * (δ ^ (1 / ((k : ℝ) + 1)) / B)
        ≤ (c₀ * (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left hBinv (by positivity)
      _ = c₀ * (k : ℝ) := mul_one _
      _ ≤ polySemilinearRadius L M_a N := hc₀k
  set f₀ : R3 → ℝ := α • botFaceHarm L m₁ m₂
  have hf₀_cd : ContDiff ℝ 2 f₀ := (contDiff_botFaceHarm L m₁ m₂).const_smul α
  have hf₀_harm : ∀ x ∈ closedBox3 L, laplacianR f₀ x = 0 := fun x _ => by
    have hdir : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j f₀) x =
        α * dirDerivR b3 j (dirDerivR b3 j (botFaceHarm L m₁ m₂)) x := fun j => by
      have hd1 : dirDerivR b3 j f₀ = fun y => α * dirDerivR b3 j (botFaceHarm L m₁ m₂) y := by
        ext y; unfold dirDerivR
        have hfd : HasFDerivAt f₀ (α • fderiv ℝ (botFaceHarm L m₁ m₂) y) y :=
          (((contDiff_botFaceHarm L m₁ m₂).differentiable (by norm_num) y).hasFDerivAt).const_smul α
        rw [hfd.fderiv]; rfl
      rw [hd1]
      have hd1_c : ContDiff ℝ 1 (dirDerivR b3 j (botFaceHarm L m₁ m₂)) := by
        unfold dirDerivR
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
          ((contDiff_botFaceHarm L m₁ m₂).fderiv_right (by norm_num))
      unfold dirDerivR
      have hfd2 : HasFDerivAt (fun y => α * fderiv ℝ (botFaceHarm L m₁ m₂) y (b3 j))
          (α • fderiv ℝ (fun y => fderiv ℝ (botFaceHarm L m₁ m₂) y (b3 j)) x) x :=
        ((hd1_c.differentiable (by norm_num) x).hasFDerivAt).const_mul α
      rw [hfd2.fderiv]; rfl
    unfold laplacianR
    simp_rw [hdir, ← Finset.mul_sum]
    have h0 := laplacianR_botFaceHarm_eq_zero L m₁ m₂ x
    unfold laplacianR at h0
    rw [h0, mul_zero]
  have hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B := fun x hx => by
    dsimp only [f₀, α, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.exp (-lam0 * L))]
    have hb := abs_botFaceHarm_le hL m₁ m₂ hx
    have hmul : 8 * Real.exp (-lam0 * L) * ((2 / L) * Real.exp (lam0 * L)) = 16 / L := by
      have hexp : Real.exp (-lam0 * L) * Real.exp (lam0 * L) = 1 := by
        rw [← Real.exp_add]; simp
      calc 8 * Real.exp (-lam0 * L) * ((2 / L) * Real.exp (lam0 * L))
          = (16 / L) * (Real.exp (-lam0 * L) * Real.exp (lam0 * L)) := by ring
        _ = 16 / L := by rw [hexp, mul_one]
    have hle16 : 16 / L ≤ B := by
      dsimp only [B]
      have h1 : 16 / L ≤ max 1 (16 / L) := le_max_right _ _
      have h2 : 1 ≤ Real.exp (lam1 * L) := Real.one_le_exp (by positivity)
      nlinarith
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (hmul.le.trans hle16)
  have hf₀_bot : VanishesOffBotFace L f₀ := fun x hx => by
    dsimp only [f₀, Pi.smul_apply, smul_eq_mul]
    rw [botFaceHarm_vanishesOffBotFace hL m₁ m₂ x hx, mul_zero]
  have hnorm_f₀ : ‖embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))‖ ≤
      (16 * Real.sqrt (L ^ 3) / L) * (1 + 2 * lam0) := by
    have heq : embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)) =
        α • embH1 L hL (botFaceHarm L m₁ m₂)
          ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num)) :=
      embH1_smul hL α ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num))
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    have hnb := norm_embH1_botFaceHarm_le hL m₁ m₂
    have hexp : Real.exp (-lam0 * L) * Real.exp (lam0 * L) = 1 := by
      rw [← Real.exp_add]; simp
    calc α * ‖embH1 L hL (botFaceHarm L m₁ m₂)
            ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num))‖
        ≤ α * (Real.sqrt (L ^ 3) * (2 / L) * (1 + 2 * lam0) * Real.exp (lam0 * L)) :=
          mul_le_mul_of_nonneg_left hnb hα_pos.le
      _ = (16 * Real.sqrt (L ^ 3) / L) * (1 + 2 * lam0) *
            (Real.exp (-lam0 * L) * Real.exp (lam0 * L)) := by dsimp only [α]; ring
      _ = (16 * Real.sqrt (L ^ 3) / L) * (1 + 2 * lam0) := by rw [hexp, mul_one]
  set f : Fin k → R3 → ℝ := fun i =>
    if i.1 = 0 then topFaceHarm L n₁ n₂
    else if i.1 = 1 then topFaceHarm L n₂ n₁
    else topFaceHarm L 0 0
  have hf_cd : ∀ i : Fin k, ContDiff ℝ 2 (f i) := fun i => by
    dsimp only [f]; split_ifs <;> exact contDiff_topFaceHarm L _ _
  have hf_harm : ∀ i : Fin k, ∀ x ∈ closedBox3 L, laplacianR (f i) x = 0 := fun i x _ => by
    dsimp only [f]; split_ifs <;> exact laplacianR_topFaceHarm_eq_zero L _ _ x
  have hf_b : ∀ i : Fin k, ∀ x ∈ closedBox3 L, |f i x| ≤ B := fun i x hx => by
    have h2le16 : (2 / L) ≤ max 1 (16 / L) :=
      (div_le_div_of_nonneg_right (by norm_num) hL.le).trans (le_max_right _ _)
    dsimp only [f]
    split_ifs with h0 h1
    · exact (abs_topFaceHarm_le hL n₁ n₂ hx).trans
        (mul_le_mul_of_nonneg_right h2le16 (Real.exp_pos _).le)
    · have hb := abs_topFaceHarm_le hL n₂ n₁ hx
      rw [faceHarmFreq_comm] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right h2le16 (Real.exp_pos _).le)
    · have hb := abs_topFaceHarm_le hL 0 0 hx
      have hle : Real.exp (faceHarmFreq L 0 0 * L) ≤ Real.exp (lam1 * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (faceHarmFreq_zero_zero_le hL n₁ n₂) hL.le)
      exact hb.trans (mul_le_mul h2le16 hle (Real.exp_pos _).le (by positivity))
  have hf_top : ∀ i : Fin k, VanishesOffTopFace L (f i) := fun i x hx => by
    dsimp only [f]; split_ifs <;> exact topFaceHarm_vanishesOffTopFace hL _ _ x hx
  set δ' : ℝ := δ * ((16 * Real.sqrt (L ^ 3) / L) * (1 + 2 * lam0))
  have hδ'_nn : 0 ≤ δ' := by dsimp only [δ']; positivity
  have hlin := poly_semilinear_higher_order_linearization_bound hL hMa hB_pos.le hε_pos hδ'_nn
    hk2 hkN ha_c hb_c ha_b hb_b hagree hf₀_cd hf₀_harm hf₀_b hf_cd hf_harm hf_b hsmall_eps
    (fun S => by
      dsimp only
      have hgS_top : VanishesOffTopFace L (fun x => ε * ∑ i ∈ S, f i x) := fun x hx => by
        dsimp only; rw [Finset.sum_eq_zero (fun i _ => hf_top i x hx), mul_zero]
      exact (hDtN_disjoint _ f₀ _ hf₀_cd hgS_top hf₀_bot _).trans
        (mul_le_mul_of_nonneg_left hnorm_f₀ hδ_pos.le))
  have hprod_eq : ∀ x : R3, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x =
      α * (((a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)) *
        topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x) := fun x => by
    have hi0 : (⟨0, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    have hi1 : (⟨1, by omega⟩ : Fin k) ∈ (Finset.univ.erase ⟨0, by omega⟩) := by
      rw [Finset.mem_erase]; exact ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    have hpf : ∏ i : Fin k, f i x =
        topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * (topFaceHarm L 0 0 x) ^ (k - 2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => f i x) hi0,
        ← Finset.mul_prod_erase _ (fun i => f i x) hi1]
      have hf0v : f ⟨0, by omega⟩ x = topFaceHarm L n₁ n₂ x := by dsimp only [f]; simp
      have hf1v : f ⟨1, by omega⟩ x = topFaceHarm L n₂ n₁ x := by dsimp only [f]; simp
      have hrest : ∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, f i x =
          (topFaceHarm L 0 0 x) ^ (k - 2) := by
        have hcongr : ∀ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).erase ⟨1, by omega⟩,
            f i x = topFaceHarm L 0 0 x := fun i hi => by
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          have hne1 : i.1 ≠ 1 := fun h => hi.1 (Fin.ext h)
          have hne0 : i.1 ≠ 0 := fun h => hi.2.1 (Fin.ext h)
          dsimp only [f]; simp [hne0, hne1]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem hi0, Finset.card_univ,
          Fintype.card_fin]
        omega
      rw [hf0v, hf1v, hrest]; ring
    rw [hpf]
    dsimp only [f₀, Pi.smul_apply, smul_eq_mul]; ring
  have hlhs_eq : ∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x =
      α * ∫ x in boxSetND b3 L, ((a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)) *
        topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x := by
    rw [← integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
  rw [hlhs_eq] at hlin
  have hpow_δ : δ / (δ ^ (1 / ((k : ℝ) + 1))) ^ k = δ ^ (1 / ((k : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
    have h1 : δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
    conv_lhs => arg 1; rw [h1]
    rw [← Real.rpow_sub hδ_pos]
    congr 1
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hterm1 : ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * δ' ≤
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / c₀ ^ k) * (16 * Real.sqrt (L ^ 3) / L) *
        (1 + 2 * lam0) * B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) := by
    have hεk : ε ^ k = c₀ ^ k * (δ ^ (1 / ((k : ℝ) + 1))) ^ k / B ^ (2 * k) := by
      dsimp only [ε]; rw [div_pow, mul_pow, ← pow_mul]
    have hc₀k_ne : c₀ ^ k ≠ 0 := pow_ne_zero k hc₀_pos.ne'
    have hδk_ne : (δ ^ (1 / ((k : ℝ) + 1))) ^ k ≠ 0 := pow_ne_zero k hδr_pos.ne'
    have hBk_ne : B ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hB_pos.ne'
    have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcalc : ((2 : ℝ) ^ k / ((k.factorial : ℝ) * ε ^ k)) * δ' =
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / c₀ ^ k) * (16 * Real.sqrt (L ^ 3) / L) *
          (1 + 2 * lam0) * B ^ (2 * k) * (δ / (δ ^ (1 / ((k : ℝ) + 1))) ^ k) := by
      rw [hεk]; dsimp only [δ']
      field_simp [hc₀k_ne, hδk_ne, hBk_ne, hfact_ne]
    rw [hcalc, hpow_δ]
  have hterm2 : ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε ≤
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
        B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) := by
    have hpe : 0 ≤ polyErrConst L M_a N := polyErrConst_nonneg hMa N
    have hBk : B ^ k ≤ B ^ (2 * k) := pow_le_pow_right₀ hB_ge1 (by omega)
    have hrew : ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε =
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
          c₀ * B ^ k * δ ^ (1 / ((k : ℝ) + 1)) := by
      dsimp only [ε]
      rw [mul_pow, pow_succ, pow_two]
      field_simp [hB_pos.ne']; ring
    rw [hrew]
    have hcB : c₀ * B ^ k ≤ B ^ (2 * k) := by
      calc c₀ * B ^ k ≤ 1 * B ^ k := mul_le_mul_of_nonneg_right hc₀_le1 (by positivity)
        _ = B ^ k := one_mul _
        _ ≤ B ^ (2 * k) := hBk
    have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) := by positivity
    calc ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
            c₀ * B ^ k * δ ^ (1 / ((k : ℝ) + 1))
        = (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))) *
            (c₀ * B ^ k) * δ ^ (1 / ((k : ℝ) + 1)) := by ring
      _ ≤ (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1))) *
            B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcB hcoeff_nn) hδr_pos.le
  have h12 : 1 + 2 * lam0 ≤ 2 * (1 + lam0) := by linarith
  have h1le : (1 : ℝ) ≤ 2 * (1 + lam0) := by linarith
  have hsum_le : ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / c₀ ^ k) * (16 * Real.sqrt (L ^ 3) / L) *
        (1 + 2 * lam0) * B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) +
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
        B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) ≤
      disjointLinConst L M_a N k * (1 + lam0) * B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) := by
    have hpe : 0 ≤ polyErrConst L M_a N := polyErrConst_nonneg hMa N
    unfold disjointLinConst
    dsimp only
    have hA_nn : 0 ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (1 / c₀ ^ k) *
        (16 * Real.sqrt (L ^ 3) / L) * B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) := by positivity
    have hC_nn : 0 ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        (L ^ 3 * polyErrConst L M_a N * (2 * (k : ℝ)) ^ (k + 1)) *
        B ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h12 hA_nn, mul_le_mul_of_nonneg_left h1le hC_nn]
  exact hlin.trans ((add_le_add hterm1 hterm2).trans hsum_le)

private lemma dfs_dirDerivR_mul_coord0 {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {j : Fin 3} (hj : j ≠ 0) (x : R3) :
    dirDerivR b3 j (fun y => W y * φ (y 0)) x = dirDerivR b3 j W x * φ (x 0) := by
  have hprod : ContDiff ℝ 1 (fun y : R3 => W y * φ (y 0)) :=
    hW.mul (hφ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  have hline : ∀ (f : R3 → ℝ), ContDiff ℝ 1 f →
      dirDerivR b3 j f x = deriv (fun t : ℝ => f (x + t • b3 j)) 0 := fun f hf => by
    have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have hfd0 : HasFDerivAt f (fderiv ℝ f (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
      simpa using (hf.differentiable (by norm_num) x).hasFDerivAt
    have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hl
    unfold dirDerivR
    simpa [Function.comp_def] using hfd.deriv.symm
  rw [hline _ hprod, hline _ hW]
  have h0_const : ∀ t : ℝ, (x + t • b3 j) 0 = x 0 := fun t => by
    have hne : (0 : Fin 3) ≠ j := hj.symm
    simp [b3, EuclideanSpace.basisFun_apply, hne]
  have hfun : (fun t : ℝ => W (x + t • b3 j) * φ ((x + t • b3 j) 0)) =
      fun t => W (x + t • b3 j) * φ (x 0) := funext fun t => by rw [h0_const t]
  rw [hfun, deriv_mul_const_field]

/-- **Quantitative Disjoint-Face Laplace Moment Bound (`r = 1 + n`, independent of `(p, q)`):**
Converts a single disjoint opposite-face rescaled multilinear bound `E_data` at symmetric-angle
indices `(N_idx, symK c N_idx; N_idx + K + p + 2, N_idx + K + q + 2)` into an explicit upper
bound on `|∫_{Q_L} W(x) exp((1 + n) (x 0 + L / 2)) dirSine1D L p (x 1) dirSine1D L q (x 2)|`. -/
lemma disjointFace_laplace_moment_bound
    {L M_W M_dW E_data : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW)
    {W : R3 → ℝ} (hW_cd : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW1_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 W x| ≤ M_dW)
    (hdW2_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 W x| ≤ M_dW)
    (p q n N_idx : ℕ) (hN1 : 1 ≤ N_idx)
    (hΔ_le : 4 * symDelta (symRateParam L p q n) N_idx ≤ N_idx)
    (hpq_le : 4 * (p + q + 3) ≤ N_idx)
    (hfreq_le : (2 * Real.pi / L) *
      (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3 ≤ Real.sqrt (N_idx : ℝ))
    (hI_N : |8 * Real.exp (-faceHarmFreq L
        (N_idx + symK (symRateParam L p q n) N_idx + p + 2)
        (N_idx + symK (symRateParam L p q n) N_idx + q + 2) * L) *
      ∫ x in boxSetND b3 L, W x *
        topFaceHarm L N_idx (symK (symRateParam L p q n) N_idx) x *
        topFaceHarm L (symK (symRateParam L p q n) N_idx) N_idx x *
        botFaceHarm L (N_idx + symK (symRateParam L p q n) N_idx + p + 2)
          (N_idx + symK (symRateParam L p q n) N_idx + q + 2) x| ≤ E_data) :
    |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
      4 * L ^ 2 * E_data +
        (64 * Real.pi * L ^ 2 * M_W *
            (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
          (112 * L ^ 2 / Real.pi) * M_W +
          (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW)) *
        Real.exp (((n : ℝ) + 2) * L) / Real.sqrt (N_idx : ℝ) := by
  set c : ℝ := symRateParam L p q n
  set K : ℕ := symK c N_idx
  set d_p : ℕ := N_idx + K + p + 2
  set d_q : ℕ := N_idx + K + q + 2
  set lam1 : ℝ := faceHarmFreq L N_idx K
  set lam0 : ℝ := faceHarmFreq L d_p d_q
  set r : ℝ := 1 + (n : ℝ)
  set R : ℝ := (n : ℝ) + 2
  set G : R3 → ℝ := fun x => W x * Real.exp (r * (x 0 + L / 2))
  have hc_nn : 0 ≤ c := symRateParam_nonneg L p q n
  have hrate_eq : symLaplaceRatePlus L c p q = r := symLaplaceRatePlus_symRateParam hL p q n
  have hrate_nn : 0 ≤ symLaplaceRatePlus L c p q := by rw [hrate_eq]; dsimp only [r]; positivity
  have hlam1_pos : 0 < lam1 := faceHarmFreq_pos hL N_idx K
  have hlam0_pos : 0 < lam0 := faceHarmFreq_pos hL d_p d_q
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hK_ge : 3 * N_idx ≤ 4 * K := by dsimp only [K, symK]; omega
  -- Frequency error bound:
  have hfreq_err : |2 * lam1 - lam0 - r| ≤
      (2 * Real.pi / L) * (c + (p : ℝ) + (q : ℝ) + 4) ^ 3 / Real.sqrt (N_idx : ℝ) := by
    rw [← hrate_eq]
    exact abs_sym_plus_freq_diff_sub_rate_le hL hc_nn p q N_idx hN1 hΔ_le hpq_le hrate_nn
  have hfreq_le1 : |2 * lam1 - lam0 - r| ≤ 1 :=
    hfreq_err.trans ((div_le_one hsqN_pos).mpr hfreq_le)
  have hd_le_R : 2 * lam1 - lam0 ≤ R := by
    have := (abs_le.mp hfreq_le1).2
    dsimp only [r, R] at this ⊢; linarith
  have hM_le : c + (p : ℝ) + (q : ℝ) + 4 ≤ 2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6 := by
    linarith [symRateParam_le hL p q n]
  -- Lower bound `lam0 ≥ (2 * π / L) * √N_idx`:
  have hlam0_ge : (2 * Real.pi / L) * Real.sqrt (N_idx : ℝ) ≤ lam0 := by
    have hdN : symDelta c N_idx ≤ N_idx := by omega
    have hK_cast : (K : ℝ) = (N_idx : ℝ) - (symDelta c N_idx : ℝ) := Nat.cast_sub hdN
    have hd_r : (symDelta c N_idx : ℝ) ≤ (N_idx : ℝ) / 4 := by
      have : 4 * (symDelta c N_idx : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hΔ_le
      linarith
    have ha : (7 / 4 : ℝ) * (N_idx : ℝ) ≤ (d_p : ℝ) + 1 := by
      dsimp only [d_p]; push_cast; rw [hK_cast]
      linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]
    have hb : (7 / 4 : ℝ) * (N_idx : ℝ) ≤ (d_q : ℝ) + 1 := by
      dsimp only [d_q]; push_cast; rw [hK_cast]
      linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
    have hsq : (2 * (N_idx : ℝ)) ^ 2 ≤ ((d_p : ℝ) + 1) ^ 2 + ((d_q : ℝ) + 1) ^ 2 := by
      have ha2 := pow_le_pow_left₀ (by positivity) ha 2
      have hb2 := pow_le_pow_left₀ (by positivity) hb 2
      nlinarith
    have hS0 : 2 * (N_idx : ℝ) ≤ Real.sqrt (((d_p : ℝ) + 1) ^ 2 + ((d_q : ℝ) + 1) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    unfold lam0 faceHarmFreq
    calc (2 * Real.pi / L) * Real.sqrt (N_idx : ℝ)
        = (Real.pi / L) * (2 * Real.sqrt (N_idx : ℝ)) := by ring
      _ ≤ (Real.pi / L) * (2 * (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (Real.pi / L) * Real.sqrt (((d_p : ℝ) + 1) ^ 2 + ((d_q : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hS0 (by positivity)
  -- Define `K0`, `S12`, and decompose `I_N`:
  set K0 : R3 → ℝ := fun x =>
    8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * (x 0 + L / 2)) ^ 2 *
      Real.sinh (lam0 * (L / 2 - x 0))
  set S12 : R3 → ℝ := fun x =>
    (dirSine1D L N_idx (x 1) * dirSine1D L K (x 1) * dirSine1D L d_p (x 1)) *
      (dirSine1D L K (x 2) * dirSine1D L N_idx (x 2) * dirSine1D L d_q (x 2))
  have hK0_c : Continuous K0 := by
    have h0c := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    exact (continuous_const.mul ((Real.continuous_sinh.comp
      (continuous_const.mul (h0c.add continuous_const))).pow 2)).mul
      (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub h0c)))
  have hS12_c : Continuous S12 := by
    have h1c := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have h2c := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact (((dirSine1D_contDiff L N_idx).continuous.comp h1c).mul
      ((dirSine1D_contDiff L K).continuous.comp h1c) |>.mul
      ((dirSine1D_contDiff L d_p).continuous.comp h1c)).mul
      (((dirSine1D_contDiff L K).continuous.comp h2c).mul
      ((dirSine1D_contDiff L N_idx).continuous.comp h2c) |>.mul
      ((dirSine1D_contDiff L d_q).continuous.comp h2c))
  have hG_cd : ContDiff ℝ 1 G :=
    hW_cd.mul ((Real.contDiff_exp (n := 1)).comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const)))
  have hG_c : Continuous G := hG_cd.continuous
  have hI_N_eq : 8 * Real.exp (-lam0 * L) *
        ∫ x in boxSetND b3 L, W x * topFaceHarm L N_idx K x * topFaceHarm L K N_idx x *
          botFaceHarm L d_p d_q x =
      ∫ x in boxSetND b3 L, W x * K0 x * S12 x := by
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold topFaceHarm botFaceHarm
    have hcomm : faceHarmFreq L K N_idx = lam1 := faceHarmFreq_comm L K N_idx
    rw [hcomm]; dsimp only [K0, S12, lam1, lam0]; ring
  rw [hI_N_eq] at hI_N
  -- Step 1: Bound residual `|I_res|`:
  have hI_res_le : |∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x| ≤
      (8 * M_W / L) *
        (L ^ 2 * Real.exp (R * L) *
          ((2 * Real.pi / L) * (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 /
            Real.sqrt (N_idx : ℝ)) +
          (7 * Real.exp (R * L)) / ((2 * Real.pi / L) * Real.sqrt (N_idx : ℝ))) := by
    have hS12_b : ∀ x : R3, |S12 x| ≤ (2 / L) ^ 3 := fun x => by
      dsimp only [S12]
      have hds : ∀ (m : ℕ) (t : ℝ), |dirSine1D L m t| ≤ Real.sqrt (2 / L) := fun m t => by
        unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
      have hsq : Real.sqrt (2 / L) ^ 6 = (2 / L) ^ 3 := by
        have h2 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
        calc Real.sqrt (2 / L) ^ 6 = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
          _ = (2 / L) ^ 3 := by rw [h2]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 : |dirSine1D L N_idx (x 1)| * |dirSine1D L K (x 1)| *
          |dirSine1D L d_p (x 1)| ≤ Real.sqrt (2 / L) ^ 3 := by
        calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (hds _ _) (hds _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
                (hds _ _) (abs_nonneg _) (by positivity)
          _ = Real.sqrt (2 / L) ^ 3 := by ring
      have h2 : |dirSine1D L K (x 2)| * |dirSine1D L N_idx (x 2)| *
          |dirSine1D L d_q (x 2)| ≤ Real.sqrt (2 / L) ^ 3 := by
        calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (hds _ _) (hds _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
                (hds _ _) (abs_nonneg _) (by positivity)
          _ = Real.sqrt (2 / L) ^ 3 := by ring
      calc _ ≤ Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Real.sqrt (2 / L) ^ 6 := by ring
        _ = (2 / L) ^ 3 := hsq
    set K1D : ℝ → ℝ := fun s =>
      |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) ^ 2 * Real.sinh (lam0 * (L - s)) -
        Real.exp (r * s)|
    have hK1D_c : Continuous K1D :=
      ((continuous_const.mul
          ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)
        |>.mul (Real.continuous_sinh.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))
        |>.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).abs
    have hexp_c : Continuous (fun x : R3 => Real.exp (r * (x 0 + L / 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
    have hlhs_int : IntegrableOn
        (fun x : R3 => |W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x|)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((hW_cd.continuous.mul (hK0_c.sub hexp_c)).mul hS12_c).abs
    have hrhs_int : IntegrableOn
        (fun x : R3 => (M_W * (2 / L) ^ 3) * K1D (x 0 + L / 2))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul (hK1D_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const)))
    have hnorm : |∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x| ≤
        ∫ x in boxSetND b3 L, (M_W * (2 / L) ^ 3) * K1D (x 0 + L / 2) := by
      have h1 : |∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x| ≤
          ∫ x in boxSetND b3 L, |W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x| := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
          (f := fun x : R3 => W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x)
          (μ := volume.restrict (boxSetND b3 L))
      refine h1.trans (MeasureTheory.setIntegral_mono_on hlhs_int hrhs_int
        (measurableSet_boxSetND b3 L) fun x hx => ?_)
      have hxcl : x ∈ closedBox3 L := dfs_boxSetND_subset_closedBox3 hx
      rw [abs_mul, abs_mul]
      have hK_eq : |K0 x - Real.exp (r * (x 0 + L / 2))| = K1D (x 0 + L / 2) := by
        dsimp only [K0, K1D]
        have : L - (x 0 + L / 2) = L / 2 - x 0 := by ring
        rw [this]
      rw [hK_eq]
      calc |W x| * K1D (x 0 + L / 2) * |S12 x|
          ≤ M_W * K1D (x 0 + L / 2) * (2 / L) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hW_b x hxcl) (abs_nonneg _))
              (hS12_b x) (abs_nonneg _) (by positivity)
        _ = (M_W * (2 / L) ^ 3) * K1D (x 0 + L / 2) := by ring
    have hfub : ∫ x in boxSetND b3 L, (M_W * (2 / L) ^ 3) * K1D (x 0 + L / 2) =
        (8 * M_W / L) * ∫ s in (0 : ℝ)..L, K1D s := by
      have hc_K1D : Continuous (fun x : R3 => (M_W * (2 / L) ^ 3) * K1D (x 0 + L / 2)) :=
        continuous_const.mul (hK1D_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
      rw [dfs_integral_boxSetND_eq_iterated_real hL 0 hc_K1D]
      have hslice : ∀ y : Fin 2 → ℝ,
          (∫ u in (-L / 2)..(L / 2), (M_W * (2 / L) ^ 3) * K1D ((boxPoint b3 0 u y) 0 + L / 2)) =
          (M_W * (2 / L) ^ 3) * ∫ s in (0 : ℝ)..L, K1D s := fun y => by
        have hpt : (fun u : ℝ => (M_W * (2 / L) ^ 3) * K1D ((boxPoint b3 0 u y) 0 + L / 2)) =
            fun u => (M_W * (2 / L) ^ 3) * K1D (u + L / 2) := funext fun u => by
          have : (boxPoint b3 0 u y) 0 = u := by
            have := boxPoint_inner_same b3 0 u y; rwa [sl_inner_b3] at this
          rw [this]
        rw [hpt, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right K1D (L / 2)]
        have ha : -L / 2 + L / 2 = 0 := by ring
        have hb : L / 2 + L / 2 = L := by ring
        rw [ha, hb]
      simp_rw [hslice]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
        unfold boxCube; rw [volume_pi_pi]
        have hL2 : L / 2 - -L / 2 = L := by ring
        rw [Fin.prod_univ_two]
        simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
      rw [Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
      field_simp [hL.ne']; ring
    have hK_int : ∫ s in (0 : ℝ)..L, K1D s ≤
        L ^ 2 * Real.exp (R * L) * |2 * lam1 - lam0 - r| + (6 + Real.exp (R * L)) / lam0 :=
      integral_abs_rescaled_sinh_kernel_sub_exp_le hL hlam1_pos hlam0_pos
        (by dsimp only [R]; positivity) (by dsimp only [r, R]; linarith) hd_le_R
    have hK_int2 : L ^ 2 * Real.exp (R * L) * |2 * lam1 - lam0 - r| +
          (6 + Real.exp (R * L)) / lam0 ≤
        L ^ 2 * Real.exp (R * L) *
          ((2 * Real.pi / L) * (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 /
            Real.sqrt (N_idx : ℝ)) +
          (7 * Real.exp (R * L)) / ((2 * Real.pi / L) * Real.sqrt (N_idx : ℝ)) := by
      have ha : |2 * lam1 - lam0 - r| ≤
          (2 * Real.pi / L) * (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 /
            Real.sqrt (N_idx : ℝ) := by
        refine hfreq_err.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_le 3) (by positivity))
          hsqN_pos.le)
      have hb : (6 + Real.exp (R * L)) / lam0 ≤
          (7 * Real.exp (R * L)) / ((2 * Real.pi / L) * Real.sqrt (N_idx : ℝ)) := by
        have he1 : 1 ≤ Real.exp (R * L) := Real.one_le_exp (by dsimp only [R]; positivity)
        have h67 : 6 + Real.exp (R * L) ≤ 7 * Real.exp (R * L) := by linarith
        exact (div_le_div_of_nonneg_right h67 hlam0_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hlam0_ge)
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hb
    exact hnorm.trans (hfub.le.trans (mul_le_mul_of_nonneg_left (hK_int.trans hK_int2)
      (by positivity)))
  -- Step 2: Decompose `4 * L ^ 2 * ∫ G * S12` into the resonant `(0, 0)` mode + 15 IBP modes:
  set sgn : Fin 4 → ℝ := ![-1, 1, 1, -1]
  set A1 : Fin 4 → ℕ := ![p, 2 * N_idx + p + 2, 2 * K + p + 2, 2 * N_idx + 2 * K + p + 4]
  set A2 : Fin 4 → ℕ := ![q, 2 * N_idx + q + 2, 2 * K + q + 2, 2 * N_idx + 2 * K + q + 4]
  have hS12_dec : ∀ x : R3, 4 * L ^ 2 * (G x * S12 x) =
      ∑ i : Fin 4, ∑ j : Fin 4, (sgn i * sgn j) *
        (G x * dirSine1D L (A1 i) (x 1) * dirSine1D L (A2 j) (x 2)) := fun x => by
    have h1 := dirSine1D_mul_three_plus hL N_idx K p (x 1)
    have h2 := dirSine1D_mul_three_plus hL N_idx K q (x 2)
    have h2' : dirSine1D L K (x 2) * dirSine1D L N_idx (x 2) * dirSine1D L d_q (x 2) =
        (1 / (2 * L)) * (-dirSine1D L q (x 2) + dirSine1D L (2 * N_idx + q + 2) (x 2) +
          dirSine1D L (2 * K + q + 2) (x 2) - dirSine1D L (2 * N_idx + 2 * K + q + 4) (x 2)) := by
      have : dirSine1D L K (x 2) * dirSine1D L N_idx (x 2) =
          dirSine1D L N_idx (x 2) * dirSine1D L K (x 2) := mul_comm _ _
      rw [this]; exact h2
    dsimp only [S12]; rw [h1, h2']
    simp only [Fin.sum_univ_four, sgn, A1, A2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hL.ne']; ring
  have hint_ij : ∀ (i j : Fin 4), IntegrableOn (fun x : R3 =>
      (sgn i * sgn j) * (G x * dirSine1D L (A1 i) (x 1) * dirSine1D L (A2 j) (x 2)))
      (boxSetND b3 L) volume := fun i j =>
    integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul
      ((hG_c.mul ((dirSine1D_contDiff L _).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
  have hmain_eq : 4 * L ^ 2 * ∫ x in boxSetND b3 L, G x * S12 x =
      ∑ i : Fin 4, ∑ j : Fin 4, (sgn i * sgn j) *
        ∫ x in boxSetND b3 L, G x * dirSine1D L (A1 i) (x 1) * dirSine1D L (A2 j) (x 2) := by
    rw [← integral_const_mul,
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hS12_dec)]
    rw [sl_integral_finset_sum Finset.univ fun i _ =>
      dfs_integrable_finset_sum Finset.univ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sl_integral_finset_sum Finset.univ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  -- Step 3: Bound each of the 15 non-`(0, 0)` modes via 1D sine IBP:
  have hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_W * Real.exp (R * L) := fun x hx => by
    dsimp only [G]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := dfs_mem_closedBox3_coord hx 0
    have hexp : Real.exp (r * (x 0 + L / 2)) ≤ Real.exp (R * L) := by
      refine Real.exp_le_exp.mpr ?_
      have hr_le : r ≤ R := by dsimp only [r, R]; linarith
      have hx0 : x 0 + L / 2 ≤ L := by linarith [h0.2]
      have hx0_nn : 0 ≤ x 0 + L / 2 := by linarith [h0.1]
      exact mul_le_mul hr_le hx0 hx0_nn (by dsimp only [R]; positivity)
    exact mul_le_mul (hW_b x hx) hexp (Real.exp_pos _).le hMW
  have hdG1_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dW * Real.exp (R * L) := fun x hx => by
    have hφ : ContDiff ℝ 1 (fun s : ℝ => Real.exp (r * (s + L / 2))) :=
      (Real.contDiff_exp (n := 1)).comp (contDiff_const.mul (contDiff_id.add contDiff_const))
    have hd : dirDerivR b3 1 G x = dirDerivR b3 1 W x * Real.exp (r * (x 0 + L / 2)) :=
      dfs_dirDerivR_mul_coord0 hW_cd hφ (by decide) x
    rw [hd, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := dfs_mem_closedBox3_coord hx 0
    have hexp : Real.exp (r * (x 0 + L / 2)) ≤ Real.exp (R * L) := by
      refine Real.exp_le_exp.mpr ?_
      have hr_le : r ≤ R := by dsimp only [r, R]; linarith
      have hx0 : x 0 + L / 2 ≤ L := by linarith [h0.2]
      have hx0_nn : 0 ≤ x 0 + L / 2 := by linarith [h0.1]
      exact mul_le_mul hr_le hx0 hx0_nn (by dsimp only [R]; positivity)
    exact mul_le_mul (hdW1_b x hx) hexp (Real.exp_pos _).le hMdW
  have hdG2_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dW * Real.exp (R * L) := fun x hx => by
    have hφ : ContDiff ℝ 1 (fun s : ℝ => Real.exp (r * (s + L / 2))) :=
      (Real.contDiff_exp (n := 1)).comp (contDiff_const.mul (contDiff_id.add contDiff_const))
    have hd : dirDerivR b3 2 G x = dirDerivR b3 2 W x * Real.exp (r * (x 0 + L / 2)) :=
      dfs_dirDerivR_mul_coord0 hW_cd hφ (by decide) x
    rw [hd, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 := dfs_mem_closedBox3_coord hx 0
    have hexp : Real.exp (r * (x 0 + L / 2)) ≤ Real.exp (R * L) := by
      refine Real.exp_le_exp.mpr ?_
      have hr_le : r ≤ R := by dsimp only [r, R]; linarith
      have hx0 : x 0 + L / 2 ≤ L := by linarith [h0.2]
      have hx0_nn : 0 ≤ x 0 + L / 2 := by linarith [h0.1]
      exact mul_le_mul hr_le hx0 hx0_nn (by dsimp only [R]; positivity)
    exact mul_le_mul (hdW2_b x hx) hexp (Real.exp_pos _).le hMdW
  have hA1_ge : ∀ i : Fin 4, i ≠ 0 → N_idx ≤ A1 i := fun i hi => by
    fin_cases i
    · exact absurd rfl hi
    · change N_idx ≤ 2 * N_idx + p + 2; omega
    · change N_idx ≤ 2 * K + p + 2; omega
    · change N_idx ≤ 2 * N_idx + 2 * K + p + 4; omega
  have hA2_ge : ∀ j : Fin 4, j ≠ 0 → N_idx ≤ A2 j := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · change N_idx ≤ 2 * N_idx + q + 2; omega
    · change N_idx ≤ 2 * K + q + 2; omega
    · change N_idx ≤ 2 * N_idx + 2 * K + q + 4; omega
  set E_ibp : ℝ := (2 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW) *
    Real.exp (R * L) / Real.sqrt (N_idx : ℝ)
  have hterm_ibp : ∀ (i j : Fin 4), (i ≠ 0 ∨ j ≠ 0) →
      |(sgn i * sgn j) *
        ∫ x in boxSetND b3 L, G x * dirSine1D L (A1 i) (x 1) * dirSine1D L (A2 j) (x 2)| ≤
      E_ibp := fun i j hij => by
    have hsgn1 : |sgn i * sgn j| = 1 := by
      rw [abs_mul]; fin_cases i <;> fin_cases j <;> norm_num [sgn]
    rw [abs_mul, hsgn1, one_mul]
    rcases hij with hi | hj
    · have hge : Real.sqrt (N_idx : ℝ) ≤ (A1 i : ℝ) + 1 := by
        have hnat : (N_idx : ℝ) ≤ (A1 i : ℝ) := by exact_mod_cast hA1_ge i hi
        linarith
      have hb := boxIntegral_mul_dirSine1D_coord1_le hL (by positivity) (by positivity)
        hG_cd hG_b hdG1_b (A1 i) (A2 j)
      refine hb.trans ?_
      have hfac : 2 * (M_W * Real.exp (R * L)) + L * (M_dW * Real.exp (R * L)) =
          (2 * M_W + L * M_dW) * Real.exp (R * L) := by ring
      rw [hfac]
      have hdiv : 2 * L ^ 2 / (Real.pi * ((A1 i : ℝ) + 1)) ≤
          2 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hge Real.pi_pos.le)
      calc (2 * L ^ 2 / (Real.pi * ((A1 i : ℝ) + 1))) *
              ((2 * M_W + L * M_dW) * Real.exp (R * L))
          ≤ (2 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) *
              ((2 * M_W + L * M_dW) * Real.exp (R * L)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = E_ibp := by dsimp only [E_ibp]; ring
    · have hge : Real.sqrt (N_idx : ℝ) ≤ (A2 j : ℝ) + 1 := by
        have hnat : (N_idx : ℝ) ≤ (A2 j : ℝ) := by exact_mod_cast hA2_ge j hj
        linarith
      have hb := boxIntegral_mul_dirSine1D_coord2_le hL (by positivity) (by positivity)
        hG_cd hG_b hdG2_b (A1 i) (A2 j)
      refine hb.trans ?_
      have hfac : 2 * (M_W * Real.exp (R * L)) + L * (M_dW * Real.exp (R * L)) =
          (2 * M_W + L * M_dW) * Real.exp (R * L) := by ring
      rw [hfac]
      have hdiv : 2 * L ^ 2 / (Real.pi * ((A2 j : ℝ) + 1)) ≤
          2 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hge Real.pi_pos.le)
      calc (2 * L ^ 2 / (Real.pi * ((A2 j : ℝ) + 1))) *
              ((2 * M_W + L * M_dW) * Real.exp (R * L))
          ≤ (2 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) *
              ((2 * M_W + L * M_dW) * Real.exp (R * L)) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = E_ibp := by dsimp only [E_ibp]; ring
  -- Step 4: Assemble exact identity for the `(0, 0)` resonant integral:
  set T : Fin 4 → Fin 4 → ℝ := fun i j =>
    (sgn i * sgn j) *
      ∫ x in boxSetND b3 L, G x * dirSine1D L (A1 i) (x 1) * dirSine1D L (A2 j) (x 2)
  have hT00 : T 0 0 = ∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) * dirSine1D L q (x 2) := by
    dsimp only [T, sgn, A1, A2]; norm_num
  have hG_S12_eq : ∫ x in boxSetND b3 L, G x * S12 x =
      (∫ x in boxSetND b3 L, W x * K0 x * S12 x) -
        (∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x) := by
    have hpt : (fun x : R3 => G x * S12 x) =
        fun x => W x * K0 x * S12 x - W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x :=
      funext fun x => by dsimp only [G]; ring
    have hi1 : IntegrableOn (fun x : R3 => W x * K0 x * S12 x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L ((hW_cd.continuous.mul hK0_c).mul hS12_c)
    have hexp_c : Continuous (fun x : R3 => Real.exp (r * (x 0 + L / 2))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
    have hi2 : IntegrableOn (fun x : R3 =>
        W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L
        ((hW_cd.continuous.mul (hK0_c.sub hexp_c)).mul hS12_c)
    rw [hpt, integral_sub hi1 hi2]
  have hsum_split : ∑ i : Fin 4, ∑ j : Fin 4, T i j =
      T 0 0 + (T 0 1 + T 0 2 + T 0 3 +
        T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2 + T 2 3 +
        T 3 0 + T 3 1 + T 3 2 + T 3 3) := by
    simp only [Fin.sum_univ_four]; ring
  set Tail15 : ℝ := T 0 1 + T 0 2 + T 0 3 +
    T 1 0 + T 1 1 + T 1 2 + T 1 3 +
    T 2 0 + T 2 1 + T 2 2 + T 2 3 +
    T 3 0 + T 3 1 + T 3 2 + T 3 3
  have hTail_le : |Tail15| ≤ 15 * E_ibp := by
    have h01 := hterm_ibp 0 1 (Or.inr (by decide))
    have h02 := hterm_ibp 0 2 (Or.inr (by decide))
    have h03 := hterm_ibp 0 3 (Or.inr (by decide))
    have h10 := hterm_ibp 1 0 (Or.inl (by decide))
    have h11 := hterm_ibp 1 1 (Or.inl (by decide))
    have h12 := hterm_ibp 1 2 (Or.inl (by decide))
    have h13 := hterm_ibp 1 3 (Or.inl (by decide))
    have h20 := hterm_ibp 2 0 (Or.inl (by decide))
    have h21 := hterm_ibp 2 1 (Or.inl (by decide))
    have h22 := hterm_ibp 2 2 (Or.inl (by decide))
    have h23 := hterm_ibp 2 3 (Or.inl (by decide))
    have h30 := hterm_ibp 3 0 (Or.inl (by decide))
    have h31 := hterm_ibp 3 1 (Or.inl (by decide))
    have h32 := hterm_ibp 3 2 (Or.inl (by decide))
    have h33 := hterm_ibp 3 3 (Or.inl (by decide))
    dsimp only [Tail15]
    have htri := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2 + T 2 3 + T 3 0 + T 3 1 + T 3 2) (T 3 3)
    have ha : |T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2 + T 2 3 + T 3 0 + T 3 1 + T 3 2| ≤
        |T 0 1| + |T 0 2| + |T 0 3| + |T 1 0| + |T 1 1| + |T 1 2| + |T 1 3| +
        |T 2 0| + |T 2 1| + |T 2 2| + |T 2 3| + |T 3 0| + |T 3 1| + |T 3 2| := by
      have s1 := abs_add_le (T 0 1) (T 0 2)
      have s2 := abs_add_le (T 0 1 + T 0 2) (T 0 3)
      have s3 := abs_add_le (T 0 1 + T 0 2 + T 0 3) (T 1 0)
      have s4 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0) (T 1 1)
      have s5 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1) (T 1 2)
      have s6 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2) (T 1 3)
      have s7 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3) (T 2 0)
      have s8 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 + T 2 0) (T 2 1)
      have s9 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 + T 2 0 + T 2 1)
        (T 2 2)
      have s10 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2) (T 2 3)
      have s11 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2 + T 2 3) (T 3 0)
      have s12 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2 + T 2 3 + T 3 0) (T 3 1)
      have s13 := abs_add_le (T 0 1 + T 0 2 + T 0 3 + T 1 0 + T 1 1 + T 1 2 + T 1 3 +
        T 2 0 + T 2 1 + T 2 2 + T 2 3 + T 3 0 + T 3 1) (T 3 2)
      linarith
    linarith
  have hT00_eq : T 0 0 = 4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * K0 x * S12 x) -
      4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x) -
      Tail15 := by
    have h1 : 4 * L ^ 2 * ∫ x in boxSetND b3 L, G x * S12 x = T 0 0 + Tail15 := by
      rw [hmain_eq]; exact hsum_split
    rw [hG_S12_eq] at h1; linarith
  have hgoal_eq : (∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) = T 0 0 := hT00.symm
  rw [hgoal_eq, hT00_eq]
  have htri1 : |4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * K0 x * S12 x) -
        4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x) -
        Tail15| ≤
      |4 * L ^ 2 * ∫ x in boxSetND b3 L, W x * K0 x * S12 x| +
        |4 * L ^ 2 * ∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x| +
        |Tail15| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hpiece1 : |4 * L ^ 2 * ∫ x in boxSetND b3 L, W x * K0 x * S12 x| ≤ 4 * L ^ 2 * E_data := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * L ^ 2)]
    exact mul_le_mul_of_nonneg_left hI_N (by positivity)
  have hpiece2 : |4 * L ^ 2 *
        ∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x| ≤
      (64 * Real.pi * L ^ 2 * M_W *
          (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
        (112 * L ^ 2 / Real.pi) * M_W) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * L ^ 2)]
    refine (mul_le_mul_of_nonneg_left hI_res_le (by positivity)).trans_eq ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hL.ne', hpi, hsqN_pos.ne']; ring
  have hpiece3 : 15 * E_ibp =
      ((30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW)) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    dsimp only [E_ibp]; ring
  calc |4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * K0 x * S12 x) -
          4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x) -
          Tail15|
      ≤ |4 * L ^ 2 * (∫ x in boxSetND b3 L, W x * K0 x * S12 x)| +
          |4 * L ^ 2 * (∫ x in boxSetND b3 L,
            W x * (K0 x - Real.exp (r * (x 0 + L / 2))) * S12 x)| + |Tail15| := htri1
    _ ≤ 4 * L ^ 2 * E_data +
          (64 * Real.pi * L ^ 2 * M_W *
              (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
            (112 * L ^ 2 / Real.pi) * M_W) *
            Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
          15 * E_ibp := add_le_add (add_le_add hpiece1 hpiece2) hTail_le
    _ = _ := by rw [hpiece3]; ring

/-! ### Section 5: Quantitative Real Laplace Inversion (Bernstein) & 3D `H⁻¹` Parseval Tail Split -/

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
      have hxcl : x ∈ closedBox3 L := dfs_boxSetND_subset_closedBox3 hx
      have h0 := dfs_mem_closedBox3_coord hxcl 0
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

private lemma h1_inner_eq_val_add_grad {L : ℝ} (u v : H1Box3 L) :
    ⟪u, v⟫_ℝ = ⟪h1ValLp L u, h1ValLp L v⟫_ℝ + ⟪h1GradLp L u, h1GradLp L v⟫_ℝ := by
  have h1 := h1_norm_sq_eq L (u + v)
  have h2 := h1_norm_sq_eq L (u - v)
  simp only [h1ValNormSq, h1GradNormSq, map_add, map_sub] at h1 h2
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at h2
  linarith

/-- Exact `H¹(Q_L)` inner product of a Dirichlet sine eigenfunction `dirSineH10 hL n` with any
`C¹` boundary-vanishing test function `φ`:
`⟪dirSineH10 hL n, embH1 L hL φ hφ⟫_ℝ = (1 + dirEig3D L n) * dirSineCoeff L φ n`. -/
lemma inner_dirSineH10_embH1 {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    ⟪(dirSineH10 hL n).1, embH1 L hL φ hφ⟫_ℝ =
      (1 + dirEig3D L n) * dirSineCoeff L φ n := by
  rw [h1_inner_eq_val_add_grad]
  have hval : ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ =
      dirSineCoeff L φ n := by
    rw [MeasureTheory.L2.inner_def]
    unfold dirSineCoeff
    refine integral_congr_ae ?_
    filter_upwards [h1ValLp_embH1_coeFn L hL (dirSine3D L n)
        ((dirSine3D_contDiff L n).of_le (by simp)),
      h1ValLp_embH1_coeFn L hL φ hφ] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial]
    change (h1ValLp L (embH1 L hL φ hφ)) x *
      (h1ValLp L (embH1 L hL (dirSine3D L n)
        ((dirSine3D_contDiff L n).of_le (by simp)))) x = φ x * dirSine3D L n x
    rw [h1, h2]
  have hgrad : ⟪h1GradLp L (dirSineH10 hL n).1, h1GradLp L (embH1 L hL φ hφ)⟫_ℝ =
      dirEig3D L n * dirSineCoeff L φ n :=
    grad_inner_dirSine3D_eq hL n hφ hφ_bdry
  rw [hval, hgrad]; ring

/-- **3D `H¹` Dirichlet-Sine Spectral Bessel Inequality:**
For any `C¹` function `φ` vanishing on `∂Q_L`,
`∑' n, (1 + dirEig3D L n) * (dirSineCoeff L φ n)² ≤ ‖embH1 L hL φ hφ‖²`. -/
lemma summable_and_tsum_one_add_dirEig3D_mul_sq_le {L : ℝ} (hL : 0 < L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    Summable (fun n : Fin 3 → ℕ => (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2) ∧
    (∑' n : Fin 3 → ℕ, (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2) ≤
      ‖embH1 L hL φ hφ‖ ^ 2 := by
  set e : (Fin 3 → ℕ) → H1Box3 L := fun n =>
    (1 / Real.sqrt (1 + dirEig3D L n)) • (dirSineH10 hL n).1
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro n m
    dsimp only [e]
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    have hinn : ⟪(dirSineH10 hL n).1, (dirSineH10 hL m).1⟫_ℝ =
        if n = m then 1 + dirEig3D L n else 0 := inner_dirSineH10 hL n m
    rw [hinn]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      have hpos : 0 < 1 + dirEig3D L n := by linarith [dirEig3D_pos hL n]
      have hsq : Real.sqrt (1 + dirEig3D L n) * Real.sqrt (1 + dirEig3D L n) =
          1 + dirEig3D L n := Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (1 + dirEig3D L n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]; rw [sq, hsq]
    · simp [hnm]
  have hterm : ∀ n : Fin 3 → ℕ, ‖⟪e n, embH1 L hL φ hφ⟫_ℝ‖ ^ 2 =
      (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 := fun n => by
    dsimp only [e]
    rw [inner_smul_left, conj_trivial, inner_dirSineH10_embH1 hL n hφ hφ_bdry,
      Real.norm_eq_abs, sq_abs]
    have hpos : 0 < 1 + dirEig3D L n := by linarith [dirEig3D_pos hL n]
    have hsq : Real.sqrt (1 + dirEig3D L n) ^ 2 = 1 + dirEig3D L n := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (1 + dirEig3D L n) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; rw [hsq]
  have hfin : ∀ s : Finset (Fin 3 → ℕ),
      ∑ n ∈ s, (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 := fun s => by
    have hb := horth.sum_inner_products_le (embH1 L hL φ hφ) (s := s)
    simp_rw [← hterm]
    exact hb
  have hnn : ∀ n : Fin 3 → ℕ, 0 ≤ (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 := fun n =>
    mul_nonneg (by linarith [dirEig3D_pos hL n]) (sq_nonneg _)
  have hsum : Summable (fun n : Fin 3 → ℕ => (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2) :=
    summable_of_sum_le hnn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma dfs_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : Summable (fun i => a i ^ 2)) (hsb : Summable (fun i => b i ^ 2)) :
    Summable (fun i => a i * b i) ∧
    (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsab : Summable (fun i => a i * b i) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hb i)) (fun i => ?_)
      ((hsa.add hsb).mul_left (1 / 2))
    nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hsab, ?_⟩
  set A : ℝ := ∑' i, a i ^ 2
  set B : ℝ := ∑' i, b i ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun i => sq_nonneg _
  have hB : 0 ≤ B := tsum_nonneg fun i => sq_nonneg _
  by_cases hA0 : A = 0
  · have ha0 : ∀ i, a i = 0 := fun i => by
      have hle : a i ^ 2 ≤ A := hsa.le_tsum i fun j _ => sq_nonneg _
      have hsq0 : a i ^ 2 = 0 := le_antisymm (hA0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    simp [ha0, hA0]
  · by_cases hB0 : B = 0
    · have hb0 : ∀ i, b i = 0 := fun i => by
        have hle : b i ^ 2 ≤ B := hsb.le_tsum i fun j _ => sq_nonneg _
        have hsq0 : b i ^ 2 = 0 := le_antisymm (hB0 ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      simp [hb0, hB0]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set t : ℝ := Real.sqrt (B / A)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hpw : ∀ i, a i * b i ≤ (t / 2) * a i ^ 2 + (1 / (2 * t)) * b i ^ 2 := fun i => by
        have hsq : 0 ≤ (t * a i - b i) ^ 2 / (2 * t) := by positivity
        have hexp : (t * a i - b i) ^ 2 / (2 * t) =
            (t / 2) * a i ^ 2 + (1 / (2 * t)) * b i ^ 2 - a i * b i := by
          field_simp [ht_pos.ne']; ring
        linarith
      have hle := hsab.tsum_le_tsum hpw ((hsa.mul_left (t / 2)).add (hsb.mul_left (1 / (2 * t))))
      rw [Summable.tsum_add (hsa.mul_left _) (hsb.mul_left _), tsum_mul_left, tsum_mul_left] at hle
      refine hle.trans_eq ?_
      have ht_eq : t = Real.sqrt B / Real.sqrt A := Real.sqrt_div hB A
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      have hneA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hneB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      rw [ht_eq]; field_simp [hneA, hneB]
      nlinarith [hsqA, hsqB]

/-- **3D Dirichlet-Sine `H⁻¹` Parseval Cutoff Bound:**
Given a continuous function `W` with `|W| ≤ M_W` on `closedBox3 L` whose low Dirichlet-sine modes
`∀ j, n j < M` satisfy `|dirSineCoeff L W n| ≤ E_low` (`1 ≤ M`), then for every `C¹` test
function `φ` vanishing on `∂Q_L`,
`|∫_{Q_L} W φ| ≤ (E_low * √(M³) + (L / (π M)) * M_W * √(L³)) * ‖embH1 L hL φ hφ‖`. -/
lemma abs_boxIntegral_le_of_dirSineCoeff_bound
    {L M_W E_low : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hE : 0 ≤ E_low)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (M : ℕ) (hM1 : 1 ≤ M)
    (hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) → |dirSineCoeff L W n| ≤ E_low)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      (E_low * Real.sqrt ((M : ℝ) ^ 3) +
        (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)) *
        ‖embH1 L hL φ hφ‖ := by
  have hpars := dirSine3D_parseval hL hW hφ.continuous
  have hparsW := dirSine3D_parseval hL hW hW
  have ⟨hsum_φ, htsum_φ⟩ := summable_and_tsum_one_add_dirEig3D_mul_sq_le hL hφ hφ_bdry
  have hW_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L W n ^ 2) := by
    simpa [sq] using hparsW.summable
  have hW_sq_le : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) ≤ (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
    have heq : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) = ∫ x in boxSetND b3 L, W x * W x := by
      simpa [sq] using hparsW.tsum_eq
    rw [heq]
    have hi1 : IntegrableOn (fun x : R3 => W x * W x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hW.mul hW)
    have hi2 : IntegrableOn (fun _ : R3 => M_W ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L continuous_const
    have hmono : ∫ x in boxSetND b3 L, W x * W x ≤ ∫ _x in boxSetND b3 L, M_W ^ 2 :=
      MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => by
        have hxcl := dfs_boxSetND_subset_closedBox3 hx
        have h1 : |W x| ≤ M_W := hW_b x hxcl
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine hmono.trans_eq ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hφ_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L φ n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have hp := dirEig3D_pos hL n
      nlinarith [sq_nonneg (dirSineCoeff L φ n)]) hsum_φ
  have hprod_abs_sum : Summable (fun n : Fin 3 → ℕ =>
      |dirSineCoeff L W n * dirSineCoeff L φ n|) := by
    have h1 := (dfs_tsum_mul_le_sqrt_mul_sqrt (fun n => abs_nonneg (dirSineCoeff L W n))
      (fun n => abs_nonneg (dirSineCoeff L φ n))
      (by simpa [sq_abs] using hW_sq_sum) (by simpa [sq_abs] using hφ_sq_sum)).1
    exact h1.congr fun n => (abs_mul _ _).symm
  have hprod_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L W n * dirSineCoeff L φ n) :=
    hpars.summable
  set S_M : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => Finset.range M)
  have hmem_S : ∀ n : Fin 3 → ℕ, n ∈ S_M ↔ ∀ j : Fin 3, n j < M := fun n => by
    simp [S_M, Fintype.mem_piFinset, Finset.mem_range]
  have hcard_S : (S_M.card : ℝ) = (M : ℝ) ^ 3 := by
    have hc : S_M.card = M ^ 3 := by
      simp [S_M, Fintype.card_piFinset, Finset.card_range, pow_three]
    exact_mod_cast hc
  rw [← hpars.tsum_eq, ← hprod_sum.sum_add_tsum_compl (s := S_M)]
  -- Low-mode part (`n ∈ S_M`):
  have hlow_bound : |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n| ≤
      E_low * Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have h1 : |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n| ≤
        E_low * ∑ n ∈ S_M, |dirSineCoeff L φ n| := by
      calc |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n|
          ≤ ∑ n ∈ S_M, |dirSineCoeff L W n * dirSineCoeff L φ n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ S_M, E_low * |dirSineCoeff L φ n| :=
            Finset.sum_le_sum fun n hn => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hlow n ((hmem_S n).mp hn)) (abs_nonneg _)
        _ = E_low * ∑ n ∈ S_M, |dirSineCoeff L φ n| := (Finset.mul_sum _ _ _).symm
    have hcs : ∑ n ∈ S_M, |dirSineCoeff L φ n| ≤
        Real.sqrt (S_M.card : ℝ) * Real.sqrt (∑ n ∈ S_M, dirSineCoeff L φ n ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq S_M (fun _ => (1 : ℝ))
        (fun n => |dirSineCoeff L φ n|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hsq
      have hrhs : Real.sqrt ((S_M.card : ℝ) * ∑ n ∈ S_M, dirSineCoeff L φ n ^ 2) =
          Real.sqrt (S_M.card : ℝ) * Real.sqrt (∑ n ∈ S_M, dirSineCoeff L φ n ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
      rw [← hrhs]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hsum_le : ∑ n ∈ S_M, dirSineCoeff L φ n ^ 2 ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by
      have h1' : ∑ n ∈ S_M, dirSineCoeff L φ n ^ 2 ≤
          ∑ n ∈ S_M, (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 :=
        Finset.sum_le_sum fun n _ => by
          have hp := dirEig3D_pos hL n
          nlinarith [sq_nonneg (dirSineCoeff L φ n)]
      exact h1'.trans ((hsum_φ.sum_le_tsum S_M fun n _ =>
        mul_nonneg (by linarith [dirEig3D_pos hL n]) (sq_nonneg _)).trans htsum_φ)
    have hsqrt_le : Real.sqrt (∑ n ∈ S_M, dirSineCoeff L φ n ^ 2) ≤ ‖embH1 L hL φ hφ‖ :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
    rw [hcard_S] at hcs
    calc |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n|
        ≤ E_low * ∑ n ∈ S_M, |dirSineCoeff L φ n| := h1
      _ ≤ E_low * (Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le
            (Real.sqrt_nonneg _))) hE
      _ = _ := by ring
  -- High-mode tail (`n ∉ S_M`):
  have hhigh_bound : |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| ≤
      (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_abs : Summable (fun n : {x // x ∉ S_M} =>
        |dirSineCoeff L W n.1 * dirSineCoeff L φ n.1|) :=
      hprod_abs_sum.comp_injective Subtype.val_injective
    have h1 : |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| ≤
        ∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| := by
      have hsub_norm : Summable (fun n : {x // x ∉ S_M} =>
          ‖dirSineCoeff L W n.1 * dirSineCoeff L φ n.1‖) := by
        simpa only [Real.norm_eq_abs] using hsub_abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_norm
    have hcs_full := dfs_tsum_mul_le_sqrt_mul_sqrt
      (a := fun n : Fin 3 → ℕ => |dirSineCoeff L W n|)
      (b := fun n : Fin 3 → ℕ => Real.sqrt (1 + dirEig3D L n) * |dirSineCoeff L φ n|)
      (fun n => abs_nonneg _)
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (by simpa [sq_abs] using hW_sq_sum)
      (by
        refine hsum_φ.congr fun n => ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [dirEig3D_pos hL n]), sq_abs])
    have hsub_cs : Summable (fun n : {x // x ∉ S_M} =>
        (L / (Real.pi * (M : ℝ))) *
          (|dirSineCoeff L W n.1| *
            (Real.sqrt (1 + dirEig3D L n.1) * |dirSineCoeff L φ n.1|))) :=
      (hcs_full.1.comp_injective Subtype.val_injective).mul_left _
    have hpw : ∀ n : {x // x ∉ S_M},
        |dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| ≤
          (L / (Real.pi * (M : ℝ))) *
            (|dirSineCoeff L W n.1| *
              (Real.sqrt (1 + dirEig3D L n.1) * |dirSineCoeff L φ n.1|)) := fun ⟨n, hn⟩ => by
      have hex : ∃ j : Fin 3, M ≤ n j := by
        by_contra hall; push Not at hall; exact hn ((hmem_S n).mpr hall)
      rcases hex with ⟨j, hj⟩
      have heig_ge : (Real.pi * (M : ℝ) / L) ^ 2 ≤ 1 + dirEig3D L n := by
        have hM_le : (M : ℝ) ≤ (n j : ℝ) + 1 := by
          have : (M : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hj
          linarith
        have hsq_j : (M : ℝ) ^ 2 ≤ ((n j : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ hM_pos.le hM_le 2
        have hsum_ge : ((n j : ℝ) + 1) ^ 2 ≤
            ((n 0 : ℝ) + 1) ^ 2 + ((n 1 : ℝ) + 1) ^ 2 + ((n 2 : ℝ) + 1) ^ 2 := by
          fin_cases j
          · change ((n 0 : ℝ) + 1) ^ 2 ≤ _
            linarith [sq_nonneg ((n 1 : ℝ) + 1), sq_nonneg ((n 2 : ℝ) + 1)]
          · change ((n 1 : ℝ) + 1) ^ 2 ≤ _
            linarith [sq_nonneg ((n 0 : ℝ) + 1), sq_nonneg ((n 2 : ℝ) + 1)]
          · change ((n 2 : ℝ) + 1) ^ 2 ≤ _
            linarith [sq_nonneg ((n 0 : ℝ) + 1), sq_nonneg ((n 1 : ℝ) + 1)]
        have hdir_ge : (Real.pi * (M : ℝ) / L) ^ 2 ≤ dirEig3D L n := by
          unfold dirEig3D
          have hrew : (Real.pi * (M : ℝ) / L) ^ 2 = (Real.pi / L) ^ 2 * (M : ℝ) ^ 2 := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (hsq_j.trans hsum_ge) (sq_nonneg _)
        linarith
      have hsq_ge : Real.pi * (M : ℝ) / L ≤ Real.sqrt (1 + dirEig3D L n) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt heig_ge)
      have h1_le : (1 : ℝ) ≤ (L / (Real.pi * (M : ℝ))) * Real.sqrt (1 + dirEig3D L n) := by
        have hprod : (L / (Real.pi * (M : ℝ))) * (Real.pi * (M : ℝ) / L) = 1 := by
          field_simp [hL.ne', Real.pi_ne_zero, hM_pos.ne']
        exact hprod.symm.trans_le (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
      rw [abs_mul]
      calc |dirSineCoeff L W n| * |dirSineCoeff L φ n|
          = (|dirSineCoeff L W n| * |dirSineCoeff L φ n|) * 1 := (mul_one _).symm
        _ ≤ (|dirSineCoeff L W n| * |dirSineCoeff L φ n|) *
              ((L / (Real.pi * (M : ℝ))) * Real.sqrt (1 + dirEig3D L n)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = _ := by ring
    have h2 : ∑' n : {x // x ∉ S_M}, |dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| ≤
        (L / (Real.pi * (M : ℝ))) *
          ∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| *
            (Real.sqrt (1 + dirEig3D L n) * |dirSineCoeff L φ n|) := by
      have hle := hsub_abs.tsum_le_tsum hpw hsub_cs
      rw [tsum_mul_left] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Summable.tsum_subtype_le _ {x | x ∉ S_M}
        (fun _ => mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)))
        hcs_full.1
    have hsqrtW : Real.sqrt (∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| ^ 2) ≤
        M_W * Real.sqrt (L ^ 3) := by
      simp_rw [sq_abs]
      exact (Real.sqrt_le_sqrt hW_sq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrtφ : Real.sqrt (∑' n : Fin 3 → ℕ,
        (Real.sqrt (1 + dirEig3D L n) * |dirSineCoeff L φ n|) ^ 2) ≤ ‖embH1 L hL φ hφ‖ := by
      have heq : (∑' n : Fin 3 → ℕ,
            (Real.sqrt (1 + dirEig3D L n) * |dirSineCoeff L φ n|) ^ 2) =
          ∑' n : Fin 3 → ℕ, (1 + dirEig3D L n) * dirSineCoeff L φ n ^ 2 := by
        refine tsum_congr fun n => ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [dirEig3D_pos hL n]), sq_abs]
      rw [heq]
      exact (Real.sqrt_le_sqrt htsum_φ).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1|
        ≤ (L / (Real.pi * (M : ℝ))) *
            (Real.sqrt (∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| ^ 2) *
              Real.sqrt (∑' n : Fin 3 → ℕ,
                (Real.sqrt (1 + dirEig3D L n) * |dirSineCoeff L φ n|) ^ 2)) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left hcs_full.2 (by positivity))
      _ ≤ (L / (Real.pi * (M : ℝ))) * ((M_W * Real.sqrt (L ^ 3)) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrtW hsqrtφ (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  calc |(∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n) +
        ∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1|
      ≤ |∑ n ∈ S_M, dirSineCoeff L W n * dirSineCoeff L φ n| +
        |∑' n : {x // x ∉ S_M}, dirSineCoeff L W n.1 * dirSineCoeff L φ n.1| := abs_add_le _ _
    _ ≤ E_low * Real.sqrt ((M : ℝ) ^ 3) * ‖embH1 L hL φ hφ‖ +
        (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ :=
        add_le_add hlow_bound hhigh_bound
    _ = _ := by ring

/-! ### Section 6: Weight Derivative Bounds, Double-Log Balancing, Headline Theorems & Witness -/

private lemma dfs_pow_div_factorial_le_exp {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m / (m.factorial : ℝ) ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hle : u ^ m / (m.factorial : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), u ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _)) hmem
  exact hle.trans h

lemma abs_dirDerivR_topFaceHarm_zero_zero_le {L : ℝ} (hL : 0 < L) (j : Fin 3) (hj : j ≠ 0)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |dirDerivR b3 j (topFaceHarm L 0 0) x| ≤
      (Real.pi / L) * (2 / L) * Real.exp (Real.pi * Real.sqrt 2) := by
  have h0 : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := dfs_mem_closedBox3_coord hx 0
  have hlam_eq : faceHarmFreq L 0 0 * L = Real.pi * Real.sqrt 2 := by
    unfold faceHarmFreq
    have h2 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [h2]; norm_num; field_simp [hL.ne']
  have hlam_pos : 0 < faceHarmFreq L 0 0 := faceHarmFreq_pos hL 0 0
  have hsinh_b : |Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2))| ≤
      Real.exp (Real.pi * Real.sqrt 2) := by
    have hs0 : 0 ≤ faceHarmFreq L 0 0 * (x 0 + L / 2) := mul_nonneg hlam_pos.le (by linarith)
    have hsL : faceHarmFreq L 0 0 * (x 0 + L / 2) ≤ Real.pi * Real.sqrt 2 := by
      rw [← hlam_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hs0), Real.sinh_eq]
    have h1 := Real.exp_le_exp.mpr hsL
    have h2 : 0 < Real.exp (-(faceHarmFreq L 0 0 * (x 0 + L / 2))) := Real.exp_pos _
    have h3 : 0 < Real.exp (Real.pi * Real.sqrt 2) := Real.exp_pos _
    linarith
  have hd_b : ∀ t : ℝ, |dirSine1D L 0 t| ≤ Real.sqrt (2 / L) := fun t => by
    unfold dirSine1D; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hd'_b : ∀ t : ℝ, |deriv (dirSine1D L 0) t| ≤ Real.sqrt (2 / L) * (Real.pi / L) := fun t => by
    rw [(dirSine1D_hasDerivAt_first L 0 t).deriv]
    have h1 : Real.pi * (((0 : ℕ) : ℝ) + 1) / L = Real.pi / L := by simp
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hline : dirDerivR b3 j (topFaceHarm L 0 0) x =
      deriv (fun t : ℝ => topFaceHarm L 0 0 (x + t • b3 j)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have hfd0 : HasFDerivAt (topFaceHarm L 0 0)
        (fderiv ℝ (topFaceHarm L 0 0) (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
      simpa using ((contDiff_topFaceHarm L 0 0).differentiable (by norm_num) x).hasFDerivAt
    have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hl
    unfold dirDerivR; simpa [Function.comp_def] using hfd.deriv.symm
  rw [hline]
  fin_cases j
  · exact absurd rfl hj
  · have hpt : (fun t : ℝ => topFaceHarm L 0 0 (x + t • b3 1)) =
        fun t => (Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2)) * dirSine1D L 0 (x 2)) *
          dirSine1D L 0 (x 1 + t) := by
      ext t; unfold topFaceHarm; simp [b3, EuclideanSpace.basisFun_apply]; ring
    change |deriv (fun t : ℝ => topFaceHarm L 0 0 (x + t • b3 1)) 0| ≤ _
    rw [hpt]
    have hadd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have h1 : HasDerivAt (fun t : ℝ => dirSine1D L 0 (x 1 + t))
        (deriv (dirSine1D L 0) (x 1)) 0 := by
      have h' : HasDerivAt (dirSine1D L 0) (deriv (dirSine1D L 0) (x 1)) (x 1 + 0) := by
        simpa using ((dirSine1D_contDiff L 0).differentiable (by simp) (x 1)).hasDerivAt
      exact (h'.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    rw [(h1.const_mul _).deriv, abs_mul, abs_mul]
    calc |Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2))| * |dirSine1D L 0 (x 2)| *
          |deriv (dirSine1D L 0) (x 1)|
        ≤ Real.exp (Real.pi * Real.sqrt 2) * Real.sqrt (2 / L) *
            (Real.sqrt (2 / L) * (Real.pi / L)) :=
          mul_le_mul (mul_le_mul hsinh_b (hd_b _) (abs_nonneg _) (Real.exp_pos _).le)
            (hd'_b _) (abs_nonneg _) (by positivity)
      _ = (Real.pi / L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            Real.exp (Real.pi * Real.sqrt 2) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
  · have hpt : (fun t : ℝ => topFaceHarm L 0 0 (x + t • b3 2)) =
        fun t => (Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2)) * dirSine1D L 0 (x 1)) *
          dirSine1D L 0 (x 2 + t) := by
      ext t; unfold topFaceHarm
      have hc0 : (x + t • b3 2) 0 = x 0 := by simp [b3, EuclideanSpace.basisFun_apply]
      have hc1 : (x + t • b3 2) 1 = x 1 := by simp [b3, EuclideanSpace.basisFun_apply]
      have hc2 : (x + t • b3 2) 2 = x 2 + t := by simp [b3, EuclideanSpace.basisFun_apply]
      rw [hc0, hc1, hc2]
    change |deriv (fun t : ℝ => topFaceHarm L 0 0 (x + t • b3 2)) 0| ≤ _
    rw [hpt]
    have hadd : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have h1 : HasDerivAt (fun t : ℝ => dirSine1D L 0 (x 2 + t))
        (deriv (dirSine1D L 0) (x 2)) 0 := by
      have h' : HasDerivAt (dirSine1D L 0) (deriv (dirSine1D L 0) (x 2)) (x 2 + 0) := by
        simpa using ((dirSine1D_contDiff L 0).differentiable (by simp) (x 2)).hasDerivAt
      exact (h'.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    rw [(h1.const_mul _).deriv, abs_mul, abs_mul]
    calc |Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2))| * |dirSine1D L 0 (x 1)| *
          |deriv (dirSine1D L 0) (x 2)|
        ≤ Real.exp (Real.pi * Real.sqrt 2) * Real.sqrt (2 / L) *
            (Real.sqrt (2 / L) * (Real.pi / L)) :=
          mul_le_mul (mul_le_mul hsinh_b (hd_b _) (abs_nonneg _) (Real.exp_pos _).le)
            (hd'_b _) (abs_nonneg _) (by positivity)
      _ = (Real.pi / L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            Real.exp (Real.pi * Real.sqrt 2) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

/-- Explicit `C⁰` and transverse `C¹` derivative bounds for the weighted difference
`W(x) = (a_k(x) - b_k(x)) * (topFaceHarm L 0 0 x) ^ (k - 2)` on `closedBox3 L`. -/
lemma dfs_weight_bounds {L M_a M_da : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da) (k : ℕ)
    {ak bk : R3 → ℝ} (hak_cd : ContDiff ℝ 1 ak) (hbk_cd : ContDiff ℝ 1 bk)
    (hak_b : ∀ x ∈ closedBox3 L, |ak x| ≤ M_a) (hbk_b : ∀ x ∈ closedBox3 L, |bk x| ≤ M_a)
    (hak_d1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 ak x| ≤ M_da)
    (hbk_d1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 bk x| ≤ M_da)
    (hak_d2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 ak x| ≤ M_da)
    (hbk_d2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 bk x| ≤ M_da) :
    let W : R3 → ℝ := fun x => (ak x - bk x) * (topFaceHarm L 0 0 x) ^ (k - 2)
    let C₀ : ℝ := (2 / L) * Real.exp (Real.pi * Real.sqrt 2)
    let M_W : ℝ := 2 * M_a * C₀ ^ (k - 2)
    let M_dW : ℝ := (2 * M_da + 2 * M_a * ((k - 2 : ℕ) : ℝ) * (Real.pi / L)) * C₀ ^ (k - 2)
    ContDiff ℝ 1 W ∧
    (∀ x ∈ closedBox3 L, |W x| ≤ M_W) ∧
    (∀ x ∈ closedBox3 L, |dirDerivR b3 1 W x| ≤ M_dW) ∧
    (∀ x ∈ closedBox3 L, |dirDerivR b3 2 W x| ≤ M_dW) := by
  intro W C₀ M_W M_dW
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hlam_eq : faceHarmFreq L 0 0 * L = Real.pi * Real.sqrt 2 := by
    unfold faceHarmFreq; norm_num; field_simp [hL.ne']
  have htop_b : ∀ x ∈ closedBox3 L, |topFaceHarm L 0 0 x| ≤ C₀ := fun x hx => by
    have h := abs_topFaceHarm_le hL 0 0 hx
    rwa [hlam_eq] at h
  have hW_cd : ContDiff ℝ 1 W :=
    (hak_cd.sub hbk_cd).mul (((contDiff_topFaceHarm L 0 0).of_le (by norm_num)).pow (k - 2))
  have hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W := fun x hx => by
    dsimp only [W, M_W]
    rw [abs_mul, abs_pow]
    have hdiff : |ak x - bk x| ≤ 2 * M_a :=
      (abs_sub _ _).trans (by linarith [hak_b x hx, hbk_b x hx])
    have hpow : |topFaceHarm L 0 0 x| ^ (k - 2) ≤ C₀ ^ (k - 2) :=
      pow_le_pow_left₀ (abs_nonneg _) (htop_b x hx) (k - 2)
    exact mul_le_mul hdiff hpow (by positivity) (by positivity)
  have hderiv_j : ∀ j : Fin 3, j ≠ 0 →
      ∀ x ∈ closedBox3 L, |dirDerivR b3 j W x| ≤ M_dW := fun j hj x hx => by
    have hd_ab : |dirDerivR b3 j (fun y => ak y - bk y) x| ≤ 2 * M_da := by
      have heq : dirDerivR b3 j (fun y => ak y - bk y) x =
          dirDerivR b3 j ak x - dirDerivR b3 j bk x := by
        unfold dirDerivR
        have hfd := ((hak_cd.differentiable (by norm_num) x).hasFDerivAt).sub
          ((hbk_cd.differentiable (by norm_num) x).hasFDerivAt)
        change (fderiv ℝ (ak - bk) x) (b3 j) = _
        rw [hfd.fderiv]; rfl
      rw [heq]
      fin_cases j
      · exact absurd rfl hj
      · change |dirDerivR b3 1 ak x - dirDerivR b3 1 bk x| ≤ _
        exact (abs_sub _ _).trans (by linarith [hak_d1 x hx, hbk_d1 x hx])
      · change |dirDerivR b3 2 ak x - dirDerivR b3 2 bk x| ≤ _
        exact (abs_sub _ _).trans (by linarith [hak_d2 x hx, hbk_d2 x hx])
    have hprod_rule : dirDerivR b3 j W x =
        dirDerivR b3 j (fun y => ak y - bk y) x * (topFaceHarm L 0 0 x) ^ (k - 2) +
        (ak x - bk x) * (((k - 2 : ℕ) : ℝ) * (topFaceHarm L 0 0 x) ^ ((k - 2) - 1) *
          dirDerivR b3 j (topFaceHarm L 0 0) x) := by
      have hfd1 := ((hak_cd.sub hbk_cd).differentiable (by norm_num) x).hasFDerivAt
      have hfd_t := ((contDiff_topFaceHarm L 0 0).differentiable (by norm_num) x).hasFDerivAt
      have hfd_pow : HasFDerivAt (fun y : R3 => (topFaceHarm L 0 0 y) ^ (k - 2))
          ((((k - 2 : ℕ) : ℝ) * (topFaceHarm L 0 0 x) ^ ((k - 2) - 1)) •
            fderiv ℝ (topFaceHarm L 0 0) x) x := by
        have h1 : HasDerivAt (fun r : ℝ => r ^ (k - 2))
            (((k - 2 : ℕ) : ℝ) * (topFaceHarm L 0 0 x) ^ ((k - 2) - 1)) (topFaceHarm L 0 0 x) :=
          hasDerivAt_pow (k - 2) (topFaceHarm L 0 0 x)
        exact h1.comp_hasFDerivAt x hfd_t
      have hfdW := hfd1.mul hfd_pow
      unfold dirDerivR
      change (fderiv ℝ ((fun x => ak x - bk x) * (fun y => (topFaceHarm L 0 0 y) ^ (k - 2))) x)
        (b3 j) = _
      rw [hfdW.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hprod_rule]
    have h1 : |dirDerivR b3 j (fun y => ak y - bk y) x * (topFaceHarm L 0 0 x) ^ (k - 2)| ≤
        2 * M_da * C₀ ^ (k - 2) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hd_ab (pow_le_pow_left₀ (abs_nonneg _) (htop_b x hx) (k - 2))
        (by positivity) (by positivity)
    have h2 : |(ak x - bk x) * (((k - 2 : ℕ) : ℝ) * (topFaceHarm L 0 0 x) ^ ((k - 2) - 1) *
          dirDerivR b3 j (topFaceHarm L 0 0) x)| ≤
        2 * M_a * ((k - 2 : ℕ) : ℝ) * (Real.pi / L) * C₀ ^ (k - 2) := by
      rcases Nat.eq_zero_or_pos (k - 2) with hz | hpos
      · simp [hz]
      · rw [abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (a := ((k - 2 : ℕ) : ℝ)) (Nat.cast_nonneg _)]
        have hdiff : |ak x - bk x| ≤ 2 * M_a :=
          (abs_sub _ _).trans (by linarith [hak_b x hx, hbk_b x hx])
        have hdt := abs_dirDerivR_topFaceHarm_zero_zero_le hL j hj hx
        have hpow_eq : C₀ ^ ((k - 2) - 1) * C₀ = C₀ ^ (k - 2) := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        have hpow : |topFaceHarm L 0 0 x| ^ ((k - 2) - 1) ≤ C₀ ^ ((k - 2) - 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (htop_b x hx) _
        calc |ak x - bk x| * (((k - 2 : ℕ) : ℝ) * |topFaceHarm L 0 0 x| ^ ((k - 2) - 1) *
              |dirDerivR b3 j (topFaceHarm L 0 0) x|)
            ≤ (2 * M_a) * (((k - 2 : ℕ) : ℝ) * C₀ ^ ((k - 2) - 1) * ((Real.pi / L) * C₀)) := by
              refine mul_le_mul hdiff ?_ (by positivity) (by positivity)
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
                (by simpa [C₀, mul_assoc] using hdt) (abs_nonneg _) (by positivity)
          _ = 2 * M_a * ((k - 2 : ℕ) : ℝ) * (Real.pi / L) * (C₀ ^ ((k - 2) - 1) * C₀) := by ring
          _ = 2 * M_a * ((k - 2 : ℕ) : ℝ) * (Real.pi / L) * C₀ ^ (k - 2) := by rw [hpow_eq]
    exact (abs_add_le _ _).trans (by dsimp only [M_dW]; linarith)
  exact ⟨hW_cd, hW_b, hderiv_j 1 (by decide), hderiv_j 2 (by decide)⟩

/-- Explicit closed-form double-logarithmic `H⁻¹` stability constant for disjoint single-face
`F_+ × F_-` (`F_+ ∩ F_- = ∅`, `dist(F_+, F_-) = L > 0`) 3D polynomial semilinear Calderón. -/
noncomputable def disjointFacePolyStabConst (L M_a M_da : ℝ) (N k : ℕ) : ℝ :=
  let C₀ : ℝ := (2 / L) * Real.exp (Real.pi * Real.sqrt 2)
  let M_W : ℝ := 2 * M_a * C₀ ^ (k - 2)
  let M_dW : ℝ := (2 * M_da + 2 * M_a * ((k - 2 : ℕ) : ℝ) * (Real.pi / L)) * C₀ ^ (k - 2)
  let ρ_L : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  let D_N : ℝ := 24 * ((k : ℝ) + 1) ^ 2
  let A_req : ℝ := max 1 (2 * D_N * (16 * (5 + L) ^ 2 +
    (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20))
  let T₀ : ℝ := max 32 (max (8 * Real.log ρ_L) (max (4 * D_N) (5040 * A_req)))
  let C_small : ℝ := M_W * Real.sqrt (L ^ 3) * T₀ ^ (1 / 5 : ℝ)
  let C_data : ℝ := 4 * L ^ 2 * disjointLinConst L M_a N k * (1 + 20 / L) *
    max 1 (16 / L) ^ (2 * k) * Real.exp (10 * (k : ℝ)) * (8 * ((k : ℝ) + 1) ^ 2)
  let C_mom : ℝ := C_data + Real.sqrt (2 * D_N) *
    (64 * Real.pi * L ^ 2 * M_W * (9 + L) ^ 3 +
      (112 * L ^ 2 / Real.pi) * M_W +
      (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW))
  let C_B1 : ℝ := 2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
    ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
  let C_B2 : ℝ := 6144 * C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)
  let C_large : ℝ := C_B1 + C_B2 + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3)
  max C_small C_large

private lemma dfs_log_log_gt_one {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) :
    3 < Real.log (1 / δ) ∧ 1 < Real.log (Real.log (1 / δ)) := by
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 3 < 27 := by
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have h27 : (27 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos]; linarith
  have hS : 3 < Real.log (1 / δ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  have hT : 1 < Real.log (Real.log (1 / δ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  exact ⟨hS, hT⟩

private lemma dfs_log_rho_gt_one {L : ℝ} (hL : 0 < L) :
    1 < Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1)) := by
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hden : 0 < Real.exp L - 1 := by linarith
  have hgt3 : 3 < (3 * Real.exp L + 1) / (Real.exp L - 1) := by
    rw [lt_div_iff₀ hden]; linarith
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith

private lemma dfs_data_term_le {L M_a δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) (N k p q n N_idx : ℕ)
    (hN1 : 1 ≤ N_idx) (hpq_le : 4 * (p + q + 3) ≤ N_idx)
    (hN_ub : (N_idx : ℝ) ≤ Real.log (1 / δ) / (24 * ((k : ℝ) + 1) ^ 2)) :
    let c : ℝ := symRateParam L p q n
    let K : ℕ := symK c N_idx
    let d_p : ℕ := N_idx + K + p + 2
    let d_q : ℕ := N_idx + K + q + 2
    let C_data : ℝ := 4 * L ^ 2 * disjointLinConst L M_a N k * (1 + 20 / L) *
      max 1 (16 / L) ^ (2 * k) * Real.exp (10 * (k : ℝ)) * (8 * ((k : ℝ) + 1) ^ 2)
    4 * L ^ 2 * (disjointLinConst L M_a N k * (1 + faceHarmFreq L d_p d_q) *
      (max 1 (16 / L) * Real.exp (faceHarmFreq L N_idx K * L)) ^ (2 * k) *
      δ ^ (1 / ((k : ℝ) + 1))) ≤
      C_data * Real.exp (((n : ℝ) + 2) * L) / Real.sqrt (Real.log (1 / δ)) := by
  intro c K d_p d_q C_data
  set S : ℝ := Real.log (1 / δ)
  have hS3 : 3 < S := (dfs_log_log_gt_one hδ_pos hδ_le).1
  have hS_pos : 0 < S := by linarith
  have hpi_sq2 : Real.pi * Real.sqrt 2 ≤ 5 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : (Real.pi * Real.sqrt 2) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
  have hK_le : K ≤ N_idx := Nat.sub_le _ _
  -- Bound `faceHarmFreq L N_idx K * L ≤ 5 * (N_idx + 1)`:
  have hlam1_le : faceHarmFreq L N_idx K * L ≤ 5 * ((N_idx : ℝ) + 1) := by
    unfold faceHarmFreq
    have hK_r : (K : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hK_le
    have hsq : ((N_idx : ℝ) + 1) ^ 2 + ((K : ℝ) + 1) ^ 2 ≤ 2 * ((N_idx : ℝ) + 1) ^ 2 := by
      nlinarith [(Nat.cast_nonneg N_idx : (0 : ℝ) ≤ (N_idx : ℝ)),
        (Nat.cast_nonneg K : (0 : ℝ) ≤ (K : ℝ))]
    have hrt : Real.sqrt (((N_idx : ℝ) + 1) ^ 2 + ((K : ℝ) + 1) ^ 2) ≤
        Real.sqrt 2 * ((N_idx : ℝ) + 1) := by
      calc Real.sqrt (((N_idx : ℝ) + 1) ^ 2 + ((K : ℝ) + 1) ^ 2)
          ≤ Real.sqrt (2 * ((N_idx : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt (((N_idx : ℝ) + 1) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * ((N_idx : ℝ) + 1) := by rw [Real.sqrt_sq (by positivity)]
    have hrew : Real.pi / L * Real.sqrt (((N_idx : ℝ) + 1) ^ 2 + ((K : ℝ) + 1) ^ 2) * L =
        Real.pi * Real.sqrt (((N_idx : ℝ) + 1) ^ 2 + ((K : ℝ) + 1) ^ 2) := by
      field_simp [hL.ne']
    rw [hrew]
    calc Real.pi * Real.sqrt (((N_idx : ℝ) + 1) ^ 2 + ((K : ℝ) + 1) ^ 2)
        ≤ Real.pi * (Real.sqrt 2 * ((N_idx : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hrt Real.pi_pos.le
      _ = (Real.pi * Real.sqrt 2) * ((N_idx : ℝ) + 1) := by ring
      _ ≤ 5 * ((N_idx : ℝ) + 1) := mul_le_mul_of_nonneg_right hpi_sq2 (by positivity)
  -- Bound `1 + faceHarmFreq L d_p d_q ≤ (1 + 20 / L) * S`:
  have hlam0_le : 1 + faceHarmFreq L d_p d_q ≤ (1 + 20 / L) * S := by
    have hdp_le : d_p + 1 ≤ 4 * N_idx := by dsimp only [d_p]; omega
    have hdq_le : d_q + 1 ≤ 4 * N_idx := by dsimp only [d_q]; omega
    have hdp_r : (d_p : ℝ) + 1 ≤ 4 * (N_idx : ℝ) := by exact_mod_cast hdp_le
    have hdq_r : (d_q : ℝ) + 1 ≤ 4 * (N_idx : ℝ) := by exact_mod_cast hdq_le
    have hsq : ((d_p : ℝ) + 1) ^ 2 + ((d_q : ℝ) + 1) ^ 2 ≤ 2 * (4 * (N_idx : ℝ)) ^ 2 := by
      have ha := pow_le_pow_left₀ (by positivity) hdp_r 2
      have hb := pow_le_pow_left₀ (by positivity) hdq_r 2
      linarith
    have hrt : Real.sqrt (((d_p : ℝ) + 1) ^ 2 + ((d_q : ℝ) + 1) ^ 2) ≤
        Real.sqrt 2 * (4 * (N_idx : ℝ)) := by
      calc _ ≤ Real.sqrt (2 * (4 * (N_idx : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt ((4 * (N_idx : ℝ)) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (4 * (N_idx : ℝ)) := by rw [Real.sqrt_sq (by positivity)]
    have hN_le_S : (N_idx : ℝ) ≤ S := by
      have hden : (1 : ℝ) ≤ 24 * ((k : ℝ) + 1) ^ 2 := by
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      exact hN_ub.trans (div_le_self hS_pos.le hden)
    have hf0 : faceHarmFreq L d_p d_q ≤ (20 / L) * S := by
      unfold faceHarmFreq
      calc (Real.pi / L) * Real.sqrt (((d_p : ℝ) + 1) ^ 2 + ((d_q : ℝ) + 1) ^ 2)
          ≤ (Real.pi / L) * (Real.sqrt 2 * (4 * (N_idx : ℝ))) :=
            mul_le_mul_of_nonneg_left hrt (by positivity)
        _ = (4 / L) * (Real.pi * Real.sqrt 2) * (N_idx : ℝ) := by ring
        _ ≤ (4 / L) * 5 * S :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpi_sq2 (by positivity)) hN_le_S
              (Nat.cast_nonneg _) (by positivity)
        _ = (20 / L) * S := by ring
    linarith
  -- Exponential cancellation `exp(2 * k * lam1 * L) * δ ^ (1 / (k + 1))`:
  have hexp_cancel : Real.exp (faceHarmFreq L N_idx K * L) ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)) ≤
      Real.exp (10 * (k : ℝ)) * Real.exp (-S / (2 * ((k : ℝ) + 1))) := by
    have hδ_exp : δ ^ (1 / ((k : ℝ) + 1)) = Real.exp (-S / ((k : ℝ) + 1)) := by
      rw [Real.rpow_def_of_pos hδ_pos]
      congr 1
      have hlog : Real.log δ = -S := by
        dsimp only [S]; rw [one_div, Real.log_inv, neg_neg]
      rw [hlog]; ring
    rw [← Real.exp_nat_mul, hδ_exp, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ((2 * k : ℕ) : ℝ) * (faceHarmFreq L N_idx K * L) ≤
        10 * (k : ℝ) + 10 * (k : ℝ) * (N_idx : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hlam1_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      linarith
    have h2 : 10 * (k : ℝ) * (N_idx : ℝ) ≤ S / (2 * ((k : ℝ) + 1)) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hN_ub (by positivity : (0 : ℝ) ≤ 10 * (k : ℝ))
      refine hmul.trans ?_
      have hcmp : 10 * (k : ℝ) * (S / (24 * ((k : ℝ) + 1) ^ 2)) ≤ S / (2 * ((k : ℝ) + 1)) := by
        have hrew : 10 * (k : ℝ) * (S / (24 * ((k : ℝ) + 1) ^ 2)) =
            (10 * (k : ℝ) / (24 * ((k : ℝ) + 1) ^ 2)) * S := by ring
        have hrew2 : S / (2 * ((k : ℝ) + 1)) = (1 / (2 * ((k : ℝ) + 1))) * S := by ring
        rw [hrew, hrew2]
        refine mul_le_mul_of_nonneg_right ?_ hS_pos.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      exact hcmp
    have h3 : S / (2 * ((k : ℝ) + 1)) + (-S / ((k : ℝ) + 1)) = -S / (2 * ((k : ℝ) + 1)) := by
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    linarith
  -- Bound `S * exp(-S / (2 * (k + 1))) ≤ 8 * (k + 1) ^ 2 / √S`:
  have hS_exp : S * Real.exp (-S / (2 * ((k : ℝ) + 1))) ≤
      8 * ((k : ℝ) + 1) ^ 2 / Real.sqrt S := by
    set u : ℝ := S / (2 * ((k : ℝ) + 1))
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hpow2 : u ^ 2 / 2 ≤ Real.exp u := by
      simpa [Nat.factorial] using dfs_pow_div_factorial_le_exp hu_pos.le 2
    have hneg : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 2), inv_mul_le_iff₀ (Real.exp_pos u)]
      linarith
    have heq_neg : -S / (2 * ((k : ℝ) + 1)) = -u := by dsimp only [u]; ring
    rw [heq_neg]
    have hsqS_le : Real.sqrt S ≤ S := by
      have : S ≤ S ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hS_pos.le)
    calc S * Real.exp (-u)
        ≤ S * (2 / u ^ 2) := mul_le_mul_of_nonneg_left hneg hS_pos.le
      _ = 8 * ((k : ℝ) + 1) ^ 2 / S := by
          dsimp only [u]; field_simp [hS_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
      _ ≤ 8 * ((k : ℝ) + 1) ^ 2 / Real.sqrt S :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hS_pos) hsqS_le
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
  have hlin_nn : 0 ≤ disjointLinConst L M_a N k := disjointLinConst_nonneg hL hMa N k
  rw [mul_pow]
  calc 4 * L ^ 2 * (disjointLinConst L M_a N k * (1 + faceHarmFreq L d_p d_q) *
          (max 1 (16 / L) ^ (2 * k) * Real.exp (faceHarmFreq L N_idx K * L) ^ (2 * k)) *
          δ ^ (1 / ((k : ℝ) + 1)))
      = (4 * L ^ 2 * disjointLinConst L M_a N k * max 1 (16 / L) ^ (2 * k)) *
          ((1 + faceHarmFreq L d_p d_q) *
            (Real.exp (faceHarmFreq L N_idx K * L) ^ (2 * k) * δ ^ (1 / ((k : ℝ) + 1)))) := by
        ring
    _ ≤ (4 * L ^ 2 * disjointLinConst L M_a N k * max 1 (16 / L) ^ (2 * k)) *
          (((1 + 20 / L) * S) *
            (Real.exp (10 * (k : ℝ)) * Real.exp (-S / (2 * ((k : ℝ) + 1))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hlam0_le hexp_cancel (by positivity) (by positivity))
          (by positivity)
    _ = (4 * L ^ 2 * disjointLinConst L M_a N k * (1 + 20 / L) * max 1 (16 / L) ^ (2 * k) *
          Real.exp (10 * (k : ℝ))) * (S * Real.exp (-S / (2 * ((k : ℝ) + 1)))) := by ring
    _ ≤ (4 * L ^ 2 * disjointLinConst L M_a N k * (1 + 20 / L) * max 1 (16 / L) ^ (2 * k) *
          Real.exp (10 * (k : ℝ))) * (8 * ((k : ℝ) + 1) ^ 2 / Real.sqrt S) :=
        mul_le_mul_of_nonneg_left hS_exp (by positivity)
    _ = (C_data / Real.sqrt S) * 1 := by dsimp only [C_data]; ring
    _ ≤ (C_data / Real.sqrt S) * Real.exp (((n : ℝ) + 2) * L) :=
        mul_le_mul_of_nonneg_left h1_le_exp (by dsimp only [C_data]; positivity)
    _ = C_data * Real.exp (((n : ℝ) + 2) * L) / Real.sqrt S := by ring

private lemma dfs_large_T_low_mode_bound
    {L M_a δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27) (hδ_le1 : δ ≤ 1)
    (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_disjoint : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {W : R3 → ℝ} (hW_cd : ContDiff ℝ 1 W)
    (hW_eq : W = fun x => (a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2))
    {M_W M_dW : ℝ} (hMW_nn : 0 ≤ M_W) (hMdW_nn : 0 ≤ M_dW)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW1_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 W x| ≤ M_dW)
    (hdW2_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 W x| ≤ M_dW)
    (hT_ge : max 32 (max (8 * Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1)))
      (max (4 * (24 * ((k : ℝ) + 1) ^ 2))
        (5040 * max 1 (2 * (24 * ((k : ℝ) + 1) ^ 2) *
          (16 * (5 + L) ^ 2 + (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20))))) ≤
      Real.log (Real.log (1 / δ)))
    (m : Fin 3 → ℕ)
    (hm : ∀ j : Fin 3, m j < Nat.floor ((Real.log (Real.log (1 / δ))) ^ (1 / 5 : ℝ))) :
    let S : ℝ := Real.log (1 / δ)
    let T : ℝ := Real.log S
    let ρ_L : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
    let D_N : ℝ := 24 * ((k : ℝ) + 1) ^ 2
    let C_data : ℝ := 4 * L ^ 2 * disjointLinConst L M_a N k * (1 + 20 / L) *
      max 1 (16 / L) ^ (2 * k) * Real.exp (10 * (k : ℝ)) * (8 * ((k : ℝ) + 1) ^ 2)
    let C_mom : ℝ := C_data + Real.sqrt (2 * D_N) *
      (64 * Real.pi * L ^ 2 * M_W * (9 + L) ^ 3 +
        (112 * L ^ 2 / Real.pi) * M_W +
        (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW))
    let C_B1 : ℝ := 2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
      ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
    let C_B2 : ℝ := 6144 * C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)
    |dirSineCoeff L W m| ≤ (C_B1 + C_B2) * T ^ (-(3 / 5 : ℝ)) := by
  intro S T ρ_L D_N C_data C_mom C_B1 C_B2
  have ⟨hS3, hT1⟩ := dfs_log_log_gt_one hδ_pos hδ_le
  have hS_pos : 0 < S := by linarith
  have hT_pos : 0 < T := by linarith
  have hexpT : Real.exp T = S := Real.exp_log hS_pos
  have hlog_rho : 1 < Real.log ρ_L := dfs_log_rho_gt_one hL
  have hρ_pos : 0 < ρ_L := by
    dsimp only [ρ_L]; exact div_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr hL])
  have hDN_pos : 0 < D_N := by dsimp only [D_N]; positivity
  set A_req : ℝ := max 1 (2 * D_N * (16 * (5 + L) ^ 2 +
    (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20))
  have hT_ge32 : 32 ≤ T := (le_max_left _ _).trans hT_ge
  have hT_ge_rho : 8 * Real.log ρ_L ≤ T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
  have hT_ge_DN : 4 * D_N ≤ T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT_ge
  have hT_ge_A : 5040 * A_req ≤ T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT_ge
  have hS_ge_AT6 : A_req * T ^ 6 ≤ S := by
    have h7 : T ^ 7 / 5040 ≤ S := by
      rw [← hexpT]
      simpa [Nat.factorial] using dfs_pow_div_factorial_le_exp hT_pos.le 7
    have hA_le : A_req ≤ T / 5040 := by linarith
    calc A_req * T ^ 6 ≤ (T / 5040) * T ^ 6 := mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = T ^ 7 / 5040 := by ring
      _ ≤ S := h7
  set M : ℕ := Nat.floor (T ^ (1 / 5 : ℝ))
  set K : ℕ := Nat.floor (T / (4 * Real.log ρ_L))
  set N_idx : ℕ := Nat.floor (S / D_N)
  have hT15_ge2 : (2 : ℝ) ≤ T ^ (1 / 5 : ℝ) := by
    have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
    have h1 : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← h32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hT_ge32 (by norm_num)
  have hM_le : (M : ℝ) ≤ T ^ (1 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hT_pos.le _)
  have hM_le_T : (M : ℝ) ≤ T := by
    have h1 : T ^ (1 / 5 : ℝ) ≤ T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)
    rw [Real.rpow_one] at h1
    exact hM_le.trans h1
  have hK_le : (K : ℝ) ≤ T / (4 * Real.log ρ_L) := Nat.floor_le (by positivity)
  have hK_ge : T / (8 * Real.log ρ_L) ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (T / (4 * Real.log ρ_L))
    have h2 : (2 : ℝ) ≤ T / (4 * Real.log ρ_L) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hhalf : T / (8 * Real.log ρ_L) = (T / (4 * Real.log ρ_L)) / 2 := by ring
    dsimp only [K]; linarith
  have hK_ge2 : 2 ≤ K := by
    rw [Nat.le_floor_iff (by positivity)]
    norm_num
    rw [le_div_iff₀ (by positivity)]; linarith
  have hK_le_T : (K : ℝ) ≤ T := by
    have h1 : 1 ≤ 4 * Real.log ρ_L := by linarith
    exact hK_le.trans (div_le_self hT_pos.le h1)
  have hS_ge_4DN : 4 * D_N ≤ S := by
    have h1 : T ≤ Real.exp T := (Real.add_one_le_exp T).trans' (by linarith)
    rw [hexpT] at h1; linarith
  have hN_le : (N_idx : ℝ) ≤ S / D_N := Nat.floor_le (by positivity)
  have hN_ge : S / (2 * D_N) ≤ (N_idx : ℝ) := by
    have hlt := Nat.lt_floor_add_one (S / D_N)
    have h4 : (4 : ℝ) ≤ S / D_N := by rw [le_div_iff₀ hDN_pos]; linarith
    have hhalf : S / (2 * D_N) = (S / D_N) / 2 := by field_simp [hDN_pos.ne']
    dsimp only [N_idx]; linarith
  have hN_ge1 : 1 ≤ N_idx := by
    have h1 : (1 : ℝ) ≤ S / D_N := by rw [one_le_div hDN_pos]; linarith
    exact Nat.le_floor (by norm_cast)
  have hN_ge_AT6 : (16 * (5 + L) ^ 2 + (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20) * T ^ 6 ≤
      (N_idx : ℝ) := by
    have hA_ge : 2 * D_N * (16 * (5 + L) ^ 2 + (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20) ≤
        A_req := le_max_right _ _
    have h1 : 2 * D_N * ((16 * (5 + L) ^ 2 + (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20) * T ^ 6) ≤
        S := by
      calc 2 * D_N * ((16 * (5 + L) ^ 2 + (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20) * T ^ 6)
          = (2 * D_N * (16 * (5 + L) ^ 2 +
              (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20)) * T ^ 6 := by
            ring
        _ ≤ A_req * T ^ 6 := mul_le_mul_of_nonneg_right hA_ge (by positivity)
        _ ≤ S := hS_ge_AT6
    exact ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hN_ge
  set E_low : ℝ := (C_B1 + C_B2) * T ^ (-(3 / 5 : ℝ))
  have hm_eq : m = ![m 0, m 1, m 2] := by
    ext j; fin_cases j <;> rfl
  rw [hm_eq]
  set m₀ := m 0; set p := m 1; set q := m 2
  have hm0_lt : (m₀ : ℝ) < (M : ℝ) := by exact_mod_cast hm 0
  have hp_lt : (p : ℝ) < (M : ℝ) := by exact_mod_cast hm 1
  have hq_lt : (q : ℝ) < (M : ℝ) := by exact_mod_cast hm 2
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith
  have hT_pow_mono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab =>
    pow_le_pow_right₀ hT_ge1 hab
  have hmoment : ∀ n : ℕ, n ≤ K →
      |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
        (C_mom * T ^ 3 / Real.sqrt S) * Real.exp (((n : ℝ) + 2) * L) := fun n hnK => by
    have hn_le : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
    have hc_le : symRateParam L p q n ≤ (5 + L) * T := by
      have h1 := symRateParam_le hL p q n
      have hLT : L ≤ L * T := le_mul_of_one_le_right hL.le hT_ge1
      linarith only [h1, hp_lt, hq_lt, hM_le_T, hn_le, hK_le_T, hT_ge1, hLT]
    have hM_tri : 2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6 ≤ (9 + L) * T := by
      have hLT : L ≤ L * T := le_mul_of_one_le_right hL.le hT_ge1
      linarith only [hp_lt, hq_lt, hM_le_T, hn_le, hK_le_T, hT_ge32, hLT]
    have hc_pq4 : symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4 ≤ (9 + L) * T := by
      have h1 := symRateParam_le hL p q n
      linarith only [h1, hM_tri]
    have hΔ_le : 4 * symDelta (symRateParam L p q n) N_idx ≤ N_idx := by
      have hsqN : 4 * symRateParam L p q n ≤ Real.sqrt (N_idx : ℝ) := by
        have hsq : (4 * symRateParam L p q n) ^ 2 ≤ (N_idx : ℝ) := by
          have h1 : (4 * symRateParam L p q n) ^ 2 ≤ 16 * (5 + L) ^ 2 * T ^ 2 := by
            have hc_nn := symRateParam_nonneg L p q n
            have hmul := mul_le_mul_of_nonneg_left hc_le (by norm_num : (0 : ℝ) ≤ 4)
            calc (4 * symRateParam L p q n) ^ 2
                ≤ (4 * ((5 + L) * T)) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
              _ = 16 * (5 + L) ^ 2 * T ^ 2 := by ring
          have hT26 : T ^ 2 ≤ T ^ 6 := hT_pow_mono 2 6 (by decide)
          have h2 : 16 * (5 + L) ^ 2 * T ^ 2 ≤ 16 * (5 + L) ^ 2 * T ^ 6 :=
            mul_le_mul_of_nonneg_left hT26 (by positivity)
          have h3 : 16 * (5 + L) ^ 2 * T ^ 6 ≤ (N_idx : ℝ) := by
            have hpos : 0 ≤ ((2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20) * T ^ 6 := by positivity
            linarith only [hN_ge_AT6, hpos]
          exact (h1.trans h2).trans h3
        exact (Real.sqrt_sq (by linarith only [symRateParam_nonneg L p q n])).symm.trans_le
          (Real.sqrt_le_sqrt hsq)
      have hfl : (symDelta (symRateParam L p q n) N_idx : ℝ) ≤
          symRateParam L p q n * Real.sqrt (N_idx : ℝ) :=
        Nat.floor_le (mul_nonneg (symRateParam_nonneg L p q n) (Real.sqrt_nonneg _))
      have hreal : (4 * symDelta (symRateParam L p q n) N_idx : ℝ) ≤ (N_idx : ℝ) := by
        calc 4 * (symDelta (symRateParam L p q n) N_idx : ℝ)
            ≤ (4 * symRateParam L p q n) * Real.sqrt (N_idx : ℝ) := by linarith only [hfl]
          _ ≤ Real.sqrt (N_idx : ℝ) * Real.sqrt (N_idx : ℝ) :=
              mul_le_mul_of_nonneg_right hsqN (Real.sqrt_nonneg _)
          _ = (N_idx : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      exact_mod_cast hreal
    have hpq_le : 4 * (p + q + 3) ≤ N_idx := by
      have h1 : ((4 * (p + q + 3) : ℕ) : ℝ) ≤ 20 * T := by
        push_cast; linarith only [hp_lt, hq_lt, hM_le_T, hT_ge32]
      have hT16 : T ≤ T ^ 6 := by simpa [pow_one] using hT_pow_mono 1 6 (by decide)
      have hreal : ((4 * (p + q + 3) : ℕ) : ℝ) ≤ (N_idx : ℝ) := by
        have h2 : 20 * T ≤ 20 * T ^ 6 := mul_le_mul_of_nonneg_left hT16 (by norm_num)
        have h3 : 20 * T ^ 6 ≤ (N_idx : ℝ) := by
          have hpos : 0 ≤ (16 * (5 + L) ^ 2 + (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6) *
              T ^ 6 := by positivity
          linarith only [hN_ge_AT6, hpos]
        exact (h1.trans h2).trans h3
      exact_mod_cast hreal
    have hfreq_le : (2 * Real.pi / L) *
        (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
      have hsq : ((2 * Real.pi / L) *
          (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3) ^ 2 ≤ (N_idx : ℝ) := by
        have h1 : (2 * Real.pi / L) * (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3 ≤
            (2 * Real.pi / L) * ((9 + L) * T) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith only [symRateParam_nonneg L p q n,
              (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ)),
              (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]) hc_pq4 3)
            (by positivity)
        have h3 : (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 * T ^ 6 ≤ (N_idx : ℝ) := by
          have hpos : 0 ≤ (16 * (5 + L) ^ 2 + 20) * T ^ 6 := by positivity
          linarith only [hN_ge_AT6, hpos]
        calc ((2 * Real.pi / L) * (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3) ^ 2
            ≤ ((2 * Real.pi / L) * ((9 + L) * T) ^ 3) ^ 2 :=
              pow_le_pow_left₀ (by
                have hnn := symRateParam_nonneg L p q n
                have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
                have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
                positivity) h1 2
          _ = (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 * T ^ 6 := by ring
          _ ≤ (N_idx : ℝ) := h3
      have hnn := symRateParam_nonneg L p q n
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hmult := disjointFace_multilinear_bound_of_DtN hL hMa hδ_pos hδ_le1 hk2 hkN
      ha_c hb_c ha_b hb_b hagree hDtN_disjoint N_idx (symK (symRateParam L p q n) N_idx)
      (N_idx + symK (symRateParam L p q n) N_idx + p + 2)
      (N_idx + symK (symRateParam L p q n) N_idx + q + 2)
    have hW_pt : ∀ x : R3, (a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2) = W x :=
      fun x => (congrFun hW_eq x).symm
    simp_rw [hW_pt] at hmult
    have hlap := disjointFace_laplace_moment_bound hL hMW_nn hMdW_nn hW_cd hW_b hdW1_b hdW2_b
      p q n N_idx hN_ge1 hΔ_le hpq_le hfreq_le hmult
    have hdata := dfs_data_term_le hL hMa hδ_pos hδ_le N k p q n N_idx hN_ge1 hpq_le hN_le
    have hinv_sqN : 1 / Real.sqrt (N_idx : ℝ) ≤ Real.sqrt (2 * D_N) / Real.sqrt S := by
      have h1 : Real.sqrt S / Real.sqrt (2 * D_N) ≤ Real.sqrt (N_idx : ℝ) := by
        rw [← Real.sqrt_div hS_pos.le]; exact Real.sqrt_le_sqrt hN_ge
      have hN_pos_r : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos_r) (Real.sqrt_pos.mpr hS_pos)]
      have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 * D_N))
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'] at this
      linarith
    have hT3_ge1 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT_ge1
    have hM3 : (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 ≤ (9 + L) ^ 3 * T ^ 3 := by
      calc (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3
          ≤ ((9 + L) * T) ^ 3 := pow_le_pow_left₀ (by positivity) hM_tri 3
        _ = (9 + L) ^ 3 * T ^ 3 := by ring
    have hcoeff_bd : (64 * Real.pi * L ^ 2 * M_W *
          (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
        (112 * L ^ 2 / Real.pi) * M_W +
        (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW)) ≤
        (64 * Real.pi * L ^ 2 * M_W * (9 + L) ^ 3 +
          (112 * L ^ 2 / Real.pi) * M_W +
          (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW)) * T ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hM3 (by positivity : 0 ≤ 64 * Real.pi * L ^ 2 * M_W)
      have h2 : (112 * L ^ 2 / Real.pi) * M_W ≤ (112 * L ^ 2 / Real.pi) * M_W * T ^ 3 :=
        le_mul_of_one_le_right (by positivity) hT3_ge1
      have h3 : (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW) ≤
          (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW) * T ^ 3 :=
        le_mul_of_one_le_right (by positivity) hT3_ge1
      linarith
    have hdata_T3 : C_data * Real.exp (((n : ℝ) + 2) * L) / Real.sqrt S ≤
        C_data * T ^ 3 * Real.exp (((n : ℝ) + 2) * L) / Real.sqrt S := by
      have hcd_nn : 0 ≤ C_data := by
        dsimp only [C_data]; have := disjointLinConst_nonneg hL hMa N k; positivity
      have h1 : C_data ≤ C_data * T ^ 3 := le_mul_of_one_le_right hcd_nn hT3_ge1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    set B_tail : ℝ := 64 * Real.pi * L ^ 2 * M_W * (9 + L) ^ 3 +
      (112 * L ^ 2 / Real.pi) * M_W + (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW)
    have htail_bd : (64 * Real.pi * L ^ 2 * M_W *
          (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
        (112 * L ^ 2 / Real.pi) * M_W +
        (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW)) *
        Real.exp (((n : ℝ) + 2) * L) / Real.sqrt (N_idx : ℝ) ≤
        (Real.sqrt (2 * D_N) * B_tail * T ^ 3 / Real.sqrt S) *
          Real.exp (((n : ℝ) + 2) * L) := by
      have hrew : ∀ a b c : ℝ, a * b / c = (a * b) * (1 / c) := fun a b c => by ring
      rw [hrew]
      calc _ ≤ (B_tail * T ^ 3 * Real.exp (((n : ℝ) + 2) * L)) *
              (Real.sqrt (2 * D_N) / Real.sqrt S) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_bd (Real.exp_pos _).le) hinv_sqN
              (by positivity) (by dsimp only [B_tail]; positivity)
        _ = _ := by ring
    refine hlap.trans ((add_le_add (hdata.trans hdata_T3) htail_bd).trans_eq ?_)
    dsimp only [C_mom, B_tail]; ring
  have hη_nn : 0 ≤ C_mom * T ^ 3 / Real.sqrt S := by
    dsimp only [C_mom, C_data]; have := disjointLinConst_nonneg hL hMa N k; positivity
  have hbern := abs_dirSineCoeff_le_of_laplace_moments hL hMW_nn hη_nn
    hW_cd.continuous hW_b m₀ p q K hK_ge2 hmoment
  -- Bound Bernstein Term 1 by `C_B1 * T ^ (-3 / 5)`:
  have hB1 : (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
        ((Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2)) /
        (8 * (K : ℝ)) ≤
      C_B1 * T ^ (-(3 / 5 : ℝ)) := by
    have hm01 : (m₀ : ℝ) + 1 ≤ T ^ (1 / 5 : ℝ) := by
      have hm0_nat : m₀ + 1 ≤ M := hm 0
      have hm0_r : (m₀ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm0_nat
      exact hm0_r.trans hM_le
    have hT15_ge1 : (1 : ℝ) ≤ T ^ (1 / 5 : ℝ) := by linarith
    have hT25_eq : (T ^ (1 / 5 : ℝ)) ^ 2 = T ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have hT15_le_T25 : T ^ (1 / 5 : ℝ) ≤ T ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)
    have hT25_ge1 : (1 : ℝ) ≤ T ^ (2 / 5 : ℝ) := hT15_ge1.trans hT15_le_T25
    have hω : Real.pi * ((m₀ : ℝ) + 1) / L ≤ (Real.pi / L) * T ^ (1 / 5 : ℝ) := by
      have : Real.pi * ((m₀ : ℝ) + 1) / L = (Real.pi / L) * ((m₀ : ℝ) + 1) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm01 (by positivity)
    have hquad : (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2 ≤
        ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * T ^ (2 / 5 : ℝ) := by
      have h1 : (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 ≤ (Real.pi / L) ^ 2 * T ^ (2 / 5 : ℝ) := by
        calc (Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2
            ≤ ((Real.pi / L) * T ^ (1 / 5 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hω 2
          _ = (Real.pi / L) ^ 2 * (T ^ (1 / 5 : ℝ)) ^ 2 := mul_pow _ _ 2
          _ = (Real.pi / L) ^ 2 * T ^ (2 / 5 : ℝ) := by rw [hT25_eq]
      have h2 : 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) ≤ 3 * (Real.pi / L) * T ^ (2 / 5 : ℝ) := by
        calc 3 * (Real.pi * ((m₀ : ℝ) + 1) / L)
            ≤ 3 * ((Real.pi / L) * T ^ (1 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left hω (by norm_num)
          _ ≤ 3 * ((Real.pi / L) * T ^ (2 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT15_le_T25 (by positivity))
                (by norm_num)
          _ = 3 * (Real.pi / L) * T ^ (2 / 5 : ℝ) := by ring
      have h3 : (2 : ℝ) ≤ 2 * T ^ (2 / 5 : ℝ) := by linarith
      linarith
    have h8K : T / Real.log ρ_L ≤ 8 * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_ge (by norm_num : (0 : ℝ) ≤ 8)
      have hrew : 8 * (T / (8 * Real.log ρ_L)) = T / Real.log ρ_L := by ring
      linarith
    have hdiv_rpow : T ^ (2 / 5 : ℝ) / T = T ^ (-(3 / 5 : ℝ)) := by
      have hT1e : T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      conv_lhs => arg 2; rw [hT1e]
      rw [← Real.rpow_sub hT_pos]; norm_num
    have hK_pos_r : (0 : ℝ) < 8 * (K : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
      linarith
    calc (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
          ((Real.pi * ((m₀ : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m₀ : ℝ) + 1) / L) + 2)) /
          (8 * (K : ℝ))
        ≤ (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
            (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * T ^ (2 / 5 : ℝ))) /
            (T / Real.log ρ_L) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquad (by positivity))
            hK_pos_r.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h8K)
      _ = C_B1 * (T ^ (2 / 5 : ℝ) / T) := by
          dsimp only [C_B1]; field_simp [hT_pos.ne', (by linarith : Real.log ρ_L ≠ 0)]
      _ = C_B1 * T ^ (-(3 / 5 : ℝ)) := by rw [hdiv_rpow]
  -- Bound Bernstein Term 2 by `C_B2 * T ^ (-3 / 5)`:
  have hB2 : (C_mom * T ^ 3 / Real.sqrt S) * Real.exp (2 * L) * Real.sqrt (2 / L) *
        ρ_L ^ K ≤ C_B2 * T ^ (-(3 / 5 : ℝ)) := by
    have hρK : ρ_L ^ K ≤ Real.exp (T / 4) := by
      have h1 : ρ_L ^ K = Real.exp ((K : ℝ) * Real.log ρ_L) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ_pos]; ring_nf
      rw [h1]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hK_le (by linarith : 0 ≤ Real.log ρ_L)
      have hrew : T / (4 * Real.log ρ_L) * Real.log ρ_L = T / 4 := by
        field_simp [(by linarith : Real.log ρ_L ≠ 0)]
      linarith
    have hsqS : Real.sqrt S = Real.exp (T / 2) := by
      rw [← hexpT, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hratio_exp : T ^ 3 * (ρ_L ^ K / Real.sqrt S) ≤ 6144 * T ^ (-(3 / 5 : ℝ)) := by
      have h1 : ρ_L ^ K / Real.sqrt S ≤ Real.exp (-(T / 4)) := by
        rw [hsqS]
        calc ρ_L ^ K / Real.exp (T / 2)
            ≤ Real.exp (T / 4) / Real.exp (T / 2) :=
              div_le_div_of_nonneg_right hρK (Real.exp_pos _).le
          _ = Real.exp (T / 4 - T / 2) := (Real.exp_sub _ _).symm
          _ = Real.exp (-(T / 4)) := by congr 1; ring
      have hpow4 : (T / 4) ^ 4 / 24 ≤ Real.exp (T / 4) := by
        simpa [Nat.factorial] using dfs_pow_div_factorial_le_exp (by positivity : 0 ≤ T / 4) 4
      have hexp_neg4 : Real.exp (-(T / 4)) ≤ 6144 / T ^ 4 := by
        rw [Real.exp_neg, le_div_iff₀ (pow_pos hT_pos 4), inv_mul_le_iff₀ (Real.exp_pos _)]
        have hrew : (T / 4) ^ 4 / 24 = T ^ 4 / 6144 := by ring
        rw [hrew] at hpow4; linarith
      have hinvT : 1 / T ≤ T ^ (-(3 / 5 : ℝ)) := by
        have h1' : 1 / T = T ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
        rw [h1']
        exact Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)
      calc T ^ 3 * (ρ_L ^ K / Real.sqrt S)
          ≤ T ^ 3 * Real.exp (-(T / 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ T ^ 3 * (6144 / T ^ 4) := mul_le_mul_of_nonneg_left hexp_neg4 (by positivity)
        _ = 6144 * (1 / T) := by
            have h4 : T ^ 4 = T ^ 3 * T := by ring
            rw [h4]; field_simp [hT_pos.ne']
        _ ≤ 6144 * T ^ (-(3 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hinvT (by norm_num)
    have hcm_nn : 0 ≤ C_mom := by
      dsimp only [C_mom, C_data]; have := disjointLinConst_nonneg hL hMa N k; positivity
    calc (C_mom * T ^ 3 / Real.sqrt S) * Real.exp (2 * L) * Real.sqrt (2 / L) * ρ_L ^ K
        = (C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)) *
            (T ^ 3 * (ρ_L ^ K / Real.sqrt S)) := by
          ring
      _ ≤ (C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)) * (6144 * T ^ (-(3 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio_exp (by positivity)
      _ = C_B2 * T ^ (-(3 / 5 : ℝ)) := by dsimp only [C_B2]; ring
  exact hbern.trans ((add_le_add hB1 hB2).trans_eq (by dsimp only [E_low]; ring))

/-- **HEADLINE THEOREM 1 (Explicit Double-Logarithmic `H⁻¹` Stability `O((log log(1/δ))^{-1/5})`
for Disjoint Single-Face `F_+ × F_-` 3D Polynomial Semilinear Calderón):**
On `Q_L = (-L/2, L/2)³`, let `F_+ = {x 0 = +L/2}` and `F_- = {x 0 = -L/2}` be disjoint opposite
faces (`F_+ ∩ F_- = ∅`, `dist(F_+, F_-) = L > 0`). Suppose two `C¹` signed degree-`N` polynomial
semilinearities `-Δ u + ∑_{j=2}^N a_j(x) u^j = 0` and `-Δ u + ∑_{j=2}^N b_j(x) u^j = 0` agree
below order `k ∈ {2, …, N}`, satisfy `|a_j|, |b_j| ≤ M_a` and transverse derivative bounds
`|∂₁ a_k|, |∂₂ a_k|, |∂₁ b_k|, |∂₂ b_k| ≤ M_da` on `closedBox3 L`, and have noisy disjoint
opposite-face `F_+ × F_-` weak `H¹` Dirichlet-to-Neumann discrepancy `≤ δ * ‖embH1 h‖`
(`0 < δ ≤ 1 / 27`) ONLY for Dirichlet traces `g` vanishing on `∂Q_L \ F_+` and Neumann tests `h`
vanishing on `∂Q_L \ F_-`. Then for EVERY `C¹` test function `φ` vanishing on `∂Q_L`:
`|∫_{Q_L} (a_k(x) - b_k(x)) * (topFaceHarm L 0 0 x)^{k-2} * φ(x) dx|`
`≤ disjointFacePolyStabConst L M_a M_da N k * (log (log (1 / δ))) ^ (-1 / 5) * ‖embH1 φ‖`. -/
theorem disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D
    {L M_a M_da δ : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (hMda : 0 ≤ M_da)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 27)
    {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (ha_cd : ContDiff ℝ 1 (a k)) (hb_cd : ContDiff ℝ 1 (b k))
    (ha_d1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 (a k) x| ≤ M_da)
    (hb_d1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 (b k) x| ≤ M_da)
    (ha_d2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 (a k) x| ≤ M_da)
    (hb_d2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 (b k) x| ≤ M_da)
    (hagree : ∀ j : ℕ, 2 ≤ j → j < k → ∀ x ∈ closedBox3 L, a j x = b j x)
    (hDtN_disjoint : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      |weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let W : R3 → ℝ := fun x => (a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      disjointFacePolyStabConst L M_a M_da N k *
        (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) *
        ‖embH1 L hL φ hφ‖ := by
  intro W
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  have hδ_le1 : δ ≤ 1 := by linarith
  have ⟨hS3, hT1⟩ := dfs_log_log_gt_one hδ_pos hδ_le
  set S : ℝ := Real.log (1 / δ)
  set T : ℝ := Real.log S
  have hS_pos : 0 < S := by linarith
  have hT_pos : 0 < T := by linarith
  have hexpT : Real.exp T = S := Real.exp_log hS_pos
  have ⟨hW_cd, hW_b, hdW1_b, hdW2_b⟩ := dfs_weight_bounds hL hMa hMda k ha_cd hb_cd
    (ha_b k hk_mem) (hb_b k hk_mem) ha_d1 hb_d1 ha_d2 hb_d2
  set C₀ : ℝ := (2 / L) * Real.exp (Real.pi * Real.sqrt 2)
  set M_W : ℝ := 2 * M_a * C₀ ^ (k - 2)
  set M_dW : ℝ := (2 * M_da + 2 * M_a * ((k - 2 : ℕ) : ℝ) * (Real.pi / L)) * C₀ ^ (k - 2)
  have hMW_nn : 0 ≤ M_W := by dsimp only [M_W, C₀]; positivity
  have hMdW_nn : 0 ≤ M_dW := by dsimp only [M_dW, C₀]; positivity
  set ρ_L : ℝ := (3 * Real.exp L + 1) / (Real.exp L - 1)
  have hlog_rho : 1 < Real.log ρ_L := dfs_log_rho_gt_one hL
  have hρ_pos : 0 < ρ_L := by
    dsimp only [ρ_L]; exact div_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr hL])
  set D_N : ℝ := 24 * ((k : ℝ) + 1) ^ 2
  have hDN_pos : 0 < D_N := by dsimp only [D_N]; positivity
  set A_req : ℝ := max 1 (2 * D_N * (16 * (5 + L) ^ 2 +
    (2 * Real.pi / L) ^ 2 * (9 + L) ^ 6 + 20))
  set T₀ : ℝ := max 32 (max (8 * Real.log ρ_L) (max (4 * D_N) (5040 * A_req)))
  set C_small : ℝ := M_W * Real.sqrt (L ^ 3) * T₀ ^ (1 / 5 : ℝ)
  set C_data : ℝ := 4 * L ^ 2 * disjointLinConst L M_a N k * (1 + 20 / L) *
    max 1 (16 / L) ^ (2 * k) * Real.exp (10 * (k : ℝ)) * (8 * ((k : ℝ) + 1) ^ 2)
  set C_mom : ℝ := C_data + Real.sqrt (2 * D_N) *
    (64 * Real.pi * L ^ 2 * M_W * (9 + L) ^ 3 +
      (112 * L ^ 2 / Real.pi) * M_W +
      (30 * L ^ 2 / Real.pi) * (2 * M_W + L * M_dW))
  set C_B1 : ℝ := 2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
    ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
  set C_B2 : ℝ := 6144 * C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)
  set C_large : ℝ := C_B1 + C_B2 + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3)
  have hconst_eq : disjointFacePolyStabConst L M_a M_da N k = max C_small C_large := rfl
  rw [hconst_eq]
  -- Case split on `T < T₀` vs `T₀ ≤ T`:
  by_cases hT_lt : T < T₀
  · -- Small-`T` regime (`1 < T < T₀`): direct L² Cauchy-Schwarz!
    have hL2_bd : |∫ x in boxSetND b3 L, W x * φ x| ≤
        M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
      have hpars := dirSine3D_parseval hL hW_cd.continuous hφ.continuous
      have hparsW := dirSine3D_parseval hL hW_cd.continuous hW_cd.continuous
      have ⟨hsum_φ, htsum_φ⟩ := summable_and_tsum_one_add_dirEig3D_mul_sq_le hL hφ hφ_bdry
      have hW_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L W n ^ 2) := by
        simpa [sq] using hparsW.summable
      have hφ_sq_sum : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L φ n ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
          have hp := dirEig3D_pos hL n; nlinarith [sq_nonneg (dirSineCoeff L φ n)]) hsum_φ
      have hcs := dfs_tsum_mul_le_sqrt_mul_sqrt
        (fun n => abs_nonneg (dirSineCoeff L W n)) (fun n => abs_nonneg (dirSineCoeff L φ n))
        (by simpa [sq_abs] using hW_sq_sum) (by simpa [sq_abs] using hφ_sq_sum)
      have h1 : |∫ x in boxSetND b3 L, W x * φ x| ≤
          ∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| * |dirSineCoeff L φ n| := by
        rw [← hpars.tsum_eq]
        have hsub_norm : Summable (fun n => ‖dirSineCoeff L W n * dirSineCoeff L φ n‖) := by
          simpa only [Real.norm_eq_abs, abs_mul] using hcs.1
        simpa only [Real.norm_eq_abs, abs_mul] using norm_tsum_le_tsum_norm hsub_norm
      have hW_sq_le : (∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| ^ 2) ≤
          (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
        simp_rw [sq_abs]
        have heq : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) =
            ∫ x in boxSetND b3 L, W x * W x := by
          simpa [sq] using hparsW.tsum_eq
        rw [heq]
        have hi1 : IntegrableOn (fun x : R3 => W x * W x) (boxSetND b3 L) volume :=
          integrableOn_boxSetND_of_continuousR b3 L (hW_cd.continuous.mul hW_cd.continuous)
        have hi2 : IntegrableOn (fun _ : R3 => M_W ^ 2) (boxSetND b3 L) volume :=
          integrableOn_boxSetND_of_continuousR b3 L continuous_const
        have hmono : ∫ x in boxSetND b3 L, W x * W x ≤ ∫ _x in boxSetND b3 L, M_W ^ 2 :=
          MeasureTheory.setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => by
            have h := hW_b x (dfs_boxSetND_subset_closedBox3 hx)
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        refine hmono.trans_eq ?_
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 hL, ENNReal.toReal_ofReal (by positivity),
          mul_pow (M_W), Real.sq_sqrt (by positivity)]
        ring
      have hφ_sq_le : (∑' n : Fin 3 → ℕ, |dirSineCoeff L φ n| ^ 2) ≤ ‖embH1 L hL φ hφ‖ ^ 2 := by
        simp_rw [sq_abs]
        exact (hφ_sq_sum.tsum_le_tsum (fun n => by
          have hp := dirEig3D_pos hL n; nlinarith [sq_nonneg (dirSineCoeff L φ n)]) hsum_φ).trans
          htsum_φ
      have hsw : Real.sqrt (∑' n : Fin 3 → ℕ, |dirSineCoeff L W n| ^ 2) ≤
          M_W * Real.sqrt (L ^ 3) :=
        (Real.sqrt_le_sqrt hW_sq_le).trans_eq (Real.sqrt_sq (by positivity))
      have hsφ : Real.sqrt (∑' n : Fin 3 → ℕ, |dirSineCoeff L φ n| ^ 2) ≤ ‖embH1 L hL φ hφ‖ :=
        (Real.sqrt_le_sqrt hφ_sq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
      exact (h1.trans hcs.2).trans (mul_le_mul hsw hsφ (Real.sqrt_nonneg _) (by positivity))
    have hT_rpow : (1 : ℝ) ≤ T₀ ^ (1 / 5 : ℝ) * T ^ (-(1 / 5 : ℝ)) := by
      have hle : T ^ (1 / 5 : ℝ) ≤ T₀ ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow hT_pos.le hT_lt.le (by norm_num)
      have hinv : T ^ (1 / 5 : ℝ) * T ^ (-(1 / 5 : ℝ)) = 1 := by
        rw [← Real.rpow_add hT_pos]; norm_num
      exact hinv.symm.trans_le
        (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hT_pos.le _))
    have hCs_le : C_small ≤ max C_small C_large := le_max_left _ _
    calc |∫ x in boxSetND b3 L, W x * φ x|
        ≤ M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := hL2_bd
      _ = M_W * Real.sqrt (L ^ 3) * 1 * ‖embH1 L hL φ hφ‖ := by ring
      _ ≤ M_W * Real.sqrt (L ^ 3) * (T₀ ^ (1 / 5 : ℝ) * T ^ (-(1 / 5 : ℝ))) *
            ‖embH1 L hL φ hφ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_rpow (by positivity))
            (norm_nonneg _)
      _ = C_small * T ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := by dsimp only [C_small]; ring
      _ ≤ max C_small C_large * T ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_le
            (Real.rpow_nonneg hT_pos.le _)) (norm_nonneg _)
  · -- Large-`T` regime (`T₀ ≤ T`): full Bernstein + shifted symmetric-angle + Parseval pipeline!
    have hT_ge : T₀ ≤ T := le_of_not_gt hT_lt
    have hT_ge32 : 32 ≤ T := (le_max_left _ _).trans hT_ge
    set M : ℕ := Nat.floor (T ^ (1 / 5 : ℝ))
    have hT15_ge2 : (2 : ℝ) ≤ T ^ (1 / 5 : ℝ) := by
      have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
      have h1 : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← h32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by norm_num) hT_ge32 (by norm_num)
    have hM_le : (M : ℝ) ≤ T ^ (1 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hT_pos.le _)
    have hM_ge : T ^ (1 / 5 : ℝ) / 2 ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one (T ^ (1 / 5 : ℝ))
      dsimp only [M]; linarith
    have hM_ge1 : 1 ≤ M := Nat.le_floor (by norm_cast; linarith)
    -- Bound every low Dirichlet-sine coefficient `|dirSineCoeff L W m|` for `∀ j, m j < M`:
    set E_low : ℝ := (C_B1 + C_B2) * T ^ (-(3 / 5 : ℝ))
    have hE_low_nn : 0 ≤ E_low := by
      dsimp only [E_low, C_B1, C_B2, C_mom, C_data]
      have := disjointLinConst_nonneg hL hMa N k
      have h0 : 0 ≤ Real.log ρ_L := by linarith
      positivity
    have hlow_coeffs : ∀ m : Fin 3 → ℕ, (∀ j : Fin 3, m j < M) →
        |dirSineCoeff L W m| ≤ E_low := fun m hm =>
      dfs_large_T_low_mode_bound hL hMa hδ_pos hδ_le hδ_le1 N k hk2 hkN
        ha_c hb_c ha_b hb_b hagree hDtN_disjoint hW_cd rfl hMW_nn hMdW_nn hW_b hdW1_b hdW2_b
        hT_ge m hm
    -- Apply 3D `H⁻¹` Parseval Cutoff Bound at `M = ⌊T ^ (1 / 5)⌋₊`:
    have hpars_cut := abs_boxIntegral_le_of_dirSineCoeff_bound hL hMW_nn hE_low_nn
      hW_cd.continuous hW_b M hM_ge1 hlow_coeffs hφ hφ_bdry
    have hlow_comb : E_low * Real.sqrt ((M : ℝ) ^ 3) ≤ (C_B1 + C_B2) * T ^ (-(1 / 5 : ℝ)) := by
      have hsqM : Real.sqrt ((M : ℝ) ^ 3) ≤ T ^ (3 / 10 : ℝ) := by
        have h1 : (M : ℝ) ^ 3 ≤ (T ^ (1 / 5 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 3
        have h2 : Real.sqrt ((T ^ (1 / 5 : ℝ)) ^ 3) = T ^ (3 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le,
            ← Real.rpow_mul hT_pos.le]; norm_num
        exact (Real.sqrt_le_sqrt h1).trans_eq h2
      have hprod : T ^ (-(3 / 5 : ℝ)) * T ^ (3 / 10 : ℝ) ≤ T ^ (-(1 / 5 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]
        exact Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)
      have hCB_nn : 0 ≤ C_B1 + C_B2 := by
        dsimp only [C_B1, C_B2, C_mom, C_data]
        have := disjointLinConst_nonneg hL hMa N k
        have : 0 ≤ Real.log ρ_L := by linarith
        positivity
      dsimp only [E_low]
      calc (C_B1 + C_B2) * T ^ (-(3 / 5 : ℝ)) * Real.sqrt ((M : ℝ) ^ 3)
          ≤ (C_B1 + C_B2) * T ^ (-(3 / 5 : ℝ)) * T ^ (3 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hsqM (by positivity)
        _ = (C_B1 + C_B2) * (T ^ (-(3 / 5 : ℝ)) * T ^ (3 / 10 : ℝ)) := by ring
        _ ≤ (C_B1 + C_B2) * T ^ (-(1 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hprod hCB_nn
    have htail_comb : (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        ((2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3)) * T ^ (-(1 / 5 : ℝ)) := by
      have hdiv : L / (Real.pi * (M : ℝ)) ≤ (2 * L / Real.pi) * T ^ (-(1 / 5 : ℝ)) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : L / (Real.pi * (M : ℝ)) ≤ L / (Real.pi * (T ^ (1 / 5 : ℝ) / 2)) :=
          div_le_div_of_nonneg_left hL.le (by positivity)
            (mul_le_mul_of_nonneg_left hM_ge Real.pi_pos.le)
        refine h1.trans_eq ?_
        rw [Real.rpow_neg hT_pos.le]
        have hne : T ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
        field_simp [Real.pi_ne_zero, hne]
      calc (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)
          ≤ ((2 * L / Real.pi) * T ^ (-(1 / 5 : ℝ))) * M_W * Real.sqrt (L ^ 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hMW_nn) (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hCl_le : C_large ≤ max C_small C_large := le_max_right _ _
    have hcomb : E_low * Real.sqrt ((M : ℝ) ^ 3) +
          (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        max C_small C_large * T ^ (-(1 / 5 : ℝ)) := by
      calc _ ≤ (C_B1 + C_B2) * T ^ (-(1 / 5 : ℝ)) +
              ((2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3)) * T ^ (-(1 / 5 : ℝ)) :=
            add_le_add hlow_comb htail_comb
        _ = C_large * T ^ (-(1 / 5 : ℝ)) := by dsimp only [C_large]; ring
        _ ≤ max C_small C_large * T ^ (-(1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right hCl_le (Real.rpow_nonneg hT_pos.le _)
    exact hpars_cut.trans (mul_le_mul_of_nonneg_right hcomb (norm_nonneg _))

/-- **HEADLINE THEOREM 2 (Concrete Non-Vacuous Degree-3 Disjoint Single-Face Stability Witness):**
On `Q_1 = (-1/2, 1/2)³`, `N = 3`, `k = 3`, `M_a = 1`, `M_da = 2 π`, setting
`w(x) = cos(π x 0)² cos(π x 1)² cos(π x 2)²`, `a_2 = a_3 = w` vs `b_2 = w, b_3 = 0`, and testing
against `φ = dirSine3D 1 ![0, 0, 0]`, every hypothesis of
`disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D` is satisfied and the weighted `H⁻¹`
LHS is strictly positive, forcing an explicit strictly positive quantitative lower bound on any
admissible disjoint-face `F_+ × F_-` DtN discrepancy `δ ∈ (0, 1 / 27]`. -/
theorem concrete_disjointFace_poly_semilinear_stability_witness_3D :
    let L : ℝ := 1
    have hL : 0 < L := by norm_num
    let M_a : ℝ := 1
    let M_da : ℝ := 2 * Real.pi
    let w : R3 → ℝ := fun x =>
      Real.cos (Real.pi * x 0) ^ 2 * Real.cos (Real.pi * x 1) ^ 2 * Real.cos (Real.pi * x 2) ^ 2
    let a : ℕ → R3 → ℝ := fun j => if j = 2 ∨ j = 3 then w else fun _ => 0
    let b : ℕ → R3 → ℝ := fun j => if j = 2 then w else fun _ => 0
    let φ : R3 → ℝ := dirSine3D L ![0, 0, 0]
    ∃ (ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j))
      (hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j))
      (ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
      (hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
      (hφ : ContDiff ℝ 1 φ),
      0 < |∫ x in boxSetND b3 L, ((a 3 x - b 3 x) * (topFaceHarm L 0 0 x) ^ (3 - 2)) * φ x| ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 27 →
        (∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
          (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a 3),
          |weakPolySemilinearDtN hL (by norm_num : (0 : ℝ) ≤ M_a) 3 ha_c ha_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakPolySemilinearDtN hL (by norm_num : (0 : ℝ) ≤ M_a) 3 hb_c hb_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
          δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) →
        |∫ x in boxSetND b3 L, ((a 3 x - b 3 x) * (topFaceHarm L 0 0 x) ^ (3 - 2)) * φ x| ≤
          disjointFacePolyStabConst L M_a M_da 3 3 *
            (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) *
            ‖embH1 L hL φ hφ‖ := by
  intro L hL M_a M_da w a b φ
  have hw_cd : ContDiff ℝ 1 w := by
    have hc : ∀ j : Fin 3, ContDiff ℝ 1 (fun x : R3 => Real.cos (Real.pi * x j) ^ 2) := fun j =>
      ((Real.contDiff_cos (n := 1)).comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)).pow 2
    exact ((hc 0).mul (hc 1)).mul (hc 2)
  have hw_c : Continuous w := hw_cd.continuous
  have hw_b : ∀ x : R3, |w x| ≤ 1 := fun x => by
    dsimp only [w]; rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    have h0 : |Real.cos (Real.pi * x 0)| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one (Real.pi * x 0); nlinarith [abs_nonneg (Real.cos (Real.pi * x 0))]
    have h1 : |Real.cos (Real.pi * x 1)| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one (Real.pi * x 1); nlinarith [abs_nonneg (Real.cos (Real.pi * x 1))]
    have h2 : |Real.cos (Real.pi * x 2)| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one (Real.pi * x 2); nlinarith [abs_nonneg (Real.cos (Real.pi * x 2))]
    have h01 : |Real.cos (Real.pi * x 0)| ^ 2 * |Real.cos (Real.pi * x 1)| ^ 2 ≤ 1 :=
      (mul_le_mul h0 h1 (by positivity) zero_le_one).trans_eq (mul_one 1)
    exact (mul_le_mul h01 h2 (by positivity) zero_le_one).trans_eq (mul_one 1)
  have hw_dj : ∀ (j : Fin 3) (x : R3), |dirDerivR b3 j w x| ≤ M_da := fun j x => by
    have hline : dirDerivR b3 j w x = deriv (fun t : ℝ => w (x + t • b3 j)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
      have hfd0 : HasFDerivAt w (fderiv ℝ w (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
        simpa using (hw_cd.differentiable (by norm_num) x).hasFDerivAt
      unfold dirDerivR; simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
    have hcos2 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.cos (Real.pi * (s + t)) ^ 2)
        (-2 * Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * s)) 0 := fun s => by
      have hlin : HasDerivAt (fun t : ℝ => Real.pi * (s + t)) Real.pi 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul Real.pi
      have hc : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * (s + t)))
          (-Real.sin (Real.pi * (s + 0)) * Real.pi) 0 := (Real.hasDerivAt_cos _).comp 0 hlin
      have hp := (hasDerivAt_pow 2 (Real.cos (Real.pi * (s + 0)))).comp 0 hc
      refine hp.congr_deriv ?_; simp; ring
    have hbd_cs : ∀ s : ℝ, |-2 * Real.pi * Real.cos (Real.pi * s) * Real.sin (Real.pi * s)| ≤
        2 * Real.pi := fun s => by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
      have h1 : |Real.cos (Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.sin (Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
      have h12 : |Real.cos (Real.pi * s)| * |Real.sin (Real.pi * s)| ≤ 1 :=
        (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      nlinarith [Real.pi_pos]
    have hsq_le1 : ∀ s : ℝ, |Real.cos (Real.pi * s) ^ 2| ≤ 1 := fun s => by
      rw [abs_pow]; have := Real.abs_cos_le_one (Real.pi * s)
      nlinarith [abs_nonneg (Real.cos (Real.pi * s))]
    rw [hline]
    fin_cases j
    · have hpt : (fun t : ℝ => w (x + t • b3 0)) =
          fun t => Real.cos (Real.pi * (x 0 + t)) ^ 2 *
            (Real.cos (Real.pi * x 1) ^ 2 * Real.cos (Real.pi * x 2) ^ 2) := by
        ext t; dsimp only [w]; simp [b3, EuclideanSpace.basisFun_apply]; ring
      change |deriv (fun t : ℝ => w (x + t • b3 0)) 0| ≤ M_da
      rw [hpt, ((hcos2 (x 0)).mul_const _).deriv, abs_mul]
      rw [abs_mul (Real.cos (Real.pi * x 1) ^ 2)]
      have h12 : |Real.cos (Real.pi * x 1) ^ 2| * |Real.cos (Real.pi * x 2) ^ 2| ≤ 1 :=
        (mul_le_mul (hsq_le1 _) (hsq_le1 _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc _ ≤ (2 * Real.pi) * 1 := mul_le_mul (hbd_cs _) h12 (by positivity) (by positivity)
        _ = M_da := by dsimp only [M_da]; ring
    · have hpt : (fun t : ℝ => w (x + t • b3 1)) =
          fun t => (Real.cos (Real.pi * x 0) ^ 2 * Real.cos (Real.pi * x 2) ^ 2) *
            Real.cos (Real.pi * (x 1 + t)) ^ 2 := by
        ext t; dsimp only [w]; simp [b3, EuclideanSpace.basisFun_apply]; ring
      change |deriv (fun t : ℝ => w (x + t • b3 1)) 0| ≤ M_da
      rw [hpt, ((hcos2 (x 1)).const_mul _).deriv, abs_mul, abs_mul]
      have h02 : |Real.cos (Real.pi * x 0) ^ 2| * |Real.cos (Real.pi * x 2) ^ 2| ≤ 1 :=
        (mul_le_mul (hsq_le1 _) (hsq_le1 _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc _ ≤ 1 * (2 * Real.pi) := mul_le_mul h02 (hbd_cs _) (abs_nonneg _) zero_le_one
        _ = M_da := by dsimp only [M_da]; ring
    · have hpt : (fun t : ℝ => w (x + t • b3 2)) =
          fun t => (Real.cos (Real.pi * x 0) ^ 2 * Real.cos (Real.pi * x 1) ^ 2) *
            Real.cos (Real.pi * (x 2 + t)) ^ 2 := by
        ext t; dsimp only [w]
        have hc0 : (x + t • b3 2) 0 = x 0 := by simp [b3, EuclideanSpace.basisFun_apply]
        have hc1 : (x + t • b3 2) 1 = x 1 := by simp [b3, EuclideanSpace.basisFun_apply]
        have hc2 : (x + t • b3 2) 2 = x 2 + t := by simp [b3, EuclideanSpace.basisFun_apply]
        rw [hc0, hc1, hc2]
      change |deriv (fun t : ℝ => w (x + t • b3 2)) 0| ≤ M_da
      rw [hpt, ((hcos2 (x 2)).const_mul _).deriv, abs_mul, abs_mul]
      have h01 : |Real.cos (Real.pi * x 0) ^ 2| * |Real.cos (Real.pi * x 1) ^ 2| ≤ 1 :=
        (mul_le_mul (hsq_le1 _) (hsq_le1 _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc _ ≤ 1 * (2 * Real.pi) := mul_le_mul h01 (hbd_cs _) (abs_nonneg _) zero_le_one
        _ = M_da := by dsimp only [M_da]; ring
  have ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
    dsimp only [a]; split_ifs <;> [exact hw_c; exact continuous_const]
  have hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun j _ => by
    dsimp only [b]; split_ifs <;> [exact hw_c; exact continuous_const]
  have ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a := fun j _ x _ => by
    dsimp only [a, M_a]; split_ifs; · exact hw_b x
    · simp
  have hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a := fun j _ x _ => by
    dsimp only [b, M_a]; split_ifs; · exact hw_b x
    · simp
  have hφ_cd : ContDiff ℝ 1 φ := (dirSine3D_contDiff L ![0, 0, 0]).of_le (by simp)
  have hφ_bdry : VanishesBoxBdryR L φ := dirSine3D_vanishesBoxBdry hL ![0, 0, 0]
  refine ⟨ha_c, hb_c, ha_b, hb_b, hφ_cd, ?_, ?_⟩
  · -- Strict positivity of the weighted `H⁻¹` pairing against `φ = dirSine3D 1 ![0, 0, 0]`:
    set F : R3 → ℝ := fun x => ((a 3 x - b 3 x) * (topFaceHarm L 0 0 x) ^ (3 - 2)) * φ x
    have hF_eq : ∀ x : R3, F x = w x * topFaceHarm L 0 0 x * φ x := fun x => by
      dsimp only [F, a, b]; simp
    have hF_c : Continuous F :=
      ((hw_c.mul (contDiff_topFaceHarm L 0 0).continuous).mul hφ_cd.continuous).congr
        fun x => (hF_eq x).symm
    have hF_nn : ∀ x ∈ boxSetND b3 L, 0 ≤ F x := fun x hx => by
      rw [hF_eq x]
      have hx_open : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2 := fun j =>
        dfs_mem_closedBox3_coord (dfs_boxSetND_subset_closedBox3 hx) j
      have hw_nn : 0 ≤ w x := by dsimp only [w]; positivity
      have htop_nn : 0 ≤ topFaceHarm L 0 0 x := by
        unfold topFaceHarm
        have hs : 0 ≤ Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2)) :=
          Real.sinh_nonneg_iff.mpr
            (mul_nonneg (faceHarmFreq_pos hL 0 0).le (by linarith [(hx_open 0).1]))
        have hd : ∀ j : Fin 3, 0 ≤ dirSine1D L 0 (x j) := fun j => by
          unfold dirSine1D
          refine mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
          · have : 0 ≤ x j + L / 2 := by linarith [(hx_open j).1]
            dsimp only [L] at this ⊢; nlinarith [Real.pi_pos]
          · have : x j + L / 2 ≤ L := by linarith [(hx_open j).2]
            dsimp only [L] at this ⊢; nlinarith [Real.pi_pos]
        exact mul_nonneg (mul_nonneg hs (hd 1)) (hd 2)
      have hφ_nn : 0 ≤ φ x := by
        dsimp only [φ]; unfold dirSine3D
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hd : ∀ j : Fin 3, 0 ≤ dirSine1D L 0 (x j) := fun j => by
          unfold dirSine1D
          refine mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
          · have : 0 ≤ x j + L / 2 := by linarith [(hx_open j).1]
            dsimp only [L] at this ⊢; nlinarith [Real.pi_pos]
          · have : x j + L / 2 ≤ L := by linarith [(hx_open j).2]
            dsimp only [L] at this ⊢; nlinarith [Real.pi_pos]
        exact mul_nonneg (mul_nonneg (hd 0) (hd 1)) (hd 2)
      exact mul_nonneg (mul_nonneg hw_nn htop_nn) hφ_nn
    have hF0_pos : 0 < F 0 := by
      rw [hF_eq 0]
      have hw0 : w 0 = 1 := by dsimp only [w]; simp
      have htop0 : 0 < topFaceHarm L 0 0 0 :=
        topFaceHarm_zero_zero_pos hL (fun j => by dsimp only [L]; simp; norm_num)
      have hφ0 : 0 < φ 0 := by
        dsimp only [φ]; unfold dirSine3D
        have hd0 : 0 < dirSine1D L 0 0 := by
          unfold dirSine1D; dsimp only [L]
          have harg : Real.pi * ((0 : ℕ) + 1) * (0 + 1 / 2) / 1 = Real.pi / 2 := by simp; ring
          rw [harg, Real.sin_pi_div_two, mul_one]; positivity
        have h00 : ((0 : R3) 0) = 0 := rfl
        have h01 : ((0 : R3) 1) = 0 := rfl
        have h02 : ((0 : R3) 2) = 0 := rfl
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, h00, h01, h02]
        exact mul_pos (mul_pos hd0 hd0) hd0
      rw [hw0, one_mul]; exact mul_pos htop0 hφ0
    have hint_pos : 0 < ∫ x in boxSetND b3 L, F x := by
      have ⟨r, hr_pos, hr_ball⟩ :=
        Metric.continuousAt_iff.mp (hF_c.continuousAt (x := (0 : R3))) (F 0 / 2) (by linarith)
      set ρ : ℝ := min (r / 4) (L / 4)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      have hsub : boxSetND b3 (2 * ρ) ⊆ boxSetND b3 L := fun x hx j => by
        have hj := hx j
        have hρL : ρ ≤ L / 4 := min_le_right _ _
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have hval_ge : ∀ x ∈ boxSetND b3 (2 * ρ), F 0 / 2 ≤ F x := fun x hx => by
        have hdist : dist x 0 < r := by
          rw [dist_zero_right]
          have hcoords : ∀ j : Fin 3, |x j| ≤ ρ := fun j => by
            have hj := hx j
            rw [sl_inner_b3] at hj
            exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
          have hnorm_sq : ‖x‖ ^ 2 ≤ 3 * ρ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoords 0) 2
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoords 1) 2
            have h2 := pow_le_pow_left₀ (abs_nonneg _) (hcoords 2) 2
            simp only [Real.norm_eq_abs, sq_abs] at h0 h1 h2 ⊢
            linarith
          have hnorm : ‖x‖ ≤ 2 * ρ := by
            have h34 : 3 * ρ ^ 2 ≤ (2 * ρ) ^ 2 := by nlinarith
            exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
              ((Real.sqrt_le_sqrt (hnorm_sq.trans h34)).trans_eq (Real.sqrt_sq (by linarith)))
          have hρr : ρ ≤ r / 4 := min_le_left _ _
          linarith
        have h := hr_ball hdist
        rw [Real.dist_eq, abs_lt] at h; linarith
      have hF_int : IntegrableOn F (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L hF_c
      have hmono1 : ∫ x in boxSetND b3 (2 * ρ), F 0 / 2 ≤ ∫ x in boxSetND b3 (2 * ρ), F x :=
        MeasureTheory.setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 (2 * ρ) continuous_const)
          (hF_int.mono_set hsub) (measurableSet_boxSetND b3 (2 * ρ)) hval_ge
      have hmono2 : ∫ x in boxSetND b3 (2 * ρ), F x ≤ ∫ x in boxSetND b3 L, F x :=
        MeasureTheory.setIntegral_mono_set hF_int
          (MeasureTheory.ae_restrict_of_forall_mem (measurableSet_boxSetND b3 L) hF_nn)
          (Filter.Eventually.of_forall fun x hx => hsub hx)
      have hconst : ∫ _x in boxSetND b3 (2 * ρ), F 0 / 2 = (2 * ρ) ^ 3 * (F 0 / 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
          volume_boxSetND b3 (by linarith), ENNReal.toReal_ofReal (by positivity)]
      have hpos_c : 0 < (2 * ρ) ^ 3 * (F 0 / 2) := by positivity
      linarith [hmono1, hmono2, hconst]
    rw [abs_of_pos hint_pos]; exact hint_pos
  · intro δ hδ_pos hδ_le hDtN
    have ha3_eq : a 3 = w := by dsimp only [a]; simp only [Nat.succ_ne_self, or_true, ↓reduceIte]
    have hb3_eq : b 3 = fun _ => 0 := by dsimp only [b]; simp only [Nat.succ_ne_self, ↓reduceIte]
    have ha3_cd : ContDiff ℝ 1 (a 3) := by rw [ha3_eq]; exact hw_cd
    have hb3_cd : ContDiff ℝ 1 (b 3) := by rw [hb3_eq]; exact contDiff_const
    have ha3_d1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 (a 3) x| ≤ M_da := fun x _ => by
      rw [ha3_eq]; exact hw_dj 1 x
    have hb3_d1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 (b 3) x| ≤ M_da := fun x _ => by
      rw [hb3_eq]; unfold dirDerivR
      rw [(hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply, abs_zero]
      dsimp only [M_da]; positivity
    have ha3_d2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 (a 3) x| ≤ M_da := fun x _ => by
      rw [ha3_eq]; exact hw_dj 2 x
    have hb3_d2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 (b 3) x| ≤ M_da := fun x _ => by
      rw [hb3_eq]; unfold dirDerivR
      rw [(hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply, abs_zero]
      dsimp only [M_da]; positivity
    have hagree : ∀ j : ℕ, 2 ≤ j → j < 3 → ∀ x ∈ closedBox3 L, a j x = b j x := by
      intro j hj2 hj3 x _
      have hj : j = 2 := by omega
      subst hj; dsimp only [a, b]; simp
    exact disjointFace_poly_semilinear_doubleLog_Hminus1_stability_3D hL (by norm_num)
      (by dsimp only [M_da]; positivity) hδ_pos hδ_le (by norm_num) (le_refl 3)
      ha_c hb_c ha_b hb_b ha3_cd hb3_cd ha3_d1 hb3_d1 ha3_d2 hb3_d2 hagree hDtN hφ_cd hφ_bdry

end MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D
