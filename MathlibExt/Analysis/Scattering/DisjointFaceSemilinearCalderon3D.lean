/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Disjoint Single-Face (`F_+ × F_-`) 3D Polynomial Semilinear Calderón

**Track F (`DISJOINT-FACE-SEMILINEAR-CAL-3D`) Rung 1 — Separated Source & Receiver Patch
(`F_+ ∩ F_- = ∅`, `dist(F_+, F_-) = L > 0`) Simultaneous Inductive Uniqueness for Realizable Weak
`H¹ ∩ C` 3D Polynomial Semilinear Elliptic Calderón `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0`**

On the 3D cube `Q_L = (-L/2, L/2)³`, let `F_+ = {x ∈ ∂Q_L : x 0 = +L / 2}` be the **single source
face** and `F_- = {x ∈ ∂Q_L : x 0 = -L / 2}` be the **disjoint opposite receiver face**
(`F_+ ∩ F_- = ∅`, separated by distance `L > 0`). Suppose two polynomial nonlinearities
`-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` and `-Δ u + ∑_{k=2}^N b_k(x) u^k = 0` with continuous signed
coefficients `a_k, b_k ∈ C(closedBox3 L)` have equal nonlinear weak `H¹` Dirichlet-to-Neumann
pairings `Λ_a(g, h) = Λ_b(g, h)` **ONLY** for:
- Dirichlet traces `g` supported exclusively on the top face `F_+` (vanishing identically on all
  five other faces `∂Q_L \ F_+`), and
- Neumann tests `h` supported exclusively on the opposite bottom face `F_-` (vanishing identically
  on all five other faces `∂Q_L \ F_-`).

With **ZERO CGOs**, **ZERO Carleman estimates**, **ZERO Runge approximation**, **ZERO collar
assumptions**, and **ZERO sign/smallness restrictions on `a_k`**, we prove:
1. **Exact Single-Face Harmonic Basis (`topFaceHarm`, `botFaceHarm`):**
   `sinh(λ_{n₁,n₂} (x 0 + L/2)) * dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)` (vanishing on
   `∂Q_L \ F_+`) and `sinh(λ_{m₁,m₂} (L/2 - x 0)) * dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)`
   (vanishing on `∂Q_L \ F_-`).
2. **Symmetric-Angle Frequency Resonance Limit (`disjointFace_laplace_slice_eq_zero`):**
   Pairing `(a, b) = (N, K)`, `(c, d) = (K, N)` on `F_+` against `(N+K-P, N+K-Q)` on `F_-` with
   `K = N - ⌊c √N⌋` cancels the leading `O(N)` exponential growth identically, drives all 7
   subleading `x 0` exponentials and all 15 non-resonant `(x 1, x 2)` sine modes to `0` via
   1D Dirichlet-sine Bessel / Riemann–Lebesgue + dominated convergence, and isolates the exact
   real Laplace transform `∫_0^L f_{p,q}(s) * exp(r s) ds = 0` for all `r ≥ r₀(p, q)`.
3. **Laplace Moment Uniqueness (`eq_zero_of_intervalIntegral_mul_exp_eq_zero`):**
   Weierstrass polynomial approximation (`exists_polynomial_near_of_continuousOn`) on `[1, exp L]`
   forces `f_{p,q}(s) = 0` for all `s ∈ [0, L]` and all `p, q : ℕ`.
4. **3D Dirichlet Sine Parseval Completeness
   (`disjointFace_poly_semilinear_simultaneous_uniqueness_3D`):**
   `dirSine3D_parseval` forces `a_k = b_k` simultaneously for ALL `2 ≤ k ≤ N` on `closedBox3 L`!
5. **Concrete Non-Vacuous Degree-3 Disjoint-Face Witness
   (`concrete_disjointFace_poly_semilinear_witness_3D`).**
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
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D

namespace MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D

private lemma df_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

private lemma df_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨c, hc, rfl⟩
  have h1 := hc j trivial
  have h2 : (boxCoordEquiv b3 c) j = c j := by rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rwa [h2]

/-! ### Section 1: Single-Face Harmonic Basis Functions on `Q_L` -/

/-- A function `g : R3 → ℝ` vanishes on all five faces `∂Q_L \ F_+` (`F_+ = {x 0 = L/2}`). -/
def VanishesOffTopFace (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = -L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → g x = 0

/-- A function `h : R3 → ℝ` vanishes on all five faces `∂Q_L \ F_-` (`F_- = {x 0 = -L/2}`). -/
def VanishesOffBotFace (L : ℝ) (h : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → h x = 0

/-- Tangential Dirichlet-sine wavenumber `λ(n₁, n₂) = (π / L) * √((n₁ + 1)² + (n₂ + 1)²)`. -/
noncomputable def faceHarmFreq (L : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (Real.pi / L) * Real.sqrt (((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2)

lemma faceHarmFreq_pos {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) : 0 < faceHarmFreq L n₁ n₂ := by
  unfold faceHarmFreq
  have h1 : (0 : ℝ) < ((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2 := by positivity
  exact mul_pos (div_pos Real.pi_pos hL) (Real.sqrt_pos.mpr h1)

lemma faceHarmFreq_sq {L : ℝ} (n₁ n₂ : ℕ) :
    faceHarmFreq L n₁ n₂ ^ 2 =
      (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 + (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 := by
  unfold faceHarmFreq
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Exact harmonic mode on `Q_L` supported exclusively on the top face `F_+ = {x 0 = L / 2}`:
`topFaceHarm L n₁ n₂ x = sinh(λ(n₁,n₂)(x 0 + L/2)) dirSine1D L n₁ (x 1) dirSine1D L n₂ (x 2)`. -/
noncomputable def topFaceHarm (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
    dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)

/-- Exact harmonic mode on `Q_L` supported exclusively on the bottom face `F_- = {x 0 = -L / 2}`:
`botFaceHarm L m₁ m₂ x = sinh(λ(m₁,m₂)(L/2 - x 0)) dirSine1D L m₁ (x 1) dirSine1D L m₂ (x 2)`. -/
noncomputable def botFaceHarm (L : ℝ) (m₁ m₂ : ℕ) (x : R3) : ℝ :=
  Real.sinh (faceHarmFreq L m₁ m₂ * (L / 2 - x 0)) *
    dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)

lemma topFaceHarm_vanishesOffTopFace {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    VanishesOffTopFace L (topFaceHarm L n₁ n₂) := by
  intro x hx
  unfold topFaceHarm
  rcases hx with h0 | h1m | h1p | h2m | h2p
  · rw [h0]; have : -L / 2 + L / 2 = 0 := by ring
    rw [this, mul_zero, Real.sinh_zero, zero_mul, zero_mul]
  · rw [h1m, dirSine1D_neg_half hL, mul_zero, zero_mul]
  · rw [h1p, dirSine1D_pos_half hL, mul_zero, zero_mul]
  · rw [h2m, dirSine1D_neg_half hL, mul_zero]
  · rw [h2p, dirSine1D_pos_half hL, mul_zero]

lemma botFaceHarm_vanishesOffBotFace {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) :
    VanishesOffBotFace L (botFaceHarm L m₁ m₂) := by
  intro x hx
  unfold botFaceHarm
  rcases hx with h0 | h1m | h1p | h2m | h2p
  · rw [h0, sub_self, mul_zero, Real.sinh_zero, zero_mul, zero_mul]
  · rw [h1m, dirSine1D_neg_half hL, mul_zero, zero_mul]
  · rw [h1p, dirSine1D_pos_half hL, mul_zero, zero_mul]
  · rw [h2m, dirSine1D_neg_half hL, mul_zero]
  · rw [h2p, dirSine1D_pos_half hL, mul_zero]

lemma contDiff_topFaceHarm (L : ℝ) (n₁ n₂ : ℕ) : ContDiff ℝ 2 (topFaceHarm L n₁ n₂) := by
  unfold topFaceHarm
  have h0 : ContDiff ℝ 2 (fun x : R3 => Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2))) :=
    (Real.contDiff_sinh (n := 2)).comp
      (contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).add
        contDiff_const))
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L n₁ (x 1)) :=
    ((dirSine1D_contDiff L n₁).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L n₂ (x 2)) :=
    ((dirSine1D_contDiff L n₂).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma contDiff_botFaceHarm (L : ℝ) (m₁ m₂ : ℕ) : ContDiff ℝ 2 (botFaceHarm L m₁ m₂) := by
  unfold botFaceHarm
  have h0 : ContDiff ℝ 2 (fun x : R3 => Real.sinh (faceHarmFreq L m₁ m₂ * (L / 2 - x 0))) :=
    (Real.contDiff_sinh (n := 2)).comp
      (contDiff_const.mul (contDiff_const.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))
  have h1 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L m₁ (x 1)) :=
    ((dirSine1D_contDiff L m₁).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 (fun x : R3 => dirSine1D L m₂ (x 2)) :=
    ((dirSine1D_contDiff L m₂).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

/-! ### Section 2: Exact Harmonicity and Interior Positivity of `topFaceHarm` and `botFaceHarm` -/

private lemma sinh_shift_hasDerivAt_first (lam L t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sinh (lam * (s + L / 2)))
      (lam * Real.cosh (lam * (t + L / 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => lam * (s + L / 2)) lam t := by
    simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul lam
  exact ((Real.hasDerivAt_sinh _).comp t h1).congr_deriv (by ring)

private lemma sinh_shift_hasDerivAt_second (lam L t : ℝ) :
    HasDerivAt (fun s : ℝ => lam * Real.cosh (lam * (s + L / 2)))
      (lam ^ 2 * Real.sinh (lam * (t + L / 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => lam * (s + L / 2)) lam t := by
    simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul lam
  exact (((Real.hasDerivAt_cosh _).comp t h1).const_mul lam).congr_deriv (by ring)

private lemma sinh_sub_hasDerivAt_first (lam L t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sinh (lam * (L / 2 - s)))
      (-lam * Real.cosh (lam * (L / 2 - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => lam * (L / 2 - s)) (-lam) t := by
    simpa using ((hasDerivAt_id t).const_sub (L / 2)).const_mul lam
  exact ((Real.hasDerivAt_sinh _).comp t h1).congr_deriv (by ring)

private lemma sinh_sub_hasDerivAt_second (lam L t : ℝ) :
    HasDerivAt (fun s : ℝ => -lam * Real.cosh (lam * (L / 2 - s)))
      (lam ^ 2 * Real.sinh (lam * (L / 2 - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => lam * (L / 2 - s)) (-lam) t := by
    simpa using ((hasDerivAt_id t).const_sub (L / 2)).const_mul lam
  exact (((Real.hasDerivAt_cosh _).comp t h1).const_mul (-lam)).congr_deriv (by ring)

private lemma df_dirDerivR_eq_deriv_line {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (y : R3) :
    dirDerivR b3 j f y = deriv (fun t : ℝ => f (y + t • b3 j)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add y
  have hfd0 : HasFDerivAt f (fderiv ℝ f (y + (0 : ℝ) • b3 j)) (y + (0 : ℝ) • b3 j) := by
    simpa using (hf.differentiable (by norm_num) y).hasFDerivAt
  have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hline
  unfold dirDerivR
  simpa [Function.comp_def] using hfd.deriv.symm

/-- Exact 3D harmonicity of `topFaceHarm L n₁ n₂`: `Δ (topFaceHarm L n₁ n₂) = 0` everywhere. -/
lemma laplacianR_topFaceHarm_eq_zero (L : ℝ) (n₁ n₂ : ℕ) (x : R3) :
    laplacianR (topFaceHarm L n₁ n₂) x = 0 := by
  set lam : ℝ := faceHarmFreq L n₁ n₂
  set f0 : ℝ → ℝ := fun s => Real.sinh (lam * (s + L / 2))
  set f0' : ℝ → ℝ := fun s => lam * Real.cosh (lam * (s + L / 2))
  have hdir1_0 : dirDerivR b3 0 (topFaceHarm L n₁ n₂) = fun y =>
      f0' (y 0) * dirSine1D L n₁ (y 1) * dirSine1D L n₂ (y 2) := by
    ext y
    rw [df_dirDerivR_eq_deriv_line ((contDiff_topFaceHarm L n₁ n₂).of_le (by norm_num)) 0 y]
    have hline : (fun t : ℝ => topFaceHarm L n₁ n₂ (y + t • b3 0)) =
        fun t => f0 (y 0 + t) * (dirSine1D L n₁ (y 1) * dirSine1D L n₂ (y 2)) := by
      ext t; unfold topFaceHarm; dsimp only [f0, lam]
      simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hd0 : HasDerivAt (fun t : ℝ => f0 (y 0 + t)) (f0' (y 0)) 0 := by
      simpa [Function.comp_def, f0, f0'] using
        ((sinh_shift_hasDerivAt_first lam L (y 0 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    simpa [mul_assoc] using (hd0.mul_const (dirSine1D L n₁ (y 1) * dirSine1D L n₂ (y 2))).deriv
  have hdir1_1 : dirDerivR b3 1 (topFaceHarm L n₁ n₂) = fun y =>
      f0 (y 0) * deriv (dirSine1D L n₁) (y 1) * dirSine1D L n₂ (y 2) := by
    ext y
    rw [df_dirDerivR_eq_deriv_line ((contDiff_topFaceHarm L n₁ n₂).of_le (by norm_num)) 1 y]
    have hline : (fun t : ℝ => topFaceHarm L n₁ n₂ (y + t • b3 1)) =
        fun t => (f0 (y 0) * dirSine1D L n₂ (y 2)) * dirSine1D L n₁ (y 1 + t) := by
      ext t; unfold topFaceHarm; dsimp only [f0, lam]
      simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 1)
    have hd1 : HasDerivAt (fun t : ℝ => dirSine1D L n₁ (y 1 + t))
        (deriv (dirSine1D L n₁) (y 1)) 0 := by
      have h1 : HasDerivAt (dirSine1D L n₁) (deriv (dirSine1D L n₁) (y 1)) (y 1 + 0) := by
        simpa using ((dirSine1D_contDiff L n₁).differentiable (by simp) (y 1)).hasDerivAt
      exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd1.const_mul (f0 (y 0) * dirSine1D L n₂ (y 2))).deriv
    rw [hres]; ring
  have hdir1_2 : dirDerivR b3 2 (topFaceHarm L n₁ n₂) = fun y =>
      f0 (y 0) * dirSine1D L n₁ (y 1) * deriv (dirSine1D L n₂) (y 2) := by
    ext y
    rw [df_dirDerivR_eq_deriv_line ((contDiff_topFaceHarm L n₁ n₂).of_le (by norm_num)) 2 y]
    have hline : (fun t : ℝ => topFaceHarm L n₁ n₂ (y + t • b3 2)) =
        fun t => (f0 (y 0) * dirSine1D L n₁ (y 1)) * dirSine1D L n₂ (y 2 + t) := by
      ext t; unfold topFaceHarm; dsimp only [f0, lam]
      simp [b3, EuclideanSpace.basisFun_apply]
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => y 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 2)
    have hd2 : HasDerivAt (fun t : ℝ => dirSine1D L n₂ (y 2 + t))
        (deriv (dirSine1D L n₂) (y 2)) 0 := by
      have h1 : HasDerivAt (dirSine1D L n₂) (deriv (dirSine1D L n₂) (y 2)) (y 2 + 0) := by
        simpa using ((dirSine1D_contDiff L n₂).differentiable (by simp) (y 2)).hasDerivAt
      exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    exact (hd2.const_mul (f0 (y 0) * dirSine1D L n₁ (y 1))).deriv
  have hd1_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 j (topFaceHarm L n₁ n₂)) := fun j => by
    unfold dirDerivR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
      ((contDiff_topFaceHarm L n₁ n₂).fderiv_right (by norm_num))
  have hdd0 : dirDerivR b3 0 (dirDerivR b3 0 (topFaceHarm L n₁ n₂)) x =
      lam ^ 2 * topFaceHarm L n₁ n₂ x := by
    rw [df_dirDerivR_eq_deriv_line (hd1_c1 0) 0 x, hdir1_0]
    have hline : (fun t : ℝ =>
        f0' ((x + t • b3 0) 0) * dirSine1D L n₁ ((x + t • b3 0) 1) *
          dirSine1D L n₂ ((x + t • b3 0) 2)) =
        fun t => f0' (x 0 + t) * (dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)) := by
      ext t; simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hd : HasDerivAt (fun t : ℝ => f0' (x 0 + t)) (lam ^ 2 * f0 (x 0)) 0 := by
      simpa [Function.comp_def, f0, f0'] using
        ((sinh_shift_hasDerivAt_second lam L (x 0 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd.mul_const (dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2))).deriv
    rw [hres]; unfold topFaceHarm; dsimp only [f0, lam]; ring
  have hdd1 : dirDerivR b3 1 (dirDerivR b3 1 (topFaceHarm L n₁ n₂)) x =
      -((Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2) * topFaceHarm L n₁ n₂ x := by
    rw [df_dirDerivR_eq_deriv_line (hd1_c1 1) 1 x, hdir1_1]
    have hline : (fun t : ℝ =>
        f0 ((x + t • b3 1) 0) * deriv (dirSine1D L n₁) ((x + t • b3 1) 1) *
          dirSine1D L n₂ ((x + t • b3 1) 2)) =
        fun t => (f0 (x 0) * dirSine1D L n₂ (x 2)) * deriv (dirSine1D L n₁) (x 1 + t) := by
      ext t; simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hd : HasDerivAt (fun t : ℝ => deriv (dirSine1D L n₁) (x 1 + t))
        (-((Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2) * dirSine1D L n₁ (x 1)) 0 := by
      simpa [Function.comp_def] using
        ((dirSine1D_hasDerivAt_second L n₁ (x 1 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd.const_mul (f0 (x 0) * dirSine1D L n₂ (x 2))).deriv
    rw [hres]; unfold topFaceHarm; dsimp only [f0, lam]; ring
  have hdd2 : dirDerivR b3 2 (dirDerivR b3 2 (topFaceHarm L n₁ n₂)) x =
      -((Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2) * topFaceHarm L n₁ n₂ x := by
    rw [df_dirDerivR_eq_deriv_line (hd1_c1 2) 2 x, hdir1_2]
    have hline : (fun t : ℝ =>
        f0 ((x + t • b3 2) 0) * dirSine1D L n₁ ((x + t • b3 2) 1) *
          deriv (dirSine1D L n₂) ((x + t • b3 2) 2)) =
        fun t => (f0 (x 0) * dirSine1D L n₁ (x 1)) * deriv (dirSine1D L n₂) (x 2 + t) := by
      ext t; simp [b3, EuclideanSpace.basisFun_apply]
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have hd : HasDerivAt (fun t : ℝ => deriv (dirSine1D L n₂) (x 2 + t))
        (-((Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2) * dirSine1D L n₂ (x 2)) 0 := by
      simpa [Function.comp_def] using
        ((dirSine1D_hasDerivAt_second L n₂ (x 2 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd.const_mul (f0 (x 0) * dirSine1D L n₁ (x 1))).deriv
    rw [hres]; unfold topFaceHarm; dsimp only [f0, lam]; ring
  unfold laplacianR
  rw [Fin.sum_univ_three, hdd0, hdd1, hdd2]
  have hsq : lam ^ 2 = (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 + (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 :=
    faceHarmFreq_sq n₁ n₂
  rw [hsq]; ring

/-- Exact 3D harmonicity of `botFaceHarm L m₁ m₂`: `Δ (botFaceHarm L m₁ m₂) = 0` everywhere. -/
lemma laplacianR_botFaceHarm_eq_zero (L : ℝ) (m₁ m₂ : ℕ) (x : R3) :
    laplacianR (botFaceHarm L m₁ m₂) x = 0 := by
  set lam : ℝ := faceHarmFreq L m₁ m₂
  set f0 : ℝ → ℝ := fun s => Real.sinh (lam * (L / 2 - s))
  set f0' : ℝ → ℝ := fun s => -lam * Real.cosh (lam * (L / 2 - s))
  have hdir1_0 : dirDerivR b3 0 (botFaceHarm L m₁ m₂) = fun y =>
      f0' (y 0) * dirSine1D L m₁ (y 1) * dirSine1D L m₂ (y 2) := by
    ext y
    rw [df_dirDerivR_eq_deriv_line ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num)) 0 y]
    have hline : (fun t : ℝ => botFaceHarm L m₁ m₂ (y + t • b3 0)) =
        fun t => f0 (y 0 + t) * (dirSine1D L m₁ (y 1) * dirSine1D L m₂ (y 2)) := by
      ext t; unfold botFaceHarm; dsimp only [f0, lam]
      simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hd0 : HasDerivAt (fun t : ℝ => f0 (y 0 + t)) (f0' (y 0)) 0 := by
      simpa [Function.comp_def, f0, f0', neg_mul] using
        ((sinh_sub_hasDerivAt_first lam L (y 0 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    simpa [mul_assoc] using (hd0.mul_const (dirSine1D L m₁ (y 1) * dirSine1D L m₂ (y 2))).deriv
  have hdir1_1 : dirDerivR b3 1 (botFaceHarm L m₁ m₂) = fun y =>
      f0 (y 0) * deriv (dirSine1D L m₁) (y 1) * dirSine1D L m₂ (y 2) := by
    ext y
    rw [df_dirDerivR_eq_deriv_line ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num)) 1 y]
    have hline : (fun t : ℝ => botFaceHarm L m₁ m₂ (y + t • b3 1)) =
        fun t => (f0 (y 0) * dirSine1D L m₂ (y 2)) * dirSine1D L m₁ (y 1 + t) := by
      ext t; unfold botFaceHarm; dsimp only [f0, lam]
      simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 1)
    have hd1 : HasDerivAt (fun t : ℝ => dirSine1D L m₁ (y 1 + t))
        (deriv (dirSine1D L m₁) (y 1)) 0 := by
      have h1 : HasDerivAt (dirSine1D L m₁) (deriv (dirSine1D L m₁) (y 1)) (y 1 + 0) := by
        simpa using ((dirSine1D_contDiff L m₁).differentiable (by simp) (y 1)).hasDerivAt
      exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd1.const_mul (f0 (y 0) * dirSine1D L m₂ (y 2))).deriv
    rw [hres]; ring
  have hdir1_2 : dirDerivR b3 2 (botFaceHarm L m₁ m₂) = fun y =>
      f0 (y 0) * dirSine1D L m₁ (y 1) * deriv (dirSine1D L m₂) (y 2) := by
    ext y
    rw [df_dirDerivR_eq_deriv_line ((contDiff_botFaceHarm L m₁ m₂).of_le (by norm_num)) 2 y]
    have hline : (fun t : ℝ => botFaceHarm L m₁ m₂ (y + t • b3 2)) =
        fun t => (f0 (y 0) * dirSine1D L m₁ (y 1)) * dirSine1D L m₂ (y 2 + t) := by
      ext t; unfold botFaceHarm; dsimp only [f0, lam]
      simp [b3, EuclideanSpace.basisFun_apply]
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => y 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 2)
    have hd2 : HasDerivAt (fun t : ℝ => dirSine1D L m₂ (y 2 + t))
        (deriv (dirSine1D L m₂) (y 2)) 0 := by
      have h1 : HasDerivAt (dirSine1D L m₂) (deriv (dirSine1D L m₂) (y 2)) (y 2 + 0) := by
        simpa using ((dirSine1D_contDiff L m₂).differentiable (by simp) (y 2)).hasDerivAt
      exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    exact (hd2.const_mul (f0 (y 0) * dirSine1D L m₁ (y 1))).deriv
  have hd1_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 j (botFaceHarm L m₁ m₂)) := fun j => by
    unfold dirDerivR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
      ((contDiff_botFaceHarm L m₁ m₂).fderiv_right (by norm_num))
  have hdd0 : dirDerivR b3 0 (dirDerivR b3 0 (botFaceHarm L m₁ m₂)) x =
      lam ^ 2 * botFaceHarm L m₁ m₂ x := by
    rw [df_dirDerivR_eq_deriv_line (hd1_c1 0) 0 x, hdir1_0]
    have hline : (fun t : ℝ =>
        f0' ((x + t • b3 0) 0) * dirSine1D L m₁ ((x + t • b3 0) 1) *
          dirSine1D L m₂ ((x + t • b3 0) 2)) =
        fun t => f0' (x 0 + t) * (dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)) := by
      ext t; simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hd : HasDerivAt (fun t : ℝ => f0' (x 0 + t)) (lam ^ 2 * f0 (x 0)) 0 := by
      simpa [Function.comp_def, f0, f0', neg_mul] using
        ((sinh_sub_hasDerivAt_second lam L (x 0 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd.mul_const (dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2))).deriv
    rw [hres]; unfold botFaceHarm; dsimp only [f0, lam]; ring
  have hdd1 : dirDerivR b3 1 (dirDerivR b3 1 (botFaceHarm L m₁ m₂)) x =
      -((Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2) * botFaceHarm L m₁ m₂ x := by
    rw [df_dirDerivR_eq_deriv_line (hd1_c1 1) 1 x, hdir1_1]
    have hline : (fun t : ℝ =>
        f0 ((x + t • b3 1) 0) * deriv (dirSine1D L m₁) ((x + t • b3 1) 1) *
          dirSine1D L m₂ ((x + t • b3 1) 2)) =
        fun t => (f0 (x 0) * dirSine1D L m₂ (x 2)) * deriv (dirSine1D L m₁) (x 1 + t) := by
      ext t; simp [b3, EuclideanSpace.basisFun_apply]; ring
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hd : HasDerivAt (fun t : ℝ => deriv (dirSine1D L m₁) (x 1 + t))
        (-((Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2) * dirSine1D L m₁ (x 1)) 0 := by
      simpa [Function.comp_def] using
        ((dirSine1D_hasDerivAt_second L m₁ (x 1 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd.const_mul (f0 (x 0) * dirSine1D L m₂ (x 2))).deriv
    rw [hres]; unfold botFaceHarm; dsimp only [f0, lam]; ring
  have hdd2 : dirDerivR b3 2 (dirDerivR b3 2 (botFaceHarm L m₁ m₂)) x =
      -((Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2) * botFaceHarm L m₁ m₂ x := by
    rw [df_dirDerivR_eq_deriv_line (hd1_c1 2) 2 x, hdir1_2]
    have hline : (fun t : ℝ =>
        f0 ((x + t • b3 2) 0) * dirSine1D L m₁ ((x + t • b3 2) 1) *
          deriv (dirSine1D L m₂) ((x + t • b3 2) 2)) =
        fun t => (f0 (x 0) * dirSine1D L m₁ (x 1)) * deriv (dirSine1D L m₂) (x 2 + t) := by
      ext t; simp [b3, EuclideanSpace.basisFun_apply]
    rw [hline]
    have hadd : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have hd : HasDerivAt (fun t : ℝ => deriv (dirSine1D L m₂) (x 2 + t))
        (-((Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2) * dirSine1D L m₂ (x 2)) 0 := by
      simpa [Function.comp_def] using
        ((dirSine1D_hasDerivAt_second L m₂ (x 2 + 0)).comp (0 : ℝ) hadd).congr_deriv (mul_one _)
    have hres := (hd.const_mul (f0 (x 0) * dirSine1D L m₁ (x 1))).deriv
    rw [hres]; unfold botFaceHarm; dsimp only [f0, lam]; ring
  unfold laplacianR
  rw [Fin.sum_univ_three, hdd0, hdd1, hdd2]
  have hsq : lam ^ 2 = (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 + (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 :=
    faceHarmFreq_sq m₁ m₂
  rw [hsq]; ring

/-- Fundamental top-face mode `topFaceHarm L 0 0` is strictly positive on the entire open cube
`(-L/2, L/2)³`. -/
lemma topFaceHarm_zero_zero_pos {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2) :
    0 < topFaceHarm L 0 0 x := by
  unfold topFaceHarm
  have h0 : 0 < Real.sinh (faceHarmFreq L 0 0 * (x 0 + L / 2)) := by
    rw [Real.sinh_pos_iff]
    exact mul_pos (faceHarmFreq_pos hL 0 0) (by linarith [(hx 0).1])
  have hs : ∀ j : Fin 3, 0 < dirSine1D L 0 (x j) := fun j => by
    unfold dirSine1D
    refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have h1 : 0 < x j + L / 2 := by linarith [(hx j).1]
      have h2 : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by norm_num
      positivity
    · have hlt : x j + L / 2 < L := by linarith [(hx j).2]
      simp only [Nat.cast_zero, zero_add, mul_one]
      rw [div_lt_iff₀ hL]; exact mul_lt_mul_of_pos_left hlt Real.pi_pos
  exact mul_pos (mul_pos h0 (hs 1)) (hs 2)

lemma abs_topFaceHarm_le {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) {x : R3} (hx : x ∈ closedBox3 L) :
    |topFaceHarm L n₁ n₂ x| ≤ Real.sinh (faceHarmFreq L n₁ n₂ * L) * (2 / L) := by
  unfold topFaceHarm
  have h0_mem : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := df_mem_closedBox3_coord hx 0
  have harg_nn : 0 ≤ faceHarmFreq L n₁ n₂ * (x 0 + L / 2) :=
    mul_nonneg (faceHarmFreq_pos hL n₁ n₂).le (by linarith [h0_mem.1])
  have harg_le : faceHarmFreq L n₁ n₂ * (x 0 + L / 2) ≤ faceHarmFreq L n₁ n₂ * L :=
    mul_le_mul_of_nonneg_left (by linarith [h0_mem.2]) (faceHarmFreq_pos hL n₁ n₂).le
  have hsh : |Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2))| ≤
      Real.sinh (faceHarmFreq L n₁ n₂ * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn)]
    exact Real.sinh_le_sinh.mpr harg_le
  have hs1 : |dirSine1D L n₁ (x 1)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  have hs2 : |dirSine1D L n₂ (x 2)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  rw [abs_mul, abs_mul]
  calc |Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2))| * |dirSine1D L n₁ (x 1)| *
        |dirSine1D L n₂ (x 2)|
      ≤ Real.sinh (faceHarmFreq L n₁ n₂ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul hsh hs1 (abs_nonneg _)
          (Real.sinh_nonneg_iff.mpr (mul_nonneg (faceHarmFreq_pos hL _ _).le hL.le))) hs2
          (abs_nonneg _) (mul_nonneg
            (Real.sinh_nonneg_iff.mpr (mul_nonneg (faceHarmFreq_pos hL _ _).le hL.le))
            (Real.sqrt_nonneg _))
    _ = Real.sinh (faceHarmFreq L n₁ n₂ * L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
    _ = Real.sinh (faceHarmFreq L n₁ n₂ * L) * (2 / L) := by rw [Real.mul_self_sqrt (by positivity)]

lemma abs_botFaceHarm_le {L : ℝ} (hL : 0 < L) (m₁ m₂ : ℕ) {x : R3} (hx : x ∈ closedBox3 L) :
    |botFaceHarm L m₁ m₂ x| ≤ Real.sinh (faceHarmFreq L m₁ m₂ * L) * (2 / L) := by
  unfold botFaceHarm
  have h0_mem : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := df_mem_closedBox3_coord hx 0
  have harg_nn : 0 ≤ faceHarmFreq L m₁ m₂ * (L / 2 - x 0) :=
    mul_nonneg (faceHarmFreq_pos hL m₁ m₂).le (by linarith [h0_mem.2])
  have harg_le : faceHarmFreq L m₁ m₂ * (L / 2 - x 0) ≤ faceHarmFreq L m₁ m₂ * L :=
    mul_le_mul_of_nonneg_left (by linarith [h0_mem.1]) (faceHarmFreq_pos hL m₁ m₂).le
  have hsh : |Real.sinh (faceHarmFreq L m₁ m₂ * (L / 2 - x 0))| ≤
      Real.sinh (faceHarmFreq L m₁ m₂ * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr harg_nn)]
    exact Real.sinh_le_sinh.mpr harg_le
  have hs1 : |dirSine1D L m₁ (x 1)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  have hs2 : |dirSine1D L m₂ (x 2)| ≤ Real.sqrt (2 / L) := by
    unfold dirSine1D
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  rw [abs_mul, abs_mul]
  calc |Real.sinh (faceHarmFreq L m₁ m₂ * (L / 2 - x 0))| * |dirSine1D L m₁ (x 1)| *
        |dirSine1D L m₂ (x 2)|
      ≤ Real.sinh (faceHarmFreq L m₁ m₂ * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
        mul_le_mul (mul_le_mul hsh hs1 (abs_nonneg _)
          (Real.sinh_nonneg_iff.mpr (mul_nonneg (faceHarmFreq_pos hL _ _).le hL.le))) hs2
          (abs_nonneg _) (mul_nonneg
            (Real.sinh_nonneg_iff.mpr (mul_nonneg (faceHarmFreq_pos hL _ _).le hL.le))
            (Real.sqrt_nonneg _))
    _ = Real.sinh (faceHarmFreq L m₁ m₂ * L) * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) := by ring
    _ = Real.sinh (faceHarmFreq L m₁ m₂ * L) * (2 / L) := by rw [Real.mul_self_sqrt (by positivity)]

private lemma df_integral_boxSetND_eq_iterated_real {L : ℝ} (hL : 0 < L) (j : Fin 3)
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

private lemma df_intervalIntegrable_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hpt : (fun t => ∑ i ∈ insert k s, f i t) = fun t => f k t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hk
    rw [hpt]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma df_intervalIntegral_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfk : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k s)
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      df_intervalIntegrable_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun t => ∑ i ∈ insert k s, f i t) = fun t => f k t + ∑ i ∈ s, f i t :=
      funext fun t => Finset.sum_insert hk
    rw [hpt, intervalIntegral.integral_add hfk hfs, Finset.sum_insert hk,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma df_integrable_finset_sum {ι : Type*} {α : Type*} [MeasurableSpace α]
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

private lemma df_tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N : ℕ => ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun N : ℕ => ∑ i ∈ insert k s, f i N) = fun N => f k N + ∑ i ∈ s, f i N :=
      funext fun N => Finset.sum_insert hk
    rw [hpt, Finset.sum_insert hk]
    exact h1.add h2

/-! ### Section 3: 1D Dirichlet-Sine Bessel Decay, 3-Sine Identity, and Symmetric-Angle Resonance -/

/-- Exact 1D Bessel inequality for the orthonormal Dirichlet sine basis `dirSine1D L n`:
for every continuous `f : ℝ → ℝ` and every finite set `S : Finset ℕ`,
`∑ n ∈ S, (∫ t in (-L/2)..(L/2), f t * dirSine1D L n t)² ≤ ∫ t in (-L/2)..(L/2), f t²`. -/
private lemma dirSine1D_bessel_finset {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f)
    (S : Finset ℕ) :
    ∑ n ∈ S, (∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t) ^ 2 ≤
      ∫ t in (-L / 2)..(L / 2), f t ^ 2 := by
  set c : ℕ → ℝ := fun n => ∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t
  set g : ℝ → ℝ := fun t => ∑ n ∈ S, c n * dirSine1D L n t
  have hg_c : Continuous g := by
    dsimp only [g]
    exact sl_cont_finset_sum S fun n _ =>
      continuous_const.mul (dirSine1D_contDiff L n).continuous
  have hnn : 0 ≤ ∫ t in (-L / 2)..(L / 2), (f t - g t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hfg : ∫ t in (-L / 2)..(L / 2), f t * g t = ∑ n ∈ S, c n ^ 2 := by
    have hpt : (fun t => f t * g t) = fun t => ∑ n ∈ S, c n * (f t * dirSine1D L n t) :=
      funext fun t => by
        dsimp only [g]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    rw [hpt, df_intervalIntegral_finset_sum S (fun n t => c n * (f t * dirSine1D L n t)) fun n _ =>
      (continuous_const.mul (hf.mul (dirSine1D_contDiff L n).continuous)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul]; dsimp only [c]; ring
  have hgg : ∫ t in (-L / 2)..(L / 2), g t ^ 2 = ∑ n ∈ S, c n ^ 2 := by
    have hpt : (fun t => g t ^ 2) = fun t => ∑ m ∈ S, ∑ n ∈ S,
        (c m * c n) * (dirSine1D L m t * dirSine1D L n t) := funext fun t => by
      dsimp only [g]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hpt, df_intervalIntegral_finset_sum S (fun m t => ∑ n ∈ S,
        (c m * c n) * (dirSine1D L m t * dirSine1D L n t)) fun m _ =>
      (sl_cont_finset_sum S fun n _ => continuous_const.mul
        ((dirSine1D_contDiff L m).continuous.mul
          (dirSine1D_contDiff L n).continuous)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [df_intervalIntegral_finset_sum S (fun n t =>
        (c m * c n) * (dirSine1D L m t * dirSine1D L n t)) fun n _ =>
      (continuous_const.mul ((dirSine1D_contDiff L m).continuous.mul
        (dirSine1D_contDiff L n).continuous)).intervalIntegrable _ _]
    have hinner : ∀ n ∈ S,
        ∫ t in (-L / 2)..(L / 2), (c m * c n) * (dirSine1D L m t * dirSine1D L n t) =
          if m = n then c m ^ 2 else 0 := fun n _ => by
      rw [intervalIntegral.integral_const_mul, integral_dirSine1D_mul hL m n]
      split_ifs with hmn
      · subst hmn; ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq S m]; simp only [hm, ↓reduceIte]
  have hexp : ∫ t in (-L / 2)..(L / 2), (f t - g t) ^ 2 =
      (∫ t in (-L / 2)..(L / 2), f t ^ 2) - 2 * (∫ t in (-L / 2)..(L / 2), f t * g t) +
        (∫ t in (-L / 2)..(L / 2), g t ^ 2) := by
    have hpt : (fun t => (f t - g t) ^ 2) = fun t => f t ^ 2 - 2 * (f t * g t) + g t ^ 2 :=
      funext fun t => by ring
    have hi_f2 : IntervalIntegrable (fun t => f t ^ 2) volume (-L / 2) (L / 2) :=
      (hf.pow 2).intervalIntegrable _ _
    have hi_fg : IntervalIntegrable (fun t => 2 * (f t * g t)) volume (-L / 2) (L / 2) :=
      (continuous_const.mul (hf.mul hg_c)).intervalIntegrable _ _
    have hi_g2 : IntervalIntegrable (fun t => g t ^ 2) volume (-L / 2) (L / 2) :=
      (hg_c.pow 2).intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_add (hi_f2.sub hi_fg) hi_g2,
      intervalIntegral.integral_sub hi_f2 hi_fg, intervalIntegral.integral_const_mul]
  linarith [hnn, hexp, hfg, hgg]

/-- 1D Riemann–Lebesgue decay along the Dirichlet sine basis:
for any continuous `f : ℝ → ℝ`, `∫_{-L/2}^{L/2} f(t) dirSine1D L n t dt → 0` as `n → ∞`. -/
lemma intervalIntegral_mul_dirSine1D_tendsto_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Tendsto (fun n : ℕ => ∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ => (∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (dirSine1D_bessel_finset hL hf)
  have hsq : Tendsto (fun n : ℕ => (∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t) ^ 2)
      atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero]
  have h2 : |∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t| ^ 2 < ε ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (∫ t in (-L / 2)..(L / 2), f t * dirSine1D L n t)]

private lemma df_abs_dirSine1D_le {L : ℝ} (n : ℕ) (t : ℝ) :
    |dirSine1D L n t| ≤ Real.sqrt (2 / L) := by
  unfold dirSine1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

private lemma df_continuous_boxPoint_coord (j : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint b3 j t y) := by
  have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
    funext fun t => boxPoint_eq_add_smul b3 j t y
  rw [hfun]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma df_continuous_boxPoint_pair (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) := by
  have hfun : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) =
      fun p => boxPoint b3 j 0 p.1 + p.2 • b3 j :=
    funext fun p => boxPoint_eq_add_smul b3 j p.2 p.1
  rw [hfun]
  exact ((continuous_boxPoint b3 j 0).comp continuous_fst).add
    (continuous_snd.smul continuous_const)

/-- 3D box Riemann–Lebesgue along coordinate `1`: if `j₁ N → ∞`, then for ANY sequence `j₂ : ℕ → ℕ`
and ANY continuous `G : R3 → ℝ`,
`∫_{Q_L} G(x) dirSine1D L (j₁ N) (x 1) dirSine1D L (j₂ N) (x 2) dx → 0`. -/
lemma boxIntegral_mul_dirSine1D_coord1_tendsto_zero {L : ℝ} (hL : 0 < L)
    {G : R3 → ℝ} (hG : Continuous G) {j₁ j₂ : ℕ → ℕ} (hj₁ : Tendsto j₁ atTop atTop) :
    Tendsto (fun N : ℕ => ∫ x in boxSetND b3 L,
        G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)) atTop (𝓝 0) := by
  have hK : IsCompact (closedBox3 L) := isCompact_closedBox3 L
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : R3) ∈ closedBox3 L :=
      df_mem_closedBox3_of_coord fun _ => by simp; constructor <;> linarith
    exact (norm_nonneg (G 0)).trans (hM 0 h0)
  set S : ℕ → (Fin 2 → ℝ) → ℝ := fun N y =>
    |∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) u|
  have hS_cont : ∀ N : ℕ, Continuous (S N) := fun N => by
    dsimp only [S]
    refine Continuous.abs (continuous_iff_continuousAt.mpr fun y₀ => ?_)
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        G (boxPoint b3 1 p.2 p.1) * dirSine1D L (j₁ N) p.2) :=
      (hG.comp (df_continuous_boxPoint_pair 1)).mul
        ((dirSine1D_contDiff L (j₁ N)).continuous.comp continuous_snd)
    have hKprod : IsCompact (Metric.closedBall y₀ 1 ×ˢ Set.Icc (-L / 2) (L / 2)) :=
      (isCompact_closedBall y₀ 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hPhi_c.continuousOn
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
  have hbound : ∀ N : ℕ,
      ‖∫ x in boxSetND b3 L, G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)‖ ≤
        Real.sqrt (2 / L) * ∫ y in boxCube 2 L, S N y := fun N => by
    have hfc : Continuous (fun x : R3 =>
        G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)) :=
      (hG.mul ((dirSine1D_contDiff L (j₁ N)).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L (j₂ N)).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hit : (∫ x in boxSetND b3 L,
          G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)) =
        ∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2),
          G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) ((boxPoint b3 1 u y) 1) *
            dirSine1D L (j₂ N) ((boxPoint b3 1 u y) 2) :=
      df_integral_boxSetND_eq_iterated_real hL 1 hfc
    rw [hit]
    have hslice_eq : ∀ y : Fin 2 → ℝ,
        (∫ u in (-L / 2)..(L / 2),
          G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) ((boxPoint b3 1 u y) 1) *
            dirSine1D L (j₂ N) ((boxPoint b3 1 u y) 2)) =
        dirSine1D L (j₂ N) (y 1) *
          (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) u) := fun y => by
      have hc1 : ∀ u : ℝ, (boxPoint b3 1 u y) 1 = u := fun u => by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 1 u y
      have hc2 : ∀ u : ℝ, (boxPoint b3 1 u y) 2 = y 1 := fun u => by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 1 u y 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hc1 u, hc2 u]; ring
    simp_rw [hslice_eq]
    have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
    have hS_int : IntegrableOn (S N) (boxCube 2 L) volume :=
      ((hS_cont N).continuousOn.integrableOn_compact hK2).mono_set hsub2
    have hL_cont : Continuous (fun y : Fin 2 → ℝ =>
        ‖dirSine1D L (j₂ N) (y 1) *
          ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) u‖) := by
      have hrew : (fun y : Fin 2 → ℝ =>
          ‖dirSine1D L (j₂ N) (y 1) *
            ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) u‖) =
          fun y => |dirSine1D L (j₂ N) (y 1)| * S N y := funext fun y => by
        simp only [Real.norm_eq_abs, abs_mul, S]
      rw [hrew]
      exact (((dirSine1D_contDiff L (j₂ N)).continuous.comp (continuous_apply 1)).abs).mul
        (hS_cont N)
    have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
        ‖dirSine1D L (j₂ N) (y 1) *
          ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L (j₁ N) u‖)
        (boxCube 2 L) volume :=
      (hL_cont.continuousOn.integrableOn_compact hK2).mono_set hsub2
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on hL_int (hS_int.const_mul _) (measurableSet_boxCube 2 L) fun y _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (df_abs_dirSine1D_le (j₂ N) (y 1)) (abs_nonneg _)
  have hS_lim : Tendsto (fun N : ℕ => ∫ y in boxCube 2 L, S N y) atTop (𝓝 0) := by
    have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
      unfold boxCube; rw [volume_pi_pi]
      have hL2 : L / 2 - -L / 2 = L := by ring
      simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
    have hdom_int : Integrable (fun _ : Fin 2 → ℝ => L * (M * Real.sqrt (2 / L)))
        (volume.restrict (boxCube 2 L)) :=
      integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
    have h0_int : (∫ _y in boxCube 2 L, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => L * (M * Real.sqrt (2 / L))) (fun N => (hS_cont N).aestronglyMeasurable)
      hdom_int ?_ ?_
    · intro N
      filter_upwards [ae_restrict_mem (measurableSet_boxCube 2 L)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : -L / 2 ≤ L / 2)).trans ?_
      have hmono := intervalIntegral.integral_mono_on (by linarith : -L / 2 ≤ L / 2)
        (((hG.comp (df_continuous_boxPoint_coord 1 y)).mul
          (dirSine1D_contDiff L (j₁ N)).continuous).abs.intervalIntegrable
            (μ := volume) (-L / 2) (L / 2))
        (intervalIntegrable_const (c := M * Real.sqrt (2 / L))) (fun u hu => ?_)
      · refine hmono.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hL2 : L / 2 - -L / 2 = L := by ring
        rw [hL2]
      · have hcl : boxPoint b3 1 u y ∈ closedBox3 L :=
          df_mem_closedBox3_of_coord fun i => by
            rw [← sl_inner_b3 i]
            by_cases hi : i = 1
            · subst hi; rw [boxPoint_inner_same b3 1 u y]; exact hu
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              rw [boxPoint_inner_succAbove b3 1 u y r]
              have hyr := hy r trivial
              exact ⟨hyr.1.le, hyr.2⟩
        rw [Pi.mul_apply, Function.comp_apply, abs_mul]
        have hGb : |G (boxPoint b3 1 u y)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM (boxPoint b3 1 u y) hcl
        exact mul_le_mul hGb (df_abs_dirSine1D_le (j₁ N) u) (abs_nonneg _) hM_nn
    · filter_upwards with y
      have h1 := (intervalIntegral_mul_dirSine1D_tendsto_zero hL
        (hG.comp (df_continuous_boxPoint_coord 1 y))).comp hj₁
      simpa [S] using h1.abs
  have hmul_lim : Tendsto (fun N : ℕ => Real.sqrt (2 / L) * ∫ y in boxCube 2 L, S N y)
      atTop (𝓝 0) := by
    simpa using hS_lim.const_mul (Real.sqrt (2 / L))
  exact squeeze_zero_norm hbound hmul_lim

/-- 3D box Riemann–Lebesgue along coordinate `2`: symmetric counterpart of
`boxIntegral_mul_dirSine1D_coord1_tendsto_zero`. -/
lemma boxIntegral_mul_dirSine1D_coord2_tendsto_zero {L : ℝ} (hL : 0 < L)
    {G : R3 → ℝ} (hG : Continuous G) {j₁ j₂ : ℕ → ℕ} (hj₂ : Tendsto j₂ atTop atTop) :
    Tendsto (fun N : ℕ => ∫ x in boxSetND b3 L,
        G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)) atTop (𝓝 0) := by
  have hK : IsCompact (closedBox3 L) := isCompact_closedBox3 L
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : R3) ∈ closedBox3 L :=
      df_mem_closedBox3_of_coord fun _ => by simp; constructor <;> linarith
    exact (norm_nonneg (G 0)).trans (hM 0 h0)
  set S : ℕ → (Fin 2 → ℝ) → ℝ := fun N y =>
    |∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L (j₂ N) u|
  have hS_cont : ∀ N : ℕ, Continuous (S N) := fun N => by
    dsimp only [S]
    refine Continuous.abs (continuous_iff_continuousAt.mpr fun y₀ => ?_)
    have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        G (boxPoint b3 2 p.2 p.1) * dirSine1D L (j₂ N) p.2) :=
      (hG.comp (df_continuous_boxPoint_pair 2)).mul
        ((dirSine1D_contDiff L (j₂ N)).continuous.comp continuous_snd)
    have hKprod : IsCompact (Metric.closedBall y₀ 1 ×ˢ Set.Icc (-L / 2) (L / 2)) :=
      (isCompact_closedBall y₀ 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hPhi_c.continuousOn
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
  have hbound : ∀ N : ℕ,
      ‖∫ x in boxSetND b3 L, G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)‖ ≤
        Real.sqrt (2 / L) * ∫ y in boxCube 2 L, S N y := fun N => by
    have hfc : Continuous (fun x : R3 =>
        G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)) :=
      (hG.mul ((dirSine1D_contDiff L (j₁ N)).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L (j₂ N)).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hit : (∫ x in boxSetND b3 L,
          G x * dirSine1D L (j₁ N) (x 1) * dirSine1D L (j₂ N) (x 2)) =
        ∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2),
          G (boxPoint b3 2 u y) * dirSine1D L (j₁ N) ((boxPoint b3 2 u y) 1) *
            dirSine1D L (j₂ N) ((boxPoint b3 2 u y) 2) :=
      df_integral_boxSetND_eq_iterated_real hL 2 hfc
    rw [hit]
    have hslice_eq : ∀ y : Fin 2 → ℝ,
        (∫ u in (-L / 2)..(L / 2),
          G (boxPoint b3 2 u y) * dirSine1D L (j₁ N) ((boxPoint b3 2 u y) 1) *
            dirSine1D L (j₂ N) ((boxPoint b3 2 u y) 2)) =
        dirSine1D L (j₁ N) (y 1) *
          (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L (j₂ N) u) := fun y => by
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
    have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
    have hS_int : IntegrableOn (S N) (boxCube 2 L) volume :=
      ((hS_cont N).continuousOn.integrableOn_compact hK2).mono_set hsub2
    have hL_cont : Continuous (fun y : Fin 2 → ℝ =>
        ‖dirSine1D L (j₁ N) (y 1) *
          ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L (j₂ N) u‖) := by
      have hrew : (fun y : Fin 2 → ℝ =>
          ‖dirSine1D L (j₁ N) (y 1) *
            ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L (j₂ N) u‖) =
          fun y => |dirSine1D L (j₁ N) (y 1)| * S N y := funext fun y => by
        simp only [Real.norm_eq_abs, abs_mul, S]
      rw [hrew]
      exact (((dirSine1D_contDiff L (j₁ N)).continuous.comp (continuous_apply 1)).abs).mul
        (hS_cont N)
    have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
        ‖dirSine1D L (j₁ N) (y 1) *
          ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L (j₂ N) u‖)
        (boxCube 2 L) volume :=
      (hL_cont.continuousOn.integrableOn_compact hK2).mono_set hsub2
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on hL_int (hS_int.const_mul _) (measurableSet_boxCube 2 L) fun y _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (df_abs_dirSine1D_le (j₁ N) (y 1)) (abs_nonneg _)
  have hS_lim : Tendsto (fun N : ℕ => ∫ y in boxCube 2 L, S N y) atTop (𝓝 0) := by
    have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
      unfold boxCube; rw [volume_pi_pi]
      have hL2 : L / 2 - -L / 2 = L := by ring
      simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
    have hdom_int : Integrable (fun _ : Fin 2 → ℝ => L * (M * Real.sqrt (2 / L)))
        (volume.restrict (boxCube 2 L)) :=
      integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
    have h0_int : (∫ _y in boxCube 2 L, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => L * (M * Real.sqrt (2 / L))) (fun N => (hS_cont N).aestronglyMeasurable)
      hdom_int ?_ ?_
    · intro N
      filter_upwards [ae_restrict_mem (measurableSet_boxCube 2 L)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : -L / 2 ≤ L / 2)).trans ?_
      have hmono := intervalIntegral.integral_mono_on (by linarith : -L / 2 ≤ L / 2)
        (((hG.comp (df_continuous_boxPoint_coord 2 y)).mul
          (dirSine1D_contDiff L (j₂ N)).continuous).abs.intervalIntegrable
            (μ := volume) (-L / 2) (L / 2))
        (intervalIntegrable_const (c := M * Real.sqrt (2 / L))) (fun u hu => ?_)
      · refine hmono.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hL2 : L / 2 - -L / 2 = L := by ring
        rw [hL2]
      · have hcl : boxPoint b3 2 u y ∈ closedBox3 L :=
          df_mem_closedBox3_of_coord fun i => by
            rw [← sl_inner_b3 i]
            by_cases hi : i = 2
            · subst hi; rw [boxPoint_inner_same b3 2 u y]; exact hu
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              rw [boxPoint_inner_succAbove b3 2 u y r]
              have hyr := hy r trivial
              exact ⟨hyr.1.le, hyr.2⟩
        rw [Pi.mul_apply, Function.comp_apply, abs_mul]
        have hGb : |G (boxPoint b3 2 u y)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM (boxPoint b3 2 u y) hcl
        exact mul_le_mul hGb (df_abs_dirSine1D_le (j₂ N) u) (abs_nonneg _) hM_nn
    · filter_upwards with y
      have h1 := (intervalIntegral_mul_dirSine1D_tendsto_zero hL
        (hG.comp (df_continuous_boxPoint_coord 2 y))).comp hj₂
      simpa [S] using h1.abs
  have hmul_lim : Tendsto (fun N : ℕ => Real.sqrt (2 / L) * ∫ y in boxCube 2 L, S N y)
      atTop (𝓝 0) := by
    simpa using hS_lim.const_mul (Real.sqrt (2 / L))
  exact squeeze_zero_norm hbound hmul_lim

/-- Exact 3-sine product-to-sum identity for `dirSine1D`:
for `p ≤ a` and `p ≤ c`,
`dirSine1D L a t * dirSine1D L c t * dirSine1D L (a + c - p) t = (1 / (2 L)) *`
`(dirSine1D L p + dirSine1D L (2a-p) + dirSine1D L (2c-p) - dirSine1D L (2a+2c+2-p)) t`. -/
lemma dirSine1D_mul_three {L : ℝ} (hL : 0 < L) {a c p : ℕ} (hpa : p ≤ a) (hpc : p ≤ c) (t : ℝ) :
    dirSine1D L a t * dirSine1D L c t * dirSine1D L (a + c - p) t =
      (1 / (2 * L)) * (dirSine1D L p t + dirSine1D L (2 * a - p) t +
        dirSine1D L (2 * c - p) t - dirSine1D L (2 * a + 2 * c + 2 - p) t) := by
  have htrig : ∀ α β γ : ℝ,
      Real.sin α * Real.sin β * Real.sin γ =
        (1 / 4 : ℝ) * (Real.sin (α + β - γ) + Real.sin (α - β + γ) +
          Real.sin (-α + β + γ) - Real.sin (α + β + γ)) := fun α β γ => by
    have h1 : Real.sin α * Real.sin β = (Real.cos (α - β) - Real.cos (α + β)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have h2 : Real.cos (α - β) * Real.sin γ =
        (Real.sin (α - β + γ) + Real.sin (-α + β + γ)) / 2 := by
      have ha : α - β + γ = γ + (α - β) := by ring
      have hb : -α + β + γ = γ - (α - β) := by ring
      rw [ha, hb, Real.sin_add γ (α - β), Real.sin_sub γ (α - β)]; ring
    have h3 : Real.cos (α + β) * Real.sin γ =
        (Real.sin (α + β + γ) - Real.sin (α + β - γ)) / 2 := by
      have ha : α + β + γ = (α + β) + γ := by ring
      have hb : α + β - γ = (α + β) - γ := by ring
      rw [ha, hb, Real.sin_add (α + β) γ, Real.sin_sub (α + β) γ]; ring
    calc Real.sin α * Real.sin β * Real.sin γ
        = (Real.cos (α - β) * Real.sin γ - Real.cos (α + β) * Real.sin γ) / 2 := by
          rw [h1]; ring
      _ = _ := by rw [h2, h3]; ring
  set θ : ℝ := Real.pi * (t + L / 2) / L
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hcast1 : ((a + c - p : ℕ) : ℝ) = (a : ℝ) + (c : ℝ) - (p : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hcast2 : ((2 * a - p : ℕ) : ℝ) = 2 * (a : ℝ) - (p : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast3 : ((2 * c - p : ℕ) : ℝ) = 2 * (c : ℝ) - (p : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast4 : ((2 * a + 2 * c + 2 - p : ℕ) : ℝ) = 2 * (a : ℝ) + 2 * (c : ℝ) + 2 - (p : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have harg : ∀ n : ℕ, Real.pi * ((n : ℝ) + 1) * (t + L / 2) / L = ((n : ℝ) + 1) * θ := fun n => by
    dsimp only [θ]; ring
  unfold dirSine1D
  simp_rw [harg]
  have hprod : Real.sqrt (2 / L) * Real.sin (((a : ℝ) + 1) * θ) *
        (Real.sqrt (2 / L) * Real.sin (((c : ℝ) + 1) * θ)) *
        (Real.sqrt (2 / L) * Real.sin ((((a + c - p : ℕ) : ℝ) + 1) * θ)) =
      (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.sqrt (2 / L) *
        (Real.sin (((a : ℝ) + 1) * θ) * Real.sin (((c : ℝ) + 1) * θ) *
          Real.sin ((((a + c - p : ℕ) : ℝ) + 1) * θ)) := by ring
  rw [hprod, hsq, htrig]
  have he1 : ((a : ℝ) + 1) * θ + ((c : ℝ) + 1) * θ - ((((a + c - p : ℕ) : ℝ) + 1) * θ) =
      ((p : ℝ) + 1) * θ := by rw [hcast1]; ring
  have he2 : ((a : ℝ) + 1) * θ - ((c : ℝ) + 1) * θ + ((((a + c - p : ℕ) : ℝ) + 1) * θ) =
      (((2 * a - p : ℕ) : ℝ) + 1) * θ := by rw [hcast1, hcast2]; ring
  have he3 : -(((a : ℝ) + 1) * θ) + ((c : ℝ) + 1) * θ + ((((a + c - p : ℕ) : ℝ) + 1) * θ) =
      (((2 * c - p : ℕ) : ℝ) + 1) * θ := by rw [hcast1, hcast3]; ring
  have he4 : ((a : ℝ) + 1) * θ + ((c : ℝ) + 1) * θ + ((((a + c - p : ℕ) : ℝ) + 1) * θ) =
      (((2 * a + 2 * c + 2 - p : ℕ) : ℝ) + 1) * θ := by rw [hcast1, hcast4]; ring
  rw [he1, he2, he3, he4]
  ring

/-! ### Section 3b: Symmetric-Angle Resonance Limit for `8 e^{-lam0 L} sinh² sinh` -/

/-- Exact algebraic expansion of the rescaled `x 0` kernel:
`8 * exp(-lam0 L) * sinh(lam1 s)² * sinh(lam0 (L - s))` equals the leading exponential
`exp((2 lam1 - lam0) s)` plus five exponentially decaying boundary/mirror terms! -/
lemma rescaled_sinh_kernel_eq (lam1 lam0 L s : ℝ) :
    8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) ^ 2 * Real.sinh (lam0 * (L - s)) =
      Real.exp ((2 * lam1 - lam0) * s) -
      2 * Real.exp (-lam0 * s) +
      Real.exp (-(2 * lam1 + lam0) * s) -
      Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) +
      2 * Real.exp (-lam0 * (2 * L - s)) -
      Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s)) := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : ((Real.exp (lam1 * s) - Real.exp (-(lam1 * s))) / 2) ^ 2 =
      (Real.exp (2 * lam1 * s) - 2 + Real.exp (-2 * lam1 * s)) / 4 := by
    have ha : Real.exp (lam1 * s) * Real.exp (lam1 * s) = Real.exp (2 * lam1 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-(lam1 * s)) * Real.exp (-(lam1 * s)) = Real.exp (-2 * lam1 * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc : Real.exp (lam1 * s) * Real.exp (-(lam1 * s)) = 1 := by
      rw [← Real.exp_add]; simp
    calc ((Real.exp (lam1 * s) - Real.exp (-(lam1 * s))) / 2) ^ 2
        = (Real.exp (lam1 * s) * Real.exp (lam1 * s) -
            2 * (Real.exp (lam1 * s) * Real.exp (-(lam1 * s))) +
            Real.exp (-(lam1 * s)) * Real.exp (-(lam1 * s))) / 4 := by ring
      _ = _ := by rw [ha, hb, hc]; ring
  rw [h1]
  have h2 : 8 * Real.exp (-lam0 * L) *
      ((Real.exp (2 * lam1 * s) - 2 + Real.exp (-2 * lam1 * s)) / 4) *
        ((Real.exp (lam0 * (L - s)) - Real.exp (-(lam0 * (L - s)))) / 2) =
      (Real.exp (2 * lam1 * s) - 2 + Real.exp (-2 * lam1 * s)) *
        (Real.exp (-lam0 * L) * Real.exp (lam0 * (L - s)) -
          Real.exp (-lam0 * L) * Real.exp (-(lam0 * (L - s)))) := by ring
  rw [h2, ← Real.exp_add, ← Real.exp_add]
  have ha1 : -lam0 * L + lam0 * (L - s) = -lam0 * s := by ring
  have ha2 : -lam0 * L + -(lam0 * (L - s)) = -lam0 * (2 * L - s) := by ring
  rw [ha1, ha2]
  have expand_rhs :
      (Real.exp (2 * lam1 * s) - 2 + Real.exp (-2 * lam1 * s)) *
        (Real.exp (-lam0 * s) - Real.exp (-lam0 * (2 * L - s))) =
      Real.exp (2 * lam1 * s) * Real.exp (-lam0 * s) -
      2 * Real.exp (-lam0 * s) +
      Real.exp (-2 * lam1 * s) * Real.exp (-lam0 * s) -
      Real.exp (2 * lam1 * s) * Real.exp (-lam0 * (2 * L - s)) +
      2 * Real.exp (-lam0 * (2 * L - s)) -
      Real.exp (-2 * lam1 * s) * Real.exp (-lam0 * (2 * L - s)) := by ring
  rw [expand_rhs, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have e1 : 2 * lam1 * s + -lam0 * s = (2 * lam1 - lam0) * s := by ring
  have e2 : -2 * lam1 * s + -lam0 * s = -(2 * lam1 + lam0) * s := by ring
  have e3 : 2 * lam1 * s + -lam0 * (2 * L - s) =
      (2 * lam1 - lam0) * s - 2 * lam0 * (L - s) := by ring
  have e4 : -2 * lam1 * s + -lam0 * (2 * L - s) =
      -(2 * lam1 + lam0) * s - 2 * lam0 * (L - s) := by ring
  rw [e1, e2, e3, e4]

/-- Uniform upper bound on the rescaled `x 0` kernel on `[0, L]` whenever `lam1 ≥ 0`, `lam0 ≥ 0`,
and `2 lam1 - lam0 ≤ R`. -/
lemma abs_rescaled_sinh_kernel_le {lam1 lam0 L s R : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam0 : 0 ≤ lam0) (hs0 : 0 ≤ s) (hsL : s ≤ L)
    (hR_nn : 0 ≤ R) (hdiff : 2 * lam1 - lam0 ≤ R) :
    |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) ^ 2 * Real.sinh (lam0 * (L - s))| ≤
      2 * Real.exp (R * L) + 6 := by
  rw [rescaled_sinh_kernel_eq]
  have h1 : Real.exp ((2 * lam1 - lam0) * s) ≤ Real.exp (R * L) := by
    apply Real.exp_le_exp.mpr
    calc (2 * lam1 - lam0) * s ≤ R * s := mul_le_mul_of_nonneg_right hdiff hs0
      _ ≤ R * L := mul_le_mul_of_nonneg_left hsL hR_nn
  have h2 : Real.exp (-lam0 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : Real.exp (-(2 * lam1 + lam0) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h4 : Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) ≤ Real.exp (R * L) := by
    apply Real.exp_le_exp.mpr
    have hsub : 0 ≤ 2 * lam0 * (L - s) := mul_nonneg (by linarith) (by linarith)
    calc (2 * lam1 - lam0) * s - 2 * lam0 * (L - s) ≤ (2 * lam1 - lam0) * s := by linarith
      _ ≤ R * s := mul_le_mul_of_nonneg_right hdiff hs0
      _ ≤ R * L := mul_le_mul_of_nonneg_left hsL hR_nn
  have h5 : Real.exp (-lam0 * (2 * L - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h6 : Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hp : ∀ a : ℝ, |Real.exp a| = Real.exp a := fun a => abs_of_pos (Real.exp_pos a)
  calc |Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
          Real.exp (-(2 * lam1 + lam0) * s) -
          Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) +
          2 * Real.exp (-lam0 * (2 * L - s)) -
          Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s))|
      ≤ |Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
          Real.exp (-(2 * lam1 + lam0) * s) -
          Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)) +
          2 * Real.exp (-lam0 * (2 * L - s))| +
          |Real.exp (-(2 * lam1 + lam0) * s - 2 * lam0 * (L - s))| := abs_sub _ _
    _ ≤ |Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
          Real.exp (-(2 * lam1 + lam0) * s) -
          Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s))| +
          |2 * Real.exp (-lam0 * (2 * L - s))| + 1 := by
        rw [hp]; linarith [abs_add_le
          (Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
            Real.exp (-(2 * lam1 + lam0) * s) -
            Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)))
          (2 * Real.exp (-lam0 * (2 * L - s)))]
    _ ≤ |Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
          Real.exp (-(2 * lam1 + lam0) * s)| +
          |Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s))| +
          2 * Real.exp (-lam0 * (2 * L - s)) + 1 := by
        rw [abs_mul, abs_two, hp]
        linarith [abs_sub
          (Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s) +
            Real.exp (-(2 * lam1 + lam0) * s))
          (Real.exp ((2 * lam1 - lam0) * s - 2 * lam0 * (L - s)))]
    _ ≤ |Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s)| +
          |Real.exp (-(2 * lam1 + lam0) * s)| +
          Real.exp (R * L) + 2 + 1 := by
        rw [hp]
        linarith [abs_add_le
          (Real.exp ((2 * lam1 - lam0) * s) - 2 * Real.exp (-lam0 * s))
          (Real.exp (-(2 * lam1 + lam0) * s))]
    _ ≤ |Real.exp ((2 * lam1 - lam0) * s)| + |2 * Real.exp (-lam0 * s)| + 1 +
          Real.exp (R * L) + 2 + 1 := by
        rw [hp]
        linarith [abs_sub (Real.exp ((2 * lam1 - lam0) * s)) (2 * Real.exp (-lam0 * s))]
    _ ≤ 2 * Real.exp (R * L) + 6 := by
        rw [hp, abs_mul, abs_two, hp]; linarith

/-- Symmetric-angle offset `Δ(c, N) = ⌊c √N⌋` and companion index `K(c, N) = N - Δ(c, N)`. -/
noncomputable def symDelta (c : ℝ) (N : ℕ) : ℕ := Nat.floor (c * Real.sqrt (N : ℝ))

noncomputable def symK (c : ℝ) (N : ℕ) : ℕ := N - symDelta c N

/-- Target real Laplace exponent `r(L, c, p, q) = (π/L) * (c²/(2√2) + (p + q + 2)/√2)`. -/
noncomputable def symLaplaceRate (L c : ℝ) (p q : ℕ) : ℝ :=
  (Real.pi / L) * (c ^ 2 / (2 * Real.sqrt 2) + ((p : ℝ) + (q : ℝ) + 2) / Real.sqrt 2)

private lemma tendsto_symDelta_div_sqrt {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ => (symDelta c N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 c) := by
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hlo : Tendsto (fun N : ℕ => c - (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    have hlt := Nat.lt_floor_add_one (c * Real.sqrt (N : ℝ))
    have h1 : c * Real.sqrt (N : ℝ) - 1 ≤ (symDelta c N : ℝ) := by dsimp only [symDelta]; linarith
    calc c - (Real.sqrt (N : ℝ))⁻¹ = (c * Real.sqrt (N : ℝ) - 1) / Real.sqrt (N : ℝ) := by
          field_simp [hN_pos.ne']
      _ ≤ (symDelta c N : ℝ) / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right h1 hN_pos.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    have hle : (symDelta c N : ℝ) ≤ c * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
    rw [div_le_iff₀ hN_pos]; exact hle

private lemma tendsto_symDelta_div_nat {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ => (symDelta c N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_symDelta_div_sqrt hc
  have hinv : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun N : ℕ => ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) *
      (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 (c * 0)) := h1.mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hN_nn, ← div_eq_mul_inv]

private lemma eventually_symDelta_le_half (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, 2 * symDelta c N ≤ N := by
  have h := tendsto_symDelta_div_nat hc
  have hlt : ∀ᶠ N : ℕ in atTop, (symDelta c N : ℝ) / (N : ℝ) < 1 / 2 :=
    h.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlt, eventually_ge_atTop (1 : ℕ)] with N h1 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (symDelta c N : ℝ) < (1 / 2 : ℝ) * (N : ℝ) := (div_lt_iff₀ hN_pos).mp h1
  have h3 : ((2 * symDelta c N : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
  exact_mod_cast h3

private lemma tendsto_symK_atTop {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (symK c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_symDelta_le_half c hc)
  refine ⟨max N₀ (2 * M), fun N hN => ?_⟩
  have h1 := hN₀ N ((le_max_left _ _).trans hN)
  have h2 : 2 * M ≤ N := (le_max_right _ _).trans hN
  dsimp only [symK]; omega

/-- **Key Symmetric-Angle Frequency Resonance Limit:**
`2 λ(N, K(N)) - λ(N+K(N)-p, N+K(N)-q) → (π/L) (c²/(2√2) + (p+q+2)/√2)` as `N → ∞`! -/
lemma tendsto_symmetric_angle_freq_diff {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (p q : ℕ) :
    Tendsto (fun N : ℕ =>
        2 * faceHarmFreq L N (symK c N) -
          faceHarmFreq L (N + symK c N - p) (N + symK c N - q))
      atTop (𝓝 (symLaplaceRate L c p q)) := by
  have hdsq : Tendsto (fun N : ℕ => ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2)
      atTop (𝓝 (c ^ 2)) := (tendsto_symDelta_div_sqrt hc).pow 2
  have hd_nat : Tendsto (fun N : ℕ => (symDelta c N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_symDelta_div_nat hc
  have hinvN : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  -- Let `num N / den N` after multiplying by `(π / L)` via difference of squares:
  have hK_ev : ∀ᶠ N : ℕ in atTop, symDelta c N ≤ N ∧ p ≤ N + symK c N ∧ q ≤ N + symK c N := by
    filter_upwards [eventually_symDelta_le_half c hc,
      (tendsto_symK_atTop hc).eventually (eventually_ge_atTop (max p q))] with N h1 h2
    refine ⟨by omega, ?_, ?_⟩
    · have : p ≤ symK c N := (le_max_left p q).trans h2; omega
    · have : q ≤ symK c N := (le_max_right p q).trans h2; omega
  -- Numerator divided by `N`: `2 (Δ/√N)² + 2 (2 + 2/N - Δ/N) (p+q+2) - ((p+1)²+(q+1)²)/N`:
  set num : ℕ → ℝ := fun N =>
    2 * ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 +
    2 * (2 + 2 * (1 / (N : ℝ)) - (symDelta c N : ℝ) / (N : ℝ)) * ((p : ℝ) + (q : ℝ) + 2) -
    (((p : ℝ) + 1) ^ 2 + ((q : ℝ) + 1) ^ 2) * (1 / (N : ℝ))
  have hnum_lim : Tendsto num atTop (𝓝 (2 * c ^ 2 + 4 * ((p : ℝ) + (q : ℝ) + 2))) := by
    have h1 : Tendsto (fun N : ℕ => 2 * ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2)
        atTop (𝓝 (2 * c ^ 2)) := hdsq.const_mul 2
    have h2 : Tendsto (fun N : ℕ =>
        2 * (2 + 2 * (1 / (N : ℝ)) - (symDelta c N : ℝ) / (N : ℝ)) * ((p : ℝ) + (q : ℝ) + 2))
        atTop (𝓝 (2 * (2 + 2 * 0 - 0) * ((p : ℝ) + (q : ℝ) + 2))) :=
      (((tendsto_const_nhds.add (hinvN.const_mul 2)).sub hd_nat).const_mul 2).mul_const _
    have h3 : Tendsto (fun N : ℕ =>
        (((p : ℝ) + 1) ^ 2 + ((q : ℝ) + 1) ^ 2) * (1 / (N : ℝ)))
        atTop (𝓝 ((((p : ℝ) + 1) ^ 2 + ((q : ℝ) + 1) ^ 2) * 0)) := hinvN.const_mul _
    have hlim : 2 * c ^ 2 + 2 * (2 + 2 * (0 : ℝ) - 0) * ((p : ℝ) + (q : ℝ) + 2) -
        (((p : ℝ) + 1) ^ 2 + ((q : ℝ) + 1) ^ 2) * 0 =
        2 * c ^ 2 + 4 * ((p : ℝ) + (q : ℝ) + 2) := by ring
    rw [← hlim]; exact (h1.add h2).sub h3
  -- Denominator divided by `N` (converges to `4 √2`):
  set den : ℕ → ℝ := fun N =>
    2 * Real.sqrt ((1 + 1 / (N : ℝ)) ^ 2 + (1 - (symDelta c N : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ^ 2) +
    Real.sqrt ((2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (p : ℝ)) * (1 / (N : ℝ))) ^ 2 +
      (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (q : ℝ)) * (1 / (N : ℝ))) ^ 2)
  have hden_lim : Tendsto den atTop (𝓝 (4 * Real.sqrt 2)) := by
    have ha : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) ^ 2 +
        (1 - (symDelta c N : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ^ 2) atTop (𝓝 2) := by
      have h1 : Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
        (tendsto_const_nhds.add hinvN).pow 2
      have h2 : Tendsto (fun N : ℕ => (1 - (symDelta c N : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ^ 2)
          atTop (𝓝 ((1 - 0 + 0) ^ 2)) := ((tendsto_const_nhds.sub hd_nat).add hinvN).pow 2
      have hlim : (1 + (0 : ℝ)) ^ 2 + (1 - 0 + 0) ^ 2 = 2 := by norm_num
      rw [← hlim]; exact h1.add h2
    have hb : Tendsto (fun N : ℕ =>
        (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (p : ℝ)) * (1 / (N : ℝ))) ^ 2 +
        (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (q : ℝ)) * (1 / (N : ℝ))) ^ 2) atTop (𝓝 8) := by
      have h1 : Tendsto (fun N : ℕ =>
          (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (p : ℝ)) * (1 / (N : ℝ))) ^ 2)
          atTop (𝓝 ((2 - 0 + (1 - (p : ℝ)) * 0) ^ 2)) :=
        ((tendsto_const_nhds.sub hd_nat).add (hinvN.const_mul _)).pow 2
      have h2 : Tendsto (fun N : ℕ =>
          (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (q : ℝ)) * (1 / (N : ℝ))) ^ 2)
          atTop (𝓝 ((2 - 0 + (1 - (q : ℝ)) * 0) ^ 2)) :=
        ((tendsto_const_nhds.sub hd_nat).add (hinvN.const_mul _)).pow 2
      have hlim : (2 - (0 : ℝ) + (1 - (p : ℝ)) * 0) ^ 2 +
          (2 - 0 + (1 - (q : ℝ)) * 0) ^ 2 = 8 := by ring
      rw [← hlim]; exact h1.add h2
    have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have htot := (ha.sqrt.const_mul 2).add hb.sqrt
    simpa [den, hsq8, show 2 * Real.sqrt 2 + 2 * Real.sqrt 2 = 4 * Real.sqrt 2 by ring] using htot
  have hden_ne : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hratio : Tendsto (fun N : ℕ => (Real.pi / L) * (num N / den N)) atTop
      (𝓝 (symLaplaceRate L c p q)) := by
    have hq := (hnum_lim.div hden_lim hden_ne).const_mul (Real.pi / L)
    have hlim_eq : (Real.pi / L) * ((2 * c ^ 2 + 4 * ((p : ℝ) + (q : ℝ) + 2)) / (4 * Real.sqrt 2)) =
        symLaplaceRate L c p q := by
      unfold symLaplaceRate
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hsq2]; ring
    rwa [hlim_eq] at hq
  refine hratio.congr' ?_
  filter_upwards [hK_ev, eventually_ge_atTop (1 : ℕ)] with N ⟨hdN, hpN, hqN⟩ hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_cast : (symK c N : ℝ) = (N : ℝ) - (symDelta c N : ℝ) := Nat.cast_sub hdN
  have hp_cast : ((N + symK c N - p : ℕ) : ℝ) = 2 * (N : ℝ) - (symDelta c N : ℝ) - (p : ℝ) := by
    rw [Nat.cast_sub hpN, Nat.cast_add, hK_cast]; ring
  have hq_cast : ((N + symK c N - q : ℕ) : ℝ) = 2 * (N : ℝ) - (symDelta c N : ℝ) - (q : ℝ) := by
    rw [Nat.cast_sub hqN, Nat.cast_add, hK_cast]; ring
  set S1 : ℝ := Real.sqrt (((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2)
  set S0 : ℝ := Real.sqrt ((((N + symK c N - p : ℕ) : ℝ) + 1) ^ 2 +
    (((N + symK c N - q : ℕ) : ℝ) + 1) ^ 2)
  have hS1_pos : 0 < S1 := Real.sqrt_pos.mpr (by positivity)
  have hS0_pos : 0 < S0 := Real.sqrt_pos.mpr (by positivity)
  have hden_eq : den N = (2 * S1 + S0) / (N : ℝ) := by
    have h1 : Real.sqrt ((1 + 1 / (N : ℝ)) ^ 2 +
        (1 - (symDelta c N : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ^ 2) = S1 / (N : ℝ) := by
      have hinside : (1 + 1 / (N : ℝ)) ^ 2 +
          (1 - (symDelta c N : ℝ) / (N : ℝ) + 1 / (N : ℝ)) ^ 2 =
          (((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2) / (N : ℝ) ^ 2 := by
        rw [hK_cast]; field_simp [hN_pos.ne']
      rw [hinside, Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le]
    have h2 : Real.sqrt ((2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (p : ℝ)) * (1 / (N : ℝ))) ^ 2 +
        (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (q : ℝ)) * (1 / (N : ℝ))) ^ 2) = S0 / (N : ℝ) := by
      have hinside : (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (p : ℝ)) * (1 / (N : ℝ))) ^ 2 +
          (2 - (symDelta c N : ℝ) / (N : ℝ) + (1 - (q : ℝ)) * (1 / (N : ℝ))) ^ 2 =
          ((((N + symK c N - p : ℕ) : ℝ) + 1) ^ 2 +
            (((N + symK c N - q : ℕ) : ℝ) + 1) ^ 2) / (N : ℝ) ^ 2 := by
        rw [hp_cast, hq_cast]; field_simp [hN_pos.ne']; ring
      rw [hinside, Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le]
    dsimp only [den]; rw [h1, h2]; ring
  have hnum_eq : num N = ((2 * S1) ^ 2 - S0 ^ 2) / (N : ℝ) := by
    have hS1_sq : S1 ^ 2 = ((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hS0_sq : S0 ^ 2 = (((N + symK c N - p : ℕ) : ℝ) + 1) ^ 2 +
        (((N + symK c N - q : ℕ) : ℝ) + 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hdsq_eq : ((symDelta c N : ℝ) / Real.sqrt (N : ℝ)) ^ 2 =
        (symDelta c N : ℝ) ^ 2 / (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt hN_pos.le]
    dsimp only [num]
    rw [hdsq_eq, mul_pow, hS1_sq, hS0_sq, hK_cast, hp_cast, hq_cast]
    field_simp [hN_pos.ne']; ring
  have h2S_ne : 2 * S1 + S0 ≠ 0 := by linarith
  have hdiff_eq : (2 * S1) ^ 2 - S0 ^ 2 = (2 * S1 - S0) * (2 * S1 + S0) := by ring
  unfold faceHarmFreq
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hN_pos.ne', hdiff_eq,
    mul_div_cancel_right₀ _ h2S_ne]
  dsimp only [S1, S0]; ring

lemma tendsto_faceHarmFreq_bot_atTop {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (p q : ℕ) :
    Tendsto (fun N : ℕ => faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) atTop atTop := by
  have hN : Tendsto (fun N : ℕ => (Real.pi / L) * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos Real.pi_pos hL) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hN
  filter_upwards [(tendsto_symK_atTop hc).eventually (eventually_ge_atTop p)] with N hKp
  unfold faceHarmFreq
  refine mul_le_mul_of_nonneg_left ?_ (div_pos Real.pi_pos hL).le
  have h1 : (N : ℝ) ≤ ((N + symK c N - p : ℕ) : ℝ) + 1 := by
    have : N ≤ N + symK c N - p + 1 := by omega
    exact_mod_cast this
  have h2 : (N : ℝ) ^ 2 ≤ (((N + symK c N - p : ℕ) : ℝ) + 1) ^ 2 +
      (((N + symK c N - q : ℕ) : ℝ) + 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg N) h1 2
    linarith [sq_nonneg (((N + symK c N - q : ℕ) : ℝ) + 1)]
  exact (Real.sqrt_sq (Nat.cast_nonneg N)).symm.trans_le (Real.sqrt_le_sqrt h2)

lemma tendsto_rescaled_sinh_kernel_interior {L c s : ℝ} (hL : 0 < L) (hc : 0 ≤ c)
    (hs0 : 0 < s) (hsL : s < L) (p q : ℕ) :
    Tendsto (fun N : ℕ =>
        8 * Real.exp (-(faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * L) *
          Real.sinh (faceHarmFreq L N (symK c N) * s) ^ 2 *
          Real.sinh (faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s)))
      atTop (𝓝 (Real.exp (symLaplaceRate L c p q * s))) := by
  have hdiff := tendsto_symmetric_angle_freq_diff hL hc p q
  have hlam0 := tendsto_faceHarmFreq_bot_atTop hL hc p q
  have hlam1 : Tendsto (fun N : ℕ => faceHarmFreq L N (symK c N)) atTop atTop := by
    have hN : Tendsto (fun N : ℕ => (Real.pi / L) * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos Real.pi_pos hL) tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun N => ?_) hN
    unfold faceHarmFreq
    refine mul_le_mul_of_nonneg_left ?_ (div_pos Real.pi_pos hL).le
    have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 + ((symK c N : ℝ) + 1) ^ 2 := by
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)), sq_nonneg ((symK c N : ℝ) + 1)]
    exact (Real.sqrt_sq (Nat.cast_nonneg N)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have ht1 : Tendsto (fun N : ℕ => Real.exp ((2 * faceHarmFreq L N (symK c N) -
      faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s))
      atTop (𝓝 (Real.exp (symLaplaceRate L c p q * s))) :=
    (Real.continuous_exp.tendsto _).comp (hdiff.mul_const s)
  have ht2 : Tendsto (fun N : ℕ =>
      2 * Real.exp (-(faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => -(faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * s))
        atTop atBot := tendsto_neg_atTop_atBot.comp (hlam0.atTop_mul_const hs0)
    have he : Tendsto (fun N : ℕ =>
        Real.exp (-(faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp h).congr fun N => by rw [Function.comp_apply, neg_mul]
    simpa using he.const_mul 2
  have ht3 : Tendsto (fun N : ℕ =>
      Real.exp (-(2 * faceHarmFreq L N (symK c N) +
        faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N : ℕ => 2 * faceHarmFreq L N (symK c N) +
        faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) atTop atTop :=
      tendsto_atTop_mono (fun N => le_add_of_nonneg_left
        (mul_nonneg zero_le_two (faceHarmFreq_pos hL _ _).le)) hlam0
    have h := tendsto_neg_atTop_atBot.comp (hsum.atTop_mul_const hs0)
    exact (Real.tendsto_exp_atBot.comp h).congr fun N => by
      simp only [Function.comp_apply, neg_mul]
  have ht4 : Tendsto (fun N : ℕ =>
      Real.exp ((2 * faceHarmFreq L N (symK c N) -
        faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s -
        2 * faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ =>
        2 * faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s)) atTop atTop :=
      (Tendsto.const_mul_atTop zero_lt_two hlam0).atTop_mul_const (by linarith)
    have hneg : Tendsto (fun N : ℕ =>
        -(2 * faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsub
    have h1 : Tendsto (fun N : ℕ => Real.exp ((2 * faceHarmFreq L N (symK c N) -
        faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s))
        atTop (𝓝 (Real.exp (symLaplaceRate L c p q * s))) :=
      (Real.continuous_exp.tendsto _).comp (hdiff.mul_const s)
    have h2 := Real.tendsto_exp_atBot.comp hneg
    have hprod : Tendsto (fun N : ℕ =>
        Real.exp ((2 * faceHarmFreq L N (symK c N) -
          faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s) *
        Real.exp (-(2 * faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s))))
        atTop (𝓝 (Real.exp (symLaplaceRate L c p q * s) * 0)) := h1.mul h2
    rw [mul_zero] at hprod
    refine hprod.congr fun N => ?_
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  have ht5 : Tendsto (fun N : ℕ =>
      2 * Real.exp (-(faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * (2 * L - s)))
      atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ =>
        -(faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (2 * L - s))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hlam0.atTop_mul_const (by linarith))
    have he : Tendsto (fun N : ℕ =>
        Real.exp (-(faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * (2 * L - s)))
        atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp h).congr fun N => by rw [Function.comp_apply, neg_mul]
    simpa using he.const_mul 2
  have ht6 : Tendsto (fun N : ℕ =>
      Real.exp (-(2 * faceHarmFreq L N (symK c N) +
        faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s -
        2 * faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N : ℕ =>
        (2 * faceHarmFreq L N (symK c N) +
          faceHarmFreq L (N + symK c N - p) (N + symK c N - q)) * s +
        2 * faceHarmFreq L (N + symK c N - p) (N + symK c N - q) * (L - s)) atTop atTop :=
      tendsto_atTop_mono (fun N => by
        have ha := faceHarmFreq_pos hL N (symK c N)
        have hb := faceHarmFreq_pos hL (N + symK c N - p) (N + symK c N - q)
        nlinarith) (hlam0.atTop_mul_const hs0)
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum)
    refine h.congr fun N => ?_; simp only [Function.comp_apply]; congr 1; ring
  have hcomb := ((((ht1.sub ht2).add ht3).sub ht4).add ht5).sub ht6
  simp only [sub_zero, add_zero] at hcomb
  exact hcomb.congr fun N => (rescaled_sinh_kernel_eq _ _ _ _).symm

/-! ### Section 4: Laplace Moment Uniqueness (Weierstrass) and 3D Parseval Closure -/

/-- **Laplace Moment Uniqueness on `[0, L]` via Mathlib Weierstrass Approximation:**
If `f : ℝ → ℝ` is continuous and `∫ s in 0..L, f s * exp((r₀ + n) * s) = 0` for every `n : ℕ`,
then `f s = 0` for every `s ∈ [0, L]`. -/
lemma eq_zero_of_intervalIntegral_mul_exp_eq_zero {L r₀ : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Continuous f)
    (h0 : ∀ n : ℕ, ∫ s in (0 : ℝ)..L, f s * Real.exp ((r₀ + (n : ℝ)) * s) = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) L, f s = 0 := by
  set g : ℝ → ℝ := fun s => f s * Real.exp (r₀ * s)
  have hg : Continuous g := hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hpoly : ∀ p : ℝ[X], ∫ s in (0 : ℝ)..L, g s * p.eval (Real.exp s) = 0 := fun p => by
    have hpt : (fun s : ℝ => g s * p.eval (Real.exp s)) = fun s =>
        ∑ n ∈ p.support, p.coeff n * (f s * Real.exp ((r₀ + (n : ℝ)) * s)) := funext fun s => by
      rw [Polynomial.eval_eq_sum]
      simp only [Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hexp : Real.exp (r₀ * s) * Real.exp s ^ n = Real.exp ((r₀ + (n : ℝ)) * s) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      dsimp only [g]
      calc f s * Real.exp (r₀ * s) * (p.coeff n * Real.exp s ^ n)
          = p.coeff n * (f s * (Real.exp (r₀ * s) * Real.exp s ^ n)) := by ring
        _ = p.coeff n * (f s * Real.exp ((r₀ + (n : ℝ)) * s)) := by rw [hexp]
    rw [hpt, df_intervalIntegral_finset_sum p.support (fun n s =>
        p.coeff n * (f s * Real.exp ((r₀ + (n : ℝ)) * s))) fun n _ =>
      (continuous_const.mul (hf.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, h0 n, mul_zero]
  have hg2_zero : ∫ s in (0 : ℝ)..L, g s ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..L, g s ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
    have hle_zero : ∫ s in (0 : ℝ)..L, g s ^ 2 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set I_abs : ℝ := ∫ s in (0 : ℝ)..L, |g s|
      have hI_nn : 0 ≤ I_abs := intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _
      set ε : ℝ := (∫ s in (0 : ℝ)..L, g s ^ 2) / (2 * (I_abs + 1))
      have hε : 0 < ε := div_pos hpos (by linarith)
      set h : ℝ → ℝ := fun u => g (Real.log u)
      have hh_c : ContinuousOn h (Set.Icc (1 : ℝ) (Real.exp L)) :=
        hg.comp_continuousOn (Real.continuousOn_log.mono fun u hu =>
          ne_of_gt (by linarith [hu.1]))
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 1 (Real.exp L) h hh_c ε hε
      have hp_eval_c : Continuous (fun s : ℝ => p.eval (Real.exp s)) :=
        p.continuous.comp Real.continuous_exp
      have hdiff_eq : ∫ s in (0 : ℝ)..L, g s ^ 2 =
          ∫ s in (0 : ℝ)..L, g s * (g s - p.eval (Real.exp s)) := by
        have hsub : (fun s : ℝ => g s * (g s - p.eval (Real.exp s))) =
            fun s => g s ^ 2 - g s * p.eval (Real.exp s) := funext fun s => by ring
        have hi1 : IntervalIntegrable (fun s => g s ^ 2) volume 0 L :=
          (hg.pow 2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun s => g s * p.eval (Real.exp s)) volume 0 L :=
          (hg.mul hp_eval_c).intervalIntegrable _ _
        rw [hsub, intervalIntegral.integral_sub hi1 hi2, hpoly p, sub_zero]
      have hbound : ∫ s in (0 : ℝ)..L, g s ^ 2 ≤ ε * I_abs := by
        rw [hdiff_eq]
        have hi_lhs : IntervalIntegrable (fun s => g s * (g s - p.eval (Real.exp s)))
            volume 0 L := (hg.mul (hg.sub hp_eval_c)).intervalIntegrable 0 L
        have hi_rhs : IntervalIntegrable (fun s => ε * |g s|) volume 0 L :=
          (continuous_const.mul hg.abs).intervalIntegrable 0 L
        refine (intervalIntegral.integral_mono_on hL.le hi_lhs hi_rhs fun s hs => ?_).trans_eq ?_
        · have hu_mem : Real.exp s ∈ Set.Icc (1 : ℝ) (Real.exp L) :=
            ⟨Real.one_le_exp hs.1, Real.exp_le_exp.mpr hs.2⟩
          have hp_s := hp (Real.exp s) hu_mem
          have hh_s : h (Real.exp s) = g s := by dsimp only [h]; rw [Real.log_exp]
          rw [hh_s, abs_sub_comm] at hp_s
          calc g s * (g s - p.eval (Real.exp s))
              ≤ |g s * (g s - p.eval (Real.exp s))| := le_abs_self _
            _ = |g s| * |g s - p.eval (Real.exp s)| := abs_mul _ _
            _ ≤ |g s| * ε := mul_le_mul_of_nonneg_left hp_s.le (abs_nonneg _)
            _ = ε * |g s| := mul_comm _ _
        · exact intervalIntegral.integral_const_mul ε (fun s => |g s|)
      have hlt : ε * I_abs < ∫ s in (0 : ℝ)..L, g s ^ 2 := by
        dsimp only [ε]
        have h1 : I_abs < 2 * (I_abs + 1) := by linarith
        have h2 : (∫ s in (0 : ℝ)..L, g s ^ 2) * I_abs <
            (∫ s in (0 : ℝ)..L, g s ^ 2) * (2 * (I_abs + 1)) :=
          mul_lt_mul_of_pos_left h1 hpos
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (I_abs + 1))]
        exact h2
      linarith
    linarith
  intro s hs
  have hgs : g s = 0 := by
    by_contra hne
    have hpos : 0 < g s ^ 2 := sq_pos_of_ne_zero hne
    have hcont2 : Continuous (fun t => g t ^ 2) := hg.pow 2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont2.continuousAt (g s ^ 2 / 2)
      (by linarith)
    set a : ℝ := max 0 (s - δ / 2)
    set b : ℝ := min L (s + δ / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbL : b ≤ L := min_le_left _ _
    have hab : a < b := by
      dsimp only [a, b]
      refine lt_min (max_lt hL (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith))
    have hsub_pos : ∀ t ∈ Set.Icc a b, g s ^ 2 / 2 ≤ g t ^ 2 := fun t ht => by
      have hdist : dist t s < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : s - δ / 2 ≤ a := le_max_right _ _
        have h2 : b ≤ s + δ / 2 := min_le_right _ _
        constructor <;> linarith [ht.1, ht.2]
      have h := hδ hdist
      rw [Real.dist_eq, abs_lt] at h; linarith
    have hint_ge : (b - a) * (g s ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..L, g t ^ 2 := by
      have h1 : ∫ t in a..b, g t ^ 2 ≤ ∫ t in (0 : ℝ)..L, g t ^ 2 := by
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont2.intervalIntegrable (μ := volume) 0 a)
          (hcont2.intervalIntegrable (μ := volume) a b)
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont2.intervalIntegrable (μ := volume) 0 b)
          (hcont2.intervalIntegrable (μ := volume) b L)
        have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..a, g t ^ 2 :=
          intervalIntegral.integral_nonneg ha0 fun _ _ => sq_nonneg _
        have hnn2 : 0 ≤ ∫ t in b..L, g t ^ 2 :=
          intervalIntegral.integral_nonneg hbL fun _ _ => sq_nonneg _
        linarith
      have h2 : (b - a) * (g s ^ 2 / 2) ≤ ∫ t in a..b, g t ^ 2 := by
        have hm := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (hcont2.intervalIntegrable (μ := volume) a b) hsub_pos
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm; exact hm
      exact h2.trans h1
    have hstrict : 0 < (b - a) * (g s ^ 2 / 2) := mul_pos (by linarith) (by linarith)
    linarith
  have hexp_ne : Real.exp (r₀ * s) ≠ 0 := (Real.exp_pos _).ne'
  exact (mul_eq_zero.mp hgs).resolve_right hexp_ne

/-- **Core Disjoint-Face Resonance Extraction Lemma:**
If `W : R3 → ℝ` is continuous and for every `n₁ n₂ m₁ m₂ : ℕ`,
`∫_{Q_L} W(x) * topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x dx = 0`,
then for every `p q : ℕ` and every `c ≥ 0`:
`∫_{Q_L} W(x) exp(symLaplaceRate L c p q (x 0 + L/2)) dirSine1D L p (x 1) dirSine1D L q (x 2) = 0`.
-/
lemma disjointFace_laplace_mode_eq_zero {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W)
    (hzero : ∀ (n₁ n₂ m₁ m₂ : ℕ),
      ∫ x in boxSetND b3 L,
        W x * topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x = 0)
    (p q : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in boxSetND b3 L,
      W x * Real.exp (symLaplaceRate L c p q * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2) = 0 := by
  set r : ℝ := symLaplaceRate L c p q
  set G : R3 → ℝ := fun x => W x * Real.exp (r * (x 0 + L / 2))
  have hG_c : Continuous G := hW.mul (Real.continuous_exp.comp
    (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
      continuous_const)))
  set lam1 : ℕ → ℝ := fun N => faceHarmFreq L N (symK c N)
  set lam0 : ℕ → ℝ := fun N => faceHarmFreq L (N + symK c N - p) (N + symK c N - q)
  set K0 : ℕ → R3 → ℝ := fun N x =>
    8 * Real.exp (-(lam0 N) * L) * Real.sinh (lam1 N * (x 0 + L / 2)) ^ 2 *
      Real.sinh (lam0 N * (L / 2 - x 0))
  set S12 : ℕ → R3 → ℝ := fun N x =>
    (dirSine1D L N (x 1) * dirSine1D L (symK c N) (x 1) * dirSine1D L (N + symK c N - p) (x 1)) *
    (dirSine1D L (symK c N) (x 2) * dirSine1D L N (x 2) * dirSine1D L (N + symK c N - q) (x 2))
  -- Step 1: For every `N`, `∫_{Q_L} W x * K0 N x * S12 N x = 0`:
  have hI_zero : ∀ N : ℕ, ∫ x in boxSetND b3 L, W x * K0 N x * S12 N x = 0 := fun N => by
    have hpt : (fun x : R3 => W x * K0 N x * S12 N x) = fun x =>
        (8 * Real.exp (-(lam0 N) * L)) *
          (W x * topFaceHarm L N (symK c N) x * topFaceHarm L (symK c N) N x *
            botFaceHarm L (N + symK c N - p) (N + symK c N - q) x) := funext fun x => by
      dsimp only [K0, S12, lam1, lam0]
      unfold topFaceHarm botFaceHarm
      have hsym : faceHarmFreq L (symK c N) N = faceHarmFreq L N (symK c N) := by
        unfold faceHarmFreq; congr 1; congr 1; ring
      rw [hsym]; ring
    rw [hpt, integral_const_mul, hzero N (symK c N) (N + symK c N - p) (N + symK c N - q),
      mul_zero]
  -- Step 2: Residual `(K0 N x - exp(r (x 0 + L/2)))` integral tends to `0` by DCT:
  have hres_lim : Tendsto (fun N : ℕ =>
      ∫ x in boxSetND b3 L, W x * (K0 N x - Real.exp (r * (x 0 + L / 2))) * S12 N x)
      atTop (𝓝 0) := by
    have hK_c : IsCompact (closedBox3 L) := isCompact_closedBox3 L
    obtain ⟨M_W, hMW⟩ := hK_c.exists_bound_of_continuousOn hW.continuousOn
    have hMW_nn : 0 ≤ M_W := by
      have h0 : (0 : R3) ∈ closedBox3 L :=
        df_mem_closedBox3_of_coord fun _ => by simp; constructor <;> linarith
      exact (norm_nonneg (W 0)).trans (hMW 0 h0)
    have hdiff := tendsto_symmetric_angle_freq_diff hL hc p q
    have hr_nn : 0 ≤ r := by dsimp only [r]; unfold symLaplaceRate; positivity
    set R_ub : ℝ := r + 1
    have hR_nn : 0 ≤ R_ub := by dsimp only [R_ub]; linarith
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.mp (hdiff.eventually (Iio_mem_nhds (by linarith : r < R_ub)))
    set C_dom : ℝ := M_W * (3 * Real.exp (R_ub * L) + 6) * (2 / L) ^ 3
    have hdom_int : Integrable (fun _ : R3 => C_dom) (volume.restrict (boxSetND b3 L)) :=
      integrableOn_const (by rw [volume_boxSetND b3 hL]; exact ENNReal.ofReal_ne_top)
    have hshift : Tendsto (fun k : ℕ =>
        ∫ x in boxSetND b3 L,
          W x * (K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))) * S12 (k + N₀) x)
        atTop (𝓝 0) := by
      have h0_int : (∫ _x in boxSetND b3 L, (0 : ℝ)) = 0 := integral_zero _ _
      rw [← h0_int]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C_dom)
        (fun k => ?_) hdom_int (fun k => ?_) ?_
      · have hc_k : Continuous (fun x : R3 =>
            W x * (K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))) * S12 (k + N₀) x) := by
          have hK0_c : Continuous (K0 (k + N₀)) :=
            ((continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
                continuous_const))).pow 2)).mul
              (Real.continuous_sinh.comp (continuous_const.mul
                (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
          have hS12_c : Continuous (S12 (k + N₀)) :=
            ((((dirSine1D_contDiff L _).continuous.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
              ((dirSine1D_contDiff L _).continuous.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
              ((dirSine1D_contDiff L _).continuous.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
            ((((dirSine1D_contDiff L _).continuous.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul
              ((dirSine1D_contDiff L _).continuous.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mul
              ((dirSine1D_contDiff L _).continuous.comp
                (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
          exact (hW.mul (hK0_c.sub (Real.continuous_exp.comp (continuous_const.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const))))).mul
            hS12_c
        exact hc_k.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
        have hcl := boxSetND_subset_closedBox3 L hx
        have h0 : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := df_mem_closedBox3_coord hcl 0
        have hWb : |W x| ≤ M_W := by simpa [Real.norm_eq_abs] using hMW x hcl
        have hK0_b : |K0 (k + N₀) x| ≤ 2 * Real.exp (R_ub * L) + 6 := by
          have hsub_eq : L - (x 0 + L / 2) = L / 2 - x 0 := by ring
          have := abs_rescaled_sinh_kernel_le (L := L) (s := x 0 + L / 2)
            (faceHarmFreq_pos hL _ _).le (faceHarmFreq_pos hL _ _).le
            (by linarith [h0.1]) (by linarith [h0.2]) hR_nn (hN₀ (k + N₀) (by omega)).le
          rwa [hsub_eq] at this
        have hexp_b : |Real.exp (r * (x 0 + L / 2))| ≤ Real.exp (R_ub * L) := by
          rw [abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          calc r * (x 0 + L / 2) ≤ R_ub * (x 0 + L / 2) :=
                mul_le_mul_of_nonneg_right (by dsimp only [R_ub]; linarith) (by linarith [h0.1])
            _ ≤ R_ub * L := mul_le_mul_of_nonneg_left (by linarith [h0.2]) hR_nn
        have hdiff_b : |K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))| ≤
            3 * Real.exp (R_ub * L) + 6 :=
          (abs_sub _ _).trans (by linarith)
        have hS12_b : |S12 (k + N₀) x| ≤ (2 / L) ^ 3 := by
          dsimp only [S12]
          have hs := df_abs_dirSine1D_le (L := L)
          have hsq : Real.sqrt (2 / L) ^ 6 = (2 / L) ^ 3 := by
            have h2 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
            calc Real.sqrt (2 / L) ^ 6 = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
              _ = (2 / L) ^ 3 := by rw [h2]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have h1 : |dirSine1D L (k + N₀) (x 1)| * |dirSine1D L (symK c (k + N₀)) (x 1)| *
              |dirSine1D L (k + N₀ + symK c (k + N₀) - p) (x 1)| ≤ Real.sqrt (2 / L) ^ 3 := by
            calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
                  mul_le_mul (mul_le_mul (hs _ _) (hs _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
                    (hs _ _) (abs_nonneg _) (by positivity)
              _ = Real.sqrt (2 / L) ^ 3 := by ring
          have h2 : |dirSine1D L (symK c (k + N₀)) (x 2)| * |dirSine1D L (k + N₀) (x 2)| *
              |dirSine1D L (k + N₀ + symK c (k + N₀) - q) (x 2)| ≤ Real.sqrt (2 / L) ^ 3 := by
            calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
                  mul_le_mul (mul_le_mul (hs _ _) (hs _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
                    (hs _ _) (abs_nonneg _) (by positivity)
              _ = Real.sqrt (2 / L) ^ 3 := by ring
          calc _ ≤ Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = Real.sqrt (2 / L) ^ 6 := by ring
            _ = (2 / L) ^ 3 := hsq
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        dsimp only [C_dom]
        exact mul_le_mul (mul_le_mul hWb hdiff_b (abs_nonneg _) hMW_nn) hS12_b (abs_nonneg _)
          (by positivity)
      · -- Pointwise a.e. convergence to 0 on `boxSetND b3 L` (away from `x 0 = L/2`):
        have htop_zero : volume {x : R3 | x 0 = L / 2} = 0 := by
          have hsub : {x : R3 | x 0 = L / 2} =
              (fun v : R3 => v + (L / 2) • b3 0) '' (Submodule.span ℝ {b3 0})ᗮ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
              Submodule.mem_orthogonal_singleton_iff_inner_right]
            constructor
            · intro hx
              refine ⟨x - (L / 2) • b3 0, ?_, by abel⟩
              rw [real_inner_comm, inner_sub_left, inner_smul_left, conj_trivial,
                real_inner_self_eq_norm_sq, b3.orthonormal.1 0, one_pow, mul_one, real_inner_comm]
              have : ⟪b3 0, x⟫_ℝ = x 0 := sl_inner_b3 0 x
              linarith
            · rintro ⟨v, hv, rfl⟩
              have h0v : v 0 = 0 := by rw [← sl_inner_b3 0 v]; exact hv
              simp [h0v, b3, EuclideanSpace.basisFun_apply]
          rw [hsub, Set.image_add_right, measure_preimage_add_right]
          exact Measure.addHaar_submodule volume _ (by
            intro htop
            have hm : b3 0 ∈ (Submodule.span ℝ {b3 0})ᗮ := htop.symm ▸ Submodule.mem_top
            have h0 : ⟪b3 0, b3 0⟫_ℝ = 0 :=
              (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm)
            have h1 : ⟪b3 0, b3 0⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, b3.orthonormal.1 0, one_pow]
            linarith)
        have hae_ne : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L)), x 0 ≠ L / 2 := by
          rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
          have hcompl : ∀ᵐ x ∂volume, x ∉ {y : R3 | y 0 = L / 2} := by
            rw [ae_iff]; simpa using htop_zero
          filter_upwards [hcompl] with x hx _
          exact hx
        filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L), hae_ne] with x hx hne
        have h0_mem : -L / 2 < x 0 ∧ x 0 ≤ L / 2 := by
          have := hx 0; rwa [Set.mem_Ioc, sl_inner_b3] at this
        have hs0 : 0 < x 0 + L / 2 := by linarith [h0_mem.1]
        have hsL : x 0 + L / 2 < L := by
          have : x 0 < L / 2 := lt_of_le_of_ne h0_mem.2 hne
          linarith
        have hk_lim : Tendsto (fun k : ℕ => K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2)))
            atTop (𝓝 0) := by
          have hsub_eq : L - (x 0 + L / 2) = L / 2 - x 0 := by ring
          have h1 := (tendsto_rescaled_sinh_kernel_interior hL hc hs0 hsL p q).comp
            (tendsto_add_atTop_nat N₀)
          have h2 : Tendsto (fun k : ℕ => K0 (k + N₀) x) atTop
              (𝓝 (Real.exp (r * (x 0 + L / 2)))) :=
            h1.congr fun k => by dsimp only [K0, lam1, lam0, Function.comp_apply]; rw [hsub_eq]
          have h3 := h2.sub (tendsto_const_nhds (x := Real.exp (r * (x 0 + L / 2))))
          rwa [sub_self] at h3
        have hbd : ∀ k : ℕ, ‖W x * (K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))) *
            S12 (k + N₀) x‖ ≤ (|W x| * (2 / L) ^ 3) *
            |K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))| := fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hS12_b : |S12 (k + N₀) x| ≤ (2 / L) ^ 3 := by
            dsimp only [S12]
            have hs := df_abs_dirSine1D_le (L := L)
            have hsq : Real.sqrt (2 / L) ^ 6 = (2 / L) ^ 3 := by
              have h2 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
              calc Real.sqrt (2 / L) ^ 6 = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
                _ = (2 / L) ^ 3 := by rw [h2]
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
            have h1 : |dirSine1D L (k + N₀) (x 1)| * |dirSine1D L (symK c (k + N₀)) (x 1)| *
                |dirSine1D L (k + N₀ + symK c (k + N₀) - p) (x 1)| ≤ Real.sqrt (2 / L) ^ 3 := by
              calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
                    mul_le_mul (mul_le_mul (hs _ _) (hs _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
                      (hs _ _) (abs_nonneg _) (by positivity)
                _ = Real.sqrt (2 / L) ^ 3 := by ring
            have h2 : |dirSine1D L (symK c (k + N₀)) (x 2)| * |dirSine1D L (k + N₀) (x 2)| *
                |dirSine1D L (k + N₀ + symK c (k + N₀) - q) (x 2)| ≤ Real.sqrt (2 / L) ^ 3 := by
              calc _ ≤ Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
                    mul_le_mul (mul_le_mul (hs _ _) (hs _ _) (abs_nonneg _) (Real.sqrt_nonneg _))
                      (hs _ _) (abs_nonneg _) (by positivity)
                _ = Real.sqrt (2 / L) ^ 3 := by ring
            calc _ ≤ Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = Real.sqrt (2 / L) ^ 6 := by ring
              _ = (2 / L) ^ 3 := hsq
          calc |W x| * |K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))| * |S12 (k + N₀) x|
              ≤ |W x| * |K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))| * (2 / L) ^ 3 :=
                mul_le_mul_of_nonneg_left hS12_b (by positivity)
            _ = (|W x| * (2 / L) ^ 3) * |K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))| := by
                ring
        have hrhs : Tendsto (fun k : ℕ =>
            (|W x| * (2 / L) ^ 3) * |K0 (k + N₀) x - Real.exp (r * (x 0 + L / 2))|)
            atTop (𝓝 0) := by simpa using hk_lim.abs.const_mul (|W x| * (2 / L) ^ 3)
        exact squeeze_zero_norm hbd hrhs
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift
  -- Step 3: Main fixed-weight integral `∫_{Q_L} G x * S12 N x` tends to `(1/(2L))² * target`:
  have hmain_lim : Tendsto (fun N : ℕ => ∫ x in boxSetND b3 L, G x * S12 N x) atTop
      (𝓝 ((1 / (2 * L)) ^ 2 * ∫ x in boxSetND b3 L,
        G x * dirSine1D L p (x 1) * dirSine1D L q (x 2))) := by
    have hK_top := tendsto_symK_atTop hc
    have h2N_p : Tendsto (fun N : ℕ => 2 * N - p) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨M + p, fun N hN => by omega⟩
    have h2K_p : Tendsto (fun N : ℕ => 2 * symK c N - p) atTop atTop :=
      (tendsto_atTop_atTop (f := fun n : ℕ => 2 * n - p)).mpr
        (fun M => ⟨M + p, fun n hn => by omega⟩) |>.comp hK_top
    have h4_p : Tendsto (fun N : ℕ => 2 * N + 2 * symK c N + 2 - p) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨M + p, fun N hN => by omega⟩
    have h2N_q : Tendsto (fun N : ℕ => 2 * N - q) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨M + q, fun N hN => by omega⟩
    have h2K_q : Tendsto (fun N : ℕ => 2 * symK c N - q) atTop atTop :=
      (tendsto_atTop_atTop (f := fun n : ℕ => 2 * n - q)).mpr
        (fun M => ⟨M + q, fun n hn => by omega⟩) |>.comp hK_top
    have h4_q : Tendsto (fun N : ℕ => 2 * N + 2 * symK c N + 2 - q) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨M + q, fun N hN => by omega⟩
    -- Define the 4 sequences in x1 and 4 sequences in x2 (signed):
    set I_mode : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℝ := fun a1 a2 N =>
      ∫ x in boxSetND b3 L, G x * dirSine1D L (a1 N) (x 1) * dirSine1D L (a2 N) (x 2)
    have h1 : ∀ a2, Tendsto (I_mode (fun N => 2 * N - p) a2) atTop (𝓝 0) := fun a2 =>
      boxIntegral_mul_dirSine1D_coord1_tendsto_zero hL hG_c h2N_p
    have h2 : ∀ a2, Tendsto (I_mode (fun N => 2 * symK c N - p) a2) atTop (𝓝 0) := fun a2 =>
      boxIntegral_mul_dirSine1D_coord1_tendsto_zero hL hG_c h2K_p
    have h3 : ∀ a2, Tendsto (I_mode (fun N => 2 * N + 2 * symK c N + 2 - p) a2) atTop (𝓝 0) :=
      fun a2 => boxIntegral_mul_dirSine1D_coord1_tendsto_zero hL hG_c h4_p
    have h4 : Tendsto (I_mode (fun _ => p) (fun N => 2 * symK c N - q)) atTop (𝓝 0) :=
      boxIntegral_mul_dirSine1D_coord2_tendsto_zero hL hG_c h2K_q
    have h5 : Tendsto (I_mode (fun _ => p) (fun N => 2 * N - q)) atTop (𝓝 0) :=
      boxIntegral_mul_dirSine1D_coord2_tendsto_zero hL hG_c h2N_q
    have h6 : Tendsto (I_mode (fun _ => p) (fun N => 2 * N + 2 * symK c N + 2 - q)) atTop (𝓝 0) :=
      boxIntegral_mul_dirSine1D_coord2_tendsto_zero hL hG_c h4_q
    set A1 : Fin 4 → ℕ → ℕ := ![fun _ => p, fun N => 2 * N - p, fun N => 2 * symK c N - p,
      fun N => 2 * N + 2 * symK c N + 2 - p]
    set A2 : Fin 4 → ℕ → ℕ := ![fun _ => q, fun N => 2 * symK c N - q, fun N => 2 * N - q,
      fun N => 2 * N + 2 * symK c N + 2 - q]
    set sgn : Fin 4 → ℝ := ![1, 1, 1, -1]
    have hterm_lim : ∀ (i j : Fin 4), Tendsto (fun N => sgn i * sgn j * I_mode (A1 i) (A2 j) N)
        atTop (𝓝 (if i = 0 ∧ j = 0 then I_mode (fun _ => p) (fun _ => q) 0 else 0)) := by
      intro i j
      fin_cases i <;> fin_cases j
      · simp [sgn, A1, A2, I_mode]
      · simpa [sgn, A1, A2] using h4
      · simpa [sgn, A1, A2] using h5
      · simpa [sgn, A1, A2] using h6.neg
      · simpa [sgn, A1, A2] using h1 _
      · simpa [sgn, A1, A2] using h1 _
      · simpa [sgn, A1, A2] using h1 _
      · simpa [sgn, A1, A2] using (h1 _).neg
      · simpa [sgn, A1, A2] using h2 _
      · simpa [sgn, A1, A2] using h2 _
      · simpa [sgn, A1, A2] using h2 _
      · simpa [sgn, A1, A2] using (h2 _).neg
      · simpa [sgn, A1, A2] using (h3 _).neg
      · simpa [sgn, A1, A2] using (h3 _).neg
      · simpa [sgn, A1, A2] using (h3 _).neg
      · simpa [sgn, A1, A2] using h3 _
    have hsum_lim : Tendsto (fun N : ℕ =>
        (1 / (2 * L)) ^ 2 * ∑ i : Fin 4, ∑ j : Fin 4, sgn i * sgn j * I_mode (A1 i) (A2 j) N)
        atTop (𝓝 ((1 / (2 * L)) ^ 2 * I_mode (fun _ => p) (fun _ => q) 0)) := by
      have h16 := df_tendsto_finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
        df_tendsto_finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) => hterm_lim i j
      have hval : (∑ i : Fin 4, ∑ j : Fin 4,
          if i = 0 ∧ j = 0 then I_mode (fun _ => p) (fun _ => q) 0 else 0) =
          I_mode (fun _ => p) (fun _ => q) 0 := by
        simp [Fin.sum_univ_four]
      rw [hval] at h16
      exact h16.const_mul ((1 / (2 * L)) ^ 2)
    refine hsum_lim.congr' ?_
    filter_upwards [hK_top.eventually (eventually_ge_atTop (max p q)),
      eventually_ge_atTop (max p q)] with N hK hN
    have hpN : p ≤ N := (le_max_left p q).trans hN
    have hqN : q ≤ N := (le_max_right p q).trans hN
    have hpK : p ≤ symK c N := (le_max_left p q).trans hK
    have hqK : q ≤ symK c N := (le_max_right p q).trans hK
    have hpt : (fun x : R3 => G x * S12 N x) = fun x =>
        (1 / (2 * L)) ^ 2 * ∑ i : Fin 4, ∑ j : Fin 4,
          (sgn i * sgn j) * (G x * dirSine1D L (A1 i N) (x 1) * dirSine1D L (A2 j N) (x 2)) := by
      ext x
      dsimp only [S12]
      rw [dirSine1D_mul_three hL hpN hpK (x 1)]
      have hcomm : symK c N + N - q = N + symK c N - q := by omega
      rw [← hcomm, dirSine1D_mul_three hL hqK hqN (x 2)]
      simp only [Fin.sum_univ_four, sgn, A1, A2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hcomm2 : 2 * symK c N + 2 * N + 2 - q = 2 * N + 2 * symK c N + 2 - q := by omega
      rw [hcomm2]; ring
    rw [hpt, integral_const_mul]
    congr 1
    have hint_ij : ∀ (i j : Fin 4), IntegrableOn (fun x : R3 =>
        (sgn i * sgn j) * (G x * dirSine1D L (A1 i N) (x 1) * dirSine1D L (A2 j N) (x 2)))
        (boxSetND b3 L) volume := fun i j =>
      integrableOn_boxSetND_of_continuousR b3 L (continuous_const.mul
        ((hG_c.mul ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          ((dirSine1D_contDiff L _).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
    rw [sl_integral_finset_sum Finset.univ fun i _ =>
      df_integrable_finset_sum Finset.univ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sl_integral_finset_sum Finset.univ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  -- Step 4: Combine `hI_zero = hres_lim + hmain_lim`:
  have hcomb : ∀ N : ℕ, ∫ x in boxSetND b3 L, G x * S12 N x =
      -(∫ x in boxSetND b3 L, W x * (K0 N x - Real.exp (r * (x 0 + L / 2))) * S12 N x) :=
    fun N => by
    have hpt : (fun x : R3 => W x * (K0 N x - Real.exp (r * (x 0 + L / 2))) * S12 N x) =
        fun x => W x * K0 N x * S12 N x - G x * S12 N x := funext fun x => by
      dsimp only [G]; ring
    have hS12_c : Continuous (S12 N) :=
      ((((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
    have hK0_c : Continuous (K0 N) :=
      ((continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add
          continuous_const))).pow 2)).mul
        (Real.continuous_sinh.comp (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))
    have hi1 : IntegrableOn (fun x : R3 => W x * K0 N x * S12 N x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L ((hW.mul hK0_c).mul hS12_c)
    have hi2 : IntegrableOn (fun x : R3 => G x * S12 N x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hG_c.mul hS12_c)
    rw [hpt, integral_sub hi1 hi2, hI_zero N, zero_sub, neg_neg]
  have hlim0 : Tendsto (fun N : ℕ => ∫ x in boxSetND b3 L, G x * S12 N x) atTop (𝓝 0) := by
    simp_rw [hcomb]; simpa using hres_lim.neg
  have heq0 : (1 / (2 * L)) ^ 2 * ∫ x in boxSetND b3 L,
      G x * dirSine1D L p (x 1) * dirSine1D L q (x 2) = 0 :=
    tendsto_nhds_unique hmain_lim hlim0
  have hfac_ne : (1 / (2 * L)) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp heq0).resolve_left hfac_ne

/-- **Complete Vanishing from Disjoint-Face Harmonic Interactions:**
If `W : R3 → ℝ` is continuous and orthogonal to
`topFaceHarm L n₁ n₂ * topFaceHarm L n₂ n₁ * botFaceHarm L m₁ m₂`
for all `n₁, n₂, m₁, m₂ : ℕ`, then `W x = 0` for EVERY `x ∈ closedBox3 L`! -/
lemma eq_zero_of_disjointFace_harmonic_orth {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W)
    (hzero : ∀ (n₁ n₂ m₁ m₂ : ℕ),
      ∫ x in boxSetND b3 L,
        W x * topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  -- Step 1: For every `(p, q)` and every `s ∈ [0, L]`, the 2D tangential sine slice vanishes!
  have hslice_zero : ∀ (p q : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) L,
      ∫ y in boxCube 2 L,
        W (boxPoint b3 0 (s - L / 2) y) * dirSine1D L p (y 0) * dirSine1D L q (y 1) = 0 := by
    intro p q
    set f : ℝ → ℝ := fun s =>
      ∫ y in boxCube 2 L,
        W (boxPoint b3 0 (s - L / 2) y) * dirSine1D L p (y 0) * dirSine1D L q (y 1)
    have hf_c : Continuous f := by
      refine continuous_iff_continuousAt.mpr fun s₀ => ?_
      have hPhi_c : Continuous (fun p' : ℝ × (Fin 2 → ℝ) =>
          W (boxPoint b3 0 (p'.1 - L / 2) p'.2) * dirSine1D L p (p'.2 0) *
            dirSine1D L q (p'.2 1)) := by
        have hbp : Continuous (fun p' : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 (p'.1 - L / 2) p'.2) := by
          have hfun : (fun p' : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 (p'.1 - L / 2) p'.2) =
              fun p' => boxPoint b3 0 0 p'.2 + (p'.1 - L / 2) • b3 0 :=
            funext fun p' => boxPoint_eq_add_smul b3 0 (p'.1 - L / 2) p'.2
          rw [hfun]
          exact ((continuous_boxPoint b3 0 0).comp continuous_snd).add
            ((continuous_fst.sub continuous_const).smul continuous_const)
        exact ((hW.comp hbp).mul ((dirSine1D_contDiff L p).continuous.comp
          ((continuous_apply 0).comp continuous_snd))).mul
          ((dirSine1D_contDiff L q).continuous.comp ((continuous_apply 1).comp continuous_snd))
      have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hKprod : IsCompact (Metric.closedBall s₀ 1 ×ˢ
          (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2))) :=
        (isCompact_closedBall s₀ 1).prod hK2
      obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hPhi_c.continuousOn
      have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
        unfold boxCube; rw [volume_pi_pi]
        have hL2 : L / 2 - -L / 2 = L := by ring
        simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => B)
        (Eventually.of_forall fun s =>
          (hPhi_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (by
          filter_upwards [Metric.closedBall_mem_nhds s₀ zero_lt_one] with s hs
          filter_upwards [ae_restrict_mem (measurableSet_boxCube 2 L)] with y hy
          exact hB (s, y) ⟨hs, fun i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩⟩)
        (integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top))
        (Eventually.of_forall fun y =>
          (hPhi_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
    set r₀ : ℝ := (Real.pi / L) * (((p : ℝ) + (q : ℝ) + 2) / Real.sqrt 2)
    refine eq_zero_of_intervalIntegral_mul_exp_eq_zero hL hf_c (r₀ := r₀) fun n => ?_
    set c_n : ℝ := Real.sqrt (2 * Real.sqrt 2 * L * (n : ℝ) / Real.pi)
    have hcn_nn : 0 ≤ c_n := Real.sqrt_nonneg _
    have hrate : symLaplaceRate L c_n p q = r₀ + (n : ℝ) := by
      unfold symLaplaceRate; dsimp only [r₀, c_n]
      rw [Real.sq_sqrt (by positivity)]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hL.ne', Real.pi_pos.ne', hsq2]; ring
    have hlap := disjointFace_laplace_mode_eq_zero hL hW hzero p q hcn_nn
    rw [hrate] at hlap
    have hfc : Continuous (fun x : R3 =>
        W x * Real.exp ((r₀ + (n : ℝ)) * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2)) :=
      ((hW.mul (Real.continuous_exp.comp (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).add continuous_const)))).mul
        ((dirSine1D_contDiff L p).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L q).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    rw [df_integral_boxSetND_eq_iterated_real hL 0 hfc] at hlap
    -- Swap `∫_{y ∈ boxCube 2 L} ∫_{u ∈ -L/2..L/2}` into `∫_{s ∈ 0..L} f(s) * exp((r₀+n) s)`:
    have hswap : ∫ s in (0 : ℝ)..L, f s * Real.exp ((r₀ + (n : ℝ)) * s) =
        ∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2),
          W (boxPoint b3 0 u y) * Real.exp ((r₀ + (n : ℝ)) * ((boxPoint b3 0 u y) 0 + L / 2)) *
            dirSine1D L p ((boxPoint b3 0 u y) 1) * dirSine1D L q ((boxPoint b3 0 u y) 2) := by
      have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
        fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
      have hPsi_c : Continuous (fun p' : ℝ × (Fin 2 → ℝ) =>
          W (boxPoint b3 0 (p'.1 - L / 2) p'.2) * dirSine1D L p (p'.2 0) *
            dirSine1D L q (p'.2 1) * Real.exp ((r₀ + (n : ℝ)) * p'.1)) := by
        have hbp : Continuous (fun p' : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 (p'.1 - L / 2) p'.2) := by
          have hfun : (fun p' : ℝ × (Fin 2 → ℝ) => boxPoint b3 0 (p'.1 - L / 2) p'.2) =
              fun p' => boxPoint b3 0 0 p'.2 + (p'.1 - L / 2) • b3 0 :=
            funext fun p' => boxPoint_eq_add_smul b3 0 (p'.1 - L / 2) p'.2
          rw [hfun]
          exact ((continuous_boxPoint b3 0 0).comp continuous_snd).add
            ((continuous_fst.sub continuous_const).smul continuous_const)
        exact (((hW.comp hbp).mul ((dirSine1D_contDiff L p).continuous.comp
          ((continuous_apply 0).comp continuous_snd))).mul
          ((dirSine1D_contDiff L q).continuous.comp ((continuous_apply 1).comp continuous_snd))).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
      have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (y : Fin 2 → ℝ) =>
          W (boxPoint b3 0 (s - L / 2) y) * dirSine1D L p (y 0) *
            dirSine1D L q (y 1) * Real.exp ((r₀ + (n : ℝ)) * s))
          ((volume.restrict (Set.Ioc 0 L)).prod (volume.restrict (boxCube 2 L))) := by
        rw [Measure.prod_restrict]
        have hKprod : IsCompact (Set.Icc (0 : ℝ) L ×ˢ
            (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2))) :=
          isCompact_Icc.prod hK2
        exact (hPsi_c.continuousOn.integrableOn_compact hKprod).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self hsub2)
      have hfub := MeasureTheory.integral_integral_swap hprod_int
      have hlhs_eq : ∫ s in (0 : ℝ)..L, f s * Real.exp ((r₀ + (n : ℝ)) * s) =
          ∫ s in Set.Ioc (0 : ℝ) L, ∫ y in boxCube 2 L,
            W (boxPoint b3 0 (s - L / 2) y) * dirSine1D L p (y 0) *
              dirSine1D L q (y 1) * Real.exp ((r₀ + (n : ℝ)) * s) := by
        rw [intervalIntegral.integral_of_le hL.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        dsimp only [f]; rw [← integral_mul_const]
      rw [hlhs_eq, hfub]
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      rw [← intervalIntegral.integral_of_le hL.le]
      have hsub := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := L) (d := L / 2)
        (f := fun u : ℝ =>
          W (boxPoint b3 0 u y) * Real.exp ((r₀ + (n : ℝ)) * ((boxPoint b3 0 u y) 0 + L / 2)) *
            dirSine1D L p ((boxPoint b3 0 u y) 1) * dirSine1D L q ((boxPoint b3 0 u y) 2))
      have ha : (0 : ℝ) - L / 2 = -L / 2 := by ring
      have hb : L - L / 2 = L / 2 := by ring
      rw [ha, hb] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hc0 : (boxPoint b3 0 (s - L / 2) y) 0 = s - L / 2 := by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 (s - L / 2) y
      have hc1 : (boxPoint b3 0 (s - L / 2) y) 1 = y 0 := by
        simpa [b3, EuclideanSpace.inner_single_left] using
          boxPoint_inner_succAbove b3 0 (s - L / 2) y 0
      have hc2 : (boxPoint b3 0 (s - L / 2) y) 2 = y 1 := by
        simpa [b3, EuclideanSpace.inner_single_left] using
          boxPoint_inner_succAbove b3 0 (s - L / 2) y 1
      rw [hc0, hc1, hc2]; ring_nf
    rw [hswap, hlap]
  -- Step 2: Every 3D Dirichlet sine coefficient `dirSineCoeff L W m` vanishes!
  have hcoeff_zero : ∀ m : Fin 3 → ℕ, dirSineCoeff L W m = 0 := fun m => by
    unfold dirSineCoeff dirSine3D
    have hfc : Continuous (fun x : R3 =>
        W x * (dirSine1D L (m 0) (x 0) * dirSine1D L (m 1) (x 1) * dirSine1D L (m 2) (x 2))) :=
      hW.mul (((dirSine1D_contDiff L _).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous) |>.mul
        ((dirSine1D_contDiff L _).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
    rw [df_integral_boxSetND_eq_iterated_real hL 0 hfc]
    have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
    have hPhi_c : Continuous (fun p' : (Fin 2 → ℝ) × ℝ =>
        W (boxPoint b3 0 p'.2 p'.1) * (dirSine1D L (m 0) ((boxPoint b3 0 p'.2 p'.1) 0) *
          dirSine1D L (m 1) ((boxPoint b3 0 p'.2 p'.1) 1) *
          dirSine1D L (m 2) ((boxPoint b3 0 p'.2 p'.1) 2))) :=
      hfc.comp (df_continuous_boxPoint_pair 0)
    have hprod_int : Integrable (Function.uncurry fun (y : Fin 2 → ℝ) (u : ℝ) =>
        W (boxPoint b3 0 u y) * (dirSine1D L (m 0) ((boxPoint b3 0 u y) 0) *
          dirSine1D L (m 1) ((boxPoint b3 0 u y) 1) *
          dirSine1D L (m 2) ((boxPoint b3 0 u y) 2)))
        ((volume.restrict (boxCube 2 L)).prod (volume.restrict (Set.Ioc (-L / 2) (L / 2)))) := by
      rw [Measure.prod_restrict]
      exact (hPhi_c.continuousOn.integrableOn_compact (hK2.prod isCompact_Icc)).mono_set
        (Set.prod_mono hsub2 Set.Ioc_subset_Icc_self)
    have hrew_l : (∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2),
          W (boxPoint b3 0 u y) * (dirSine1D L (m 0) ((boxPoint b3 0 u y) 0) *
            dirSine1D L (m 1) ((boxPoint b3 0 u y) 1) *
            dirSine1D L (m 2) ((boxPoint b3 0 u y) 2))) =
        ∫ y in boxCube 2 L, ∫ u in Set.Ioc (-L / 2) (L / 2),
          W (boxPoint b3 0 u y) * (dirSine1D L (m 0) ((boxPoint b3 0 u y) 0) *
            dirSine1D L (m 1) ((boxPoint b3 0 u y) 1) *
            dirSine1D L (m 2) ((boxPoint b3 0 u y) 2)) :=
      setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ =>
        intervalIntegral.integral_of_le (by linarith)
    rw [hrew_l, MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hu_mem : u + L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hpull : (∫ y in boxCube 2 L,
          W (boxPoint b3 0 u y) * (dirSine1D L (m 0) ((boxPoint b3 0 u y) 0) *
            dirSine1D L (m 1) ((boxPoint b3 0 u y) 1) *
            dirSine1D L (m 2) ((boxPoint b3 0 u y) 2))) =
        dirSine1D L (m 0) u * ∫ y in boxCube 2 L,
          W (boxPoint b3 0 ((u + L / 2) - L / 2) y) *
            dirSine1D L (m 1) (y 0) * dirSine1D L (m 2) (y 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      have hc0 : (boxPoint b3 0 u y) 0 = u := by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 u y
      have hc1 : (boxPoint b3 0 u y) 1 = y 0 := by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 u y 0
      have hc2 : (boxPoint b3 0 u y) 2 = y 1 := by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 0 u y 1
      have huu : u + L / 2 - L / 2 = u := by ring
      rw [hc0, hc1, hc2, huu]; ring
    rw [hpull, hslice_zero (m 1) (m 2) (u + L / 2) hu_mem, mul_zero]
  -- Step 3: 3D Parseval (`dirSine3D_bessel`) forces `∫_{Q_L} W² = 0` ⇒ `W = 0` on `closedBox3 L`!
  have hL2_zero : ∫ x in boxSetND b3 L, W x ^ 2 = 0 := by
    have hsum := dirSine3D_bessel hL hW
    simp_rw [hcoeff_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsum
    exact hsum.unique hasSum_zero
  -- First show `W x = 0` on `(-L/2, L/2)³`, then extend to `closedBox3 L` by continuity:
  have hopen_zero : ∀ x : R3, (∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2) → W x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < W x ^ 2 := sq_pos_of_ne_zero hne
    have hcont2 : Continuous (fun y : R3 => W y ^ 2) := hW.pow 2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont2.continuousAt (W x ^ 2 / 2)
      (by linarith)
    set r_ball : ℝ := min (δ / 2) (min (min (x 0 + L / 2) (L / 2 - x 0))
      (min (min (x 1 + L / 2) (L / 2 - x 1)) (min (x 2 + L / 2) (L / 2 - x 2)))) / 2
    have hr_pos : 0 < r_ball := by
      dsimp only [r_ball]
      have h0a : 0 < x 0 + L / 2 := by linarith [(hx 0).1]
      have h0b : 0 < L / 2 - x 0 := by linarith [(hx 0).2]
      have h1a : 0 < x 1 + L / 2 := by linarith [(hx 1).1]
      have h1b : 0 < L / 2 - x 1 := by linarith [(hx 1).2]
      have h2a : 0 < x 2 + L / 2 := by linarith [(hx 2).1]
      have h2b : 0 < L / 2 - x 2 := by linarith [(hx 2).2]
      positivity
    have hball_sub : Metric.ball x r_ball ⊆ boxSetND b3 L := fun y hy j => by
      rw [Set.mem_Ioc, sl_inner_b3]
      have hdist : |y j - x j| < r_ball := by
        have h1 : ‖y - x‖ < r_ball := by simpa [dist_eq_norm] using hy
        have h2 : |y j - x j| ≤ ‖y - x‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) j
        linarith
      have hrb : r_ball ≤ min (x j + L / 2) (L / 2 - x j) / 2 := by
        dsimp only [r_ball]; fin_cases j
        · exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
        · exact div_le_div_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_left _ _))) zero_le_two
        · exact div_le_div_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_right _ _))) zero_le_two
      have h1 : r_ball ≤ (x j + L / 2) / 2 := hrb.trans (div_le_div_of_nonneg_right
        (min_le_left _ _) zero_le_two)
      have h2 : r_ball ≤ (L / 2 - x j) / 2 := hrb.trans (div_le_div_of_nonneg_right
        (min_le_right _ _) zero_le_two)
      rw [abs_lt] at hdist
      constructor <;> linarith [(hx j).1, (hx j).2]
    have hball_ge : ∀ y ∈ Metric.ball x r_ball, W x ^ 2 / 2 ≤ W y ^ 2 := fun y hy => by
      have hlt : dist y x < δ := by
        have h1 : dist y x < r_ball := hy
        have h2 : r_ball ≤ δ / 4 := by
          dsimp only [r_ball]
          have := min_le_left (δ / 2) (min (min (x 0 + L / 2) (L / 2 - x 0))
            (min (min (x 1 + L / 2) (L / 2 - x 1)) (min (x 2 + L / 2) (L / 2 - x 2))))
          linarith
        linarith
      have h := hδ hlt
      rw [Real.dist_eq, abs_lt] at h; linarith
    have hint_ge : (volume (Metric.ball x r_ball)).toReal * (W x ^ 2 / 2) ≤
        ∫ y in boxSetND b3 L, W y ^ 2 := by
      have h1 : ∫ y in Metric.ball x r_ball, W y ^ 2 ≤ ∫ y in boxSetND b3 L, W y ^ 2 :=
        setIntegral_mono_set (integrableOn_boxSetND_of_continuousR b3 L hcont2)
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun _ hy => hball_sub hy)
      have h2 : (volume (Metric.ball x r_ball)).toReal * (W x ^ 2 / 2) ≤
          ∫ y in Metric.ball x r_ball, W y ^ 2 := by
        have hm := setIntegral_mono_on
          (integrableOn_const (measure_ball_lt_top.ne))
          ((integrableOn_boxSetND_of_continuousR b3 L hcont2).mono_set hball_sub)
          measurableSet_ball hball_ge
        simpa [setIntegral_const, smul_eq_mul, Measure.real] using hm
      exact h2.trans h1
    have hvol_pos : 0 < (volume (Metric.ball x r_ball)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
    have hstrict : 0 < (volume (Metric.ball x r_ball)).toReal * (W x ^ 2 / 2) :=
      mul_pos hvol_pos (by linarith)
    linarith
  intro x hx
  have hseq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    simpa using h1.smul_const x
  have hval0 : ∀ n : ℕ, W ((1 - 1 / ((n : ℝ) + 2)) • x) = 0 := fun n => by
    refine hopen_zero _ fun j => ?_
    have hj : -L / 2 ≤ x j ∧ x j ≤ L / 2 := df_mem_closedBox3_coord hx j
    have ht0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      linarith
    have ht1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [hj.1, hj.2]
  have hlim : Tendsto (fun n : ℕ => W ((1 - 1 / ((n : ℝ) + 2)) • x)) atTop (𝓝 (W x)) :=
    (hW.continuousAt.tendsto).comp hseq
  simp_rw [hval0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Section 5: Disjoint Single-Face (`F_+ × F_-`) Simultaneous Inductive Uniqueness & Witness -/

/-- Inductive step at order `k` (`2 ≤ k ≤ N`) under disjoint `F_+ × F_-` DtN equality. -/
lemma disjointFace_poly_semilinear_step_uniqueness_3D
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a)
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
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, a k x = b k x := by
  have hk_mem : k ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hk2, hkN⟩
  set W : R3 → ℝ := fun x => (a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2)
  have hW_c : Continuous W :=
    ((ha_c k hk_mem).sub (hb_c k hk_mem)).mul
      (((contDiff_topFaceHarm L 0 0).continuous).pow (k - 2))
  have hW_orth : ∀ (n₁ n₂ m₁ m₂ : ℕ),
      ∫ x in boxSetND b3 L,
        W x * topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x = 0 := by
    intro n₁ n₂ m₁ m₂
    set f₀ : R3 → ℝ := botFaceHarm L m₁ m₂
    set f : Fin k → R3 → ℝ := fun i =>
      if i.1 = 0 then topFaceHarm L n₁ n₂
      else if i.1 = 1 then topFaceHarm L n₂ n₁
      else topFaceHarm L 0 0
    have hf₀_cd : ContDiff ℝ 2 f₀ := contDiff_botFaceHarm L m₁ m₂
    have hf₀_harm : ∀ x ∈ closedBox3 L, laplacianR f₀ x = 0 := fun x _ =>
      laplacianR_botFaceHarm_eq_zero L m₁ m₂ x
    have hf_cd : ∀ i : Fin k, ContDiff ℝ 2 (f i) := fun i => by
      dsimp only [f]; split_ifs
      · exact contDiff_topFaceHarm L n₁ n₂
      · exact contDiff_topFaceHarm L n₂ n₁
      · exact contDiff_topFaceHarm L 0 0
    have hf_harm : ∀ i : Fin k, ∀ x ∈ closedBox3 L, laplacianR (f i) x = 0 := fun i x _ => by
      dsimp only [f]; split_ifs
      · exact laplacianR_topFaceHarm_eq_zero L n₁ n₂ x
      · exact laplacianR_topFaceHarm_eq_zero L n₂ n₁ x
      · exact laplacianR_topFaceHarm_eq_zero L 0 0 x
    have hf_top : ∀ i : Fin k, VanishesOffTopFace L (f i) := fun i => by
      dsimp only [f]; split_ifs
      · exact topFaceHarm_vanishesOffTopFace hL n₁ n₂
      · exact topFaceHarm_vanishesOffTopFace hL n₂ n₁
      · exact topFaceHarm_vanishesOffTopFace hL 0 0
    set B : ℝ := max (max (Real.sinh (faceHarmFreq L n₁ n₂ * L) * (2 / L))
        (Real.sinh (faceHarmFreq L m₁ m₂ * L) * (2 / L)))
      (max (Real.sinh (faceHarmFreq L 0 0 * L) * (2 / L)) 1)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    have hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B := fun x hx =>
      (abs_botFaceHarm_le hL m₁ m₂ hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hf_b : ∀ i : Fin k, ∀ x ∈ closedBox3 L, |f i x| ≤ B := fun i x hx => by
      dsimp only [f]; split_ifs
      · exact (abs_topFaceHarm_le hL n₁ n₂ hx).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have hsym : faceHarmFreq L n₂ n₁ = faceHarmFreq L n₁ n₂ := by
          unfold faceHarmFreq; congr 1; congr 1; ring
        have h := abs_topFaceHarm_le hL n₂ n₁ hx
        rw [hsym] at h
        exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (abs_topFaceHarm_le hL 0 0 hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hprod_eq : ∀ x : R3, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x =
        W x * topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x := fun x => by
      set i0 : Fin k := ⟨0, by omega⟩
      set i1 : Fin k := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, f i x =
          (topFaceHarm L 0 0 x) ^ (k - 2) := by
        have hconst : ∀ i ∈ (Finset.univ.erase i0).erase i1, f i x = topFaceHarm L 0 0 x := by
          intro i hi
          have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
          have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hv0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have hv1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
          simp only [f, hv0, hv1, ↓reduceIte]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        have hcard : ((Finset.univ.erase i0).erase i1).card = k - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        rw [hcard]
      have hsplit : ∏ i : Fin k, f i x =
          f i0 x * (f i1 x * ∏ i ∈ (Finset.univ.erase i0).erase i1, f i x) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f i x) (Finset.mem_univ i0)]
        congr 1
        exact (Finset.mul_prod_erase (Finset.univ.erase i0) (fun i => f i x)
          (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩)).symm
      rw [hsplit, hrest]
      have hf0_val : f i0 x = topFaceHarm L n₁ n₂ x := by simp [f, i0]
      have hf1_val : f i1 x = topFaceHarm L n₂ n₁ x := by simp [f, i1]
      rw [hf0_val, hf1_val]; dsimp only [W, f₀]; ring
    set I_val : ℝ := ∫ x in boxSetND b3 L,
      W x * topFaceHarm L n₁ n₂ x * topFaceHarm L n₂ n₁ x * botFaceHarm L m₁ m₂ x
    have hI_le : ∀ ε : ℝ, 0 < ε → ε * (k : ℝ) * B ≤ polySemilinearRadius L M_a N →
        |I_val| ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
          (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1)) * ε := by
      intro ε hε hsm
      have hraw := poly_semilinear_higher_order_linearization_bound hL hMa hB_pos.le hε le_rfl
        hk2 hkN ha_c hb_c ha_b hb_b hagree hf₀_cd hf₀_harm hf₀_b hf_cd hf_harm hf_b hsm (fun S => by
          intro gS hgS hS_sm
          have hgS_top : VanishesOffTopFace L gS := fun x hx => by
            dsimp only [gS]
            rw [Finset.sum_eq_zero fun i _ => hf_top i x hx, mul_zero]
          have hDtN := hDtN_disjoint gS f₀ hgS hf₀_cd hgS_top
            (botFaceHarm_vanishesOffBotFace hL m₁ m₂) hS_sm
          rw [hDtN, sub_self, abs_zero])
      simp only [mul_zero, zero_add] at hraw
      have heq_int : ∫ x in boxSetND b3 L, (a k x - b k x) * f₀ x * ∏ i : Fin k, f i x = I_val := by
        dsimp only [I_val]; simp_rw [hprod_eq]
      rwa [heq_int] at hraw
    set C_err : ℝ := ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
      (L ^ 3 * B * polyErrConst L M_a N * (2 * (k : ℝ) * B) ^ (k + 1))
    have hC_nn : 0 ≤ C_err := by
      dsimp only [C_err]; have := polyErrConst_nonneg (L := L) hMa N; positivity
    by_contra hne
    have hpos : 0 < |I_val| := abs_pos.mpr hne
    set r_rad : ℝ := polySemilinearRadius L M_a N
    have hr_pos : 0 < r_rad := polySemilinearRadius_pos hMa N
    set ε : ℝ := min (r_rad / (2 * (k : ℝ) * B)) (|I_val| / (2 * (C_err + 1)))
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      exact lt_min (div_pos hr_pos (by positivity)) (div_pos hpos (by linarith))
    have hsm : ε * (k : ℝ) * B ≤ r_rad := by
      have h1 : ε ≤ r_rad / (2 * (k : ℝ) * B) := min_le_left _ _
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      calc ε * (k : ℝ) * B ≤ (r_rad / (2 * (k : ℝ) * B)) * (k : ℝ) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hk_pos.le) hB_pos.le
        _ = r_rad / 2 := by field_simp [hk_pos.ne', hB_pos.ne']
        _ ≤ r_rad := by linarith
    have hbd := hI_le ε hε_pos hsm
    have hlt : C_err * ε < |I_val| := by
      have h2 : ε ≤ |I_val| / (2 * (C_err + 1)) := min_le_right _ _
      calc C_err * ε ≤ C_err * (|I_val| / (2 * (C_err + 1))) :=
            mul_le_mul_of_nonneg_left h2 hC_nn
        _ < (C_err + 1) * (|I_val| / (2 * (C_err + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hpos (by linarith))
        _ = |I_val| / 2 := by field_simp [(by linarith : C_err + 1 ≠ 0)]
        _ < |I_val| := by linarith
    linarith
  have hW_zero := eq_zero_of_disjointFace_harmonic_orth hL hW_c hW_orth
  have hopen : ∀ x : R3, (∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2) → a k x = b k x := by
    intro x hx
    have hcl : x ∈ closedBox3 L :=
      df_mem_closedBox3_of_coord fun j => ⟨(hx j).1.le, (hx j).2.le⟩
    have hw0 : (a k x - b k x) * (topFaceHarm L 0 0 x) ^ (k - 2) = 0 := hW_zero x hcl
    have hpos : 0 < (topFaceHarm L 0 0 x) ^ (k - 2) :=
      pow_pos (topFaceHarm_zero_zero_pos hL hx) (k - 2)
    have hsub0 : a k x - b k x = 0 := (mul_eq_zero.mp hw0).resolve_right hpos.ne'
    linarith
  intro x hx
  have hseq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    simpa using h1.smul_const x
  have hval0 : ∀ n : ℕ, (a k ((1 - 1 / ((n : ℝ) + 2)) • x) -
      b k ((1 - 1 / ((n : ℝ) + 2)) • x)) = 0 := fun n => by
    have h := hopen ((1 - 1 / ((n : ℝ) + 2)) • x) fun j => by
      have hj : -L / 2 ≤ x j ∧ x j ≤ L / 2 := df_mem_closedBox3_coord hx j
      have ht0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
        linarith
      have ht1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      simp only [PiLp.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [hj.1, hj.2]
    rw [h, sub_self]
  have hlim : Tendsto (fun n : ℕ => a k ((1 - 1 / ((n : ℝ) + 2)) • x) -
      b k ((1 - 1 / ((n : ℝ) + 2)) • x)) atTop (𝓝 (a k x - b k x)) :=
    (((ha_c k hk_mem).sub (hb_c k hk_mem)).continuousAt.tendsto).comp hseq
  simp_rw [hval0] at hlim
  have hsub0 : a k x - b k x = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  linarith

/-- **HEADLINE THEOREM 1 (Disjoint Single-Face `F_+ × F_-` Simultaneous Inductive Uniqueness for
3D Polynomial Semilinear Calderón):**
On `Q_L = (-L/2, L/2)³`, let `F_+ = {x 0 = +L/2}` and `F_- = {x 0 = -L/2}` be disjoint opposite
faces (`F_+ ∩ F_- = ∅`, `dist(F_+, F_-) = L > 0`). If two signed continuous degree-`N` polynomial
semilinearities `-Δ u + ∑_{k=2}^N a_k(x) u^k = 0` and `-Δ u + ∑_{k=2}^N b_k(x) u^k = 0` have equal
realizable weak `H¹` Dirichlet-to-Neumann pairings `Λ_a(g, h) = Λ_b(g, h)` **ONLY** for Dirichlet
traces `g` vanishing on `∂Q_L \ F_+` and Neumann tests `h` vanishing on `∂Q_L \ F_-`, then
**`a_k(x) = b_k(x)` simultaneously for EVERY `k ∈ {2, …, N}` and EVERY `x ∈ closedBox3 L`**! -/
theorem disjointFace_poly_semilinear_simultaneous_uniqueness_3D
    {L M_a : ℝ} (hL : 0 < L) (hMa : 0 ≤ M_a) (N : ℕ)
    {a b : ℕ → R3 → ℝ}
    (ha_c : ∀ j ∈ Finset.Icc 2 N, Continuous (a j))
    (hb_c : ∀ j ∈ Finset.Icc 2 N, Continuous (b j))
    (ha_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
    (hb_b : ∀ j ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a)
    (hDtN_disjoint : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
      (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a N),
      weakPolySemilinearDtN hL hMa N ha_c ha_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
      weakPolySemilinearDtN hL hMa N hb_c hb_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ k ∈ Finset.Icc 2 N, ∀ x ∈ closedBox3 L, a k x = b k x := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
    refine disjointFace_poly_semilinear_step_uniqueness_3D hL hMa hk2 hkN ha_c hb_c ha_b hb_b
      (fun j hj2 hjk => ih j hjk (Finset.mem_Icc.mpr ⟨hj2, by omega⟩)) hDtN_disjoint

/-- **HEADLINE THEOREM 2 (Concrete Non-Vacuous Degree-3 Disjoint Single-Face `F_+ × F_-` Witness):**
On `Q_1` with `N = 3`, `M_a = 1`, setting `w(x) = cos(π x 0)² cos(π x 1)² cos(π x 2)²`,
`a_2 = a_3 = w` vs `b_2 = w, b_3 = 0` admit a strictly nonzero disjoint opposite-face `F_+ × F_-`
weak `H¹` Dirichlet-to-Neumann discrepancy (`g` supported on `F_+`, `h` supported on `F_-`). -/
theorem concrete_disjointFace_poly_semilinear_witness_3D :
    let L : ℝ := 1
    let hL : 0 < L := zero_lt_one
    let M_a : ℝ := 1
    let w : R3 → ℝ := fun x =>
      (Real.cos (Real.pi * x 0)) ^ 2 * (Real.cos (Real.pi * x 1)) ^ 2 *
        (Real.cos (Real.pi * x 2)) ^ 2
    let a : ℕ → R3 → ℝ := fun j => if j = 2 ∨ j = 3 then w else fun _ => 0
    let b : ℕ → R3 → ℝ := fun j => if j = 2 then w else fun _ => 0
    ∃ (ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j))
      (hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j))
      (ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a)
      (hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a),
      (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
        (_hg_top : VanishesOffTopFace L g) (_hh_bot : VanishesOffBotFace L h)
        (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ polySemilinearRadius L M_a 3),
        weakPolySemilinearDtN hL zero_le_one 3 ha_c ha_b hg hsm
            (embH1 L hL h (hh.of_le (by norm_num))) ≠
          weakPolySemilinearDtN hL zero_le_one 3 hb_c hb_b hg hsm
            (embH1 L hL h (hh.of_le (by norm_num)))) := by
  intro L hL M_a w a b
  have hw_c : Continuous w :=
    ((((Real.continuous_cos.comp (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).pow 2).mul
      ((Real.continuous_cos.comp (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).pow 2)).mul
      ((Real.continuous_cos.comp (continuous_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).pow 2))
  have hw_b : ∀ x : R3, |w x| ≤ 1 := fun x => by
    have hc : ∀ j : Fin 3, (Real.cos (Real.pi * x j)) ^ 2 ≤ 1 := fun j => by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one (Real.pi * x j)) 2
    dsimp only [w]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul (hc 0) (hc 1) (sq_nonneg _) zero_le_one) (hc 2)
      (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have ha_c : ∀ j ∈ Finset.Icc 2 3, Continuous (a j) := fun j _ => by
    dsimp only [a]; split_ifs
    · exact hw_c
    · exact continuous_const
  have hb_c : ∀ j ∈ Finset.Icc 2 3, Continuous (b j) := fun j _ => by
    dsimp only [b]; split_ifs
    · exact hw_c
    · exact continuous_const
  have ha_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |a j x| ≤ M_a := fun j _ x _ => by
    dsimp only [a, M_a]; split_ifs
    · exact hw_b x
    · simp
  have hb_b : ∀ j ∈ Finset.Icc 2 3, ∀ x ∈ closedBox3 L, |b j x| ≤ M_a := fun j _ x _ => by
    dsimp only [b, M_a]; split_ifs
    · exact hw_b x
    · simp
  refine ⟨ha_c, hb_c, ha_b, hb_b, ?_⟩
  by_contra hall
  push Not at hall
  have huniq := disjointFace_poly_semilinear_simultaneous_uniqueness_3D hL zero_le_one 3
    ha_c hb_c ha_b hb_b hall 3 (by decide)
  have h0_mem : (0 : R3) ∈ closedBox3 L :=
    boxSetND_subset_closedBox3 L (fun j => by simp [b3, L]; norm_num)
  have h0_eq := huniq 0 h0_mem
  have hw0 : w 0 = 1 := by simp [w]
  simp [a, b, hw0] at h0_eq

end MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D
