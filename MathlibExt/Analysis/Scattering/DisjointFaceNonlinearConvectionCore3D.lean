/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D
public import MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D
public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D
public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D

/-!
# Track G Rung 3: Disjoint Opposite-Face (`F_+ × F_-`) Quantitative Stability and Simultaneous
Inductive Uniqueness for 3D Nonlinear Magnetic / Convection-Reaction Schrödinger Calderón

This module formalizes explicit quantitative stability, full-box simultaneous inductive uniqueness,
and a non-vacuous concrete witness for the 3D nonlinear magnetic / convection-reaction Schrödinger
Calderón problem:
$$-\Delta u + \sum_{k=1}^N \big(u^k \langle A_k(x), \nabla u \rangle + q_{k+1}(x) u^{k+1}\big)
  = 0 \quad \text{in } Q_L = (-L/2, L/2)^3, \qquad u|_{\partial Q_L} = g,$$
from **disjoint opposite-face weak Dirichlet-to-Neumann measurements `F_+ × F_-`**:
- Dirichlet sources `g` are supported exclusively on the **top face** `F_+ = {x 0 = L / 2}`
  (`VanishesOffTopFace L g`),
- Weak DtN measurements are tested exclusively against harmonic tests `h` supported on the
  **bottom face** `F_- = {x 0 = -L / 2}` (`VanishesOffBotFace L h`), so `supp g ∩ supp h = ∅`.

## Method
1. **Top-face higher-order polarization (`topFaceHarm L 0 0` background):**
   All `2^{k+1}` subset probes satisfy `VanishesOffTopFace L`, isolating the exact `(k + 1)`-th
   order pairing against `Ṽ = u_bg^{k-1}(A_k - B_k)` and
   `Q̃ = (k + 1) u_bg^{k-1}(q_{k+1} - p_{k+1}) + (k - 1) u_bg^{k-2} ⟨A_k - B_k, ∇u_bg⟩`.
2. **Three-angle integer-ratio opposite-face extraction (`(1,1)`, `(2,1)`, `(1,2)`):**
   At high frequency `N`, the three symmetric pairs `((N,K),(K,N))`, `((2N,K),(2K,N))`, and
   `((N,2K),(K,2N))` produce an invertible `3 × 3` matrix with determinant `3√2 - 2√5 ≠ 0`
   separating the Laplace moments of `Ṽ₀`, `∂₁ Ṽ₁`, and `∂₂ Ṽ₂`, while zero-shift probes
   `d₁ = N + K + 1` and `d₂ = N + K + 1` isolate the `x₁`- and `x₂`-averages of `Ṽ₁, Ṽ₂`.
   This yields explicit **double-log `O((log log(1/δ))^{-1/5})` `H⁻¹` stability** for all 3
   components of `u_bg^{k-1}(A_k - B_k)` (unweighted on `Q_L` at `k = 1`, ZERO gauge ambiguity!).
3. **Smooth `C¹` ramp `H⁻¹ → L²` interpolation & Stage 2 reaction stability:**
   Testing against `χ_ρ · Ṽ_j` (with `3u² - 2u³` cubic `C¹` boundary ramps) converts `H⁻¹`
   stability into explicit `‖Ṽ_j‖_{L²(Q_L)} = O((log log(1/δ))^{-1/20})` bounds. Subtracting the
   convection term from the `(1,1)` multilinear bound recovers **explicit triple-log
   `O((log log log(1/δ))^{-1/5})` `H⁻¹` stability** for `u_bg^k (q_{k+1} - p_{k+1})`, **full-box
   `closedBox3 L` simultaneous inductive uniqueness** for ALL `A_k, q_{k+1}`, and a concrete
   non-vacuous `F_+ × F_-` witness.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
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
open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearCalderon3D
open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D
open MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D
open MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D

namespace MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionCore3D

/-! ### Section 1: `dirCos1D`, `topFaceHarm` Gradients & Norms, and Top-Face Polarization -/

/-- `L²(-L/2, L/2)`-normalized cosine mode paired with `dirSine1D L m`:
`dirCos1D L m t = √(2 / L) * cos(π * (m + 1) * (t + L / 2) / L)`. -/
noncomputable def dirCos1D (L : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.cos (Real.pi * ((m : ℝ) + 1) * (t + L / 2) / L)

lemma contDiff_dirCos1D (L : ℝ) (m : ℕ) : ContDiff ℝ 2 (dirCos1D L m) := by
  unfold dirCos1D
  exact contDiff_const.mul (Real.contDiff_cos.comp
    (((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const L)))

lemma abs_dirCos1D_le {L : ℝ} (_hL : 0 < L) (m : ℕ) (t : ℝ) :
    |dirCos1D L m t| ≤ Real.sqrt (2 / L) := by
  unfold dirCos1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)).trans_eq
    (mul_one _)

lemma hasDerivAt_dirSine1D (L : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (dirSine1D L m) ((Real.pi * ((m : ℝ) + 1) / L) * dirCos1D L m t) t := by
  unfold dirSine1D dirCos1D
  have hlin : HasDerivAt (fun u : ℝ => Real.pi * ((m : ℝ) + 1) * (u + L / 2) / L)
      (Real.pi * ((m : ℝ) + 1) / L) t := by
    have h1 : HasDerivAt (fun u : ℝ => u + L / 2) 1 t := (hasDerivAt_id t).add_const (L / 2)
    have h2 := (h1.const_mul (Real.pi * ((m : ℝ) + 1))).div_const L
    exact h2.congr_deriv (by ring)
  have hsin := (Real.hasDerivAt_sin _).comp t hlin
  have hmul := hsin.const_mul (Real.sqrt (2 / L))
  exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by ring)

lemma hasDerivAt_dirCos1D (L : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (dirCos1D L m) (-(Real.pi * ((m : ℝ) + 1) / L) * dirSine1D L m t) t := by
  unfold dirCos1D dirSine1D
  have hlin : HasDerivAt (fun u : ℝ => Real.pi * ((m : ℝ) + 1) * (u + L / 2) / L)
      (Real.pi * ((m : ℝ) + 1) / L) t := by
    have h1 : HasDerivAt (fun u : ℝ => u + L / 2) 1 t := (hasDerivAt_id t).add_const (L / 2)
    have h2 := (h1.const_mul (Real.pi * ((m : ℝ) + 1))).div_const L
    exact h2.congr_deriv (by ring)
  have hcos := (Real.hasDerivAt_cos _).comp t hlin
  have hmul := hcos.const_mul (Real.sqrt (2 / L))
  exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by ring)

/-- Exact `gradR3` of `topFaceHarm L n₁ n₂`. -/
lemma gradR3_topFaceHarm (L : ℝ) (n₁ n₂ : ℕ) (x : R3) :
    gradR3 (topFaceHarm L n₁ n₂) x =
      (faceHarmFreq L n₁ n₂ * Real.cosh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
        dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)) • b3 0 +
      (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
        ((Real.pi * ((n₁ : ℝ) + 1) / L) * dirCos1D L n₁ (x 1)) * dirSine1D L n₂ (x 2)) • b3 1 +
      (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
        dirSine1D L n₁ (x 1) *
        ((Real.pi * ((n₂ : ℝ) + 1) / L) * dirCos1D L n₂ (x 2))) • b3 2 := by
  ext j
  change fderiv ℝ (topFaceHarm L n₁ n₂) x (EuclideanSpace.single j (1 : ℝ)) = _
  have hline : fderiv ℝ (topFaceHarm L n₁ n₂) x (EuclideanSpace.single j (1 : ℝ)) =
      deriv (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single j (1 : ℝ))) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd0 : HasFDerivAt (topFaceHarm L n₁ n₂)
        (fderiv ℝ (topFaceHarm L n₁ n₂) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)))
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using ((contDiff_topFaceHarm L n₁ n₂).differentiable (by norm_num) x).hasFDerivAt
    simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
  rw [hline]
  fin_cases j
  · dsimp only
    have hpt : (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single (0 : Fin 3) 1)) =
        fun t => Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + t + L / 2)) *
          (dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)) := by
      ext t; unfold topFaceHarm
      have h0 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by
        simp [EuclideanSpace.single]
      have h1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by
        simp [EuclideanSpace.single]
      have h2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by
        simp [EuclideanSpace.single]
      rw [h0, h1, h2]; ring
    change deriv (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single (0 : Fin 3) 1))
        0 = _
    rw [hpt]
    have hlin : HasDerivAt (fun t : ℝ => faceHarmFreq L n₁ n₂ * (x 0 + t + L / 2))
        (faceHarmFreq L n₁ n₂) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x 0 + t + L / 2) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).add_const (L / 2)
      simpa using h1.const_mul (faceHarmFreq L n₁ n₂)
    have hsh := (Real.hasDerivAt_sinh _).comp (0 : ℝ) hlin
    have hd := hsh.mul_const (dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2))
    rw [show (fun t : ℝ => Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + t + L / 2)) *
        (dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2))) =
        (fun t => (Real.sinh ∘ fun u => faceHarmFreq L n₁ n₂ * (x 0 + u + L / 2)) t *
          (dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2))) from rfl, hd.deriv]
    simp [b3, EuclideanSpace.basisFun_apply]; ring
  · dsimp only
    have hpt : (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single (1 : Fin 3) 1)) =
        fun t => (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) * dirSine1D L n₂ (x 2)) *
          dirSine1D L n₁ (x 1 + t) := by
      ext t; unfold topFaceHarm
      have h0 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 := by
        simp [EuclideanSpace.single]
      have h1 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + t := by
        simp [EuclideanSpace.single]
      have h2 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by
        simp [EuclideanSpace.single]
      rw [h0, h1, h2]; ring
    change deriv (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single (1 : Fin 3) 1))
        0 = _
    rw [hpt]
    have hadd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hs := (hasDerivAt_dirSine1D L n₁ (x 1 + 0)).comp (0 : ℝ) hadd
    have hd := hs.const_mul (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
      dirSine1D L n₂ (x 2))
    rw [show (fun t : ℝ => (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
        dirSine1D L n₂ (x 2)) * dirSine1D L n₁ (x 1 + t)) =
        (fun t => (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
          dirSine1D L n₂ (x 2)) * (dirSine1D L n₁ ∘ fun u => x 1 + u) t) from rfl, hd.deriv]
    simp [b3, EuclideanSpace.basisFun_apply]; ring
  · dsimp only
    have hpt : (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single (2 : Fin 3) 1)) =
        fun t => (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) * dirSine1D L n₁ (x 1)) *
          dirSine1D L n₂ (x 2 + t) := by
      ext t; unfold topFaceHarm
      have h0 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = x 0 := by
        simp [EuclideanSpace.single]
      have h1 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = x 1 := by
        simp [EuclideanSpace.single]
      have h2 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = x 2 + t := by
        simp [EuclideanSpace.single]
      rw [h0, h1, h2]
    change deriv (fun t : ℝ => topFaceHarm L n₁ n₂ (x + t • EuclideanSpace.single (2 : Fin 3) 1))
        0 = _
    rw [hpt]
    have hadd : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have hs := (hasDerivAt_dirSine1D L n₂ (x 2 + 0)).comp (0 : ℝ) hadd
    have hd := hs.const_mul (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
      dirSine1D L n₁ (x 1))
    rw [show (fun t : ℝ => (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
        dirSine1D L n₁ (x 1)) * dirSine1D L n₂ (x 2 + t)) =
        (fun t => (Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
          dirSine1D L n₁ (x 1)) * (dirSine1D L n₂ ∘ fun u => x 2 + u) t) from rfl, hd.deriv]
    simp [b3, EuclideanSpace.basisFun_apply]

/-- Pointwise gradient bound for `topFaceHarm L n₁ n₂` on `closedBox3 L`. -/
lemma norm_gradR3_topFaceHarm_le {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) {x : R3}
    (hx : x ∈ closedBox3 L) :
    ‖gradR3 (topFaceHarm L n₁ n₂) x‖ ≤
      (6 / L) * faceHarmFreq L n₁ n₂ * Real.exp (faceHarmFreq L n₁ n₂ * L) := by
  set lam := faceHarmFreq L n₁ n₂
  have hlam_pos : 0 < lam := faceHarmFreq_pos hL n₁ n₂
  have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hx
  have hx0_nn : 0 ≤ x 0 + L / 2 := hs0
  have hx0_le : x 0 + L / 2 ≤ L := hsL
  have hsh_le : |Real.sinh (lam * (x 0 + L / 2))| ≤ Real.exp (lam * L) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)), Real.sinh_eq]
    have he1 : Real.exp (lam * (x 0 + L / 2)) ≤ Real.exp (lam * L) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx0_le hlam_pos.le)
    have he2 : 0 < Real.exp (-(lam * (x 0 + L / 2))) := Real.exp_pos _
    linarith [Real.exp_pos (lam * L)]
  have hch_le : |Real.cosh (lam * (x 0 + L / 2))| ≤ Real.exp (lam * L) := by
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
    have he1 : Real.exp (lam * (x 0 + L / 2)) ≤ Real.exp (lam * L) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx0_le hlam_pos.le)
    have he2 : Real.exp (-(lam * (x 0 + L / 2))) ≤ Real.exp (lam * L) :=
      Real.exp_le_exp.mpr (by
        linarith [mul_nonneg hlam_pos.le hx0_nn, mul_nonneg hlam_pos.le hL.le])
    linarith
  have hsin_le : ∀ m t, |dirSine1D L m t| ≤ Real.sqrt (2 / L) := fun m t => by
    unfold dirSine1D
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)
  have hω1_le : Real.pi * ((n₁ : ℝ) + 1) / L ≤ lam := by
    have hsq : (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 ≤ lam ^ 2 := by
      dsimp only [lam]; rw [faceHarmFreq_sq]; linarith [sq_nonneg (Real.pi * ((n₂ : ℝ) + 1) / L)]
    exact (sq_le_sq₀ (by positivity) hlam_pos.le).mp hsq
  have hω2_le : Real.pi * ((n₂ : ℝ) + 1) / L ≤ lam := by
    have hsq : (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 ≤ lam ^ 2 := by
      dsimp only [lam]; rw [faceHarmFreq_sq]; linarith [sq_nonneg (Real.pi * ((n₁ : ℝ) + 1) / L)]
    exact (sq_le_sq₀ (by positivity) hlam_pos.le).mp hsq
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  rw [gradR3_topFaceHarm]
  have htri1 := norm_add_le
    ((lam * Real.cosh (lam * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)) •
        b3 0 +
      (Real.sinh (lam * (x 0 + L / 2)) * ((Real.pi * ((n₁ : ℝ) + 1) / L) * dirCos1D L n₁ (x 1)) *
        dirSine1D L n₂ (x 2)) • b3 1)
    ((Real.sinh (lam * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
        ((Real.pi * ((n₂ : ℝ) + 1) / L) * dirCos1D L n₂ (x 2))) • b3 2)
  have htri2 := norm_add_le
    ((lam * Real.cosh (lam * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)) • b3 0)
    ((Real.sinh (lam * (x 0 + L / 2)) * ((Real.pi * ((n₁ : ℝ) + 1) / L) * dirCos1D L n₁ (x 1)) *
        dirSine1D L n₂ (x 2)) • b3 1)
  refine (htri1.trans (add_le_add htri2 le_rfl)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, b3.orthonormal.1 1,
    b3.orthonormal.1 2, mul_one]
  have h0 : |lam * Real.cosh (lam * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
      dirSine1D L n₂ (x 2)| ≤ (2 / L) * lam * Real.exp (lam * L) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam_pos]
    calc lam * |Real.cosh (lam * (x 0 + L / 2))| * |dirSine1D L n₁ (x 1)| * |dirSine1D L n₂ (x 2)|
        ≤ lam * Real.exp (lam * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hch_le hlam_pos.le)
            (hsin_le n₁ (x 1)) (abs_nonneg _) (by positivity))
            (hsin_le n₂ (x 2)) (abs_nonneg _) (by positivity)
      _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lam * Real.exp (lam * L) := by ring
      _ = (2 / L) * lam * Real.exp (lam * L) := by rw [hsq2L]
  have h1 : |Real.sinh (lam * (x 0 + L / 2)) *
      ((Real.pi * ((n₁ : ℝ) + 1) / L) * dirCos1D L n₁ (x 1)) * dirSine1D L n₂ (x 2)| ≤
      (2 / L) * lam * Real.exp (lam * L) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi * ((n₁ : ℝ) + 1) / L)]
    calc |Real.sinh (lam * (x 0 + L / 2))| *
          ((Real.pi * ((n₁ : ℝ) + 1) / L) * |dirCos1D L n₁ (x 1)|) * |dirSine1D L n₂ (x 2)|
        ≤ Real.exp (lam * L) * (lam * Real.sqrt (2 / L)) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul hsh_le
            (mul_le_mul hω1_le (abs_dirCos1D_le hL n₁ (x 1)) (abs_nonneg _) hlam_pos.le)
            (by positivity) (Real.exp_pos _).le) (hsin_le n₂ (x 2)) (abs_nonneg _) (by positivity)
      _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lam * Real.exp (lam * L) := by ring
      _ = (2 / L) * lam * Real.exp (lam * L) := by rw [hsq2L]
  have h2 : |Real.sinh (lam * (x 0 + L / 2)) * dirSine1D L n₁ (x 1) *
      ((Real.pi * ((n₂ : ℝ) + 1) / L) * dirCos1D L n₂ (x 2))| ≤
      (2 / L) * lam * Real.exp (lam * L) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi * ((n₂ : ℝ) + 1) / L)]
    calc |Real.sinh (lam * (x 0 + L / 2))| * |dirSine1D L n₁ (x 1)| *
          ((Real.pi * ((n₂ : ℝ) + 1) / L) * |dirCos1D L n₂ (x 2)|)
        ≤ Real.exp (lam * L) * Real.sqrt (2 / L) * (lam * Real.sqrt (2 / L)) :=
          mul_le_mul (mul_le_mul hsh_le (hsin_le n₁ (x 1)) (abs_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul hω2_le (abs_dirCos1D_le hL n₂ (x 2)) (abs_nonneg _) hlam_pos.le)
            (by positivity) (by positivity)
      _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lam * Real.exp (lam * L) := by ring
      _ = (2 / L) * lam * Real.exp (lam * L) := by rw [hsq2L]
  have hsum : (2 / L) * lam * Real.exp (lam * L) + (2 / L) * lam * Real.exp (lam * L) +
      (2 / L) * lam * Real.exp (lam * L) = (6 / L) * lam * Real.exp (lam * L) := by ring
  linarith

/-- Explicit `harmLiftC1Norm` bound for `topFaceHarm L n₁ n₂`. -/
lemma harmLiftC1Norm_topFaceHarm_le {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    harmLiftC1Norm hL (topFaceHarm L n₁ n₂) (contDiff_topFaceHarm L n₁ n₂) ≤
      ((2 / L) + (6 / L) * faceHarmFreq L n₁ n₂) * convVolConst L *
        Real.exp (faceHarmFreq L n₁ n₂ * L) := by
  have hlam_pos : 0 < faceHarmFreq L n₁ n₂ := faceHarmFreq_pos hL n₁ n₂
  have h := (harm_norms_le_of_pointwise hL
    (by positivity : 0 ≤ (2 / L) * Real.exp (faceHarmFreq L n₁ n₂ * L))
    (by positivity : 0 ≤ (6 / L) * faceHarmFreq L n₁ n₂ * Real.exp (faceHarmFreq L n₁ n₂ * L))
    (contDiff_topFaceHarm L n₁ n₂)
    (fun x _ => laplacianR_topFaceHarm_eq_zero L n₁ n₂ x)
    (fun x hx => abs_topFaceHarm_le hL n₁ n₂ hx)
    (fun x hx => norm_gradR3_topFaceHarm_le hL n₁ n₂ hx)).1
  exact h.trans_eq (by ring)

/-- Explicit `harmLiftC1Norm` bound for the top-face background `topFaceHarm L 0 0`. -/
noncomputable def dfBgHarmBound (L : ℝ) : ℝ :=
  max 1 (((2 / L) + (6 / L) * faceHarmFreq L 0 0) * convVolConst L *
    Real.exp (faceHarmFreq L 0 0 * L))

lemma one_le_dfBgHarmBound (L : ℝ) : 1 ≤ dfBgHarmBound L := le_max_left _ _

lemma harmLiftC1Norm_topFaceHarm_zero_zero_le {L : ℝ} (hL : 0 < L) :
    harmLiftC1Norm hL (topFaceHarm L 0 0) (contDiff_topFaceHarm L 0 0) ≤ dfBgHarmBound L :=
  (harmLiftC1Norm_topFaceHarm_le hL 0 0).trans (le_max_right _ _)

/-- Top-face polarization atoms: `0 ↦ g₁`, `1 ↦ g₂`, `i ≥ 2 ↦ topFaceHarm L 0 0`. -/
noncomputable def dfConvPolAtom (L : ℝ) (k : ℕ) (g₁ g₂ : R3 → ℝ)
    (i : Fin (k + 1)) (x : R3) : ℝ :=
  if i.val = 0 then g₁ x else if i.val = 1 then g₂ x else topFaceHarm L 0 0 x

/-- Top-face subset sum `∑ i ∈ S, dfConvPolAtom L k g₁ g₂ i x`. -/
noncomputable def dfConvPolSum (L : ℝ) (k : ℕ) (g₁ g₂ : R3 → ℝ)
    (S : Finset (Fin (k + 1))) (x : R3) : ℝ :=
  ∑ i ∈ S, dfConvPolAtom L k g₁ g₂ i x

lemma dfConvPolAtom_vanishesOffTopFace {L : ℝ} (hL : 0 < L) {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : VanishesOffTopFace L g₁) (hg₂ : VanishesOffTopFace L g₂) (i : Fin (k + 1)) :
    VanishesOffTopFace L (dfConvPolAtom L k g₁ g₂ i) := fun x hx => by
  unfold dfConvPolAtom
  split_ifs
  · exact hg₁ x hx
  · exact hg₂ x hx
  · exact topFaceHarm_vanishesOffTopFace hL 0 0 x hx

lemma dfConvPolSum_vanishesOffTopFace {L : ℝ} (hL : 0 < L) {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : VanishesOffTopFace L g₁) (hg₂ : VanishesOffTopFace L g₂)
    (S : Finset (Fin (k + 1))) :
    VanishesOffTopFace L (dfConvPolSum L k g₁ g₂ S) := fun x hx => by
  unfold dfConvPolSum
  exact Finset.sum_eq_zero fun i _ => dfConvPolAtom_vanishesOffTopFace hL hg₁ hg₂ i x hx

lemma contDiff_dfConvPolAtom {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (i : Fin (k + 1)) :
    ContDiff ℝ 2 (dfConvPolAtom L k g₁ g₂ i) := by
  by_cases h0 : i.val = 0
  · have hfn : dfConvPolAtom L k g₁ g₂ i = g₁ := funext fun x => by simp [dfConvPolAtom, h0]
    rw [hfn]; exact hg₁
  · by_cases h1 : i.val = 1
    · have hfn : dfConvPolAtom L k g₁ g₂ i = g₂ := funext fun x => by simp [dfConvPolAtom, h1]
      rw [hfn]; exact hg₂
    · have hfn : dfConvPolAtom L k g₁ g₂ i = topFaceHarm L 0 0 :=
        funext fun x => by simp [dfConvPolAtom, h0, h1]
      rw [hfn]; exact contDiff_topFaceHarm L 0 0

lemma contDiff_dfConvPolSum {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (S : Finset (Fin (k + 1))) :
    ContDiff ℝ 2 (dfConvPolSum L k g₁ g₂ S) := by
  unfold dfConvPolSum
  exact ContDiff.sum fun i _ => contDiff_dfConvPolAtom hg₁ hg₂ i

lemma laplacianR_dfConvPolSum_eq_zero {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (S : Finset (Fin (k + 1))) {x : R3} (hx : x ∈ closedBox3 L) :
    laplacianR (dfConvPolSum L k g₁ g₂ S) x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hfn : dfConvPolSum L k g₁ g₂ ∅ = fun _ => (0 : ℝ) := funext fun _ => by
      simp [dfConvPolSum]
    rw [hfn]; unfold laplacianR dirDerivR; simp
  | @insert a S ha ih =>
    have hfn : dfConvPolSum L k g₁ g₂ (insert a S) =
        fun y => dfConvPolAtom L k g₁ g₂ a y + dfConvPolSum L k g₁ g₂ S y :=
      funext fun y => by simp [dfConvPolSum, Finset.sum_insert ha]
    rw [hfn, laplacianR_add (contDiff_dfConvPolAtom hg₁ hg₂ a) (contDiff_dfConvPolSum hg₁ hg₂ S)]
    have ha0 : laplacianR (dfConvPolAtom L k g₁ g₂ a) x = 0 := by
      by_cases h0 : a.val = 0
      · have he : dfConvPolAtom L k g₁ g₂ a = g₁ := funext fun y => by simp [dfConvPolAtom, h0]
        rw [he]; exact hh₁ x hx
      · by_cases h1 : a.val = 1
        · have he : dfConvPolAtom L k g₁ g₂ a = g₂ := funext fun y => by simp [dfConvPolAtom, h1]
          rw [he]; exact hh₂ x hx
        · have he : dfConvPolAtom L k g₁ g₂ a = topFaceHarm L 0 0 :=
            funext fun y => by simp [dfConvPolAtom, h0, h1]
          rw [he]; exact laplacianR_topFaceHarm_eq_zero L 0 0 x
    rw [ha0, ih, add_zero]

lemma gradR3_dfConvPolAtom {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ} (i : Fin (k + 1)) (x : R3) :
    gradR3 (dfConvPolAtom L k g₁ g₂ i) x =
      if i.val = 0 then gradR3 g₁ x
      else if i.val = 1 then gradR3 g₂ x
      else gradR3 (topFaceHarm L 0 0) x := by
  by_cases h0 : i.val = 0
  · have hfn : dfConvPolAtom L k g₁ g₂ i = g₁ := funext fun y => by simp [dfConvPolAtom, h0]
    rw [hfn]; simp [h0]
  · by_cases h1 : i.val = 1
    · have hfn : dfConvPolAtom L k g₁ g₂ i = g₂ := funext fun y => by simp [dfConvPolAtom, h1]
      rw [hfn]; simp [h1]
    · have hfn : dfConvPolAtom L k g₁ g₂ i = topFaceHarm L 0 0 :=
        funext fun y => by simp [dfConvPolAtom, h0, h1]
      rw [hfn]; simp [h0, h1]

lemma gradR3_dfConvPolSum {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (S : Finset (Fin (k + 1))) (x : R3) :
    gradR3 (dfConvPolSum L k g₁ g₂ S) x =
      ∑ i ∈ S, gradR3 (dfConvPolAtom L k g₁ g₂ i) x := by
  ext j
  change fderiv ℝ (fun y => ∑ i ∈ S, dfConvPolAtom L k g₁ g₂ i y) x
      (EuclideanSpace.single j (1 : ℝ)) =
    (∑ i ∈ S, gradR3 (dfConvPolAtom L k g₁ g₂ i) x) j
  have hfd : HasFDerivAt (fun y => ∑ i ∈ S, dfConvPolAtom L k g₁ g₂ i y)
      (∑ i ∈ S, fderiv ℝ (dfConvPolAtom L k g₁ g₂ i) x) x :=
    HasFDerivAt.fun_sum fun i _ =>
      ((contDiff_dfConvPolAtom hg₁ hg₂ i).differentiable (by norm_num) x).hasFDerivAt
  rw [hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
  have hsum_j : ∀ T : Finset (Fin (k + 1)),
      (∑ i ∈ T, gradR3 (dfConvPolAtom L k g₁ g₂ i) x) j =
        ∑ i ∈ T, gradR3 (dfConvPolAtom L k g₁ g₂ i) x j := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_j S]
  rfl

lemma harmLiftC1Norm_mul_dfConvPolSum_le {L B ε : ℝ} (hL : 0 < L) (hB1 : 1 ≤ B) (hε : 0 ≤ ε)
    {k : ℕ} {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (hB₀ : harmLiftC1Norm hL (topFaceHarm L 0 0) (contDiff_topFaceHarm L 0 0) ≤ B)
    (hB₁ : harmLiftC1Norm hL g₁ hg₁ ≤ B) (hB₂ : harmLiftC1Norm hL g₂ hg₂ ≤ B)
    (S : Finset (Fin (k + 1))) :
    harmLiftC1Norm hL (fun x => ε * dfConvPolSum L k g₁ g₂ S x)
        (contDiff_const.mul (contDiff_dfConvPolSum hg₁ hg₂ S)) ≤
      ε * (((k : ℝ) + 1) * B) := by
  let fS : R3 → ℝ := fun x => ε * dfConvPolSum L k g₁ g₂ S x
  have hfS_cd : ContDiff ℝ 2 fS := contDiff_const.mul (contDiff_dfConvPolSum hg₁ hg₂ S)
  have hfS_harm : ∀ x ∈ closedBox3 L, laplacianR fS x = 0 := fun x hx => by
    dsimp only [fS]
    rw [laplacianR_const_mul ε (contDiff_dfConvPolSum hg₁ hg₂ S) x,
      laplacianR_dfConvPolSum_eq_zero hg₁ hg₂ hh₁ hh₂ S hx, mul_zero]
  have hB_nn : 0 ≤ B := by linarith
  have hcard : (S.card : ℝ) ≤ (k : ℝ) + 1 := by
    have h1 : S.card ≤ Fintype.card (Fin (k + 1)) := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hatom_C : ∀ i : Fin (k + 1), ∀ x ∈ closedBox3 L,
      |dfConvPolAtom L k g₁ g₂ i x| ≤ B := fun i x hx => by
    unfold dfConvPolAtom
    split_ifs
    · rw [← weakHarmLiftC_eq_of_harmonic hL hh₁ x]
      exact (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg₁ hx).trans hB₁
    · rw [← weakHarmLiftC_eq_of_harmonic hL hh₂ x]
      exact (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg₂ hx).trans hB₂
    · rw [← weakHarmLiftC_eq_of_harmonic hL
          (fun y _ => laplacianR_topFaceHarm_eq_zero L 0 0 y) x]
      exact (abs_weakHarmLiftC_le_harmLiftC1Norm hL (contDiff_topFaceHarm L 0 0) hx).trans hB₀
  have hatom_G : ∀ i : Fin (k + 1),
      ‖h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
          ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖ ≤ B := fun i => by
    by_cases h0 : i.val = 0
    · have hfn : dfConvPolAtom L k g₁ g₂ i = g₁ := funext fun y => by simp [dfConvPolAtom, h0]
      have heq : embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
          ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)) =
          weakHarmLiftH1 hL g₁ hg₁ := by
        rw [weakHarmLiftH1_eq_of_harmonic hL hg₁ hh₁]; congr 1
      rw [heq]; exact (norm_h1GradLp_weakHarmLiftH1_le hL hg₁).trans hB₁
    · by_cases h1 : i.val = 1
      · have hfn : dfConvPolAtom L k g₁ g₂ i = g₂ := funext fun y => by simp [dfConvPolAtom, h1]
        have heq : embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
            ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)) =
            weakHarmLiftH1 hL g₂ hg₂ := by
          rw [weakHarmLiftH1_eq_of_harmonic hL hg₂ hh₂]; congr 1
        rw [heq]; exact (norm_h1GradLp_weakHarmLiftH1_le hL hg₂).trans hB₂
      · have hfn : dfConvPolAtom L k g₁ g₂ i = topFaceHarm L 0 0 :=
          funext fun y => by simp [dfConvPolAtom, h0, h1]
        have heq : embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
            ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)) =
            weakHarmLiftH1 hL (topFaceHarm L 0 0) (contDiff_topFaceHarm L 0 0) := by
          rw [weakHarmLiftH1_eq_of_harmonic hL (contDiff_topFaceHarm L 0 0)
            (fun y _ => laplacianR_topFaceHarm_eq_zero L 0 0 y)]
          congr 1
        rw [heq]
        exact (norm_h1GradLp_weakHarmLiftH1_le hL (contDiff_topFaceHarm L 0 0)).trans hB₀
  unfold harmLiftC1Norm
  refine max_le ?_ ?_
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro ⟨x, hx⟩
    change |weakHarmLiftC L fS x| ≤ ε * (((k : ℝ) + 1) * B)
    rw [weakHarmLiftC_eq_of_harmonic hL hfS_harm x]
    dsimp only [fS]
    rw [abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc |dfConvPolSum L k g₁ g₂ S x|
        ≤ ∑ i ∈ S, |dfConvPolAtom L k g₁ g₂ i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hatom_C i x hx
      _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hcard hB_nn
  · rw [weakHarmLiftH1_eq_of_harmonic hL hfS_cd hfS_harm]
    have hgrad_eq : h1GradLp L (embH1 L hL fS (hfS_cd.of_le (by norm_num))) =
        ε • ∑ i ∈ S, h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
          ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num))) := by
      have hGsum : ∀ᵐ x ∂μBox3 L,
          (∑ i ∈ S, h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
            ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) x =
          ∑ i ∈ S, gradR3 (dfConvPolAtom L k g₁ g₂ i) x := by
        have hae : ∀ i ∈ S, ∀ᵐ x ∂μBox3 L,
            (h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
              ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) x =
            gradR3 (dfConvPolAtom L k g₁ g₂ i) x := fun i _ =>
          h1GradLp_embH1_coeFn L hL _ _
        have hcoe : ∀ T : Finset (Fin (k + 1)),
            (∑ i ∈ T, h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
              ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) =ᵐ[μBox3 L]
            fun x => ∑ i ∈ T, (h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
              ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) x := fun T => by
          induction T using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero R3 2 (μBox3 L)] with x hx
            simpa using hx
          | @insert a T ha ih =>
            simp only [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ a)
                ((contDiff_dfConvPolAtom hg₁ hg₂ a).of_le (by norm_num))))
              (∑ i ∈ T, h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
                ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))), ih] with x h1 h2
            rw [h1, Pi.add_apply, h2]
        filter_upwards [hcoe S, (ae_ball_iff (Finset.countable_toSet S)).mpr hae] with x h1 h2
        rw [h1]
        exact Finset.sum_congr rfl fun i hi => h2 i hi
      rw [Lp.ext_iff]
      filter_upwards [h1GradLp_embH1_coeFn L hL fS (hfS_cd.of_le (by norm_num)),
        Lp.coeFn_smul ε (∑ i ∈ S, h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
          ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))), hGsum] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      have hgrad_fS : gradR3 fS x = ε • gradR3 (dfConvPolSum L k g₁ g₂ S) x := by
        ext j
        change fderiv ℝ (fun y => ε * dfConvPolSum L k g₁ g₂ S y) x
            (EuclideanSpace.single j (1 : ℝ)) =
          ε * fderiv ℝ (dfConvPolSum L k g₁ g₂ S) x (EuclideanSpace.single j (1 : ℝ))
        have hfd := ((contDiff_dfConvPolSum (L := L) hg₁ hg₂ S).differentiable
          (by norm_num) x).hasFDerivAt.const_mul ε
        rw [hfd.fderiv]; rfl
      rw [show WithLp.toLp 2 (gradVec fS x) = gradR3 fS x from rfl, hgrad_fS,
        gradR3_dfConvPolSum hg₁ hg₂ S x]
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc ‖∑ i ∈ S, h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
            ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖
        ≤ ∑ i ∈ S, ‖h1GradLp L (embH1 L hL (dfConvPolAtom L k g₁ g₂ i)
            ((contDiff_dfConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hatom_G i
      _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hcard hB_nn

/-- Exact `(k + 1)`-th order top-face polarized identities with `u_bg = topFaceHarm L 0 0`. -/
lemma dfConvPolSum_polarized_identities {L : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (V : R3 → R3) (Q : R3 → ℝ) (x : R3) :
    let u₀ := topFaceHarm L 0 0 x
    ∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) *
        ((dfConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (dfConvPolSum L k g₁ g₂ S) x⟫_ℝ +
          Q x * (dfConvPolSum L k g₁ g₂ S x) ^ (k + 1)) =
      (k.factorial : ℝ) *
        (u₀ ^ (k - 1) * ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          (((k : ℝ) + 1) * u₀ ^ (k - 1) * Q x +
            ((k - 1 : ℕ) : ℝ) * u₀ ^ (k - 2) * ⟪V x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ) *
            g₁ x * g₂ x) := by
  intro u₀
  let a : Fin (k + 1) → ℝ := fun i => dfConvPolAtom L k g₁ g₂ i x
  let b : Fin (k + 1) → ℝ := fun i => ⟪V x, gradR3 (dfConvPolAtom L k g₁ g₂ i) x⟫_ℝ
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have ha0 : a i0 = g₁ x := by simp [a, i0, dfConvPolAtom]
  have ha1 : a i1 = g₂ x := by simp [a, i1, dfConvPolAtom]
  have ha_rest : ∀ i : Fin (k + 1), i ≠ i0 → i ≠ i1 → a i = u₀ := fun i hne0 hne1 => by
    have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
    dsimp only [a, dfConvPolAtom, u₀]; simp [hv0, hv1]
  have hb0 : b i0 = ⟪V x, gradR3 g₁ x⟫_ℝ := by simp [b, i0, gradR3_dfConvPolAtom]
  have hb1 : b i1 = ⟪V x, gradR3 g₂ x⟫_ℝ := by simp [b, i1, gradR3_dfConvPolAtom]
  have hb_rest : ∀ i : Fin (k + 1), i ≠ i0 → i ≠ i1 →
      b i = ⟪V x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ := fun i hne0 hne1 => by
    have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
    dsimp only [b]; rw [gradR3_dfConvPolAtom]; simp [hv0, hv1]
  have hS_grad : ∀ S : Finset (Fin (k + 1)),
      ⟪V x, gradR3 (dfConvPolSum L k g₁ g₂ S) x⟫_ℝ = ∑ i ∈ S, b i := fun S => by
    rw [gradR3_dfConvPolSum hg₁ hg₂ S x, inner_sum]
  have hsplit : ∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) *
        ((dfConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (dfConvPolSum L k g₁ g₂ S) x⟫_ℝ +
          Q x * (dfConvPolSum L k g₁ g₂ S x) ^ (k + 1)) =
      (∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) *
        ((∑ i ∈ S, a i) ^ k * (∑ i ∈ S, b i))) +
      Q x * (∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) *
        (∑ i ∈ S, a i) ^ (k + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hS_grad S]; unfold dfConvPolSum; ring
  rw [hsplit, fin_inclusion_exclusion_pow_mul_sum k a b, fin_inclusion_exclusion_pow (k + 1) a]
  have hprod_all : ∏ i : Fin (k + 1), a i = g₁ x * g₂ x * u₀ ^ (k - 1) := by
    have h1 : ∏ i : Fin (k + 1), a i =
        a i0 * a i1 * ∏ i ∈ (Finset.univ.erase i0).erase i1, a i := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i0)]
      have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) a hmem1, mul_assoc]
    rw [h1, ha0, ha1]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i = u₀ ^ (k - 1) := by
      have hcongr : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i =
          ∏ _i ∈ (Finset.univ.erase i0).erase i1, u₀ :=
        Finset.prod_congr rfl fun i hi => by
          have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
          have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          exact ha_rest i hne0 hne1
      rw [hcongr, Finset.prod_const]
      congr 1
      have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hrest]
  have hsum_b : ∑ j : Fin (k + 1), b j * ∏ i ∈ Finset.univ.erase j, a i =
      u₀ ^ (k - 1) * ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
        ((k - 1 : ℕ) : ℝ) * u₀ ^ (k - 2) * ⟪V x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ *
          g₁ x * g₂ x := by
    have h0_term : b i0 * ∏ i ∈ Finset.univ.erase i0, a i =
        u₀ ^ (k - 1) * (g₂ x * ⟪V x, gradR3 g₁ x⟫_ℝ) := by
      have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) a hmem1, hb0, ha1]
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i = u₀ ^ (k - 1) := by
        have hcongr : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i =
            ∏ _i ∈ (Finset.univ.erase i0).erase i1, u₀ :=
          Finset.prod_congr rfl fun i hi =>
            ha_rest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
        rw [hcongr, Finset.prod_const]; congr 1
        rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [hrest]; ring
    have h1_term : b i1 * ∏ i ∈ Finset.univ.erase i1, a i =
        u₀ ^ (k - 1) * (g₁ x * ⟪V x, gradR3 g₂ x⟫_ℝ) := by
      have hmem0 : i0 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i1) a hmem0, hb1, ha0]
      have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i0, a i = u₀ ^ (k - 1) := by
        have hcongr : ∏ i ∈ (Finset.univ.erase i1).erase i0, a i =
            ∏ _i ∈ (Finset.univ.erase i1).erase i0, u₀ :=
          Finset.prod_congr rfl fun i hi =>
            ha_rest i (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [hcongr, Finset.prod_const]; congr 1
        rw [Finset.card_erase_of_mem hmem0, Finset.card_erase_of_mem (Finset.mem_univ i1),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [hrest]; ring
    have hrest_sum : ∑ j ∈ (Finset.univ.erase i0).erase i1,
        b j * ∏ i ∈ Finset.univ.erase j, a i =
        ((k - 1 : ℕ) : ℝ) * u₀ ^ (k - 2) * ⟪V x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ *
          g₁ x * g₂ x := by
      have hterm : ∀ j ∈ (Finset.univ.erase i0).erase i1,
          b j * ∏ i ∈ Finset.univ.erase j, a i =
            u₀ ^ (k - 2) * ⟪V x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ * g₁ x * g₂ x := fun j hj => by
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [hb_rest j hj0 hj1]
        have hmem0 : i0 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩
        have hmem1 : i1 ∈ (Finset.univ.erase j).erase i0 :=
          Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_erase.mpr ⟨hj1.symm, Finset.mem_univ _⟩⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) a hmem0,
          ← Finset.mul_prod_erase ((Finset.univ.erase j).erase i0) a hmem1, ha0, ha1]
        have hrest : ∏ i ∈ ((Finset.univ.erase j).erase i0).erase i1, a i = u₀ ^ (k - 2) := by
          have hcongr : ∏ i ∈ ((Finset.univ.erase j).erase i0).erase i1, a i =
              ∏ _i ∈ ((Finset.univ.erase j).erase i0).erase i1, u₀ :=
            Finset.prod_congr rfl fun i hi => by
              have hi1' : i ≠ i1 := (Finset.mem_erase.mp hi).1
              have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              exact ha_rest i hi0' hi1'
          rw [hcongr, Finset.prod_const]; congr 1
          rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem hmem0,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        rw [hrest]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      have hcard : ((Finset.univ.erase i0).erase i1).card = k - 1 := by
        rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [hcard]; ring
    have hsplit_sum : ∑ j : Fin (k + 1), b j * ∏ i ∈ Finset.univ.erase j, a i =
        b i0 * ∏ i ∈ Finset.univ.erase i0, a i +
        b i1 * ∏ i ∈ Finset.univ.erase i1, a i +
        ∑ j ∈ (Finset.univ.erase i0).erase i1, b j * ∏ i ∈ Finset.univ.erase j, a i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hmem1, add_assoc]
    rw [hsplit_sum, h0_term, h1_term, hrest_sum, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    ring
  rw [hsum_b, hprod_all, Nat.factorial_succ]
  push_cast
  ring

/-- **Disjoint Opposite-Face (`F_+ × F_-`) Multilinear Bound:**
Assuming ONLY weak DtN control for Dirichlet sources `g` supported on the top face `F_+`
(`VanishesOffTopFace L g`) and harmonic test functions `h` supported on the bottom face `F_-`
(`VanishesOffBotFace L h`), isolates the exact `(k + 1)`-th order pairing against
`Ṽ = u_bg^{k-1}(A_k - B_k)` and
`Q̃ = (k + 1) u_bg^{k-1}(q_{k+1} - p_{k+1}) + (k - 1) u_bg^{k-2} ⟨A_k - B_k, ∇u_bg⟩`. -/
theorem dfConvSchrod_multilinear_bound_of_DtN
    {L M_A M_q δ B : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB1 : 1 ≤ B) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {g₁ g₂ h : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (hh : ContDiff ℝ 2 h)
    (hv₁ : VanishesOffTopFace L g₁) (hv₂ : VanishesOffTopFace L g₂)
    (hvh : VanishesOffBotFace L h)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (hhh : ∀ x ∈ closedBox3 L, laplacianR h x = 0)
    (hB₀ : harmLiftC1Norm hL (topFaceHarm L 0 0) (contDiff_topFaceHarm L 0 0) ≤ B)
    (hB₁ : harmLiftC1Norm hL g₁ hg₁ ≤ B) (hB₂ : harmLiftC1Norm hL g₂ hg₂ ≤ B) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
        ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) *
          ⟪A k x - B_vec k x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ
    |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| ≤
      convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) *
        ‖embH1 L hL h (hh.of_le (by norm_num))‖ := by
  intro u₀ Vtilde Qtilde
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set R0 := convSchrodRadius L M_A M_q N
  have hR0_pos : 0 < R0 := convSchrodRadius_pos hMA hMq N
  have hB_pos : 0 < B := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set α : ℝ := 1 / ((k : ℝ) + 2)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hδα_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hδα_le1 : δ ^ α ≤ 1 := Real.rpow_le_one hδ.le hδ1 hα_pos.le
  set ε : ℝ := (R0 / (((k : ℝ) + 1) * B)) * δ ^ α
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  set hEmb := embH1 L hL h (hh.of_le (by norm_num))
  have hhVal_le : ‖h1ValLp L hEmb‖ ≤ ‖hEmb‖ := by
    have hsq := h1_norm_sq_eq L hEmb
    simp only [h1ValNormSq, h1GradNormSq] at hsq
    nlinarith [norm_nonneg (h1ValLp L hEmb), norm_nonneg hEmb, sq_nonneg ‖h1GradLp L hEmb‖]
  let gS (S : Finset (Fin (k + 1))) : R3 → ℝ := fun x => ε * dfConvPolSum L k g₁ g₂ S x
  have hgS_cd : ∀ S, ContDiff ℝ 2 (gS S) := fun S =>
    contDiff_const.mul (contDiff_dfConvPolSum hg₁ hg₂ S)
  have hgS_van : ∀ S, VanishesOffTopFace L (gS S) := fun S x hx => by
    dsimp only [gS]; rw [dfConvPolSum_vanishesOffTopFace hL hv₁ hv₂ S x hx, mul_zero]
  have hgS_harm : ∀ S, ∀ x ∈ closedBox3 L, laplacianR (gS S) x = 0 := fun S x hx => by
    dsimp only [gS]
    rw [laplacianR_const_mul ε (contDiff_dfConvPolSum hg₁ hg₂ S) x,
      laplacianR_dfConvPolSum_eq_zero hg₁ hg₂ hh₁ hh₂ S hx, mul_zero]
  have hgS_norm : ∀ S, harmLiftC1Norm hL (gS S) (hgS_cd S) ≤ ε * (((k : ℝ) + 1) * B) := fun S =>
    harmLiftC1Norm_mul_dfConvPolSum_le hL hB1 hε_pos.le hg₁ hg₂ hh₁ hh₂ hB₀ hB₁ hB₂ S
  have hgS_sm : ∀ S, harmLiftC1Norm hL (gS S) (hgS_cd S) ≤ R0 := fun S => by
    refine (hgS_norm S).trans ?_
    have hmul : ε * (((k : ℝ) + 1) * B) = R0 * δ ^ α := by
      dsimp only [ε]; field_simp [hk1_pos.ne', hB_pos.ne']
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left hδα_le1 hR0_pos.le).trans_eq (mul_one R0)
  let leadInt (S : Finset (Fin (k + 1))) : ℝ :=
    ∫ x in boxSetND b3 L,
      ((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
        (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x
  have hS_bd : ∀ S : Finset (Fin (k + 1)),
      |leadInt S| ≤
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
    intro S
    have hDtN_S := hDtN (gS S) (hgS_cd S) (hgS_van S) (hgS_sm S) h hh hvh
    rw [weakConvSchrodDtN_alessandrini hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b
      (hgS_cd S) (hgS_sm S) hh hhh] at hDtN_S
    have hL2_S := convSchrod_leading_diff_approx_L2 hL hMA hMq N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b
      (fun j hj1 hjk => heqA j (Finset.mem_Icc.mpr ⟨hj1, le_trans hjk.le (Finset.mem_Icc.mp hk).2⟩)
        hjk)
      (fun j hj1 hjk => heqq j (Finset.mem_Icc.mpr ⟨hj1, le_trans hjk.le (Finset.mem_Icc.mp hk).2⟩)
        hjk)
      (hgS_cd S) (hgS_sm S)
    set u0 := weakHarmLiftC L (gS S)
    set G0 := h1GradLp L (weakHarmLiftH1 hL (gS S) (hgS_cd S))
    have hu0_c : Continuous u0 := continuous_weakHarmLiftC hL (hgS_cd S)
    set leadV : R3 → R3 := fun x => (u0 x) ^ k • (A k x - B_vec k x)
    set leadR : R3 → ℝ := fun x => (q (k + 1) x - p (k + 1) x) * (u0 x) ^ (k + 1)
    have hleadV_c : Continuous leadV := (hu0_c.pow k).smul ((hA_c k hk).sub (hB_c k hk))
    have hleadR_c : Continuous leadR := ((hq_c k hk).sub (hp_c k hk)).mul (hu0_c.pow (k + 1))
    set leadLp : Lp ℝ 2 (μBox3 L) :=
      dotLp L leadV hleadV_c G0 + (memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR
    set fA := weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b (hgS_cd S) (hgS_sm S)
    set fB := weakConvSchrodSolF hL hMA hMq N hB_c hB_b hp_c hp_b (hgS_cd S) (hgS_sm S)
    have hlead_inner : ⟪leadLp, h1ValLp L hEmb⟫_ℝ = leadInt S := by
      rw [MeasureTheory.L2.inner_def]
      have hG0_eq : G0 = h1GradLp L (embH1 L hL (gS S) ((hgS_cd S).of_le (by norm_num))) := by
        dsimp only [G0]; rw [weakHarmLiftH1_eq_of_harmonic hL (hgS_cd S) (hgS_harm S)]
      have hG0_ae : ∀ᵐ x ∂μBox3 L, G0 x = gradR3 (gS S) x := by
        rw [hG0_eq]
        filter_upwards [h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num))]
          with x hx
        exact hx
      have hlead_ae : ∀ᵐ x ∂μBox3 L,
          leadLp x = (gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1) := by
        filter_upwards [Lp.coeFn_add (dotLp L leadV hleadV_c G0)
            ((memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR),
          dotLp_coeFn L hleadV_c G0,
          (memLp_two_μBox3_of_continuous L hleadR_c).coeFn_toLp,
          hG0_ae] with x hadd hdot hto hG
        rw [hadd, Pi.add_apply, hdot, hto, hG]
        dsimp only [leadV, leadR, u0]
        rw [weakHarmLiftC_eq_of_harmonic hL (hgS_harm S) x, real_inner_smul_left]
      have hprod_ae : ∀ᵐ x ∂μBox3 L,
          ⟪leadLp x, (h1ValLp L hEmb) x⟫_ℝ =
          ((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x := by
        filter_upwards [hlead_ae,
          h1ValLp_embH1_coeFn L hL h (hh.of_le (by norm_num))] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      exact integral_congr_ae hprod_ae
    have herr_inner : |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ| ≤
        convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2) * ‖hEmb‖ := by
      calc |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ|
          ≤ ‖(fB - fA) - leadLp‖ * ‖h1ValLp L hEmb‖ := abs_real_inner_le_norm _ _
        _ ≤ (convRemConst L M_A M_q N k * harmLiftC1Norm hL (gS S) (hgS_cd S) ^ (k + 2)) *
              ‖hEmb‖ :=
            mul_le_mul hL2_S hhVal_le (norm_nonneg _)
              (mul_nonneg (convRemConst_nonneg hMA hMq N k)
                (pow_nonneg (harmLiftC1Norm_nonneg hL (gS S) (hgS_cd S)) _))
        _ ≤ (convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (harmLiftC1Norm_nonneg hL (gS S) (hgS_cd S))
                  (hgS_norm S) (k + 2))
                (convRemConst_nonneg hMA hMq N k))
              (norm_nonneg _)
    have htri : |leadInt S| ≤ |⟪fB - fA, h1ValLp L hEmb⟫_ℝ| +
        |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ| := by
      rw [← hlead_inner]
      have hdecomp : ⟪leadLp, h1ValLp L hEmb⟫_ℝ =
          ⟪fB - fA, h1ValLp L hEmb⟫_ℝ - ⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ := by
        rw [inner_sub_left (fB - fA) leadLp]; ring
      rw [hdecomp]
      exact abs_sub _ _
    linarith
  have hsum_eq : ∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S =
      ε ^ (k + 1) * (k.factorial : ℝ) *
        ∫ x in boxSetND b3 L,
          (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
            Qtilde x * g₁ x * g₂ x) * h x := by
    have hcont_S : ∀ S : Finset (Fin (k + 1)), Continuous (fun x : R3 =>
        ((-1 : ℝ) ^ (k + 1 - S.card)) *
          (((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x)) := fun S => by
      have hgc : Continuous (gradR3 (gS S)) := by
        unfold gradR3 gradVec
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          ((hgS_cd S).continuous_fderiv (by norm_num))
      exact continuous_const.mul
        (((((hgS_cd S).continuous.pow k).mul (((hA_c k hk).sub (hB_c k hk)).inner hgc)).add
          (((hq_c k hk).sub (hp_c k hk)).mul ((hgS_cd S).continuous.pow (k + 1)))).mul
          hh.continuous)
    have hpull : ∀ S : Finset (Fin (k + 1)),
        ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S =
          ∫ x in boxSetND b3 L,
            ((-1 : ℝ) ^ (k + 1 - S.card)) *
              (((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
                (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x) := fun S => by
      dsimp only [leadInt]; rw [← integral_const_mul]
    simp_rw [hpull]
    rw [← sl_integral_finset_sum Finset.univ
      (fun S _ => integrableOn_boxSetND_of_continuousR b3 L (hcont_S S)),
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have hgrad_gS : ∀ S, gradR3 (gS S) x = ε • gradR3 (dfConvPolSum L k g₁ g₂ S) x := fun S => by
      ext j
      change fderiv ℝ (fun y => ε * dfConvPolSum L k g₁ g₂ S y) x
          (EuclideanSpace.single j (1 : ℝ)) =
        ε * fderiv ℝ (dfConvPolSum L k g₁ g₂ S) x (EuclideanSpace.single j (1 : ℝ))
      have hfd := ((contDiff_dfConvPolSum (L := L) hg₁ hg₂ S).differentiable
        (by norm_num) x).hasFDerivAt.const_mul ε
      rw [hfd.fderiv]; rfl
    have hfac : ∀ S : Finset (Fin (k + 1)),
        ((-1 : ℝ) ^ (k + 1 - S.card)) *
          (((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x) =
        (ε ^ (k + 1) * h x) *
          (((-1 : ℝ) ^ (k + 1 - S.card)) *
            ((dfConvPolSum L k g₁ g₂ S x) ^ k *
                ⟪A k x - B_vec k x, gradR3 (dfConvPolSum L k g₁ g₂ S) x⟫_ℝ +
              (q (k + 1) x - p (k + 1) x) * (dfConvPolSum L k g₁ g₂ S x) ^ (k + 1))) := fun S => by
      dsimp only [gS]; rw [hgrad_gS S, real_inner_smul_right, mul_pow, mul_pow, pow_succ]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    rw [dfConvPolSum_polarized_identities hk1 hg₁ hg₂ (fun y => A k y - B_vec k y)
      (fun y => q (k + 1) y - p (k + 1) y) x]
    dsimp only [Vtilde, Qtilde, u₀]
    rw [real_inner_smul_left]
    ring
  have hsum_bd : |∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S| ≤
      (2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
    calc |∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S|
        ≤ ∑ S : Finset (Fin (k + 1)), |((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin (k + 1)),
            (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hS_bd S
      _ = (2 : ℝ) ^ (k + 1) *
            (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin]
          push_cast; ring
  rw [hsum_eq, abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos (k + 1)),
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hsum_bd
  have hfact_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hε_pow_pos : 0 < ε ^ (k + 1) := pow_pos hε_pos (k + 1)
  have habs_int : ε ^ (k + 1) *
      |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| ≤
      (2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
    have hle : ε ^ (k + 1) *
        |∫ x in boxSetND b3 L,
          (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
            Qtilde x * g₁ x * g₂ x) * h x| ≤
        ε ^ (k + 1) * (k.factorial : ℝ) *
          |∫ x in boxSetND b3 L,
            (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
              Qtilde x * g₁ x * g₂ x) * h x| := by
      have h1 := le_mul_of_one_le_right hε_pow_pos.le hfact_ge1
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    exact hle.trans hsum_bd
  rw [← le_div_iff₀' hε_pow_pos] at habs_int
  refine habs_int.trans ?_
  have hεB : ε * (((k : ℝ) + 1) * B) = R0 * δ ^ α := by
    dsimp only [ε]; field_simp [hk1_pos.ne', hB_pos.ne']
  have hδ_pow1 : δ / (δ ^ α) ^ (k + 1) = δ ^ α := by
    rw [← Real.rpow_natCast (δ ^ α) (k + 1), ← Real.rpow_mul hδ.le,
      div_eq_iff (Real.rpow_pos_of_pos hδ _).ne', ← Real.rpow_add hδ]
    have hexp : α + α * ((k + 1 : ℕ) : ℝ) = 1 := by
      dsimp only [α]; push_cast; field_simp [hk2_pos.ne']; ring
    rw [hexp, Real.rpow_one]
  have hδ_pow2 : (δ ^ α) ^ (k + 2) / (δ ^ α) ^ (k + 1) = δ ^ α := by
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hδα_pos.ne')]
  have halg : ((2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖) /
        ε ^ (k + 1) =
      convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ α * ‖hEmb‖ := by
    rw [hεB]
    have hε_inv : (ε ^ (k + 1))⁻¹ =
        (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) / (δ ^ α) ^ (k + 1) := by
      dsimp only [ε]
      rw [mul_pow, mul_inv, ← inv_pow, ← div_eq_mul_inv]
      congr 1; congr 1; field_simp [hR0_pos.ne', hk1_pos.ne', hB_pos.ne']
    rw [div_eq_mul_inv, hε_inv]
    have hstep1 : (δ + convRemConst L M_A M_q N k * (R0 * δ ^ α) ^ (k + 2)) /
        (δ ^ α) ^ (k + 1) =
        (1 + convRemConst L M_A M_q N k * R0 ^ (k + 2)) * δ ^ α := by
      rw [mul_pow, add_div, hδ_pow1, mul_div_assoc, mul_div_assoc, hδ_pow2]; ring
    calc (2 : ℝ) ^ (k + 1) *
          (δ + convRemConst L M_A M_q N k * (R0 * δ ^ α) ^ (k + 2)) * ‖hEmb‖ *
          ((R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) / (δ ^ α) ^ (k + 1))
        = (2 : ℝ) ^ (k + 1) * (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) *
            ((δ + convRemConst L M_A M_q N k * (R0 * δ ^ α) ^ (k + 2)) /
              (δ ^ α) ^ (k + 1)) * ‖hEmb‖ := by ring
      _ = (2 : ℝ) ^ (k + 1) * (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) *
            ((1 + convRemConst L M_A M_q N k * R0 ^ (k + 2)) * δ ^ α) * ‖hEmb‖ := by
            rw [hstep1]
      _ = convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ α * ‖hEmb‖ := by
            unfold convLinConst
            have hRpow : R0⁻¹ ^ (k + 1) * R0 ^ (k + 2) = R0 := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ R0 (k + 1), ← mul_assoc,
                ← mul_pow, inv_mul_cancel₀ hR0_pos.ne', one_pow, one_mul]
            have h1 : (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) =
                R0⁻¹ ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) * B ^ (k + 1) := by
              rw [mul_pow, mul_pow]
            rw [h1]
            calc (2 : ℝ) ^ (k + 1) * (R0⁻¹ ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) * B ^ (k + 1)) *
                  ((1 + convRemConst L M_A M_q N k * R0 ^ (k + 2)) * δ ^ α) * ‖hEmb‖
                = (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) *
                    (R0⁻¹ ^ (k + 1) +
                      convRemConst L M_A M_q N k * (R0⁻¹ ^ (k + 1) * R0 ^ (k + 2))) *
                    B ^ (k + 1) * δ ^ α * ‖hEmb‖ := by ring
              _ = _ := by rw [hRpow]
  rw [halg]

/-! ### Section 2: Exact 3-Wave Trig-Derivative Identities, Box Cosine/Sine IBP, and
Two-Frequency `x 0` Kernel `L¹` Bounds -/

/-- Exact 3-wave trig-derivative identity for shifted upper index `d = a + c + p + 2`:
`(ω_a c_a s_c + ω_c s_a c_c) s_{a+c+p+2}` isolates `+(ω_a + ω_c) c_p / (2 L)` plus three
strictly high-frequency cosine modes (`2a + p + 2`, `2c + p + 2`, `2a + 2c + p + 4`). -/
lemma dirSine1D_deriv_mul_three_plus {L : ℝ} (hL : 0 < L) (a c p : ℕ) (t : ℝ) :
    ((Real.pi * ((a : ℝ) + 1) / L) * dirCos1D L a t * dirSine1D L c t +
      (Real.pi * ((c : ℝ) + 1) / L) * dirSine1D L a t * dirCos1D L c t) *
        dirSine1D L (a + c + p + 2) t =
      (1 / (2 * L)) *
        ((Real.pi * ((a : ℝ) + 1) / L + Real.pi * ((c : ℝ) + 1) / L) *
            (dirCos1D L p t - dirCos1D L (2 * a + 2 * c + p + 4) t) +
          (Real.pi * ((a : ℝ) + 1) / L - Real.pi * ((c : ℝ) + 1) / L) *
            (dirCos1D L (2 * a + p + 2) t - dirCos1D L (2 * c + p + 2) t)) := by
  unfold dirSine1D dirCos1D
  set θ : ℝ := Real.pi * (t + L / 2) / L
  set A : ℝ := ((a : ℝ) + 1) * θ
  set C : ℝ := ((c : ℝ) + 1) * θ
  set D : ℝ := (((a + c + p + 2 : ℕ) : ℝ) + 1) * θ
  set wa : ℝ := Real.pi * ((a : ℝ) + 1) / L
  set wc : ℝ := Real.pi * ((c : ℝ) + 1) / L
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
  have htrig : 4 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) * Real.sin D =
      (wa + wc) * (Real.cos (D - A - C) - Real.cos (D + A + C)) +
      (wa - wc) * (Real.cos (D + A - C) - Real.cos (D - A + C)) := by
    have h1' : 2 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) =
        (wa + wc) * Real.sin (A + C) - (wa - wc) * Real.sin (A - C) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have h2' : 2 * Real.sin (A + C) * Real.sin D =
        Real.cos (D - A - C) - Real.cos (D + A + C) := by
      have ha : D - A - C = D - (A + C) := by ring
      have hb : D + A + C = D + (A + C) := by ring
      rw [ha, hb, Real.cos_sub D (A + C), Real.cos_add D (A + C)]; ring
    have h3' : 2 * Real.sin (A - C) * Real.sin D =
        Real.cos (D - A + C) - Real.cos (D + A - C) := by
      have ha : D - A + C = D - (A - C) := by ring
      have hb : D + A - C = D + (A - C) := by ring
      rw [ha, hb, Real.cos_sub D (A - C), Real.cos_add D (A - C)]; ring
    calc 4 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) * Real.sin D
        = 2 * (2 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C)) * Real.sin D := by
            ring
      _ = (wa + wc) * (2 * Real.sin (A + C) * Real.sin D) -
            (wa - wc) * (2 * Real.sin (A - C) * Real.sin D) := by rw [h1']; ring
      _ = _ := by rw [h2', h3']; ring
  calc (wa * (Real.sqrt (2 / L) * Real.cos A) * (Real.sqrt (2 / L) * Real.sin C) +
          wc * (Real.sqrt (2 / L) * Real.sin A) * (Real.sqrt (2 / L) * Real.cos C)) *
          (Real.sqrt (2 / L) * Real.sin D)
      = (Real.sqrt (2 / L) ^ 2 / 4) * Real.sqrt (2 / L) *
          (4 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) * Real.sin D) := by
          ring
    _ = ((2 / L) / 4) * Real.sqrt (2 / L) *
          ((wa + wc) * (Real.cos (D - A - C) - Real.cos (D + A + C)) +
            (wa - wc) * (Real.cos (D + A - C) - Real.cos (D - A + C))) := by
          rw [hsq, htrig]
    _ = _ := by ring

/-- Exact zero-shift 3-sine product identity (`d = a + c + 1`): the low-frequency sine term
vanishes identically (`sin 0 = 0`), leaving only three high-frequency sine modes. -/
lemma dirSine1D_mul_three_zero {L : ℝ} (hL : 0 < L) (a c : ℕ) (t : ℝ) :
    dirSine1D L a t * dirSine1D L c t * dirSine1D L (a + c + 1) t =
      (1 / (2 * L)) * (dirSine1D L (2 * a + 1) t + dirSine1D L (2 * c + 1) t -
        dirSine1D L (2 * a + 2 * c + 3) t) := by
  unfold dirSine1D
  set θ : ℝ := Real.pi * (t + L / 2) / L
  set A : ℝ := ((a : ℝ) + 1) * θ
  set C : ℝ := ((c : ℝ) + 1) * θ
  set D : ℝ := (((a + c + 1 : ℕ) : ℝ) + 1) * θ
  have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have hA : Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L = A := by dsimp only [A, θ]; ring
  have hC : Real.pi * ((c : ℝ) + 1) * (t + L / 2) / L = C := by dsimp only [C, θ]; ring
  have hD : Real.pi * (((a + c + 1 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D := by
    dsimp only [D, θ]; ring
  have hD_eq : D = A + C := by dsimp only [A, C, D]; push_cast; ring
  have h2 : Real.pi * (((2 * a + 1 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D + A - C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h3 : Real.pi * (((2 * c + 1 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D - A + C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h4 : Real.pi * (((2 * a + 2 * c + 3 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D + A + C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  rw [hA, hC, hD, h2, h3, h4]
  have htrig : 4 * (Real.sin A * Real.sin C * Real.sin D) =
      Real.sin (D + A - C) + Real.sin (D - A + C) - Real.sin (D + A + C) := by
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
      rw [ha, hb, Real.sin_add D (A + C), Real.sin_sub D (A + C)]; ring
    have h0 : Real.sin (D - A - C) = 0 := by rw [hD_eq]; simp
    calc 4 * (Real.sin A * Real.sin C * Real.sin D)
        = (2 * Real.sin A * Real.sin C) * (2 * Real.sin D) := by ring
      _ = 2 * Real.cos (A - C) * Real.sin D - 2 * Real.cos (A + C) * Real.sin D := by
            rw [hAC]; ring
      _ = _ := by rw [hc1, hc2, h0]; ring
  calc (Real.sqrt (2 / L) * Real.sin A) * (Real.sqrt (2 / L) * Real.sin C) *
          (Real.sqrt (2 / L) * Real.sin D)
      = (Real.sqrt (2 / L) ^ 2 / 4) * Real.sqrt (2 / L) *
          (4 * (Real.sin A * Real.sin C * Real.sin D)) := by ring
    _ = ((2 / L) / 4) * Real.sqrt (2 / L) *
          (Real.sin (D + A - C) + Real.sin (D - A + C) - Real.sin (D + A + C)) := by
          rw [hsq, htrig]
    _ = _ := by ring

/-- Exact zero-shift 3-wave trig-derivative identity (`d = a + c + 1`): isolates the constant
zero mode `+(ω_a + ω_c) √(2 / L) / (2 L)` (`cos 0 = 1`) plus three high-frequency cosine modes. -/
lemma dirSine1D_deriv_mul_three_zero {L : ℝ} (hL : 0 < L) (a c : ℕ) (t : ℝ) :
    ((Real.pi * ((a : ℝ) + 1) / L) * dirCos1D L a t * dirSine1D L c t +
      (Real.pi * ((c : ℝ) + 1) / L) * dirSine1D L a t * dirCos1D L c t) *
        dirSine1D L (a + c + 1) t =
      (1 / (2 * L)) *
        ((Real.pi * ((a : ℝ) + 1) / L + Real.pi * ((c : ℝ) + 1) / L) *
            (Real.sqrt (2 / L) - dirCos1D L (2 * a + 2 * c + 3) t) +
          (Real.pi * ((a : ℝ) + 1) / L - Real.pi * ((c : ℝ) + 1) / L) *
            (dirCos1D L (2 * a + 1) t - dirCos1D L (2 * c + 1) t)) := by
  unfold dirSine1D dirCos1D
  set θ : ℝ := Real.pi * (t + L / 2) / L
  set A : ℝ := ((a : ℝ) + 1) * θ
  set C : ℝ := ((c : ℝ) + 1) * θ
  set D : ℝ := (((a + c + 1 : ℕ) : ℝ) + 1) * θ
  set wa : ℝ := Real.pi * ((a : ℝ) + 1) / L
  set wc : ℝ := Real.pi * ((c : ℝ) + 1) / L
  have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
  have hA : Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L = A := by dsimp only [A, θ]; ring
  have hC : Real.pi * ((c : ℝ) + 1) * (t + L / 2) / L = C := by dsimp only [C, θ]; ring
  have hD : Real.pi * (((a + c + 1 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D := by
    dsimp only [D, θ]; ring
  have hD_eq : D = A + C := by dsimp only [A, C, D]; push_cast; ring
  have h2 : Real.pi * (((2 * a + 1 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D + A - C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h3 : Real.pi * (((2 * c + 1 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D - A + C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  have h4 : Real.pi * (((2 * a + 2 * c + 3 : ℕ) : ℝ) + 1) * (t + L / 2) / L = D + A + C := by
    dsimp only [A, C, D, θ]; push_cast; ring
  rw [hA, hC, hD, h2, h3, h4]
  have htrig : 4 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) * Real.sin D =
      (wa + wc) * (1 - Real.cos (D + A + C)) +
      (wa - wc) * (Real.cos (D + A - C) - Real.cos (D - A + C)) := by
    have h1' : 2 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) =
        (wa + wc) * Real.sin (A + C) - (wa - wc) * Real.sin (A - C) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have h2' : 2 * Real.sin (A + C) * Real.sin D = 1 - Real.cos (D + A + C) := by
      have ha : D - (A + C) = 0 := by rw [hD_eq]; ring
      have hb : D + A + C = D + (A + C) := by ring
      have hc := Real.cos_sub D (A + C)
      have hd := Real.cos_add D (A + C)
      rw [ha, Real.cos_zero] at hc
      rw [hb]; linarith
    have h3' : 2 * Real.sin (A - C) * Real.sin D =
        Real.cos (D - A + C) - Real.cos (D + A - C) := by
      have ha : D - A + C = D - (A - C) := by ring
      have hb : D + A - C = D + (A - C) := by ring
      rw [ha, hb, Real.cos_sub D (A - C), Real.cos_add D (A - C)]; ring
    calc 4 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) * Real.sin D
        = 2 * (2 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C)) * Real.sin D := by
            ring
      _ = (wa + wc) * (2 * Real.sin (A + C) * Real.sin D) -
            (wa - wc) * (2 * Real.sin (A - C) * Real.sin D) := by rw [h1']; ring
      _ = _ := by rw [h2', h3']; ring
  calc (wa * (Real.sqrt (2 / L) * Real.cos A) * (Real.sqrt (2 / L) * Real.sin C) +
          wc * (Real.sqrt (2 / L) * Real.sin A) * (Real.sqrt (2 / L) * Real.cos C)) *
          (Real.sqrt (2 / L) * Real.sin D)
      = (Real.sqrt (2 / L) ^ 2 / 4) * Real.sqrt (2 / L) *
          (4 * (wa * Real.cos A * Real.sin C + wc * Real.sin A * Real.cos C) * Real.sin D) := by
          ring
    _ = ((2 / L) / 4) * Real.sqrt (2 / L) *
          ((wa + wc) * (1 - Real.cos (D + A + C)) +
            (wa - wc) * (Real.cos (D + A - C) - Real.cos (D - A + C))) := by
          rw [hsq, htrig]
    _ = _ := by ring

/-- Exact 1D cosine integration by parts with ZERO boundary terms (`dirSine1D L m (±L/2) = 0`):
`∫_{-L/2}^{L/2} f(t) dirCos1D L m t dt =
  -(L / (π (m + 1))) ∫_{-L/2}^{L/2} f'(t) dirSine1D L m t dt`.
Requires ONLY `f ∈ C¹` (zero boundary vanishing on `f`!). -/
lemma intervalIntegral_mul_dirCos1D_eq {L : ℝ} (hL : 0 < L) (m : ℕ)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt f (f' t) t)
    (hf'_c : ContinuousOn f' (Set.uIcc (-L / 2) (L / 2))) :
    (∫ t in (-L / 2)..(L / 2), f t * dirCos1D L m t) =
      -(L / (Real.pi * ((m : ℝ) + 1))) *
        (∫ t in (-L / 2)..(L / 2), f' t * dirSine1D L m t) := by
  set ω : ℝ := Real.pi * ((m : ℝ) + 1) / L
  have hω_pos : 0 < ω := by dsimp only [ω]; positivity
  have hs_d : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (dirSine1D L m) (ω * dirCos1D L m t) t := fun t _ =>
    hasDerivAt_dirSine1D L m t
  have hs_neg : dirSine1D L m (-L / 2) = 0 := by
    unfold dirSine1D
    have h0 : -L / 2 + L / 2 = 0 := by ring
    rw [h0]; simp
  have hs_pos : dirSine1D L m (L / 2) = 0 := by
    unfold dirSine1D
    have harg : Real.pi * ((m : ℝ) + 1) * (L / 2 + L / 2) / L = ((m + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']; ring
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  have hprod_d : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun u => f u * dirSine1D L m u)
        (f' t * dirSine1D L m t + f t * (ω * dirCos1D L m t)) t := fun t ht =>
    (hf t ht).mul (hs_d t ht)
  have hf_c : ContinuousOn f (Set.uIcc (-L / 2) (L / 2)) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun t => f' t * dirSine1D L m t) volume (-L / 2) (L / 2) :=
    (hf'_c.mul (dirSine1D_contDiff L m).continuous.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => f t * (ω * dirCos1D L m t)) volume (-L / 2) (L / 2) :=
    (hf_c.mul (continuous_const.mul
      (contDiff_dirCos1D L m).continuous).continuousOn).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d (hi1.add hi2)
  rw [hs_pos, hs_neg, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hi1 hi2] at hftc
  have hpull : (∫ t in (-L / 2)..(L / 2), f t * (ω * dirCos1D L m t)) =
      ω * (∫ t in (-L / 2)..(L / 2), f t * dirCos1D L m t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hpull] at hftc
  have hmul : ω * (∫ t in (-L / 2)..(L / 2), f t * dirCos1D L m t) =
      -(∫ t in (-L / 2)..(L / 2), f' t * dirSine1D L m t) := by linarith
  have hinv : L / (Real.pi * ((m : ℝ) + 1)) = ω⁻¹ := by dsimp only [ω]; field_simp [hL.ne']
  rw [hinv]
  calc (∫ t in (-L / 2)..(L / 2), f t * dirCos1D L m t)
      = ω⁻¹ * (ω * (∫ t in (-L / 2)..(L / 2), f t * dirCos1D L m t)) := by
          field_simp [hω_pos.ne']
    _ = ω⁻¹ * -(∫ t in (-L / 2)..(L / 2), f' t * dirSine1D L m t) := by rw [hmul]
    _ = _ := by ring

lemma intervalIntegral_mul_dirCos1D_le {L M_df : ℝ} (hL : 0 < L) (hMdf : 0 ≤ M_df) (m : ℕ)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt f (f' t) t)
    (hf'_c : ContinuousOn f' (Set.uIcc (-L / 2) (L / 2)))
    (hdf_bd : ∀ t ∈ Set.Icc (-L / 2) (L / 2), |f' t| ≤ M_df) :
    |∫ t in (-L / 2)..(L / 2), f t * dirCos1D L m t| ≤
      Real.sqrt (2 / L) * (L ^ 2 / (Real.pi * ((m : ℝ) + 1))) * M_df := by
  rw [intervalIntegral_mul_dirCos1D_eq hL m hf hf'_c, abs_mul, abs_neg,
    abs_of_pos (by positivity)]
  have hbd : |∫ t in (-L / 2)..(L / 2), f' t * dirSine1D L m t| ≤
      Real.sqrt (2 / L) * M_df * L := by
    have hle : -L / 2 ≤ L / 2 := by linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L / 2) (b := L / 2)
      (f := fun t => f' t * dirSine1D L m t) (C := Real.sqrt (2 / L) * M_df) fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        rw [Real.norm_eq_abs, abs_mul]
        have hs : |dirSine1D L m t| ≤ Real.sqrt (2 / L) := by
          unfold dirSine1D
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (Real.sqrt_nonneg _)).trans_eq (mul_one _)
        calc |f' t| * |dirSine1D L m t|
            ≤ M_df * Real.sqrt (2 / L) :=
              mul_le_mul (hdf_bd t ⟨ht.1.le, ht.2⟩) hs (abs_nonneg _) hMdf
          _ = Real.sqrt (2 / L) * M_df := mul_comm _ _
    rw [Real.norm_eq_abs] at hint
    have hlen : |L / 2 - -L / 2| = L := by rw [show L / 2 - -L / 2 = L by ring, abs_of_pos hL]
    rwa [hlen] at hint
  calc L / (Real.pi * ((m : ℝ) + 1)) * |∫ t in (-L / 2)..(L / 2), f' t * dirSine1D L m t|
      ≤ L / (Real.pi * ((m : ℝ) + 1)) * (Real.sqrt (2 / L) * M_df * L) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

private lemma df_integral_boxSetND_eq_iterated {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : Continuous f) :
    (∫ x in boxSetND b3 L, f x) =
      ∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2), f (boxPoint b3 j u y) := by
  have h1 := integral_boxSetND_eq_iterated b3 hL j
    (f := fun x : R3 => (f x : ℂ)) (Complex.continuous_ofReal.comp hf)
  have hL_im : (∫ x in boxSetND b3 L, (f x : ℂ)) = ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) :=
    integral_ofReal
  have hR_im : (∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2), (f (boxPoint b3 j u y) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ u in (-L / 2)..(L / 2), f (boxPoint b3 j u y) : ℝ) : ℂ) := by
    have hinner : ∀ y : Fin 2 → ℝ,
        (∫ u in (-L / 2)..(L / 2), (f (boxPoint b3 j u y) : ℂ)) =
          ((∫ u in (-L / 2)..(L / 2), f (boxPoint b3 j u y) : ℝ) : ℂ) :=
      fun _ => intervalIntegral.integral_ofReal
    simp_rw [hinner]; exact integral_ofReal
  rw [hL_im, hR_im] at h1
  exact Complex.ofReal_injective h1

private lemma df_continuous_boxPoint_coord (j : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun u : ℝ => boxPoint b3 j u y) := by
  have heq : (fun u : ℝ => boxPoint b3 j u y) = fun u => boxPoint b3 j 0 y + u • b3 j :=
    funext fun u => boxPoint_eq_add_smul b3 j u y
  rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma df_continuous_boxPoint_pair (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) := by
  have heq : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) =
      fun p : (Fin 2 → ℝ) × ℝ =>
        WithLp.toLp 2 (fun i : Fin 3 => Fin.insertNth (α := fun _ => ℝ) j p.2 p.1 i) := by
    ext ⟨y, u⟩ i
    have h1 : (boxPoint b3 j u y) i = ⟪b3 i, boxPoint b3 j u y⟫_ℝ := (sl_inner_b3 i _).symm
    rw [h1]; unfold boxPoint; rw [boxCoordEquiv_inner]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases hi : i = j
  · subst hi; simpa [Fin.insertNth_apply_same] using continuous_snd
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
    have hr : (fun p : (Fin 2 → ℝ) × ℝ =>
        Fin.insertNth (α := fun _ => ℝ) j p.2 p.1 (j.succAbove r)) = fun p => p.1 r :=
      funext fun p => by simp [Fin.insertNth_apply_succAbove]
    rw [hr]; exact (continuous_apply r).comp continuous_fst

private lemma df_boxPoint_mem_closedBox3 {L : ℝ} (j : Fin 3) {u : ℝ} {y : Fin 2 → ℝ}
    (hu : u ∈ Set.Icc (-L / 2) (L / 2)) (hy : y ∈ boxCube 2 L) :
    boxPoint b3 j u y ∈ closedBox3 L := by
  refine ⟨fun i => boxPoint b3 j u y i, fun i _ => ?_, ?_⟩
  · dsimp only
    have hcoord : boxPoint b3 j u y i = ⟪b3 i, boxPoint b3 j u y⟫_ℝ := (sl_inner_b3 i _).symm
    rw [hcoord]
    by_cases hi : i = j
    · subst hi; rw [boxPoint_inner_same b3 i u y]; exact hu
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [boxPoint_inner_succAbove b3 j u y r]
      have hyr := hy r trivial; exact ⟨hyr.1.le, hyr.2⟩
  · ext i
    have h1 : (boxCoordEquiv b3 fun i => (boxPoint b3 j u y) i) i =
        ⟪b3 i, boxCoordEquiv b3 fun i => (boxPoint b3 j u y) i⟫_ℝ := (sl_inner_b3 i _).symm
    rw [h1, boxCoordEquiv_inner]

private lemma df_hasDerivAt_boxPoint {G : R3 → ℝ} (hG : ContDiff ℝ 1 G) (j : Fin 3)
    (y : Fin 2 → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => G (boxPoint b3 j t y)) (dirDerivR b3 j G (boxPoint b3 j u y)) u := by
  have hline : HasDerivAt (fun t : ℝ => boxPoint b3 j t y) (b3 j) u := by
    have heq : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
      funext fun t => boxPoint_eq_add_smul b3 j t y
    rw [heq]; simpa using ((hasDerivAt_id u).smul_const (b3 j)).const_add (boxPoint b3 j 0 y)
  exact ((hG.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt u hline

private lemma df_continuous_intervalIntegral_boxPoint {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {G : R3 → ℝ} (hG : Continuous G) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (fun y : Fin 2 → ℝ => ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 j u y) * ψ u) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  have hPhi_c : Continuous (fun p : (Fin 2 → ℝ) × ℝ => G (boxPoint b3 j p.2 p.1) * ψ p.2) :=
    (hG.comp (df_continuous_boxPoint_pair j)).mul (hψ.comp continuous_snd)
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

/-- **Exact 3D Box Cosine-to-Sine IBP along Coordinate `1`:**
`∫_{Q_L} (∂₁ G)(x) s_p(x 1) g₂(x 2) = -(π (p + 1) / L) * ∫_{Q_L} G(x) c_p(x 1) g₂(x 2)`. -/
lemma boxIntegral_dirDeriv1_mul_dirSine1D_eq {L : ℝ} (hL : 0 < L)
    {G : R3 → ℝ} (hG : ContDiff ℝ 1 G) {g₂ : ℝ → ℝ} (hg₂ : Continuous g₂) (p : ℕ) :
    (∫ x in boxSetND b3 L, dirDerivR b3 1 G x * dirSine1D L p (x 1) * g₂ (x 2)) =
      -(Real.pi * ((p : ℝ) + 1) / L) *
        (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) * g₂ (x 2)) := by
  have hd_c : Continuous (dirDerivR b3 1 G) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hG.continuous_fderiv (by norm_num))
  have hfc1 : Continuous (fun x : R3 => dirDerivR b3 1 G x * dirSine1D L p (x 1) * g₂ (x 2)) :=
    (hd_c.mul ((dirSine1D_contDiff L p).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hg₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hfc2 : Continuous (fun x : R3 => G x * dirCos1D L p (x 1) * g₂ (x 2)) :=
    (hG.continuous.mul ((contDiff_dirCos1D L p).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hg₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  rw [df_integral_boxSetND_eq_iterated hL 1 hfc1, df_integral_boxSetND_eq_iterated hL 1 hfc2,
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hc1 : ∀ u : ℝ, (boxPoint b3 1 u y) 1 = u := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 1 u y
  have hc2 : ∀ u : ℝ, (boxPoint b3 1 u y) 2 = y 1 := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 1 u y 1
  have hL1 : (∫ u in (-L / 2)..(L / 2),
      dirDerivR b3 1 G (boxPoint b3 1 u y) * dirSine1D L p ((boxPoint b3 1 u y) 1) *
        g₂ ((boxPoint b3 1 u y) 2)) =
      g₂ (y 1) * (∫ u in (-L / 2)..(L / 2),
        dirDerivR b3 1 G (boxPoint b3 1 u y) * dirSine1D L p u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [hc1 u, hc2 u]; ring
  have hR1 : (∫ u in (-L / 2)..(L / 2),
      G (boxPoint b3 1 u y) * dirCos1D L p ((boxPoint b3 1 u y) 1) *
        g₂ ((boxPoint b3 1 u y) 2)) =
      g₂ (y 1) * (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirCos1D L p u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [hc1 u, hc2 u]; ring
  rw [hL1, hR1]
  have hibp := intervalIntegral_mul_dirCos1D_eq hL p
    (fun u _ => df_hasDerivAt_boxPoint hG 1 y u)
    (hd_c.comp (df_continuous_boxPoint_coord 1 y)).continuousOn
  rw [hibp]
  have hω_ne : Real.pi * ((p : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hL.ne', hω_ne]

/-- **Exact 3D Box Cosine-to-Sine IBP along Coordinate `2`:**
`∫_{Q_L} (∂₂ G)(x) g₁(x 1) s_q(x 2) = -(π (q + 1) / L) * ∫_{Q_L} G(x) g₁(x 1) c_q(x 2)`. -/
lemma boxIntegral_dirDeriv2_mul_dirSine1D_eq {L : ℝ} (hL : 0 < L)
    {G : R3 → ℝ} (hG : ContDiff ℝ 1 G) {g₁ : ℝ → ℝ} (hg₁ : Continuous g₁) (q : ℕ) :
    (∫ x in boxSetND b3 L, dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L q (x 2)) =
      -(Real.pi * ((q : ℝ) + 1) / L) *
        (∫ x in boxSetND b3 L, G x * g₁ (x 1) * dirCos1D L q (x 2)) := by
  have hd_c : Continuous (dirDerivR b3 2 G) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hG.continuous_fderiv (by norm_num))
  have hfc1 : Continuous (fun x : R3 => dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L q (x 2)) :=
    (hd_c.mul (hg₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L q).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hfc2 : Continuous (fun x : R3 => G x * g₁ (x 1) * dirCos1D L q (x 2)) :=
    (hG.continuous.mul (hg₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((contDiff_dirCos1D L q).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  rw [df_integral_boxSetND_eq_iterated hL 2 hfc1, df_integral_boxSetND_eq_iterated hL 2 hfc2,
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hc2 : ∀ u : ℝ, (boxPoint b3 2 u y) 2 = u := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 2 u y
  have hc1 : ∀ u : ℝ, (boxPoint b3 2 u y) 1 = y 1 := fun u => by
    have h1 : (Fin.succAbove (2 : Fin 3) (1 : Fin 2)) = (1 : Fin 3) := by decide
    rw [← h1]
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 2 u y 1
  have hL1 : (∫ u in (-L / 2)..(L / 2),
      dirDerivR b3 2 G (boxPoint b3 2 u y) * g₁ ((boxPoint b3 2 u y) 1) *
        dirSine1D L q ((boxPoint b3 2 u y) 2)) =
      g₁ (y 1) * (∫ u in (-L / 2)..(L / 2),
        dirDerivR b3 2 G (boxPoint b3 2 u y) * dirSine1D L q u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [hc1 u, hc2 u]; ring
  have hR1 : (∫ u in (-L / 2)..(L / 2),
      G (boxPoint b3 2 u y) * g₁ ((boxPoint b3 2 u y) 1) *
        dirCos1D L q ((boxPoint b3 2 u y) 2)) =
      g₁ (y 1) * (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirCos1D L q u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [hc1 u, hc2 u]; ring
  rw [hL1, hR1]
  have hibp := intervalIntegral_mul_dirCos1D_eq hL q
    (fun u _ => df_hasDerivAt_boxPoint hG 2 y u)
    (hd_c.comp (df_continuous_boxPoint_coord 2 y)).continuousOn
  rw [hibp]
  have hω_ne : Real.pi * ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hL.ne', hω_ne]

/-- General 3D box Dirichlet-sine IBP along coordinate `1` with arbitrary continuous `g₂(x 2)`
bounded by `√(2 / L)` (covers `dirSine1D`, `dirCos1D`, and `const (√(2 / L))`). -/
lemma boxIntegral_mul_dirSine1D_coord1_gen_le {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_bd : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    {g₂ : ℝ → ℝ} (hg₂ : Continuous g₂) (hg₂_bd : ∀ t, |g₂ t| ≤ Real.sqrt (2 / L)) (j₁ : ℕ) :
    |∫ x in boxSetND b3 L, G x * dirSine1D L j₁ (x 1) * g₂ (x 2)| ≤
      (2 * L ^ 2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by
  have hfc : Continuous (fun x : R3 => G x * dirSine1D L j₁ (x 1) * g₂ (x 2)) :=
    (hG.continuous.mul ((dirSine1D_contDiff L j₁).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hg₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  rw [df_integral_boxSetND_eq_iterated hL 1 hfc]
  have hslice_eq : ∀ y : Fin 2 → ℝ,
      (∫ u in (-L / 2)..(L / 2),
        G (boxPoint b3 1 u y) * dirSine1D L j₁ ((boxPoint b3 1 u y) 1) *
          g₂ ((boxPoint b3 1 u y) 2)) =
      g₂ (y 1) * (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u) := fun y => by
    have hc1 : ∀ u : ℝ, (boxPoint b3 1 u y) 1 = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 1 u y
    have hc2 : ∀ u : ℝ, (boxPoint b3 1 u y) 2 = y 1 := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 1 u y 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [hc1 u, hc2 u]; ring
  simp_rw [hslice_eq]
  have hslice_bd : ∀ y ∈ boxCube 2 L,
      |g₂ (y 1) * ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u| ≤
      (2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG) := fun y hy => by
    rw [abs_mul]
    have hd_c : Continuous (dirDerivR b3 1 G) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hG.continuous_fderiv (by norm_num))
    have hibp := intervalIntegral_mul_dirSine1D_le hL hMG hMdG j₁
      (fun u _ => df_hasDerivAt_boxPoint hG 1 y u)
      (hd_c.comp (df_continuous_boxPoint_coord 1 y)).continuousOn
      (fun u hu => hG_bd _ (df_boxPoint_mem_closedBox3 1 hu hy))
      (fun u hu => hdG_bd _ (df_boxPoint_mem_closedBox3 1 hu hy))
    have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc |g₂ (y 1)| * |∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u|
        ≤ Real.sqrt (2 / L) *
            (Real.sqrt (2 / L) * (L / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG)) :=
          mul_le_mul (hg₂_bd (y 1)) hibp (abs_nonneg _) (Real.sqrt_nonneg _)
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
  have hint_c := df_continuous_intervalIntegral_boxPoint hL 1 hG.continuous
    (dirSine1D_contDiff L j₁).continuous
  have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
      |g₂ (y 1) * ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 1 u y) * dirSine1D L j₁ u|)
      (boxCube 2 L) volume :=
    (((hg₂.comp (continuous_apply 1)).mul hint_c).abs.continuousOn.integrableOn_compact
      hK2).mono_set hsub2
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ =>
      (2 / (Real.pi * ((j₁ : ℝ) + 1))) * (2 * M_G + L * M_dG)) (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on hL_int hconst_i (measurableSet_boxCube 2 L) hslice_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- General 3D box Dirichlet-sine IBP along coordinate `2` with arbitrary continuous `g₁(x 1)`
bounded by `√(2 / L)`. -/
lemma boxIntegral_mul_dirSine1D_coord2_gen_le {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_bd : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {g₁ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₁_bd : ∀ t, |g₁ t| ≤ Real.sqrt (2 / L)) (j₂ : ℕ) :
    |∫ x in boxSetND b3 L, G x * g₁ (x 1) * dirSine1D L j₂ (x 2)| ≤
      (2 * L ^ 2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := by
  have hfc : Continuous (fun x : R3 => G x * g₁ (x 1) * dirSine1D L j₂ (x 2)) :=
    (hG.continuous.mul (hg₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L j₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  rw [df_integral_boxSetND_eq_iterated hL 2 hfc]
  have hslice_eq : ∀ y : Fin 2 → ℝ,
      (∫ u in (-L / 2)..(L / 2),
        G (boxPoint b3 2 u y) * g₁ ((boxPoint b3 2 u y) 1) *
          dirSine1D L j₂ ((boxPoint b3 2 u y) 2)) =
      g₁ (y 1) * (∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u) := fun y => by
    have hc2 : ∀ u : ℝ, (boxPoint b3 2 u y) 2 = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 2 u y
    have hc1 : ∀ u : ℝ, (boxPoint b3 2 u y) 1 = y 1 := fun u => by
      have h1 : (Fin.succAbove (2 : Fin 3) (1 : Fin 2)) = (1 : Fin 3) := by decide
      rw [← h1]
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 2 u y 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [hc1 u, hc2 u]; ring
  simp_rw [hslice_eq]
  have hslice_bd : ∀ y ∈ boxCube 2 L,
      |g₁ (y 1) * ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u| ≤
      (2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG) := fun y hy => by
    rw [abs_mul]
    have hd_c : Continuous (dirDerivR b3 2 G) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hG.continuous_fderiv (by norm_num))
    have hibp := intervalIntegral_mul_dirSine1D_le hL hMG hMdG j₂
      (fun u _ => df_hasDerivAt_boxPoint hG 2 y u)
      (hd_c.comp (df_continuous_boxPoint_coord 2 y)).continuousOn
      (fun u hu => hG_bd _ (df_boxPoint_mem_closedBox3 2 hu hy))
      (fun u hu => hdG_bd _ (df_boxPoint_mem_closedBox3 2 hu hy))
    have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    calc |g₁ (y 1)| * |∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u|
        ≤ Real.sqrt (2 / L) *
            (Real.sqrt (2 / L) * (L / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG)) :=
          mul_le_mul (hg₁_bd (y 1)) hibp (abs_nonneg _) (Real.sqrt_nonneg _)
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
  have hint_c := df_continuous_intervalIntegral_boxPoint hL 2 hG.continuous
    (dirSine1D_contDiff L j₂).continuous
  have hL_int : IntegrableOn (fun y : Fin 2 → ℝ =>
      |g₁ (y 1) * ∫ u in (-L / 2)..(L / 2), G (boxPoint b3 2 u y) * dirSine1D L j₂ u|)
      (boxCube 2 L) volume :=
    (((hg₁.comp (continuous_apply 1)).mul hint_c).abs.continuousOn.integrableOn_compact
      hK2).mono_set hsub2
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ =>
      (2 / (Real.pi * ((j₂ : ℝ) + 1))) * (2 * M_G + L * M_dG)) (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on hL_int hconst_i (measurableSet_boxCube 2 L) hslice_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- General 3D box cosine IBP along coordinate `1` with arbitrary continuous `g₂(x 2)` bounded
by `√(2 / L)` (ZERO boundary terms, requires ONLY `ContDiff ℝ 1 G`). -/
lemma boxIntegral_mul_dirCos1D_coord1_gen_le {L M_dG : ℝ} (hL : 0 < L)
    (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hdG_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    {g₂ : ℝ → ℝ} (hg₂ : Continuous g₂) (hg₂_bd : ∀ t, |g₂ t| ≤ Real.sqrt (2 / L)) (j₁ : ℕ) :
    |∫ x in boxSetND b3 L, G x * dirCos1D L j₁ (x 1) * g₂ (x 2)| ≤
      (2 * L ^ 3 / (Real.pi * ((j₁ : ℝ) + 1))) * M_dG := by
  have heq := boxIntegral_dirDeriv1_mul_dirSine1D_eq hL hG hg₂ j₁
  have hsolve : (∫ x in boxSetND b3 L, G x * dirCos1D L j₁ (x 1) * g₂ (x 2)) =
      -(L / (Real.pi * ((j₁ : ℝ) + 1))) *
        (∫ x in boxSetND b3 L, dirDerivR b3 1 G x * dirSine1D L j₁ (x 1) * g₂ (x 2)) := by
    rw [heq]; field_simp [hL.ne', (by positivity : Real.pi * ((j₁ : ℝ) + 1) ≠ 0)]
  rw [hsolve, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have hd_c : Continuous (dirDerivR b3 1 G) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 1)).continuous.comp (hG.continuous_fderiv (by norm_num))
  have hfc : Continuous (fun x : R3 => dirDerivR b3 1 G x * dirSine1D L j₁ (x 1) * g₂ (x 2)) :=
    (hd_c.mul ((dirSine1D_contDiff L j₁).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hg₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hbox : |∫ x in boxSetND b3 L, dirDerivR b3 1 G x * dirSine1D L j₁ (x 1) * g₂ (x 2)| ≤
      (2 * L ^ 2) * M_dG := by
    have hi1 : IntegrableOn
        (fun x : R3 => |dirDerivR b3 1 G x * dirSine1D L j₁ (x 1) * g₂ (x 2)|)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L hfc.abs
    have hi2 : IntegrableOn (fun _ : R3 => (2 / L) * M_dG) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L continuous_const
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
    · rw [abs_mul, abs_mul]
      have hs : |dirSine1D L j₁ (x 1)| ≤ Real.sqrt (2 / L) := by
        unfold dirSine1D
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (Real.sqrt_nonneg _)).trans_eq (mul_one _)
      calc |dirDerivR b3 1 G x| * |dirSine1D L j₁ (x 1)| * |g₂ (x 2)|
          ≤ M_dG * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul (hdG_bd x (boxSetND_subset_closedBox3 L hx)) hs
              (abs_nonneg _) hMdG) (hg₂_bd (x 2)) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * M_dG := by ring
        _ = (2 / L) * M_dG := by rw [hsq2L]
    · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
      field_simp [hL.ne']
  calc L / (Real.pi * ((j₁ : ℝ) + 1)) *
        |∫ x in boxSetND b3 L, dirDerivR b3 1 G x * dirSine1D L j₁ (x 1) * g₂ (x 2)|
      ≤ L / (Real.pi * ((j₁ : ℝ) + 1)) * ((2 * L ^ 2) * M_dG) :=
        mul_le_mul_of_nonneg_left hbox (by positivity)
    _ = _ := by ring

/-- General 3D box cosine IBP along coordinate `2` with arbitrary continuous `g₁(x 1)` bounded
by `√(2 / L)`. -/
lemma boxIntegral_mul_dirCos1D_coord2_gen_le {L M_dG : ℝ} (hL : 0 < L)
    (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hdG_bd : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {g₁ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₁_bd : ∀ t, |g₁ t| ≤ Real.sqrt (2 / L)) (j₂ : ℕ) :
    |∫ x in boxSetND b3 L, G x * g₁ (x 1) * dirCos1D L j₂ (x 2)| ≤
      (2 * L ^ 3 / (Real.pi * ((j₂ : ℝ) + 1))) * M_dG := by
  have heq := boxIntegral_dirDeriv2_mul_dirSine1D_eq hL hG hg₁ j₂
  have hsolve : (∫ x in boxSetND b3 L, G x * g₁ (x 1) * dirCos1D L j₂ (x 2)) =
      -(L / (Real.pi * ((j₂ : ℝ) + 1))) *
        (∫ x in boxSetND b3 L, dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L j₂ (x 2)) := by
    rw [heq]; field_simp [hL.ne', (by positivity : Real.pi * ((j₂ : ℝ) + 1) ≠ 0)]
  rw [hsolve, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have hd_c : Continuous (dirDerivR b3 2 G) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hG.continuous_fderiv (by norm_num))
  have hfc : Continuous (fun x : R3 => dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L j₂ (x 2)) :=
    (hd_c.mul (hg₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((dirSine1D_contDiff L j₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hbox : |∫ x in boxSetND b3 L, dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L j₂ (x 2)| ≤
      (2 * L ^ 2) * M_dG := by
    have hi1 : IntegrableOn
        (fun x : R3 => |dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L j₂ (x 2)|)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L hfc.abs
    have hi2 : IntegrableOn (fun _ : R3 => (2 / L) * M_dG) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L continuous_const
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
    · rw [abs_mul, abs_mul]
      have hs : |dirSine1D L j₂ (x 2)| ≤ Real.sqrt (2 / L) := by
        unfold dirSine1D
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (Real.sqrt_nonneg _)).trans_eq (mul_one _)
      calc |dirDerivR b3 2 G x| * |g₁ (x 1)| * |dirSine1D L j₂ (x 2)|
          ≤ M_dG * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul (hdG_bd x (boxSetND_subset_closedBox3 L hx)) (hg₁_bd (x 1))
              (abs_nonneg _) hMdG) hs (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * M_dG := by ring
        _ = (2 / L) * M_dG := by rw [hsq2L]
    · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
      field_simp [hL.ne']
  calc L / (Real.pi * ((j₂ : ℝ) + 1)) *
        |∫ x in boxSetND b3 L, dirDerivR b3 2 G x * g₁ (x 1) * dirSine1D L j₂ (x 2)|
      ≤ L / (Real.pi * ((j₂ : ℝ) + 1)) * ((2 * L ^ 2) * M_dG) :=
        mul_le_mul_of_nonneg_left hbox (by positivity)
    _ = _ := by ring

private lemma df_int_exp_neg_le {L a : ℝ} (_hL : 0 < L) (ha : 0 < a) :
    ∫ s in (0 : ℝ)..L, Real.exp (-a * s) ≤ 1 / a := by
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    exact (((Real.hasDerivAt_exp _).comp s h1).neg.div_const a).congr_deriv
      (by field_simp [ha.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)]
  rw [mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-a * L) / a := div_pos (Real.exp_pos _) ha
  have heq : -Real.exp (-a * L) / a - -(1 : ℝ) / a = 1 / a - Real.exp (-a * L) / a := by ring
  linarith

private lemma df_int_exp_rev_le {L a : ℝ} (_hL : 0 < L) (ha : 0 < a) :
    ∫ s in (0 : ℝ)..L, Real.exp (-a * (L - s)) ≤ 1 / a := by
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => Real.exp (-a * (L - t)) / a) (Real.exp (-a * (L - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => -a * (L - t)) a s :=
      (((hasDerivAt_id s).const_sub L).const_mul (-a)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp s h1).div_const a).congr_deriv (by field_simp [ha.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).intervalIntegrable 0 L)]
  rw [sub_self, mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-a * (L - 0)) / a := div_pos (Real.exp_pos _) ha
  linarith

private lemma df_abs_exp_sub_exp_le {L d r R s : ℝ} (_hL : 0 < L) (hR : 0 ≤ R)
    (hd : d ≤ R) (hr : r ≤ R) (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    |Real.exp (d * s) - Real.exp (r * s)| ≤ L * Real.exp (R * L) * |d - r| := by
  have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Iic (R * L)) (f := Real.exp) (f' := Real.exp) (C := Real.exp (R * L))
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hx)
    (convex_Iic (R * L))
    (show r * s ≤ R * L by nlinarith)
    (show d * s ≤ R * L by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hseg
  have hmul : |d * s - r * s| = s * |d - r| := by
    rw [show d * s - r * s = s * (d - r) by ring, abs_mul, abs_of_nonneg hs0]
  rw [hmul] at hseg
  exact hseg.trans (by
    calc Real.exp (R * L) * (s * |d - r|)
        = s * Real.exp (R * L) * |d - r| := by ring
      _ ≤ L * Real.exp (R * L) * |d - r| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsL (Real.exp_pos _).le) (abs_nonneg _))

/-- **General Two-Frequency `x 0` Value-Kernel `L¹(0, L)` Bound (`lam1, lam2 ≤ lam0`):**
`∫_0^L |8 exp(-lam0 L) sinh(lam1 s) sinh(lam2 s) sinh(lam0 (L - s)) - exp(r s)| ds`
`≤ L² exp(R L) |lam1 + lam2 - lam0 - r| + 1 / lam1 + 1 / lam2 + (1 + exp(R L) / 2) / lam0`. -/
lemma integral_abs_twoFreq_sinh_kernel_sub_exp_le {lam1 lam2 lam0 L r R : ℝ}
    (hL : 0 < L) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam0 : 0 < lam0)
    (h10 : lam1 ≤ lam0) (h20 : lam2 ≤ lam0) (hR : 0 ≤ R) (hr : r ≤ R)
    (hd : lam1 + lam2 - lam0 ≤ R) :
    ∫ s in (0 : ℝ)..L,
        |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
          Real.sinh (lam0 * (L - s)) - Real.exp (r * s)| ≤
      L ^ 2 * Real.exp (R * L) * |lam1 + lam2 - lam0 - r| +
        1 / lam1 + 1 / lam2 + (1 + Real.exp (R * L) / 2) / lam0 := by
  set d : ℝ := lam1 + lam2 - lam0
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) L,
      |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
          Real.sinh (lam0 * (L - s)) - Real.exp (r * s)| ≤
        L * Real.exp (R * L) * |d - r| + Real.exp (-lam2 * s) + Real.exp (-lam1 * s) +
          Real.exp (-lam0 * s) + Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) := by
    intro s hs
    have halg : 8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s)) - Real.exp (d * s) =
        -Real.exp (-(lam0 + lam2 - lam1) * s) - Real.exp (-(lam0 + lam1 - lam2) * s) +
          Real.exp (-(lam0 + lam1 + lam2) * s) -
          (4 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s)) * Real.exp (lam0 * (s - 2 * L)) := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq]
      have h1 : Real.exp (-(lam0 + lam2 - lam1) * s) =
          Real.exp (lam1 * s) * Real.exp (-(lam2 * s)) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(lam0 + lam1 - lam2) * s) =
          Real.exp (-(lam1 * s)) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(lam0 + lam1 + lam2) * s) =
          Real.exp (-(lam1 * s)) * Real.exp (-(lam2 * s)) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (d * s) =
          Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [d]; ring
      have h5 : Real.exp (-lam0 * L) * Real.exp (lam0 * (L - s)) = Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : Real.exp (-lam0 * L) * Real.exp (-(lam0 * (L - s))) =
          Real.exp (lam0 * (s - 2 * L)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, h3, h4]
      calc 8 * Real.exp (-lam0 * L) * ((Real.exp (lam1 * s) - Real.exp (-(lam1 * s))) / 2) *
              ((Real.exp (lam2 * s) - Real.exp (-(lam2 * s))) / 2) *
              ((Real.exp (lam0 * (L - s)) - Real.exp (-(lam0 * (L - s)))) / 2) -
              Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s))
          = (Real.exp (lam1 * s) - Real.exp (-(lam1 * s))) *
              (Real.exp (lam2 * s) - Real.exp (-(lam2 * s))) *
              (Real.exp (-lam0 * L) * Real.exp (lam0 * (L - s)) -
                Real.exp (-lam0 * L) * Real.exp (-(lam0 * (L - s)))) -
              Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)) := by ring
        _ = (Real.exp (lam1 * s) - Real.exp (-(lam1 * s))) *
              (Real.exp (lam2 * s) - Real.exp (-(lam2 * s))) *
              (Real.exp (-(lam0 * s)) - Real.exp (lam0 * (s - 2 * L))) -
              Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)) := by
              rw [h5, h6]
        _ = _ := by ring
    have ht1 : Real.exp (-(lam0 + lam2 - lam1) * s) ≤ Real.exp (-lam2 * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have ht2 : Real.exp (-(lam0 + lam1 - lam2) * s) ≤ Real.exp (-lam1 * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have ht3 : Real.exp (-(lam0 + lam1 + lam2) * s) ≤ Real.exp (-lam0 * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have ht4 : |4 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.exp (lam0 * (s - 2 * L))| ≤ Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) := by
      have hsh1_nn : 0 ≤ Real.sinh (lam1 * s) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hlam1.le hs.1)
      have hsh2_nn : 0 ≤ Real.sinh (lam2 * s) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hlam2.le hs.1)
      have hsh1_le : 2 * Real.sinh (lam1 * s) ≤ Real.exp (lam1 * s) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam1 * s))]
      have hsh2_le : 2 * Real.sinh (lam2 * s) ≤ Real.exp (lam2 * s) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam2 * s))]
      rw [abs_of_nonneg (by positivity)]
      have hprod : 4 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) ≤
          Real.exp (lam1 * s) * Real.exp (lam2 * s) := by
        have := mul_le_mul hsh1_le hsh2_le (by positivity) (Real.exp_pos _).le
        linarith
      calc 4 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.exp (lam0 * (s - 2 * L))
          ≤ Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (lam0 * (s - 2 * L)) :=
            mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
        _ = Real.exp (d * s) * Real.exp (-(2 * lam0) * (L - s)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [d]; ring
        _ ≤ Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
              (Real.exp_pos _).le
    have hker : |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s)) - Real.exp (d * s)| ≤
        Real.exp (-lam2 * s) + Real.exp (-lam1 * s) + Real.exp (-lam0 * s) +
          Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) := by
      rw [halg]
      have htri := abs_sub
        (-Real.exp (-(lam0 + lam2 - lam1) * s) - Real.exp (-(lam0 + lam1 - lam2) * s) +
          Real.exp (-(lam0 + lam1 + lam2) * s))
        (4 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.exp (lam0 * (s - 2 * L)))
      have htri2 := abs_add_le
        (-Real.exp (-(lam0 + lam2 - lam1) * s) - Real.exp (-(lam0 + lam1 - lam2) * s))
        (Real.exp (-(lam0 + lam1 + lam2) * s))
      have htri3 := abs_sub
        (-Real.exp (-(lam0 + lam2 - lam1) * s)) (Real.exp (-(lam0 + lam1 - lam2) * s))
      rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at htri3
      rw [abs_of_pos (Real.exp_pos _)] at htri2
      linarith
    have hexp := df_abs_exp_sub_exp_le hL hR hd hr hs.1 hs.2
    have hsplit : 8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s)) - Real.exp (r * s) =
        (8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
          Real.sinh (lam0 * (L - s)) - Real.exp (d * s)) +
        (Real.exp (d * s) - Real.exp (r * s)) := by ring
    rw [hsplit]
    linarith [abs_add_le
      (8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s)) - Real.exp (d * s))
      (Real.exp (d * s) - Real.exp (r * s))]
  have hc_lhs : Continuous (fun s : ℝ =>
      |8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s)) - Real.exp (r * s)|) := by
    fun_prop
  have hc_e2 : Continuous (fun s : ℝ => Real.exp (-lam2 * s)) := by fun_prop
  have hc_e1 : Continuous (fun s : ℝ => Real.exp (-lam1 * s)) := by fun_prop
  have hc_e0 : Continuous (fun s : ℝ => Real.exp (-lam0 * s)) := by fun_prop
  have hc_er : Continuous (fun s : ℝ => Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s))) := by
    fun_prop
  have hc_rhs : Continuous (fun s : ℝ =>
      L * Real.exp (R * L) * |d - r| + Real.exp (-lam2 * s) + Real.exp (-lam1 * s) +
        Real.exp (-lam0 * s) + Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s))) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on hL.le
    (hc_lhs.intervalIntegrable (μ := volume) 0 L)
    (hc_rhs.intervalIntegrable (μ := volume) 0 L) hpt
  refine hmono.trans ?_
  have hc0 : Continuous (fun _ : ℝ => L * Real.exp (R * L) * |d - r|) := continuous_const
  have hc01 : Continuous (fun s : ℝ => L * Real.exp (R * L) * |d - r| + Real.exp (-lam2 * s)) :=
    hc0.add hc_e2
  have hc012 : Continuous (fun s : ℝ =>
      L * Real.exp (R * L) * |d - r| + Real.exp (-lam2 * s) + Real.exp (-lam1 * s)) :=
    hc01.add hc_e1
  have hc0123 : Continuous (fun s : ℝ =>
      L * Real.exp (R * L) * |d - r| + Real.exp (-lam2 * s) + Real.exp (-lam1 * s) +
        Real.exp (-lam0 * s)) := hc012.add hc_e0
  rw [intervalIntegral.integral_add (hc0123.intervalIntegrable (μ := volume) 0 L)
      (hc_er.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_add (hc012.intervalIntegrable (μ := volume) 0 L)
      (hc_e0.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_add (hc01.intervalIntegrable (μ := volume) 0 L)
      (hc_e1.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_add (hc0.intervalIntegrable (μ := volume) 0 L)
      (hc_e2.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul]
  have hi2 := df_int_exp_neg_le hL hlam2
  have hi1 := df_int_exp_neg_le hL hlam1
  have hi0 := df_int_exp_neg_le hL hlam0
  have hir := df_int_exp_rev_le hL (by positivity : 0 < 2 * lam0)
  have hir' : Real.exp (R * L) * ∫ s in (0 : ℝ)..L, Real.exp (-(2 * lam0) * (L - s)) ≤
      Real.exp (R * L) * (1 / (2 * lam0)) :=
    mul_le_mul_of_nonneg_left hir (Real.exp_pos _).le
  have hrew : Real.exp (R * L) * (1 / (2 * lam0)) = (Real.exp (R * L) / 2) / lam0 := by ring
  have hrew2 : 1 / lam0 + (Real.exp (R * L) / 2) / lam0 = (1 + Real.exp (R * L) / 2) / lam0 := by
    ring
  have hrew3 : L * (L * Real.exp (R * L) * |d - r|) = L ^ 2 * Real.exp (R * L) * |d - r| := by ring
  linarith

/-- **General Two-Frequency `x 0` Derivative-Kernel `L¹(0, L)` Bound (`lam1, lam2 ≤ lam0`):**
`∫_0^L |8 exp(-lam0 L) (lam1 cosh(lam1 s) sinh(lam2 s) + lam2 sinh(lam1 s) cosh(lam2 s))`
`  * sinh(lam0 (L - s)) - (lam1 + lam2) exp(r s)| ds`
`≤ (lam1 + lam2) L² exp(R L) |lam1 + lam2 - lam0 - r| + (lam1 + lam2)(1/lam1 + 1/lam2 + 1/lam0)`
`  + 2 exp(R L)`. -/
lemma integral_abs_twoFreq_deriv_kernel_sub_exp_le {lam1 lam2 lam0 L r R : ℝ}
    (hL : 0 < L) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam0 : 0 < lam0)
    (h10 : lam1 ≤ lam0) (h20 : lam2 ≤ lam0) (hR : 0 ≤ R) (hr : r ≤ R)
    (hd : lam1 + lam2 - lam0 ≤ R) :
    ∫ s in (0 : ℝ)..L,
        |8 * Real.exp (-lam0 * L) *
          (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
          Real.sinh (lam0 * (L - s)) - (lam1 + lam2) * Real.exp (r * s)| ≤
      (lam1 + lam2) * L ^ 2 * Real.exp (R * L) * |lam1 + lam2 - lam0 - r| +
        (lam1 + lam2) * (1 / lam1 + 1 / lam2 + 1 / lam0) + 2 * Real.exp (R * L) := by
  set d : ℝ := lam1 + lam2 - lam0
  set S12 : ℝ := lam1 + lam2
  have hS12_pos : 0 < S12 := by dsimp only [S12]; positivity
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) L,
      |8 * Real.exp (-lam0 * L) *
          (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
          Real.sinh (lam0 * (L - s)) - S12 * Real.exp (r * s)| ≤
        S12 * L * Real.exp (R * L) * |d - r| + S12 * Real.exp (-lam2 * s) +
          S12 * Real.exp (-lam1 * s) + S12 * Real.exp (-lam0 * s) +
          2 * S12 * Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) := by
    intro s hs
    have halg : 8 * Real.exp (-lam0 * L) *
        (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
        Real.sinh (lam0 * (L - s)) - S12 * Real.exp (d * s) =
        (lam2 - lam1) * Real.exp (-(lam0 + lam2 - lam1) * s) +
          (lam1 - lam2) * Real.exp (-(lam0 + lam1 - lam2) * s) -
          S12 * Real.exp (-(lam0 + lam1 + lam2) * s) -
          (4 * (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s))) *
            Real.exp (lam0 * (s - 2 * L)) := by
      simp_rw [Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (-(lam0 + lam2 - lam1) * s) =
          Real.exp (lam1 * s) * Real.exp (-(lam2 * s)) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(lam0 + lam1 - lam2) * s) =
          Real.exp (-(lam1 * s)) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(lam0 + lam1 + lam2) * s) =
          Real.exp (-(lam1 * s)) * Real.exp (-(lam2 * s)) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (d * s) =
          Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [d]; ring
      have h5 : Real.exp (-lam0 * L) * Real.exp (lam0 * (L - s)) = Real.exp (-(lam0 * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h6 : Real.exp (-lam0 * L) * Real.exp (-(lam0 * (L - s))) =
          Real.exp (lam0 * (s - 2 * L)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, h3, h4]
      set F := lam1 * ((Real.exp (lam1 * s) + Real.exp (-(lam1 * s))) / 2) *
          ((Real.exp (lam2 * s) - Real.exp (-(lam2 * s))) / 2) +
        lam2 * ((Real.exp (lam1 * s) - Real.exp (-(lam1 * s))) / 2) *
          ((Real.exp (lam2 * s) + Real.exp (-(lam2 * s))) / 2)
      calc 8 * Real.exp (-lam0 * L) * F *
              ((Real.exp (lam0 * (L - s)) - Real.exp (-(lam0 * (L - s)))) / 2) -
              S12 * (Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s)))
          = (4 * F) * (Real.exp (-lam0 * L) * Real.exp (lam0 * (L - s)) -
                Real.exp (-lam0 * L) * Real.exp (-(lam0 * (L - s)))) -
              S12 * (Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s))) := by
              ring
        _ = (4 * F) * (Real.exp (-(lam0 * s)) - Real.exp (lam0 * (s - 2 * L))) -
              S12 * (Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (-(lam0 * s))) := by
              rw [h5, h6]
        _ = _ := by dsimp only [F, S12]; ring
    have hdiff_le : |lam1 - lam2| ≤ S12 := by
      rw [abs_le]; dsimp only [S12]; constructor <;> linarith
    have hdiff2_le : |lam2 - lam1| ≤ S12 := by
      rw [abs_le]; dsimp only [S12]; constructor <;> linarith
    have ht1 : |(lam2 - lam1) * Real.exp (-(lam0 + lam2 - lam1) * s)| ≤
        S12 * Real.exp (-lam2 * s) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hdiff2_le (Real.exp_le_exp.mpr (by nlinarith [hs.1]))
        (Real.exp_pos _).le hS12_pos.le
    have ht2 : |(lam1 - lam2) * Real.exp (-(lam0 + lam1 - lam2) * s)| ≤
        S12 * Real.exp (-lam1 * s) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hdiff_le (Real.exp_le_exp.mpr (by nlinarith [hs.1]))
        (Real.exp_pos _).le hS12_pos.le
    have ht3 : |S12 * Real.exp (-(lam0 + lam1 + lam2) * s)| ≤ S12 * Real.exp (-lam0 * s) := by
      rw [abs_mul, abs_of_pos hS12_pos, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hS12_pos.le
    have ht4 : |4 * (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
          Real.exp (lam0 * (s - 2 * L))| ≤
        2 * S12 * Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) := by
      have hsh1_nn : 0 ≤ Real.sinh (lam1 * s) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hlam1.le hs.1)
      have hsh2_nn : 0 ≤ Real.sinh (lam2 * s) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hlam2.le hs.1)
      have hch1_pos : 0 < Real.cosh (lam1 * s) := Real.cosh_pos _
      have hch2_pos : 0 < Real.cosh (lam2 * s) := Real.cosh_pos _
      have hch1_le : Real.cosh (lam1 * s) ≤ Real.exp (lam1 * s) := by
        rw [Real.cosh_eq]
        have := Real.exp_le_exp.mpr (show -(lam1 * s) ≤ lam1 * s by nlinarith [hs.1])
        linarith
      have hch2_le : Real.cosh (lam2 * s) ≤ Real.exp (lam2 * s) := by
        rw [Real.cosh_eq]
        have := Real.exp_le_exp.mpr (show -(lam2 * s) ≤ lam2 * s by nlinarith [hs.1])
        linarith
      have hsh1_le : 2 * Real.sinh (lam1 * s) ≤ Real.exp (lam1 * s) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam1 * s))]
      have hsh2_le : 2 * Real.sinh (lam2 * s) ≤ Real.exp (lam2 * s) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam2 * s))]
      have hcs1 : 2 * (Real.cosh (lam1 * s) * Real.sinh (lam2 * s)) ≤
          Real.exp (lam1 * s) * Real.exp (lam2 * s) := by
        have := mul_le_mul hch1_le hsh2_le (by positivity) (Real.exp_pos _).le
        linarith
      have hcs2 : 2 * (Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) ≤
          Real.exp (lam1 * s) * Real.exp (lam2 * s) := by
        have := mul_le_mul hsh1_le hch2_le hch2_pos.le (Real.exp_pos _).le
        linarith
      have hsum_le : 4 * (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) ≤
          2 * S12 * (Real.exp (lam1 * s) * Real.exp (lam2 * s)) := by
        dsimp only [S12]; nlinarith
      rw [abs_of_nonneg (by positivity)]
      calc 4 * (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
              lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
            Real.exp (lam0 * (s - 2 * L))
          ≤ 2 * S12 * (Real.exp (lam1 * s) * Real.exp (lam2 * s)) *
              Real.exp (lam0 * (s - 2 * L)) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
        _ = 2 * S12 * (Real.exp (d * s) * Real.exp (-(2 * lam0) * (L - s))) := by
            rw [mul_assoc (2 * S12), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; congr 1; dsimp only [d]; ring
        _ ≤ 2 * S12 * (Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
                (Real.exp_pos _).le) (by positivity)
        _ = _ := by ring
    have hker : |8 * Real.exp (-lam0 * L) *
          (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
          Real.sinh (lam0 * (L - s)) - S12 * Real.exp (d * s)| ≤
        S12 * Real.exp (-lam2 * s) + S12 * Real.exp (-lam1 * s) + S12 * Real.exp (-lam0 * s) +
          2 * S12 * Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s)) := by
      rw [halg]
      have htri1 := abs_sub
        ((lam2 - lam1) * Real.exp (-(lam0 + lam2 - lam1) * s) +
          (lam1 - lam2) * Real.exp (-(lam0 + lam1 - lam2) * s) -
          S12 * Real.exp (-(lam0 + lam1 + lam2) * s))
        (4 * (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) * Real.exp (lam0 * (s - 2 * L)))
      have htri2 := abs_sub
        ((lam2 - lam1) * Real.exp (-(lam0 + lam2 - lam1) * s) +
          (lam1 - lam2) * Real.exp (-(lam0 + lam1 - lam2) * s))
        (S12 * Real.exp (-(lam0 + lam1 + lam2) * s))
      have htri3 := abs_add_le
        ((lam2 - lam1) * Real.exp (-(lam0 + lam2 - lam1) * s))
        ((lam1 - lam2) * Real.exp (-(lam0 + lam1 - lam2) * s))
      linarith
    have hexp : |S12 * Real.exp (d * s) - S12 * Real.exp (r * s)| ≤
        S12 * L * Real.exp (R * L) * |d - r| := by
      rw [show S12 * Real.exp (d * s) - S12 * Real.exp (r * s) =
          S12 * (Real.exp (d * s) - Real.exp (r * s)) by ring,
        abs_mul, abs_of_pos hS12_pos]
      calc S12 * |Real.exp (d * s) - Real.exp (r * s)|
          ≤ S12 * (L * Real.exp (R * L) * |d - r|) :=
            mul_le_mul_of_nonneg_left (df_abs_exp_sub_exp_le hL hR hd hr hs.1 hs.2) hS12_pos.le
        _ = _ := by ring
    have hsplit : 8 * Real.exp (-lam0 * L) *
          (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
          Real.sinh (lam0 * (L - s)) - S12 * Real.exp (r * s) =
        (8 * Real.exp (-lam0 * L) *
          (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
            lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
          Real.sinh (lam0 * (L - s)) - S12 * Real.exp (d * s)) +
        (S12 * Real.exp (d * s) - S12 * Real.exp (r * s)) := by ring
    rw [hsplit]
    linarith [abs_add_le
      (8 * Real.exp (-lam0 * L) *
        (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
        Real.sinh (lam0 * (L - s)) - S12 * Real.exp (d * s))
      (S12 * Real.exp (d * s) - S12 * Real.exp (r * s))]
  have hc_lhs : Continuous (fun s : ℝ =>
      |8 * Real.exp (-lam0 * L) *
        (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
        Real.sinh (lam0 * (L - s)) - S12 * Real.exp (r * s)|) := by fun_prop
  have hc_e2 : Continuous (fun s : ℝ => S12 * Real.exp (-lam2 * s)) := by fun_prop
  have hc_e1 : Continuous (fun s : ℝ => S12 * Real.exp (-lam1 * s)) := by fun_prop
  have hc_e0 : Continuous (fun s : ℝ => S12 * Real.exp (-lam0 * s)) := by fun_prop
  have hc_er : Continuous (fun s : ℝ =>
      2 * S12 * Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s))) := by fun_prop
  have hc0 : Continuous (fun _ : ℝ => S12 * L * Real.exp (R * L) * |d - r|) := continuous_const
  have hc_rhs : Continuous (fun s : ℝ =>
      S12 * L * Real.exp (R * L) * |d - r| + S12 * Real.exp (-lam2 * s) +
        S12 * Real.exp (-lam1 * s) + S12 * Real.exp (-lam0 * s) +
        2 * S12 * Real.exp (R * L) * Real.exp (-(2 * lam0) * (L - s))) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on hL.le
    (hc_lhs.intervalIntegrable (μ := volume) 0 L)
    (hc_rhs.intervalIntegrable (μ := volume) 0 L) hpt
  refine hmono.trans ?_
  have hc01 : Continuous (fun s : ℝ =>
      S12 * L * Real.exp (R * L) * |d - r| + S12 * Real.exp (-lam2 * s)) := hc0.add hc_e2
  have hc012 : Continuous (fun s : ℝ =>
      S12 * L * Real.exp (R * L) * |d - r| + S12 * Real.exp (-lam2 * s) +
        S12 * Real.exp (-lam1 * s)) := hc01.add hc_e1
  have hc0123 : Continuous (fun s : ℝ =>
      S12 * L * Real.exp (R * L) * |d - r| + S12 * Real.exp (-lam2 * s) +
        S12 * Real.exp (-lam1 * s) + S12 * Real.exp (-lam0 * s)) := hc012.add hc_e0
  rw [intervalIntegral.integral_add (hc0123.intervalIntegrable (μ := volume) 0 L)
      (hc_er.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_add (hc012.intervalIntegrable (μ := volume) 0 L)
      (hc_e0.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_add (hc01.intervalIntegrable (μ := volume) 0 L)
      (hc_e1.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_add (hc0.intervalIntegrable (μ := volume) 0 L)
      (hc_e2.intervalIntegrable (μ := volume) 0 L),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hi2 := mul_le_mul_of_nonneg_left (df_int_exp_neg_le hL hlam2) hS12_pos.le
  have hi1 := mul_le_mul_of_nonneg_left (df_int_exp_neg_le hL hlam1) hS12_pos.le
  have hi0 := mul_le_mul_of_nonneg_left (df_int_exp_neg_le hL hlam0) hS12_pos.le
  have hir := mul_le_mul_of_nonneg_left (df_int_exp_rev_le hL (by positivity : 0 < 2 * lam0))
    (by positivity : 0 ≤ 2 * S12 * Real.exp (R * L))
  have hir_le : 2 * S12 * Real.exp (R * L) * (1 / (2 * lam0)) ≤ 2 * Real.exp (R * L) := by
    have hS12_le : S12 ≤ 2 * lam0 := by dsimp only [S12]; linarith
    have heq : 2 * S12 * Real.exp (R * L) * (1 / (2 * lam0)) =
        (S12 / lam0) * Real.exp (R * L) := by field_simp [hlam0.ne']
    rw [heq]
    have hdiv : S12 / lam0 ≤ 2 := (div_le_iff₀ hlam0).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hrew : L * (S12 * L * Real.exp (R * L) * |d - r|) =
      S12 * L ^ 2 * Real.exp (R * L) * |d - r| := by ring
  linarith

/-! ### Section 3: Unified Lagrange Frequency Bounds, Multi-Angle Convection Extraction,
`3 × 3` Matrix Inversion, and Zero-Mode Averages -/

/-- Unified limiting Laplace rate for integer-slope opposite-face probes
`((α N, β K), (α K, β N); (α (N + K) + s₁, β (N + K) + s₂))` with `K = N - ⌊c √N⌋`. -/
noncomputable def slopeLaplaceRate (L : ℝ) (α β : ℕ) (c : ℝ) (s₁ s₂ : ℕ) : ℝ :=
  (Real.pi / (L * Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2))) *
    (((α : ℝ) ^ 2 * (β : ℝ) ^ 2 / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)) * c ^ 2 -
      ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1)))

/-- Parameter `c` tuning `slopeLaplaceRate L α β c s₁ s₂ = 1 + n`. -/
noncomputable def slopeRateParam (L : ℝ) (α β s₁ s₂ n : ℕ) : ℝ :=
  Real.sqrt ((((α : ℝ) ^ 2 + (β : ℝ) ^ 2) / ((α : ℝ) ^ 2 * (β : ℝ) ^ 2)) *
    ((L * Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) / Real.pi) * (1 + (n : ℝ)) +
      ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1))))

lemma slopeRateParam_nonneg (L : ℝ) (α β s₁ s₂ n : ℕ) : 0 ≤ slopeRateParam L α β s₁ s₂ n :=
  Real.sqrt_nonneg _

lemma slopeLaplaceRate_slopeRateParam {L : ℝ} (hL : 0 < L) {α β s₁ s₂ : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (n : ℕ) :
    slopeLaplaceRate L α β (slopeRateParam L α β s₁ s₂ n) s₁ s₂ = 1 + (n : ℝ) := by
  have hαr : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hβr : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
  have hs₁r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs₂r : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
  set S : ℝ := (α : ℝ) ^ 2 + (β : ℝ) ^ 2
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hAB_pos : 0 < (α : ℝ) ^ 2 * (β : ℝ) ^ 2 := by positivity
  have hrad_nn : 0 ≤ (S / ((α : ℝ) ^ 2 * (β : ℝ) ^ 2)) *
      ((L * Real.sqrt S / Real.pi) * (1 + (n : ℝ)) +
        ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1))) := by
    have h1 : 0 ≤ (α : ℝ) * ((s₁ : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (β : ℝ) * ((s₂ : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    exact mul_nonneg (by positivity) (by positivity)
  unfold slopeLaplaceRate slopeRateParam
  rw [Real.sq_sqrt hrad_nn]
  have hrt_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hL.ne', hrt_ne, hpi_ne, hS_pos.ne', hAB_pos.ne']
  ring

lemma slopeRateParam_le {L : ℝ} (hL : 0 < L) {α β s₁ s₂ : ℕ}
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (n : ℕ) :
    slopeRateParam L α β s₁ s₂ n ≤ 3 * (L + (n : ℝ) + (s₁ : ℝ) + (s₂ : ℝ) + 2) := by
  have hα1r : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα1
  have hα2r : (α : ℝ) ≤ 2 := by exact_mod_cast hα2
  have hβ1r : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ1
  have hβ2r : (β : ℝ) ≤ 2 := by exact_mod_cast hβ2
  set S : ℝ := (α : ℝ) ^ 2 + (β : ℝ) ^ 2
  have hS_le : S ≤ 8 := by dsimp only [S]; nlinarith
  have hS_ge : 2 ≤ S := by dsimp only [S]; nlinarith
  have hrat : S / ((α : ℝ) ^ 2 * (β : ℝ) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    dsimp only [S]
    have hαsq : (1 : ℝ) ≤ (α : ℝ) ^ 2 := by nlinarith
    have hβsq : (1 : ℝ) ≤ (β : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((α : ℝ) ^ 2 - (β : ℝ) ^ 2)]
  have hrtS : Real.sqrt S ≤ 3 := by
    calc Real.sqrt S ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by linarith)
      _ = 3 := by norm_num
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hLrt : L * Real.sqrt S / Real.pi ≤ 3 * L := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have hlin : (α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1) ≤
      2 * (s₁ : ℝ) + 2 * (s₂ : ℝ) := by
    nlinarith [(Nat.cast_nonneg s₁ : (0 : ℝ) ≤ (s₁ : ℝ)),
      (Nat.cast_nonneg s₂ : (0 : ℝ) ≤ (s₂ : ℝ))]
  unfold slopeRateParam
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  have h1 : (L * Real.sqrt S / Real.pi) * (1 + (n : ℝ)) +
      ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1)) ≤
      3 * L * (1 + (n : ℝ)) + 2 * (s₁ : ℝ) + 2 * (s₂ : ℝ) := by
    have := mul_le_mul_of_nonneg_right hLrt (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ))
    linarith
  have h2 : (S / ((α : ℝ) ^ 2 * (β : ℝ) ^ 2)) *
      ((L * Real.sqrt S / Real.pi) * (1 + (n : ℝ)) +
        ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1))) ≤
      2 * (3 * L * (1 + (n : ℝ)) + 2 * (s₁ : ℝ) + 2 * (s₂ : ℝ)) := by
    have hnn : 0 ≤ (L * Real.sqrt S / Real.pi) * (1 + (n : ℝ)) +
        ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1)) := by
      have hs1r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
      have hs2r : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
      have ha1 : 0 ≤ (α : ℝ) * ((s₁ : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
      have hb1 : 0 ≤ (β : ℝ) * ((s₂ : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
      positivity
    exact mul_le_mul hrat h1 hnn (by norm_num)
  refine h2.trans ?_
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs1_nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg s₁
  have hs2_nn : (0 : ℝ) ≤ (s₂ : ℝ) := Nat.cast_nonneg s₂
  nlinarith [sq_nonneg (L - (n : ℝ)), sq_nonneg L, sq_nonneg (n : ℝ),
    sq_nonneg (s₁ : ℝ), sq_nonneg (s₂ : ℝ)]

private lemma df_hypot_sub_bound {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) ∧
    Real.sqrt ((a + u) ^ 2 + (b + v) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + (u + v) := by
  constructor
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · have h1 : (a + u) ^ 2 + (b + v) ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2) + (u + v)) ^ 2 := by
      have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq ha]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
      have hb_le : b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hb]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
      have hau : a * u ≤ Real.sqrt (a ^ 2 + b ^ 2) * u := mul_le_mul_of_nonneg_right ha_le hu
      have hbv : b * v ≤ Real.sqrt (a ^ 2 + b ^ 2) * v := mul_le_mul_of_nonneg_right hb_le hv
      have huv : 0 ≤ u * v := mul_nonneg hu hv
      linarith [show (a + u) ^ 2 + (b + v) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * u) + 2 * (b * v) +
          u ^ 2 + v ^ 2 by ring,
        show (Real.sqrt (a ^ 2 + b ^ 2) + (u + v)) ^ 2 = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 +
          2 * (Real.sqrt (a ^ 2 + b ^ 2) * u) + 2 * (Real.sqrt (a ^ 2 + b ^ 2) * v) +
          u ^ 2 + v ^ 2 + 2 * (u * v) by ring]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

/-- Pure real-variable bounds on the three Euclidean norms `A, B, C` in the unified 2D slope
Lagrange identity; free variables `a, b, s1, s2, N, Δ` avoid `set`-unfolding overhead. -/
private lemma df_slope_abc_bounds {a b s1 s2 N Δ : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (_hb2 : b ≤ 2)
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hN1 : 1 ≤ N)
    (hΔ_nn : 0 ≤ Δ) (hΔ_leN : 4 * Δ ≤ N) :
    let sqS : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let A : ℝ := Real.sqrt ((a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2)
    let B : ℝ := Real.sqrt ((a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2)
    let C : ℝ := Real.sqrt ((a * (2 * N - Δ) + (s1 + 1)) ^ 2 + (b * (2 * N - Δ) + (s2 + 1)) ^ 2)
    sqS * (N - Δ) ≤ A ∧ A ≤ sqS * (N + 1) ∧
    sqS * (N - Δ) ≤ B ∧ B ≤ sqS * (N + 1) ∧
    sqS * (2 * N - Δ) ≤ C ∧ C ≤ sqS * (2 * N - Δ) + (s1 + s2 + 2) ∧
    A ≤ C ∧ B ≤ C ∧ N ≤ A ∧ N ≤ B ∧ 2 * N ≤ C := by
  intro sqS A B C
  have hS_ge2 : 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
  have hsqS_sq : sqS ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by linarith)
  have hND_nn : 0 ≤ N - Δ := by linarith
  have h2ND_nn : 0 ≤ 2 * N - Δ := by linarith
  have haΔ : 0 ≤ a * Δ := mul_nonneg (by linarith) hΔ_nn
  have hbΔ : 0 ≤ b * Δ := mul_nonneg (by linarith) hΔ_nn
  have hx1_lo : a * (N - Δ) ≤ a * N + 1 := by linarith
  have hx1_hi : a * N + 1 ≤ a * (N + 1) := by linarith
  have hx2_lo : b * (N - Δ) ≤ b * (N - Δ) + 1 := by linarith
  have hx2_hi : b * (N - Δ) + 1 ≤ b * (N + 1) := by linarith
  have hy1_lo : a * (N - Δ) ≤ a * (N - Δ) + 1 := by linarith
  have hy1_hi : a * (N - Δ) + 1 ≤ a * (N + 1) := by linarith
  have hy2_lo : b * (N - Δ) ≤ b * N + 1 := by linarith
  have hy2_hi : b * N + 1 ≤ b * (N + 1) := by linarith
  have hz1_lo : a * (2 * N - Δ) ≤ a * (2 * N - Δ) + (s1 + 1) := by linarith
  have hz2_lo : b * (2 * N - Δ) ≤ b * (2 * N - Δ) + (s2 + 1) := by linarith
  have hA_lo : sqS * (N - Δ) ≤ A := by
    have h1 : (sqS * (N - Δ)) ^ 2 ≤ (a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2 := by
      rw [mul_pow, hsqS_sq]
      calc (a ^ 2 + b ^ 2) * (N - Δ) ^ 2 = (a * (N - Δ)) ^ 2 + (b * (N - Δ)) ^ 2 := by ring
        _ ≤ (a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by positivity) hx1_lo 2)
              (pow_le_pow_left₀ (by positivity) hx2_lo 2)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hA_hi : A ≤ sqS * (N + 1) := by
    have h1 : (a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2 ≤ (sqS * (N + 1)) ^ 2 := by
      rw [mul_pow, hsqS_sq]
      calc (a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2
          ≤ (a * (N + 1)) ^ 2 + (b * (N + 1)) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by positivity) hx1_hi 2)
              (pow_le_pow_left₀ (by positivity) hx2_hi 2)
        _ = (a ^ 2 + b ^ 2) * (N + 1) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hB_lo : sqS * (N - Δ) ≤ B := by
    have h1 : (sqS * (N - Δ)) ^ 2 ≤ (a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2 := by
      rw [mul_pow, hsqS_sq]
      calc (a ^ 2 + b ^ 2) * (N - Δ) ^ 2 = (a * (N - Δ)) ^ 2 + (b * (N - Δ)) ^ 2 := by ring
        _ ≤ (a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by positivity) hy1_lo 2)
              (pow_le_pow_left₀ (by positivity) hy2_lo 2)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hB_hi : B ≤ sqS * (N + 1) := by
    have h1 : (a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2 ≤ (sqS * (N + 1)) ^ 2 := by
      rw [mul_pow, hsqS_sq]
      calc (a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2
          ≤ (a * (N + 1)) ^ 2 + (b * (N + 1)) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by positivity) hy1_hi 2)
              (pow_le_pow_left₀ (by positivity) hy2_hi 2)
        _ = (a ^ 2 + b ^ 2) * (N + 1) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hC_lo : sqS * (2 * N - Δ) ≤ C := by
    have h1 : (sqS * (2 * N - Δ)) ^ 2 ≤
        (a * (2 * N - Δ) + (s1 + 1)) ^ 2 + (b * (2 * N - Δ) + (s2 + 1)) ^ 2 := by
      rw [mul_pow, hsqS_sq]
      calc (a ^ 2 + b ^ 2) * (2 * N - Δ) ^ 2 =
            (a * (2 * N - Δ)) ^ 2 + (b * (2 * N - Δ)) ^ 2 := by ring
        _ ≤ (a * (2 * N - Δ) + (s1 + 1)) ^ 2 + (b * (2 * N - Δ) + (s2 + 1)) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (by positivity) hz1_lo 2)
              (pow_le_pow_left₀ (by positivity) hz2_lo 2)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hC_hi : C ≤ sqS * (2 * N - Δ) + (s1 + s2 + 2) := by
    have h0 := (df_hypot_sub_bound (a := a * (2 * N - Δ)) (b := b * (2 * N - Δ))
      (u := s1 + 1) (v := s2 + 1) (by positivity) (by positivity)
      (by positivity) (by positivity)).2
    have hrt : Real.sqrt ((a * (2 * N - Δ)) ^ 2 + (b * (2 * N - Δ)) ^ 2) =
        sqS * (2 * N - Δ) := by
      rw [show (a * (2 * N - Δ)) ^ 2 + (b * (2 * N - Δ)) ^ 2 = (sqS * (2 * N - Δ)) ^ 2 by
        rw [mul_pow sqS, hsqS_sq]; ring, Real.sqrt_sq (by positivity)]
    rw [hrt] at h0; dsimp only [C]; linarith
  have haN : 0 ≤ a * (N - Δ) := mul_nonneg (by linarith) hND_nn
  have hbN : 0 ≤ b * (N - Δ) := mul_nonneg (by linarith) hND_nn
  have haN_pos : 0 ≤ a * N := mul_nonneg (by linarith) (by linarith)
  have hbN_pos : 0 ≤ b * N := mul_nonneg (by linarith) (by linarith)
  have hA_le_C : A ≤ C := Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2))
  have hB_le_C : B ≤ C := Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (pow_le_pow_left₀ (by positivity) (by linarith) 2))
  have hA_ge_N : N ≤ A := by
    have hx1N : N ≤ a * N + 1 := by nlinarith
    have h1 : N ^ 2 ≤ (a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2 := by
      linarith [pow_le_pow_left₀ (by linarith) hx1N 2, sq_nonneg (b * (N - Δ) + 1)]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hB_ge_N : N ≤ B := by
    have hy2N : N ≤ b * N + 1 := by nlinarith
    have h1 : N ^ 2 ≤ (a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2 := by
      linarith [pow_le_pow_left₀ (by linarith) hy2N 2, sq_nonneg (a * (N - Δ) + 1)]
    exact (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hC_ge_2N : 2 * N ≤ C := by
    have h1 : (2 * N) ^ 2 ≤ (sqS * (2 * N - Δ)) ^ 2 := by
      rw [mul_pow sqS, hsqS_sq]
      have h7 : (7 / 4 : ℝ) * N ≤ 2 * N - Δ := by linarith
      have hsq7 : ((7 / 4 : ℝ) * N) ^ 2 ≤ (2 * N - Δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h7 2
      calc (2 * N) ^ 2 = 4 * N ^ 2 := by ring
        _ ≤ 2 * ((7 / 4 : ℝ) * N) ^ 2 := by nlinarith [sq_nonneg N]
        _ ≤ (a ^ 2 + b ^ 2) * (2 * N - Δ) ^ 2 :=
            mul_le_mul hS_ge2 hsq7 (by positivity) (by positivity)
    exact (((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)).trans_eq
      (Real.sqrt_sq (by positivity))).trans hC_lo
  exact ⟨hA_lo, hA_hi, hB_lo, hB_hi, hC_lo, hC_hi, hA_le_C, hB_le_C, hA_ge_N, hB_ge_N, hC_ge_2N⟩

/-- Part 1 of real-variable Lagrange core: determinant & dot-product asymptotics. -/
private lemma df_slope_lagrange_part1 {a b c s1 s2 N Δ : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hc : 0 ≤ c) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hN1 : 1 ≤ N)
    (hΔ_nn : 0 ≤ Δ) (hΔ_leN : 4 * Δ ≤ N)
    (hΔ_ub : Δ ≤ c * Real.sqrt N) (hΔ_lb : c * Real.sqrt N - 1 < Δ) :
    let S : ℝ := a ^ 2 + b ^ 2
    let x1 : ℝ := a * N + 1; let x2 : ℝ := b * (N - Δ) + 1
    let y1 : ℝ := a * (N - Δ) + 1; let y2 : ℝ := b * N + 1
    let A : ℝ := Real.sqrt (x1 ^ 2 + x2 ^ 2)
    let B : ℝ := Real.sqrt (y1 ^ 2 + y2 ^ 2)
    let dot : ℝ := x1 * y1 + x2 * y2
    let det : ℝ := x1 * y2 - x2 * y1
    S * N ^ 2 ≤ A * B + dot ∧
    |A * B + dot - 2 * S * N ^ 2| ≤ 3 * S * N * (Δ + 4) ∧
    |det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3| ≤
      160 * (c + 1) ^ 3 * (N ^ 2 * Real.sqrt N) := by
  intro S x1 x2 y1 y2 A B dot det
  set sqS : ℝ := Real.sqrt S
  obtain ⟨hA_lo, hA_hi, hB_lo, hB_hi, _, _, _, _, _, _, _⟩ :=
    df_slope_abc_bounds ha1 ha2 hb1 hb2 hs1 hs2 hN1 hΔ_nn hΔ_leN
  have hN_pos : 0 < N := by linarith
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hN1
  have hsqN_pos : 0 < Real.sqrt N := by linarith
  have hsqN_sq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  have hsqN_le_N : Real.sqrt N ≤ N := by
    have : N ≤ N ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hN1 hN_pos.le
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hN_pos.le)
  have ha2_lo : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  have hb2_lo : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have ha2_hi : a ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) ha2 2).trans_eq (by norm_num)
  have hb2_hi : b ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) hb2 2).trans_eq (by norm_num)
  have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith
  have hS_le8 : S ≤ 8 := by dsimp only [S]; linarith
  have hsqS_ge1 : 1 ≤ sqS := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqS_le3 : sqS ≤ 3 :=
    (Real.sqrt_le_sqrt (by linarith : S ≤ 9)).trans_eq (by norm_num)
  have hsqS_sq : sqS ^ 2 = S := Real.sq_sqrt (by linarith)
  have hND_nn : 0 ≤ N - Δ := by linarith
  have hdot_eq : dot = S * N * (N - Δ) + (a + b) * (2 * N - Δ) + 2 := by
    dsimp only [dot, x1, x2, y1, y2, S]; ring
  have hdot_lo : S * N * (N - Δ) ≤ dot := by
    rw [hdot_eq]
    have : 0 ≤ (a + b) * (2 * N - Δ) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hdot_hi : dot ≤ S * N ^ 2 + 10 * N := by
    rw [hdot_eq]
    have h1 : S * N * (N - Δ) ≤ S * N ^ 2 := by
      have : 0 ≤ S * N * Δ := by positivity
      linarith [show S * N * (N - Δ) = S * N ^ 2 - S * N * Δ by ring]
    have h2 : (a + b) * (2 * N - Δ) ≤ 8 * N :=
      (mul_le_mul (by linarith : a + b ≤ 4) (by linarith : 2 * N - Δ ≤ 2 * N)
        (by linarith) (by norm_num)).trans_eq (by ring)
    linarith
  have hAB_lo : S * (N - Δ) ^ 2 ≤ A * B := by
    have hmul := mul_le_mul hA_lo hB_lo (by positivity) (by positivity)
    calc S * (N - Δ) ^ 2 = (sqS * (N - Δ)) * (sqS * (N - Δ)) := by
          rw [show (sqS * (N - Δ)) * (sqS * (N - Δ)) = sqS ^ 2 * (N - Δ) ^ 2 by ring, hsqS_sq]
      _ ≤ A * B := hmul
  have hAB_hi : A * B ≤ S * (N + 1) ^ 2 := by
    have hmul := mul_le_mul hA_hi hB_hi (by positivity) (by positivity)
    calc A * B ≤ (sqS * (N + 1)) * (sqS * (N + 1)) := hmul
      _ = S * (N + 1) ^ 2 := by
          rw [show (sqS * (N + 1)) * (sqS * (N + 1)) = sqS ^ 2 * (N + 1) ^ 2 by ring, hsqS_sq]
  have hABdot_lo : S * N ^ 2 ≤ A * B + dot := by
    have h1 : S * (N - Δ) ^ 2 + S * N * (N - Δ) =
        2 * S * N ^ 2 - 3 * S * N * Δ + S * Δ ^ 2 := by ring
    have h2 : 3 * S * N * Δ ≤ S * N ^ 2 := by
      have h34 : 3 * Δ ≤ N := by linarith
      calc 3 * S * N * Δ = (S * N) * (3 * Δ) := by ring
        _ ≤ (S * N) * N := mul_le_mul_of_nonneg_left h34 (by positivity)
        _ = S * N ^ 2 := by ring
    have hSΔ2 : 0 ≤ S * Δ ^ 2 := by positivity
    linarith
  have hABdot_pos : 0 < A * B + dot := by positivity
  have hABdot_err : |A * B + dot - 2 * S * N ^ 2| ≤ 3 * S * N * (Δ + 4) := by
    have hS1 : S * (N + 1) ^ 2 = S * N ^ 2 + 2 * S * N + S := by ring
    have hS2 : S * (N - Δ) ^ 2 = S * N ^ 2 - 2 * S * N * Δ + S * Δ ^ 2 := by ring
    have hS3 : S * N * (N - Δ) = S * N ^ 2 - S * N * Δ := by ring
    have hS_le_SN : S ≤ S * N := le_mul_of_one_le_right (by linarith) hN1
    have h10_le : 10 * N ≤ 5 * S * N := by
      have := mul_le_mul_of_nonneg_right hS_ge2 hN_pos.le; linarith
    have hSNΔ_nn : 0 ≤ S * N * Δ := by positivity
    have hSΔ2_nn : 0 ≤ S * Δ ^ 2 := by positivity
    have hSN_nn : 0 ≤ S * N := by positivity
    rw [abs_le]; constructor
    · linarith [show 3 * S * N * (Δ + 4) = 3 * S * N * Δ + 12 * S * N by ring]
    · linarith [show 3 * S * N * (Δ + 4) = 3 * S * N * Δ + 12 * S * N by ring]
  have hdet_eq : det = a * b * (2 * N * Δ - Δ ^ 2) + (a + b) * Δ := by
    dsimp only [det, x1, x2, y1, y2]; ring
  have hab_le4 : a * b ≤ 4 :=
    (mul_le_mul ha2 hb2 (by linarith) (by norm_num)).trans_eq (by norm_num)
  have hdet_nn : 0 ≤ det := by
    rw [hdet_eq]
    have h1 : 0 ≤ Δ * (2 * N - Δ) := mul_nonneg hΔ_nn (by linarith)
    have h2 : 0 ≤ a * b * (Δ * (2 * N - Δ)) := mul_nonneg (by positivity) h1
    have h3 : 0 ≤ (a + b) * Δ := mul_nonneg (by linarith) hΔ_nn
    linarith [show 2 * N * Δ - Δ ^ 2 = Δ * (2 * N - Δ) by ring]
  have hdet_err : |det - 2 * a * b * c * (N * Real.sqrt N)| ≤ 8 * (c + 1) ^ 2 * N := by
    have h1 : det - 2 * a * b * c * (N * Real.sqrt N) =
        2 * a * b * N * (Δ - c * Real.sqrt N) - a * b * Δ ^ 2 + (a + b) * Δ := by
      rw [hdet_eq]; ring
    have hΔ_c : |Δ - c * Real.sqrt N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hΔ2 : Δ ^ 2 ≤ c ^ 2 * N := by
      calc Δ ^ 2 ≤ (c * Real.sqrt N) ^ 2 := pow_le_pow_left₀ hΔ_nn hΔ_ub 2
        _ = c ^ 2 * Real.sqrt N ^ 2 := mul_pow c (Real.sqrt N) 2
        _ = c ^ 2 * N := by rw [hsqN_sq]
    rw [h1]
    have htri1 := abs_add_le (2 * a * b * N * (Δ - c * Real.sqrt N) - a * b * Δ ^ 2)
      ((a + b) * Δ)
    have htri2 := abs_sub (2 * a * b * N * (Δ - c * Real.sqrt N)) (a * b * Δ ^ 2)
    have hta : |2 * a * b * N * (Δ - c * Real.sqrt N)| ≤ 8 * N := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 2 * a * b * N * |Δ - c * Real.sqrt N|
          ≤ 2 * a * b * N * 1 := mul_le_mul_of_nonneg_left hΔ_c (by positivity)
        _ = (a * b) * (2 * N) := by ring
        _ ≤ 4 * (2 * N) := mul_le_mul_of_nonneg_right hab_le4 (by positivity)
        _ = 8 * N := by ring
    have htb : |a * b * Δ ^ 2| ≤ 4 * c ^ 2 * N := by
      rw [abs_of_nonneg (by positivity)]
      calc a * b * Δ ^ 2 ≤ 4 * (c ^ 2 * N) :=
            mul_le_mul hab_le4 hΔ2 (sq_nonneg Δ) (by norm_num)
        _ = 4 * c ^ 2 * N := by ring
    have htc : |(a + b) * Δ| ≤ 4 * c * N := by
      rw [abs_of_nonneg (by positivity)]
      have hΔN : Δ ≤ c * N := hΔ_ub.trans (mul_le_mul_of_nonneg_left hsqN_le_N hc)
      calc (a + b) * Δ ≤ 4 * (c * N) := mul_le_mul (by linarith) hΔN hΔ_nn (by norm_num)
        _ = 4 * c * N := by ring
    have hpoly : (8 + 4 * c ^ 2 + 4 * c) * N ≤ 8 * (c + 1) ^ 2 * N :=
      mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg c, hc, show 8 * (c + 1) ^ 2 = 8 * c ^ 2 + 16 * c + 8 by ring])
        hN_pos.le
    linarith [show (8 + 4 * c ^ 2 + 4 * c) * N = 8 * N + 4 * c ^ 2 * N + 4 * c * N by ring]
  have hdet_ub : det ≤ 12 * (c + 1) * (N * Real.sqrt N) := by
    rw [hdet_eq]
    have h1 : 2 * N * Δ - Δ ^ 2 ≤ 2 * N * (c * Real.sqrt N) := by
      have := mul_le_mul_of_nonneg_left hΔ_ub (by positivity : 0 ≤ 2 * N)
      linarith [sq_nonneg Δ]
    have h2 : a * b * (2 * N * Δ - Δ ^ 2) ≤ 8 * c * (N * Real.sqrt N) := by
      have hnn : 0 ≤ 2 * N * Δ - Δ ^ 2 := by
        have : 0 ≤ Δ * (2 * N - Δ) := mul_nonneg hΔ_nn (by linarith)
        linarith [show 2 * N * Δ - Δ ^ 2 = Δ * (2 * N - Δ) by ring]
      calc a * b * (2 * N * Δ - Δ ^ 2)
          ≤ 4 * (2 * N * (c * Real.sqrt N)) := mul_le_mul hab_le4 h1 hnn (by norm_num)
        _ = 8 * c * (N * Real.sqrt N) := by ring
    have h3 : (a + b) * Δ ≤ 4 * c * (N * Real.sqrt N) := by
      have hΔ1 : Δ ≤ c * (N * Real.sqrt N) := by
        calc Δ ≤ c * Real.sqrt N := hΔ_ub
          _ ≤ c * (N * Real.sqrt N) := mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (Real.sqrt_nonneg _) hN1) hc
      calc (a + b) * Δ ≤ 4 * (c * (N * Real.sqrt N)) :=
            mul_le_mul (by linarith) hΔ1 hΔ_nn (by norm_num)
        _ = 4 * c * (N * Real.sqrt N) := by ring
    have hnn_NS : 0 ≤ 12 * (N * Real.sqrt N) := by positivity
    linarith [show 12 * (c + 1) * (N * Real.sqrt N) =
      12 * c * (N * Real.sqrt N) + 12 * (N * Real.sqrt N) by ring]
  have hdet2_err : |det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3| ≤
      160 * (c + 1) ^ 3 * (N ^ 2 * Real.sqrt N) := by
    have hfac : det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3 =
        (det - 2 * a * b * c * (N * Real.sqrt N)) *
          (det + 2 * a * b * c * (N * Real.sqrt N)) := by
      have hsq : (2 * a * b * c * (N * Real.sqrt N)) ^ 2 =
          4 * a ^ 2 * b ^ 2 * c ^ 2 * (N ^ 2 * Real.sqrt N ^ 2) := by ring
      rw [hsqN_sq] at hsq
      have hN3 : 4 * a ^ 2 * b ^ 2 * c ^ 2 * (N ^ 2 * N) =
          4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3 := by ring
      calc det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3
          = det ^ 2 - (2 * a * b * c * (N * Real.sqrt N)) ^ 2 := by linarith
        _ = _ := by ring
    rw [hfac, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ det + 2 * a * b * c * (N * Real.sqrt N))]
    have hsum : det + 2 * a * b * c * (N * Real.sqrt N) ≤
        20 * (c + 1) * (N * Real.sqrt N) := by
      have h2ab : 2 * a * b * c * (N * Real.sqrt N) ≤ 8 * c * (N * Real.sqrt N) := by
        calc 2 * a * b * c * (N * Real.sqrt N) = (a * b) * (2 * c * (N * Real.sqrt N)) := by ring
          _ ≤ 4 * (2 * c * (N * Real.sqrt N)) := mul_le_mul_of_nonneg_right hab_le4 (by positivity)
          _ = 8 * c * (N * Real.sqrt N) := by ring
      have hnn : 0 ≤ 8 * (N * Real.sqrt N) := by positivity
      linarith [show 20 * (c + 1) * (N * Real.sqrt N) =
        12 * (c + 1) * (N * Real.sqrt N) + 8 * c * (N * Real.sqrt N) + 8 * (N * Real.sqrt N) by
        ring]
    calc |det - 2 * a * b * c * (N * Real.sqrt N)| * (det + 2 * a * b * c * (N * Real.sqrt N))
        ≤ (8 * (c + 1) ^ 2 * N) * (20 * (c + 1) * (N * Real.sqrt N)) :=
          mul_le_mul hdet_err hsum (by positivity) (by positivity)
      _ = 160 * (c + 1) ^ 3 * (N ^ 2 * Real.sqrt N) := by ring
  exact ⟨hABdot_lo, hABdot_err, hdet2_err⟩

/-- Part 2 of real-variable Lagrange core: identity & numerator asymptotics. -/
private lemma df_slope_lagrange_part2 {a b c s1 s2 N Δ : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hc : 0 ≤ c) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hN1 : 1 ≤ N)
    (hΔ_nn : 0 ≤ Δ) (hΔ_leN : 4 * Δ ≤ N)
    (hΔ_ub : Δ ≤ c * Real.sqrt N) (hΔ_lb : c * Real.sqrt N - 1 < Δ) :
    let S : ℝ := a ^ 2 + b ^ 2
    let x1 : ℝ := a * N + 1; let x2 : ℝ := b * (N - Δ) + 1
    let y1 : ℝ := a * (N - Δ) + 1; let y2 : ℝ := b * N + 1
    let z1 : ℝ := a * (2 * N - Δ) + (s1 + 1); let z2 : ℝ := b * (2 * N - Δ) + (s2 + 1)
    let A : ℝ := Real.sqrt (x1 ^ 2 + x2 ^ 2)
    let B : ℝ := Real.sqrt (y1 ^ 2 + y2 ^ 2)
    let C : ℝ := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    let dot : ℝ := x1 * y1 + x2 * y2
    let det : ℝ := x1 * y2 - x2 * y1
    let num_ex : ℝ := 2 * det ^ 2 / (A * B + dot) +
      ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2))
    let num_tg : ℝ := 4 * ((a ^ 2 * b ^ 2 / S) * c ^ 2 - (a * (s1 - 1) + b * (s2 - 1))) * N
    A + B - C = num_ex / (A + B + C) ∧
    |num_ex - num_tg| ≤ 205 * (c + s1 + s2 + 4) ^ 3 * Real.sqrt N := by
  intro S x1 x2 y1 y2 z1 z2 A B C dot det num_ex num_tg
  set sqS : ℝ := Real.sqrt S
  obtain ⟨hA_lo, _, hB_lo, _, hC_lo, _, _, _, _, _, _⟩ :=
    df_slope_abc_bounds ha1 ha2 hb1 hb2 hs1 hs2 hN1 hΔ_nn hΔ_leN
  obtain ⟨hABdot_lo, hABdot_err, hdet2_err⟩ :=
    df_slope_lagrange_part1 ha1 ha2 hb1 hb2 hc hs1 hs2 hN1 hΔ_nn hΔ_leN hΔ_ub hΔ_lb
  have hN_pos : 0 < N := by linarith
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hN1
  have hsqN_pos : 0 < Real.sqrt N := by linarith
  have hsqN_sq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  have ha2_lo : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  have hb2_lo : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have ha2_hi : a ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) ha2 2).trans_eq (by norm_num)
  have hb2_hi : b ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) hb2 2).trans_eq (by norm_num)
  have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith
  have hsqS_ge1 : 1 ≤ sqS := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  set U : ℝ := c + s1 + s2 + 4
  have hABdot_pos : 0 < A * B + dot := lt_of_lt_of_le (by positivity) hABdot_lo
  have hden_lo : 3 * sqS * N ≤ A + B + C := by
    have h1 : 3 * sqS * N ≤ sqS * (N - Δ) + sqS * (N - Δ) + sqS * (2 * N - Δ) := by
      have hsqS_nn : 0 ≤ sqS := Real.sqrt_nonneg _
      have h4 : 0 ≤ sqS * (N - 3 * Δ) := mul_nonneg hsqS_nn (by linarith)
      linarith [show sqS * (N - Δ) + sqS * (N - Δ) + sqS * (2 * N - Δ) =
        3 * sqS * N + sqS * (N - 3 * Δ) by ring]
    linarith
  have hden_pos : 0 < A + B + C := lt_of_lt_of_le (by positivity) hden_lo
  have hlag : A + B - C =
      (2 * det ^ 2 / (A * B + dot) + ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2))) /
        (A + B + C) := by
    have hAB_sq : A ^ 2 * B ^ 2 - dot ^ 2 = det ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp only [dot, det, x1, x2, y1, y2]; ring
    have hAB_sub : A * B - dot = det ^ 2 / (A * B + dot) := by
      rw [eq_div_iff hABdot_pos.ne']
      have : (A * B - dot) * (A * B + dot) = A ^ 2 * B ^ 2 - dot ^ 2 := by ring
      rw [this, hAB_sq]
    have hnum_eq : (A + B) ^ 2 - C ^ 2 =
        2 * det ^ 2 / (A * B + dot) + ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2)) := by
      have h1 : (A + B) ^ 2 - C ^ 2 =
          2 * (A * B - dot) + (A ^ 2 + B ^ 2 + 2 * dot - C ^ 2) := by ring
      have h2 : A ^ 2 + B ^ 2 + 2 * dot - C ^ 2 =
          (x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2) := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        dsimp only [dot, x1, x2, y1, y2, z1, z2]; ring
      rw [h1, hAB_sub, h2]; ring
    rw [← hnum_eq, eq_div_iff hden_pos.ne']; ring
  have hterm1 : |2 * det ^ 2 / (A * B + dot) - (4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N| ≤
      200 * (c + 4) ^ 3 * Real.sqrt N := by
    have hrew1 : 2 * det ^ 2 / (A * B + dot) - (4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N =
        (2 * (det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3) -
          ((4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N) * (A * B + dot - 2 * S * N ^ 2)) /
          (A * B + dot) := by
      field_simp [hABdot_pos.ne', (show S ≠ 0 by linarith)]; ring
    rw [hrew1, abs_div, abs_of_pos hABdot_pos]
    have h1 : |2 * (det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3)| ≤
        320 * (c + 1) ^ 3 * (N ^ 2 * Real.sqrt N) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have h2' : |((4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N) * (A * B + dot - 2 * S * N ^ 2)| ≤
        24 * S * c ^ 2 * (c + 4) * (N ^ 2 * Real.sqrt N) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have habS : a ^ 2 * b ^ 2 ≤ 2 * S := by
        have h1 : a ^ 2 * b ^ 2 ≤ 4 * b ^ 2 := mul_le_mul_of_nonneg_right ha2_hi (sq_nonneg b)
        have h2 : a ^ 2 * b ^ 2 ≤ 4 * a ^ 2 := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hb2_hi (sq_nonneg a)
        dsimp only [S]; linarith
      have hfac4 : 4 * a ^ 2 * b ^ 2 / S ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hmul := mul_le_mul_of_nonneg_left hABdot_err
        (by positivity : 0 ≤ (4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N)
      have hΔ4 : Δ + 4 ≤ (c + 4) * Real.sqrt N := by
        have h4 : 4 ≤ 4 * Real.sqrt N := by linarith
        linarith [show (c + 4) * Real.sqrt N = c * Real.sqrt N + 4 * Real.sqrt N by ring]
      have hstep : (4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N * (3 * S * N * (Δ + 4)) ≤
          8 * c ^ 2 * N * (3 * S * N * ((c + 4) * Real.sqrt N)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac4 (sq_nonneg c)) hN_pos.le)
          (mul_le_mul_of_nonneg_left hΔ4 (by positivity)) (by positivity) (by positivity)
      exact hmul.trans (hstep.trans_eq (by ring))
    have htri := abs_sub (2 * (det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3))
      (((4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N) * (A * B + dot - 2 * S * N ^ 2))
    rw [div_le_iff₀ hABdot_pos]
    have hnum_le : |2 * (det ^ 2 - 4 * a ^ 2 * b ^ 2 * c ^ 2 * N ^ 3) -
        ((4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N) * (A * B + dot - 2 * S * N ^ 2)| ≤
        (320 * (c + 1) ^ 3 + 24 * S * c ^ 2 * (c + 4)) * (N ^ 2 * Real.sqrt N) := by linarith
    refine hnum_le.trans ?_
    have hcoeff : 320 * (c + 1) ^ 3 + 24 * S * c ^ 2 * (c + 4) ≤ 200 * (c + 4) ^ 3 * S := by
      have hc1 : (c + 1) ^ 3 ≤ (c + 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      have hc2 : c ^ 2 * (c + 4) ≤ (c + 4) ^ 3 := by
        have h1 : c ^ 2 ≤ (c + 4) ^ 2 := pow_le_pow_left₀ hc (by linarith) 2
        simpa [pow_succ] using mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ c + 4)
      have hS_pos : 0 ≤ S := by linarith
      have h1 : 320 * (c + 1) ^ 3 ≤ 160 * (c + 4) ^ 3 * S :=
        calc 320 * (c + 1) ^ 3 ≤ 320 * (c + 4) ^ 3 :=
              mul_le_mul_of_nonneg_left hc1 (by norm_num)
          _ = 160 * (c + 4) ^ 3 * 2 := by ring
          _ ≤ 160 * (c + 4) ^ 3 * S :=
              mul_le_mul_of_nonneg_left hS_ge2 (by positivity)
      have h2 : 24 * S * c ^ 2 * (c + 4) ≤ 40 * (c + 4) ^ 3 * S :=
        calc 24 * S * c ^ 2 * (c + 4) = 24 * S * (c ^ 2 * (c + 4)) := by ring
          _ ≤ 24 * S * (c + 4) ^ 3 := mul_le_mul_of_nonneg_left hc2 (by positivity)
          _ ≤ 40 * (c + 4) ^ 3 * S := by
              have : 0 ≤ (c + 4) ^ 3 * S := by positivity
              linarith [show 24 * S * (c + 4) ^ 3 = 24 * ((c + 4) ^ 3 * S) by ring,
                show 40 * (c + 4) ^ 3 * S = 40 * ((c + 4) ^ 3 * S) by ring]
      linarith
    calc (320 * (c + 1) ^ 3 + 24 * S * c ^ 2 * (c + 4)) * (N ^ 2 * Real.sqrt N)
        ≤ (200 * (c + 4) ^ 3 * S) * (N ^ 2 * Real.sqrt N) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = 200 * (c + 4) ^ 3 * Real.sqrt N * (S * N ^ 2) := by ring
      _ ≤ 200 * (c + 4) ^ 3 * Real.sqrt N * (A * B + dot) :=
          mul_le_mul_of_nonneg_left hABdot_lo (by positivity)
  have hterm2 : |((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2)) -
      (-4 * N * (a * (s1 - 1) + b * (s2 - 1)))| ≤ 5 * U ^ 3 * Real.sqrt N := by
    have halg2 : ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2)) -
        (-4 * N * (a * (s1 - 1) + b * (s2 - 1))) =
        2 * Δ * (a * (s1 - 1) + b * (s2 - 1)) + (8 - (s1 + 1) ^ 2 - (s2 + 1) ^ 2) := by
      dsimp only [x1, x2, y1, y2, z1, z2]; ring
    rw [halg2]
    have hU1 : (1 : ℝ) ≤ U := by dsimp only [U]; linarith
    have hlin_nn : 0 ≤ a * (s1 - 1) + b * (s2 - 1) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    have ht1 : |2 * Δ * (a * (s1 - 1) + b * (s2 - 1))| ≤ 4 * U ^ 2 * Real.sqrt N := by
      rw [abs_of_nonneg (by positivity)]
      have hlin : a * (s1 - 1) + b * (s2 - 1) ≤ 2 * U := by
        have h1 : a * (s1 - 1) ≤ 2 * (s1 - 1) := mul_le_mul_of_nonneg_right ha2 (by linarith)
        have h2 : b * (s2 - 1) ≤ 2 * (s2 - 1) := mul_le_mul_of_nonneg_right hb2 (by linarith)
        dsimp only [U]; linarith
      have hΔU : Δ ≤ U * Real.sqrt N :=
        hΔ_ub.trans (mul_le_mul_of_nonneg_right (by dsimp only [U]; linarith) hsqN_pos.le)
      calc 2 * Δ * (a * (s1 - 1) + b * (s2 - 1))
          ≤ 2 * (U * Real.sqrt N) * (2 * U) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΔU zero_le_two) hlin hlin_nn (by positivity)
        _ = 4 * U ^ 2 * Real.sqrt N := by ring
    have ht2 : |8 - (s1 + 1) ^ 2 - (s2 + 1) ^ 2| ≤ U ^ 2 * Real.sqrt N := by
      have hs1_sq : 4 ≤ (s1 + 1) ^ 2 :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      have hs2_sq : 4 ≤ (s2 + 1) ^ 2 :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      have hneg : 8 - (s1 + 1) ^ 2 - (s2 + 1) ^ 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      have hsq : (s1 + 1) ^ 2 + (s2 + 1) ^ 2 - 8 ≤ U ^ 2 := by
        have hsum_le : (s1 + 1) + (s2 + 1) ≤ U := by dsimp only [U]; linarith
        have hsum_sq : ((s1 + 1) + (s2 + 1)) ^ 2 ≤ U ^ 2 :=
          pow_le_pow_left₀ (by linarith) hsum_le 2
        have hcr : 0 ≤ 2 * (s1 + 1) * (s2 + 1) := by positivity
        linarith [show ((s1 + 1) + (s2 + 1)) ^ 2 =
          (s1 + 1) ^ 2 + (s2 + 1) ^ 2 + 2 * (s1 + 1) * (s2 + 1) by ring]
      have hU2_le : U ^ 2 ≤ U ^ 2 * Real.sqrt N :=
        le_mul_of_one_le_right (sq_nonneg U) hsqN_ge1
      linarith
    have hU23 : U ^ 2 ≤ U ^ 3 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hU1 (sq_nonneg U)
    have hU23' : 5 * U ^ 2 * Real.sqrt N ≤ 5 * U ^ 3 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU23 (by norm_num)) hsqN_pos.le
    linarith [abs_add_le (2 * Δ * (a * (s1 - 1) + b * (s2 - 1)))
      (8 - (s1 + 1) ^ 2 - (s2 + 1) ^ 2)]
  have hnum_err : |num_ex - num_tg| ≤ 205 * U ^ 3 * Real.sqrt N := by
    have hc4 : (c + 4) ^ 3 ≤ U ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [U]; linarith) 3
    have hsplit : num_ex - num_tg =
        (2 * det ^ 2 / (A * B + dot) - (4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N) +
        (((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2)) -
          (-4 * N * (a * (s1 - 1) + b * (s2 - 1)))) := by
      dsimp only [num_ex, num_tg]; ring
    rw [hsplit]
    have htri := abs_add_le
      (2 * det ^ 2 / (A * B + dot) - (4 * a ^ 2 * b ^ 2 / S) * c ^ 2 * N)
      (((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2)) -
        (-4 * N * (a * (s1 - 1) + b * (s2 - 1))))
    have hc4N : 200 * (c + 4) ^ 3 * Real.sqrt N ≤ 200 * U ^ 3 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc4 (by norm_num)) hsqN_pos.le
    linarith
  exact ⟨hlag, hnum_err⟩

/-- Pure real-variable Lagrange identity core: bounds `|(A + B - C) - R| ≤ 72 * U ^ 3 / √N`. -/
private lemma df_slope_lagrange_core {a b c s1 s2 N Δ : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hc : 0 ≤ c) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hN1 : 1 ≤ N)
    (hΔ_nn : 0 ≤ Δ) (hΔ_leN : 4 * Δ ≤ N)
    (hΔ_ub : Δ ≤ c * Real.sqrt N) (hΔ_lb : c * Real.sqrt N - 1 < Δ) :
    let S : ℝ := a ^ 2 + b ^ 2
    let sqS : ℝ := Real.sqrt S
    let A : ℝ := Real.sqrt ((a * N + 1) ^ 2 + (b * (N - Δ) + 1) ^ 2)
    let B : ℝ := Real.sqrt ((a * (N - Δ) + 1) ^ 2 + (b * N + 1) ^ 2)
    let C : ℝ := Real.sqrt ((a * (2 * N - Δ) + (s1 + 1)) ^ 2 + (b * (2 * N - Δ) + (s2 + 1)) ^ 2)
    let R : ℝ := ((a ^ 2 * b ^ 2 / S) * c ^ 2 - (a * (s1 - 1) + b * (s2 - 1))) / sqS
    |(A + B - C) - R| ≤ 72 * (c + s1 + s2 + 4) ^ 3 / Real.sqrt N := by
  intro S sqS A B C R
  obtain ⟨hA_lo, hA_hi, hB_lo, hB_hi, hC_lo, hC_hi, _, _, _, _, _⟩ :=
    df_slope_abc_bounds ha1 ha2 hb1 hb2 hs1 hs2 hN1 hΔ_nn hΔ_leN
  obtain ⟨hlag, hnum_err⟩ :=
    df_slope_lagrange_part2 ha1 ha2 hb1 hb2 hc hs1 hs2 hN1 hΔ_nn hΔ_leN hΔ_ub hΔ_lb
  have hN_pos : 0 < N := by linarith
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hN1
  have hsqN_pos : 0 < Real.sqrt N := by linarith
  have hsqN_sq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  have ha2_hi : a ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) ha2 2).trans_eq (by norm_num)
  have hb2_hi : b ^ 2 ≤ 4 := (pow_le_pow_left₀ (by linarith) hb2 2).trans_eq (by norm_num)
  have hS_ge2 : 2 ≤ S := by
    have ha2_lo : 1 ≤ a ^ 2 := one_le_pow₀ ha1
    have hb2_lo : 1 ≤ b ^ 2 := one_le_pow₀ hb1
    dsimp only [S]; linarith
  have hsqS_ge1 : 1 ≤ sqS := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
  set U : ℝ := c + s1 + s2 + 4
  let x1 : ℝ := a * N + 1; let x2 : ℝ := b * (N - Δ) + 1
  let y1 : ℝ := a * (N - Δ) + 1; let y2 : ℝ := b * N + 1
  let z1 : ℝ := a * (2 * N - Δ) + (s1 + 1); let z2 : ℝ := b * (2 * N - Δ) + (s2 + 1)
  let dot : ℝ := x1 * y1 + x2 * y2
  let det : ℝ := x1 * y2 - x2 * y1
  let num_ex : ℝ := 2 * det ^ 2 / (A * B + dot) +
    ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (z1 ^ 2 + z2 ^ 2))
  let num_tg : ℝ := 4 * ((a ^ 2 * b ^ 2 / S) * c ^ 2 - (a * (s1 - 1) + b * (s2 - 1))) * N
  have hden_lo : 3 * sqS * N ≤ A + B + C := by
    have h1 : 3 * sqS * N ≤ sqS * (N - Δ) + sqS * (N - Δ) + sqS * (2 * N - Δ) := by
      have hsqS_nn : 0 ≤ sqS := Real.sqrt_nonneg _
      have h4 : 0 ≤ sqS * (N - 3 * Δ) := mul_nonneg hsqS_nn (by linarith)
      linarith [show sqS * (N - Δ) + sqS * (N - Δ) + sqS * (2 * N - Δ) =
        3 * sqS * N + sqS * (N - 3 * Δ) by ring]
    linarith
  have hden_pos : 0 < A + B + C := lt_of_lt_of_le (by positivity) hden_lo
  have hden_err : |(A + B + C) - 4 * sqS * N| ≤ 3 * sqS * U * Real.sqrt N := by
    have hsqS_nn : 0 ≤ sqS := Real.sqrt_nonneg _
    have hsqSΔ_nn : 0 ≤ sqS * Δ := mul_nonneg hsqS_nn hΔ_nn
    have h1 : |A - sqS * N| ≤ sqS * (Δ + 1) := by
      rw [abs_le]; constructor <;> linarith [show sqS * (N - Δ) = sqS * N - sqS * Δ by ring,
        show sqS * (N + 1) = sqS * N + sqS by ring, show sqS * (Δ + 1) = sqS * Δ + sqS by ring]
    have h2 : |B - sqS * N| ≤ sqS * (Δ + 1) := by
      rw [abs_le]; constructor <;> linarith [show sqS * (N - Δ) = sqS * N - sqS * Δ by ring,
        show sqS * (N + 1) = sqS * N + sqS by ring, show sqS * (Δ + 1) = sqS * Δ + sqS by ring]
    have h3 : |C - 2 * sqS * N| ≤ sqS * Δ + (s1 + s2 + 2) := by
      rw [abs_le]; constructor <;> linarith [show sqS * (2 * N - Δ) = 2 * sqS * N - sqS * Δ by ring]
    have hsplit : (A + B + C) - 4 * sqS * N =
        (A - sqS * N) + (B - sqS * N) + (C - 2 * sqS * N) := by ring
    rw [hsplit]
    have ht := abs_add_le ((A - sqS * N) + (B - sqS * N)) (C - 2 * sqS * N)
    have ht2 := abs_add_le (A - sqS * N) (B - sqS * N)
    have hΔ_le : 3 * sqS * Δ ≤ 3 * sqS * c * Real.sqrt N := by
      calc 3 * sqS * Δ ≤ 3 * sqS * (c * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hΔ_ub (by positivity)
        _ = 3 * sqS * c * Real.sqrt N := by ring
    have hs12 : 2 * sqS + (s1 + s2 + 2) ≤ 3 * sqS * (s1 + s2 + 4) * Real.sqrt N := by
      have ha : 2 * sqS + (s1 + s2 + 2) ≤ 3 * sqS * (s1 + s2 + 4) := by
        have : s1 + s2 + 2 ≤ sqS * (s1 + s2 + 2) := le_mul_of_one_le_left (by linarith) hsqS_ge1
        linarith [show 3 * sqS * (s1 + s2 + 4) =
          sqS * (s1 + s2 + 2) + 2 * sqS * (s1 + s2) + 10 * sqS by ring,
          show 0 ≤ 2 * sqS * (s1 + s2) by positivity]
      exact ha.trans (le_mul_of_one_le_right (by positivity) hsqN_ge1)
    linarith [show 3 * sqS * U * Real.sqrt N =
      3 * sqS * c * Real.sqrt N + 3 * sqS * (s1 + s2 + 4) * Real.sqrt N by dsimp only [U]; ring,
      show sqS * (Δ + 1) + sqS * (Δ + 1) + (sqS * Δ + (s1 + s2 + 2)) =
        3 * sqS * Δ + (2 * sqS + (s1 + s2 + 2)) by ring]
  have hR_bd : |R| ≤ 2 * U ^ 2 / sqS := by
    dsimp only [R]
    rw [abs_div, abs_of_pos (by linarith : 0 < sqS)]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have habS : a ^ 2 * b ^ 2 / S ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h1' : a ^ 2 * b ^ 2 ≤ 4 * b ^ 2 := mul_le_mul_of_nonneg_right ha2_hi (sq_nonneg b)
      have h2' : a ^ 2 * b ^ 2 ≤ 4 * a ^ 2 := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hb2_hi (sq_nonneg a)
      dsimp only [S]; linarith
    have h1 : 0 ≤ (a ^ 2 * b ^ 2 / S) * c ^ 2 := by positivity
    have h2 : 0 ≤ a * (s1 - 1) + b * (s2 - 1) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    have h1_ub : (a ^ 2 * b ^ 2 / S) * c ^ 2 ≤ 2 * U ^ 2 := by
      have hcU : c ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hc (by dsimp only [U]; linarith) 2
      exact mul_le_mul habS hcU (sq_nonneg c) zero_le_two
    have h2_ub : a * (s1 - 1) + b * (s2 - 1) ≤ 2 * U ^ 2 := by
      have hU1 : 1 ≤ U := by dsimp only [U]; linarith
      have h1' : a * (s1 - 1) ≤ 2 * (s1 - 1) := mul_le_mul_of_nonneg_right ha2 (by linarith)
      have h2' : b * (s2 - 1) ≤ 2 * (s2 - 1) := mul_le_mul_of_nonneg_right hb2 (by linarith)
      have hU_sq : U ≤ U ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hU1 (by linarith : 0 ≤ U)
      have hlin : a * (s1 - 1) + b * (s2 - 1) ≤ 2 * U := by dsimp only [U]; linarith
      linarith
    rw [abs_le]; constructor <;> linarith
  have hquot : (A + B - C) - R =
      ((num_ex - num_tg) - R * ((A + B + C) - 4 * sqS * N)) / (A + B + C) := by
    have hlag' : A + B - C = num_ex / (A + B + C) := hlag
    have hR_eq : num_tg = R * (4 * sqS * N) := by
      dsimp only [num_tg, R]; field_simp [(show sqS ≠ 0 by linarith)]
    rw [hlag', hR_eq]
    field_simp [hden_pos.ne']
    ring
  rw [hquot, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have htermR : |R * ((A + B + C) - 4 * sqS * N)| ≤ 6 * U ^ 3 * Real.sqrt N := by
    rw [abs_mul]
    calc |R| * |(A + B + C) - 4 * sqS * N|
        ≤ (2 * U ^ 2 / sqS) * (3 * sqS * U * Real.sqrt N) :=
          mul_le_mul hR_bd hden_err (abs_nonneg _) (by positivity)
      _ = 6 * U ^ 3 * Real.sqrt N := by field_simp [(show sqS ≠ 0 by linarith)]; ring
  have hnum_tot : |(num_ex - num_tg) - R * ((A + B + C) - 4 * sqS * N)| ≤
      211 * U ^ 3 * Real.sqrt N := by
    linarith [abs_sub (num_ex - num_tg) (R * ((A + B + C) - 4 * sqS * N))]
  refine hnum_tot.trans ?_
  calc 211 * U ^ 3 * Real.sqrt N
      ≤ 216 * U ^ 3 * Real.sqrt N := by
        have hU3 : 0 ≤ U ^ 3 * Real.sqrt N := by dsimp only [U]; positivity
        linarith [show 211 * U ^ 3 * Real.sqrt N = 211 * (U ^ 3 * Real.sqrt N) by ring,
          show 216 * U ^ 3 * Real.sqrt N = 216 * (U ^ 3 * Real.sqrt N) by ring]
    _ = (72 * U ^ 3 / Real.sqrt N) * (3 * Real.sqrt N ^ 2) := by
        field_simp [hsqN_pos.ne']; ring
    _ = (72 * U ^ 3 / Real.sqrt N) * (3 * N) := by rw [hsqN_sq]
    _ ≤ (72 * U ^ 3 / Real.sqrt N) * (A + B + C) := by
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [U]; positivity)
        have h1 : 3 * N ≤ 3 * sqS * N :=
          mul_le_mul_of_nonneg_right (by linarith) hN_pos.le
        have h2 : sqS * N ≤ 4 * sqS * N := by
          have : 0 ≤ sqS * N := by positivity
          linarith
        linarith [hden_lo]

/-- **Unified 2D Lagrange Identity Frequency Error Bound** (covers configs `(1,1)`, `(2,1)`,
`(1,2)`, and both zero-mode configs in one shot). -/
lemma abs_slope_freq_diff_sub_rate_le {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c)
    {α β s₁ s₂ N_idx : ℕ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hN1 : 1 ≤ N_idx)
    (hΔ_le : 4 * symDelta c N_idx ≤ N_idx) (_hs_le : 4 * (s₁ + s₂ + 2) ≤ N_idx) :
    let K : ℕ := symK c N_idx
    let lam1 : ℝ := faceHarmFreq L (α * N_idx) (β * K)
    let lam2 : ℝ := faceHarmFreq L (α * K) (β * N_idx)
    let lam0 : ℝ := faceHarmFreq L (α * (N_idx + K) + s₁) (β * (N_idx + K) + s₂)
    |lam1 + lam2 - lam0 - slopeLaplaceRate L α β c s₁ s₂| ≤
      (72 * Real.pi / L) * (c + (s₁ : ℝ) + (s₂ : ℝ) + 4) ^ 3 / Real.sqrt (N_idx : ℝ) ∧
    |(lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) -
        Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)| ≤
      3 * (c + 2) / Real.sqrt (N_idx : ℝ) ∧
    lam1 ≤ lam0 ∧ lam2 ≤ lam0 ∧
    (Real.pi / L) * (N_idx : ℝ) ≤ lam1 ∧
    (Real.pi / L) * (N_idx : ℝ) ≤ lam2 ∧
    (2 * Real.pi / L) * (N_idx : ℝ) ≤ lam0 := by
  intro K lam1 lam2 lam0
  have ha1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα1
  have ha2 : (α : ℝ) ≤ 2 := by exact_mod_cast hα2
  have hb1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ1
  have hb2 : (β : ℝ) ≤ 2 := by exact_mod_cast hβ2
  have hs1r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs2r : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
  have hN1r : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
  have hΔ_nn : (0 : ℝ) ≤ (symDelta c N_idx : ℝ) := Nat.cast_nonneg _
  have hΔ_leN : 4 * (symDelta c N_idx : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hΔ_le
  have hΔ_ub : (symDelta c N_idx : ℝ) ≤ c * Real.sqrt (N_idx : ℝ) :=
    Nat.floor_le (by positivity)
  have hΔ_lb : c * Real.sqrt (N_idx : ℝ) - 1 < (symDelta c N_idx : ℝ) := by
    have := Nat.lt_floor_add_one (c * Real.sqrt (N_idx : ℝ))
    unfold symDelta; linarith
  have hK_cast : (K : ℝ) = (N_idx : ℝ) - (symDelta c N_idx : ℝ) :=
    Nat.cast_sub (by omega : symDelta c N_idx ≤ N_idx)
  obtain ⟨hA_lo, hA_hi, hB_lo, hB_hi, _, _, hA_le_C, hB_le_C, hA_ge_N, hB_ge_N, hC_ge_2N⟩ :=
    df_slope_abc_bounds ha1 ha2 hb1 hb2 hs1r hs2r hN1r hΔ_nn hΔ_leN
  have hcore := df_slope_lagrange_core ha1 ha2 hb1 hb2 hc hs1r hs2r hN1r hΔ_nn hΔ_leN hΔ_ub hΔ_lb
  set A : ℝ := Real.sqrt (((α : ℝ) * (N_idx : ℝ) + 1) ^ 2 +
    ((β : ℝ) * ((N_idx : ℝ) - (symDelta c N_idx : ℝ)) + 1) ^ 2)
  set B : ℝ := Real.sqrt (((α : ℝ) * ((N_idx : ℝ) - (symDelta c N_idx : ℝ)) + 1) ^ 2 +
    ((β : ℝ) * (N_idx : ℝ) + 1) ^ 2)
  set C : ℝ := Real.sqrt (((α : ℝ) * (2 * (N_idx : ℝ) - (symDelta c N_idx : ℝ)) +
      ((s₁ : ℝ) + 1)) ^ 2 +
    ((β : ℝ) * (2 * (N_idx : ℝ) - (symDelta c N_idx : ℝ)) + ((s₂ : ℝ) + 1)) ^ 2)
  set sqS : ℝ := Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)
  have hlam1_eq : lam1 = (Real.pi / L) * A := by
    dsimp only [lam1, A]; unfold faceHarmFreq; push_cast; rw [hK_cast]
  have hlam2_eq : lam2 = (Real.pi / L) * B := by
    dsimp only [lam2, B]; unfold faceHarmFreq; push_cast; rw [hK_cast]
  have hlam0_eq : lam0 = (Real.pi / L) * C := by
    dsimp only [lam0, C]; unfold faceHarmFreq; push_cast; rw [hK_cast]
    congr 1; congr 1; ring
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := by linarith
  have hsqN_ge1 : (1 : ℝ) ≤ Real.sqrt (N_idx : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hN1r
  have hsqN_pos : (0 : ℝ) < Real.sqrt (N_idx : ℝ) := by linarith
  have hsqN_sq : Real.sqrt (N_idx : ℝ) ^ 2 = (N_idx : ℝ) := Real.sq_sqrt hN_pos.le
  have hsqS_le3 : sqS ≤ 3 :=
    (Real.sqrt_le_sqrt (by nlinarith : (α : ℝ) ^ 2 + (β : ℝ) ^ 2 ≤ 9)).trans_eq (by norm_num)
  have hpart1 : |lam1 + lam2 - lam0 - slopeLaplaceRate L α β c s₁ s₂| ≤
      (72 * Real.pi / L) * (c + (s₁ : ℝ) + (s₂ : ℝ) + 4) ^ 3 / Real.sqrt (N_idx : ℝ) := by
    have hrew : lam1 + lam2 - lam0 - slopeLaplaceRate L α β c s₁ s₂ =
        (Real.pi / L) * ((A + B - C) -
          (((α : ℝ) ^ 2 * (β : ℝ) ^ 2 / ((α : ℝ) ^ 2 + (β : ℝ) ^ 2)) * c ^ 2 -
            ((α : ℝ) * ((s₁ : ℝ) - 1) + (β : ℝ) * ((s₂ : ℝ) - 1))) / sqS) := by
      rw [hlam1_eq, hlam2_eq, hlam0_eq]
      unfold slopeLaplaceRate; dsimp only [sqS]
      field_simp [hL.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) <
        (α : ℝ) ^ 2 + (β : ℝ) ^ 2)).ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    calc (Real.pi / L) * _ ≤ (Real.pi / L) *
          (72 * (c + (s₁ : ℝ) + (s₂ : ℝ) + 4) ^ 3 / Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = _ := by ring
  have hpart2 : |(lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) - sqS| ≤
      3 * (c + 2) / Real.sqrt (N_idx : ℝ) := by
    rw [hlam1_eq, hlam2_eq]
    have hsimp : ((Real.pi / L) * A + (Real.pi / L) * B) / (2 * (Real.pi / L) * (N_idx : ℝ)) -
        sqS = ((A - sqS * (N_idx : ℝ)) + (B - sqS * (N_idx : ℝ))) / (2 * (N_idx : ℝ)) := by
      field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring
    rw [hsimp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N_idx : ℝ))]
    have hsqS_nn : 0 ≤ sqS := Real.sqrt_nonneg _
    have hsqSΔ_nn : 0 ≤ sqS * (symDelta c N_idx : ℝ) := mul_nonneg hsqS_nn hΔ_nn
    have hsub_eq : sqS * ((N_idx : ℝ) - (symDelta c N_idx : ℝ)) =
        sqS * (N_idx : ℝ) - sqS * (symDelta c N_idx : ℝ) := by ring
    have hadd_eq : sqS * ((N_idx : ℝ) + 1) = sqS * (N_idx : ℝ) + sqS := by ring
    have herr_eq : sqS * ((symDelta c N_idx : ℝ) + 1) =
        sqS * (symDelta c N_idx : ℝ) + sqS := by ring
    have hA_err : |A - sqS * (N_idx : ℝ)| ≤ sqS * ((symDelta c N_idx : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    have hB_err : |B - sqS * (N_idx : ℝ)| ≤ sqS * ((symDelta c N_idx : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    have hnum : |(A - sqS * (N_idx : ℝ)) + (B - sqS * (N_idx : ℝ))| ≤
        2 * (3 * (c + 2) * Real.sqrt (N_idx : ℝ)) := by
      have h1 := abs_add_le (A - sqS * (N_idx : ℝ)) (B - sqS * (N_idx : ℝ))
      have hΔ1 : (symDelta c N_idx : ℝ) + 1 ≤ (c + 2) * Real.sqrt (N_idx : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hsqN_ge1 (by norm_num : (0 : ℝ) ≤ 2)]
      have hmul : sqS * ((symDelta c N_idx : ℝ) + 1) ≤
          3 * ((c + 2) * Real.sqrt (N_idx : ℝ)) :=
        mul_le_mul hsqS_le3 hΔ1 (by positivity) (by norm_num)
      linarith
    rw [div_le_div_iff₀ (by positivity) hsqN_pos]
    calc |(A - sqS * (N_idx : ℝ)) + (B - sqS * (N_idx : ℝ))| * Real.sqrt (N_idx : ℝ)
        ≤ (2 * (3 * (c + 2) * Real.sqrt (N_idx : ℝ))) * Real.sqrt (N_idx : ℝ) :=
          mul_le_mul_of_nonneg_right hnum hsqN_pos.le
      _ = 3 * (c + 2) * (2 * Real.sqrt (N_idx : ℝ) ^ 2) := by ring
      _ = 3 * (c + 2) * (2 * (N_idx : ℝ)) := by rw [hsqN_sq]
  refine ⟨hpart1, hpart2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlam1_eq, hlam0_eq]; exact mul_le_mul_of_nonneg_left hA_le_C (by positivity)
  · rw [hlam2_eq, hlam0_eq]; exact mul_le_mul_of_nonneg_left hB_le_C (by positivity)
  · rw [hlam1_eq]; exact mul_le_mul_of_nonneg_left hA_ge_N (by positivity)
  · rw [hlam2_eq]; exact mul_le_mul_of_nonneg_left hB_ge_N (by positivity)
  · rw [hlam0_eq]
    calc (2 * Real.pi / L) * (N_idx : ℝ) = (Real.pi / L) * (2 * (N_idx : ℝ)) := by ring
      _ ≤ (Real.pi / L) * C := mul_le_mul_of_nonneg_left hC_ge_2N (by positivity)
lemma df_abs_dirSine1D_le {L : ℝ} (n : ℕ) (t : ℝ) :
    |dirSine1D L n t| ≤ Real.sqrt (2 / L) := by
  unfold dirSine1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

private lemma df_dirDerivR_mul_exp0 {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    {r L : ℝ} {j : Fin 3} (hj : j ≠ 0) (x : R3) :
    dirDerivR b3 j (fun y : R3 => W y * Real.exp (r * (y 0 + L / 2))) x =
      dirDerivR b3 j W x * Real.exp (r * (x 0 + L / 2)) := by
  have hprod : ContDiff ℝ 1 (fun y : R3 => W y * Real.exp (r * (y 0 + L / 2))) :=
    hW.mul (Real.contDiff_exp.comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add
        contDiff_const)))
  have hline : ∀ (f : R3 → ℝ), ContDiff ℝ 1 f →
      dirDerivR b3 j f x = deriv (fun t : ℝ => f (x + t • b3 j)) 0 := fun f hf => by
    have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have hfd0 : HasFDerivAt f (fderiv ℝ f (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
      simpa using (hf.differentiable (by norm_num) x).hasFDerivAt
    unfold dirDerivR
    simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
  rw [hline _ hprod, hline _ hW]
  have h0_c : ∀ t : ℝ, (x + t • b3 j) 0 = x 0 := fun t => by
    have hne : (0 : Fin 3) ≠ j := hj.symm
    simp [b3, EuclideanSpace.basisFun_apply, hne]
  have hfun : (fun t : ℝ => W (x + t • b3 j) * Real.exp (r * ((x + t • b3 j) 0 + L / 2))) =
      fun t => W (x + t • b3 j) * Real.exp (r * (x 0 + L / 2)) := funext fun t => by rw [h0_c t]
  rw [hfun, deriv_mul_const_field]

/-- Linear combination of two continuous box integrals, avoiding `Integrable.add` Pi-mismatch. -/
private lemma df_box_lincomb2 {L c₁ c₂ : ℝ} {f₁ f₂ F : R3 → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hpt : ∀ x, c₁ * f₁ x + c₂ * f₂ x = F x) :
    c₁ * (∫ x in boxSetND b3 L, f₁ x) + c₂ * (∫ x in boxSetND b3 L, f₂ x) =
      ∫ x in boxSetND b3 L, F x := by
  have i₁ := (integrableOn_boxSetND_of_continuousR b3 L h₁).const_mul c₁
  have i₂ := (integrableOn_boxSetND_of_continuousR b3 L h₂).const_mul c₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x

/-- Linear combination of three continuous box integrals. -/
private lemma df_box_lincomb3 {L c₁ c₂ c₃ : ℝ} {f₁ f₂ f₃ F : R3 → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (hpt : ∀ x, c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x = F x) :
    c₁ * (∫ x in boxSetND b3 L, f₁ x) + c₂ * (∫ x in boxSetND b3 L, f₂ x) +
      c₃ * (∫ x in boxSetND b3 L, f₃ x) = ∫ x in boxSetND b3 L, F x := by
  have h12 := df_box_lincomb2 (L := L) h₁ h₂ (F := fun x => c₁ * f₁ x + c₂ * f₂ x) fun _ => rfl
  rw [h12]
  have h12c : Continuous (fun x => c₁ * f₁ x + c₂ * f₂ x) :=
    (continuous_const.mul h₁).add (continuous_const.mul h₂)
  simpa only [one_mul] using df_box_lincomb2 (L := L) (c₁ := 1) (c₂ := c₃) h12c h₃
    (F := F) fun x => by simpa only [one_mul] using hpt x

/-- Linear combination of four continuous box integrals. -/
private lemma df_box_lincomb4 {L c₁ c₂ c₃ c₄ : ℝ} {f₁ f₂ f₃ f₄ F : R3 → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄)
    (hpt : ∀ x, c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x = F x) :
    c₁ * (∫ x in boxSetND b3 L, f₁ x) + c₂ * (∫ x in boxSetND b3 L, f₂ x) +
      c₃ * (∫ x in boxSetND b3 L, f₃ x) + c₄ * (∫ x in boxSetND b3 L, f₄ x) =
      ∫ x in boxSetND b3 L, F x := by
  have h123 := df_box_lincomb3 (L := L) h₁ h₂ h₃
    (F := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) fun _ => rfl
  rw [h123]
  have h123c : Continuous (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) :=
    ((continuous_const.mul h₁).add (continuous_const.mul h₂)).add (continuous_const.mul h₃)
  simpa only [one_mul] using df_box_lincomb2 (L := L) (c₁ := 1) (c₂ := c₄) h123c h₄
    (F := F) fun x => by simpa only [one_mul] using hpt x

/-- Linear combination of six continuous box integrals. -/
private lemma df_box_lincomb6 {L c₁ c₂ c₃ c₄ c₅ c₆ : ℝ}
    {f₁ f₂ f₃ f₄ f₅ f₆ F : R3 → ℝ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (h₄ : Continuous f₄) (h₅ : Continuous f₅) (h₆ : Continuous f₆)
    (hpt : ∀ x, c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x + c₆ * f₆ x = F x) :
    c₁ * (∫ x in boxSetND b3 L, f₁ x) + c₂ * (∫ x in boxSetND b3 L, f₂ x) +
      c₃ * (∫ x in boxSetND b3 L, f₃ x) + c₄ * (∫ x in boxSetND b3 L, f₄ x) +
      c₅ * (∫ x in boxSetND b3 L, f₅ x) + c₆ * (∫ x in boxSetND b3 L, f₆ x) =
      ∫ x in boxSetND b3 L, F x := by
  have h14 := df_box_lincomb4 (L := L) h₁ h₂ h₃ h₄
    (F := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) fun _ => rfl
  rw [h14]
  have h14c : Continuous (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) :=
    (((continuous_const.mul h₁).add (continuous_const.mul h₂)).add
      (continuous_const.mul h₃)).add (continuous_const.mul h₄)
  simpa only [one_mul] using df_box_lincomb3 (L := L) (c₁ := 1) (c₂ := c₅) (c₃ := c₆) h14c h₅ h₆
    (F := F) fun x => by simpa only [one_mul] using hpt x

/-- 6-term factorization bounding the high-frequency tangential error of a double 3-sine product. -/
private lemma df_triple_sine_prod_err {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    (hdG2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {a₁ b₁ a₂ b₂ p q N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1) :
    |4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
          (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
          (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) -
        (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) * dirSine1D L q (x 2))| ≤
      (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  set R₂ : ℝ → ℝ := fun t => dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t -
    dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t
  set g₂ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * (-dirSine1D L q t + R₂ t)
  have hg₂_c : Continuous g₂ := by
    dsimp only [g₂, R₂]
    exact continuous_const.mul ((((dirSine1D_contDiff L q).continuous.neg).add
      (((dirSine1D_contDiff L _).continuous.add (dirSine1D_contDiff L _).continuous).sub
        (dirSine1D_contDiff L _).continuous)))
  have hg₂_b : ∀ t, |g₂ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [g₂, R₂]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := df_abs_dirSine1D_le (L := L) q t
    have h2 := df_abs_dirSine1D_le (L := L) (2 * a₂ + q + 2) t
    have h3 := df_abs_dirSine1D_le (L := L) (2 * b₂ + q + 2) t
    have h4 := df_abs_dirSine1D_le (L := L) (2 * a₂ + 2 * b₂ + q + 4) t
    have ht1 := abs_add_le (-dirSine1D L q t)
      (dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t -
        dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t)
    have ht2 := abs_sub (dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t)
      (dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t)
    have ht3 := abs_add_le (dirSine1D L (2 * a₂ + q + 2) t) (dirSine1D L (2 * b₂ + q + 2) t)
    rw [abs_neg] at ht1; linarith
  have hcont : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => G x * f₁ (x 1) * f₂ (x 2)) := fun f₁ f₂ hf₁ hf₂ =>
    (hG.continuous.mul (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hdiff_eq : 4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) -
      (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) * dirSine1D L q (x 2)) =
      (-1) * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) *
        dirSine1D L (2 * a₂ + q + 2) (x 2)) +
      (-1) * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) *
        dirSine1D L (2 * b₂ + q + 2) (x 2)) +
      1 * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) *
        dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2)) +
      4 * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + p + 2) (x 1) * g₂ (x 2)) +
      4 * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + p + 2) (x 1) * g₂ (x 2)) +
      (-4) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) *
        g₂ (x 2)) := by
    have hL1 : Continuous (fun x : R3 => G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) :=
      hcont _ _
        (((dirSine1D_contDiff L a₁).continuous.mul (dirSine1D_contDiff L b₁).continuous).mul
          (dirSine1D_contDiff L _).continuous)
        (((dirSine1D_contDiff L a₂).continuous.mul (dirSine1D_contDiff L b₂).continuous).mul
          (dirSine1D_contDiff L _).continuous)
    have hL2 := hcont _ _ (dirSine1D_contDiff L p).continuous (dirSine1D_contDiff L q).continuous
    have hlhs := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2) (c₂ := -1) hL1 hL2
      (F := fun x => 4 * L ^ 2 * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) -
        G x * dirSine1D L p (x 1) * dirSine1D L q (x 2)) fun _ => by ring
    have hrhs := df_box_lincomb6 (L := L) (c₁ := -1) (c₂ := -1) (c₃ := 1)
      (c₄ := 4) (c₅ := 4) (c₆ := -4)
      (hcont _ _ (dirSine1D_contDiff L p).continuous
        (dirSine1D_contDiff L (2 * a₂ + q + 2)).continuous)
      (hcont _ _ (dirSine1D_contDiff L p).continuous
        (dirSine1D_contDiff L (2 * b₂ + q + 2)).continuous)
      (hcont _ _ (dirSine1D_contDiff L p).continuous
        (dirSine1D_contDiff L (2 * a₂ + 2 * b₂ + q + 4)).continuous)
      (hcont _ _ (dirSine1D_contDiff L (2 * a₁ + p + 2)).continuous hg₂_c)
      (hcont _ _ (dirSine1D_contDiff L (2 * b₁ + p + 2)).continuous hg₂_c)
      (hcont _ _ (dirSine1D_contDiff L (2 * a₁ + 2 * b₁ + p + 4)).continuous hg₂_c)
      (F := fun x => 4 * L ^ 2 * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) -
        G x * dirSine1D L p (x 1) * dirSine1D L q (x 2)) fun x => by
        rw [dirSine1D_mul_three_plus hL a₁ b₁ p (x 1), dirSine1D_mul_three_plus hL a₂ b₂ q (x 2)]
        dsimp only [g₂, R₂]; field_simp [hL.ne']; ring
    linarith
  rw [hdiff_eq]
  have hinv_le : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj => by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le)
  have hb1 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    (dirSine1D_contDiff L p).continuous (df_abs_dirSine1D_le p) (2 * a₂ + q + 2)).trans
    (hinv_le _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    (dirSine1D_contDiff L p).continuous (df_abs_dirSine1D_le p) (2 * b₂ + q + 2)).trans
    (hinv_le _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    (dirSine1D_contDiff L p).continuous (df_abs_dirSine1D_le p) (2 * a₂ + 2 * b₂ + q + 4)).trans
    (hinv_le _ (by omega))
  have hb4 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hg₂_c hg₂_b (2 * a₁ + p + 2)).trans (hinv_le _ (by omega))
  have hb5 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hg₂_c hg₂_b (2 * b₁ + p + 2)).trans (hinv_le _ (by omega))
  have hb6 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hg₂_c hg₂_b (2 * a₁ + 2 * b₁ + p + 4)).trans (hinv_le _ (by omega))
  set E := (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)
  have h15 : 15 * E = (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
    dsimp only [E]; ring
  rw [← h15]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  refine (htri _ _ _ _ _ _).trans ?_
  simp only [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- 6-term factorization bounding the high-freq error of the `x 1`-derivative 3-wave product. -/
private lemma df_triple_deriv1_prod_err {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    (hdG2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {a₁ b₁ a₂ b₂ p q N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1) :
    let wa : ℝ := Real.pi * ((a₁ : ℝ) + 1) / L
    let wb : ℝ := Real.pi * ((b₁ : ℝ) + 1) / L
    |4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
          ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
            wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
            dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
          (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) * dirSine1D L q (x 2))| ≤
      (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  intro wa wb
  have hwa_pos : 0 < wa := by dsimp only [wa]; positivity
  have hwb_pos : 0 < wb := by dsimp only [wb]; positivity
  have hdiff_le : |wa - wb| ≤ wa + wb := by rw [abs_le]; constructor <;> linarith
  set R₂ : ℝ → ℝ := fun t => dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t -
    dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t
  set g₂ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * (-dirSine1D L q t + R₂ t)
  have hg₂_c : Continuous g₂ := by
    dsimp only [g₂, R₂]
    exact continuous_const.mul ((((dirSine1D_contDiff L q).continuous.neg).add
      (((dirSine1D_contDiff L _).continuous.add (dirSine1D_contDiff L _).continuous).sub
        (dirSine1D_contDiff L _).continuous)))
  have hg₂_b : ∀ t, |g₂ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [g₂, R₂]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := df_abs_dirSine1D_le (L := L) q t
    have h2 := df_abs_dirSine1D_le (L := L) (2 * a₂ + q + 2) t
    have h3 := df_abs_dirSine1D_le (L := L) (2 * b₂ + q + 2) t
    have h4 := df_abs_dirSine1D_le (L := L) (2 * a₂ + 2 * b₂ + q + 4) t
    have ht1 := abs_add_le (-dirSine1D L q t)
      (dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t -
        dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t)
    have ht2 := abs_sub (dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t)
      (dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t)
    have ht3 := abs_add_le (dirSine1D L (2 * a₂ + q + 2) t) (dirSine1D L (2 * b₂ + q + 2) t)
    rw [abs_neg] at ht1; linarith
  have hcont : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => G x * f₁ (x 1) * f₂ (x 2)) := fun f₁ f₂ hf₁ hf₂ =>
    (hG.continuous.mul (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hdiff_eq : 4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) * dirSine1D L q (x 2)) =
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) *
        dirSine1D L (2 * a₂ + q + 2) (x 2)) +
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) *
        dirSine1D L (2 * b₂ + q + 2) (x 2)) +
      (-(wa + wb)) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) *
        dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2)) +
      (-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x *
        dirCos1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) * g₂ (x 2)) +
      (4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x *
        dirCos1D L (2 * a₁ + p + 2) (x 1) * g₂ (x 2)) +
      (-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x *
        dirCos1D L (2 * b₁ + p + 2) (x 1) * g₂ (x 2)) := by
    have hL1 : Continuous (fun x : R3 => G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) :=
      hcont _ _
        (((((continuous_const.mul (contDiff_dirCos1D L a₁).continuous).mul
          (dirSine1D_contDiff L b₁).continuous).add
          ((continuous_const.mul (dirSine1D_contDiff L a₁).continuous).mul
            (contDiff_dirCos1D L b₁).continuous)).mul (dirSine1D_contDiff L _).continuous))
        (((dirSine1D_contDiff L a₂).continuous.mul (dirSine1D_contDiff L b₂).continuous).mul
          (dirSine1D_contDiff L _).continuous)
    have hL2 := hcont _ _ (contDiff_dirCos1D L p).continuous (dirSine1D_contDiff L q).continuous
    have hlhs := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2) (c₂ := wa + wb) hL1 hL2
      (F := fun x => 4 * L ^ 2 * (G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * (G x * dirCos1D L p (x 1) * dirSine1D L q (x 2))) fun _ => rfl
    have hrhs := df_box_lincomb6 (L := L)
      (c₁ := wa + wb) (c₂ := wa + wb) (c₃ := -(wa + wb))
      (c₄ := -(4 * (wa + wb))) (c₅ := 4 * (wa - wb)) (c₆ := -(4 * (wa - wb)))
      (hcont _ _ (contDiff_dirCos1D L p).continuous
        (dirSine1D_contDiff L (2 * a₂ + q + 2)).continuous)
      (hcont _ _ (contDiff_dirCos1D L p).continuous
        (dirSine1D_contDiff L (2 * b₂ + q + 2)).continuous)
      (hcont _ _ (contDiff_dirCos1D L p).continuous
        (dirSine1D_contDiff L (2 * a₂ + 2 * b₂ + q + 4)).continuous)
      (hcont _ _ (contDiff_dirCos1D L (2 * a₁ + 2 * b₁ + p + 4)).continuous hg₂_c)
      (hcont _ _ (contDiff_dirCos1D L (2 * a₁ + p + 2)).continuous hg₂_c)
      (hcont _ _ (contDiff_dirCos1D L (2 * b₁ + p + 2)).continuous hg₂_c)
      (F := fun x => 4 * L ^ 2 * (G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * (G x * dirCos1D L p (x 1) * dirSine1D L q (x 2))) fun x => by
        rw [dirSine1D_deriv_mul_three_plus hL a₁ b₁ p (x 1),
          dirSine1D_mul_three_plus hL a₂ b₂ q (x 2)]
        dsimp only [wa, wb, g₂, R₂]; field_simp [hL.ne']; ring
    linarith
  rw [hdiff_eq]
  have hinv_s : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
      (by positivity)
  have hinv_c : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj => by
    calc (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG
        = (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (L * M_dG) := by ring
      _ ≤ (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
            (by linarith) (by positivity) (by positivity)
  have hb1 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    (contDiff_dirCos1D L p).continuous (abs_dirCos1D_le hL p) (2 * a₂ + q + 2)).trans
    (hinv_s _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    (contDiff_dirCos1D L p).continuous (abs_dirCos1D_le hL p) (2 * b₂ + q + 2)).trans
    (hinv_s _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    (contDiff_dirCos1D L p).continuous (abs_dirCos1D_le hL p) (2 * a₂ + 2 * b₂ + q + 4)).trans
    (hinv_s _ (by omega))
  have hb4 := (boxIntegral_mul_dirCos1D_coord1_gen_le hL hMdG hG hdG1 hg₂_c hg₂_b
    (2 * a₁ + 2 * b₁ + p + 4)).trans (hinv_c _ (by omega))
  have hb5 := (boxIntegral_mul_dirCos1D_coord1_gen_le hL hMdG hG hdG1 hg₂_c hg₂_b
    (2 * a₁ + p + 2)).trans (hinv_c _ (by omega))
  have hb6 := (boxIntegral_mul_dirCos1D_coord1_gen_le hL hMdG hG hdG1 hg₂_c hg₂_b
    (2 * b₁ + p + 2)).trans (hinv_c _ (by omega))
  set E := (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)
  have h15 : (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) =
      15 * (wa + wb) * E := by dsimp only [E]; ring
  rw [h15]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  refine (htri _ _ _ _ _ _).trans ?_
  have h5_bd : |(4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x *
      dirCos1D L (2 * a₁ + p + 2) (x 1) * g₂ (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb5 (abs_nonneg _)
      (by positivity)
  have h6_bd : |(-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x *
      dirCos1D L (2 * b₁ + p + 2) (x 1) * g₂ (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb6 (abs_nonneg _)
      (by positivity)
  have h1_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) *
      dirSine1D L (2 * a₂ + q + 2) (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb1 (by linarith)
  have h2_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) *
      dirSine1D L (2 * b₂ + q + 2) (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb2 (by linarith)
  have h3_b : |(-(wa + wb)) * (∫ x in boxSetND b3 L, G x * dirCos1D L p (x 1) *
      dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb3 (by linarith)
  have h4_b : |(-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x *
      dirCos1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) * g₂ (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb4 (by linarith)
  linarith

/-- Symmetric 6-term factorization for the `x 2`-derivative 3-wave product. -/
private lemma df_triple_deriv2_prod_err {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    (hdG2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {a₁ b₁ a₂ b₂ p q N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1) :
    let wa : ℝ := Real.pi * ((a₂ : ℝ) + 1) / L
    let wb : ℝ := Real.pi * ((b₂ : ℝ) + 1) / L
    |4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
          (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
          ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
            wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
            dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) * dirCos1D L q (x 2))| ≤
      (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  intro wa wb
  have hwa_pos : 0 < wa := by dsimp only [wa]; positivity
  have hwb_pos : 0 < wb := by dsimp only [wb]; positivity
  have hdiff_le : |wa - wb| ≤ wa + wb := by rw [abs_le]; constructor <;> linarith
  set R₁ : ℝ → ℝ := fun t => dirSine1D L (2 * a₁ + p + 2) t + dirSine1D L (2 * b₁ + p + 2) t -
    dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) t
  set g₁ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * (-dirSine1D L p t + R₁ t)
  have hg₁_c : Continuous g₁ := by
    dsimp only [g₁, R₁]
    exact continuous_const.mul ((((dirSine1D_contDiff L p).continuous.neg).add
      (((dirSine1D_contDiff L _).continuous.add (dirSine1D_contDiff L _).continuous).sub
        (dirSine1D_contDiff L _).continuous)))
  have hg₁_b : ∀ t, |g₁ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [g₁, R₁]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := df_abs_dirSine1D_le (L := L) p t
    have h2 := df_abs_dirSine1D_le (L := L) (2 * a₁ + p + 2) t
    have h3 := df_abs_dirSine1D_le (L := L) (2 * b₁ + p + 2) t
    have h4 := df_abs_dirSine1D_le (L := L) (2 * a₁ + 2 * b₁ + p + 4) t
    have ht1 := abs_add_le (-dirSine1D L p t)
      (dirSine1D L (2 * a₁ + p + 2) t + dirSine1D L (2 * b₁ + p + 2) t -
        dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) t)
    have ht2 := abs_sub (dirSine1D L (2 * a₁ + p + 2) t + dirSine1D L (2 * b₁ + p + 2) t)
      (dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) t)
    have ht3 := abs_add_le (dirSine1D L (2 * a₁ + p + 2) t) (dirSine1D L (2 * b₁ + p + 2) t)
    rw [abs_neg] at ht1; linarith
  have hcont : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => G x * f₁ (x 1) * f₂ (x 2)) := fun f₁ f₂ hf₁ hf₂ =>
    (hG.continuous.mul (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hdiff_eq : 4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1) * dirCos1D L q (x 2)) =
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + p + 2) (x 1) *
        dirCos1D L q (x 2)) +
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + p + 2) (x 1) *
        dirCos1D L q (x 2)) +
      (-(wa + wb)) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) *
        dirCos1D L q (x 2)) +
      (-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        dirCos1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2)) +
      (4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        dirCos1D L (2 * a₂ + q + 2) (x 2)) +
      (-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        dirCos1D L (2 * b₂ + q + 2) (x 2)) := by
    have hL1 : Continuous (fun x : R3 => G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + q + 2) (x 2))) :=
      hcont _ _
        (((dirSine1D_contDiff L a₁).continuous.mul (dirSine1D_contDiff L b₁).continuous).mul
          (dirSine1D_contDiff L _).continuous)
        (((((continuous_const.mul (contDiff_dirCos1D L a₂).continuous).mul
          (dirSine1D_contDiff L b₂).continuous).add
          ((continuous_const.mul (dirSine1D_contDiff L a₂).continuous).mul
            (contDiff_dirCos1D L b₂).continuous)).mul (dirSine1D_contDiff L _).continuous))
    have hL2 := hcont _ _ (dirSine1D_contDiff L p).continuous (contDiff_dirCos1D L q).continuous
    have hlhs := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2) (c₂ := wa + wb) hL1 hL2
      (F := fun x => 4 * L ^ 2 * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * (G x * dirSine1D L p (x 1) * dirCos1D L q (x 2))) fun _ => rfl
    have hrhs := df_box_lincomb6 (L := L)
      (c₁ := wa + wb) (c₂ := wa + wb) (c₃ := -(wa + wb))
      (c₄ := -(4 * (wa + wb))) (c₅ := 4 * (wa - wb)) (c₆ := -(4 * (wa - wb)))
      (hcont _ _ (dirSine1D_contDiff L (2 * a₁ + p + 2)).continuous
        (contDiff_dirCos1D L q).continuous)
      (hcont _ _ (dirSine1D_contDiff L (2 * b₁ + p + 2)).continuous
        (contDiff_dirCos1D L q).continuous)
      (hcont _ _ (dirSine1D_contDiff L (2 * a₁ + 2 * b₁ + p + 4)).continuous
        (contDiff_dirCos1D L q).continuous)
      (hcont _ _ hg₁_c (contDiff_dirCos1D L (2 * a₂ + 2 * b₂ + q + 4)).continuous)
      (hcont _ _ hg₁_c (contDiff_dirCos1D L (2 * a₂ + q + 2)).continuous)
      (hcont _ _ hg₁_c (contDiff_dirCos1D L (2 * b₂ + q + 2)).continuous)
      (F := fun x => 4 * L ^ 2 * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * (G x * dirSine1D L p (x 1) * dirCos1D L q (x 2))) fun x => by
        rw [dirSine1D_mul_three_plus hL a₁ b₁ p (x 1),
          dirSine1D_deriv_mul_three_plus hL a₂ b₂ q (x 2)]
        dsimp only [wa, wb, g₁, R₁]; field_simp [hL.ne']; ring
    linarith
  rw [hdiff_eq]
  have hinv_s : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
      (by positivity)
  have hinv_c : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj => by
    calc (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG
        = (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (L * M_dG) := by ring
      _ ≤ (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
            (by linarith) (by positivity) (by positivity)
  have hb1 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    (contDiff_dirCos1D L q).continuous (abs_dirCos1D_le hL q) (2 * a₁ + p + 2)).trans
    (hinv_s _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    (contDiff_dirCos1D L q).continuous (abs_dirCos1D_le hL q) (2 * b₁ + p + 2)).trans
    (hinv_s _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    (contDiff_dirCos1D L q).continuous (abs_dirCos1D_le hL q) (2 * a₁ + 2 * b₁ + p + 4)).trans
    (hinv_s _ (by omega))
  have hb4 := (boxIntegral_mul_dirCos1D_coord2_gen_le hL hMdG hG hdG2 hg₁_c hg₁_b
    (2 * a₂ + 2 * b₂ + q + 4)).trans (hinv_c _ (by omega))
  have hb5 := (boxIntegral_mul_dirCos1D_coord2_gen_le hL hMdG hG hdG2 hg₁_c hg₁_b
    (2 * a₂ + q + 2)).trans (hinv_c _ (by omega))
  have hb6 := (boxIntegral_mul_dirCos1D_coord2_gen_le hL hMdG hG hdG2 hg₁_c hg₁_b
    (2 * b₂ + q + 2)).trans (hinv_c _ (by omega))
  set E := (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)
  have h15 : (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) =
      15 * (wa + wb) * E := by dsimp only [E]; ring
  rw [h15]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  refine (htri _ _ _ _ _ _).trans ?_
  have h5_bd : |(4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
      dirCos1D L (2 * a₂ + q + 2) (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb5 (abs_nonneg _)
      (by positivity)
  have h6_bd : |(-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
      dirCos1D L (2 * b₂ + q + 2) (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb6 (abs_nonneg _)
      (by positivity)
  have h1_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + p + 2) (x 1) *
      dirCos1D L q (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb1 (by linarith)
  have h2_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + p + 2) (x 1) *
      dirCos1D L q (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb2 (by linarith)
  have h3_b : |(-(wa + wb)) * (∫ x in boxSetND b3 L, G x *
      dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) * dirCos1D L q (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb3 (by linarith)
  have h4_b : |(-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
      dirCos1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb4 (by linarith)
  linarith

/-- Zero-shift 3-sine product bound along `x 1` (`d₁ = a₁ + b₁ + 1`): zero low-freq term,
all 3 high-freq terms bounded at rate `O(1 / N_idx)` with arbitrary `g₂(x 2)` (`|g₂| ≤ M₂`). -/
private lemma df_zero1_sine_prod_err {L M_G M_dG M₂ : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hM2 : 0 ≤ M₂) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    {g₂ : ℝ → ℝ} (hg₂ : Continuous g₂) (hg₂_b : ∀ t, |g₂ t| ≤ M₂)
    {a₁ b₁ N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1) :
    |2 * L * (∫ x in boxSetND b3 L, G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        g₂ (x 2))| ≤
      M₂ * Real.sqrt (L / 2) * (6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  by_cases hM20 : M₂ = 0
  · subst hM20
    have hz : ∀ x : R3, G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        g₂ (x 2) = 0 := fun x => by
      have : g₂ (x 2) = 0 := abs_nonpos_iff.mp (hg₂_b (x 2))
      rw [this, mul_zero]
    simp [hz]
  have hM2_pos : 0 < M₂ := lt_of_le_of_ne hM2 (Ne.symm hM20)
  set c2 : ℝ := Real.sqrt (2 / L) / M₂
  have hc2_pos : 0 < c2 := div_pos (Real.sqrt_pos.mpr (by positivity)) hM2_pos
  set h₂ : ℝ → ℝ := fun t => c2 * g₂ t
  have hh₂_c : Continuous h₂ := continuous_const.mul hg₂
  have hh₂_b : ∀ t, |h₂ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [h₂, c2]; rw [abs_mul, abs_of_pos (by positivity)]
    calc Real.sqrt (2 / L) / M₂ * |g₂ t|
        ≤ Real.sqrt (2 / L) / M₂ * M₂ := mul_le_mul_of_nonneg_left (hg₂_b t) (by positivity)
      _ = Real.sqrt (2 / L) := div_mul_cancel₀ _ hM2_pos.ne'
  have hrew : 2 * L * (∫ x in boxSetND b3 L, G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        g₂ (x 2)) =
      c2⁻¹ * (1 * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + 1) (x 1) * h₂ (x 2)) +
        1 * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + 1) (x 1) * h₂ (x 2)) +
        (-1) * (∫ x in boxSetND b3 L, G x *
          dirSine1D L (2 * a₁ + 2 * b₁ + 3) (x 1) * h₂ (x 2))) := by
    have hcont : ∀ m : ℕ, Continuous (fun x : R3 => G x * dirSine1D L m (x 1) * h₂ (x 2)) :=
      fun m => (hG.continuous.mul ((dirSine1D_contDiff L m).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        (hh₂_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have h3 := df_box_lincomb3 (L := L) (c₁ := 1) (c₂ := 1) (c₃ := -1)
      (hcont (2 * a₁ + 1)) (hcont (2 * b₁ + 1)) (hcont (2 * a₁ + 2 * b₁ + 3))
      (F := fun x => c2 * (2 * L * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        g₂ (x 2)))) fun x => by
        rw [dirSine1D_mul_three_zero hL a₁ b₁ (x 1)]
        dsimp only [h₂]; field_simp [hL.ne']; ring
    rw [h3, integral_const_mul, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hc2_pos.ne',
      one_mul]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hc2_pos)]
  have hinv_s : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
      (by positivity)
  have hb1 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hh₂_c hh₂_b (2 * a₁ + 1)).trans (hinv_s _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hh₂_c hh₂_b (2 * b₁ + 1)).trans (hinv_s _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hh₂_c hh₂_b (2 * a₁ + 2 * b₁ + 3)).trans (hinv_s _ (by omega))
  have hsum : |1 * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + 1) (x 1) * h₂ (x 2)) +
      1 * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + 1) (x 1) * h₂ (x 2)) +
      (-1) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + 2 * b₁ + 3) (x 1) * h₂ (x 2))| ≤
      3 * ((2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)) := by
    have htri : ∀ x₁ x₂ x₃ : ℝ, |x₁ + x₂ + x₃| ≤ |x₁| + |x₂| + |x₃| := fun x₁ x₂ x₃ => by
      linarith [abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
    refine (htri _ _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_one, one_mul]; linarith
  have hc2_inv : c2⁻¹ = M₂ * Real.sqrt (L / 2) := by
    dsimp only [c2]
    rw [inv_div, div_eq_mul_inv, ← Real.sqrt_inv (2 / L), inv_div]
  rw [hc2_inv]
  calc M₂ * Real.sqrt (L / 2) * _
      ≤ M₂ * Real.sqrt (L / 2) *
          (3 * ((2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Symmetric zero-shift 3-sine product bound along `x 2` (`d₂ = a₂ + b₂ + 1`). -/
private lemma df_zero2_sine_prod_err {L M_G M_dG M₁ : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) (hM1 : 0 ≤ M₁) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {g₁ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₁_b : ∀ t, |g₁ t| ≤ M₁)
    {a₂ b₂ N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1) :
    |2 * L * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + 1) (x 2)))| ≤
      M₁ * Real.sqrt (L / 2) * (6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  by_cases hM10 : M₁ = 0
  · subst hM10
    have hz : ∀ x : R3, G x * g₁ (x 1) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + 1) (x 2)) = 0 := by
      intro x; have : g₁ (x 1) = 0 := abs_nonpos_iff.mp (hg₁_b (x 1)); rw [this, mul_zero, zero_mul]
    simp [hz]
  have hM1_pos : 0 < M₁ := lt_of_le_of_ne hM1 (Ne.symm hM10)
  set c1 : ℝ := Real.sqrt (2 / L) / M₁
  have hc1_pos : 0 < c1 := div_pos (Real.sqrt_pos.mpr (by positivity)) hM1_pos
  set h₁ : ℝ → ℝ := fun t => c1 * g₁ t
  have hh₁_c : Continuous h₁ := continuous_const.mul hg₁
  have hh₁_b : ∀ t, |h₁ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [h₁, c1]; rw [abs_mul, abs_of_pos (by positivity)]
    calc Real.sqrt (2 / L) / M₁ * |g₁ t|
        ≤ Real.sqrt (2 / L) / M₁ * M₁ := mul_le_mul_of_nonneg_left (hg₁_b t) (by positivity)
      _ = Real.sqrt (2 / L) := div_mul_cancel₀ _ hM1_pos.ne'
  have hrew : 2 * L * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + 1) (x 2))) =
      c1⁻¹ * (1 * (∫ x in boxSetND b3 L, G x * h₁ (x 1) * dirSine1D L (2 * a₂ + 1) (x 2)) +
        1 * (∫ x in boxSetND b3 L, G x * h₁ (x 1) * dirSine1D L (2 * b₂ + 1) (x 2)) +
        (-1) * (∫ x in boxSetND b3 L, G x * h₁ (x 1) *
          dirSine1D L (2 * a₂ + 2 * b₂ + 3) (x 2))) := by
    have hcont : ∀ m : ℕ, Continuous (fun x : R3 => G x * h₁ (x 1) * dirSine1D L m (x 2)) :=
      fun m => (hG.continuous.mul (hh₁_c.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        ((dirSine1D_contDiff L m).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have h3 := df_box_lincomb3 (L := L) (c₁ := 1) (c₂ := 1) (c₃ := -1)
      (hcont (2 * a₂ + 1)) (hcont (2 * b₂ + 1)) (hcont (2 * a₂ + 2 * b₂ + 3))
      (F := fun x => c1 * (2 * L * (G x * g₁ (x 1) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) *
          dirSine1D L (a₂ + b₂ + 1) (x 2))))) fun x => by
        rw [dirSine1D_mul_three_zero hL a₂ b₂ (x 2)]
        dsimp only [h₁]; field_simp [hL.ne']; ring
    rw [h3, integral_const_mul, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hc1_pos.ne',
      one_mul]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hc1_pos)]
  have hinv_s : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
      (by positivity)
  have hb1 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    hh₁_c hh₁_b (2 * a₂ + 1)).trans (hinv_s _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    hh₁_c hh₁_b (2 * b₂ + 1)).trans (hinv_s _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    hh₁_c hh₁_b (2 * a₂ + 2 * b₂ + 3)).trans (hinv_s _ (by omega))
  have hsum : |1 * (∫ x in boxSetND b3 L, G x * h₁ (x 1) * dirSine1D L (2 * a₂ + 1) (x 2)) +
      1 * (∫ x in boxSetND b3 L, G x * h₁ (x 1) * dirSine1D L (2 * b₂ + 1) (x 2)) +
      (-1) * (∫ x in boxSetND b3 L, G x * h₁ (x 1) * dirSine1D L (2 * a₂ + 2 * b₂ + 3) (x 2))| ≤
      3 * ((2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)) := by
    have htri : ∀ x₁ x₂ x₃ : ℝ, |x₁ + x₂ + x₃| ≤ |x₁| + |x₂| + |x₃| := fun x₁ x₂ x₃ => by
      linarith [abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
    refine (htri _ _ _).trans ?_
    simp only [abs_mul, abs_neg, abs_one, one_mul]; linarith
  have hc1_inv : c1⁻¹ = M₁ * Real.sqrt (L / 2) := by
    dsimp only [c1]
    rw [inv_div, div_eq_mul_inv, ← Real.sqrt_inv (2 / L), inv_div]
  rw [hc1_inv]
  calc M₁ * Real.sqrt (L / 2) * _
      ≤ M₁ * Real.sqrt (L / 2) *
          (3 * ((2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Zero-shift `x 1`-derivative 3-wave product error (`d₁ = a₁ + b₁ + 1`, `d₂ = a₂ + b₂ + q + 2`):
isolates `-(wa + wb) √(2 / L) ∫ G s_q(x 2)`. -/
private lemma df_zero1_deriv1_prod_err {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    (hdG2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {a₁ b₁ a₂ b₂ q N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1) :
    let wa : ℝ := Real.pi * ((a₁ : ℝ) + 1) / L
    let wb : ℝ := Real.pi * ((b₁ : ℝ) + 1) / L
    |4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
          ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
            wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
            dirSine1D L (a₁ + b₁ + 1) (x 1)) *
          (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * Real.sqrt (2 / L) * (∫ x in boxSetND b3 L, G x * dirSine1D L q (x 2))| ≤
      (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  intro wa wb
  have hwa_pos : 0 < wa := by dsimp only [wa]; positivity
  have hwb_pos : 0 < wb := by dsimp only [wb]; positivity
  have hdiff_le : |wa - wb| ≤ wa + wb := by rw [abs_le]; constructor <;> linarith
  set R₂ : ℝ → ℝ := fun t => dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t -
    dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t
  set g₂ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * (-dirSine1D L q t + R₂ t)
  have hg₂_c : Continuous g₂ := by
    dsimp only [g₂, R₂]
    exact continuous_const.mul ((((dirSine1D_contDiff L q).continuous.neg).add
      (((dirSine1D_contDiff L _).continuous.add (dirSine1D_contDiff L _).continuous).sub
        (dirSine1D_contDiff L _).continuous)))
  have hg₂_b : ∀ t, |g₂ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [g₂, R₂]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := df_abs_dirSine1D_le (L := L) q t
    have h2 := df_abs_dirSine1D_le (L := L) (2 * a₂ + q + 2) t
    have h3 := df_abs_dirSine1D_le (L := L) (2 * b₂ + q + 2) t
    have h4 := df_abs_dirSine1D_le (L := L) (2 * a₂ + 2 * b₂ + q + 4) t
    have ht1 := abs_add_le (-dirSine1D L q t)
      (dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t -
        dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t)
    have ht2 := abs_sub (dirSine1D L (2 * a₂ + q + 2) t + dirSine1D L (2 * b₂ + q + 2) t)
      (dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) t)
    have ht3 := abs_add_le (dirSine1D L (2 * a₂ + q + 2) t) (dirSine1D L (2 * b₂ + q + 2) t)
    rw [abs_neg] at ht1; linarith
  set c0 : ℝ → ℝ := fun _ => Real.sqrt (2 / L)
  have hc0_c : Continuous c0 := continuous_const
  have hc0_b : ∀ t, |c0 t| ≤ Real.sqrt (2 / L) := fun _ => by
    dsimp only [c0]; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcont : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => G x * f₁ (x 1) * f₂ (x 2)) := fun f₁ f₂ hf₁ hf₂ =>
    (hG.continuous.mul (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hdiff_eq : 4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
      (wa + wb) * Real.sqrt (2 / L) * (∫ x in boxSetND b3 L, G x * dirSine1D L q (x 2)) =
      (wa + wb) * (∫ x in boxSetND b3 L, G x * c0 (x 1) * dirSine1D L (2 * a₂ + q + 2) (x 2)) +
      (wa + wb) * (∫ x in boxSetND b3 L, G x * c0 (x 1) * dirSine1D L (2 * b₂ + q + 2) (x 2)) +
      (-(wa + wb)) * (∫ x in boxSetND b3 L, G x * c0 (x 1) *
        dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2)) +
      (-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x *
        dirCos1D L (2 * a₁ + 2 * b₁ + 3) (x 1) * g₂ (x 2)) +
      (4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x *
        dirCos1D L (2 * a₁ + 1) (x 1) * g₂ (x 2)) +
      (-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x *
        dirCos1D L (2 * b₁ + 1) (x 1) * g₂ (x 2)) := by
    have hL1 : Continuous (fun x : R3 => G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) :=
      hcont _ _
        (((((continuous_const.mul (contDiff_dirCos1D L a₁).continuous).mul
          (dirSine1D_contDiff L b₁).continuous).add
          ((continuous_const.mul (dirSine1D_contDiff L a₁).continuous).mul
            (contDiff_dirCos1D L b₁).continuous)).mul (dirSine1D_contDiff L _).continuous))
        (((dirSine1D_contDiff L a₂).continuous.mul (dirSine1D_contDiff L b₂).continuous).mul
          (dirSine1D_contDiff L _).continuous)
    have hL2 : Continuous (fun x : R3 => G x * dirSine1D L q (x 2)) :=
      hG.continuous.mul ((dirSine1D_contDiff L q).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hlhs := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2)
      (c₂ := (wa + wb) * Real.sqrt (2 / L)) hL1 hL2
      (F := fun x => 4 * L ^ 2 * (G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * Real.sqrt (2 / L) * (G x * dirSine1D L q (x 2))) fun _ => rfl
    have hrhs := df_box_lincomb6 (L := L)
      (c₁ := wa + wb) (c₂ := wa + wb) (c₃ := -(wa + wb))
      (c₄ := -(4 * (wa + wb))) (c₅ := 4 * (wa - wb)) (c₆ := -(4 * (wa - wb)))
      (hcont c0 _ hc0_c (dirSine1D_contDiff L (2 * a₂ + q + 2)).continuous)
      (hcont c0 _ hc0_c (dirSine1D_contDiff L (2 * b₂ + q + 2)).continuous)
      (hcont c0 _ hc0_c (dirSine1D_contDiff L (2 * a₂ + 2 * b₂ + q + 4)).continuous)
      (hcont _ _ (contDiff_dirCos1D L (2 * a₁ + 2 * b₁ + 3)).continuous hg₂_c)
      (hcont _ _ (contDiff_dirCos1D L (2 * a₁ + 1)).continuous hg₂_c)
      (hcont _ _ (contDiff_dirCos1D L (2 * b₁ + 1)).continuous hg₂_c)
      (F := fun x => 4 * L ^ 2 * (G x *
        ((wa * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          wb * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) *
          dirSine1D L (a₁ + b₁ + 1) (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L (a₂ + b₂ + q + 2) (x 2))) +
        (wa + wb) * Real.sqrt (2 / L) * (G x * dirSine1D L q (x 2))) fun x => by
        rw [dirSine1D_deriv_mul_three_zero hL a₁ b₁ (x 1),
          dirSine1D_mul_three_plus hL a₂ b₂ q (x 2)]
        dsimp only [wa, wb, c0, g₂, R₂]; field_simp [hL.ne']; ring
    linarith
  rw [hdiff_eq]
  have hinv_s : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
      (by positivity)
  have hinv_c : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj => by
    calc (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG
        = (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (L * M_dG) := by ring
      _ ≤ (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
            (by linarith) (by positivity) (by positivity)
  have hb1 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    hc0_c hc0_b (2 * a₂ + q + 2)).trans (hinv_s _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    hc0_c hc0_b (2 * b₂ + q + 2)).trans (hinv_s _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord2_gen_le hL hMG hMdG hG hG_b hdG2
    hc0_c hc0_b (2 * a₂ + 2 * b₂ + q + 4)).trans (hinv_s _ (by omega))
  have hb4 := (boxIntegral_mul_dirCos1D_coord1_gen_le hL hMdG hG hdG1 hg₂_c hg₂_b
    (2 * a₁ + 2 * b₁ + 3)).trans (hinv_c _ (by omega))
  have hb5 := (boxIntegral_mul_dirCos1D_coord1_gen_le hL hMdG hG hdG1 hg₂_c hg₂_b
    (2 * a₁ + 1)).trans (hinv_c _ (by omega))
  have hb6 := (boxIntegral_mul_dirCos1D_coord1_gen_le hL hMdG hG hdG1 hg₂_c hg₂_b
    (2 * b₁ + 1)).trans (hinv_c _ (by omega))
  set E := (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)
  have h15 : (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) =
      15 * (wa + wb) * E := by dsimp only [E]; ring
  rw [h15]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  refine (htri _ _ _ _ _ _).trans ?_
  have h5_bd : |(4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x *
      dirCos1D L (2 * a₁ + 1) (x 1) * g₂ (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb5 (abs_nonneg _)
      (by positivity)
  have h6_bd : |(-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x *
      dirCos1D L (2 * b₁ + 1) (x 1) * g₂ (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb6 (abs_nonneg _)
      (by positivity)
  have h1_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * c0 (x 1) *
      dirSine1D L (2 * a₂ + q + 2) (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb1 (by linarith)
  have h2_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * c0 (x 1) *
      dirSine1D L (2 * b₂ + q + 2) (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb2 (by linarith)
  have h3_b : |(-(wa + wb)) * (∫ x in boxSetND b3 L, G x * c0 (x 1) *
      dirSine1D L (2 * a₂ + 2 * b₂ + q + 4) (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb3 (by linarith)
  have h4_b : |(-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x *
      dirCos1D L (2 * a₁ + 2 * b₁ + 3) (x 1) * g₂ (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb4 (by linarith)
  linarith

/-- Symmetric zero-shift `x 2`-derivative 3-wave product error (`d₁ = a₁ + b₁ + p + 2`,
`d₂ = a₂ + b₂ + 1`): isolates `-(wa + wb) √(2 / L) ∫ G s_p(x 1)`. -/
private lemma df_zero2_deriv2_prod_err {L M_G M_dG : ℝ} (hL : 0 < L)
    (hMG : 0 ≤ M_G) (hMdG : 0 ≤ M_dG) {G : R3 → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_b : ∀ x ∈ closedBox3 L, |G x| ≤ M_G)
    (hdG1 : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 G x| ≤ M_dG)
    (hdG2 : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 G x| ≤ M_dG)
    {a₁ b₁ a₂ b₂ p N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1) :
    let wa : ℝ := Real.pi * ((a₂ : ℝ) + 1) / L
    let wb : ℝ := Real.pi * ((b₂ : ℝ) + 1) / L
    |4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
          (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
          ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
            wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
            dirSine1D L (a₂ + b₂ + 1) (x 2))) +
        (wa + wb) * Real.sqrt (2 / L) * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1))| ≤
      (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := by
  intro wa wb
  have hwa_pos : 0 < wa := by dsimp only [wa]; positivity
  have hwb_pos : 0 < wb := by dsimp only [wb]; positivity
  have hdiff_le : |wa - wb| ≤ wa + wb := by rw [abs_le]; constructor <;> linarith
  set R₁ : ℝ → ℝ := fun t => dirSine1D L (2 * a₁ + p + 2) t + dirSine1D L (2 * b₁ + p + 2) t -
    dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) t
  set g₁ : ℝ → ℝ := fun t => (1 / 4 : ℝ) * (-dirSine1D L p t + R₁ t)
  have hg₁_c : Continuous g₁ := by
    dsimp only [g₁, R₁]
    exact continuous_const.mul ((((dirSine1D_contDiff L p).continuous.neg).add
      (((dirSine1D_contDiff L _).continuous.add (dirSine1D_contDiff L _).continuous).sub
        (dirSine1D_contDiff L _).continuous)))
  have hg₁_b : ∀ t, |g₁ t| ≤ Real.sqrt (2 / L) := fun t => by
    dsimp only [g₁, R₁]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := df_abs_dirSine1D_le (L := L) p t
    have h2 := df_abs_dirSine1D_le (L := L) (2 * a₁ + p + 2) t
    have h3 := df_abs_dirSine1D_le (L := L) (2 * b₁ + p + 2) t
    have h4 := df_abs_dirSine1D_le (L := L) (2 * a₁ + 2 * b₁ + p + 4) t
    have ht1 := abs_add_le (-dirSine1D L p t)
      (dirSine1D L (2 * a₁ + p + 2) t + dirSine1D L (2 * b₁ + p + 2) t -
        dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) t)
    have ht2 := abs_sub (dirSine1D L (2 * a₁ + p + 2) t + dirSine1D L (2 * b₁ + p + 2) t)
      (dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) t)
    have ht3 := abs_add_le (dirSine1D L (2 * a₁ + p + 2) t) (dirSine1D L (2 * b₁ + p + 2) t)
    rw [abs_neg] at ht1; linarith
  set c0 : ℝ → ℝ := fun _ => Real.sqrt (2 / L)
  have hc0_c : Continuous c0 := continuous_const
  have hc0_b : ∀ t, |c0 t| ≤ Real.sqrt (2 / L) := fun _ => by
    dsimp only [c0]; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcont : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => G x * f₁ (x 1) * f₂ (x 2)) := fun f₁ f₂ hf₁ hf₂ =>
    (hG.continuous.mul (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hdiff_eq : 4 * L ^ 2 * (∫ x in boxSetND b3 L, G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + 1) (x 2))) +
      (wa + wb) * Real.sqrt (2 / L) * (∫ x in boxSetND b3 L, G x * dirSine1D L p (x 1)) =
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + p + 2) (x 1) * c0 (x 2)) +
      (wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + p + 2) (x 1) * c0 (x 2)) +
      (-(wa + wb)) * (∫ x in boxSetND b3 L, G x *
        dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) * c0 (x 2)) +
      (-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        dirCos1D L (2 * a₂ + 2 * b₂ + 3) (x 2)) +
      (4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        dirCos1D L (2 * a₂ + 1) (x 2)) +
      (-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
        dirCos1D L (2 * b₂ + 1) (x 2)) := by
    have hL1 : Continuous (fun x : R3 => G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + 1) (x 2))) :=
      hcont _ _
        (((dirSine1D_contDiff L a₁).continuous.mul (dirSine1D_contDiff L b₁).continuous).mul
          (dirSine1D_contDiff L _).continuous)
        (((((continuous_const.mul (contDiff_dirCos1D L a₂).continuous).mul
          (dirSine1D_contDiff L b₂).continuous).add
          ((continuous_const.mul (dirSine1D_contDiff L a₂).continuous).mul
            (contDiff_dirCos1D L b₂).continuous)).mul (dirSine1D_contDiff L _).continuous))
    have hL2 : Continuous (fun x : R3 => G x * dirSine1D L p (x 1)) :=
      hG.continuous.mul ((dirSine1D_contDiff L p).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
    have hlhs := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2)
      (c₂ := (wa + wb) * Real.sqrt (2 / L)) hL1 hL2
      (F := fun x => 4 * L ^ 2 * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + 1) (x 2))) +
        (wa + wb) * Real.sqrt (2 / L) * (G x * dirSine1D L p (x 1))) fun _ => rfl
    have hrhs := df_box_lincomb6 (L := L)
      (c₁ := wa + wb) (c₂ := wa + wb) (c₃ := -(wa + wb))
      (c₄ := -(4 * (wa + wb))) (c₅ := 4 * (wa - wb)) (c₆ := -(4 * (wa - wb)))
      (hcont _ c0 (dirSine1D_contDiff L (2 * a₁ + p + 2)).continuous hc0_c)
      (hcont _ c0 (dirSine1D_contDiff L (2 * b₁ + p + 2)).continuous hc0_c)
      (hcont _ c0 (dirSine1D_contDiff L (2 * a₁ + 2 * b₁ + p + 4)).continuous hc0_c)
      (hcont _ _ hg₁_c (contDiff_dirCos1D L (2 * a₂ + 2 * b₂ + 3)).continuous)
      (hcont _ _ hg₁_c (contDiff_dirCos1D L (2 * a₂ + 1)).continuous)
      (hcont _ _ hg₁_c (contDiff_dirCos1D L (2 * b₂ + 1)).continuous)
      (F := fun x => 4 * L ^ 2 * (G x *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L (a₁ + b₁ + p + 2) (x 1)) *
        ((wa * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          wb * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) *
          dirSine1D L (a₂ + b₂ + 1) (x 2))) +
        (wa + wb) * Real.sqrt (2 / L) * (G x * dirSine1D L p (x 1))) fun x => by
        rw [dirSine1D_mul_three_plus hL a₁ b₁ p (x 1),
          dirSine1D_deriv_mul_three_zero hL a₂ b₂ (x 2)]
        dsimp only [wa, wb, c0, g₁, R₁]; field_simp [hL.ne']; ring
    linarith
  rw [hdiff_eq]
  have hinv_s : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (2 * M_G + L * M_dG) ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj =>
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
      (by positivity)
  have hinv_c : ∀ j : ℕ, N_idx ≤ j + 1 →
      (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG ≤
        (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) := fun j hj => by
    calc (2 * L ^ 3 / (Real.pi * ((j : ℝ) + 1))) * M_dG
        = (2 * L ^ 2 / (Real.pi * ((j : ℝ) + 1))) * (L * M_dG) := by ring
      _ ≤ (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) Real.pi_pos.le))
            (by linarith) (by positivity) (by positivity)
  have hb1 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hc0_c hc0_b (2 * a₁ + p + 2)).trans (hinv_s _ (by omega))
  have hb2 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hc0_c hc0_b (2 * b₁ + p + 2)).trans (hinv_s _ (by omega))
  have hb3 := (boxIntegral_mul_dirSine1D_coord1_gen_le hL hMG hMdG hG hG_b hdG1
    hc0_c hc0_b (2 * a₁ + 2 * b₁ + p + 4)).trans (hinv_s _ (by omega))
  have hb4 := (boxIntegral_mul_dirCos1D_coord2_gen_le hL hMdG hG hdG2 hg₁_c hg₁_b
    (2 * a₂ + 2 * b₂ + 3)).trans (hinv_c _ (by omega))
  have hb5 := (boxIntegral_mul_dirCos1D_coord2_gen_le hL hMdG hG hdG2 hg₁_c hg₁_b
    (2 * a₂ + 1)).trans (hinv_c _ (by omega))
  have hb6 := (boxIntegral_mul_dirCos1D_coord2_gen_le hL hMdG hG hdG2 hg₁_c hg₁_b
    (2 * b₂ + 1)).trans (hinv_c _ (by omega))
  set E := (2 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG)
  have h15 : (wa + wb) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_G + L * M_dG) =
      15 * (wa + wb) * E := by dsimp only [E]; ring
  rw [h15]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := fun x₁ x₂ x₃ x₄ x₅ x₆ => by
    linarith [abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆, abs_add_le (x₁ + x₂ + x₃ + x₄) x₅,
      abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  refine (htri _ _ _ _ _ _).trans ?_
  have h5_bd : |(4 * (wa - wb)) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
      dirCos1D L (2 * a₂ + 1) (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb5 (abs_nonneg _)
      (by positivity)
  have h6_bd : |(-(4 * (wa - wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
      dirCos1D L (2 * b₂ + 1) (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) hb6 (abs_nonneg _)
      (by positivity)
  have h1_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * a₁ + p + 2) (x 1) *
      c0 (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb1 (by linarith)
  have h2_b : |(wa + wb) * (∫ x in boxSetND b3 L, G x * dirSine1D L (2 * b₁ + p + 2) (x 1) *
      c0 (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hb2 (by linarith)
  have h3_b : |(-(wa + wb)) * (∫ x in boxSetND b3 L, G x *
      dirSine1D L (2 * a₁ + 2 * b₁ + p + 4) (x 1) * c0 (x 2))| ≤ (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb3 (by linarith)
  have h4_b : |(-(4 * (wa + wb))) * (∫ x in boxSetND b3 L, G x * g₁ (x 1) *
      dirCos1D L (2 * a₂ + 2 * b₂ + 3) (x 2))| ≤ 4 * (wa + wb) * E := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left hb4 (by linarith)
  linarith

/-- Pointwise coordinate expansion of `⟨V, g₂ • ∇g₁ + g₁ • ∇g₂⟩ * h` for top-face/bottom-face
harmonics. -/
private lemma df_conv_pairing_expand {L : ℝ} (_hL : 0 < L) (a₁ a₂ b₁ b₂ d₁ d₂ : ℕ)
    (V : R3 → R3) (Q : R3 → ℝ) (x : R3) :
    let g₁ := topFaceHarm L a₁ a₂
    let g₂ := topFaceHarm L b₁ b₂
    let h := botFaceHarm L d₁ d₂
    let s := x 0 + L / 2
    let lam1 := faceHarmFreq L a₁ a₂
    let lam2 := faceHarmFreq L b₁ b₂
    let lam0 := faceHarmFreq L d₁ d₂
    let w1a := Real.pi * ((a₁ : ℝ) + 1) / L
    let w1b := Real.pi * ((b₁ : ℝ) + 1) / L
    let w2a := Real.pi * ((a₂ : ℝ) + 1) / L
    let w2b := Real.pi * ((b₂ : ℝ) + 1) / L
    (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ + Q x * g₁ x * g₂ x) * h x =
      V x 0 * (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) * Real.sinh (lam0 * (L - s)) *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L d₁ (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L d₂ (x 2)) +
      V x 1 * (Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.sinh (lam0 * (L - s))) *
        ((w1a * dirCos1D L a₁ (x 1) * dirSine1D L b₁ (x 1) +
          w1b * dirSine1D L a₁ (x 1) * dirCos1D L b₁ (x 1)) * dirSine1D L d₁ (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L d₂ (x 2)) +
      V x 2 * (Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.sinh (lam0 * (L - s))) *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L d₁ (x 1)) *
        ((w2a * dirCos1D L a₂ (x 2) * dirSine1D L b₂ (x 2) +
          w2b * dirSine1D L a₂ (x 2) * dirCos1D L b₂ (x 2)) * dirSine1D L d₂ (x 2)) +
      Q x * (Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.sinh (lam0 * (L - s))) *
        (dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L d₁ (x 1)) *
        (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L d₂ (x 2)) := by
  intro g₁ g₂ h s lam1 lam2 lam0 w1a w1b w2a w2b
  have hinner : ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ =
      V x 0 * (g₂ x * gradR3 g₁ x 0 + g₁ x * gradR3 g₂ x 0) +
      V x 1 * (g₂ x * gradR3 g₁ x 1 + g₁ x * gradR3 g₂ x 1) +
      V x 2 * (g₂ x * gradR3 g₁ x 2 + g₁ x * gradR3 g₂ x 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hinner]
  have hgrad1 := gradR3_topFaceHarm L a₁ a₂ x
  have hgrad2 := gradR3_topFaceHarm L b₁ b₂ x
  have hg10 : gradR3 g₁ x 0 =
      lam1 * Real.cosh (lam1 * s) * dirSine1D L a₁ (x 1) * dirSine1D L a₂ (x 2) := by
    dsimp only [g₁, lam1, s]; rw [hgrad1]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg11 : gradR3 g₁ x 1 =
      Real.sinh (lam1 * s) * (w1a * dirCos1D L a₁ (x 1)) * dirSine1D L a₂ (x 2) := by
    dsimp only [g₁, lam1, s, w1a]; rw [hgrad1]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg12 : gradR3 g₁ x 2 =
      Real.sinh (lam1 * s) * dirSine1D L a₁ (x 1) * (w2a * dirCos1D L a₂ (x 2)) := by
    dsimp only [g₁, lam1, s, w2a]; rw [hgrad1]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg20 : gradR3 g₂ x 0 =
      lam2 * Real.cosh (lam2 * s) * dirSine1D L b₁ (x 1) * dirSine1D L b₂ (x 2) := by
    dsimp only [g₂, lam2, s]; rw [hgrad2]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg21 : gradR3 g₂ x 1 =
      Real.sinh (lam2 * s) * (w1b * dirCos1D L b₁ (x 1)) * dirSine1D L b₂ (x 2) := by
    dsimp only [g₂, lam2, s, w1b]; rw [hgrad2]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg22 : gradR3 g₂ x 2 =
      Real.sinh (lam2 * s) * dirSine1D L b₁ (x 1) * (w2b * dirCos1D L b₂ (x 2)) := by
    dsimp only [g₂, lam2, s, w2b]; rw [hgrad2]
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hg10, hg11, hg12, hg20, hg21, hg22]
  have hLs : L / 2 - x 0 = L - s := by dsimp only [s]; ring
  dsimp only [g₁, g₂, h]; unfold topFaceHarm botFaceHarm
  rw [hLs]; dsimp only [s, lam1, lam2, lam0]; ring

/-- Bounds `|∫_{Q_L} f(x) * ker(x 0 + L/2) * T(x 1, x 2)|` by `(L^2 * M_f * M_T) * ∫_0^L |ker|`. -/
private lemma df_boxIntegral_abs_x0_kernel_le {L M_f M_T : ℝ} (hL : 0 < L)
    (hMf : 0 ≤ M_f) (_hMT : 0 ≤ M_T) {f : R3 → ℝ} (hf : Continuous f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_f)
    {ker : ℝ → ℝ} (hker : Continuous ker)
    {T : ℝ → ℝ → ℝ} (hT : Continuous (fun p : ℝ × ℝ => T p.1 p.2))
    (hT_b : ∀ t₁ t₂, |T t₁ t₂| ≤ M_T) :
    |∫ x in boxSetND b3 L, f x * ker (x 0 + L / 2) * T (x 1) (x 2)| ≤
      L ^ 2 * M_f * M_T * (∫ s in (0 : ℝ)..L, |ker s|) := by
  have hfc : Continuous (fun x : R3 => f x * ker (x 0 + L / 2) * T (x 1) (x 2)) :=
    (hf.mul (hker.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
      continuous_const))).mul
      (hT.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  rw [df_integral_boxSetND_eq_iterated hL 0 hfc]
  have hslice_bd : ∀ y ∈ boxCube 2 L,
      |∫ u in (-L / 2)..(L / 2),
        f (boxPoint b3 0 u y) * ker ((boxPoint b3 0 u y) 0 + L / 2) *
          T ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)| ≤
      M_f * M_T * (∫ s in (0 : ℝ)..L, |ker s|) := fun y hy => by
    have hc0 : ∀ u : ℝ, (boxPoint b3 0 u y) 0 = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 0 u y
    have hpt : ∀ u ∈ Set.Icc (-L / 2) (L / 2),
        |f (boxPoint b3 0 u y) * ker ((boxPoint b3 0 u y) 0 + L / 2) *
          T ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)| ≤
        M_f * M_T * |ker (u + L / 2)| := fun u hu => by
      rw [hc0 u, abs_mul, abs_mul]
      have hf1 := hf_b _ (df_boxPoint_mem_closedBox3 0 hu hy)
      have hT1 := hT_b ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)
      calc |f (boxPoint b3 0 u y)| * |ker (u + L / 2)| *
              |T ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)|
          ≤ M_f * |ker (u + L / 2)| * M_T :=
            mul_le_mul (mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)) hT1 (abs_nonneg _)
              (by positivity)
        _ = M_f * M_T * |ker (u + L / 2)| := by ring
    have hcont_u : Continuous (fun u : ℝ =>
        f (boxPoint b3 0 u y) * ker ((boxPoint b3 0 u y) 0 + L / 2) *
          T ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)) :=
      hfc.comp (df_continuous_boxPoint_coord 0 y)
    have hcont_r : Continuous (fun u : ℝ => M_f * M_T * |ker (u + L / 2)|) :=
      continuous_const.mul (hker.comp (continuous_id.add continuous_const)).abs
    have hle : -L / 2 ≤ L / 2 := by linarith
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    refine (intervalIntegral.integral_mono_on hle (hcont_u.abs.intervalIntegrable _ _)
      (hcont_r.intervalIntegrable _ _) hpt).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun s => |ker s|) (L / 2)]
    congr 1; congr 1 <;> ring
  have hvol2 : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
    unfold boxCube; rw [volume_pi_pi]
    have hL2 : L / 2 - -L / 2 = L := by ring
    simp [Real.volume_Ioc, hL2, sq, ENNReal.ofReal_mul hL.le]
  have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i trivial).1.le, (hy i trivial).2⟩
  have hint_c : Continuous (fun y : Fin 2 → ℝ => ∫ u in (-L / 2)..(L / 2),
      f (boxPoint b3 0 u y) * ker ((boxPoint b3 0 u y) 0 + L / 2) *
        T ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)) := by
    have hPhi := hfc.comp (df_continuous_boxPoint_pair 0)
    refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    obtain ⟨B, hB⟩ := ((isCompact_closedBall y₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hPhi.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun y =>
        (hPhi.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at hu
        exact hB (y, u) ⟨hy, ⟨hu.1.le, hu.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hPhi.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hL_int : IntegrableOn (fun y : Fin 2 → ℝ => |∫ u in (-L / 2)..(L / 2),
      f (boxPoint b3 0 u y) * ker ((boxPoint b3 0 u y) 0 + L / 2) *
        T ((boxPoint b3 0 u y) 1) ((boxPoint b3 0 u y) 2)|) (boxCube 2 L) volume :=
    (hint_c.abs.continuousOn.integrableOn_compact hK2).mono_set hsub2
  have hconst_i : IntegrableOn (fun _ : Fin 2 → ℝ => M_f * M_T * (∫ s in (0 : ℝ)..L, |ker s|))
      (boxCube 2 L) volume :=
    integrableOn_const (by rw [hvol2]; exact ENNReal.ofReal_ne_top)
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_on hL_int hconst_i (measurableSet_boxCube 2 L) hslice_bd).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Shared `L¹(0, L)` kernel error bounds for `K_val` and `K_der`, reused across all 5 configs. -/
private lemma df_conv_kernel_bounds {L lam1 lam2 lam0 r R P : ℝ} {N_idx : ℕ}
    (hL : 0 < L) (hlam1_pos : 0 < lam1) (hlam2_pos : 0 < lam2) (hlam0_pos : 0 < lam0)
    (h10 : lam1 ≤ lam0) (h20 : lam2 ≤ lam0) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hd_le_R : lam1 + lam2 - lam0 ≤ R) (hN1 : 1 ≤ N_idx)
    (hlam1_ge : (Real.pi / L) * (N_idx : ℝ) ≤ lam1)
    (hlam2_ge : (Real.pi / L) * (N_idx : ℝ) ≤ lam2)
    (hlam0_ge : (2 * Real.pi / L) * (N_idx : ℝ) ≤ lam0)
    (hlam_sum_le : (lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 6)
    (hfreq_err' : |lam1 + lam2 - lam0 - r| ≤ (72 * Real.pi / L) * P ^ 3 / Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let K_val : ℝ → ℝ := fun s =>
      8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s))
    let K_der : ℝ → ℝ := fun s =>
      8 * Real.exp (-lam0 * L) *
        (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
        Real.sinh (lam0 * (L - s))
    (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) ≤
        (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
          Real.sqrt (N_idx : ℝ) ∧
      (∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) / den ≤
        (432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
          Real.sqrt (N_idx : ℝ) ∧
      (∫ s in (0 : ℝ)..L, |K_val s|) ≤ L * Real.exp (R * L) := by
  intro den K_val K_der
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have h1e : 1 ≤ Real.exp (R * L) := Real.one_le_exp (by positivity)
  have h1l : 1 / lam1 ≤ (L / Real.pi) / Real.sqrt (N_idx : ℝ) := by
    rw [div_le_div_iff₀ hlam1_pos hsqN_pos]
    calc 1 * Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by linarith
      _ = (L / Real.pi) * ((Real.pi / L) * (N_idx : ℝ)) := by field_simp [hL.ne', Real.pi_pos.ne']
      _ ≤ (L / Real.pi) * lam1 := mul_le_mul_of_nonneg_left hlam1_ge (by positivity)
  have h2l : 1 / lam2 ≤ (L / Real.pi) / Real.sqrt (N_idx : ℝ) := by
    rw [div_le_div_iff₀ hlam2_pos hsqN_pos]
    calc 1 * Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by linarith
      _ = (L / Real.pi) * ((Real.pi / L) * (N_idx : ℝ)) := by field_simp [hL.ne', Real.pi_pos.ne']
      _ ≤ (L / Real.pi) * lam2 := mul_le_mul_of_nonneg_left hlam2_ge (by positivity)
  have h0l_base : 1 / lam0 ≤ (L / Real.pi) / Real.sqrt (N_idx : ℝ) := by
    rw [div_le_div_iff₀ hlam0_pos hsqN_pos]
    calc 1 * Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by linarith
      _ ≤ 2 * (N_idx : ℝ) := by linarith
      _ = (L / Real.pi) * ((2 * Real.pi / L) * (N_idx : ℝ)) := by
          field_simp [hL.ne', Real.pi_pos.ne']
      _ ≤ (L / Real.pi) * lam0 := mul_le_mul_of_nonneg_left hlam0_ge (by positivity)
  have hfreq_L2 : L ^ 2 * Real.exp (R * L) * |lam1 + lam2 - lam0 - r| ≤
      72 * Real.pi * L * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    calc _ ≤ L ^ 2 * Real.exp (R * L) * ((72 * Real.pi / L) * P ^ 3 / Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left hfreq_err' (by positivity)
      _ = _ := by field_simp [hL.ne']
  refine ⟨?_, ?_, ?_⟩
  · have h0 := integral_abs_twoFreq_sinh_kernel_sub_exp_le hL hlam1_pos hlam2_pos hlam0_pos
      h10 h20 hR_nn hr_le_R hd_le_R
    have h0l : (1 + Real.exp (R * L) / 2) / lam0 ≤
        (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
      have hnum : 1 + Real.exp (R * L) / 2 ≤ 2 * Real.exp (R * L) := by linarith
      calc (1 + Real.exp (R * L) / 2) / lam0
          ≤ (2 * Real.exp (R * L)) / ((2 * Real.pi / L) * (N_idx : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hlam0_ge
        _ = (L / Real.pi) * Real.exp (R * L) / (N_idx : ℝ) := by
            field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']
        _ ≤ (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le_N
    have h1l' : 1 / lam1 ≤ (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) :=
      h1l.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1e)
        hsqN_pos.le)
    have h2l' : 1 / lam2 ≤ (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) :=
      h2l.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1e)
        hsqN_pos.le)
    have hsum : 72 * Real.pi * L * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
        (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
        (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
        (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
        (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
          Real.sqrt (N_idx : ℝ) := by ring
    dsimp only [K_val]; linarith
  · have h0 := integral_abs_twoFreq_deriv_kernel_sub_exp_le hL hlam1_pos hlam2_pos hlam0_pos
      h10 h20 hR_nn hr_le_R hd_le_R
    have hdiv1 : (lam1 + lam2) * L ^ 2 * Real.exp (R * L) * |lam1 + lam2 - lam0 - r| / den ≤
        432 * Real.pi * L * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
      rw [show (lam1 + lam2) * L ^ 2 * Real.exp (R * L) * |lam1 + lam2 - lam0 - r| / den =
          ((lam1 + lam2) / den) * (L ^ 2 * Real.exp (R * L) * |lam1 + lam2 - lam0 - r|) by ring]
      calc _ ≤ 6 * (72 * Real.pi * L * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) :=
            mul_le_mul hlam_sum_le hfreq_L2 (by positivity) (by norm_num)
        _ = _ := by ring
    have hdiv2 : (lam1 + lam2) * (1 / lam1 + 1 / lam2 + 1 / lam0) / den ≤
        (18 * L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
      rw [show (lam1 + lam2) * (1 / lam1 + 1 / lam2 + 1 / lam0) / den =
          ((lam1 + lam2) / den) * (1 / lam1 + 1 / lam2 + 1 / lam0) by ring]
      have h3 : 1 / lam1 + 1 / lam2 + 1 / lam0 ≤
          3 * (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
        have h3a : 1 / lam1 + 1 / lam2 + 1 / lam0 ≤ 3 * (L / Real.pi) / Real.sqrt (N_idx : ℝ) := by
          have : (L / Real.pi) / Real.sqrt (N_idx : ℝ) + (L / Real.pi) / Real.sqrt (N_idx : ℝ) +
              (L / Real.pi) / Real.sqrt (N_idx : ℝ) =
              3 * (L / Real.pi) / Real.sqrt (N_idx : ℝ) := by ring
          linarith
        exact h3a.trans (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) h1e) hsqN_pos.le)
      calc _ ≤ 6 * (3 * (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) :=
            mul_le_mul hlam_sum_le h3 (by positivity) (by norm_num)
        _ = _ := by ring
    have hdiv3 : 2 * Real.exp (R * L) / den ≤
        (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
      rw [show 2 * Real.exp (R * L) / den = (L / Real.pi) * Real.exp (R * L) / (N_idx : ℝ) by
        dsimp only [den]; field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']]
      exact div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le_N
    have htot := div_le_div_of_nonneg_right h0 hden_pos.le
    rw [add_div, add_div] at htot
    have hsum : 432 * Real.pi * L * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
        (18 * L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
        (L / Real.pi) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
        (432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
          Real.sqrt (N_idx : ℝ) := by ring
    dsimp only [K_der]; linarith
  · have hKv_c : Continuous K_val := by dsimp only [K_val]; fun_prop
    have hKv_pt : ∀ s ∈ Set.Icc (0 : ℝ) L, |K_val s| ≤ Real.exp (R * L) := fun s hs => by
      dsimp only [K_val]
      have hsh1_nn : 0 ≤ Real.sinh (lam1 * s) := Real.sinh_nonneg_iff.mpr (by nlinarith [hs.1])
      have hsh2_nn : 0 ≤ Real.sinh (lam2 * s) := Real.sinh_nonneg_iff.mpr (by nlinarith [hs.1])
      have hsh0_nn : 0 ≤ Real.sinh (lam0 * (L - s)) :=
        Real.sinh_nonneg_iff.mpr (by nlinarith [hs.2])
      rw [abs_of_nonneg (by positivity)]
      have hs1 : 2 * Real.sinh (lam1 * s) ≤ Real.exp (lam1 * s) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam1 * s))]
      have hs2 : 2 * Real.sinh (lam2 * s) ≤ Real.exp (lam2 * s) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam2 * s))]
      have hs0 : 2 * Real.sinh (lam0 * (L - s)) ≤ Real.exp (lam0 * (L - s)) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(lam0 * (L - s)))]
      have hprod : 8 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.sinh (lam0 * (L - s)) ≤
          Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (lam0 * (L - s)) := by
        have hp1 := mul_le_mul hs1 hs2 (by positivity) (Real.exp_pos _).le
        have hp2 := mul_le_mul hp1 hs0 (by positivity) (by positivity)
        linarith
      calc 8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
            Real.sinh (lam0 * (L - s))
          = Real.exp (-lam0 * L) *
              (8 * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) * Real.sinh (lam0 * (L - s))) := by
              ring
        _ ≤ Real.exp (-lam0 * L) *
              (Real.exp (lam1 * s) * Real.exp (lam2 * s) * Real.exp (lam0 * (L - s))) :=
              mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
        _ = Real.exp ((lam1 + lam2 - lam0) * s) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (R * L) := Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    refine (intervalIntegral.integral_mono_on hL.le (hKv_c.abs.intervalIntegrable 0 L)
      intervalIntegrable_const hKv_pt).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Continuity of a 3-sine tangential product `s_a * s_b * s_d`. -/
private lemma df_cont_triple_sine (L : ℝ) (a b d : ℕ) :
    Continuous (fun t : ℝ => dirSine1D L a t * dirSine1D L b t * dirSine1D L d t) :=
  ((dirSine1D_contDiff L a).continuous.mul (dirSine1D_contDiff L b).continuous).mul
    (dirSine1D_contDiff L d).continuous

/-- Shared `O(1 / √N_idx)` bound on the zero-order reaction term `IQ` (all 5 configs). -/
private lemma df_conv_IQ_bound {L M_Q R : ℝ} {a₁ a₂ b₁ b₂ d₁ d₂ N_idx : ℕ}
    (hL : 0 < L) (hMQ : 0 ≤ M_Q) (hN1 : 1 ≤ N_idx)
    {Q : R3 → ℝ} (hQ_c : Continuous Q) (hQ_b : ∀ x ∈ closedBox3 L, |Q x| ≤ M_Q)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hKv_L1 : ∫ s in (0 : ℝ)..L, |K_val s| ≤ L * Real.exp (R * L)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    |(4 * L ^ 2 / den) * ∫ x in boxSetND b3 L, Q x * K_val (x 0 + L / 2) *
        ((dirSine1D L a₁ (x 1) * dirSine1D L b₁ (x 1) * dirSine1D L d₁ (x 1)) *
          (dirSine1D L a₂ (x 2) * dirSine1D L b₂ (x 2) * dirSine1D L d₂ (x 2)))| ≤
      (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
  intro den
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  set T1 : ℝ → ℝ := fun t => dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L d₁ t
  set T2 : ℝ → ℝ := fun t => dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L d₂ t
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le d₁ t) (abs_nonneg _)
      (by positivity)
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le d₂ t) (abs_nonneg _)
      (by positivity)
  have hbox := df_boxIntegral_abs_x0_kernel_le hL hMQ (by positivity) hQ_c hQ_b hKv_c
    (T := fun t₁ t₂ => T1 t₁ * T2 t₂) (M_T := 8 / L ^ 3)
    ((hT1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
    (fun t₁ t₂ => by
      rw [abs_mul, ← hsq2L3]
      exact mul_le_mul (hT1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity))
  rw [abs_mul, abs_of_pos (by dsimp only [den]; positivity)]
  have hfac : (4 * L ^ 2 / den) * (L ^ 2 * M_Q * (8 / L ^ 3)) =
      (16 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * M_Q := by
    dsimp only [den]; field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring
  have hmul : (4 * L ^ 2 / den) * (L ^ 2 * M_Q * (8 / L ^ 3) * (∫ s in (0 : ℝ)..L, |K_val s|)) ≤
      (16 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * M_Q * (L * Real.exp (R * L)) := by
    rw [← mul_assoc, hfac]
    exact mul_le_mul_of_nonneg_left hKv_L1 (by positivity)
  refine (mul_le_mul_of_nonneg_left hbox (by positivity)).trans (hmul.trans ?_)
  have h1 : (16 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * M_Q * (L * Real.exp (R * L)) ≤
      (16 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) * M_Q * (L * Real.exp (R * L)) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hMQ) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
  refine h1.trans ?_
  have h2 : 16 * L ≤ 120 * (L + 1) := by linarith
  rw [show (16 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) * M_Q * (L * Real.exp (R * L)) =
        (16 * L) * (L ^ 2 / Real.pi * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) by ring,
    show (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
        (120 * (L + 1)) * (L ^ 2 / Real.pi * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) by
      ring]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Shared weighted `C¹` derivative and sup bounds for `G x = f x * exp(r (x 0 + L / 2))`. -/
private lemma df_weighted_exp_bounds {L M_f M_df r R : ℝ} (_hL : 0 < L)
    (hMf : 0 ≤ M_f) (hMdf : 0 ≤ M_df) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_f)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_df) :
    ContDiff ℝ 1 (fun x : R3 => f x * Real.exp (r * (x 0 + L / 2))) ∧
    (∀ x ∈ closedBox3 L, |f x * Real.exp (r * (x 0 + L / 2))| ≤ M_f * Real.exp (R * L)) ∧
    (∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L,
      |dirDerivR b3 i (fun y => f y * Real.exp (r * (y 0 + L / 2))) x| ≤
        M_df * Real.exp (R * L)) := by
  have hx0_of : ∀ x ∈ closedBox3 L, -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := fun x hx => by
    rcases hx with ⟨coords, hc, rfl⟩
    have h0 := hc 0 trivial
    rwa [show (boxCoordEquiv b3 coords) 0 = coords 0 by
      rw [← sl_inner_b3 0, boxCoordEquiv_inner]]
  refine ⟨hf.mul (Real.contDiff_exp.comp
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add contDiff_const))),
    fun x hx => ?_, fun i hi x hx => ?_⟩
  · have hx0 := hx0_of x hx
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hf_b x hx) (Real.exp_le_exp.mpr (by nlinarith [hx0.1, hx0.2]))
      (Real.exp_pos _).le hMf
  · have hx0 := hx0_of x hx
    rw [df_dirDerivR_mul_exp0 hf hi x, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hdf_b i hi x hx) (Real.exp_le_exp.mpr (by nlinarith [hx0.1, hx0.2]))
      (Real.exp_pos _).le hMdf

/-- Shared bound on `|∫_{Q_L} f(x) exp(r (x 0 + L/2)) f₁(x 1) f₂(x 2)| ≤ 2 L² M_f exp(R L)`. -/
private lemma df_moment_abs_le {L M_f r R : ℝ} (hL : 0 < L) (hMf : 0 ≤ M_f)
    (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    {f : R3 → ℝ} (hf : Continuous f) (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_f)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h1 : ∀ t, |f₁ t| ≤ Real.sqrt (2 / L)) (h2 : ∀ t, |f₂ t| ≤ Real.sqrt (2 / L)) :
    |∫ x in boxSetND b3 L, f x * Real.exp (r * (x 0 + L / 2)) * f₁ (x 1) * f₂ (x 2)| ≤
      2 * L ^ 2 * M_f * Real.exp (R * L) := by
  have hfc : Continuous (fun x : R3 =>
      f x * Real.exp (r * (x 0 + L / 2)) * f₁ (x 1) * f₂ (x 2)) :=
    ((hf.mul (Real.continuous_exp.comp
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add
        continuous_const)))).mul
      (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hfc.abs)
    (integrableOn_boxSetND_of_continuousR b3 L
      (continuous_const (y := (2 / L) * M_f * Real.exp (R * L))))
    (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
  · have hxcl := boxSetND_subset_closedBox3 L hx
    have hx0 : -L / 2 ≤ x 0 ∧ x 0 ≤ L / 2 := by
      rcases hxcl with ⟨coords, hc, rfl⟩
      have h0 := hc 0 trivial
      have hcb : (boxCoordEquiv b3 coords) 0 = coords 0 := by
        rw [← sl_inner_b3 0, boxCoordEquiv_inner]
      rwa [hcb]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (r * (x 0 + L / 2)) ≤ Real.exp (R * L) :=
      Real.exp_le_exp.mpr (by nlinarith [hx0.1, hx0.2])
    calc |f x| * Real.exp (r * (x 0 + L / 2)) * |f₁ (x 1)| * |f₂ (x 2)|
        ≤ M_f * Real.exp (R * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul (mul_le_mul (hf_b x hxcl) hexp
            (Real.exp_pos _).le hMf) (h1 (x 1)) (abs_nonneg _) (by positivity))
            (h2 (x 2)) (abs_nonneg _) (by positivity)
      _ = (2 / L) * M_f * Real.exp (R * L) := by
          calc M_f * Real.exp (R * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L)
              = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * M_f * Real.exp (R * L) := by ring
            _ = _ := by rw [hsq2L]
  · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [hL.ne']

/-- Shared `L∞` bound for tangential derivative-triple products `D(t)`. -/
private lemma df_abs_deriv_triple_le {L wa wb : ℝ} (hL : 0 < L) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (a b d : ℕ) (t : ℝ) :
    |(wa * dirCos1D L a t * dirSine1D L b t + wb * dirSine1D L a t * dirCos1D L b t) *
        dirSine1D L d t| ≤ (wa + wb) * Real.sqrt (2 / L) ^ 3 := by
  rw [abs_mul]
  have h1 : |wa * dirCos1D L a t * dirSine1D L b t| ≤ wa * Real.sqrt (2 / L) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hwa, sq]
    calc wa * |dirCos1D L a t| * |dirSine1D L b t|
        = wa * (|dirCos1D L a t| * |dirSine1D L b t|) := by ring
      _ ≤ wa * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (abs_dirCos1D_le hL a t)
            (df_abs_dirSine1D_le b t) (abs_nonneg _) (Real.sqrt_nonneg _)) hwa
  have h2 : |wb * dirSine1D L a t * dirCos1D L b t| ≤ wb * Real.sqrt (2 / L) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hwb, sq]
    calc wb * |dirSine1D L a t| * |dirCos1D L b t|
        = wb * (|dirSine1D L a t| * |dirCos1D L b t|) := by ring
      _ ≤ wb * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (df_abs_dirSine1D_le a t)
            (abs_dirCos1D_le hL b t) (abs_nonneg _) (Real.sqrt_nonneg _)) hwb
  have hsum : |wa * dirCos1D L a t * dirSine1D L b t + wb * dirSine1D L a t * dirCos1D L b t| ≤
      (wa + wb) * Real.sqrt (2 / L) ^ 2 := by
    linarith [abs_add_le (wa * dirCos1D L a t * dirSine1D L b t)
      (wb * dirSine1D L a t * dirCos1D L b t)]
  calc _ ≤ ((wa + wb) * Real.sqrt (2 / L) ^ 2) * Real.sqrt (2 / L) :=
        mul_le_mul hsum (df_abs_dirSine1D_le d t) (abs_nonneg _) (by positivity)
    _ = (wa + wb) * Real.sqrt (2 / L) ^ 3 := by ring

/-- Factored `I0` error estimate for positive-mode configurations (`|I0 - √(α²+β²) M₀|`). -/
private lemma df_conv_I0_pos_err {L M_V M_dV lam1 lam2 r R P c S : ℝ}
    {a₁ b₁ a₂ b₂ p q N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hc_nn : 0 ≤ c) (hP_ge1 : 1 ≤ P) (hc2_le_P : c + 2 ≤ P) (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_der : ℝ → ℝ} (hKd_c : Continuous K_der)
    (hlam_sum_le : (lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 6)
    (hlam_sum_nn : 0 ≤ lam1 + lam2)
    (hlam_rat : |(lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) - S| ≤
      3 * (c + 2) / Real.sqrt (N_idx : ℝ))
    (hKder_err : (∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) /
        (2 * (Real.pi / L) * (N_idx : ℝ)) ≤
      (432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let T1 : ℝ → ℝ := fun t =>
      dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L (a₁ + b₁ + p + 2) t
    let T2 : ℝ → ℝ := fun t =>
      dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L (a₂ + b₂ + q + 2) t
    let I0 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
      f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
    let M₀ := ∫ x in boxSetND b3 L,
      f x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1) * dirSine1D L q (x 2)
    |I0 - S * M₀| ≤
      ((14000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (640 * L ^ 2 / Real.pi) * M_V +
        (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den T1 T2 I0 M₀
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  have hM0_bd : |M₀| ≤ 2 * L ^ 2 * M_V * Real.exp (R * L) :=
    df_moment_abs_le hL hMV hR_nn hr_le_R hf.continuous hf_b (dirSine1D_contDiff L p).continuous
      (dirSine1D_contDiff L q).continuous (df_abs_dirSine1D_le p) (df_abs_dirSine1D_le q)
  set J0 : ℝ := (4 * L ^ 2 * (lam1 + lam2) / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)
  have hstep1 : |I0 - J0| ≤
      (32 * L) * M_V * ((432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) := by
    have hsub : I0 - J0 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_der (x 0 + L / 2) - (lam1 + lam2) * Real.exp (r * (x 0 + L / 2))) *
          (T1 (x 1) * T2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) :=
        (hf.continuous.mul (hKd_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)) :=
        (hG_cd.continuous.mul
          (hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den)
        (c₂ := -(4 * L ^ 2 * (lam1 + lam2) / den)) hc1 hc2
        (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_der (x 0 + L / 2) - (lam1 + lam2) * Real.exp (r * (x 0 + L / 2))) *
            (T1 (x 1) * T2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I0, J0]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_der s - (lam1 + lam2) * Real.exp (r * s))
      (hKd_c.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
      (T := fun t₁ t₂ => T1 t₁ * T2 t₂) (M_T := 8 / L ^ 3)
      ((hT1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        exact mul_le_mul (hT1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity))
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * (8 / L ^ 3) *
            ∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V *
            ((∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) / den) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKder_err (by positivity)
  have hstep2 : |J0 - ((lam1 + lam2) / den) * M₀| ≤
      (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J0 - ((lam1 + lam2) / den) * M₀ =
        ((lam1 + lam2) / den) * (4 * L ^ 2 * (∫ x in boxSetND b3 L,
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)) - M₀) := by
      dsimp only [J0]; ring
    rw [hrew, abs_mul, abs_of_nonneg (div_nonneg hlam_sum_nn hden_pos.le)]
    have hibp :=
      df_triple_sine_prod_err (p := p) (q := q) hL (by positivity) (by positivity) hG_cd hG_b
      (hdG_b 1 (by decide)) (hdG_b 2 (by decide)) hN1 ha₁ hb₁ ha₂ hb₂
    calc ((lam1 + lam2) / den) * _
        ≤ 6 * ((30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul hlam_sum_le hibp (abs_nonneg _) (by norm_num)
      _ = (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / (N_idx : ℝ) := by
          ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le_N
  have hstep3 : |((lam1 + lam2) / den) * M₀ - S * M₀| ≤
      6 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [← sub_mul, abs_mul]
    calc |(lam1 + lam2) / den - S| * |M₀|
        ≤ (3 * (c + 2) / Real.sqrt (N_idx : ℝ)) * (2 * L ^ 2 * M_V * Real.exp (R * L)) :=
          mul_le_mul hlam_rat hM0_bd (abs_nonneg _) (by positivity)
      _ = 6 * L ^ 2 * M_V * (c + 2) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by ring
      _ ≤ 6 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2_le_P (by positivity))
            (Real.exp_pos _).le
  have htri1 := abs_sub_le I0 J0 (S * M₀)
  have htri2 := abs_sub_le J0 (((lam1 + lam2) / den) * M₀) (S * M₀)
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hP_13 : P ≤ P ^ 3 := by
    have : 1 ≤ P ^ 2 := by nlinarith
    nlinarith
  have halg3 : 6 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      176 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : 6 * P ≤ 176 * Real.pi * P ^ 3 := by nlinarith
    calc 6 * L ^ 2 * M_V * P = (L ^ 2 * M_V) * (6 * P) := by ring
      _ ≤ (L ^ 2 * M_V) * (176 * Real.pi * P ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have halg1 : 32 * L * M_V *
      ((432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) =
      (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by ring
  have hsum_rhs : (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      176 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      (14000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (640 * L ^ 2 / Real.pi) * M_V +
        (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hnn : 0 ≤ (32 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by positivity
    have hrew : (14000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (640 * L ^ 2 / Real.pi) * M_V +
          (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L) =
        (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
          Real.exp (R * L) +
        (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) +
        176 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) +
        (32 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by ring
    linarith
  linarith

/-- Factored `I1` error estimate (`|I1 + α * M₁|`) for positive-mode configurations. -/
private lemma df_conv_I1_pos_err {L M_V M_dV r R P c α_r : ℝ}
    {a₁ b₁ a₂ b₂ p q N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hc_nn : 0 ≤ c) (hP_ge1 : 1 ≤ P) (hc1_le_P : c + 1 ≤ P) (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hw1_le : (Real.pi * ((a₁ : ℝ) + 1) / L + Real.pi * ((b₁ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 3)
    (hw1_rat : |(Real.pi * ((a₁ : ℝ) + 1) / L + Real.pi * ((b₁ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) - α_r| ≤ (c + 1) / Real.sqrt (N_idx : ℝ))
    (hKval_err : ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)| ≤
      (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let w1a := Real.pi * ((a₁ : ℝ) + 1) / L
    let w1b := Real.pi * ((b₁ : ℝ) + 1) / L
    let D1 : ℝ → ℝ := fun t =>
      (w1a * dirCos1D L a₁ t * dirSine1D L b₁ t + w1b * dirSine1D L a₁ t * dirCos1D L b₁ t) *
        dirSine1D L (a₁ + b₁ + p + 2) t
    let T2 : ℝ → ℝ := fun t =>
      dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L (a₂ + b₂ + q + 2) t
    let I1 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
      f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))
    let M₁ := ∫ x in boxSetND b3 L,
      f x * Real.exp (r * (x 0 + L / 2)) * dirCos1D L p (x 1) * dirSine1D L q (x 2)
    |I1 + α_r * M₁| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den w1a w1b D1 T2 I1 M₁
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hD1_c : Continuous D1 := by
    dsimp only [D1]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₁).continuous).mul
      (dirSine1D_contDiff L b₁).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₁).continuous).mul
        (contDiff_dirCos1D L b₁).continuous)).mul (dirSine1D_contDiff L _).continuous)
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hD1_b : ∀ t, |D1 t| ≤ (w1a + w1b) * Real.sqrt (2 / L) ^ 3 := fun t =>
    df_abs_deriv_triple_le hL (by dsimp only [w1a]; positivity)
      (by dsimp only [w1b]; positivity) a₁ b₁ _ t
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  have hM1_bd : |M₁| ≤ 2 * L ^ 2 * M_V * Real.exp (R * L) :=
    df_moment_abs_le hL hMV hR_nn hr_le_R hf.continuous hf_b (contDiff_dirCos1D L p).continuous
      (dirSine1D_contDiff L q).continuous (abs_dirCos1D_le hL p) (df_abs_dirSine1D_le q)
  set J1 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)
  have hstep1 : |I1 - J1| ≤
      (96 * L) * M_V * ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) := by
    have hsub : I1 - J1 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) * (D1 (x 1) * T2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))) :=
        (hf.continuous.mul (hKv_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)) :=
        (hG_cd.continuous.mul
          (hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den) (c₂ := -(4 * L ^ 2 / den))
        hc1 hc2 (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) *
            (D1 (x 1) * T2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I1, J1]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_val s - Real.exp (r * s))
      (hKv_c.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (T := fun t₁ t₂ => D1 t₁ * T2 t₂) (M_T := (w1a + w1b) * (8 / L ^ 3))
      ((hD1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        calc |D1 t₁| * |T2 t₂|
            ≤ ((w1a + w1b) * Real.sqrt (2 / L) ^ 3) * Real.sqrt (2 / L) ^ 3 :=
              mul_le_mul (hD1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * ((w1a + w1b) * (8 / L ^ 3)) *
            ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V * ((w1a + w1b) / den) *
            (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V * 3 *
            ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw1_le (by positivity)) hKval_err
            (intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hstep2 : |J1 + ((w1a + w1b) / den) * M₁| ≤
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J1 + ((w1a + w1b) / den) * M₁ =
        den⁻¹ * (4 * L ^ 2 * (∫ x in boxSetND b3 L,
          (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)) +
          (w1a + w1b) * M₁) := by dsimp only [J1]; ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    have hibp :=
      df_triple_deriv1_prod_err (p := p) (q := q) hL (by positivity) (by positivity) hG_cd hG_b
      (hdG_b 1 (by decide)) (hdG_b 2 (by decide)) hN1 ha₁ hb₁ ha₂ hb₂
    calc den⁻¹ * _
        ≤ den⁻¹ * ((w1a + w1b) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul_of_nonneg_left hibp (inv_pos.mpr hden_pos).le
      _ = ((w1a + w1b) / den) * ((30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by ring
      _ ≤ 3 * ((30 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          refine mul_le_mul hw1_le ?_ (by positivity) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
      _ = _ := by ring
  have hstep3 : |((w1a + w1b) / den) * M₁ - α_r * M₁| ≤
      2 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [← sub_mul, abs_mul]
    calc |(w1a + w1b) / den - α_r| * |M₁|
        ≤ ((c + 1) / Real.sqrt (N_idx : ℝ)) * (2 * L ^ 2 * M_V * Real.exp (R * L)) :=
          mul_le_mul hw1_rat hM1_bd (abs_nonneg _) (by positivity)
      _ = 2 * L ^ 2 * M_V * (c + 1) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by ring
      _ ≤ 2 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_le_P (by positivity))
            (Real.exp_pos _).le
  have hsplit : I1 + α_r * M₁ =
      (I1 - J1) + (J1 + ((w1a + w1b) / den) * M₁) - (((w1a + w1b) / den) * M₁ - α_r * M₁) := by
    ring
  rw [hsplit]
  have ht1 := abs_sub ((I1 - J1) + (J1 + ((w1a + w1b) / den) * M₁))
    (((w1a + w1b) / den) * M₁ - α_r * M₁)
  have ht2 := abs_add_le (I1 - J1) (J1 + ((w1a + w1b) / den) * M₁)
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hP_13 : P ≤ P ^ 3 := by
    have : 1 ≤ P ^ 2 := by nlinarith
    nlinarith
  have halg3 : 2 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : 2 * P ≤ 88 * Real.pi * P ^ 3 := by nlinarith
    calc 2 * L ^ 2 * M_V * P = (L ^ 2 * M_V) * (2 * P) := by ring
      _ ≤ (L ^ 2 * M_V) * (88 * Real.pi * P ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have halg1 : 96 * L * M_V *
      ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) =
      (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by ring
  have hsum_rhs : (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hnn : 0 ≤ (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by positivity
    have hrew : (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L) =
        (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
          Real.exp (R * L) +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) +
        88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) +
        (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by ring
    linarith
  linarith

/-- Symmetric factored `I2` error estimate (`|I2 + β * M₂|`) for positive-mode configurations. -/
private lemma df_conv_I2_pos_err {L M_V M_dV r R P c β_r : ℝ}
    {a₁ b₁ a₂ b₂ p q N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hc_nn : 0 ≤ c) (hP_ge1 : 1 ≤ P) (hc1_le_P : c + 1 ≤ P) (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hw2_le : (Real.pi * ((a₂ : ℝ) + 1) / L + Real.pi * ((b₂ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 3)
    (hw2_rat : |(Real.pi * ((a₂ : ℝ) + 1) / L + Real.pi * ((b₂ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) - β_r| ≤ (c + 1) / Real.sqrt (N_idx : ℝ))
    (hKval_err : ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)| ≤
      (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let w2a := Real.pi * ((a₂ : ℝ) + 1) / L
    let w2b := Real.pi * ((b₂ : ℝ) + 1) / L
    let T1 : ℝ → ℝ := fun t =>
      dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L (a₁ + b₁ + p + 2) t
    let D2 : ℝ → ℝ := fun t =>
      (w2a * dirCos1D L a₂ t * dirSine1D L b₂ t + w2b * dirSine1D L a₂ t * dirCos1D L b₂ t) *
        dirSine1D L (a₂ + b₂ + q + 2) t
    let I2 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
      f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))
    let M₂ := ∫ x in boxSetND b3 L,
      f x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1) * dirCos1D L q (x 2)
    |I2 + β_r * M₂| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den w2a w2b T1 D2 I2 M₂
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hD2_c : Continuous D2 := by
    dsimp only [D2]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₂).continuous).mul
      (dirSine1D_contDiff L b₂).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₂).continuous).mul
        (contDiff_dirCos1D L b₂).continuous)).mul (dirSine1D_contDiff L _).continuous)
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hD2_b : ∀ t, |D2 t| ≤ (w2a + w2b) * Real.sqrt (2 / L) ^ 3 := fun t =>
    df_abs_deriv_triple_le hL (by dsimp only [w2a]; positivity)
      (by dsimp only [w2b]; positivity) a₂ b₂ _ t
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  have hM2_bd : |M₂| ≤ 2 * L ^ 2 * M_V * Real.exp (R * L) :=
    df_moment_abs_le hL hMV hR_nn hr_le_R hf.continuous hf_b (dirSine1D_contDiff L p).continuous
      (contDiff_dirCos1D L q).continuous (df_abs_dirSine1D_le p) (abs_dirCos1D_le hL q)
  set J2 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)
  have hstep1 : |I2 - J2| ≤
      (96 * L) * M_V * ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) := by
    have hsub : I2 - J2 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) * (T1 (x 1) * D2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))) :=
        (hf.continuous.mul (hKv_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)) :=
        (hG_cd.continuous.mul
          (hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den) (c₂ := -(4 * L ^ 2 / den))
        hc1 hc2 (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) *
            (T1 (x 1) * D2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I2, J2]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_val s - Real.exp (r * s))
      (hKv_c.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (T := fun t₁ t₂ => T1 t₁ * D2 t₂) (M_T := (w2a + w2b) * (8 / L ^ 3))
      ((hT1_c.comp continuous_fst).mul (hD2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        calc |T1 t₁| * |D2 t₂|
            ≤ Real.sqrt (2 / L) ^ 3 * ((w2a + w2b) * Real.sqrt (2 / L) ^ 3) :=
              mul_le_mul (hT1_b t₁) (hD2_b t₂) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * ((w2a + w2b) * (8 / L ^ 3)) *
            ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V * ((w2a + w2b) / den) *
            (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V * 3 *
            ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw2_le (by positivity)) hKval_err
            (intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hstep2 : |J2 + ((w2a + w2b) / den) * M₂| ≤
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J2 + ((w2a + w2b) / den) * M₂ =
        den⁻¹ * (4 * L ^ 2 * (∫ x in boxSetND b3 L,
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)) +
          (w2a + w2b) * M₂) := by dsimp only [J2]; ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    have hibp :=
      df_triple_deriv2_prod_err (p := p) (q := q) hL (by positivity) (by positivity) hG_cd hG_b
      (hdG_b 1 (by decide)) (hdG_b 2 (by decide)) hN1 ha₁ hb₁ ha₂ hb₂
    calc den⁻¹ * _
        ≤ den⁻¹ * ((w2a + w2b) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul_of_nonneg_left hibp (inv_pos.mpr hden_pos).le
      _ = ((w2a + w2b) / den) * ((30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by ring
      _ ≤ 3 * ((30 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          refine mul_le_mul hw2_le ?_ (by positivity) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
      _ = _ := by ring
  have hstep3 : |((w2a + w2b) / den) * M₂ - β_r * M₂| ≤
      2 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [← sub_mul, abs_mul]
    calc |(w2a + w2b) / den - β_r| * |M₂|
        ≤ ((c + 1) / Real.sqrt (N_idx : ℝ)) * (2 * L ^ 2 * M_V * Real.exp (R * L)) :=
          mul_le_mul hw2_rat hM2_bd (abs_nonneg _) (by positivity)
      _ = 2 * L ^ 2 * M_V * (c + 1) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by ring
      _ ≤ 2 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_le_P (by positivity))
            (Real.exp_pos _).le
  have hsplit : I2 + β_r * M₂ =
      (I2 - J2) + (J2 + ((w2a + w2b) / den) * M₂) - (((w2a + w2b) / den) * M₂ - β_r * M₂) := by
    ring
  rw [hsplit]
  have ht1 := abs_sub ((I2 - J2) + (J2 + ((w2a + w2b) / den) * M₂))
    (((w2a + w2b) / den) * M₂ - β_r * M₂)
  have ht2 := abs_add_le (I2 - J2) (J2 + ((w2a + w2b) / den) * M₂)
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hP_13 : P ≤ P ^ 3 := by
    have : 1 ≤ P ^ 2 := by nlinarith
    nlinarith
  have halg3 : 2 * L ^ 2 * M_V * P * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : 2 * P ≤ 88 * Real.pi * P ^ 3 := by nlinarith
    calc 2 * L ^ 2 * M_V * P = (L ^ 2 * M_V) * (2 * P) := by ring
      _ ≤ (L ^ 2 * M_V) * (88 * Real.pi * P ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have halg1 : 96 * L * M_V *
      ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) =
      (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by ring
  have hsum_rhs : (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hnn : 0 ≤ (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by positivity
    have hrew : (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L) =
        (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
          Real.exp (R * L) +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) +
        88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) +
        (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by ring
    linarith
  linarith

/-- Shared ratio bounds on `(lam1 + lam2) / den`, `(w1a + w1b) / den`, `(w2a + w2b) / den`. -/
private lemma df_conv_freq_ratio_bounds {L c : ℝ} {α β N_idx : ℕ}
    (hL : 0 < L) (hc_nn : 0 ≤ c) (hα2 : α ≤ 2) (hβ2 : β ≤ 2) (hN1 : 1 ≤ N_idx)
    (hΔ_le : 4 * symDelta c N_idx ≤ N_idx) :
    let K := symK c N_idx
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let lam1 := faceHarmFreq L (α * N_idx) (β * K)
    let lam2 := faceHarmFreq L (α * K) (β * N_idx)
    let w1a := Real.pi * (((α * N_idx : ℕ) : ℝ) + 1) / L
    let w1b := Real.pi * (((α * K : ℕ) : ℝ) + 1) / L
    let w2a := Real.pi * (((β * K : ℕ) : ℝ) + 1) / L
    let w2b := Real.pi * (((β * N_idx : ℕ) : ℝ) + 1) / L
    (lam1 + lam2) / den ≤ 6 ∧
    (w1a + w1b) / den ≤ 3 ∧
    (w2a + w2b) / den ≤ 3 ∧
    |(w1a + w1b) / den - (α : ℝ)| ≤ (c + 1) / Real.sqrt (N_idx : ℝ) ∧
    |(w2a + w2b) / den - (β : ℝ)| ≤ (c + 1) / Real.sqrt (N_idx : ℝ) := by
  intro K den lam1 lam2 w1a w1b w2a w2b
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge1 : 1 ≤ Real.sqrt (N_idx : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hK_le : K ≤ N_idx := Nat.sub_le _ _
  have hαr : (α : ℝ) ≤ 2 := by exact_mod_cast hα2
  have hβr : (β : ℝ) ≤ 2 := by exact_mod_cast hβ2
  have hKr : (K : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hK_le
  have hN1r : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
  have hK_c : (K : ℝ) = (N_idx : ℝ) - (symDelta c N_idx : ℝ) := Nat.cast_sub (by omega)
  have hΔ_ub : (symDelta c N_idx : ℝ) ≤ c * Real.sqrt (N_idx : ℝ) := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlam1_ub : lam1 ≤ (Real.pi / L) * (3 * ((N_idx : ℝ) + 1)) := by
      unfold lam1 faceHarmFreq
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ((α * N_idx : ℕ) : ℝ) + 1 ≤ 2 * ((N_idx : ℝ) + 1) := by push_cast; nlinarith
      have h2 : ((β * K : ℕ) : ℝ) + 1 ≤ 2 * ((N_idx : ℝ) + 1) := by push_cast; nlinarith
      have hsq : (((α * N_idx : ℕ) : ℝ) + 1) ^ 2 + (((β * K : ℕ) : ℝ) + 1) ^ 2 ≤
          (3 * ((N_idx : ℝ) + 1)) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hlam2_ub : lam2 ≤ (Real.pi / L) * (3 * ((N_idx : ℝ) + 1)) := by
      unfold lam2 faceHarmFreq
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ((α * K : ℕ) : ℝ) + 1 ≤ 2 * ((N_idx : ℝ) + 1) := by push_cast; nlinarith
      have h2 : ((β * N_idx : ℕ) : ℝ) + 1 ≤ 2 * ((N_idx : ℝ) + 1) := by push_cast; nlinarith
      have hsq : (((α * K : ℕ) : ℝ) + 1) ^ 2 + (((β * N_idx : ℕ) : ℝ) + 1) ^ 2 ≤
          (3 * ((N_idx : ℝ) + 1)) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    rw [div_le_iff₀ hden_pos]; dsimp only [den]
    have hpiL : (0 : ℝ) ≤ Real.pi / L := by positivity
    nlinarith
  · rw [div_le_iff₀ hden_pos]; dsimp only [w1a, w1b, den]; push_cast
    rw [show Real.pi * ((α : ℝ) * (N_idx : ℝ) + 1) / L +
        Real.pi * ((α : ℝ) * (K : ℝ) + 1) / L =
        (Real.pi / L) * ((α : ℝ) * ((N_idx : ℝ) + (K : ℝ)) + 2) by ring]
    have h2 : (α : ℝ) * ((N_idx : ℝ) + (K : ℝ)) + 2 ≤ 6 * (N_idx : ℝ) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Real.pi / L)
    linarith
  · rw [div_le_iff₀ hden_pos]; dsimp only [w2a, w2b, den]; push_cast
    rw [show Real.pi * ((β : ℝ) * (K : ℝ) + 1) / L +
        Real.pi * ((β : ℝ) * (N_idx : ℝ) + 1) / L =
        (Real.pi / L) * ((β : ℝ) * ((K : ℝ) + (N_idx : ℝ)) + 2) by ring]
    have h2 : (β : ℝ) * ((K : ℝ) + (N_idx : ℝ)) + 2 ≤ 6 * (N_idx : ℝ) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Real.pi / L)
    linarith
  · have hrew : (w1a + w1b) / den - (α : ℝ) =
        (2 - (α : ℝ) * (symDelta c N_idx : ℝ)) / (2 * (N_idx : ℝ)) := by
      dsimp only [w1a, w1b, den]; push_cast; rw [hK_c]
      field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * (N_idx : ℝ)),
      div_le_div_iff₀ (by positivity) hsqN_pos]
    have hnum : |2 - (α : ℝ) * (symDelta c N_idx : ℝ)| ≤ 2 * (c + 1) * Real.sqrt (N_idx : ℝ) := by
      have h1 := abs_sub (2 : ℝ) ((α : ℝ) * (symDelta c N_idx : ℝ))
      have hαΔ : 0 ≤ (α : ℝ) * (symDelta c N_idx : ℝ) := by positivity
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hαΔ] at h1
      nlinarith
    calc _ ≤ (2 * (c + 1) * Real.sqrt (N_idx : ℝ)) * Real.sqrt (N_idx : ℝ) :=
          mul_le_mul_of_nonneg_right hnum hsqN_pos.le
      _ = (c + 1) * (2 * Real.sqrt (N_idx : ℝ) ^ 2) := by ring
      _ = (c + 1) * (2 * (N_idx : ℝ)) := by rw [Real.sq_sqrt hN_pos.le]
  · have hrew : (w2a + w2b) / den - (β : ℝ) =
        (2 - (β : ℝ) * (symDelta c N_idx : ℝ)) / (2 * (N_idx : ℝ)) := by
      dsimp only [w2a, w2b, den]; push_cast; rw [hK_c]
      field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * (N_idx : ℝ)),
      div_le_div_iff₀ (by positivity) hsqN_pos]
    have hnum : |2 - (β : ℝ) * (symDelta c N_idx : ℝ)| ≤ 2 * (c + 1) * Real.sqrt (N_idx : ℝ) := by
      have h1 := abs_sub (2 : ℝ) ((β : ℝ) * (symDelta c N_idx : ℝ))
      have hβΔ : 0 ≤ (β : ℝ) * (symDelta c N_idx : ℝ) := by positivity
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hβΔ] at h1
      nlinarith
    calc _ ≤ (2 * (c + 1) * Real.sqrt (N_idx : ℝ)) * Real.sqrt (N_idx : ℝ) :=
          mul_le_mul_of_nonneg_right hnum hsqN_pos.le
      _ = (c + 1) * (2 * Real.sqrt (N_idx : ℝ) ^ 2) := by ring
      _ = (c + 1) * (2 * (N_idx : ℝ)) := by rw [Real.sq_sqrt hN_pos.le]

/-- Shared 4-piece decomposition of `(4 L^2 / den) * (8 exp(-lam0 L) ∫ pairing)` into
`I0 + I1 + I2 + IQ`, reused across all 5 opposite-face configs. -/
private lemma df_conv_sum_I_eq {L : ℝ} (hL : 0 < L) (a₁ a₂ b₁ b₂ d₁ d₂ N_idx : ℕ)
    {V : R3 → R3} {Q : R3 → ℝ}
    (hV_c : ∀ j : Fin 3, Continuous (fun x => V x j)) (hQ_c : Continuous Q) :
    let g₁ := topFaceHarm L a₁ a₂
    let g₂ := topFaceHarm L b₁ b₂
    let h := botFaceHarm L d₁ d₂
    let lam1 := faceHarmFreq L a₁ a₂
    let lam2 := faceHarmFreq L b₁ b₂
    let lam0 := faceHarmFreq L d₁ d₂
    let w1a := Real.pi * ((a₁ : ℝ) + 1) / L
    let w1b := Real.pi * ((b₁ : ℝ) + 1) / L
    let w2a := Real.pi * ((a₂ : ℝ) + 1) / L
    let w2b := Real.pi * ((b₂ : ℝ) + 1) / L
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let K_val : ℝ → ℝ := fun s =>
      8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
        Real.sinh (lam0 * (L - s))
    let K_der : ℝ → ℝ := fun s =>
      8 * Real.exp (-lam0 * L) *
        (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
          lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
        Real.sinh (lam0 * (L - s))
    let T1 : ℝ → ℝ := fun t => dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L d₁ t
    let T2 : ℝ → ℝ := fun t => dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L d₂ t
    let D1 : ℝ → ℝ := fun t =>
      (w1a * dirCos1D L a₁ t * dirSine1D L b₁ t + w1b * dirSine1D L a₁ t * dirCos1D L b₁ t) *
        dirSine1D L d₁ t
    let D2 : ℝ → ℝ := fun t =>
      (w2a * dirCos1D L a₂ t * dirSine1D L b₂ t + w2b * dirSine1D L a₂ t * dirCos1D L b₂ t) *
        dirSine1D L d₂ t
    (4 * L ^ 2 / den) *
      (∫ x in boxSetND b3 L, V x 0 * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) +
    (4 * L ^ 2 / den) *
      (∫ x in boxSetND b3 L, V x 1 * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))) +
    (4 * L ^ 2 / den) *
      (∫ x in boxSetND b3 L, V x 2 * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))) +
    (4 * L ^ 2 / den) * (∫ x in boxSetND b3 L, Q x * K_val (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) =
      (4 * L ^ 2 / den) * (8 * Real.exp (-lam0 * L) * ∫ x in boxSetND b3 L,
        (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ + Q x * g₁ x * g₂ x) * h x) := by
  intro g₁ g₂ h lam1 lam2 lam0 w1a w1b w2a w2b den K_val K_der T1 T2 D1 D2
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hD1_c : Continuous D1 := by
    dsimp only [D1]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₁).continuous).mul
      (dirSine1D_contDiff L b₁).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₁).continuous).mul
        (contDiff_dirCos1D L b₁).continuous)).mul (dirSine1D_contDiff L d₁).continuous)
  have hD2_c : Continuous D2 := by
    dsimp only [D2]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₂).continuous).mul
      (dirSine1D_contDiff L b₂).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₂).continuous).mul
        (contDiff_dirCos1D L b₂).continuous)).mul (dirSine1D_contDiff L d₂).continuous)
  have hKv_c : Continuous K_val := by dsimp only [K_val]; fun_prop
  have hKd_c : Continuous K_der := by dsimp only [K_der]; fun_prop
  have hc0 : Continuous (fun x : R3 => V x 0 * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) :=
    ((hV_c 0).mul (hKd_c.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
      ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
        (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hc1 : Continuous (fun x : R3 => V x 1 * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))) :=
    ((hV_c 1).mul (hKv_c.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
      ((hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
        (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hc2 : Continuous (fun x : R3 => V x 2 * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))) :=
    ((hV_c 2).mul (hKv_c.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
      ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
        (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hcQ : Continuous (fun x : R3 => Q x * K_val (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) :=
    (hQ_c.mul (hKv_c.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
      ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
        (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have h4 := df_box_lincomb4 (L := L)
    (c₁ := 4 * L ^ 2 / den) (c₂ := 4 * L ^ 2 / den) (c₃ := 4 * L ^ 2 / den) (c₄ := 4 * L ^ 2 / den)
    hc0 hc1 hc2 hcQ
    (F := fun x => (4 * L ^ 2 / den) * (8 * Real.exp (-lam0 * L) *
      ((⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ + Q x * g₁ x * g₂ x) * h x))) fun x => by
      rw [df_conv_pairing_expand hL a₁ a₂ b₁ b₂ d₁ d₂ V Q x]
      dsimp only [K_der, K_val, T1, T2, D1, D2, lam1, lam2, lam0, w1a, w1b, w2a, w2b]; ring
  rw [h4, integral_const_mul, integral_const_mul]

/-- **Single-Config Positive-Mode Convection Extraction (`α, β ∈ {1, 2}`):**
From a single opposite-face multilinear bound `E_data` at indices
`a = (α N, β K)`, `b = (α K, β N)`, `d = (α (N + K) + p + 2, β (N + K) + q + 2)`,
extracts an explicit quantitative bound on
`|√(α² + β²) M₀(p,q,n) - α M₁(p,q,n) - β M₂(p,q,n)|`. -/
lemma dfConv_posConfig_eval_le
    {L M_V M_dV M_Q E_data : ℝ} (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q)
    {V : R3 → R3} {Q : R3 → ℝ}
    (hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => V x j))
    (hQ_c : Continuous Q)
    (hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |V x j| ≤ M_V)
    (hdV_b : ∀ j : Fin 3, ∀ i : Fin 3, i ≠ 0 →
      ∀ x ∈ closedBox3 L, |dirDerivR b3 i (fun y => V y j) x| ≤ M_dV)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q x| ≤ M_Q)
    {α β p q n N_idx : ℕ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2)
    (hN1 : 1 ≤ N_idx)
    (hΔ_le : 4 * symDelta (slopeRateParam L α β (p + 2) (q + 2) n) N_idx ≤ N_idx)
    (hpq_le : 4 * (p + q + 6) ≤ N_idx)
    (hfreq_le : (72 * Real.pi / L) *
      (slopeRateParam L α β (p + 2) (q + 2) n + (p : ℝ) + (q : ℝ) + 8) ^ 3 ≤
      Real.sqrt (N_idx : ℝ))
    (hI_N : let c := slopeRateParam L α β (p + 2) (q + 2) n
      let K := symK c N_idx
      let g₁ := topFaceHarm L (α * N_idx) (β * K)
      let g₂ := topFaceHarm L (α * K) (β * N_idx)
      let h := botFaceHarm L (α * (N_idx + K) + p + 2) (β * (N_idx + K) + q + 2)
      let lam0 := faceHarmFreq L (α * (N_idx + K) + p + 2) (β * (N_idx + K) + q + 2)
      |8 * Real.exp (-lam0 * L) * ∫ x in boxSetND b3 L,
        (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ + Q x * g₁ x * g₂ x) * h x| ≤ E_data) :
    let r : ℝ := 1 + (n : ℝ)
    let M₀ : ℝ := ∫ x in boxSetND b3 L, V x 0 * Real.exp (r * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)
    let M₁ : ℝ := ∫ x in boxSetND b3 L, V x 1 * Real.exp (r * (x 0 + L / 2)) *
      dirCos1D L p (x 1) * dirSine1D L q (x 2)
    let M₂ : ℝ := ∫ x in boxSetND b3 L, V x 2 * Real.exp (r * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirCos1D L q (x 2)
    let P : ℝ := 3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 4 * (q : ℝ) + 26
    |Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀ - (α : ℝ) * M₁ - (β : ℝ) * M₂| ≤
      (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) * E_data +
        ((28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) *
          Real.exp (((n : ℝ) + 2) * L)) / Real.sqrt (N_idx : ℝ) := by
  intro r M₀ M₁ M₂ P
  set c : ℝ := slopeRateParam L α β (p + 2) (q + 2) n
  set K : ℕ := symK c N_idx
  set a₁ : ℕ := α * N_idx
  set a₂ : ℕ := β * K
  set b₁ : ℕ := α * K
  set b₂ : ℕ := β * N_idx
  set d₁ : ℕ := α * (N_idx + K) + (p + 2)
  set d₂ : ℕ := β * (N_idx + K) + (q + 2)
  set lam1 : ℝ := faceHarmFreq L a₁ a₂
  set lam2 : ℝ := faceHarmFreq L b₁ b₂
  set lam0 : ℝ := faceHarmFreq L d₁ d₂
  set R : ℝ := (n : ℝ) + 2
  set den : ℝ := 2 * (Real.pi / L) * (N_idx : ℝ)
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hc_nn : 0 ≤ c := slopeRateParam_nonneg L α β (p + 2) (q + 2) n
  have hc_le : c ≤ 3 * (L + (n : ℝ) + ((p + 2 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 2) :=
    slopeRateParam_le hL hα1 hα2 hβ1 hβ2 (by omega) (by omega) n
  have hU_le_P : c + ((p + 2 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 4 ≤ P := by
    dsimp only [P]; push_cast at hc_le ⊢; linarith
  have hP_ge1 : 1 ≤ P := by
    dsimp only [P]
    have h1 : (0 : ℝ) ≤ 3 * (n : ℝ) + 4 * (p : ℝ) + 4 * (q : ℝ) := by positivity
    linarith
  have hc2_le_P : c + 2 ≤ P := by
    have : (0 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hc1_le_P : c + 1 ≤ P := by linarith
  have hrate_eq : slopeLaplaceRate L α β c (p + 2) (q + 2) = r :=
    slopeLaplaceRate_slopeRateParam hL hα1 hβ1 (by omega) (by omega) n
  have ⟨hfreq_err, hlam_rat, h10, h20, hlam1_ge, hlam2_ge, hlam0_ge⟩ :=
    abs_slope_freq_diff_sub_rate_le hL hc_nn hα1 hα2 hβ1 hβ2 (by omega) (by omega) hN1
      hΔ_le (by omega : 4 * ((p + 2) + (q + 2) + 2) ≤ N_idx)
  rw [hrate_eq] at hfreq_err
  have hfreq_err' : |lam1 + lam2 - lam0 - r| ≤
      (72 * Real.pi / L) * P ^ 3 / Real.sqrt (N_idx : ℝ) := by
    refine hfreq_err.trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsqN_pos.le
    exact pow_le_pow_left₀ (by positivity) hU_le_P 3
  have hfreq_le1 : |lam1 + lam2 - lam0 - r| ≤ 1 := by
    refine hfreq_err.trans ((div_le_one hsqN_pos).mpr ?_)
    convert hfreq_le using 2; push_cast; ring
  have hd_le_R : lam1 + lam2 - lam0 ≤ R := by
    have := (abs_le.mp hfreq_le1).2; dsimp only [r, R] at this ⊢; linarith
  have hr_le_R : r ≤ R := by dsimp only [r, R]; linarith
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hK_ge : 3 * N_idx ≤ 4 * K := by dsimp only [K, symK]; omega
  have ha1_ge : N_idx ≤ 2 * a₁ + 1 := by
    have : N_idx ≤ a₁ := Nat.le_mul_of_pos_left N_idx (by omega)
    omega
  have hb1_ge : N_idx ≤ 2 * b₁ + 1 := by
    have : K ≤ b₁ := Nat.le_mul_of_pos_left K (by omega)
    omega
  have ha2_ge : N_idx ≤ 2 * a₂ + 1 := by
    have : K ≤ a₂ := Nat.le_mul_of_pos_left K (by omega)
    omega
  have hb2_ge : N_idx ≤ 2 * b₂ + 1 := by
    have : N_idx ≤ b₂ := Nat.le_mul_of_pos_left N_idx (by omega)
    omega
  have hd1_eq : d₁ = a₁ + b₁ + p + 2 := by dsimp only [d₁, a₁, b₁]; ring
  have hd2_eq : d₂ = a₂ + b₂ + q + 2 := by dsimp only [d₂, a₂, b₂]; ring
  have ⟨hlam_sum_le, hw1_le, hw2_le, hw1_rat, hw2_rat⟩ :=
    df_conv_freq_ratio_bounds hL hc_nn hα2 hβ2 hN1 hΔ_le
  have ⟨hKval_err, hKder_err, hKv_L1⟩ :=
    df_conv_kernel_bounds hL (faceHarmFreq_pos hL a₁ a₂) (faceHarmFreq_pos hL b₁ b₂)
      (faceHarmFreq_pos hL d₁ d₂) h10 h20 hR_nn hr_le_R hd_le_R hN1 hlam1_ge hlam2_ge hlam0_ge
      hlam_sum_le hfreq_err'
  set K_val : ℝ → ℝ := fun s =>
    8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
      Real.sinh (lam0 * (L - s))
  set K_der : ℝ → ℝ := fun s =>
    8 * Real.exp (-lam0 * L) *
      (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
        lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
      Real.sinh (lam0 * (L - s))
  set T1 : ℝ → ℝ := fun t => dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L d₁ t
  set T2 : ℝ → ℝ := fun t => dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L d₂ t
  set w1a : ℝ := Real.pi * ((a₁ : ℝ) + 1) / L
  set w1b : ℝ := Real.pi * ((b₁ : ℝ) + 1) / L
  set w2a : ℝ := Real.pi * ((a₂ : ℝ) + 1) / L
  set w2b : ℝ := Real.pi * ((b₂ : ℝ) + 1) / L
  set D1 : ℝ → ℝ := fun t =>
    (w1a * dirCos1D L a₁ t * dirSine1D L b₁ t + w1b * dirSine1D L a₁ t * dirCos1D L b₁ t) *
      dirSine1D L d₁ t
  set D2 : ℝ → ℝ := fun t =>
    (w2a * dirCos1D L a₂ t * dirSine1D L b₂ t + w2b * dirSine1D L a₂ t * dirCos1D L b₂ t) *
      dirSine1D L d₂ t
  set I0 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 0 * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  set I1 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 1 * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))
  set I2 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 2 * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))
  set IQ : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    Q x * K_val (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  have hsum_I := df_conv_sum_I_eq hL a₁ a₂ b₁ b₂ d₁ d₂ N_idx (fun j => (hV_cd j).continuous) hQ_c
  have hsum_bd : |I0 + I1 + I2 + IQ| ≤ (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) * E_data := by
    rw [hsum_I, abs_mul, abs_of_pos (by positivity)]
    rw [show 4 * L ^ 2 / (2 * (Real.pi / L) * (N_idx : ℝ)) =
        2 * L ^ 3 / (Real.pi * (N_idx : ℝ)) by
      field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [d₁, d₂, add_assoc] using hI_N
  have hI0_err : |I0 - Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀| ≤
      ((14000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (640 * L ^ 2 / Real.pi) * M_V +
        (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h :=
      df_conv_I0_pos_err (p := p) (q := q) hL hMV hMdV hR_nn hr_le_R hc_nn hP_ge1 hc2_le_P hN1
      ha1_ge hb1_ge ha2_ge hb2_ge (hV_cd 0) (hV_b 0) (hdV_b 0)
      (by dsimp only [K_der]; fun_prop) hlam_sum_le
      (add_nonneg (faceHarmFreq_pos hL a₁ a₂).le (faceHarmFreq_pos hL b₁ b₂).le)
      hlam_rat hKder_err
    simpa only [I0, M₀, T1, T2, hd1_eq, hd2_eq] using h
  have hI1_err : |I1 + (α : ℝ) * M₁| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h :=
      df_conv_I1_pos_err (p := p) (q := q) hL hMV hMdV hR_nn hr_le_R hc_nn hP_ge1 hc1_le_P hN1
      ha1_ge hb1_ge ha2_ge hb2_ge (hV_cd 1) (hV_b 1) (hdV_b 1)
      (by dsimp only [K_val]; fun_prop) hw1_le hw1_rat hKval_err
    simpa only [I1, M₁, D1, T2, hd1_eq, hd2_eq] using h
  have hI2_err : |I2 + (β : ℝ) * M₂| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h :=
      df_conv_I2_pos_err (p := p) (q := q) hL hMV hMdV hR_nn hr_le_R hc_nn hP_ge1 hc1_le_P hN1
      ha1_ge hb1_ge ha2_ge hb2_ge (hV_cd 2) (hV_b 2) (hdV_b 2)
      (by dsimp only [K_val]; fun_prop) hw2_le hw2_rat hKval_err
    simpa only [I2, M₂, T1, D2, hd1_eq, hd2_eq] using h
  have hIQ_bd : |IQ| ≤ (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) /
      Real.sqrt (N_idx : ℝ) :=
    df_conv_IQ_bound hL hMQ hN1 hQ_c hQ_b (by dsimp only [K_val]; fun_prop) hKv_L1
  have hdecomp : Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀ - (α : ℝ) * M₁ - (β : ℝ) * M₂ =
      (I0 + I1 + I2 + IQ) - (I0 - Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀) -
        (I1 + (α : ℝ) * M₁) - (I2 + (β : ℝ) * M₂) - IQ := by ring
  rw [hdecomp]
  have ht1 := abs_sub
    ((I0 + I1 + I2 + IQ) - (I0 - Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀) -
      (I1 + (α : ℝ) * M₁) - (I2 + (β : ℝ) * M₂)) IQ
  have ht2 := abs_sub
    ((I0 + I1 + I2 + IQ) - (I0 - Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀) -
      (I1 + (α : ℝ) * M₁)) (I2 + (β : ℝ) * M₂)
  have ht3 := abs_sub
    ((I0 + I1 + I2 + IQ) - (I0 - Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀)) (I1 + (α : ℝ) * M₁)
  have ht4 := abs_sub (I0 + I1 + I2 + IQ) (I0 - Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀)
  have hcombine :
      ((14000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (640 * L ^ 2 / Real.pi) * M_V +
          (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      ((28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hcoeff : 1240 * M_V + 360 * (2 * M_V + L * M_dV) ≤ 1000 * (2 * M_V + L * M_dV) := by
      have : 0 ≤ L * M_dV := by positivity
      linarith
    have hmul : (L ^ 2 / Real.pi) * (1240 * M_V + 360 * (2 * M_V + L * M_dV)) ≤
        (L ^ 2 / Real.pi) * (1000 * (2 * M_V + L * M_dV)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    have hmul' : ((14000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (640 * L ^ 2 / Real.pi) * M_V +
          (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) ≤
        (28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) := by
      have hrew1 : (640 * L ^ 2 / Real.pi) * M_V + (180 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (300 * L ^ 2 / Real.pi) * M_V + (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (300 * L ^ 2 / Real.pi) * M_V + (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) =
          (L ^ 2 / Real.pi) * (1240 * M_V + 360 * (2 * M_V + L * M_dV)) := by ring
      have hrew2 : (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) =
          (L ^ 2 / Real.pi) * (1000 * (2 * M_V + L * M_dV)) := by ring
      linarith
    have hexp := mul_le_mul_of_nonneg_right hmul' (Real.exp_pos (R * L)).le
    linarith
  linarith

/-! ### Section 3B: Exact `3 × 3` Multi-Angle Separation & Zero-Mode Convection Extraction -/

/-- **Exact `3 × 3` Multi-Angle Matrix Inversion (`det = 2√5 - 3√2 ≥ 1/5`):**
Separates `(M₀, M₁, M₂)` from the three integer-slope combinations `(1,1)`, `(2,1)`, `(1,2)`
with explicit operator norm `≤ 15`. -/
lemma df_three_by_three_sep {M₀ M₁ M₂ E₁ E₂ E₃ : ℝ}
    (h1 : |Real.sqrt 2 * M₀ - M₁ - M₂| ≤ E₁)
    (h2 : |Real.sqrt 5 * M₀ - 2 * M₁ - M₂| ≤ E₂)
    (h3 : |Real.sqrt 5 * M₀ - M₁ - 2 * M₂| ≤ E₃) :
    |M₀| ≤ 15 * (E₁ + E₂ + E₃) ∧
    |M₁| ≤ 15 * (E₁ + E₂ + E₃) ∧
    |M₂| ≤ 15 * (E₁ + E₂ + E₃) := by
  set R₁ := Real.sqrt 2 * M₀ - M₁ - M₂
  set R₂ := Real.sqrt 5 * M₀ - 2 * M₁ - M₂
  set R₃ := Real.sqrt 5 * M₀ - M₁ - 2 * M₂
  set det := 2 * Real.sqrt 5 - 3 * Real.sqrt 2
  have hE1 : 0 ≤ E₁ := (abs_nonneg _).trans h1
  have hE2 : 0 ≤ E₂ := (abs_nonneg _).trans h2
  have hE3 : 0 ≤ E₃ := (abs_nonneg _).trans h3
  have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
  have hsq5_le : Real.sqrt 5 ≤ 5 / 2 := by
    have : (5 : ℝ) ≤ (5 / 2) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
  have hdet_prod : (2 * Real.sqrt 5 + 3 * Real.sqrt 2) * det = 2 := by
    dsimp only [det]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (2 * Real.sqrt 5 + 3 * Real.sqrt 2) * (2 * Real.sqrt 5 - 3 * Real.sqrt 2)
        = 4 * Real.sqrt 5 ^ 2 - 9 * Real.sqrt 2 ^ 2 := by ring
      _ = 4 * 5 - 9 * 2 := by rw [h5, h2']
      _ = 2 := by norm_num
  have hsum_pos : 0 < 2 * Real.sqrt 5 + 3 * Real.sqrt 2 := by positivity
  have hsum_le : 2 * Real.sqrt 5 + 3 * Real.sqrt 2 ≤ 10 := by linarith
  have hdet_ge : (1 / 5 : ℝ) ≤ det := by
    have h1' : det = 2 / (2 * Real.sqrt 5 + 3 * Real.sqrt 2) := by
      rw [eq_div_iff hsum_pos.ne']; linarith
    rw [h1', le_div_iff₀ hsum_pos]; linarith
  have hdet_pos : 0 < det := by linarith
  have hM0_eq : det * M₀ = R₂ + R₃ - 3 * R₁ := by dsimp only [det, R₁, R₂, R₃]; ring
  have hM12_eq : det * (M₁ + M₂) = Real.sqrt 2 * (R₂ + R₃) - 2 * Real.sqrt 5 * R₁ := by
    dsimp only [det, R₁, R₂, R₃]; ring
  have hMdiff_eq : M₁ - M₂ = R₃ - R₂ := by dsimp only [R₂, R₃]; ring
  have hM0 : |M₀| ≤ 15 * (E₁ + E₂ + E₃) := by
    have hnum : |det * M₀| ≤ 3 * (E₁ + E₂ + E₃) := by
      rw [hM0_eq]
      have t1 := abs_sub (R₂ + R₃) (3 * R₁)
      have t2 := abs_add_le R₂ R₃
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t1
      linarith
    rw [abs_mul, abs_of_pos hdet_pos] at hnum
    have : (1 / 5 : ℝ) * |M₀| ≤ det * |M₀| := mul_le_mul_of_nonneg_right hdet_ge (abs_nonneg _)
    linarith
  have hM12 : |M₁ + M₂| ≤ 25 * (E₁ + E₂ + E₃) := by
    have hnum : |det * (M₁ + M₂)| ≤ 5 * (E₁ + E₂ + E₃) := by
      rw [hM12_eq]
      have t1 := abs_sub (Real.sqrt 2 * (R₂ + R₃)) (2 * Real.sqrt 5 * R₁)
      have t2 : |Real.sqrt 2 * (R₂ + R₃)| ≤ 2 * (E₂ + E₃) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        have := abs_add_le R₂ R₃
        have hsq2 : Real.sqrt 2 ≤ 2 := by linarith
        nlinarith [abs_nonneg (R₂ + R₃)]
      have t3 : |2 * Real.sqrt 5 * R₁| ≤ 5 * E₁ := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : 2 * Real.sqrt 5 ≤ 5 := by linarith
        nlinarith [abs_nonneg R₁]
      linarith
    rw [abs_mul, abs_of_pos hdet_pos] at hnum
    have : (1 / 5 : ℝ) * |M₁ + M₂| ≤ det * |M₁ + M₂| :=
      mul_le_mul_of_nonneg_right hdet_ge (abs_nonneg _)
    linarith
  have hMdiff : |M₁ - M₂| ≤ E₁ + E₂ + E₃ := by
    rw [hMdiff_eq]; linarith [abs_sub R₃ R₂]
  have hM1 : |M₁| ≤ 15 * (E₁ + E₂ + E₃) := by
    have h2M1 : 2 * M₁ = (M₁ + M₂) + (M₁ - M₂) := by ring
    have := abs_add_le (M₁ + M₂) (M₁ - M₂)
    rw [← h2M1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  have hM2 : |M₂| ≤ 15 * (E₁ + E₂ + E₃) := by
    have h2M2 : 2 * M₂ = (M₁ + M₂) - (M₁ - M₂) := by ring
    have := abs_sub (M₁ + M₂) (M₁ - M₂)
    rw [← h2M2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  exact ⟨hM0, hM1, hM2⟩

/-- Factored `I0` zero-shift bound along `x 1` (`d₁ = a₁ + b₁ + 1`). -/
private lemma df_conv_I0_zero1_err {L M_V M_dV lam1 lam2 r R P : ℝ}
    {a₁ b₁ a₂ b₂ d₂ N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hN1 : 1 ≤ N_idx) (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_der : ℝ → ℝ} (hKd_c : Continuous K_der)
    (hlam_sum_le : (lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 6)
    (hlam_sum_nn : 0 ≤ lam1 + lam2)
    (hKder_err : (∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) /
        (2 * (Real.pi / L) * (N_idx : ℝ)) ≤
      (432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let T1 : ℝ → ℝ := fun t => dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L (a₁ + b₁ + 1) t
    let T2 : ℝ → ℝ := fun t => dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L d₂ t
    |(4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))| ≤
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
        (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den T1 T2
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le d₂ t) (abs_nonneg _)
      (by positivity)
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  set I0 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  set J0 := (4 * L ^ 2 * (lam1 + lam2) / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)
  have hstep1 : |I0 - J0| ≤
      (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hsub : I0 - J0 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_der (x 0 + L / 2) - (lam1 + lam2) * Real.exp (r * (x 0 + L / 2))) *
          (T1 (x 1) * T2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) :=
        (hf.continuous.mul (hKd_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)) :=
        (hG_cd.continuous.mul
          (hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den)
        (c₂ := -(4 * L ^ 2 * (lam1 + lam2) / den)) hc1 hc2
        (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_der (x 0 + L / 2) - (lam1 + lam2) * Real.exp (r * (x 0 + L / 2))) *
            (T1 (x 1) * T2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I0, J0]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_der s - (lam1 + lam2) * Real.exp (r * s))
      (hKd_c.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
      (T := fun t₁ t₂ => T1 t₁ * T2 t₂) (M_T := 8 / L ^ 3)
      ((hT1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        exact mul_le_mul (hT1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity))
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * (8 / L ^ 3) *
            ∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V *
            ((∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) / den) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V *
            ((432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left hKder_err (by positivity)
      _ = _ := by ring
  have hstep2 : |J0| ≤
      (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J0 = ((lam1 + lam2) / den) * (2 * L) * (2 * L * ∫ x in boxSetND b3 L,
        (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)) := by dsimp only [J0]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam_sum_nn hden_pos.le),
      abs_of_pos (by positivity : 0 < 2 * L)]
    have hibp := df_zero1_sine_prod_err hL (by positivity) (by positivity) (by positivity)
      hG_cd hG_b (hdG_b 1 (by decide)) hT2_c hT2_b hN1 ha₁ hb₁
    have h4 : 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2)) = 4 := by
      have h1 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (2 / L) * Real.sqrt (L / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]; field_simp [hL.ne']; norm_num
      calc 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))
          = 2 * L * (Real.sqrt (2 / L) ^ 2 * (Real.sqrt (2 / L) * Real.sqrt (L / 2))) := by ring
        _ = 2 * L * ((2 / L) * 1) := by rw [h1, h2]
        _ = 4 := by field_simp [hL.ne']; ring
    calc ((lam1 + lam2) / den) * (2 * L) * _
        ≤ (6 * (2 * L)) * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2) *
            (6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlam_sum_le (by positivity)) hibp
            (abs_nonneg _) (by positivity)
      _ = 6 * (2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))) *
            ((6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          ring
      _ = (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / (N_idx : ℝ) := by
          rw [h4]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le_N
  have htri := abs_add_le (I0 - J0) J0
  rw [sub_add_cancel] at htri
  have hsum : (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
        (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by ring
  linarith

/-- Symmetric `I0` zero-shift bound along `x 2` (`d₂ = a₂ + b₂ + 1`). -/
private lemma df_conv_I0_zero2_err {L M_V M_dV lam1 lam2 r R P : ℝ}
    {a₁ b₁ d₁ a₂ b₂ N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hN1 : 1 ≤ N_idx) (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_der : ℝ → ℝ} (hKd_c : Continuous K_der)
    (hlam_sum_le : (lam1 + lam2) / (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 6)
    (hlam_sum_nn : 0 ≤ lam1 + lam2)
    (hKder_err : (∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) /
        (2 * (Real.pi / L) * (N_idx : ℝ)) ≤
      (432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let T1 : ℝ → ℝ := fun t => dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L d₁ t
    let T2 : ℝ → ℝ := fun t => dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L (a₂ + b₂ + 1) t
    |(4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))| ≤
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
        (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den T1 T2
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le d₁ t) (abs_nonneg _)
      (by positivity)
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  set I0 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  set J0 := (4 * L ^ 2 * (lam1 + lam2) / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)
  have hstep1 : |I0 - J0| ≤
      (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hsub : I0 - J0 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_der (x 0 + L / 2) - (lam1 + lam2) * Real.exp (r * (x 0 + L / 2))) *
          (T1 (x 1) * T2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))) :=
        (hf.continuous.mul (hKd_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)) :=
        (hG_cd.continuous.mul
          (hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den)
        (c₂ := -(4 * L ^ 2 * (lam1 + lam2) / den)) hc1 hc2
        (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_der (x 0 + L / 2) - (lam1 + lam2) * Real.exp (r * (x 0 + L / 2))) *
            (T1 (x 1) * T2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I0, J0]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_der s - (lam1 + lam2) * Real.exp (r * s))
      (hKd_c.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
      (T := fun t₁ t₂ => T1 t₁ * T2 t₂) (M_T := 8 / L ^ 3)
      ((hT1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        exact mul_le_mul (hT1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity))
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * (8 / L ^ 3) *
            ∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V *
            ((∫ s in (0 : ℝ)..L, |K_der s - (lam1 + lam2) * Real.exp (r * s)|) / den) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V *
            ((432 * Real.pi * L * P ^ 3 + 19 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left hKder_err (by positivity)
      _ = _ := by ring
  have hstep2 : |J0| ≤
      (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J0 = ((lam1 + lam2) / den) * (2 * L) * (2 * L * ∫ x in boxSetND b3 L,
        (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * T2 (x 2)) := by dsimp only [J0]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam_sum_nn hden_pos.le),
      abs_of_pos (by positivity : 0 < 2 * L)]
    have hibp := df_zero2_sine_prod_err hL (by positivity) (by positivity) (by positivity)
      hG_cd hG_b (hdG_b 2 (by decide)) hT1_c hT1_b hN1 ha₂ hb₂
    have h4 : 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2)) = 4 := by
      have h1 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (2 / L) * Real.sqrt (L / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]; field_simp [hL.ne']; norm_num
      calc 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))
          = 2 * L * (Real.sqrt (2 / L) ^ 2 * (Real.sqrt (2 / L) * Real.sqrt (L / 2))) := by ring
        _ = 2 * L * ((2 / L) * 1) := by rw [h1, h2]
        _ = 4 := by field_simp [hL.ne']; ring
    calc ((lam1 + lam2) / den) * (2 * L) * _
        ≤ (6 * (2 * L)) * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2) *
            (6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlam_sum_le (by positivity)) hibp
            (abs_nonneg _) (by positivity)
      _ = 6 * (2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))) *
            ((6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          ring
      _ = (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / (N_idx : ℝ) := by
          rw [h4]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsqN_pos hsqN_le_N
  have htri := abs_add_le (I0 - J0) J0
  rw [sub_add_cancel] at htri
  have hsum : (13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
        (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by ring
  linarith

/-- Factored `I2` zero-shift bound along `x 1` (`d₁ = a₁ + b₁ + 1`). -/
private lemma df_conv_I2_zero1_err {L M_V M_dV r R P : ℝ}
    {a₁ b₁ a₂ b₂ d₂ N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hN1 : 1 ≤ N_idx) (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hw2_le : (Real.pi * ((a₂ : ℝ) + 1) / L + Real.pi * ((b₂ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 3)
    (hKval_err : ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)| ≤
      (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let w2a := Real.pi * ((a₂ : ℝ) + 1) / L
    let w2b := Real.pi * ((b₂ : ℝ) + 1) / L
    let T1 : ℝ → ℝ := fun t => dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L (a₁ + b₁ + 1) t
    let D2 : ℝ → ℝ := fun t =>
      (w2a * dirCos1D L a₂ t * dirSine1D L b₂ t + w2b * dirSine1D L a₂ t * dirCos1D L b₂ t) *
        dirSine1D L d₂ t
    |(4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))| ≤
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
        (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den w2a w2b T1 D2
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hD2_c : Continuous D2 := by
    dsimp only [D2]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₂).continuous).mul
      (dirSine1D_contDiff L b₂).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₂).continuous).mul
        (contDiff_dirCos1D L b₂).continuous)).mul (dirSine1D_contDiff L d₂).continuous)
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hD2_b : ∀ t, |D2 t| ≤ (w2a + w2b) * Real.sqrt (2 / L) ^ 3 := fun t =>
    df_abs_deriv_triple_le hL (by dsimp only [w2a]; positivity)
      (by dsimp only [w2b]; positivity) a₂ b₂ d₂ t
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  set I2 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))
  set J2 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)
  have hstep1 : |I2 - J2| ≤
      (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hsub : I2 - J2 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) * (T1 (x 1) * D2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))) :=
        (hf.continuous.mul (hKv_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)) :=
        (hG_cd.continuous.mul
          (hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den) (c₂ := -(4 * L ^ 2 / den))
        hc1 hc2 (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) *
            (T1 (x 1) * D2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I2, J2]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_val s - Real.exp (r * s))
      (hKv_c.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (T := fun t₁ t₂ => T1 t₁ * D2 t₂) (M_T := (w2a + w2b) * (8 / L ^ 3))
      ((hT1_c.comp continuous_fst).mul (hD2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        calc |T1 t₁| * |D2 t₂|
            ≤ Real.sqrt (2 / L) ^ 3 * ((w2a + w2b) * Real.sqrt (2 / L) ^ 3) :=
              mul_le_mul (hT1_b t₁) (hD2_b t₂) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * ((w2a + w2b) * (8 / L ^ 3)) *
            ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V * ((w2a + w2b) / den) *
            (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V * 3 *
            ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw2_le (by positivity)) hKval_err
            (intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hstep2 : |J2| ≤
      (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J2 = (2 * L / den) * (2 * L * ∫ x in boxSetND b3 L,
        (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)) := by dsimp only [J2]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * L / den)]
    have hibp := df_zero1_sine_prod_err hL (by positivity) (by positivity)
      (by dsimp only [w2a, w2b]; positivity) hG_cd hG_b (hdG_b 1 (by decide)) hD2_c hD2_b
      hN1 ha₁ hb₁
    have h4 : 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2)) = 4 := by
      have h1 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (2 / L) * Real.sqrt (L / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]; field_simp [hL.ne']; norm_num
      calc 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))
          = 2 * L * (Real.sqrt (2 / L) ^ 2 * (Real.sqrt (2 / L) * Real.sqrt (L / 2))) := by ring
        _ = 2 * L * ((2 / L) * 1) := by rw [h1, h2]
        _ = 4 := by field_simp [hL.ne']; ring
    calc (2 * L / den) * _
        ≤ (2 * L / den) * ((w2a + w2b) * Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2) *
            (6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul_of_nonneg_left hibp (by positivity)
      _ = ((w2a + w2b) / den) * (2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))) *
            ((6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          ring
      _ ≤ 3 * 4 * ((6 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) * (2 * M_V + L * M_dV) *
            Real.exp (R * L)) := by
          rw [h4]
          refine mul_le_mul (mul_le_mul_of_nonneg_right hw2_le (by norm_num)) ?_
            (by positivity) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
      _ = _ := by ring
  have htri := abs_add_le (I2 - J2) J2
  rw [sub_add_cancel] at htri
  have hsum : (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
        (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by ring
  linarith

/-- Symmetric `I1` zero-shift bound along `x 2` (`d₂ = a₂ + b₂ + 1`). -/
private lemma df_conv_I1_zero2_err {L M_V M_dV r R P : ℝ}
    {a₁ b₁ d₁ a₂ b₂ N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hN1 : 1 ≤ N_idx) (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hw1_le : (Real.pi * ((a₁ : ℝ) + 1) / L + Real.pi * ((b₁ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 3)
    (hKval_err : ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)| ≤
      (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let w1a := Real.pi * ((a₁ : ℝ) + 1) / L
    let w1b := Real.pi * ((b₁ : ℝ) + 1) / L
    let D1 : ℝ → ℝ := fun t =>
      (w1a * dirCos1D L a₁ t * dirSine1D L b₁ t + w1b * dirSine1D L a₁ t * dirCos1D L b₁ t) *
        dirSine1D L d₁ t
    let T2 : ℝ → ℝ := fun t => dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L (a₂ + b₂ + 1) t
    |(4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))| ≤
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
        (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den w1a w1b D1 T2
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hD1_c : Continuous D1 := by
    dsimp only [D1]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₁).continuous).mul
      (dirSine1D_contDiff L b₁).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₁).continuous).mul
        (contDiff_dirCos1D L b₁).continuous)).mul (dirSine1D_contDiff L d₁).continuous)
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hD1_b : ∀ t, |D1 t| ≤ (w1a + w1b) * Real.sqrt (2 / L) ^ 3 := fun t =>
    df_abs_deriv_triple_le hL (by dsimp only [w1a]; positivity)
      (by dsimp only [w1b]; positivity) a₁ b₁ d₁ t
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  set I1 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))
  set J1 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)
  have hstep1 : |I1 - J1| ≤
      (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hsub : I1 - J1 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) * (D1 (x 1) * T2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))) :=
        (hf.continuous.mul (hKv_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)) :=
        (hG_cd.continuous.mul
          (hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den) (c₂ := -(4 * L ^ 2 / den))
        hc1 hc2 (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) *
            (D1 (x 1) * T2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I1, J1]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_val s - Real.exp (r * s))
      (hKv_c.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (T := fun t₁ t₂ => D1 t₁ * T2 t₂) (M_T := (w1a + w1b) * (8 / L ^ 3))
      ((hD1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        calc |D1 t₁| * |T2 t₂|
            ≤ ((w1a + w1b) * Real.sqrt (2 / L) ^ 3) * Real.sqrt (2 / L) ^ 3 :=
              mul_le_mul (hD1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * ((w1a + w1b) * (8 / L ^ 3)) *
            ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V * ((w1a + w1b) / den) *
            (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V * 3 *
            ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw1_le (by positivity)) hKval_err
            (intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hstep2 : |J1| ≤
      (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J1 = (2 * L / den) * (2 * L * ∫ x in boxSetND b3 L,
        (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)) := by dsimp only [J1]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * L / den)]
    have hibp := df_zero2_sine_prod_err hL (by positivity) (by positivity)
      (by dsimp only [w1a, w1b]; positivity) hG_cd hG_b (hdG_b 2 (by decide)) hD1_c hD1_b
      hN1 ha₂ hb₂
    have h4 : 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2)) = 4 := by
      have h1 : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (2 / L) * Real.sqrt (L / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]; field_simp [hL.ne']; norm_num
      calc 2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))
          = 2 * L * (Real.sqrt (2 / L) ^ 2 * (Real.sqrt (2 / L) * Real.sqrt (L / 2))) := by ring
        _ = 2 * L * ((2 / L) * 1) := by rw [h1, h2]
        _ = 4 := by field_simp [hL.ne']; ring
    calc (2 * L / den) * _
        ≤ (2 * L / den) * ((w1a + w1b) * Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2) *
            (6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul_of_nonneg_left hibp (by positivity)
      _ = ((w1a + w1b) / den) * (2 * L * (Real.sqrt (2 / L) ^ 3 * Real.sqrt (L / 2))) *
            ((6 * L ^ 2 / (Real.pi * (N_idx : ℝ))) * (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          ring
      _ ≤ 3 * 4 * ((6 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) * (2 * M_V + L * M_dV) *
            Real.exp (R * L)) := by
          rw [h4]
          refine mul_le_mul (mul_le_mul_of_nonneg_right hw1_le (by norm_num)) ?_
            (by positivity) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
      _ = _ := by ring
  have htri := abs_add_le (I1 - J1) J1
  rw [sub_add_cancel] at htri
  have hsum : (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) =
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
        (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by ring
  linarith

/-- Factored `I1` isolation of `-√(2/L) ∫ V₁ e^{r(x₀+L/2)} s_q(x₂)` for zero-mode config 1. -/
private lemma df_conv_I1_zero1_err {L M_V M_dV r R P c : ℝ}
    {a₁ b₁ a₂ b₂ q N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hc_nn : 0 ≤ c) (hP_ge1 : 1 ≤ P) (hc1_le_P : c + 1 ≤ P) (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hw1_le : (Real.pi * ((a₁ : ℝ) + 1) / L + Real.pi * ((b₁ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 3)
    (hw1_rat : |(Real.pi * ((a₁ : ℝ) + 1) / L + Real.pi * ((b₁ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) - 1| ≤ (c + 1) / Real.sqrt (N_idx : ℝ))
    (hKval_err : ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)| ≤
      (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let w1a := Real.pi * ((a₁ : ℝ) + 1) / L
    let w1b := Real.pi * ((b₁ : ℝ) + 1) / L
    let D1 : ℝ → ℝ := fun t =>
      (w1a * dirCos1D L a₁ t * dirSine1D L b₁ t + w1b * dirSine1D L a₁ t * dirCos1D L b₁ t) *
        dirSine1D L (a₁ + b₁ + 1) t
    let T2 : ℝ → ℝ := fun t =>
      dirSine1D L a₂ t * dirSine1D L b₂ t * dirSine1D L (a₂ + b₂ + q + 2) t
    let I1 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
      f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))
    let M₁₀ := Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
      f x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L q (x 2)
    |I1 + M₁₀| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den w1a w1b D1 T2 I1 M₁₀
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hD1_c : Continuous D1 := by
    dsimp only [D1]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₁).continuous).mul
      (dirSine1D_contDiff L b₁).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₁).continuous).mul
        (contDiff_dirCos1D L b₁).continuous)).mul (dirSine1D_contDiff L _).continuous)
  have hT2_c : Continuous T2 := df_cont_triple_sine L _ _ _
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT2_b : ∀ t, |T2 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T2]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₂ t) (df_abs_dirSine1D_le b₂ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hD1_b : ∀ t, |D1 t| ≤ (w1a + w1b) * Real.sqrt (2 / L) ^ 3 := fun t =>
    df_abs_deriv_triple_le hL (by dsimp only [w1a]; positivity)
      (by dsimp only [w1b]; positivity) a₁ b₁ _ t
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  have hM10_bd : |M₁₀| ≤ 2 * L ^ 2 * M_V * Real.exp (R * L) := by
    have heq : M₁₀ = ∫ x in boxSetND b3 L,
        f x * Real.exp (r * (x 0 + L / 2)) * (fun _ : ℝ => Real.sqrt (2 / L)) (x 1) *
          dirSine1D L q (x 2) := by
      dsimp only [M₁₀]; rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
    rw [heq]
    exact df_moment_abs_le hL hMV hR_nn hr_le_R hf.continuous hf_b continuous_const
      (dirSine1D_contDiff L q).continuous (fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
      (df_abs_dirSine1D_le q)
  set J1 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)
  have hstep1 : |I1 - J1| ≤
      (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hsub : I1 - J1 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) * (D1 (x 1) * T2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))) :=
        (hf.continuous.mul (hKv_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)) :=
        (hG_cd.continuous.mul
          (hD1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hT2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den) (c₂ := -(4 * L ^ 2 / den))
        hc1 hc2 (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) *
            (D1 (x 1) * T2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I1, J1]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_val s - Real.exp (r * s))
      (hKv_c.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (T := fun t₁ t₂ => D1 t₁ * T2 t₂) (M_T := (w1a + w1b) * (8 / L ^ 3))
      ((hD1_c.comp continuous_fst).mul (hT2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        calc |D1 t₁| * |T2 t₂|
            ≤ ((w1a + w1b) * Real.sqrt (2 / L) ^ 3) * Real.sqrt (2 / L) ^ 3 :=
              mul_le_mul (hD1_b t₁) (hT2_b t₂) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * ((w1a + w1b) * (8 / L ^ 3)) *
            ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V * ((w1a + w1b) / den) *
            (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V * 3 *
            ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw1_le (by positivity)) hKval_err
            (intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hstep2 : |J1 + ((w1a + w1b) / den) * M₁₀| ≤
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J1 + ((w1a + w1b) / den) * M₁₀ =
        den⁻¹ * (4 * L ^ 2 * (∫ x in boxSetND b3 L,
          (f x * Real.exp (r * (x 0 + L / 2))) * D1 (x 1) * T2 (x 2)) +
          (w1a + w1b) * Real.sqrt (2 / L) * (∫ x in boxSetND b3 L,
            (f x * Real.exp (r * (x 0 + L / 2))) * dirSine1D L q (x 2))) := by
      dsimp only [J1, M₁₀]; ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    have hibp :=
      df_zero1_deriv1_prod_err (q := q) hL (by positivity) (by positivity) hG_cd hG_b
      (hdG_b 1 (by decide)) (hdG_b 2 (by decide)) hN1 ha₁ hb₁ ha₂ hb₂
    calc den⁻¹ * _
        ≤ den⁻¹ * ((w1a + w1b) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul_of_nonneg_left hibp (inv_pos.mpr hden_pos).le
      _ = ((w1a + w1b) / den) * ((30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by ring
      _ ≤ 3 * ((30 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          refine mul_le_mul hw1_le ?_ (by positivity) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
      _ = _ := by ring
  have hstep3 : |((w1a + w1b) / den) * M₁₀ - M₁₀| ≤
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hrew : ((w1a + w1b) / den) * M₁₀ - M₁₀ = ((w1a + w1b) / den - 1) * M₁₀ := by ring
    rw [hrew, abs_mul]
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hP_13 : P ≤ P ^ 3 := by
      have : 1 ≤ P ^ 2 := by nlinarith
      nlinarith
    have h1 : 2 * (c + 1) ≤ 88 * Real.pi * P ^ 3 := by nlinarith
    calc |(w1a + w1b) / den - 1| * |M₁₀|
        ≤ ((c + 1) / Real.sqrt (N_idx : ℝ)) * (2 * L ^ 2 * M_V * Real.exp (R * L)) :=
          mul_le_mul hw1_rat hM10_bd (abs_nonneg _) (by positivity)
      _ = (2 * (c + 1)) * (L ^ 2 * M_V * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) := by ring
      _ ≤ (88 * Real.pi * P ^ 3) * (L ^ 2 * M_V * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hsplit : I1 + M₁₀ =
      (I1 - J1) + (J1 + ((w1a + w1b) / den) * M₁₀) - (((w1a + w1b) / den) * M₁₀ - M₁₀) := by ring
  rw [hsplit]
  have ht1 := abs_sub ((I1 - J1) + (J1 + ((w1a + w1b) / den) * M₁₀))
    (((w1a + w1b) / den) * M₁₀ - M₁₀)
  have ht2 := abs_add_le (I1 - J1) (J1 + ((w1a + w1b) / den) * M₁₀)
  have hsum_rhs : (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hnn : 0 ≤ (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by positivity
    have hrew : (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L) =
        (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
          Real.exp (R * L) +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) +
        88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) +
        (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by ring
    linarith
  linarith

/-- Symmetric `I2` isolation of `-√(2/L) ∫ V₂ e^{r(x₀+L/2)} s_p(x₁)` for zero-mode config 2. -/
private lemma df_conv_I2_zero2_err {L M_V M_dV r R P c : ℝ}
    {a₁ b₁ a₂ b₂ p N_idx : ℕ}
    (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hR_nn : 0 ≤ R) (hr_le_R : r ≤ R)
    (hc_nn : 0 ≤ c) (hP_ge1 : 1 ≤ P) (hc1_le_P : c + 1 ≤ P) (hN1 : 1 ≤ N_idx)
    (ha₁ : N_idx ≤ 2 * a₁ + 1) (hb₁ : N_idx ≤ 2 * b₁ + 1)
    (ha₂ : N_idx ≤ 2 * a₂ + 1) (hb₂ : N_idx ≤ 2 * b₂ + 1)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_b : ∀ x ∈ closedBox3 L, |f x| ≤ M_V)
    (hdf_b : ∀ i : Fin 3, i ≠ 0 → ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_dV)
    {K_val : ℝ → ℝ} (hKv_c : Continuous K_val)
    (hw2_le : (Real.pi * ((a₂ : ℝ) + 1) / L + Real.pi * ((b₂ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) ≤ 3)
    (hw2_rat : |(Real.pi * ((a₂ : ℝ) + 1) / L + Real.pi * ((b₂ : ℝ) + 1) / L) /
      (2 * (Real.pi / L) * (N_idx : ℝ)) - 1| ≤ (c + 1) / Real.sqrt (N_idx : ℝ))
    (hKval_err : ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)| ≤
      (72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ)) :
    let den := 2 * (Real.pi / L) * (N_idx : ℝ)
    let w2a := Real.pi * ((a₂ : ℝ) + 1) / L
    let w2b := Real.pi * ((b₂ : ℝ) + 1) / L
    let T1 : ℝ → ℝ := fun t =>
      dirSine1D L a₁ t * dirSine1D L b₁ t * dirSine1D L (a₁ + b₁ + p + 2) t
    let D2 : ℝ → ℝ := fun t =>
      (w2a * dirCos1D L a₂ t * dirSine1D L b₂ t + w2b * dirSine1D L a₂ t * dirCos1D L b₂ t) *
        dirSine1D L (a₂ + b₂ + 1) t
    let I2 := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
      f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))
    let M₂₀ := Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
      f x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1)
    |I2 + M₂₀| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
  intro den w2a w2b T1 D2 I2 M₂₀
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
      nlinarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ (N_idx : ℝ))]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN_pos.le)
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hT1_c : Continuous T1 := df_cont_triple_sine L _ _ _
  have hD2_c : Continuous D2 := by
    dsimp only [D2]
    exact ((((continuous_const.mul (contDiff_dirCos1D L a₂).continuous).mul
      (dirSine1D_contDiff L b₂).continuous).add
      ((continuous_const.mul (dirSine1D_contDiff L a₂).continuous).mul
        (contDiff_dirCos1D L b₂).continuous)).mul (dirSine1D_contDiff L _).continuous)
  have hsq2L3 : Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3 = 8 / L ^ 3 := by
    have hsq : Real.sqrt (2 / L) ^ 2 = 2 / L := Real.sq_sqrt (by positivity)
    calc Real.sqrt (2 / L) ^ 3 * Real.sqrt (2 / L) ^ 3
        = (Real.sqrt (2 / L) ^ 2) ^ 3 := by ring
      _ = (2 / L) ^ 3 := by rw [hsq]
      _ = 8 / L ^ 3 := by ring
  have hT1_b : ∀ t, |T1 t| ≤ Real.sqrt (2 / L) ^ 3 := fun t => by
    dsimp only [T1]; rw [abs_mul, abs_mul, pow_succ, pow_succ, pow_one]
    exact mul_le_mul (mul_le_mul (df_abs_dirSine1D_le a₁ t) (df_abs_dirSine1D_le b₁ t)
      (abs_nonneg _) (Real.sqrt_nonneg _)) (df_abs_dirSine1D_le _ t) (abs_nonneg _)
      (by positivity)
  have hD2_b : ∀ t, |D2 t| ≤ (w2a + w2b) * Real.sqrt (2 / L) ^ 3 := fun t =>
    df_abs_deriv_triple_le hL (by dsimp only [w2a]; positivity)
      (by dsimp only [w2b]; positivity) a₂ b₂ _ t
  have ⟨hG_cd, hG_b, hdG_b⟩ := df_weighted_exp_bounds hL hMV hMdV hR_nn hr_le_R hf hf_b hdf_b
  have hM20_bd : |M₂₀| ≤ 2 * L ^ 2 * M_V * Real.exp (R * L) := by
    have heq : M₂₀ = ∫ x in boxSetND b3 L,
        f x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1) *
          (fun _ : ℝ => Real.sqrt (2 / L)) (x 2) := by
      dsimp only [M₂₀]; rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
    rw [heq]
    exact df_moment_abs_le hL hMV hR_nn hr_le_R hf.continuous hf_b
      (dirSine1D_contDiff L p).continuous
      continuous_const (df_abs_dirSine1D_le p)
      (fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
  set J2 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)
  have hstep1 : |I2 - J2| ≤
      (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hsub : I2 - J2 = (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
        f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) * (T1 (x 1) * D2 (x 2)) := by
      have hc1 : Continuous (fun x : R3 => f x * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))) :=
        (hf.continuous.mul (hKv_c.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))).mul
          ((hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
            (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hc2 : Continuous (fun x : R3 =>
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)) :=
        (hG_cd.continuous.mul
          (hT1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          (hD2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hcomb := df_box_lincomb2 (L := L) (c₁ := 4 * L ^ 2 / den) (c₂ := -(4 * L ^ 2 / den))
        hc1 hc2 (F := fun x => (4 * L ^ 2 / den) *
          (f x * (K_val (x 0 + L / 2) - Real.exp (r * (x 0 + L / 2))) *
            (T1 (x 1) * D2 (x 2)))) fun _ => by ring
      rw [integral_const_mul] at hcomb
      dsimp only [I2, J2]; linarith
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbox := df_boxIntegral_abs_x0_kernel_le hL hMV (by positivity) hf.continuous hf_b
      (ker := fun s => K_val s - Real.exp (r * s))
      (hKv_c.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (T := fun t₁ t₂ => T1 t₁ * D2 t₂) (M_T := (w2a + w2b) * (8 / L ^ 3))
      ((hT1_c.comp continuous_fst).mul (hD2_c.comp continuous_snd))
      (fun t₁ t₂ => by
        rw [abs_mul, ← hsq2L3]
        calc |T1 t₁| * |D2 t₂|
            ≤ Real.sqrt (2 / L) ^ 3 * ((w2a + w2b) * Real.sqrt (2 / L) ^ 3) :=
              mul_le_mul (hT1_b t₁) (hD2_b t₂) (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    calc (4 * L ^ 2 / den) * _
        ≤ (4 * L ^ 2 / den) * (L ^ 2 * M_V * ((w2a + w2b) * (8 / L ^ 3)) *
            ∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) :=
          mul_le_mul_of_nonneg_left hbox (by positivity)
      _ = (32 * L) * M_V * ((w2a + w2b) / den) *
            (∫ s in (0 : ℝ)..L, |K_val s - Real.exp (r * s)|) := by
          field_simp [hL.ne', hden_pos.ne']; ring
      _ ≤ (32 * L) * M_V * 3 *
            ((72 * Real.pi * L * P ^ 3 + 3 * L / Real.pi) * Real.exp (R * L) /
              Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw2_le (by positivity)) hKval_err
            (intervalIntegral.integral_nonneg hL.le fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hstep2 : |J2 + ((w2a + w2b) / den) * M₂₀| ≤
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) /
        Real.sqrt (N_idx : ℝ) := by
    have hrew : J2 + ((w2a + w2b) / den) * M₂₀ =
        den⁻¹ * (4 * L ^ 2 * (∫ x in boxSetND b3 L,
          (f x * Real.exp (r * (x 0 + L / 2))) * T1 (x 1) * D2 (x 2)) +
          (w2a + w2b) * Real.sqrt (2 / L) * (∫ x in boxSetND b3 L,
            (f x * Real.exp (r * (x 0 + L / 2))) * dirSine1D L p (x 1))) := by
      dsimp only [J2, M₂₀]; ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    have hibp :=
      df_zero2_deriv2_prod_err (p := p) hL (by positivity) (by positivity) hG_cd hG_b
      (hdG_b 1 (by decide)) (hdG_b 2 (by decide)) hN1 ha₁ hb₁ ha₂ hb₂
    calc den⁻¹ * _
        ≤ den⁻¹ * ((w2a + w2b) * (30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * (M_V * Real.exp (R * L)) + L * (M_dV * Real.exp (R * L)))) :=
          mul_le_mul_of_nonneg_left hibp (inv_pos.mpr hden_pos).le
      _ = ((w2a + w2b) / den) * ((30 * L ^ 2 / (Real.pi * (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by ring
      _ ≤ 3 * ((30 * L ^ 2 / (Real.pi * Real.sqrt (N_idx : ℝ))) *
            (2 * M_V + L * M_dV) * Real.exp (R * L)) := by
          refine mul_le_mul hw2_le ?_ (by positivity) (by norm_num)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqN_le_N Real.pi_pos.le)
      _ = _ := by ring
  have hstep3 : |((w2a + w2b) / den) * M₂₀ - M₂₀| ≤
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) := by
    have hrew : ((w2a + w2b) / den) * M₂₀ - M₂₀ = ((w2a + w2b) / den - 1) * M₂₀ := by ring
    rw [hrew, abs_mul]
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hP_13 : P ≤ P ^ 3 := by
      have : 1 ≤ P ^ 2 := by nlinarith
      nlinarith
    have h1 : 2 * (c + 1) ≤ 88 * Real.pi * P ^ 3 := by nlinarith
    calc |(w2a + w2b) / den - 1| * |M₂₀|
        ≤ ((c + 1) / Real.sqrt (N_idx : ℝ)) * (2 * L ^ 2 * M_V * Real.exp (R * L)) :=
          mul_le_mul hw2_rat hM20_bd (abs_nonneg _) (by positivity)
      _ = (2 * (c + 1)) * (L ^ 2 * M_V * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) := by ring
      _ ≤ (88 * Real.pi * P ^ 3) * (L ^ 2 * M_V * Real.exp (R * L) / Real.sqrt (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hsplit : I2 + M₂₀ =
      (I2 - J2) + (J2 + ((w2a + w2b) / den) * M₂₀) - (((w2a + w2b) / den) * M₂₀ - M₂₀) := by ring
  rw [hsplit]
  have ht1 := abs_sub ((I2 - J2) + (J2 + ((w2a + w2b) / den) * M₂₀))
    (((w2a + w2b) / den) * M₂₀ - M₂₀)
  have ht2 := abs_add_le (I2 - J2) (J2 + ((w2a + w2b) / den) * M₂₀)
  have hsum_rhs : (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
        Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) +
      88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hnn : 0 ≤ (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by positivity
    have hrew : (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L) =
        (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V) *
          Real.exp (R * L) +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) * Real.exp (R * L) +
        88 * L ^ 2 * Real.pi * M_V * P ^ 3 * Real.exp (R * L) +
        (12 * L ^ 2 / Real.pi) * M_V * Real.exp (R * L) := by ring
    linarith
  linarith

/-- **Zero-Mode Config 1 Extraction (`d₁ = N + K + 1`, `d₂ = N + K + q + 2`):**
Directly isolates the `x 1`-averaged Laplace moment
`√(2 / L) ∫_{Q_L} V(x)₁ exp((1 + n) (x 0 + L / 2)) s_q(x 2)` with zero `V₀, V₂` interference. -/
lemma dfConv_zeroConfig1_eval_le
    {L M_V M_dV M_Q E_data : ℝ} (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q)
    {V : R3 → R3} {Q : R3 → ℝ}
    (hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => V x j))
    (hQ_c : Continuous Q)
    (hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |V x j| ≤ M_V)
    (hdV_b : ∀ j : Fin 3, ∀ i : Fin 3, i ≠ 0 →
      ∀ x ∈ closedBox3 L, |dirDerivR b3 i (fun y => V y j) x| ≤ M_dV)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q x| ≤ M_Q)
    {q n N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (hΔ_le : 4 * symDelta (slopeRateParam L 1 1 1 (q + 2) n) N_idx ≤ N_idx)
    (hq_le : 4 * (q + 5) ≤ N_idx)
    (hfreq_le : (72 * Real.pi / L) *
      (slopeRateParam L 1 1 1 (q + 2) n + (q : ℝ) + 7) ^ 3 ≤ Real.sqrt (N_idx : ℝ))
    (hI_N : let c := slopeRateParam L 1 1 1 (q + 2) n
      let K := symK c N_idx
      let g₁ := topFaceHarm L N_idx K
      let g₂ := topFaceHarm L K N_idx
      let h := botFaceHarm L (N_idx + K + 1) (N_idx + K + q + 2)
      let lam0 := faceHarmFreq L (N_idx + K + 1) (N_idx + K + q + 2)
      |8 * Real.exp (-lam0 * L) * ∫ x in boxSetND b3 L,
        (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ + Q x * g₁ x * g₂ x) * h x| ≤ E_data) :
    let r : ℝ := 1 + (n : ℝ)
    let M₁₀ : ℝ := Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
      V x 1 * Real.exp (r * (x 0 + L / 2)) * dirSine1D L q (x 2)
    let P : ℝ := 3 * L + 3 * (n : ℝ) + 4 * (q : ℝ) + 22
    |M₁₀| ≤
      (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) * E_data +
        ((28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) *
          Real.exp (((n : ℝ) + 2) * L)) / Real.sqrt (N_idx : ℝ) := by
  intro r M₁₀ P
  set c : ℝ := slopeRateParam L 1 1 1 (q + 2) n
  set K : ℕ := symK c N_idx
  set d₁ : ℕ := N_idx + K + 1
  set d₂ : ℕ := N_idx + K + q + 2
  set lam1 : ℝ := faceHarmFreq L N_idx K
  set lam2 : ℝ := faceHarmFreq L K N_idx
  set lam0 : ℝ := faceHarmFreq L d₁ d₂
  set R : ℝ := (n : ℝ) + 2
  set den : ℝ := 2 * (Real.pi / L) * (N_idx : ℝ)
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hc_nn : 0 ≤ c := slopeRateParam_nonneg L 1 1 1 (q + 2) n
  have hc_le : c ≤ 3 * (L + (n : ℝ) + ((1 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 2) :=
    slopeRateParam_le hL le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) n
  have hU_le_P : c + ((1 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 4 ≤ P := by
    dsimp only [P]; push_cast at hc_le ⊢; linarith
  have hP_ge1 : 1 ≤ P := by
    dsimp only [P]
    have : (0 : ℝ) ≤ 3 * (n : ℝ) + 4 * (q : ℝ) := by positivity
    linarith
  have hc1_le_P : c + 1 ≤ P := by
    have : (0 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hrate_eq : slopeLaplaceRate L 1 1 c 1 (q + 2) = r :=
    slopeLaplaceRate_slopeRateParam hL le_rfl le_rfl le_rfl (by omega) n
  have ⟨hfreq_err, _, h10, h20, hlam1_ge, hlam2_ge, hlam0_ge⟩ :=
    abs_slope_freq_diff_sub_rate_le hL hc_nn le_rfl (by omega) le_rfl (by omega) le_rfl (by omega)
      hN1 hΔ_le (by omega : 4 * (1 + (q + 2) + 2) ≤ N_idx)
  simp only [one_mul, add_assoc] at hfreq_err h10 h20 hlam1_ge hlam2_ge hlam0_ge
  rw [hrate_eq] at hfreq_err
  have hfreq_err0 : |lam1 + lam2 - lam0 - r| ≤
      (72 * Real.pi / L) * (c + ((1 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 4) ^ 3 /
        Real.sqrt (N_idx : ℝ) := by
    simpa only [lam1, lam2, lam0, d₁, d₂, K, add_assoc] using hfreq_err
  have hfreq_err' : |lam1 + lam2 - lam0 - r| ≤
      (72 * Real.pi / L) * P ^ 3 / Real.sqrt (N_idx : ℝ) := by
    refine hfreq_err0.trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsqN_pos.le
    exact pow_le_pow_left₀ (by positivity) hU_le_P 3
  have hfreq_le1 : |lam1 + lam2 - lam0 - r| ≤ 1 := by
    refine hfreq_err0.trans ((div_le_one hsqN_pos).mpr ?_)
    convert hfreq_le using 2; push_cast; ring
  have hd_le_R : lam1 + lam2 - lam0 ≤ R := by
    have := (abs_le.mp hfreq_le1).2; dsimp only [r, R] at this ⊢; linarith
  have hr_le_R : r ≤ R := by dsimp only [r, R]; linarith
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hK_ge : 3 * N_idx ≤ 4 * K := by dsimp only [K, symK]; omega
  have hN_ge : N_idx ≤ 2 * N_idx + 1 := by omega
  have hK2_ge : N_idx ≤ 2 * K + 1 := by omega
  have ⟨hlam_sum_le, hw1_le, hw2_le, hw1_rat, _⟩ :=
    df_conv_freq_ratio_bounds hL hc_nn (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hN1 hΔ_le
  simp only [one_mul, Nat.cast_one] at hlam_sum_le hw1_le hw2_le hw1_rat
  have ⟨hKval_err, hKder_err, hKv_L1⟩ :=
    df_conv_kernel_bounds hL (faceHarmFreq_pos hL N_idx K) (faceHarmFreq_pos hL K N_idx)
      (faceHarmFreq_pos hL d₁ d₂)
      (by simpa only [lam1, lam0, d₁, d₂, K, add_assoc] using h10)
      (by simpa only [lam2, lam0, d₁, d₂, K, add_assoc] using h20)
      hR_nn hr_le_R hd_le_R hN1
      (by simpa only [lam1, K] using hlam1_ge)
      (by simpa only [lam2, K] using hlam2_ge)
      (by simpa only [lam0, d₁, d₂, K, add_assoc] using hlam0_ge)
      (by simpa only [lam1, lam2, K] using hlam_sum_le) hfreq_err'
  set K_val : ℝ → ℝ := fun s =>
    8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
      Real.sinh (lam0 * (L - s))
  set K_der : ℝ → ℝ := fun s =>
    8 * Real.exp (-lam0 * L) *
      (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
        lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
      Real.sinh (lam0 * (L - s))
  set T1 : ℝ → ℝ := fun t => dirSine1D L N_idx t * dirSine1D L K t * dirSine1D L d₁ t
  set T2 : ℝ → ℝ := fun t => dirSine1D L K t * dirSine1D L N_idx t * dirSine1D L d₂ t
  set w1a : ℝ := Real.pi * ((N_idx : ℝ) + 1) / L
  set w1b : ℝ := Real.pi * ((K : ℝ) + 1) / L
  set w2a : ℝ := Real.pi * ((K : ℝ) + 1) / L
  set w2b : ℝ := Real.pi * ((N_idx : ℝ) + 1) / L
  set D1 : ℝ → ℝ := fun t =>
    (w1a * dirCos1D L N_idx t * dirSine1D L K t + w1b * dirSine1D L N_idx t * dirCos1D L K t) *
      dirSine1D L d₁ t
  set D2 : ℝ → ℝ := fun t =>
    (w2a * dirCos1D L K t * dirSine1D L N_idx t + w2b * dirSine1D L K t * dirCos1D L N_idx t) *
      dirSine1D L d₂ t
  set I0 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 0 * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  set I1 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 1 * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))
  set I2 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 2 * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))
  set IQ : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    Q x * K_val (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  have hsum_I :=
    df_conv_sum_I_eq hL N_idx K K N_idx d₁ d₂ N_idx (fun j => (hV_cd j).continuous) hQ_c
  have hsum_bd : |I0 + I1 + I2 + IQ| ≤ (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) * E_data := by
    rw [hsum_I, abs_mul, abs_of_pos (by positivity)]
    rw [show 4 * L ^ 2 / (2 * (Real.pi / L) * (N_idx : ℝ)) =
        2 * L ^ 3 / (Real.pi * (N_idx : ℝ)) by
      field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left hI_N (by positivity)
  have hd2_eq : d₂ = K + N_idx + q + 2 := by dsimp only [d₂]; ring
  have hI0_bd : |I0| ≤
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
        (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) :=
    df_conv_I0_zero1_err hL hMV hMdV hR_nn hr_le_R hN1 hN_ge hK2_ge (hV_cd 0) (hV_b 0) (hdV_b 0)
      (by dsimp only [K_der]; fun_prop) (by simpa only [lam1, lam2, K] using hlam_sum_le)
      (add_nonneg (faceHarmFreq_pos hL N_idx K).le (faceHarmFreq_pos hL K N_idx).le) hKder_err
  have hI1_err : |I1 + M₁₀| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h := df_conv_I1_zero1_err (q := q) hL hMV hMdV hR_nn hr_le_R hc_nn hP_ge1 hc1_le_P hN1
      hN_ge hK2_ge hK2_ge hN_ge (hV_cd 1) (hV_b 1) (hdV_b 1)
      (by dsimp only [K_val]; fun_prop) hw1_le hw1_rat hKval_err
    simpa only [I1, M₁₀, D1, T2, d₁, hd2_eq] using h
  have hI2_bd : |I2| ≤
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
        (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) :=
    df_conv_I2_zero1_err hL hMV hMdV hR_nn hr_le_R hN1 hN_ge hK2_ge (hV_cd 2) (hV_b 2) (hdV_b 2)
      (by dsimp only [K_val]; fun_prop) hw2_le hKval_err
  have hIQ_bd : |IQ| ≤ (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) /
      Real.sqrt (N_idx : ℝ) :=
    df_conv_IQ_bound hL hMQ hN1 hQ_c hQ_b (by dsimp only [K_val]; fun_prop) hKv_L1
  have hdecomp : M₁₀ = (I1 + M₁₀) - (I0 + I1 + I2 + IQ) + I0 + I2 + IQ := by ring
  rw [hdecomp]
  have ht1 := abs_add_le ((I1 + M₁₀) - (I0 + I1 + I2 + IQ) + I0 + I2) IQ
  have ht2 := abs_add_le ((I1 + M₁₀) - (I0 + I1 + I2 + IQ) + I0) I2
  have ht3 := abs_add_le ((I1 + M₁₀) - (I0 + I1 + I2 + IQ)) I0
  have ht4 := abs_sub (I1 + M₁₀) (I0 + I1 + I2 + IQ)
  have hcombine :
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
          (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
          (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      ((28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hcoeff : 1196 * M_V + 306 * (2 * M_V + L * M_dV) ≤ 1000 * (2 * M_V + L * M_dV) := by
      have : 0 ≤ L * M_dV := by positivity
      linarith
    have hmul : (L ^ 2 / Real.pi) * (1196 * M_V + 306 * (2 * M_V + L * M_dV)) ≤
        (L ^ 2 / Real.pi) * (1000 * (2 * M_V + L * M_dV)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    have hP3 : 0 ≤ 264 * L ^ 2 * Real.pi * M_V * P ^ 3 := by positivity
    have hmul' : ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
          (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
          (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) ≤
        (28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) := by
      have hrew1 : (608 * L ^ 2 / Real.pi) * M_V + (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (300 * L ^ 2 / Real.pi) * M_V + (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (288 * L ^ 2 / Real.pi) * M_V + (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) =
          (L ^ 2 / Real.pi) * (1196 * M_V + 306 * (2 * M_V + L * M_dV)) := by ring
      have hrew2 : (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) =
          (L ^ 2 / Real.pi) * (1000 * (2 * M_V + L * M_dV)) := by ring
      linarith
    have hexp := mul_le_mul_of_nonneg_right hmul' (Real.exp_pos (R * L)).le
    linarith
  linarith

/-- **Symmetric Zero-Mode Config 2 Extraction (`d₁ = N + K + p + 2`, `d₂ = N + K + 1`):**
Directly isolates the `x 2`-averaged Laplace moment
`√(2 / L) ∫_{Q_L} V(x)₂ exp((1 + n) (x 0 + L / 2)) s_p(x 1)` with zero `V₀, V₁` interference. -/
lemma dfConv_zeroConfig2_eval_le
    {L M_V M_dV M_Q E_data : ℝ} (hL : 0 < L) (hMV : 0 ≤ M_V) (hMdV : 0 ≤ M_dV) (hMQ : 0 ≤ M_Q)
    {V : R3 → R3} {Q : R3 → ℝ}
    (hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => V x j))
    (hQ_c : Continuous Q)
    (hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |V x j| ≤ M_V)
    (hdV_b : ∀ j : Fin 3, ∀ i : Fin 3, i ≠ 0 →
      ∀ x ∈ closedBox3 L, |dirDerivR b3 i (fun y => V y j) x| ≤ M_dV)
    (hQ_b : ∀ x ∈ closedBox3 L, |Q x| ≤ M_Q)
    {p n N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (hΔ_le : 4 * symDelta (slopeRateParam L 1 1 (p + 2) 1 n) N_idx ≤ N_idx)
    (hp_le : 4 * (p + 5) ≤ N_idx)
    (hfreq_le : (72 * Real.pi / L) *
      (slopeRateParam L 1 1 (p + 2) 1 n + (p : ℝ) + 7) ^ 3 ≤ Real.sqrt (N_idx : ℝ))
    (hI_N : let c := slopeRateParam L 1 1 (p + 2) 1 n
      let K := symK c N_idx
      let g₁ := topFaceHarm L N_idx K
      let g₂ := topFaceHarm L K N_idx
      let h := botFaceHarm L (N_idx + K + p + 2) (N_idx + K + 1)
      let lam0 := faceHarmFreq L (N_idx + K + p + 2) (N_idx + K + 1)
      |8 * Real.exp (-lam0 * L) * ∫ x in boxSetND b3 L,
        (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ + Q x * g₁ x * g₂ x) * h x| ≤ E_data) :
    let r : ℝ := 1 + (n : ℝ)
    let M₂₀ : ℝ := Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
      V x 2 * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1)
    let P : ℝ := 3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 22
    |M₂₀| ≤
      (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) * E_data +
        ((28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) *
          Real.exp (((n : ℝ) + 2) * L)) / Real.sqrt (N_idx : ℝ) := by
  intro r M₂₀ P
  set c : ℝ := slopeRateParam L 1 1 (p + 2) 1 n
  set K : ℕ := symK c N_idx
  set d₁ : ℕ := N_idx + K + p + 2
  set d₂ : ℕ := N_idx + K + 1
  set lam1 : ℝ := faceHarmFreq L N_idx K
  set lam2 : ℝ := faceHarmFreq L K N_idx
  set lam0 : ℝ := faceHarmFreq L d₁ d₂
  set R : ℝ := (n : ℝ) + 2
  set den : ℝ := 2 * (Real.pi / L) * (N_idx : ℝ)
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hc_nn : 0 ≤ c := slopeRateParam_nonneg L 1 1 (p + 2) 1 n
  have hc_le : c ≤ 3 * (L + (n : ℝ) + ((p + 2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 2) :=
    slopeRateParam_le hL le_rfl (by omega) le_rfl (by omega) (by omega) le_rfl n
  have hU_le_P : c + ((p + 2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 4 ≤ P := by
    dsimp only [P]; push_cast at hc_le ⊢; linarith
  have hP_ge1 : 1 ≤ P := by
    dsimp only [P]
    have : (0 : ℝ) ≤ 3 * (n : ℝ) + 4 * (p : ℝ) := by positivity
    linarith
  have hc1_le_P : c + 1 ≤ P := by
    have : (0 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hrate_eq : slopeLaplaceRate L 1 1 c (p + 2) 1 = r :=
    slopeLaplaceRate_slopeRateParam hL le_rfl le_rfl (by omega) le_rfl n
  have ⟨hfreq_err, _, h10, h20, hlam1_ge, hlam2_ge, hlam0_ge⟩ :=
    abs_slope_freq_diff_sub_rate_le hL hc_nn le_rfl (by omega) le_rfl (by omega) (by omega) le_rfl
      hN1 hΔ_le (by omega : 4 * ((p + 2) + 1 + 2) ≤ N_idx)
  simp only [one_mul, add_assoc] at hfreq_err h10 h20 hlam1_ge hlam2_ge hlam0_ge
  rw [hrate_eq] at hfreq_err
  have hfreq_err0 : |lam1 + lam2 - lam0 - r| ≤
      (72 * Real.pi / L) * (c + ((p + 2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 4) ^ 3 /
        Real.sqrt (N_idx : ℝ) := by
    simpa only [lam1, lam2, lam0, d₁, d₂, K, add_assoc] using hfreq_err
  have hfreq_err' : |lam1 + lam2 - lam0 - r| ≤
      (72 * Real.pi / L) * P ^ 3 / Real.sqrt (N_idx : ℝ) := by
    refine hfreq_err0.trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsqN_pos.le
    exact pow_le_pow_left₀ (by positivity) hU_le_P 3
  have hfreq_le1 : |lam1 + lam2 - lam0 - r| ≤ 1 := by
    refine hfreq_err0.trans ((div_le_one hsqN_pos).mpr ?_)
    convert hfreq_le using 2; push_cast; ring
  have hd_le_R : lam1 + lam2 - lam0 ≤ R := by
    have := (abs_le.mp hfreq_le1).2; dsimp only [r, R] at this ⊢; linarith
  have hr_le_R : r ≤ R := by dsimp only [r, R]; linarith
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hK_ge : 3 * N_idx ≤ 4 * K := by dsimp only [K, symK]; omega
  have hN_ge : N_idx ≤ 2 * N_idx + 1 := by omega
  have hK2_ge : N_idx ≤ 2 * K + 1 := by omega
  have ⟨hlam_sum_le, hw1_le, hw2_le, _, hw2_rat⟩ :=
    df_conv_freq_ratio_bounds hL hc_nn (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) hN1 hΔ_le
  simp only [one_mul, Nat.cast_one] at hlam_sum_le hw1_le hw2_le hw2_rat
  have ⟨hKval_err, hKder_err, hKv_L1⟩ :=
    df_conv_kernel_bounds hL (faceHarmFreq_pos hL N_idx K) (faceHarmFreq_pos hL K N_idx)
      (faceHarmFreq_pos hL d₁ d₂)
      (by simpa only [lam1, lam0, d₁, d₂, K, add_assoc] using h10)
      (by simpa only [lam2, lam0, d₁, d₂, K, add_assoc] using h20)
      hR_nn hr_le_R hd_le_R hN1
      (by simpa only [lam1, K] using hlam1_ge)
      (by simpa only [lam2, K] using hlam2_ge)
      (by simpa only [lam0, d₁, d₂, K, add_assoc] using hlam0_ge)
      (by simpa only [lam1, lam2, K] using hlam_sum_le) hfreq_err'
  set K_val : ℝ → ℝ := fun s =>
    8 * Real.exp (-lam0 * L) * Real.sinh (lam1 * s) * Real.sinh (lam2 * s) *
      Real.sinh (lam0 * (L - s))
  set K_der : ℝ → ℝ := fun s =>
    8 * Real.exp (-lam0 * L) *
      (lam1 * Real.cosh (lam1 * s) * Real.sinh (lam2 * s) +
        lam2 * Real.sinh (lam1 * s) * Real.cosh (lam2 * s)) *
      Real.sinh (lam0 * (L - s))
  set T1 : ℝ → ℝ := fun t => dirSine1D L N_idx t * dirSine1D L K t * dirSine1D L d₁ t
  set T2 : ℝ → ℝ := fun t => dirSine1D L K t * dirSine1D L N_idx t * dirSine1D L d₂ t
  set w1a : ℝ := Real.pi * ((N_idx : ℝ) + 1) / L
  set w1b : ℝ := Real.pi * ((K : ℝ) + 1) / L
  set w2a : ℝ := Real.pi * ((K : ℝ) + 1) / L
  set w2b : ℝ := Real.pi * ((N_idx : ℝ) + 1) / L
  set D1 : ℝ → ℝ := fun t =>
    (w1a * dirCos1D L N_idx t * dirSine1D L K t + w1b * dirSine1D L N_idx t * dirCos1D L K t) *
      dirSine1D L d₁ t
  set D2 : ℝ → ℝ := fun t =>
    (w2a * dirCos1D L K t * dirSine1D L N_idx t + w2b * dirSine1D L K t * dirCos1D L N_idx t) *
      dirSine1D L d₂ t
  set I0 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 0 * K_der (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  set I1 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 1 * K_val (x 0 + L / 2) * (D1 (x 1) * T2 (x 2))
  set I2 : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    V x 2 * K_val (x 0 + L / 2) * (T1 (x 1) * D2 (x 2))
  set IQ : ℝ := (4 * L ^ 2 / den) * ∫ x in boxSetND b3 L,
    Q x * K_val (x 0 + L / 2) * (T1 (x 1) * T2 (x 2))
  have hsum_I :=
    df_conv_sum_I_eq hL N_idx K K N_idx d₁ d₂ N_idx (fun j => (hV_cd j).continuous) hQ_c
  have hsum_bd : |I0 + I1 + I2 + IQ| ≤ (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) * E_data := by
    rw [hsum_I, abs_mul, abs_of_pos (by positivity)]
    rw [show 4 * L ^ 2 / (2 * (Real.pi / L) * (N_idx : ℝ)) =
        2 * L ^ 3 / (Real.pi * (N_idx : ℝ)) by
      field_simp [hL.ne', Real.pi_pos.ne', hN_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left hI_N (by positivity)
  have hd2_eq : d₂ = K + N_idx + 1 := by dsimp only [d₂]; ring
  have hI0_bd : |I0| ≤
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
        (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h := df_conv_I0_zero2_err (a₁ := N_idx) (b₁ := K) (d₁ := d₁) hL hMV hMdV hR_nn
      hr_le_R hN1 hK2_ge hN_ge
      (hV_cd 0) (hV_b 0) (hdV_b 0) (by dsimp only [K_der]; fun_prop)
      (by simpa only [lam1, lam2, K] using hlam_sum_le)
      (add_nonneg (faceHarmFreq_pos hL N_idx K).le (faceHarmFreq_pos hL K N_idx).le) hKder_err
    simpa only [I0, T1, T2, hd2_eq] using h
  have hI1_bd : |I1| ≤
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
        (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h := df_conv_I1_zero2_err (d₁ := d₁) hL hMV hMdV hR_nn hr_le_R hN1 hK2_ge hN_ge
      (hV_cd 1) (hV_b 1) (hdV_b 1) (by dsimp only [K_val]; fun_prop) hw1_le hKval_err
    simpa only [I1, D1, T2, hd2_eq] using h
  have hI2_err : |I2 + M₂₀| ≤
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
        (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    have h := df_conv_I2_zero2_err (p := p) hL hMV hMdV hR_nn hr_le_R hc_nn hP_ge1 hc1_le_P hN1
      hN_ge hK2_ge hK2_ge hN_ge (hV_cd 2) (hV_b 2) (hdV_b 2)
      (by dsimp only [K_val]; fun_prop) hw2_le hw2_rat hKval_err
    simpa only [I2, M₂₀, T1, D2, d₁, hd2_eq] using h
  have hIQ_bd : |IQ| ≤ (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) /
      Real.sqrt (N_idx : ℝ) :=
    df_conv_IQ_bound hL hMQ hN1 hQ_c hQ_b (by dsimp only [K_val]; fun_prop) hKv_L1
  have hdecomp : M₂₀ = (I2 + M₂₀) - (I0 + I1 + I2 + IQ) + I0 + I1 + IQ := by ring
  rw [hdecomp]
  have ht1 := abs_add_le ((I2 + M₂₀) - (I0 + I1 + I2 + IQ) + I0 + I1) IQ
  have ht2 := abs_add_le ((I2 + M₂₀) - (I0 + I1 + I2 + IQ) + I0) I1
  have ht3 := abs_add_le ((I2 + M₂₀) - (I0 + I1 + I2 + IQ)) I0
  have ht4 := abs_sub (I2 + M₂₀) (I0 + I1 + I2 + IQ)
  have hcombine :
      ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
          (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      ((6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
          (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      ((7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) * Real.exp (R * L)) /
          Real.sqrt (N_idx : ℝ) +
      (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q * Real.exp (R * L) / Real.sqrt (N_idx : ℝ) ≤
      ((28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) * Real.exp (R * L)) /
        Real.sqrt (N_idx : ℝ) := by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hsqN_pos.le
    have hcoeff : 1196 * M_V + 306 * (2 * M_V + L * M_dV) ≤ 1000 * (2 * M_V + L * M_dV) := by
      have : 0 ≤ L * M_dV := by positivity
      linarith
    have hmul : (L ^ 2 / Real.pi) * (1196 * M_V + 306 * (2 * M_V + L * M_dV)) ≤
        (L ^ 2 / Real.pi) * (1000 * (2 * M_V + L * M_dV)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    have hP3 : 0 ≤ 264 * L ^ 2 * Real.pi * M_V * P ^ 3 := by positivity
    have hmul' : ((13824 * L ^ 2 * Real.pi * M_V * P ^ 3 + (608 * L ^ 2 / Real.pi) * M_V +
          (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (6912 * L ^ 2 * Real.pi * M_V * P ^ 3 + (288 * L ^ 2 / Real.pi) * M_V +
          (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (7000 * L ^ 2 * Real.pi * M_V * P ^ 3 + (300 * L ^ 2 / Real.pi) * M_V +
          (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV)) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) ≤
        (28000 * L ^ 2 * Real.pi * M_V * P ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * M_Q) := by
      have hrew1 : (608 * L ^ 2 / Real.pi) * M_V + (144 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (288 * L ^ 2 / Real.pi) * M_V + (72 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) +
          (300 * L ^ 2 / Real.pi) * M_V + (90 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) =
          (L ^ 2 / Real.pi) * (1196 * M_V + 306 * (2 * M_V + L * M_dV)) := by ring
      have hrew2 : (1000 * L ^ 2 / Real.pi) * (2 * M_V + L * M_dV) =
          (L ^ 2 / Real.pi) * (1000 * (2 * M_V + L * M_dV)) := by ring
      linarith
    have hexp := mul_le_mul_of_nonneg_right hmul' (Real.exp_pos (R * L)).le
    linarith
  linarith

/-! ### Section 4A: Reusable Real-Laplace + Parseval Poly-Log Stability Engine -/

/-- **Generic Quantitative Real-Laplace + Parseval Stability Engine:**
Works uniformly for BOTH Stage 1 double-log (`X = log log(1/δ)`, `γ = 1/2`) AND Stage 2
triple-log (`X = log log log(1/δ)`, `γ = 1/60`)!
Given any continuous `W` on `closedBox3 L` with `|W| ≤ M_W` whose Laplace moments satisfy
`|∫_{Q_L} W(x) exp((1 + n) (x 0 + L / 2)) s_p(x 1) s_q(x 2)| ≤
  C_mom * X^4 * exp(-γ X) * exp((n + 2) L)`
for all `p, q < ⌊X^{1/5}⌋` and all `n ≤ ⌊(γ / 2) X / log ρ_L⌋` whenever `X₀ ≤ X`, proves
`|∫_{Q_L} W φ| ≤ C_out * X^{-1/5} * ‖embH1 φ‖` for ALL `1 < X` and all `C¹` `φ` vanishing on
`∂Q_L`. -/
lemma df_polyLog_Hminus1_of_expDecay_moments
    {L M_W C_mom γ X₀ X : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hCmom : 0 ≤ C_mom)
    (hγ : 0 < γ) (hX1 : 1 < X) (hX₀_ge : max 32 ((4 / γ) *
      Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1))) ≤ X₀)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hmom_large : X₀ ≤ X →
      let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
      let M := Nat.floor (X ^ (1 / 5 : ℝ))
      let K := Nat.floor ((γ / 2) * X / Real.log ρ_L)
      ∀ p q n : ℕ, p < M → q < M → n ≤ K →
        |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirSine1D L q (x 2)| ≤
          C_mom * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
    let C_small := M_W * Real.sqrt (L ^ 3) * X₀ ^ (1 / 5 : ℝ)
    let C_B1 := (4 / γ) * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
      ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
    let C_B2 := 120 * (2 / γ) ^ 5 * C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)
    let C_large := C_B1 + C_B2 + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3)
    |∫ x in boxSetND b3 L, W x * φ x| ≤ max C_small C_large * X ^ (-(1 / 5 : ℝ)) *
      ‖embH1 L hL φ hφ‖ := by
  intro ρ_L C_small C_B1 C_B2 C_large
  have hX_pos : 0 < X := by linarith
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hρ_gt3 : 3 < ρ_L := by
    dsimp only [ρ_L]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hρ_pos : 0 < ρ_L := by linarith
  have hlog_rho : 1 < Real.log ρ_L := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.lt_log_iff_exp_lt hρ_pos]; linarith
  have hX₀_pos : 0 < X₀ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 32) ((le_max_left _ _).trans hX₀_ge)
  by_cases hX_lt : X < X₀
  · have hL2 : |∫ x in boxSetND b3 L, W x * φ x| ≤
        M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
      have hcs : |∫ x in boxSetND b3 L, W x * φ x| ≤
          Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) *
            Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) := by
        have hW_mem := memLp_two_μBox3_of_continuous L hW
        have hφ_mem := memLp_two_μBox3_of_continuous L hφ.continuous
        have h1 := abs_real_inner_le_norm (hW_mem.toLp W) (hφ_mem.toLp φ)
        have hinner_eq : ⟪hW_mem.toLp W, hφ_mem.toLp φ⟫_ℝ =
            ∫ x in boxSetND b3 L, W x * φ x := by
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hW_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial]; ring
        have hnormW : ‖hW_mem.toLp W‖ = Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            MeasureTheory.L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hW_mem.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, sq]
        have hnormφ : ‖hφ_mem.toLp φ‖ = Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            MeasureTheory.L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, sq]
        rwa [hinner_eq, hnormW, hnormφ] at h1
      have hW_L2 : Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) ≤ M_W * Real.sqrt (L ^ 3) := by
        have hmono : ∫ x in boxSetND b3 L, W x ^ 2 ≤ (M_W * Real.sqrt (L ^ 3)) ^ 2 := by
          refine (setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2))
            (integrableOn_boxSetND_of_continuousR b3 L (continuous_const (y := M_W ^ 2)))
            (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
          · change W x ^ 2 ≤ M_W ^ 2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_b x (boxSetND_subset_closedBox3 L hx)) 2
          · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
              ENNReal.toReal_ofReal (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
            ring
        exact (Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq (by positivity))
      have hφ_L2 : Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) ≤ ‖embH1 L hL φ hφ‖ := by
        have hφ_mem := memLp_two_μBox3_of_continuous L hφ.continuous
        have hval_eq : h1ValLp L (embH1 L hL φ hφ) = hφ_mem.toLp φ := by
          rw [Lp.ext_iff]
          filter_upwards [h1ValLp_embH1_coeFn L hL φ hφ, hφ_mem.coeFn_toLp] with x h1 h2
          rw [h1, h2]
        have hnormφ : ‖h1ValLp L (embH1 L hL φ hφ)‖ =
            Real.sqrt (∫ x in boxSetND b3 L, φ x ^ 2) := by
          rw [hval_eq, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
            MeasureTheory.L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, sq]
        rw [← hnormφ]
        have hsq := h1_norm_sq_eq L (embH1 L hL φ hφ)
        simp only [h1ValNormSq, h1GradNormSq] at hsq
        nlinarith [norm_nonneg (h1ValLp L (embH1 L hL φ hφ)),
          norm_nonneg (embH1 L hL φ hφ), sq_nonneg ‖h1GradLp L (embH1 L hL φ hφ)‖]
      exact hcs.trans (mul_le_mul hW_L2 hφ_L2 (Real.sqrt_nonneg _) (by positivity))
    have hpow_ge : (1 : ℝ) ≤ X₀ ^ (1 / 5 : ℝ) * X ^ (-(1 / 5 : ℝ)) := by
      rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hX_pos _)]
      exact Real.rpow_le_rpow hX_pos.le hX_lt.le (by norm_num)
    calc |∫ x in boxSetND b3 L, W x * φ x|
        ≤ M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := hL2
      _ ≤ (M_W * Real.sqrt (L ^ 3) * (X₀ ^ (1 / 5 : ℝ) * X ^ (-(1 / 5 : ℝ)))) *
            ‖embH1 L hL φ hφ‖ := by
          have := mul_le_mul_of_nonneg_left hpow_ge (by positivity : 0 ≤ M_W * Real.sqrt (L ^ 3))
          rw [mul_one] at this
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = C_small * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := by dsimp only [C_small]; ring
      _ ≤ max C_small C_large * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _))
            (norm_nonneg _)
  · push Not at hX_lt
    have hX_ge32 : 32 ≤ X := ((le_max_left _ _).trans hX₀_ge).trans hX_lt
    have hX_ge_rho : (4 / γ) * Real.log ρ_L ≤ X :=
      ((le_max_right _ _).trans hX₀_ge).trans hX_lt
    set M : ℕ := Nat.floor (X ^ (1 / 5 : ℝ))
    set K : ℕ := Nat.floor ((γ / 2) * X / Real.log ρ_L)
    have hX15_ge2 : (2 : ℝ) ≤ X ^ (1 / 5 : ℝ) := by
      have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
      have h1 : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← h32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by norm_num) hX_ge32 (by norm_num)
    have hM_le : (M : ℝ) ≤ X ^ (1 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hM_ge_half : X ^ (1 / 5 : ℝ) / 2 ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one (X ^ (1 / 5 : ℝ))
      dsimp only [M]; linarith
    have hM_ge1 : 1 ≤ M := by
      rw [Nat.le_floor_iff (Real.rpow_nonneg hX_pos.le _)]; linarith
    have hK_le : (K : ℝ) ≤ (γ / 2) * X / Real.log ρ_L := Nat.floor_le (by positivity)
    have hK_ge2 : 2 ≤ K := by
      rw [Nat.le_floor_iff (by positivity)]
      norm_num
      rw [le_div_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hX_ge_rho (by positivity : 0 ≤ γ / 2)
      have hsimp : γ / 2 * ((4 / γ) * Real.log ρ_L) = 2 * Real.log ρ_L := by
        field_simp [hγ.ne']; ring
      linarith
    have hK_ge_half : (γ / 4) * X / Real.log ρ_L ≤ (K : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((γ / 2) * X / Real.log ρ_L)
      have h2 : (2 : ℝ) ≤ (γ / 2) * X / Real.log ρ_L := by
        rw [le_div_iff₀ (by linarith)]
        have hmul := mul_le_mul_of_nonneg_left hX_ge_rho (by positivity : 0 ≤ γ / 2)
        have hsimp : γ / 2 * ((4 / γ) * Real.log ρ_L) = 2 * Real.log ρ_L := by
          field_simp [hγ.ne']; ring
        linarith
      have hhalf : (γ / 4) * X / Real.log ρ_L = ((γ / 2) * X / Real.log ρ_L) / 2 := by ring
      dsimp only [K]; linarith
    have hlow : ∀ m : Fin 3 → ℕ, (∀ j : Fin 3, m j < M) →
        |dirSineCoeff L W m| ≤ (C_B1 + C_B2) * X ^ (-(3 / 5 : ℝ)) := fun m hm => by
      have hm_eq : m = ![m 0, m 1, m 2] := by ext j; fin_cases j <;> rfl
      rw [hm_eq]
      have hmom_m := hmom_large hX_lt (m 1) (m 2)
      have hcoef := abs_dirSineCoeff_le_of_laplace_moments hL hMW
        (by positivity : 0 ≤ C_mom * X ^ 4 * Real.exp (-γ * X)) hW hW_b (m 0) (m 1) (m 2) K hK_ge2
        (fun n hn => hmom_m n (hm 1) (hm 2) hn)
      have hm0_le : ((m 0 : ℝ) + 1) ≤ X ^ (1 / 5 : ℝ) := by
        have : m 0 + 1 ≤ M := hm 0
        exact (by exact_mod_cast this : ((m 0 : ℝ) + 1) ≤ (M : ℝ)).trans hM_le
      have hm0_sq : ((m 0 : ℝ) + 1) ^ 2 ≤ X ^ (2 / 5 : ℝ) := by
        calc ((m 0 : ℝ) + 1) ^ 2 ≤ (X ^ (1 / 5 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hm0_le 2
          _ = X ^ (2 / 5 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have hpoly_m0 : (Real.pi * ((m 0 : ℝ) + 1) / L) ^ 2 +
          3 * (Real.pi * ((m 0 : ℝ) + 1) / L) + 2 ≤
          ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * X ^ (2 / 5 : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m 0 : ℝ) + 1 := by
          linarith [(Nat.cast_nonneg (m 0) : (0 : ℝ) ≤ (m 0 : ℝ))]
        have h12 : (m 0 : ℝ) + 1 ≤ ((m 0 : ℝ) + 1) ^ 2 := by nlinarith
        have h1sq : 1 ≤ ((m 0 : ℝ) + 1) ^ 2 := by nlinarith
        have hA : (Real.pi * ((m 0 : ℝ) + 1) / L) ^ 2 =
            (Real.pi / L) ^ 2 * ((m 0 : ℝ) + 1) ^ 2 := by ring
        have hB : 3 * (Real.pi * ((m 0 : ℝ) + 1) / L) ≤
            3 * (Real.pi / L) * ((m 0 : ℝ) + 1) ^ 2 := by
          rw [show 3 * (Real.pi * ((m 0 : ℝ) + 1) / L) =
            3 * (Real.pi / L) * ((m 0 : ℝ) + 1) by ring]
          exact mul_le_mul_of_nonneg_left h12 (by positivity)
        have hC : (2 : ℝ) ≤ 2 * ((m 0 : ℝ) + 1) ^ 2 := by linarith
        have hsum : (Real.pi * ((m 0 : ℝ) + 1) / L) ^ 2 +
            3 * (Real.pi * ((m 0 : ℝ) + 1) / L) + 2 ≤
            ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * ((m 0 : ℝ) + 1) ^ 2 := by linarith
        exact hsum.trans (mul_le_mul_of_nonneg_left hm0_sq (by positivity))
      have hterm1 : (2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
            ((Real.pi * ((m 0 : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m 0 : ℝ) + 1) / L) + 2)) /
            (8 * (K : ℝ)) ≤ C_B1 * X ^ (-(3 / 5 : ℝ)) := by
        have h8K : (2 * γ * X) / Real.log ρ_L ≤ 8 * (K : ℝ) := by
          have := mul_le_mul_of_nonneg_left hK_ge_half (by norm_num : (0 : ℝ) ≤ 8)
          have hrew : 8 * ((γ / 4) * X / Real.log ρ_L) = (2 * γ * X) / Real.log ρ_L := by ring
          linarith
        have hnum_le : 2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
            ((Real.pi * ((m 0 : ℝ) + 1) / L) ^ 2 + 3 * (Real.pi * ((m 0 : ℝ) + 1) / L) + 2) ≤
            2 * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
              (((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * X ^ (2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpoly_m0 (by positivity)
        have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) h8K
        refine hdiv.trans ?_
        have hrpow : X ^ (2 / 5 : ℝ) / X = X ^ (-(3 / 5 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one X, ← Real.rpow_add hX_pos]; norm_num
        calc _ = (1 / γ) * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
              ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L *
              (X ^ (2 / 5 : ℝ) / X) := by
              field_simp [hγ.ne', hX_pos.ne', (show Real.log ρ_L ≠ 0 by linarith)]
          _ ≤ C_B1 * X ^ (-(3 / 5 : ℝ)) := by
              rw [hrpow]; dsimp only [C_B1]
              have h14 : (1 / γ) ≤ 4 / γ := div_le_div_of_nonneg_right (by norm_num) hγ.le
              have hnn : 0 ≤ L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
                  ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L *
                  X ^ (-(3 / 5 : ℝ)) := by positivity
              have := mul_le_mul_of_nonneg_right h14 hnn
              linarith
      have hterm2 : C_mom * X ^ 4 * Real.exp (-γ * X) * Real.exp (2 * L) * Real.sqrt (2 / L) *
            ρ_L ^ K ≤ C_B2 * X ^ (-(3 / 5 : ℝ)) := by
        have hρK : ρ_L ^ K ≤ Real.exp ((γ / 2) * X) := by
          rw [← Real.exp_log hρ_pos, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right hK_le (by linarith : 0 ≤ Real.log ρ_L)
          rwa [div_mul_cancel₀ _ (by linarith : Real.log ρ_L ≠ 0)] at this
        have hexp_comb : Real.exp (-γ * X) * ρ_L ^ K ≤ Real.exp (-(γ / 2) * X) := by
          calc Real.exp (-γ * X) * ρ_L ^ K
              ≤ Real.exp (-γ * X) * Real.exp ((γ / 2) * X) :=
                mul_le_mul_of_nonneg_left hρK (Real.exp_pos _).le
            _ = Real.exp (-(γ / 2) * X) := by rw [← Real.exp_add]; congr 1; ring
        have hpow5 : X ^ 4 * Real.exp (-(γ / 2) * X) ≤
            120 * (2 / γ) ^ 5 * X ^ (-(3 / 5 : ℝ)) := by
          set u : ℝ := (γ / 2) * X
          have hu_pos : 0 < u := by dsimp only [u]; positivity
          have hu5 : u ^ 5 / 120 ≤ Real.exp u := by
            have := Real.sum_le_exp_of_nonneg hu_pos.le 6
            have hle : u ^ 5 / (Nat.factorial 5 : ℝ) ≤
                ∑ i ∈ Finset.range 6, u ^ i / (Nat.factorial i : ℝ) :=
              Finset.single_le_sum (f := fun i : ℕ => u ^ i / (Nat.factorial i : ℝ))
                (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 5 < 6))
            have h120 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
            rw [h120] at hle; linarith
          have hneg : Real.exp (-u) ≤ 120 / u ^ 5 := by
            rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 5), inv_mul_le_iff₀ (Real.exp_pos u)]
            linarith
          have hX1_le : X ^ (-1 : ℝ) ≤ X ^ (-(3 / 5 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
          have hrew_u : -(γ / 2) * X = -u := by dsimp only [u]; ring
          rw [hrew_u]
          calc X ^ 4 * Real.exp (-u)
              ≤ X ^ 4 * (120 / u ^ 5) := mul_le_mul_of_nonneg_left hneg (by positivity)
            _ = 120 * (2 / γ) ^ 5 * X⁻¹ := by
                dsimp only [u]; field_simp [hγ.ne', hX_pos.ne']
            _ = 120 * (2 / γ) ^ 5 * X ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
            _ ≤ 120 * (2 / γ) ^ 5 * X ^ (-(3 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left hX1_le (by positivity)
        calc C_mom * X ^ 4 * Real.exp (-γ * X) * Real.exp (2 * L) * Real.sqrt (2 / L) * ρ_L ^ K
            = (C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)) *
                (X ^ 4 * (Real.exp (-γ * X) * ρ_L ^ K)) := by ring
          _ ≤ (C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)) *
                (X ^ 4 * Real.exp (-(γ / 2) * X)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_comb (by positivity))
                (by positivity)
          _ ≤ (C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)) *
                (120 * (2 / γ) ^ 5 * X ^ (-(3 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow5 (by positivity)
          _ = C_B2 * X ^ (-(3 / 5 : ℝ)) := by dsimp only [C_B2]; ring
      linarith
    have hparse := abs_boxIntegral_le_of_dirSineCoeff_bound hL hMW (by positivity) hW hW_b M hM_ge1
      hlow hφ hφ_bdry
    refine hparse.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hM32 : Real.sqrt ((M : ℝ) ^ 3) ≤ X ^ (3 / 10 : ℝ) := by
      calc Real.sqrt ((M : ℝ) ^ 3)
          ≤ Real.sqrt ((X ^ (1 / 5 : ℝ)) ^ 3) :=
            Real.sqrt_le_sqrt (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 3)
        _ = X ^ (3 / 10 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
              ← Real.rpow_mul hX_pos.le]
            norm_num
    have htermA : (C_B1 + C_B2) * X ^ (-(3 / 5 : ℝ)) * Real.sqrt ((M : ℝ) ^ 3) ≤
        (C_B1 + C_B2) * X ^ (-(1 / 5 : ℝ)) := by
      calc (C_B1 + C_B2) * X ^ (-(3 / 5 : ℝ)) * Real.sqrt ((M : ℝ) ^ 3)
          ≤ (C_B1 + C_B2) * X ^ (-(3 / 5 : ℝ)) * X ^ (3 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hM32 (by positivity)
        _ = (C_B1 + C_B2) * X ^ (-(3 / 10 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
        _ ≤ (C_B1 + C_B2) * X ^ (-(1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num))
              (by positivity)
    have htermB : (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) * X ^ (-(1 / 5 : ℝ)) := by
      have hM_inv : 1 / (M : ℝ) ≤ 2 * X ^ (-(1 / 5 : ℝ)) := by
        rw [Real.rpow_neg hX_pos.le, one_div,
          inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr (by omega)),
          show (M : ℝ) * (2 * (X ^ (1 / 5 : ℝ))⁻¹) = (2 * (M : ℝ)) / X ^ (1 / 5 : ℝ) by ring,
          one_le_div (Real.rpow_pos_of_pos hX_pos _)]
        linarith
      calc (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)
          = (L / Real.pi * M_W * Real.sqrt (L ^ 3)) * (1 / (M : ℝ)) := by ring
        _ ≤ (L / Real.pi * M_W * Real.sqrt (L ^ 3)) * (2 * X ^ (-(1 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_inv (by positivity)
        _ = (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) * X ^ (-(1 / 5 : ℝ)) := by ring
    calc (C_B1 + C_B2) * X ^ (-(3 / 5 : ℝ)) * Real.sqrt ((M : ℝ) ^ 3) +
          (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)
        ≤ (C_B1 + C_B2) * X ^ (-(1 / 5 : ℝ)) +
          (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3) * X ^ (-(1 / 5 : ℝ)) :=
            add_le_add htermA htermB
      _ = C_large * X ^ (-(1 / 5 : ℝ)) := by dsimp only [C_large]; ring
      _ ≤ max C_small C_large * X ^ (-(1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX_pos.le _)

/-! ### Section 4B: `H¹` Norm Helpers, Parametric `C¹` Integrals, and Zero-New-Basis Split -/

/-- Exact `H¹(Q_L)` squared norm formula `‖embH1 u‖² = ∫_{Q_L} (u² + ‖∇u‖²)`. -/
private lemma df_norm_embH1_sq_eq {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    ‖embH1 L hL u hu‖ ^ 2 = ∫ x in boxSetND b3 L, (u x ^ 2 + ‖gradR3 u x‖ ^ 2) := by
  have hsq := h1_norm_sq_eq L (embH1 L hL u hu)
  simp only [h1ValNormSq, h1GradNormSq] at hsq
  rw [hsq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1 : ∫ x, ⟪(h1ValLp L (embH1 L hL u hu)) x, (h1ValLp L (embH1 L hL u hu)) x⟫_ℝ ∂μBox3 L =
      ∫ x in boxSetND b3 L, u x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h1ValLp_embH1_coeFn L hL u hu] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have h2 : ∫ x, ⟪(h1GradLp L (embH1 L hL u hu)) x,
        (h1GradLp L (embH1 L hL u hu)) x⟫_ℝ ∂μBox3 L =
      ∫ x in boxSetND b3 L, ‖gradR3 u x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [h1GradLp_embH1_coeFn L hL u hu] with x hx
    rw [hx, real_inner_self_eq_norm_sq]; rfl
  have hgc : Continuous (gradR3 u) := by
    unfold gradR3 gradVec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      (hu.continuous_fderiv one_ne_zero)
  have hiu : IntegrableOn (fun x => u x ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (hu.continuous.pow 2)
  have hig : IntegrableOn (fun x => ‖gradR3 u x‖ ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousR b3 L (hgc.norm.pow 2)
  rw [h1, h2, ← integral_add hiu hig]

/-- `gradR3 u x j = dirDerivR b3 j u x` for `j : Fin 3`. -/
lemma df_gradR3_apply_eq_dirDerivR (u : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradR3 u x j = dirDerivR b3 j u x := by
  change fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) = fderiv ℝ u x (b3 j)
  congr 1; simp [b3, EuclideanSpace.basisFun_apply]

/-- `‖gradR3 u x‖ ^ 2 = ∑ j : Fin 3, dirDerivR b3 j u x ^ 2`. -/
lemma df_norm_gradR3_sq_eq (u : R3 → ℝ) (x : R3) :
    ‖gradR3 u x‖ ^ 2 = ∑ j : Fin 3, dirDerivR b3 j u x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs, df_gradR3_apply_eq_dirDerivR]

/-- Continuity of `dirDerivR b3 j u` for `ContDiff ℝ 1 u`. -/
private lemma df_continuous_dirDerivR {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin 3) :
    Continuous (dirDerivR b3 j u) :=
  (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hu.continuous_fderiv one_ne_zero)

/-- `H¹(Q_L)` multiplier bound for `C¹` `m` with `|m| ≤ M₀`, `‖∇m‖ ≤ M₁` on `closedBox3 L`. -/
lemma df_norm_embH1_mul_le {L M₀ M₁ : ℝ} (hL : 0 < L) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {m φ : R3 → ℝ} (hm : ContDiff ℝ 1 m) (hφ : ContDiff ℝ 1 φ)
    (hm0 : ∀ x ∈ closedBox3 L, |m x| ≤ M₀) (hm1 : ∀ x ∈ closedBox3 L, ‖gradR3 m x‖ ≤ M₁) :
    ‖embH1 L hL (fun x => m x * φ x) (hm.mul hφ)‖ ≤
      2 * (M₀ + M₁) * ‖embH1 L hL φ hφ‖ := by
  have hgrad_mul : ∀ x : R3,
      gradR3 (fun y => m y * φ y) x = φ x • gradR3 m x + m x • gradR3 φ x := fun x => by
    have hfd := ((hm.differentiable one_ne_zero x).hasFDerivAt.mul
      (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    ext j
    change fderiv ℝ (m * φ) x (EuclideanSpace.single j (1 : ℝ)) = _
    rw [hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    change m x * gradR3 φ x j + φ x * gradR3 m x j = φ x * gradR3 m x j + m x * gradR3 φ x j
    ring
  have hpt : ∀ x ∈ boxSetND b3 L,
      (m x * φ x) ^ 2 + ‖gradR3 (fun y => m y * φ y) x‖ ^ 2 ≤
        (2 * (M₀ + M₁)) ^ 2 * (φ x ^ 2 + ‖gradR3 φ x‖ ^ 2) := fun x hx => by
    have hcl := boxSetND_subset_closedBox3 L hx
    have h0 := hm0 x hcl
    have h1 := hm1 x hcl
    have hng : ‖gradR3 (fun y => m y * φ y) x‖ ≤ M₁ * |φ x| + M₀ * ‖gradR3 φ x‖ := by
      rw [hgrad_mul x]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_comm _ _))
        (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
    have hsq1 : (m x * φ x) ^ 2 ≤ M₀ ^ 2 * φ x ^ 2 := by
      rw [mul_pow, ← sq_abs (m x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h0 2) (sq_nonneg _)
    have hsq2 : ‖gradR3 (fun y => m y * φ y) x‖ ^ 2 ≤
        2 * M₁ ^ 2 * φ x ^ 2 + 2 * M₀ ^ 2 * ‖gradR3 φ x‖ ^ 2 := by
      have ha : ‖gradR3 (fun y => m y * φ y) x‖ ^ 2 ≤
          (M₁ * |φ x| + M₀ * ‖gradR3 φ x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hng 2
      have hb : (M₁ * |φ x| + M₀ * ‖gradR3 φ x‖) ^ 2 ≤
          2 * (M₁ * |φ x|) ^ 2 + 2 * (M₀ * ‖gradR3 φ x‖) ^ 2 := by
        nlinarith [sq_nonneg (M₁ * |φ x| - M₀ * ‖gradR3 φ x‖)]
      have hc : (M₁ * |φ x|) ^ 2 = M₁ ^ 2 * φ x ^ 2 := by rw [mul_pow, sq_abs]
      have hd : (M₀ * ‖gradR3 φ x‖) ^ 2 = M₀ ^ 2 * ‖gradR3 φ x‖ ^ 2 := by rw [mul_pow]
      linarith
    have hM0_le : M₀ ^ 2 + 2 * M₁ ^ 2 ≤ (2 * (M₀ + M₁)) ^ 2 := by nlinarith
    have hM1_le : 2 * M₀ ^ 2 ≤ (2 * (M₀ + M₁)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (φ x), sq_nonneg ‖gradR3 φ x‖]
  have hgc_mφ : Continuous (gradR3 (fun y => m y * φ y)) := by
    unfold gradR3 gradVec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      ((hm.mul hφ).continuous_fderiv one_ne_zero)
  have hgc_φ : Continuous (gradR3 φ) := by
    unfold gradR3 gradVec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hnorm_sq : ‖embH1 L hL (fun x => m x * φ x) (hm.mul hφ)‖ ^ 2 ≤
      (2 * (M₀ + M₁) * ‖embH1 L hL φ hφ‖) ^ 2 := by
    rw [mul_pow, df_norm_embH1_sq_eq hL (hm.mul hφ), df_norm_embH1_sq_eq hL hφ,
      ← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L
        (((hm.continuous.mul hφ.continuous).pow 2).add (hgc_mφ.norm.pow 2)))
      (integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul ((hφ.continuous.pow 2).add (hgc_φ.norm.pow 2))))
      (measurableSet_boxSetND b3 L) hpt
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-- 3D box integration by parts in direction `j : Fin 3` for `C¹` `W, F` with `F|_{∂Q_L} = 0`. -/
private lemma df_box_ibp_dirDerivR {L : ℝ} (hL : 0 < L) (j : Fin 3) {W F : R3 → ℝ}
    (hW : ContDiff ℝ 1 W) (hF : ContDiff ℝ 1 F) (hF_bdry : VanishesBoxBdryR L F) :
    ∫ x in boxSetND b3 L, W x * dirDerivR b3 j F x =
      -(∫ x in boxSetND b3 L, dirDerivR b3 j W x * F x) := by
  have hc1 : Continuous (fun x : R3 => W x * dirDerivR b3 j F x) :=
    hW.continuous.mul (df_continuous_dirDerivR hF j)
  have hc2 : Continuous (fun x : R3 => dirDerivR b3 j W x * F x) :=
    (df_continuous_dirDerivR hW j).mul hF.continuous
  rw [df_integral_boxSetND_eq_iterated hL j hc1, df_integral_boxSetND_eq_iterated hL j hc2,
    ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
  have hhd : ∀ u ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t : ℝ => W (boxPoint b3 j t y) * F (boxPoint b3 j t y))
        (dirDerivR b3 j W (boxPoint b3 j u y) * F (boxPoint b3 j u y) +
          W (boxPoint b3 j u y) * dirDerivR b3 j F (boxPoint b3 j u y)) u :=
    fun u _ => (df_hasDerivAt_boxPoint hW j y u).mul (df_hasDerivAt_boxPoint hF j y u)
  have hu1 : Continuous (fun u : ℝ =>
      W (boxPoint b3 j u y) * dirDerivR b3 j F (boxPoint b3 j u y)) :=
    hc1.comp (df_continuous_boxPoint_coord j y)
  have hu2 : Continuous (fun u : ℝ =>
      dirDerivR b3 j W (boxPoint b3 j u y) * F (boxPoint b3 j u y)) :=
    hc2.comp (df_continuous_boxPoint_coord j y)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    ((hu2.add hu1).intervalIntegrable (-L / 2) (L / 2))
  rw [(hF_bdry j y hy).1, (hF_bdry j y hy).2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (hu2.intervalIntegrable _ _) (hu1.intervalIntegrable _ _)] at hftc
  linarith

/-- Parametric `ContDiff ℝ 1` differentiation under a fixed-endpoint interval integral `∫ a..b`. -/
private lemma df_contDiff_parametric_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {F : R3 → ℝ → ℝ} {F' : R3 → ℝ → R3 →L[ℝ] ℝ}
    (hF_c : Continuous (Function.uncurry F))
    (hF'_c : Continuous (Function.uncurry F'))
    (hF_fd : ∀ x t, HasFDerivAt (fun y => F y t) (F' x t) x) :
    ContDiff ℝ 1 (fun x : R3 => ∫ t in a..b, F x t) ∧
    ∀ x : R3, fderiv ℝ (fun y : R3 => ∫ t in a..b, F y t) x = ∫ t in a..b, F' x t := by
  have hfd_eq : ∀ x t, fderiv ℝ (fun y => F y t) x = F' x t := fun x t => (hF_fd x t).fderiv
  have hhas : ∀ x : R3, HasFDerivAt (fun y : R3 => ∫ t in a..b, F y t) (∫ t in a..b, F' x t) x := by
    intro x
    have hrew_f : (fun y : R3 => ∫ t in a..b, F y t) =
        fun y => ∫ t in Set.Ioc a b, F y t := funext fun y => intervalIntegral.integral_of_le hab
    have hrew_d : (∫ t in a..b, F' x t) = ∫ t in Set.Ioc a b, fderiv ℝ (fun y => F y t) x := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => (hfd_eq x t).symm
    rw [hrew_f, hrew_d]
    exact hasFDerivAt_integral_of_continuousOn_fderiv Filter.univ_mem isCompact_Icc
      measurableSet_Ioc (by simp [Real.volume_Ioc]) Set.Ioc_subset_Icc_self
      hF_c.continuousOn (fun t _ => fun y _ => (hF_fd y t).differentiableAt.differentiableWithinAt)
      (hF'_c.congr fun p => (hfd_eq p.1 p.2).symm).continuousOn
  have hfd_cont : Continuous (fun x : R3 => ∫ t in a..b, F' x t) := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hF'_c.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun x =>
        (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        filter_upwards with t ht
        rw [Set.uIoc_of_le hab] at ht
        exact hB (x, t) ⟨hx, ⟨ht.1.le, ht.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ =>
        (hF'_c.comp (continuous_id.prodMk continuous_const)).continuousAt)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hhas x).differentiableAt, ?_⟩,
    fun x => (hhas x).fderiv⟩
  exact hfd_cont.congr fun x => ((hhas x).fderiv).symm

/-- Replaces coordinate `j` of `x : R3` by `t : ℝ`. -/
private noncomputable def df_replaceCoord (j : Fin 3) (x : R3) (t : ℝ) : R3 :=
  x + (t - x j) • b3 j

/-- Linear projection killing coordinate `j` of `x : R3`. -/
private noncomputable def df_projDrop (j : Fin 3) : R3 →L[ℝ] R3 :=
  ContinuousLinearMap.id ℝ R3 - (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (b3 j)

private lemma df_replaceCoord_apply_same (j : Fin 3) (x : R3) (t : ℝ) :
    df_replaceCoord j x t j = t := by
  unfold df_replaceCoord; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private lemma df_replaceCoord_apply_ne {i j : Fin 3} (hij : i ≠ j) (x : R3) (t : ℝ) :
    df_replaceCoord j x t i = x i := by
  unfold df_replaceCoord
  have hji : j ≠ i := hij.symm
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hji]

private lemma df_replaceCoord_eq_affine (j : Fin 3) (x : R3) (t : ℝ) :
    df_replaceCoord j x t = df_projDrop j x + t • b3 j := by
  unfold df_replaceCoord df_projDrop
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, sub_smul]
  change x + (t • b3 j - x j • b3 j) = x - x j • b3 j + t • b3 j
  abel

private lemma df_replaceCoord_hasFDerivAt (j : Fin 3) (x : R3) (t : ℝ) :
    HasFDerivAt (fun y => df_replaceCoord j y t) (df_projDrop j) x := by
  have hrew : (fun y : R3 => df_replaceCoord j y t) = fun y => df_projDrop j y + t • b3 j :=
    funext fun y => df_replaceCoord_eq_affine j y t
  rw [hrew]; exact (df_projDrop j).hasFDerivAt.add_const (t • b3 j)

private lemma df_projDrop_b3_same (j : Fin 3) : df_projDrop j (b3 j) = 0 := by
  unfold df_projDrop
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private lemma df_projDrop_b3_ne {i j : Fin 3} (hij : i ≠ j) : df_projDrop j (b3 i) = b3 i := by
  unfold df_projDrop
  have hji : j ≠ i := hij.symm
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hij]

private lemma df_replaceCoord_mem_closedBox3 {L : ℝ} {j : Fin 3} {x : R3} {t : ℝ}
    (hx : x ∈ closedBox3 L) (ht : -L / 2 ≤ t ∧ t ≤ L / 2) :
    df_replaceCoord j x t ∈ closedBox3 L := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨Function.update c j t, fun i _ => ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi; simp [ht]
    · simp [hi, hc i trivial]
  · ext i
    by_cases hi : i = j
    · subst hi
      rw [df_replaceCoord_apply_same, ← sl_inner_b3 i, boxCoordEquiv_inner]; simp
    · rw [df_replaceCoord_apply_ne hi, ← sl_inner_b3 i, boxCoordEquiv_inner,
        ← sl_inner_b3 i, boxCoordEquiv_inner]
      simp [hi]

/-- Coordinate-`j` average `fbar_j(x) = (1 / L) ∫_{-L/2}^{L/2} f(replaceCoord j x t) dt`. -/
private noncomputable def df_avgCoord (L : ℝ) (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  (1 / L) * ∫ t in (-L / 2)..(L / 2), f (df_replaceCoord j x t)

private lemma df_continuous_avgCoord {L : ℝ} (hL : 0 < L) (j : Fin 3) {f : R3 → ℝ}
    (hf : Continuous f) : Continuous (df_avgCoord L j f) := by
  unfold df_avgCoord
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x₀ => ?_)
  have hF : Continuous (fun p : R3 × ℝ => f (df_replaceCoord j p.1 p.2)) :=
    hf.comp (by
      have hrew : (fun p : R3 × ℝ => df_replaceCoord j p.1 p.2) =
          fun p => df_projDrop j p.1 + p.2 • b3 j :=
        funext fun p => df_replaceCoord_eq_affine j p.1 p.2
      rw [hrew]; exact ((df_projDrop j).continuous.comp continuous_fst).add
        (continuous_snd.smul continuous_const))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hF.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
    (Eventually.of_forall fun x =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by linarith : -L / 2 ≤ L / 2)] at ht
      exact hB (x, t) ⟨hx, ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma df_contDiff_avgCoord {L : ℝ} (hL : 0 < L) (j : Fin 3) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (df_avgCoord L j φ) ∧
    (∀ x, dirDerivR b3 j (df_avgCoord L j φ) x = 0) ∧
    (∀ i : Fin 3, i ≠ j → ∀ x,
      dirDerivR b3 i (df_avgCoord L j φ) x = df_avgCoord L j (dirDerivR b3 i φ) x) := by
  let F : R3 → ℝ → ℝ := fun x t => φ (df_replaceCoord j x t)
  let F' : R3 → ℝ → R3 →L[ℝ] ℝ := fun x t =>
    (fderiv ℝ φ (df_replaceCoord j x t)).comp (df_projDrop j)
  have hrep_c : Continuous (fun p : R3 × ℝ => df_replaceCoord j p.1 p.2) := by
    have hrew : (fun p : R3 × ℝ => df_replaceCoord j p.1 p.2) =
        fun p => df_projDrop j p.1 + p.2 • b3 j :=
      funext fun p => df_replaceCoord_eq_affine j p.1 p.2
    rw [hrew]; exact ((df_projDrop j).continuous.comp continuous_fst).add
      (continuous_snd.smul continuous_const)
  have hF_c : Continuous (Function.uncurry F) := hφ.continuous.comp hrep_c
  have hF'_c : Continuous (Function.uncurry F') := by
    have hcomp : Continuous (fun A : R3 →L[ℝ] ℝ => A.comp (df_projDrop j)) :=
      (ContinuousLinearMap.compL ℝ R3 R3 ℝ).flip (df_projDrop j) |>.continuous
    exact hcomp.comp ((hφ.continuous_fderiv one_ne_zero).comp hrep_c)
  have hF_fd : ∀ x t, HasFDerivAt (fun y => F y t) (F' x t) x := fun x t =>
    ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp x (df_replaceCoord_hasFDerivAt j x t)
  have ⟨hcd_int, hfd_int⟩ := df_contDiff_parametric_intervalIntegral
    (by linarith : -L / 2 ≤ L / 2) hF_c hF'_c hF_fd
  have hcd : ContDiff ℝ 1 (df_avgCoord L j φ) := contDiff_const.mul hcd_int
  have hfd_avg : ∀ x, fderiv ℝ (df_avgCoord L j φ) x =
      (1 / L) • ∫ t in (-L / 2)..(L / 2), F' x t := fun x => by
    have h1 := ((hcd_int.differentiable one_ne_zero x).hasFDerivAt.const_mul (1 / L)).fderiv
    change fderiv ℝ (fun y => (1 / L) * ∫ t in (-L / 2)..(L / 2), F y t) x = _
    rw [h1, hfd_int x]
  have hIoc_int : ∀ x, IntegrableOn (fun t => F' x t) (Set.Ioc (-L / 2) (L / 2)) volume :=
    fun x => (((hF'_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  have happly : ∀ x (v : R3),
      (∫ t in (-L / 2)..(L / 2), F' x t) v = ∫ t in (-L / 2)..(L / 2), F' x t v := fun x v => by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact ContinuousLinearMap.integral_apply (hIoc_int x) v
  refine ⟨hcd, fun x => ?_, fun i hij x => ?_⟩
  · unfold dirDerivR; rw [hfd_avg x, smul_apply, happly x (b3 j)]
    have hz : ∀ t, F' x t (b3 j) = 0 := fun t => by
      dsimp only [F']; rw [ContinuousLinearMap.comp_apply, df_projDrop_b3_same, map_zero]
    simp_rw [hz]; simp
  · change (fderiv ℝ (df_avgCoord L j φ) x) (b3 i) = df_avgCoord L j (dirDerivR b3 i φ) x
    rw [hfd_avg x, smul_apply, happly x (b3 i), smul_eq_mul]
    unfold df_avgCoord; congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [F']; rw [ContinuousLinearMap.comp_apply, df_projDrop_b3_ne hij]; rfl

/-- Zero-mean antiderivative along coordinate `j` (`F_j(x) = ∫_{-L/2}^{x_j} (φ - φbar_j)`),
written with fixed `[0, 1]` integration limits for clean parametric `C¹` differentiation. -/
private noncomputable def df_antiderivZeroMean (L : ℝ) (j : Fin 3) (φ : R3 → ℝ) (x : R3) : ℝ :=
  (x j + L / 2) * ∫ u in (0 : ℝ)..1,
    (φ (df_replaceCoord j x (-L / 2 + u * (x j + L / 2))) - df_avgCoord L j φ x)

private lemma df_antiderivZeroMean_eq_integral {L : ℝ} (j : Fin 3) {φ : R3 → ℝ}
    (_hφ : Continuous φ) (x : R3) :
    df_antiderivZeroMean L j φ x =
      ∫ t in (-L / 2)..(x j), (φ (df_replaceCoord j x t) - df_avgCoord L j φ x) := by
  unfold df_antiderivZeroMean
  set g : ℝ → ℝ := fun t => φ (df_replaceCoord j x t) - df_avgCoord L j φ x
  by_cases hx : x j + L / 2 = 0
  · have hxj : x j = -L / 2 := by linarith
    rw [hx, zero_mul, hxj, intervalIntegral.integral_same]
  · have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := g) (c := x j + L / 2) (d := -L / 2) hx
    have hmul : (x j + L / 2) * (∫ u in (0 : ℝ)..1, g ((x j + L / 2) * u + (-L / 2))) =
        ∫ t in ((x j + L / 2) * 0 + -L / 2)..((x j + L / 2) * 1 + -L / 2), g t := by
      rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    have h0 : (x j + L / 2) * 0 + -L / 2 = -L / 2 := by ring
    have h1 : (x j + L / 2) * 1 + -L / 2 = x j := by ring
    rw [h0, h1] at hmul
    rw [← hmul]; congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [g]; congr 3; ring

private lemma df_contDiff_antiderivZeroMean {L : ℝ} (hL : 0 < L) (j : Fin 3) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (df_antiderivZeroMean L j φ) ∧
    (∀ x, dirDerivR b3 j (df_antiderivZeroMean L j φ) x = φ x - df_avgCoord L j φ x) ∧
    (∀ i : Fin 3, i ≠ j → ∀ x,
      dirDerivR b3 i (df_antiderivZeroMean L j φ) x =
        ∫ t in (-L / 2)..(x j),
          (dirDerivR b3 i φ (df_replaceCoord j x t) - df_avgCoord L j (dirDerivR b3 i φ) x)) := by
  have ⟨havg_cd, havg_dj, havg_di⟩ := df_contDiff_avgCoord hL j hφ
  let γ : R3 → ℝ → R3 := fun x u => df_replaceCoord j x (-L / 2 + u * (x j + L / 2))
  let Lγ : ℝ → R3 →L[ℝ] R3 := fun u =>
    df_projDrop j + u • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (b3 j)
  have hγ_eq : ∀ x u, γ x u = Lγ u x + ((-L / 2 + u * (L / 2)) • b3 j) := fun x u => by
    dsimp only [γ, Lγ]; rw [df_replaceCoord_eq_affine]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_smul, mul_smul]
    change df_projDrop j x + ((-L / 2) • b3 j + u • (x j • b3 j + (L / 2) • b3 j)) =
      df_projDrop j x + u • x j • b3 j + ((-L / 2) • b3 j + u • (L / 2) • b3 j)
    rw [smul_add]; abel
  have hγ_c : Continuous (Function.uncurry γ) := by
    have hrew : Function.uncurry γ = fun p : R3 × ℝ =>
        df_projDrop j p.1 + (p.2 * p.1 j) • b3 j + ((-L / 2 + p.2 * (L / 2)) • b3 j) := by
      ext ⟨x, u⟩; dsimp only [Function.uncurry]; rw [hγ_eq]
      simp [Lγ, mul_smul]
    rw [hrew]
    refine (((df_projDrop j).continuous.comp continuous_fst).add
      ((continuous_snd.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst)).smul
        continuous_const)).add
      ((continuous_const.add (continuous_snd.mul continuous_const)).smul continuous_const)
  have hγ_fd : ∀ x u, HasFDerivAt (fun y => γ y u) (Lγ u) x := fun x u => by
    have hrew : (fun y => γ y u) = fun y => Lγ u y + ((-L / 2 + u * (L / 2)) • b3 j) :=
      funext fun y => hγ_eq y u
    rw [hrew]; exact (Lγ u).hasFDerivAt.add_const _
  let F : R3 → ℝ → ℝ := fun x u => φ (γ x u) - df_avgCoord L j φ x
  let F' : R3 → ℝ → R3 →L[ℝ] ℝ := fun x u =>
    (fderiv ℝ φ (γ x u)).comp (Lγ u) - fderiv ℝ (df_avgCoord L j φ) x
  have hF_c : Continuous (Function.uncurry F) :=
    (hφ.continuous.comp hγ_c).sub (havg_cd.continuous.comp continuous_fst)
  have hLγ_c : Continuous Lγ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hF'_c : Continuous (Function.uncurry F') := by
    have hcomp_c : Continuous (fun p : (R3 →L[ℝ] ℝ) × (R3 →L[ℝ] R3) => p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ R3 R3 ℝ).isBoundedBilinearMap.continuous
    refine (hcomp_c.comp (((hφ.continuous_fderiv one_ne_zero).comp hγ_c).prodMk
      (hLγ_c.comp continuous_snd))).sub
      ((havg_cd.continuous_fderiv one_ne_zero).comp continuous_fst)
  have hF_fd : ∀ x u, HasFDerivAt (fun y => F y u) (F' x u) x := fun x u =>
    (((hφ.differentiable one_ne_zero _).hasFDerivAt).comp x (hγ_fd x u)).sub
      (havg_cd.differentiable one_ne_zero x).hasFDerivAt
  have ⟨hcd_int, hfd_int⟩ := df_contDiff_parametric_intervalIntegral
    (by norm_num : (0 : ℝ) ≤ 1) hF_c hF'_c hF_fd
  have hlin_cd : ContDiff ℝ 1 (fun x : R3 => x j + L / 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top).add contDiff_const
  have hcd : ContDiff ℝ 1 (df_antiderivZeroMean L j φ) := hlin_cd.mul hcd_int
  refine ⟨hcd, fun x => ?_, fun i hij x => ?_⟩
  · have hline : dirDerivR b3 j (df_antiderivZeroMean L j φ) x =
        deriv (fun s : ℝ => df_antiderivZeroMean L j φ (x + s • b3 j)) 0 := by
      have hl : HasDerivAt (fun s : ℝ => x + s • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
      have hfd0 : HasFDerivAt (df_antiderivZeroMean L j φ)
          (fderiv ℝ (df_antiderivZeroMean L j φ) (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
        simpa using (hcd.differentiable one_ne_zero x).hasFDerivAt
      unfold dirDerivR; simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
    rw [hline]
    have hpt : (fun s : ℝ => df_antiderivZeroMean L j φ (x + s • b3 j)) =
        fun s => ∫ t in (-L / 2)..(x j + s),
          (φ (df_replaceCoord j x t) - df_avgCoord L j φ x) := by
      ext s
      rw [df_antiderivZeroMean_eq_integral j hφ.continuous]
      have hxs : (x + s • b3 j) j = x j + s := by
        simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      have hrep_s : ∀ t, df_replaceCoord j (x + s • b3 j) t = df_replaceCoord j x t := fun t => by
        rw [df_replaceCoord_eq_affine, df_replaceCoord_eq_affine, map_add, map_smul,
          df_projDrop_b3_same, smul_zero, add_zero]
      have havg_s : df_avgCoord L j φ (x + s • b3 j) = df_avgCoord L j φ x := by
        unfold df_avgCoord; congr 1
        exact intervalIntegral.integral_congr fun t _ => by rw [hrep_s t]
      rw [hxs, havg_s]
      exact intervalIntegral.integral_congr fun t _ => by rw [hrep_s t]
    rw [hpt]
    let g : ℝ → ℝ := fun t => φ (df_replaceCoord j x t) - df_avgCoord L j φ x
    have hg_c : Continuous g :=
      (hφ.continuous.comp (by
        change Continuous (fun t : ℝ => df_replaceCoord j x t)
        have hrew : (fun t : ℝ => df_replaceCoord j x t) = fun t => df_projDrop j x + t • b3 j :=
          funext fun t => df_replaceCoord_eq_affine j x t
        rw [hrew]; exact continuous_const.add (continuous_id.smul continuous_const))).sub
        continuous_const
    have hftc : HasDerivAt (fun u : ℝ => ∫ t in (-L / 2)..u, g t) (g (x j + 0)) (x j + 0) := by
      rw [add_zero]
      exact intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable _ _)
        (hg_c.stronglyMeasurableAtFilter _ _) hg_c.continuousAt
    have hadd : HasDerivAt (fun s : ℝ => x j + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
    have hcomp := hftc.comp (0 : ℝ) hadd
    rw [add_zero] at hcomp
    rw [show (fun s : ℝ => ∫ t in (-L / 2)..(x j + s), g t) =
        (fun u : ℝ => ∫ t in (-L / 2)..u, g t) ∘ fun s => x j + s from rfl, hcomp.deriv, mul_one]
    dsimp only [g]
    have hrep_x : df_replaceCoord j x (x j) = x := by unfold df_replaceCoord; simp
    rw [hrep_x]
  · have hfd_lin : HasFDerivAt (fun y : R3 => y j + L / 2)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.add_const (L / 2)
    have hfd_p := (hfd_lin.mul (hcd_int.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hbi0 : (EuclideanSpace.proj (𝕜 := ℝ) j) (b3 i) = 0 := by
      have hji : j ≠ i := hij.symm
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hij]
    have hLγ_bi : ∀ u, Lγ u (b3 i) = b3 i := fun u => by
      dsimp only [Lγ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, df_projDrop_b3_ne hij,
        hbi0, zero_smul, smul_zero, add_zero]
    have hIoc_F' : IntegrableOn (fun u => F' x u) (Set.Ioc (0 : ℝ) 1) volume :=
      ((hF'_c.comp (continuous_const.prodMk continuous_id)).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have happly_F' : (∫ u in (0 : ℝ)..1, F' x u) (b3 i) =
        ∫ u in (0 : ℝ)..1, F' x u (b3 i) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num)]
      exact ContinuousLinearMap.integral_apply hIoc_F' (b3 i)
    have hderiv_u : dirDerivR b3 i (df_antiderivZeroMean L j φ) x =
        (x j + L / 2) * ∫ u in (0 : ℝ)..1,
          (dirDerivR b3 i φ (γ x u) - df_avgCoord L j (dirDerivR b3 i φ) x) := by
      unfold dirDerivR df_antiderivZeroMean
      change fderiv ℝ ((fun y : R3 => y j + L / 2) * (fun y => ∫ u in (0 : ℝ)..1, F y u)) x
        (b3 i) = _
      rw [hfd_p]
      simp only [add_apply, smul_apply, hbi0, smul_eq_mul, mul_zero, add_zero]
      rw [hfd_int x, happly_F']
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [F']
      simp only [sub_apply, ContinuousLinearMap.comp_apply, hLγ_bi u]
      exact congrArg (dirDerivR b3 i φ (γ x u) - ·) (havg_di i hij x)
    rw [hderiv_u]
    let hi : ℝ → ℝ := fun t =>
      dirDerivR b3 i φ (df_replaceCoord j x t) - df_avgCoord L j (dirDerivR b3 i φ) x
    by_cases hx : x j + L / 2 = 0
    · have hxj : x j = -L / 2 := by linarith
      rw [hx, zero_mul, hxj, intervalIntegral.integral_same]
    · have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (f := hi) (c := x j + L / 2) (d := -L / 2) hx
      have hmul : (x j + L / 2) * (∫ u in (0 : ℝ)..1, hi ((x j + L / 2) * u + (-L / 2))) =
          ∫ t in ((x j + L / 2) * 0 + -L / 2)..((x j + L / 2) * 1 + -L / 2), hi t := by
        rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      have h0 : (x j + L / 2) * 0 + -L / 2 = -L / 2 := by ring
      have h1 : (x j + L / 2) * 1 + -L / 2 = x j := by ring
      rw [h0, h1] at hmul
      rw [← hmul]; congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [hi, γ]; congr 3; ring

private lemma df_vanishesBoxBdry_avgCoord_mul_s0 {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {φ : R3 → ℝ} (hφ_bdry : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (fun x => L * df_avgCoord L j φ x * dirSine1D L 0 (x j)) := by
  intro i y hy
  by_cases hij : i = j
  · subst hij
    have hs_neg : dirSine1D L 0 (-L / 2) = 0 := by
      unfold dirSine1D; rw [show -L / 2 + L / 2 = 0 by ring]; simp
    have hs_pos : dirSine1D L 0 (L / 2) = 0 := by
      unfold dirSine1D
      rw [show L / 2 + L / 2 = L by ring, show Real.pi * ((0 : ℕ) + 1) * L / L = Real.pi by
        field_simp [hL.ne']; simp]
      simp [Real.sin_pi]
    have hc_neg : (boxPoint b3 i (-L / 2) y) i = -L / 2 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i (-L / 2) y
    have hc_pos : (boxPoint b3 i (L / 2) y) i = L / 2 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i (L / 2) y
    simp [hc_pos, hc_neg, hs_pos, hs_neg]
  · have hzero : ∀ s ∈ ({L / 2, -L / 2} : Set ℝ),
        df_avgCoord L j φ (boxPoint b3 i s y) = 0 := fun s hs => by
      unfold df_avgCoord
      rw [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
      have hz : ∀ t ∈ Set.Ioc (-L / 2) (L / 2),
          φ (df_replaceCoord j (boxPoint b3 i s y) t) = 0 := fun t ht => by
        have hi_val : df_replaceCoord j (boxPoint b3 i s y) t i = s := by
          rw [df_replaceCoord_apply_ne hij]
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i s y
        let y' : Fin 2 → ℝ := fun k => df_replaceCoord j (boxPoint b3 i s y) t (i.succAbove k)
        have hy'_mem : y' ∈ boxCube 2 L := fun k _ => by
          dsimp only [y']
          by_cases hkj : i.succAbove k = j
          · rw [hkj, df_replaceCoord_apply_same]; exact ht
          · rw [df_replaceCoord_apply_ne hkj]
            have h1 : (boxPoint b3 i s y) (i.succAbove k) = y k := by
              simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 i s y k
            rw [h1]; exact hy k trivial
        have hbp : df_replaceCoord j (boxPoint b3 i s y) t = boxPoint b3 i s y' := by
          ext m
          by_cases hm : m = i
          · subst hm; rw [hi_val]
            simpa [b3, EuclideanSpace.inner_single_left] using (boxPoint_inner_same b3 m s y').symm
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm
            have := boxPoint_inner_succAbove b3 i s y' k
            simpa [b3, EuclideanSpace.inner_single_left, y'] using this.symm
        rw [hbp]
        rcases hs with rfl | rfl
        · exact (hφ_bdry i y' hy'_mem).1
        · exact (hφ_bdry i y' hy'_mem).2
      rw [setIntegral_congr_fun measurableSet_Ioc hz, MeasureTheory.integral_zero, mul_zero]
    exact ⟨by dsimp only; rw [hzero (L / 2) (Or.inl rfl), mul_zero, zero_mul],
      by dsimp only; rw [hzero (-L / 2) (Or.inr rfl), mul_zero, zero_mul]⟩

private lemma df_vanishesBoxBdry_antiderivZeroMean {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {φ : R3 → ℝ} (hφ : Continuous φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (df_antiderivZeroMean L j φ) := by
  intro i y hy
  by_cases hij : i = j
  · subst hij
    have hc_neg : (boxPoint b3 i (-L / 2) y) i = -L / 2 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i (-L / 2) y
    have hc_pos : (boxPoint b3 i (L / 2) y) i = L / 2 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i (L / 2) y
    constructor
    · rw [df_antiderivZeroMean_eq_integral i hφ, hc_pos]
      have hphi_c : Continuous (fun t => φ (df_replaceCoord i (boxPoint b3 i (L / 2) y) t)) :=
        hφ.comp (by
          change Continuous (fun t : ℝ => df_replaceCoord i (boxPoint b3 i (L / 2) y) t)
          have hrew : (fun t => df_replaceCoord i (boxPoint b3 i (L / 2) y) t) =
              fun t => df_projDrop i (boxPoint b3 i (L / 2) y) + t • b3 i :=
            funext fun t => df_replaceCoord_eq_affine i _ t
          rw [hrew]; exact continuous_const.add (continuous_id.smul continuous_const))
      rw [intervalIntegral.integral_sub (hphi_c.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold df_avgCoord
      rw [show L / 2 - -L / 2 = L by ring]
      field_simp [hL.ne']; ring
    · rw [df_antiderivZeroMean_eq_integral i hφ, hc_neg, intervalIntegral.integral_same]
  · have hzero : ∀ s ∈ ({L / 2, -L / 2} : Set ℝ),
        df_antiderivZeroMean L j φ (boxPoint b3 i s y) = 0 := fun s hs => by
      have hz_t : ∀ t ∈ Set.Ioc (-L / 2) (L / 2),
          φ (df_replaceCoord j (boxPoint b3 i s y) t) = 0 := fun t ht => by
        have hi_val : df_replaceCoord j (boxPoint b3 i s y) t i = s := by
          rw [df_replaceCoord_apply_ne hij]
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i s y
        let y' : Fin 2 → ℝ := fun k => df_replaceCoord j (boxPoint b3 i s y) t (i.succAbove k)
        have hy'_mem : y' ∈ boxCube 2 L := fun k _ => by
          dsimp only [y']
          by_cases hkj : i.succAbove k = j
          · rw [hkj, df_replaceCoord_apply_same]; exact ht
          · rw [df_replaceCoord_apply_ne hkj]
            have h1 : (boxPoint b3 i s y) (i.succAbove k) = y k := by
              simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 i s y k
            rw [h1]; exact hy k trivial
        have hbp : df_replaceCoord j (boxPoint b3 i s y) t = boxPoint b3 i s y' := by
          ext m
          by_cases hm : m = i
          · subst hm; rw [hi_val]
            simpa [b3, EuclideanSpace.inner_single_left] using (boxPoint_inner_same b3 m s y').symm
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm
            have := boxPoint_inner_succAbove b3 i s y' k
            simpa [b3, EuclideanSpace.inner_single_left, y'] using this.symm
        rw [hbp]
        rcases hs with rfl | rfl
        · exact (hφ_bdry i y' hy'_mem).1
        · exact (hφ_bdry i y' hy'_mem).2
      have havg0 : df_avgCoord L j φ (boxPoint b3 i s y) = 0 := by
        unfold df_avgCoord
        rw [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
          setIntegral_congr_fun measurableSet_Ioc hz_t, MeasureTheory.integral_zero, mul_zero]
      rw [df_antiderivZeroMean_eq_integral j hφ, havg0]
      have hxj : -L / 2 < (boxPoint b3 i s y) j ∧ (boxPoint b3 i s y) j ≤ L / 2 := by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        rw [← hk]
        have heq : (boxPoint b3 i s y) (i.succAbove k) = y k := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 i s y k
        rw [heq]; exact hy k trivial
      rw [intervalIntegral.integral_of_le hxj.1.le]
      have hz2 : ∀ t ∈ Set.Ioc (-L / 2) ((boxPoint b3 i s y) j),
          φ (df_replaceCoord j (boxPoint b3 i s y) t) - 0 = 0 := fun t ht => by
        rw [hz_t t ⟨ht.1, ht.2.trans hxj.2⟩, sub_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc hz2, MeasureTheory.integral_zero]
    exact ⟨hzero (L / 2) (Or.inl rfl), hzero (-L / 2) (Or.inr rfl)⟩

/-- 1D Cauchy-Schwarz inequality `(∫_a^b f(t) dt)² ≤ (b - a) ∫_a^b f(t)² dt` for continuous `f`. -/
private lemma df_intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  have hsq_nn : ∀ t : ℝ, 0 ≤ ((b - a) * f t - ∫ s in a..b, f s) ^ 2 := fun _ => sq_nonneg _
  have hcont : Continuous (fun t => ((b - a) * f t - ∫ s in a..b, f s) ^ 2) :=
    ((continuous_const.mul hf).sub continuous_const).pow 2
  have hint_nn : 0 ≤ ∫ t in a..b, ((b - a) * f t - ∫ s in a..b, f s) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => hsq_nn t
  have hexp : ∫ t in a..b, ((b - a) * f t - ∫ s in a..b, f s) ^ 2 =
      (b - a) ^ 2 * (∫ t in a..b, f t ^ 2) - (b - a) * (∫ s in a..b, f s) ^ 2 := by
    have hpt : (fun t => ((b - a) * f t - ∫ s in a..b, f s) ^ 2) =
        fun t => (b - a) ^ 2 * f t ^ 2 -
          (2 * (b - a) * (∫ s in a..b, f s)) * f t + (∫ s in a..b, f s) ^ 2 := funext fun _ => by
      ring
    have hc1 : Continuous (fun t => (b - a) ^ 2 * f t ^ 2) := continuous_const.mul (hf.pow 2)
    have hc2 : Continuous (fun t => (2 * (b - a) * ∫ s in a..b, f s) * f t) :=
      continuous_const.mul hf
    have hc12 : Continuous (fun t =>
        (b - a) ^ 2 * f t ^ 2 - (2 * (b - a) * ∫ s in a..b, f s) * f t) := hc1.sub hc2
    rw [hpt,
      intervalIntegral.integral_add (hc12.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hint_nn
  by_cases heq : b = a
  · subst heq; simp
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm heq))
    nlinarith

/-- `L²(Q_L)` contraction of coordinate-`j` averaging and partial integration. -/
private lemma df_boxIntegral_avg_and_partial_sq_le {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {h : R3 → ℝ} (hh : Continuous h) :
    (∫ x in boxSetND b3 L, df_avgCoord L j h x ^ 2) ≤ ∫ x in boxSetND b3 L, h x ^ 2 ∧
    (∫ x in boxSetND b3 L,
        (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) ^ 2) ≤
      L ^ 2 * ∫ x in boxSetND b3 L, h x ^ 2 := by
  have havg_c : Continuous (df_avgCoord L j h) := df_continuous_avgCoord hL j hh
  have hpart_c : Continuous (fun x : R3 => ∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) := by
    have hrew : (fun x : R3 => ∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) =
        fun x => (x j + L / 2) * ∫ u in (0 : ℝ)..1,
          h (df_replaceCoord j x (-L / 2 + u * (x j + L / 2))) := by
      ext x
      by_cases hx : x j + L / 2 = 0
      · have hxj : x j = -L / 2 := by linarith
        rw [hx, zero_mul, hxj, intervalIntegral.integral_same]
      · have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (f := fun t => h (df_replaceCoord j x t)) (c := x j + L / 2) (d := -L / 2) hx
        have hmul : (x j + L / 2) * (∫ u in (0 : ℝ)..1,
            h (df_replaceCoord j x ((x j + L / 2) * u + (-L / 2)))) =
            ∫ t in ((x j + L / 2) * 0 + -L / 2)..((x j + L / 2) * 1 + -L / 2),
              h (df_replaceCoord j x t) := by
          rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
        have h0 : (x j + L / 2) * 0 + -L / 2 = -L / 2 := by ring
        have h1 : (x j + L / 2) * 1 + -L / 2 = x j := by ring
        rw [h0, h1] at hmul; rw [← hmul]; congr 1
        refine intervalIntegral.integral_congr fun u _ => by congr 2; ring
    rw [hrew]
    refine (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const).mul ?_)
    have hF : Continuous (fun p : R3 × ℝ =>
        h (df_replaceCoord j p.1 (-L / 2 + p.2 * (p.1 j + L / 2)))) :=
      hh.comp (by
        have hrew2 : (fun p : R3 × ℝ =>
            df_replaceCoord j p.1 (-L / 2 + p.2 * (p.1 j + L / 2))) =
            fun p => df_projDrop j p.1 + (-L / 2 + p.2 * (p.1 j + L / 2)) • b3 j :=
          funext fun p => df_replaceCoord_eq_affine j _ _
        rw [hrew2]
        exact ((df_projDrop j).continuous.comp continuous_fst).add
          ((continuous_const.add (continuous_snd.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst).add
              continuous_const))).smul continuous_const))
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hF.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun x =>
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact hB (x, u) ⟨hx, ⟨hu.1.le, hu.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hrep_bp : ∀ (y : Fin 2 → ℝ) (u t : ℝ),
      df_replaceCoord j (boxPoint b3 j u y) t = boxPoint b3 j t y := fun y u t => by
    ext m
    by_cases hm : m = j
    · subst hm; rw [df_replaceCoord_apply_same]
      simpa [b3, EuclideanSpace.inner_single_left] using (boxPoint_inner_same b3 m t y).symm
    · rw [df_replaceCoord_apply_ne hm]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm
      have h1 := boxPoint_inner_succAbove b3 j u y k
      have h2 := boxPoint_inner_succAbove b3 j t y k
      have h1' : (boxPoint b3 j u y) (j.succAbove k) = y k := by
        simpa [b3, EuclideanSpace.inner_single_left] using h1
      have h2' : (boxPoint b3 j t y) (j.succAbove k) = y k := by
        simpa [b3, EuclideanSpace.inner_single_left] using h2
      rw [h1', h2']
  have hK2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy k _ => ⟨(hy k trivial).1.le, (hy k trivial).2⟩
  have havg2_c : Continuous (fun x => df_avgCoord L j h x ^ 2) := havg_c.pow 2
  have hh2_c : Continuous (fun x => h x ^ 2) := hh.pow 2
  have hpart2_c : Continuous (fun x =>
      (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) ^ 2) := hpart_c.pow 2
  have hcont_it : ∀ {g : R3 → ℝ}, Continuous g →
      Continuous (fun y : Fin 2 → ℝ => ∫ u in (-L / 2)..(L / 2), g (boxPoint b3 j u y)) :=
    fun hg => (df_continuous_intervalIntegral_boxPoint hL j hg
      (continuous_const (y := (1 : ℝ)))).congr fun y => by simp only [mul_one]
  constructor
  · rw [df_integral_boxSetND_eq_iterated hL j havg2_c,
      df_integral_boxSetND_eq_iterated hL j hh2_c]
    refine setIntegral_mono_on
      (((hcont_it havg2_c).continuousOn.integrableOn_compact hK2).mono_set hsub2)
      (((hcont_it hh2_c).continuousOn.integrableOn_compact hK2).mono_set hsub2)
      (measurableSet_boxCube 2 L) fun y _ => ?_
    have hconst : ∀ u : ℝ, df_avgCoord L j h (boxPoint b3 j u y) =
        (1 / L) * ∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y) := fun u => by
      unfold df_avgCoord; congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [hrep_bp y u t]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring]
    have hcs := df_intervalIntegral_sq_le (by linarith : -L / 2 ≤ L / 2)
      (hh.comp (df_continuous_boxPoint_coord j y))
    rw [show L / 2 - -L / 2 = L by ring] at hcs
    rw [mul_pow, one_div, inv_pow]
    have hmul : L * ((L ^ 2)⁻¹ * (∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y)) ^ 2) =
        L⁻¹ * (∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y)) ^ 2 := by
      field_simp [hL.ne']
    rw [hmul]
    calc L⁻¹ * (∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y)) ^ 2
        ≤ L⁻¹ * (L * ∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by field_simp [hL.ne']
  · rw [df_integral_boxSetND_eq_iterated hL j hpart2_c,
      df_integral_boxSetND_eq_iterated hL j hh2_c, ← integral_const_mul]
    refine setIntegral_mono_on
      (((hcont_it hpart2_c).continuousOn.integrableOn_compact hK2).mono_set hsub2)
      (((continuous_const.mul (hcont_it hh2_c)).continuousOn.integrableOn_compact hK2).mono_set
        hsub2)
      (measurableSet_boxCube 2 L) fun y _ => ?_
    have hfy_c : Continuous (fun t => h (boxPoint b3 j t y)) :=
      hh.comp (df_continuous_boxPoint_coord j y)
    have hpt : ∀ u ∈ Set.Icc (-L / 2) (L / 2),
        (∫ t in (-L / 2)..((boxPoint b3 j u y) j),
            h (df_replaceCoord j (boxPoint b3 j u y) t)) ^ 2 ≤
          L * ∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y) ^ 2 := fun u hu => by
      have hju : (boxPoint b3 j u y) j = u := by
        simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 j u y
      rw [hju]
      have hcongr : ∫ t in (-L / 2)..u, h (df_replaceCoord j (boxPoint b3 j u y) t) =
          ∫ t in (-L / 2)..u, h (boxPoint b3 j t y) :=
        intervalIntegral.integral_congr fun t _ => by rw [hrep_bp y u t]
      rw [hcongr]
      have hcs := df_intervalIntegral_sq_le hu.1 hfy_c
      have hsub_le : u - -L / 2 ≤ L := by linarith [hu.2]
      have hint_mono : ∫ t in (-L / 2)..u, h (boxPoint b3 j t y) ^ 2 ≤
          ∫ t in (-L / 2)..(L / 2), h (boxPoint b3 j t y) ^ 2 := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hfy_c.pow 2).intervalIntegrable (-L / 2) u)
          ((hfy_c.pow 2).intervalIntegrable u (L / 2))
        have htail : 0 ≤ ∫ t in u..(L / 2), h (boxPoint b3 j t y) ^ 2 :=
          intervalIntegral.integral_nonneg hu.2 fun _ _ => sq_nonneg _
        dsimp only [Pi.pow_apply] at hsplit
        linarith
      have hint_nn : 0 ≤ ∫ t in (-L / 2)..u, h (boxPoint b3 j t y) ^ 2 :=
        intervalIntegral.integral_nonneg hu.1 fun _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul hsub_le hint_mono hint_nn hL.le)
    refine (intervalIntegral.integral_mono_on (by linarith)
      ((hpart2_c.comp (df_continuous_boxPoint_coord j y)).intervalIntegrable _ _)
      intervalIntegrable_const hpt).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring]; ring

/-- `H¹(Q_L)` norm bound for `ψ_j(x) = L * df_avgCoord L j φ x * dirSine1D L 0 (x j)`. -/
private lemma df_norm_embH1_psi_le {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    let ψ : R3 → ℝ := fun x => L * df_avgCoord L j φ x * dirSine1D L 0 (x j)
    have hψ : ContDiff ℝ 1 ψ :=
      (contDiff_const.mul (df_contDiff_avgCoord hL j hφ).1).mul
        (((dirSine1D_contDiff L 0).of_le (by simp)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top))
    ‖embH1 L hL ψ hψ‖ ≤ (2 * L + 2 * Real.pi ^ 2 / L + 1) * ‖embH1 L hL φ hφ‖ := by
  intro ψ hψ
  have ⟨havg_cd, havg_dj, havg_di⟩ := df_contDiff_avgCoord hL j hφ
  have hdj_ψ : ∀ x, dirDerivR b3 j ψ x =
      L * df_avgCoord L j φ x * ((Real.pi / L) * dirCos1D L 0 (x j)) := fun x => by
    have hp_fd : HasFDerivAt (fun y : R3 => y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hs_fd : HasFDerivAt (dirSine1D L 0 ∘ fun y : R3 => y j)
        (((Real.pi * ((0 : ℕ) + 1) / L) * dirCos1D L 0 (x j)) •
          EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      HasDerivAt.comp_hasFDerivAt x (hasDerivAt_dirSine1D L 0 (x j)) hp_fd
    have h1 := (((havg_cd.differentiable one_ne_zero x).hasFDerivAt.const_mul L).mul hs_fd).fderiv
    unfold dirDerivR ψ
    change fderiv ℝ ((fun y => L * df_avgCoord L j φ y) *
      (dirSine1D L 0 ∘ fun y : R3 => y j)) x (b3 j) = _
    rw [h1]
    have hbj : (EuclideanSpace.proj (𝕜 := ℝ) j) (b3 j) = 1 := by
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hd0 : fderiv ℝ (df_avgCoord L j φ) x (b3 j) = 0 := havg_dj x
    simp only [add_apply, smul_apply, hbj, hd0, smul_eq_mul,
      mul_one, mul_zero, add_zero, Nat.cast_zero, zero_add]
  have hdi_ψ : ∀ i : Fin 3, i ≠ j → ∀ x, dirDerivR b3 i ψ x =
      L * df_avgCoord L j (dirDerivR b3 i φ) x * dirSine1D L 0 (x j) := fun i hij x => by
    have hp_fd : HasFDerivAt (fun y : R3 => y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hs_fd : HasFDerivAt (dirSine1D L 0 ∘ fun y : R3 => y j)
        (((Real.pi * ((0 : ℕ) + 1) / L) * dirCos1D L 0 (x j)) •
          EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      HasDerivAt.comp_hasFDerivAt x (hasDerivAt_dirSine1D L 0 (x j)) hp_fd
    have h1 := (((havg_cd.differentiable one_ne_zero x).hasFDerivAt.const_mul L).mul hs_fd).fderiv
    unfold dirDerivR ψ
    change fderiv ℝ ((fun y => L * df_avgCoord L j φ y) *
      (dirSine1D L 0 ∘ fun y : R3 => y j)) x (b3 i) = _
    rw [h1]
    have hbi : (EuclideanSpace.proj (𝕜 := ℝ) j) (b3 i) = 0 := by
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hij]
    have hdi := havg_di i hij x
    simp only [add_apply, smul_apply, hbi, smul_eq_mul, mul_zero, zero_add]
    unfold dirDerivR at hdi; rw [hdi]; dsimp only [Function.comp_apply]; ring
  have hsc_le : ∀ {h : R3 → ℝ} (hh : Continuous h) {f1 : ℝ → ℝ} (hf1 : Continuous f1)
      (hf1_b : ∀ t, |f1 t| ≤ Real.sqrt (2 / L)),
      ∫ x in boxSetND b3 L, (L * df_avgCoord L j h x * f1 (x j)) ^ 2 ≤
        2 * L * ∫ x in boxSetND b3 L, h x ^ 2 := fun {h} hh {f1} hf1 hf1_b => by
    have havg_c := df_continuous_avgCoord hL j hh
    have hpt : ∀ x ∈ boxSetND b3 L,
        (L * df_avgCoord L j h x * f1 (x j)) ^ 2 ≤ 2 * L * df_avgCoord L j h x ^ 2 := fun x _ => by
      have hsq : f1 (x j) ^ 2 ≤ 2 / L := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hf1_b (x j)) 2).trans_eq
          (Real.sq_sqrt (by positivity))
      calc (L * df_avgCoord L j h x * f1 (x j)) ^ 2
          = (L ^ 2 * df_avgCoord L j h x ^ 2) * f1 (x j) ^ 2 := by ring
        _ ≤ (L ^ 2 * df_avgCoord L j h x ^ 2) * (2 / L) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * L * df_avgCoord L j h x ^ 2 := by field_simp [hL.ne']
    have hcl : Continuous (fun x => (L * df_avgCoord L j h x * f1 (x j)) ^ 2) :=
      (((continuous_const.mul havg_c).mul
        (hf1.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).pow 2)
    have hcr : Continuous (fun x => 2 * L * df_avgCoord L j h x ^ 2) :=
      continuous_const.mul (havg_c.pow 2)
    have h1 := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hcl)
      (integrableOn_boxSetND_of_continuousR b3 L hcr)
      (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (df_boxIntegral_avg_and_partial_sq_le hL j hh).1
      (by positivity))
  have hval_bd : ∫ x in boxSetND b3 L, ψ x ^ 2 ≤ 2 * L * ∫ x in boxSetND b3 L, φ x ^ 2 :=
    hsc_le hφ.continuous (dirSine1D_contDiff L 0).continuous (df_abs_dirSine1D_le 0)
  have hdj_bd : ∫ x in boxSetND b3 L, dirDerivR b3 j ψ x ^ 2 ≤
      (2 * Real.pi ^ 2 / L) * ∫ x in boxSetND b3 L, φ x ^ 2 := by
    have heq : ∫ x in boxSetND b3 L, dirDerivR b3 j ψ x ^ 2 =
        (Real.pi / L) ^ 2 * ∫ x in boxSetND b3 L,
          (L * df_avgCoord L j φ x * dirCos1D L 0 (x j)) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [hdj_ψ x]; ring
    rw [heq]
    calc (Real.pi / L) ^ 2 * _
        ≤ (Real.pi / L) ^ 2 * (2 * L * ∫ x in boxSetND b3 L, φ x ^ 2) :=
          mul_le_mul_of_nonneg_left (hsc_le hφ.continuous (contDiff_dirCos1D L 0).continuous
            (abs_dirCos1D_le hL 0)) (by positivity)
      _ = (2 * Real.pi ^ 2 / L) * ∫ x in boxSetND b3 L, φ x ^ 2 := by field_simp [hL.ne']
  have hdi_bd : ∀ i : Fin 3, i ≠ j →
      ∫ x in boxSetND b3 L, dirDerivR b3 i ψ x ^ 2 ≤
        2 * L * ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2 := fun i hij => by
    have heq : ∫ x in boxSetND b3 L, dirDerivR b3 i ψ x ^ 2 =
        ∫ x in boxSetND b3 L,
          (L * df_avgCoord L j (dirDerivR b3 i φ) x * dirSine1D L 0 (x j)) ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hdi_ψ i hij x]
    rw [heq]
    exact hsc_le (df_continuous_dirDerivR hφ i) (dirSine1D_contDiff L 0).continuous
      (df_abs_dirSine1D_le 0)
  have hsum_psi : ‖embH1 L hL ψ hψ‖ ^ 2 =
      (∫ x in boxSetND b3 L, ψ x ^ 2) +
      ∑ i : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 i ψ x ^ 2 := by
    rw [df_norm_embH1_sq_eq hL hψ]
    have hpt : (fun x => ψ x ^ 2 + ‖gradR3 ψ x‖ ^ 2) =
        fun x => ψ x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i ψ x ^ 2 := funext fun x => by
      rw [df_norm_gradR3_sq_eq]
    have hd0 : Continuous (fun x => dirDerivR b3 0 ψ x ^ 2) :=
      (df_continuous_dirDerivR hψ 0).pow 2
    have hd1 : Continuous (fun x => dirDerivR b3 1 ψ x ^ 2) :=
      (df_continuous_dirDerivR hψ 1).pow 2
    have hd2 : Continuous (fun x => dirDerivR b3 2 ψ x ^ 2) :=
      (df_continuous_dirDerivR hψ 2).pow 2
    have hd01 : Continuous (fun x =>
        dirDerivR b3 0 ψ x ^ 2 + dirDerivR b3 1 ψ x ^ 2) := hd0.add hd1
    have hcsum : Continuous (fun x =>
        dirDerivR b3 0 ψ x ^ 2 + dirDerivR b3 1 ψ x ^ 2 +
          dirDerivR b3 2 ψ x ^ 2) := hd01.add hd2
    have hpt3 : (fun x => ψ x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i ψ x ^ 2) =
        fun x => ψ x ^ 2 + (dirDerivR b3 0 ψ x ^ 2 +
          dirDerivR b3 1 ψ x ^ 2 + dirDerivR b3 2 ψ x ^ 2) :=
      funext fun _ => by rw [Fin.sum_univ_three]
    have hc0 : Continuous (fun x => ψ x ^ 2) := hψ.continuous.pow 2
    rw [hpt, hpt3, Fin.sum_univ_three,
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hc0)
        (integrableOn_boxSetND_of_continuousR b3 L hcsum),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd01)
        (integrableOn_boxSetND_of_continuousR b3 L hd2),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd0)
        (integrableOn_boxSetND_of_continuousR b3 L hd1)]
  have hsum_phi : ‖embH1 L hL φ hφ‖ ^ 2 =
      (∫ x in boxSetND b3 L, φ x ^ 2) +
      ∑ i : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2 := by
    rw [df_norm_embH1_sq_eq hL hφ]
    have hpt : (fun x => φ x ^ 2 + ‖gradR3 φ x‖ ^ 2) =
        fun x => φ x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i φ x ^ 2 := funext fun x => by
      rw [df_norm_gradR3_sq_eq]
    have hd0 : Continuous (fun x => dirDerivR b3 0 φ x ^ 2) :=
      (df_continuous_dirDerivR hφ 0).pow 2
    have hd1 : Continuous (fun x => dirDerivR b3 1 φ x ^ 2) :=
      (df_continuous_dirDerivR hφ 1).pow 2
    have hd2 : Continuous (fun x => dirDerivR b3 2 φ x ^ 2) :=
      (df_continuous_dirDerivR hφ 2).pow 2
    have hd01 : Continuous (fun x =>
        dirDerivR b3 0 φ x ^ 2 + dirDerivR b3 1 φ x ^ 2) := hd0.add hd1
    have hcsum : Continuous (fun x =>
        dirDerivR b3 0 φ x ^ 2 + dirDerivR b3 1 φ x ^ 2 +
          dirDerivR b3 2 φ x ^ 2) := hd01.add hd2
    have hpt3 : (fun x => φ x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i φ x ^ 2) =
        fun x => φ x ^ 2 + (dirDerivR b3 0 φ x ^ 2 +
          dirDerivR b3 1 φ x ^ 2 + dirDerivR b3 2 φ x ^ 2) :=
      funext fun _ => by rw [Fin.sum_univ_three]
    have hc0 : Continuous (fun x => φ x ^ 2) := hφ.continuous.pow 2
    rw [hpt, hpt3, Fin.sum_univ_three,
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hc0)
        (integrableOn_boxSetND_of_continuousR b3 L hcsum),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd01)
        (integrableOn_boxSetND_of_continuousR b3 L hd2),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd0)
        (integrableOn_boxSetND_of_continuousR b3 L hd1)]
  have hgrad_nn : ∀ i : Fin 3, 0 ≤ ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2 := fun _ =>
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hphi_nn : 0 ≤ ∫ x in boxSetND b3 L, φ x ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hC_sq : 2 * L + 2 * Real.pi ^ 2 / L ≤ (2 * L + 2 * Real.pi ^ 2 / L + 1) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ 2 * L + 2 * Real.pi ^ 2 / L by positivity]
  have hsq : ‖embH1 L hL ψ hψ‖ ^ 2 ≤
      ((2 * L + 2 * Real.pi ^ 2 / L + 1) * ‖embH1 L hL φ hφ‖) ^ 2 := by
    rw [mul_pow, hsum_psi, hsum_phi]
    have hstep : (∫ x in boxSetND b3 L, ψ x ^ 2) +
        ∑ i : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 i ψ x ^ 2 ≤
        (2 * L + 2 * Real.pi ^ 2 / L) *
          ((∫ x in boxSetND b3 L, φ x ^ 2) +
            ∑ i : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2) := by
      have hpiL_nn : 0 ≤ 2 * Real.pi ^ 2 / L := by positivity
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases j
      · have h0 : ∫ x in boxSetND b3 L, dirDerivR b3 0 ψ x ^ 2 ≤
            (2 * Real.pi ^ 2 / L) * ∫ x in boxSetND b3 L, φ x ^ 2 := hdj_bd
        have h1 := hdi_bd 1 (by decide)
        have h2 := hdi_bd 2 (by decide)
        nlinarith [hgrad_nn 0, hgrad_nn 1, hgrad_nn 2]
      · have h0 := hdi_bd 0 (by decide)
        have h1 : ∫ x in boxSetND b3 L, dirDerivR b3 1 ψ x ^ 2 ≤
            (2 * Real.pi ^ 2 / L) * ∫ x in boxSetND b3 L, φ x ^ 2 := hdj_bd
        have h2 := hdi_bd 2 (by decide)
        nlinarith [hgrad_nn 0, hgrad_nn 1, hgrad_nn 2]
      · have h0 := hdi_bd 0 (by decide)
        have h1 := hdi_bd 1 (by decide)
        have h2 : ∫ x in boxSetND b3 L, dirDerivR b3 2 ψ x ^ 2 ≤
            (2 * Real.pi ^ 2 / L) * ∫ x in boxSetND b3 L, φ x ^ 2 := hdj_bd
        nlinarith [hgrad_nn 0, hgrad_nn 1, hgrad_nn 2]
    exact hstep.trans (mul_le_mul_of_nonneg_right hC_sq
      (add_nonneg hphi_nn (Finset.sum_nonneg fun i _ => hgrad_nn i)))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `L²(Q_L)` bound for the zero-mean antiderivative `∫_{-L/2}^{x_j} (h - hbar_j)` of any
continuous function `h : R3 → ℝ`. -/
private lemma df_boxIntegral_antideriv_sq_le {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {h : R3 → ℝ} (hh : Continuous h) :
    ∫ x in boxSetND b3 L,
        (∫ t in (-L / 2)..(x j), (h (df_replaceCoord j x t) - df_avgCoord L j h x)) ^ 2 ≤
      4 * L ^ 2 * ∫ x in boxSetND b3 L, h x ^ 2 := by
  have ⟨havg_bd, hpart_bd⟩ := df_boxIntegral_avg_and_partial_sq_le hL j hh
  have havg_c : Continuous (df_avgCoord L j h) := df_continuous_avgCoord hL j hh
  have hpart_c : Continuous (fun x : R3 => ∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) := by
    have hrew : (fun x : R3 => ∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) =
        fun x => (x j + L / 2) * ∫ u in (0 : ℝ)..1,
          h (df_replaceCoord j x (-L / 2 + u * (x j + L / 2))) := by
      ext x
      by_cases hx : x j + L / 2 = 0
      · have hxj : x j = -L / 2 := by linarith
        rw [hx, zero_mul, hxj, intervalIntegral.integral_same]
      · have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (f := fun t => h (df_replaceCoord j x t)) (c := x j + L / 2) (d := -L / 2) hx
        have hmul : (x j + L / 2) * (∫ u in (0 : ℝ)..1,
            h (df_replaceCoord j x ((x j + L / 2) * u + (-L / 2)))) =
            ∫ t in ((x j + L / 2) * 0 + -L / 2)..((x j + L / 2) * 1 + -L / 2),
              h (df_replaceCoord j x t) := by
          rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
        have h0 : (x j + L / 2) * 0 + -L / 2 = -L / 2 := by ring
        have h1 : (x j + L / 2) * 1 + -L / 2 = x j := by ring
        rw [h0, h1] at hmul; rw [← hmul]; congr 1
        refine intervalIntegral.integral_congr fun u _ => by congr 2; ring
    rw [hrew]
    refine (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const).mul ?_)
    have hF : Continuous (fun p : R3 × ℝ =>
        h (df_replaceCoord j p.1 (-L / 2 + p.2 * (p.1 j + L / 2)))) :=
      hh.comp (by
        have hrew2 : (fun p : R3 × ℝ =>
            df_replaceCoord j p.1 (-L / 2 + p.2 * (p.1 j + L / 2))) =
            fun p => df_projDrop j p.1 + (-L / 2 + p.2 * (p.1 j + L / 2)) • b3 j :=
          funext fun p => df_replaceCoord_eq_affine j _ _
        rw [hrew2]
        exact ((df_projDrop j).continuous.comp continuous_fst).add
          ((continuous_const.add (continuous_snd.mul
            (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst).add
              continuous_const))).smul continuous_const))
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hF.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (Eventually.of_forall fun x =>
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        filter_upwards with u hu
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        exact hB (x, u) ⟨hx, ⟨hu.1.le, hu.2⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ =>
        (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hsplit : ∀ x : R3,
      (∫ t in (-L / 2)..(x j), (h (df_replaceCoord j x t) - df_avgCoord L j h x)) =
        (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) -
          (x j + L / 2) * df_avgCoord L j h x := fun x => by
    have hcx : Continuous (fun t : ℝ => h (df_replaceCoord j x t)) :=
      hh.comp (by
        change Continuous (fun t : ℝ => df_replaceCoord j x t)
        have hrew : (fun t : ℝ => df_replaceCoord j x t) = fun t => df_projDrop j x + t • b3 j :=
          funext fun t => df_replaceCoord_eq_affine j x t
        rw [hrew]; exact continuous_const.add (continuous_id.smul continuous_const))
    rw [intervalIntegral.integral_sub (hcx.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show x j - -L / 2 = x j + L / 2 by ring]
  have hpt : ∀ x ∈ boxSetND b3 L,
      (∫ t in (-L / 2)..(x j), (h (df_replaceCoord j x t) - df_avgCoord L j h x)) ^ 2 ≤
        2 * (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) ^ 2 +
          2 * L ^ 2 * df_avgCoord L j h x ^ 2 := fun x hx => by
    rw [hsplit x]
    have hxj : -L / 2 < x j ∧ x j ≤ L / 2 := by
      have := hx j; rwa [sl_inner_b3 j] at this
    have h0L : (x j + L / 2) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by linarith [hxj.1]) (by linarith [hxj.2]) 2
    have h1 : ((∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) -
        (x j + L / 2) * df_avgCoord L j h x) ^ 2 ≤
        2 * (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) ^ 2 +
          2 * ((x j + L / 2) ^ 2 * df_avgCoord L j h x ^ 2) := by
      nlinarith [sq_nonneg ((∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) +
        (x j + L / 2) * df_avgCoord L j h x)]
    have h2 : (x j + L / 2) ^ 2 * df_avgCoord L j h x ^ 2 ≤ L ^ 2 * df_avgCoord L j h x ^ 2 :=
      mul_le_mul_of_nonneg_right h0L (sq_nonneg _)
    linarith
  have hmono : ∫ x in boxSetND b3 L,
      (∫ t in (-L / 2)..(x j), (h (df_replaceCoord j x t) - df_avgCoord L j h x)) ^ 2 ≤
      ∫ x in boxSetND b3 L, (2 * (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) ^ 2 +
        2 * L ^ 2 * df_avgCoord L j h x ^ 2) := by
    refine setIntegral_mono_on ?_ ?_ (measurableSet_boxSetND b3 L) hpt
    · have hc_l : Continuous (fun x : R3 =>
          ((∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) -
            (x j + L / 2) * df_avgCoord L j h x) ^ 2) :=
        (hpart_c.sub (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const).mul
          havg_c)).pow 2
      exact (integrableOn_boxSetND_of_continuousR b3 L hc_l).congr_fun
        (fun x _ => by rw [hsplit x]) (measurableSet_boxSetND b3 L)
    · exact integrableOn_boxSetND_of_continuousR b3 L
        ((continuous_const.mul (hpart_c.pow 2)).add (continuous_const.mul (havg_c.pow 2)))
  refine hmono.trans ?_
  have hcp1 : Continuous (fun x => 2 * (∫ t in (-L / 2)..(x j), h (df_replaceCoord j x t)) ^ 2) :=
    continuous_const.mul (hpart_c.pow 2)
  have hcp2 : Continuous (fun x => 2 * L ^ 2 * df_avgCoord L j h x ^ 2) :=
    continuous_const.mul (havg_c.pow 2)
  rw [integral_add (integrableOn_boxSetND_of_continuousR b3 L hcp1)
      (integrableOn_boxSetND_of_continuousR b3 L hcp2),
    integral_const_mul, integral_const_mul]
  nlinarith [sq_nonneg L]

/-- `H¹(Q_L)` norm bound for the zero-mean antiderivative `df_antiderivZeroMean L j φ`. -/
private lemma df_norm_embH1_antideriv_le {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    let F := df_antiderivZeroMean L j φ
    have hF : ContDiff ℝ 1 F := (df_contDiff_antiderivZeroMean hL j hφ).1
    ‖embH1 L hL F hF‖ ≤ 2 * (L + 1) * ‖embH1 L hL φ hφ‖ := by
  intro F hF
  have ⟨_, hF_dj, hF_di⟩ := df_contDiff_antiderivZeroMean hL j hφ
  have hval_bd : ∫ x in boxSetND b3 L, F x ^ 2 ≤ 4 * L ^ 2 * ∫ x in boxSetND b3 L, φ x ^ 2 := by
    have heq : ∫ x in boxSetND b3 L, F x ^ 2 =
        ∫ x in boxSetND b3 L,
          (∫ t in (-L / 2)..(x j), (φ (df_replaceCoord j x t) - df_avgCoord L j φ x)) ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        dsimp only [F]; rw [df_antiderivZeroMean_eq_integral j hφ.continuous x]
    rw [heq]
    exact df_boxIntegral_antideriv_sq_le hL j hφ.continuous
  have hdj_bd : ∫ x in boxSetND b3 L, dirDerivR b3 j F x ^ 2 ≤
      4 * ∫ x in boxSetND b3 L, φ x ^ 2 := by
    have havg_c := df_continuous_avgCoord hL j hφ.continuous
    have hpt : ∀ x ∈ boxSetND b3 L, dirDerivR b3 j F x ^ 2 ≤
        2 * φ x ^ 2 + 2 * df_avgCoord L j φ x ^ 2 := fun x _ => by
      rw [hF_dj x]; nlinarith [sq_nonneg (φ x + df_avgCoord L j φ x)]
    have hcp1 : Continuous (fun x => 2 * φ x ^ 2) := continuous_const.mul (hφ.continuous.pow 2)
    have hcp2 : Continuous (fun x => 2 * df_avgCoord L j φ x ^ 2) :=
      continuous_const.mul (havg_c.pow 2)
    have hcp12 : Continuous (fun x => 2 * φ x ^ 2 + 2 * df_avgCoord L j φ x ^ 2) := hcp1.add hcp2
    have hF2_c : Continuous (fun x : R3 => dirDerivR b3 j F x ^ 2) :=
      (df_continuous_dirDerivR hF j).pow 2
    have h1 := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L hF2_c)
      (integrableOn_boxSetND_of_continuousR b3 L hcp12)
      (measurableSet_boxSetND b3 L) hpt
    rw [integral_add (integrableOn_boxSetND_of_continuousR b3 L hcp1)
        (integrableOn_boxSetND_of_continuousR b3 L hcp2),
      integral_const_mul, integral_const_mul] at h1
    linarith [(df_boxIntegral_avg_and_partial_sq_le hL j hφ.continuous).1]
  have hdi_bd : ∀ i : Fin 3, i ≠ j →
      ∫ x in boxSetND b3 L, dirDerivR b3 i F x ^ 2 ≤
        4 * L ^ 2 * ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2 := fun i hij => by
    have heq : ∫ x in boxSetND b3 L, dirDerivR b3 i F x ^ 2 =
        ∫ x in boxSetND b3 L,
          (∫ t in (-L / 2)..(x j), (dirDerivR b3 i φ (df_replaceCoord j x t) -
            df_avgCoord L j (dirDerivR b3 i φ) x)) ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hF_di i hij x]
    rw [heq]
    exact df_boxIntegral_antideriv_sq_le hL j (df_continuous_dirDerivR hφ i)
  have hsum_F : ‖embH1 L hL F hF‖ ^ 2 =
      (∫ x in boxSetND b3 L, F x ^ 2) +
      ∑ i : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 i F x ^ 2 := by
    rw [df_norm_embH1_sq_eq hL hF]
    have hpt : (fun x => F x ^ 2 + ‖gradR3 F x‖ ^ 2) =
        fun x => F x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i F x ^ 2 := funext fun x => by
      rw [df_norm_gradR3_sq_eq]
    have hd0 : Continuous (fun x => dirDerivR b3 0 F x ^ 2) :=
      (df_continuous_dirDerivR hF 0).pow 2
    have hd1 : Continuous (fun x => dirDerivR b3 1 F x ^ 2) :=
      (df_continuous_dirDerivR hF 1).pow 2
    have hd2 : Continuous (fun x => dirDerivR b3 2 F x ^ 2) :=
      (df_continuous_dirDerivR hF 2).pow 2
    have hd01 : Continuous (fun x =>
        dirDerivR b3 0 F x ^ 2 + dirDerivR b3 1 F x ^ 2) := hd0.add hd1
    have hcsum : Continuous (fun x =>
        dirDerivR b3 0 F x ^ 2 + dirDerivR b3 1 F x ^ 2 +
          dirDerivR b3 2 F x ^ 2) := hd01.add hd2
    have hpt3 : (fun x => F x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i F x ^ 2) =
        fun x => F x ^ 2 + (dirDerivR b3 0 F x ^ 2 +
          dirDerivR b3 1 F x ^ 2 + dirDerivR b3 2 F x ^ 2) :=
      funext fun _ => by rw [Fin.sum_univ_three]
    have hc0 : Continuous (fun x => F x ^ 2) := hF.continuous.pow 2
    rw [hpt, hpt3, Fin.sum_univ_three,
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hc0)
        (integrableOn_boxSetND_of_continuousR b3 L hcsum),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd01)
        (integrableOn_boxSetND_of_continuousR b3 L hd2),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd0)
        (integrableOn_boxSetND_of_continuousR b3 L hd1)]
  have hsum_phi : ‖embH1 L hL φ hφ‖ ^ 2 =
      (∫ x in boxSetND b3 L, φ x ^ 2) +
      ∑ i : Fin 3, ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2 := by
    rw [df_norm_embH1_sq_eq hL hφ]
    have hpt : (fun x => φ x ^ 2 + ‖gradR3 φ x‖ ^ 2) =
        fun x => φ x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i φ x ^ 2 := funext fun x => by
      rw [df_norm_gradR3_sq_eq]
    have hd0 : Continuous (fun x => dirDerivR b3 0 φ x ^ 2) :=
      (df_continuous_dirDerivR hφ 0).pow 2
    have hd1 : Continuous (fun x => dirDerivR b3 1 φ x ^ 2) :=
      (df_continuous_dirDerivR hφ 1).pow 2
    have hd2 : Continuous (fun x => dirDerivR b3 2 φ x ^ 2) :=
      (df_continuous_dirDerivR hφ 2).pow 2
    have hd01 : Continuous (fun x =>
        dirDerivR b3 0 φ x ^ 2 + dirDerivR b3 1 φ x ^ 2) := hd0.add hd1
    have hcsum : Continuous (fun x =>
        dirDerivR b3 0 φ x ^ 2 + dirDerivR b3 1 φ x ^ 2 +
          dirDerivR b3 2 φ x ^ 2) := hd01.add hd2
    have hpt3 : (fun x => φ x ^ 2 + ∑ i : Fin 3, dirDerivR b3 i φ x ^ 2) =
        fun x => φ x ^ 2 + (dirDerivR b3 0 φ x ^ 2 +
          dirDerivR b3 1 φ x ^ 2 + dirDerivR b3 2 φ x ^ 2) :=
      funext fun _ => by rw [Fin.sum_univ_three]
    have hc0 : Continuous (fun x => φ x ^ 2) := hφ.continuous.pow 2
    rw [hpt, hpt3, Fin.sum_univ_three,
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hc0)
        (integrableOn_boxSetND_of_continuousR b3 L hcsum),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd01)
        (integrableOn_boxSetND_of_continuousR b3 L hd2),
      integral_add (integrableOn_boxSetND_of_continuousR b3 L hd0)
        (integrableOn_boxSetND_of_continuousR b3 L hd1)]
  have hgrad_nn : ∀ i : Fin 3, 0 ≤ ∫ x in boxSetND b3 L, dirDerivR b3 i φ x ^ 2 := fun _ =>
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hphi_nn : 0 ≤ ∫ x in boxSetND b3 L, φ x ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hsq : ‖embH1 L hL F hF‖ ^ 2 ≤ (2 * (L + 1) * ‖embH1 L hL φ hφ‖) ^ 2 := by
    rw [mul_pow, hsum_F, hsum_phi, Fin.sum_univ_three, Fin.sum_univ_three]
    have h4L : 4 * L ^ 2 + 4 ≤ (2 * (L + 1)) ^ 2 := by nlinarith
    have h4L2 : 4 * L ^ 2 ≤ (2 * (L + 1)) ^ 2 := by nlinarith
    fin_cases j
    · have h0 : ∫ x in boxSetND b3 L, dirDerivR b3 0 F x ^ 2 ≤
          4 * ∫ x in boxSetND b3 L, φ x ^ 2 := hdj_bd
      have h1 := hdi_bd 1 (by decide)
      have h2 := hdi_bd 2 (by decide)
      nlinarith [hgrad_nn 0, hgrad_nn 1, hgrad_nn 2]
    · have h0 := hdi_bd 0 (by decide)
      have h1 : ∫ x in boxSetND b3 L, dirDerivR b3 1 F x ^ 2 ≤
          4 * ∫ x in boxSetND b3 L, φ x ^ 2 := hdj_bd
      have h2 := hdi_bd 2 (by decide)
      nlinarith [hgrad_nn 0, hgrad_nn 1, hgrad_nn 2]
    · have h0 := hdi_bd 0 (by decide)
      have h1 := hdi_bd 1 (by decide)
      have h2 : ∫ x in boxSetND b3 L, dirDerivR b3 2 F x ^ 2 ≤
          4 * ∫ x in boxSetND b3 L, φ x ^ 2 := hdj_bd
      nlinarith [hgrad_nn 0, hgrad_nn 1, hgrad_nn 2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Zero-New-Basis Tangential Pairing Identity:**
Splits `∫_{Q_L} W φ` cleanly into a sine-weighted `j`-average pairing against
`ψ_j = L * φbar_j * s_0(x_j)` minus a pairing of `∂_j W` against the zero-mean antiderivative
`F_j = df_antiderivZeroMean L j φ`. Requires ONLY `ContDiff ℝ 1 W`! -/
private lemma df_boxIntegral_tangential_split {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {W φ : R3 → ℝ} (hW : ContDiff ℝ 1 W) (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    ∫ x in boxSetND b3 L, W x * φ x =
      (∫ x in boxSetND b3 L,
        (df_avgCoord L j W x * dirSine1D L 0 (x j)) *
          (L * df_avgCoord L j φ x * dirSine1D L 0 (x j))) -
      ∫ x in boxSetND b3 L, dirDerivR b3 j W x * df_antiderivZeroMean L j φ x := by
  have ⟨hF_cd, hF_dj, _⟩ := df_contDiff_antiderivZeroMean hL j hφ
  have hF_bdry := df_vanishesBoxBdry_antiderivZeroMean hL j hφ.continuous hφ_bdry
  have havgφ_c := df_continuous_avgCoord hL j hφ.continuous
  have havgW_c := df_continuous_avgCoord hL j hW.continuous
  have hs0_c : Continuous (fun x : R3 => dirSine1D L 0 (x j)) :=
    (dirSine1D_contDiff L 0).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hcWavg : Continuous (fun x => W x * df_avgCoord L j φ x) := hW.continuous.mul havgφ_c
  have hcWdF : Continuous (fun x => W x * dirDerivR b3 j (df_antiderivZeroMean L j φ) x) :=
    hW.continuous.mul (df_continuous_dirDerivR hF_cd j)
  have hcR : Continuous (fun x =>
      (df_avgCoord L j W x * dirSine1D L 0 (x j)) *
        (L * df_avgCoord L j φ x * dirSine1D L 0 (x j))) :=
    (havgW_c.mul hs0_c).mul ((continuous_const.mul havgφ_c).mul hs0_c)
  have h1 : ∫ x in boxSetND b3 L, W x * φ x =
      (∫ x in boxSetND b3 L, W x * df_avgCoord L j φ x) +
      ∫ x in boxSetND b3 L, W x * dirDerivR b3 j (df_antiderivZeroMean L j φ) x := by
    rw [← integral_add (integrableOn_boxSetND_of_continuousR b3 L hcWavg)
      (integrableOn_boxSetND_of_continuousR b3 L hcWdF)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hF_dj x]; ring
  have hibp := df_box_ibp_dirDerivR hL j hW hF_cd hF_bdry
  have havg_eq : ∫ x in boxSetND b3 L, W x * df_avgCoord L j φ x =
      ∫ x in boxSetND b3 L,
        (df_avgCoord L j W x * dirSine1D L 0 (x j)) *
          (L * df_avgCoord L j φ x * dirSine1D L 0 (x j)) := by
    rw [df_integral_boxSetND_eq_iterated hL j hcWavg, df_integral_boxSetND_eq_iterated hL j hcR]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    have hrep_bp : ∀ (u t : ℝ),
        df_replaceCoord j (boxPoint b3 j u y) t = boxPoint b3 j t y := fun u t => by
      ext m
      by_cases hm : m = j
      · subst hm; rw [df_replaceCoord_apply_same]
        simpa [b3, EuclideanSpace.inner_single_left] using (boxPoint_inner_same b3 m t y).symm
      · rw [df_replaceCoord_apply_ne hm]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm
        have h1' : (boxPoint b3 j u y) (j.succAbove k) = y k := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 j u y k
        have h2' : (boxPoint b3 j t y) (j.succAbove k) = y k := by
          simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_succAbove b3 j t y k
        rw [h1', h2']
    set cW : ℝ := (1 / L) * ∫ t in (-L / 2)..(L / 2), W (boxPoint b3 j t y)
    set cφ : ℝ := (1 / L) * ∫ t in (-L / 2)..(L / 2), φ (boxPoint b3 j t y)
    have havgW_u : ∀ u, df_avgCoord L j W (boxPoint b3 j u y) = cW := fun u => by
      unfold df_avgCoord; dsimp only [cW]; congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [hrep_bp u t]
    have havgφ_u : ∀ u, df_avgCoord L j φ (boxPoint b3 j u y) = cφ := fun u => by
      unfold df_avgCoord; dsimp only [cφ]; congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [hrep_bp u t]
    have hcoord_u : ∀ u, (boxPoint b3 j u y) j = u := fun u => by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 j u y
    have hL_side : ∫ u in (-L / 2)..(L / 2), W (boxPoint b3 j u y) *
        df_avgCoord L j φ (boxPoint b3 j u y) = L * cW * cφ := by
      simp_rw [havgφ_u, intervalIntegral.integral_mul_const]
      dsimp only [cW]; field_simp [hL.ne']
    have hR_side : ∫ u in (-L / 2)..(L / 2),
        (df_avgCoord L j W (boxPoint b3 j u y) * dirSine1D L 0 ((boxPoint b3 j u y) j)) *
          (L * df_avgCoord L j φ (boxPoint b3 j u y) * dirSine1D L 0 ((boxPoint b3 j u y) j)) =
        L * cW * cφ := by
      simp_rw [havgW_u, havgφ_u, hcoord_u]
      have hrew : (fun u : ℝ => (cW * dirSine1D L 0 u) * (L * cφ * dirSine1D L 0 u)) =
          fun u => (L * cW * cφ) * (dirSine1D L 0 u * dirSine1D L 0 u) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_dirSine1D_mul hL 0 0]
      simp
    rw [hL_side, hR_side]
  linarith

/-- Exact Laplace moment evaluation for `df_avgCoord L 1 W * s_0(x 1)`: vanishes for `p ≠ 0`,
and equals `(1 / L) ∫ W e^{r(x 0 + L/2)} s_q(x 2)` for `p = 0`. -/
private lemma df_avgCoord_s0_laplace_moment_eq_1 {L r : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : Continuous W) (p q : ℕ) :
    ∫ x in boxSetND b3 L,
        (df_avgCoord L 1 W x * dirSine1D L 0 (x 1)) * Real.exp (r * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2) =
      if p = 0 then (1 / L) * ∫ x in boxSetND b3 L,
        W x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L q (x 2)
      else 0 := by
  have havgW_c := df_continuous_avgCoord hL 1 hW
  have hexp_c : Continuous (fun x : R3 => Real.exp (r * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hs0_c : Continuous (fun x : R3 => dirSine1D L 0 (x 1)) :=
    (dirSine1D_contDiff L 0).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hsp_c : Continuous (fun x : R3 => dirSine1D L p (x 1)) :=
    (dirSine1D_contDiff L p).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hsq_c : Continuous (fun x : R3 => dirSine1D L q (x 2)) :=
    (dirSine1D_contDiff L q).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hc_lhs : Continuous (fun x : R3 =>
      (df_avgCoord L 1 W x * dirSine1D L 0 (x 1)) * Real.exp (r * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)) :=
    (((havgW_c.mul hs0_c).mul hexp_c).mul hsp_c).mul hsq_c
  rw [df_integral_boxSetND_eq_iterated hL 1 hc_lhs]
  have hbp_eq : ∀ (y : Fin 2 → ℝ) (u : ℝ),
      (boxPoint b3 1 u y) 0 = y 0 ∧ (boxPoint b3 1 u y) 1 = u ∧ (boxPoint b3 1 u y) 2 = y 1 := by
    intro y u
    refine ⟨?_, ?_, ?_⟩
    · simpa [b3, EuclideanSpace.inner_single_left] using
        boxPoint_inner_succAbove b3 (1 : Fin 3) u y (0 : Fin 2)
    · simpa [b3, EuclideanSpace.inner_single_left] using
        boxPoint_inner_same b3 (1 : Fin 3) u y
    · simpa [b3, EuclideanSpace.inner_single_left] using
        boxPoint_inner_succAbove b3 (1 : Fin 3) u y (1 : Fin 2)
  have hrep_bp : ∀ (y : Fin 2 → ℝ) (u t : ℝ),
      df_replaceCoord 1 (boxPoint b3 1 u y) t = boxPoint b3 1 t y := fun y u t => by
    ext m
    match m with
    | 0 => rw [df_replaceCoord_apply_ne (by decide : (0 : Fin 3) ≠ 1),
        (hbp_eq y u).1, (hbp_eq y t).1]
    | 1 => rw [df_replaceCoord_apply_same, (hbp_eq y t).2.1]
    | 2 => rw [df_replaceCoord_apply_ne (by decide : (2 : Fin 3) ≠ 1),
        (hbp_eq y u).2.2, (hbp_eq y t).2.2]
  have hinner : ∀ y : Fin 2 → ℝ,
      ∫ u in (-L / 2)..(L / 2),
          (df_avgCoord L 1 W (boxPoint b3 1 u y) * dirSine1D L 0 ((boxPoint b3 1 u y) 1)) *
            Real.exp (r * ((boxPoint b3 1 u y) 0 + L / 2)) *
            dirSine1D L p ((boxPoint b3 1 u y) 1) *
            dirSine1D L q ((boxPoint b3 1 u y) 2) =
        if p = 0 then (1 / L) * ∫ u in (-L / 2)..(L / 2),
          W (boxPoint b3 1 u y) * Real.exp (r * ((boxPoint b3 1 u y) 0 + L / 2)) *
            dirSine1D L q ((boxPoint b3 1 u y) 2)
        else 0 := fun y => by
    set cW : ℝ := (1 / L) * ∫ t in (-L / 2)..(L / 2), W (boxPoint b3 1 t y)
    have havgW_u : ∀ u, df_avgCoord L 1 W (boxPoint b3 1 u y) = cW := fun u => by
      unfold df_avgCoord; dsimp only [cW]; congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [hrep_bp y u t]
    have hrew : (fun u : ℝ =>
        (df_avgCoord L 1 W (boxPoint b3 1 u y) * dirSine1D L 0 ((boxPoint b3 1 u y) 1)) *
          Real.exp (r * ((boxPoint b3 1 u y) 0 + L / 2)) *
          dirSine1D L p ((boxPoint b3 1 u y) 1) *
          dirSine1D L q ((boxPoint b3 1 u y) 2)) =
        fun u => (cW * Real.exp (r * (y 0 + L / 2)) * dirSine1D L q (y 1)) *
          (dirSine1D L 0 u * dirSine1D L p u) := funext fun u => by
      rw [havgW_u u, (hbp_eq y u).1, (hbp_eq y u).2.1, (hbp_eq y u).2.2]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_dirSine1D_mul hL 0 p]
    by_cases hp : p = 0
    · subst hp; simp only [↓reduceIte, mul_one]
      have hrew2 : (fun u : ℝ =>
          W (boxPoint b3 1 u y) * Real.exp (r * ((boxPoint b3 1 u y) 0 + L / 2)) *
            dirSine1D L q ((boxPoint b3 1 u y) 2)) =
          fun u => W (boxPoint b3 1 u y) * (Real.exp (r * (y 0 + L / 2)) * dirSine1D L q (y 1)) :=
        funext fun u => by rw [(hbp_eq y u).1, (hbp_eq y u).2.2]; ring
      rw [hrew2, intervalIntegral.integral_mul_const]; dsimp only [cW]; ring
    · have h0p : (0 : ℕ) ≠ p := Ne.symm hp
      simp [hp, h0p]
  simp_rw [hinner]
  by_cases hp : p = 0
  · subst hp; simp only [↓reduceIte, integral_const_mul]
    have hc_rhs : Continuous (fun x : R3 =>
        W x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L q (x 2)) := (hW.mul hexp_c).mul hsq_c
    rw [df_integral_boxSetND_eq_iterated hL 1 hc_rhs]
  · simp [hp]

/-- Exact Laplace moment evaluation for `df_avgCoord L 2 W * s_0(x 2)`: vanishes for `q ≠ 0`,
and equals `(1 / L) ∫ W e^{r(x 0 + L/2)} s_p(x 1)` for `q = 0`. -/
private lemma df_avgCoord_s0_laplace_moment_eq_2 {L r : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : Continuous W) (p q : ℕ) :
    ∫ x in boxSetND b3 L,
        (df_avgCoord L 2 W x * dirSine1D L 0 (x 2)) * Real.exp (r * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2) =
      if q = 0 then (1 / L) * ∫ x in boxSetND b3 L,
        W x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1)
      else 0 := by
  have havgW_c := df_continuous_avgCoord hL 2 hW
  have hexp_c : Continuous (fun x : R3 => Real.exp (r * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hs0_c : Continuous (fun x : R3 => dirSine1D L 0 (x 2)) :=
    (dirSine1D_contDiff L 0).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hsp_c : Continuous (fun x : R3 => dirSine1D L p (x 1)) :=
    (dirSine1D_contDiff L p).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hsq_c : Continuous (fun x : R3 => dirSine1D L q (x 2)) :=
    (dirSine1D_contDiff L q).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hc_lhs : Continuous (fun x : R3 =>
      (df_avgCoord L 2 W x * dirSine1D L 0 (x 2)) * Real.exp (r * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2)) :=
    (((havgW_c.mul hs0_c).mul hexp_c).mul hsp_c).mul hsq_c
  rw [df_integral_boxSetND_eq_iterated hL 2 hc_lhs]
  have hbp_eq : ∀ (y : Fin 2 → ℝ) (u : ℝ),
      (boxPoint b3 2 u y) 0 = y 0 ∧ (boxPoint b3 2 u y) 1 = y 1 ∧ (boxPoint b3 2 u y) 2 = u := by
    intro y u
    refine ⟨?_, ?_, ?_⟩
    · simpa [b3, EuclideanSpace.inner_single_left] using
        boxPoint_inner_succAbove b3 (2 : Fin 3) u y (0 : Fin 2)
    · have hsa : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
      have h := boxPoint_inner_succAbove b3 (2 : Fin 3) u y (1 : Fin 2)
      rw [hsa] at h; simpa [b3, EuclideanSpace.inner_single_left] using h
    · simpa [b3, EuclideanSpace.inner_single_left] using
        boxPoint_inner_same b3 (2 : Fin 3) u y
  have hrep_bp : ∀ (y : Fin 2 → ℝ) (u t : ℝ),
      df_replaceCoord 2 (boxPoint b3 2 u y) t = boxPoint b3 2 t y := fun y u t => by
    ext m
    match m with
    | 0 => rw [df_replaceCoord_apply_ne (by decide : (0 : Fin 3) ≠ 2),
        (hbp_eq y u).1, (hbp_eq y t).1]
    | 1 => rw [df_replaceCoord_apply_ne (by decide : (1 : Fin 3) ≠ 2),
        (hbp_eq y u).2.1, (hbp_eq y t).2.1]
    | 2 => rw [df_replaceCoord_apply_same, (hbp_eq y t).2.2]
  have hinner : ∀ y : Fin 2 → ℝ,
      ∫ u in (-L / 2)..(L / 2),
          (df_avgCoord L 2 W (boxPoint b3 2 u y) * dirSine1D L 0 ((boxPoint b3 2 u y) 2)) *
            Real.exp (r * ((boxPoint b3 2 u y) 0 + L / 2)) *
            dirSine1D L p ((boxPoint b3 2 u y) 1) *
            dirSine1D L q ((boxPoint b3 2 u y) 2) =
        if q = 0 then (1 / L) * ∫ u in (-L / 2)..(L / 2),
          W (boxPoint b3 2 u y) * Real.exp (r * ((boxPoint b3 2 u y) 0 + L / 2)) *
            dirSine1D L p ((boxPoint b3 2 u y) 1)
        else 0 := fun y => by
    set cW : ℝ := (1 / L) * ∫ t in (-L / 2)..(L / 2), W (boxPoint b3 2 t y)
    have havgW_u : ∀ u, df_avgCoord L 2 W (boxPoint b3 2 u y) = cW := fun u => by
      unfold df_avgCoord; dsimp only [cW]; congr 1
      exact intervalIntegral.integral_congr fun t _ => by rw [hrep_bp y u t]
    have hrew : (fun u : ℝ =>
        (df_avgCoord L 2 W (boxPoint b3 2 u y) * dirSine1D L 0 ((boxPoint b3 2 u y) 2)) *
          Real.exp (r * ((boxPoint b3 2 u y) 0 + L / 2)) *
          dirSine1D L p ((boxPoint b3 2 u y) 1) *
          dirSine1D L q ((boxPoint b3 2 u y) 2)) =
        fun u => (cW * Real.exp (r * (y 0 + L / 2)) * dirSine1D L p (y 1)) *
          (dirSine1D L 0 u * dirSine1D L q u) := funext fun u => by
      rw [havgW_u u, (hbp_eq y u).1, (hbp_eq y u).2.1, (hbp_eq y u).2.2]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_dirSine1D_mul hL 0 q]
    by_cases hq : q = 0
    · subst hq; simp only [↓reduceIte, mul_one]
      have hrew2 : (fun u : ℝ =>
          W (boxPoint b3 2 u y) * Real.exp (r * ((boxPoint b3 2 u y) 0 + L / 2)) *
            dirSine1D L p ((boxPoint b3 2 u y) 1)) =
          fun u => W (boxPoint b3 2 u y) * (Real.exp (r * (y 0 + L / 2)) * dirSine1D L p (y 1)) :=
        funext fun u => by rw [(hbp_eq y u).1, (hbp_eq y u).2.1]; ring
      rw [hrew2, intervalIntegral.integral_mul_const]; dsimp only [cW]; ring
    · have h0q : (0 : ℕ) ≠ q := Ne.symm hq
      simp [hq, h0q]
  simp_rw [hinner]
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte, integral_const_mul]
    have hc_rhs : Continuous (fun x : R3 =>
        W x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1)) := (hW.mul hexp_c).mul hsp_c
    rw [df_integral_boxSetND_eq_iterated hL 2 hc_rhs]
  · simp [hq]

/-- Exact 1D integration by parts converting a sine Laplace moment of `∂_1 W` into the cosine
moment `M₁` of `W`: requires ONLY `ContDiff ℝ 1 W`. -/
private lemma df_deriv_laplace_moment_eq_1 {L r : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W) (p q : ℕ) :
    ∫ x in boxSetND b3 L, dirDerivR b3 1 W x * Real.exp (r * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2) =
      -(Real.pi * ((p : ℝ) + 1) / L) * ∫ x in boxSetND b3 L,
        W x * Real.exp (r * (x 0 + L / 2)) * dirCos1D L p (x 1) * dirSine1D L q (x 2) := by
  have hexp_c : Continuous (fun x : R3 => Real.exp (r * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hsp_c : Continuous (fun x : R3 => dirSine1D L p (x 1)) :=
    (dirSine1D_contDiff L p).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hcp_c : Continuous (fun x : R3 => dirCos1D L p (x 1)) :=
    (contDiff_dirCos1D L p).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hsq_c : Continuous (fun x : R3 => dirSine1D L q (x 2)) :=
    (dirSine1D_contDiff L q).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hc_lhs : Continuous (fun x : R3 => dirDerivR b3 1 W x * Real.exp (r * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) :=
    (((df_continuous_dirDerivR hW 1).mul hexp_c).mul hsp_c).mul hsq_c
  have hc_rhs : Continuous (fun x : R3 => W x * Real.exp (r * (x 0 + L / 2)) *
      dirCos1D L p (x 1) * dirSine1D L q (x 2)) :=
    ((hW.continuous.mul hexp_c).mul hcp_c).mul hsq_c
  rw [df_integral_boxSetND_eq_iterated hL 1 hc_lhs,
    df_integral_boxSetND_eq_iterated hL 1 hc_rhs, ← integral_const_mul]
  have hs_pos : dirSine1D L p (L / 2) = 0 := by
    unfold dirSine1D
    rw [show L / 2 + L / 2 = L by ring,
      show Real.pi * ((p : ℝ) + 1) * L / L = ((p + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; field_simp [hL.ne'],
      Real.sin_nat_mul_pi, mul_zero]
  have hs_neg : dirSine1D L p (-L / 2) = 0 := by
    unfold dirSine1D; rw [show -L / 2 + L / 2 = 0 by ring]; simp
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hbp0 : ∀ u, (boxPoint b3 1 u y) 0 = y 0 := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 (1 : Fin 3) u y (0 : Fin 2)
  have hbp1 : ∀ u, (boxPoint b3 1 u y) 1 = u := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 (1 : Fin 3) u y
  have hbp2 : ∀ u, (boxPoint b3 1 u y) 2 = y 1 := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 (1 : Fin 3) u y (1 : Fin 2)
  have hhd : ∀ u ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t : ℝ => W (boxPoint b3 1 t y) * dirSine1D L p t)
        (dirDerivR b3 1 W (boxPoint b3 1 u y) * dirSine1D L p u +
          W (boxPoint b3 1 u y) * ((Real.pi * ((p : ℝ) + 1) / L) * dirCos1D L p u)) u :=
    fun u _ => (df_hasDerivAt_boxPoint hW 1 y u).mul (hasDerivAt_dirSine1D L p u)
  have hc1 : Continuous (fun u : ℝ => dirDerivR b3 1 W (boxPoint b3 1 u y) * dirSine1D L p u) :=
    ((df_continuous_dirDerivR hW 1).comp (df_continuous_boxPoint_coord 1 y)).mul
      (dirSine1D_contDiff L p).continuous
  have hc2 : Continuous (fun u : ℝ =>
      W (boxPoint b3 1 u y) * ((Real.pi * ((p : ℝ) + 1) / L) * dirCos1D L p u)) :=
    (hW.continuous.comp (df_continuous_boxPoint_coord 1 y)).mul
      (continuous_const.mul (contDiff_dirCos1D L p).continuous)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    ((hc1.add hc2).intervalIntegrable (-L / 2) (L / 2))
  rw [hs_pos, hs_neg, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
  have hibp1 : ∫ u in (-L / 2)..(L / 2), dirDerivR b3 1 W (boxPoint b3 1 u y) * dirSine1D L p u =
      -(Real.pi * ((p : ℝ) + 1) / L) *
        ∫ u in (-L / 2)..(L / 2), W (boxPoint b3 1 u y) * dirCos1D L p u := by
    have hpull : ∫ u in (-L / 2)..(L / 2),
        W (boxPoint b3 1 u y) * ((Real.pi * ((p : ℝ) + 1) / L) * dirCos1D L p u) =
        (Real.pi * ((p : ℝ) + 1) / L) *
          ∫ u in (-L / 2)..(L / 2), W (boxPoint b3 1 u y) * dirCos1D L p u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    linarith
  have hL_rew : (fun u : ℝ =>
      dirDerivR b3 1 W (boxPoint b3 1 u y) * Real.exp (r * ((boxPoint b3 1 u y) 0 + L / 2)) *
        dirSine1D L p ((boxPoint b3 1 u y) 1) * dirSine1D L q ((boxPoint b3 1 u y) 2)) =
      fun u => (Real.exp (r * (y 0 + L / 2)) * dirSine1D L q (y 1)) *
        (dirDerivR b3 1 W (boxPoint b3 1 u y) * dirSine1D L p u) := funext fun u => by
    rw [hbp0 u, hbp1 u, hbp2 u]; ring
  have hR_rew : (fun u : ℝ =>
      W (boxPoint b3 1 u y) * Real.exp (r * ((boxPoint b3 1 u y) 0 + L / 2)) *
        dirCos1D L p ((boxPoint b3 1 u y) 1) * dirSine1D L q ((boxPoint b3 1 u y) 2)) =
      fun u => (Real.exp (r * (y 0 + L / 2)) * dirSine1D L q (y 1)) *
        (W (boxPoint b3 1 u y) * dirCos1D L p u) := funext fun u => by
    rw [hbp0 u, hbp1 u, hbp2 u]; ring
  rw [hL_rew, hR_rew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hibp1]
  ring

/-- Exact 1D integration by parts converting a sine Laplace moment of `∂_2 W` into the cosine
moment `M₂` of `W`: requires ONLY `ContDiff ℝ 1 W`. -/
private lemma df_deriv_laplace_moment_eq_2 {L r : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W) (p q : ℕ) :
    ∫ x in boxSetND b3 L, dirDerivR b3 2 W x * Real.exp (r * (x 0 + L / 2)) *
        dirSine1D L p (x 1) * dirSine1D L q (x 2) =
      -(Real.pi * ((q : ℝ) + 1) / L) * ∫ x in boxSetND b3 L,
        W x * Real.exp (r * (x 0 + L / 2)) * dirSine1D L p (x 1) * dirCos1D L q (x 2) := by
  have hexp_c : Continuous (fun x : R3 => Real.exp (r * (x 0 + L / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.add continuous_const))
  have hsp_c : Continuous (fun x : R3 => dirSine1D L p (x 1)) :=
    (dirSine1D_contDiff L p).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hsq_c : Continuous (fun x : R3 => dirSine1D L q (x 2)) :=
    (dirSine1D_contDiff L q).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hcq_c : Continuous (fun x : R3 => dirCos1D L q (x 2)) :=
    (contDiff_dirCos1D L q).continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hc_lhs : Continuous (fun x : R3 => dirDerivR b3 2 W x * Real.exp (r * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirSine1D L q (x 2)) :=
    (((df_continuous_dirDerivR hW 2).mul hexp_c).mul hsp_c).mul hsq_c
  have hc_rhs : Continuous (fun x : R3 => W x * Real.exp (r * (x 0 + L / 2)) *
      dirSine1D L p (x 1) * dirCos1D L q (x 2)) :=
    ((hW.continuous.mul hexp_c).mul hsp_c).mul hcq_c
  rw [df_integral_boxSetND_eq_iterated hL 2 hc_lhs,
    df_integral_boxSetND_eq_iterated hL 2 hc_rhs, ← integral_const_mul]
  have hs_pos : dirSine1D L q (L / 2) = 0 := by
    unfold dirSine1D
    rw [show L / 2 + L / 2 = L by ring,
      show Real.pi * ((q : ℝ) + 1) * L / L = ((q + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; field_simp [hL.ne'],
      Real.sin_nat_mul_pi, mul_zero]
  have hs_neg : dirSine1D L q (-L / 2) = 0 := by
    unfold dirSine1D; rw [show -L / 2 + L / 2 = 0 by ring]; simp
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hbp0 : ∀ u, (boxPoint b3 2 u y) 0 = y 0 := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using
      boxPoint_inner_succAbove b3 (2 : Fin 3) u y (0 : Fin 2)
  have hbp1 : ∀ u, (boxPoint b3 2 u y) 1 = y 1 := fun u => by
    have hsa : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
    have h := boxPoint_inner_succAbove b3 (2 : Fin 3) u y (1 : Fin 2)
    rw [hsa] at h; simpa [b3, EuclideanSpace.inner_single_left] using h
  have hbp2 : ∀ u, (boxPoint b3 2 u y) 2 = u := fun u => by
    simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 (2 : Fin 3) u y
  have hhd : ∀ u ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun t : ℝ => W (boxPoint b3 2 t y) * dirSine1D L q t)
        (dirDerivR b3 2 W (boxPoint b3 2 u y) * dirSine1D L q u +
          W (boxPoint b3 2 u y) * ((Real.pi * ((q : ℝ) + 1) / L) * dirCos1D L q u)) u :=
    fun u _ => (df_hasDerivAt_boxPoint hW 2 y u).mul (hasDerivAt_dirSine1D L q u)
  have hc1 : Continuous (fun u : ℝ => dirDerivR b3 2 W (boxPoint b3 2 u y) * dirSine1D L q u) :=
    ((df_continuous_dirDerivR hW 2).comp (df_continuous_boxPoint_coord 2 y)).mul
      (dirSine1D_contDiff L q).continuous
  have hc2 : Continuous (fun u : ℝ =>
      W (boxPoint b3 2 u y) * ((Real.pi * ((q : ℝ) + 1) / L) * dirCos1D L q u)) :=
    (hW.continuous.comp (df_continuous_boxPoint_coord 2 y)).mul
      (continuous_const.mul (contDiff_dirCos1D L q).continuous)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    ((hc1.add hc2).intervalIntegrable (-L / 2) (L / 2))
  rw [hs_pos, hs_neg, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
  have hibp2 : ∫ u in (-L / 2)..(L / 2), dirDerivR b3 2 W (boxPoint b3 2 u y) * dirSine1D L q u =
      -(Real.pi * ((q : ℝ) + 1) / L) *
        ∫ u in (-L / 2)..(L / 2), W (boxPoint b3 2 u y) * dirCos1D L q u := by
    have hpull : ∫ u in (-L / 2)..(L / 2),
        W (boxPoint b3 2 u y) * ((Real.pi * ((q : ℝ) + 1) / L) * dirCos1D L q u) =
        (Real.pi * ((q : ℝ) + 1) / L) *
          ∫ u in (-L / 2)..(L / 2), W (boxPoint b3 2 u y) * dirCos1D L q u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    linarith
  have hL_rew : (fun u : ℝ =>
      dirDerivR b3 2 W (boxPoint b3 2 u y) * Real.exp (r * ((boxPoint b3 2 u y) 0 + L / 2)) *
        dirSine1D L p ((boxPoint b3 2 u y) 1) * dirSine1D L q ((boxPoint b3 2 u y) 2)) =
      fun u => (Real.exp (r * (y 0 + L / 2)) * dirSine1D L p (y 1)) *
        (dirDerivR b3 2 W (boxPoint b3 2 u y) * dirSine1D L q u) := funext fun u => by
    rw [hbp0 u, hbp1 u, hbp2 u]; ring
  have hR_rew : (fun u : ℝ =>
      W (boxPoint b3 2 u y) * Real.exp (r * ((boxPoint b3 2 u y) 0 + L / 2)) *
        dirSine1D L p ((boxPoint b3 2 u y) 1) * dirCos1D L q ((boxPoint b3 2 u y) 2)) =
      fun u => (Real.exp (r * (y 0 + L / 2)) * dirSine1D L p (y 1)) *
        (W (boxPoint b3 2 u y) * dirCos1D L q u) := funext fun u => by
    rw [hbp0 u, hbp1 u, hbp2 u]; ring
  rw [hL_rew, hR_rew, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hibp2]
  ring

/-- **Zero-New-Basis Tangential `H⁻¹` Combiner (Component `j = 1`):**
Combines `zeroConfig1` moments (`M₁₀`) and `posConfig` cosine moments (`M₁`) into an explicit
`X^{-1/5}` `H⁻¹(Q_L)` stability bound for `W` using ONLY `ContDiff ℝ 1 W`. -/
lemma df_Hminus1_tangential_combine_1
    {L M_W M_dW C_mom0 C_mom1 γ X₀ X : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW)
    (hCmom0 : 0 ≤ C_mom0) (hCmom1 : 0 ≤ C_mom1) (hγ : 0 < γ) (hX1 : 1 < X)
    (hX₀_ge : max 32 ((4 / γ) * Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1))) ≤ X₀)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 1 W x| ≤ M_dW)
    (hmom0 : X₀ ≤ X →
      let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
      let M := Nat.floor (X ^ (1 / 5 : ℝ))
      let K := Nat.floor ((γ / 2) * X / Real.log ρ_L)
      ∀ q n : ℕ, q < M → n ≤ K →
        |Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
            W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * dirSine1D L q (x 2)| ≤
          C_mom0 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L))
    (hmom1 : X₀ ≤ X →
      let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
      let M := Nat.floor (X ^ (1 / 5 : ℝ))
      let K := Nat.floor ((γ / 2) * X / Real.log ρ_L)
      ∀ p q n : ℕ, p < M → q < M → n ≤ K →
        |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirCos1D L p (x 1) * dirSine1D L q (x 2)| ≤
          C_mom1 * X ^ 3 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
    let M0 := Real.sqrt (2 / L) * M_W
    let Cm0 := (1 / Real.sqrt (2 * L)) * C_mom0
    let C0_s := M0 * Real.sqrt (L ^ 3) * X₀ ^ (1 / 5 : ℝ)
    let C0_B1 := (4 / γ) * L ^ 2 * M0 * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
      ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
    let C0_B2 := 120 * (2 / γ) ^ 5 * Cm0 * Real.exp (2 * L) * Real.sqrt (2 / L)
    let C0 := max C0_s (C0_B1 + C0_B2 + (2 * L / Real.pi) * M0 * Real.sqrt (L ^ 3))
    let Cm1 := (Real.pi / L) * C_mom1
    let C1_s := M_dW * Real.sqrt (L ^ 3) * X₀ ^ (1 / 5 : ℝ)
    let C1_B1 := (4 / γ) * L ^ 2 * M_dW * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
      ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
    let C1_B2 := 120 * (2 / γ) ^ 5 * Cm1 * Real.exp (2 * L) * Real.sqrt (2 / L)
    let C1 := max C1_s (C1_B1 + C1_B2 + (2 * L / Real.pi) * M_dW * Real.sqrt (L ^ 3))
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      ((2 * L + 2 * Real.pi ^ 2 / L + 1) * C0 + 2 * (L + 1) * C1) *
        X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := by
  intro ρ_L M0 Cm0 C0_s C0_B1 C0_B2 C0 Cm1 C1_s C1_B1 C1_B2 C1
  have hX_pos : 0 < X := by linarith
  let W0 : R3 → ℝ := fun x => df_avgCoord L 1 W x * dirSine1D L 0 (x 1)
  let ψ : R3 → ℝ := fun x => L * df_avgCoord L 1 φ x * dirSine1D L 0 (x 1)
  let F : R3 → ℝ := df_antiderivZeroMean L 1 φ
  have hW0_c : Continuous W0 :=
    (df_continuous_avgCoord hL 1 hW.continuous).mul
      ((dirSine1D_contDiff L 0).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
  have hW0_b : ∀ x ∈ closedBox3 L, |W0 x| ≤ M0 := fun x hx => by
    dsimp only [W0, M0]; rw [abs_mul]
    have havg : |df_avgCoord L 1 W x| ≤ M_W := by
      unfold df_avgCoord; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L)]
      have hint : |∫ t in (-L / 2)..(L / 2), W (df_replaceCoord 1 x t)| ≤ M_W * L := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L / 2) (b := L / 2)
          (C := M_W) (f := fun t => W (df_replaceCoord 1 x t)) (fun t ht => by
            rw [Set.uIoc_of_le (by linarith)] at ht
            rw [Real.norm_eq_abs]
            exact hW_b _ (df_replaceCoord_mem_closedBox3 hx ⟨ht.1.le, ht.2⟩))
        rw [Real.norm_eq_abs, show |L / 2 - -L / 2| = L by
          rw [show L / 2 - -L / 2 = L by ring, abs_of_pos hL]] at h1
        exact h1
      calc (1 / L) * |∫ t in (-L / 2)..(L / 2), W (df_replaceCoord 1 x t)|
          ≤ (1 / L) * (M_W * L) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = M_W := by field_simp [hL.ne']
    exact (mul_le_mul havg (df_abs_dirSine1D_le 0 (x 1)) (abs_nonneg _) hMW).trans_eq (mul_comm _ _)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (contDiff_const.mul (df_contDiff_avgCoord hL 1 hφ).1).mul
      (((dirSine1D_contDiff L 0).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.of_le le_top))
  have hψ_bdry : VanishesBoxBdryR L ψ := df_vanishesBoxBdry_avgCoord_mul_s0 hL 1 hφ_bdry
  have hF_cd : ContDiff ℝ 1 F := (df_contDiff_antiderivZeroMean hL 1 hφ).1
  have hF_bdry : VanishesBoxBdryR L F :=
    df_vanishesBoxBdry_antiderivZeroMean hL 1 hφ.continuous hφ_bdry
  have hbd0 : |∫ x in boxSetND b3 L, W0 x * ψ x| ≤
      C0 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL ψ hψ_cd‖ := by
    refine df_polyLog_Hminus1_of_expDecay_moments hL (by dsimp only [M0]; positivity)
      (by dsimp only [Cm0]; positivity) hγ hX1 hX₀_ge hW0_c hW0_b ?_ hψ_cd hψ_bdry
    intro hX_ge _ρ _M _K p q n _ hq hn
    dsimp only [W0]
    rw [df_avgCoord_s0_laplace_moment_eq_1 hL hW.continuous p q]
    by_cases hp0 : p = 0
    · simp only [hp0, ↓reduceIte]
      have hfac : (1 / L) = (1 / Real.sqrt (2 * L)) * Real.sqrt (2 / L) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        field_simp [hL.ne', hsq2, hsqL_ne]
        linarith
      rw [hfac, mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * L))]
      calc (1 / Real.sqrt (2 * L)) * _
          ≤ (1 / Real.sqrt (2 * L)) *
              (C_mom0 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L)) :=
            mul_le_mul_of_nonneg_left (hmom0 hX_ge q n hq hn) (by positivity)
        _ = Cm0 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L) := by
            dsimp only [Cm0]; ring
    · simp only [hp0, ↓reduceIte, abs_zero]; positivity
  have hbd1 : |∫ x in boxSetND b3 L, dirDerivR b3 1 W x * F x| ≤
      C1 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL F hF_cd‖ := by
    refine df_polyLog_Hminus1_of_expDecay_moments hL hMdW
      (by dsimp only [Cm1]; positivity) hγ hX1 hX₀_ge
      (df_continuous_dirDerivR hW 1) hdW_b ?_ hF_cd hF_bdry
    intro hX_ge _ρ _M _K p q n hp hq hn
    rw [df_deriv_laplace_moment_eq_1 hL hW p q, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi * ((p : ℝ) + 1) / L)]
    have hp1_le_X : ((p : ℝ) + 1) ≤ X := by
      have hpM : p + 1 ≤ Nat.floor (X ^ (1 / 5 : ℝ)) := hp
      have hM_le : (Nat.floor (X ^ (1 / 5 : ℝ)) : ℝ) ≤ X ^ (1 / 5 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
      have hX15_le : X ^ (1 / 5 : ℝ) ≤ X := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1 / 5 : ℝ) ≤ 1)
      have hpM' : ((p : ℝ) + 1) ≤ (Nat.floor (X ^ (1 / 5 : ℝ)) : ℝ) := by exact_mod_cast hpM
      exact (hpM'.trans hM_le).trans hX15_le
    calc (Real.pi * ((p : ℝ) + 1) / L) * _
        ≤ (Real.pi * X / L) *
            (C_mom1 * X ^ 3 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L)) :=
          mul_le_mul
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le_X Real.pi_pos.le) hL.le)
            (hmom1 hX_ge p q n hp hq hn) (abs_nonneg _) (by positivity)
      _ = Cm1 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L) := by
          dsimp only [Cm1]; ring
  rw [df_boxIntegral_tangential_split hL 1 hW hφ hφ_bdry]
  have htri := abs_sub (∫ x in boxSetND b3 L, W0 x * ψ x)
    (∫ x in boxSetND b3 L, dirDerivR b3 1 W x * F x)
  have hX0_nn : 0 ≤ X₀ := le_trans (by norm_num) ((le_max_left _ _).trans hX₀_ge)
  have hC0_nn : 0 ≤ C0 := le_trans (by dsimp only [C0_s, M0]; positivity) (le_max_left _ _)
  have hC1_nn : 0 ≤ C1 := le_trans (by dsimp only [C1_s]; positivity) (le_max_left _ _)
  have hnorm_psi := df_norm_embH1_psi_le hL 1 hφ
  have hnorm_F := df_norm_embH1_antideriv_le hL 1 hφ
  have h0' : C0 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL ψ hψ_cd‖ ≤
      (2 * L + 2 * Real.pi ^ 2 / L + 1) * C0 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
    (mul_le_mul_of_nonneg_left hnorm_psi (by positivity)).trans_eq (by ring)
  have h1' : C1 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL F hF_cd‖ ≤
      2 * (L + 1) * C1 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
    (mul_le_mul_of_nonneg_left hnorm_F (by positivity)).trans_eq (by ring)
  linarith

/-- **Zero-New-Basis Tangential `H⁻¹` Combiner (Component `j = 2`):**
Combines `zeroConfig2` moments (`M₂₀`) and `posConfig` cosine moments (`M₂`) into an explicit
`X^{-1/5}` `H⁻¹(Q_L)` stability bound for `W` using ONLY `ContDiff ℝ 1 W`. -/
lemma df_Hminus1_tangential_combine_2
    {L M_W M_dW C_mom0 C_mom2 γ X₀ X : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW)
    (hCmom0 : 0 ≤ C_mom0) (hCmom2 : 0 ≤ C_mom2) (hγ : 0 < γ) (hX1 : 1 < X)
    (hX₀_ge : max 32 ((4 / γ) * Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1))) ≤ X₀)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW_b : ∀ x ∈ closedBox3 L, |dirDerivR b3 2 W x| ≤ M_dW)
    (hmom0 : X₀ ≤ X →
      let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
      let M := Nat.floor (X ^ (1 / 5 : ℝ))
      let K := Nat.floor ((γ / 2) * X / Real.log ρ_L)
      ∀ p n : ℕ, p < M → n ≤ K →
        |Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
            W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * dirSine1D L p (x 1)| ≤
          C_mom0 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L))
    (hmom2 : X₀ ≤ X →
      let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
      let M := Nat.floor (X ^ (1 / 5 : ℝ))
      let K := Nat.floor ((γ / 2) * X / Real.log ρ_L)
      ∀ p q n : ℕ, p < M → q < M → n ≤ K →
        |∫ x in boxSetND b3 L, W x * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) *
            dirSine1D L p (x 1) * dirCos1D L q (x 2)| ≤
          C_mom2 * X ^ 3 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let ρ_L := (3 * Real.exp L + 1) / (Real.exp L - 1)
    let M0 := Real.sqrt (2 / L) * M_W
    let Cm0 := (1 / Real.sqrt (2 * L)) * C_mom0
    let C0_s := M0 * Real.sqrt (L ^ 3) * X₀ ^ (1 / 5 : ℝ)
    let C0_B1 := (4 / γ) * L ^ 2 * M0 * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
      ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
    let C0_B2 := 120 * (2 / γ) ^ 5 * Cm0 * Real.exp (2 * L) * Real.sqrt (2 / L)
    let C0 := max C0_s (C0_B1 + C0_B2 + (2 * L / Real.pi) * M0 * Real.sqrt (L ^ 3))
    let Cm2 := (Real.pi / L) * C_mom2
    let C2_s := M_dW * Real.sqrt (L ^ 3) * X₀ ^ (1 / 5 : ℝ)
    let C2_B1 := (4 / γ) * L ^ 2 * M_dW * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
      ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
    let C2_B2 := 120 * (2 / γ) ^ 5 * Cm2 * Real.exp (2 * L) * Real.sqrt (2 / L)
    let C2 := max C2_s (C2_B1 + C2_B2 + (2 * L / Real.pi) * M_dW * Real.sqrt (L ^ 3))
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      ((2 * L + 2 * Real.pi ^ 2 / L + 1) * C0 + 2 * (L + 1) * C2) *
        X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := by
  intro ρ_L M0 Cm0 C0_s C0_B1 C0_B2 C0 Cm2 C2_s C2_B1 C2_B2 C2
  have hX_pos : 0 < X := by linarith
  let W0 : R3 → ℝ := fun x => df_avgCoord L 2 W x * dirSine1D L 0 (x 2)
  let ψ : R3 → ℝ := fun x => L * df_avgCoord L 2 φ x * dirSine1D L 0 (x 2)
  let F : R3 → ℝ := df_antiderivZeroMean L 2 φ
  have hW0_c : Continuous W0 :=
    (df_continuous_avgCoord hL 2 hW.continuous).mul
      ((dirSine1D_contDiff L 0).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hW0_b : ∀ x ∈ closedBox3 L, |W0 x| ≤ M0 := fun x hx => by
    dsimp only [W0, M0]; rw [abs_mul]
    have havg : |df_avgCoord L 2 W x| ≤ M_W := by
      unfold df_avgCoord; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L)]
      have hint : |∫ t in (-L / 2)..(L / 2), W (df_replaceCoord 2 x t)| ≤ M_W * L := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L / 2) (b := L / 2)
          (C := M_W) (f := fun t => W (df_replaceCoord 2 x t)) (fun t ht => by
            rw [Set.uIoc_of_le (by linarith)] at ht
            rw [Real.norm_eq_abs]
            exact hW_b _ (df_replaceCoord_mem_closedBox3 hx ⟨ht.1.le, ht.2⟩))
        rw [Real.norm_eq_abs, show |L / 2 - -L / 2| = L by
          rw [show L / 2 - -L / 2 = L by ring, abs_of_pos hL]] at h1
        exact h1
      calc (1 / L) * |∫ t in (-L / 2)..(L / 2), W (df_replaceCoord 2 x t)|
          ≤ (1 / L) * (M_W * L) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = M_W := by field_simp [hL.ne']
    exact (mul_le_mul havg (df_abs_dirSine1D_le 0 (x 2)) (abs_nonneg _) hMW).trans_eq (mul_comm _ _)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (contDiff_const.mul (df_contDiff_avgCoord hL 2 hφ).1).mul
      (((dirSine1D_contDiff L 0).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.of_le le_top))
  have hψ_bdry : VanishesBoxBdryR L ψ := df_vanishesBoxBdry_avgCoord_mul_s0 hL 2 hφ_bdry
  have hF_cd : ContDiff ℝ 1 F := (df_contDiff_antiderivZeroMean hL 2 hφ).1
  have hF_bdry : VanishesBoxBdryR L F :=
    df_vanishesBoxBdry_antiderivZeroMean hL 2 hφ.continuous hφ_bdry
  have hbd0 : |∫ x in boxSetND b3 L, W0 x * ψ x| ≤
      C0 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL ψ hψ_cd‖ := by
    refine df_polyLog_Hminus1_of_expDecay_moments hL (by dsimp only [M0]; positivity)
      (by dsimp only [Cm0]; positivity) hγ hX1 hX₀_ge hW0_c hW0_b ?_ hψ_cd hψ_bdry
    intro hX_ge _ρ _M _K p q n hp _ hn
    dsimp only [W0]
    rw [df_avgCoord_s0_laplace_moment_eq_2 hL hW.continuous p q]
    by_cases hq0 : q = 0
    · simp only [hq0, ↓reduceIte]
      have hfac : (1 / L) = (1 / Real.sqrt (2 * L)) * Real.sqrt (2 / L) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        field_simp [hL.ne', hsq2, hsqL_ne]
        linarith
      rw [hfac, mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt (2 * L))]
      calc (1 / Real.sqrt (2 * L)) * _
          ≤ (1 / Real.sqrt (2 * L)) *
              (C_mom0 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L)) :=
            mul_le_mul_of_nonneg_left (hmom0 hX_ge p n hp hn) (by positivity)
        _ = Cm0 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L) := by
            dsimp only [Cm0]; ring
    · simp only [hq0, ↓reduceIte, abs_zero]; positivity
  have hbd2 : |∫ x in boxSetND b3 L, dirDerivR b3 2 W x * F x| ≤
      C2 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL F hF_cd‖ := by
    refine df_polyLog_Hminus1_of_expDecay_moments hL hMdW
      (by dsimp only [Cm2]; positivity) hγ hX1 hX₀_ge
      (df_continuous_dirDerivR hW 2) hdW_b ?_ hF_cd hF_bdry
    intro hX_ge _ρ _M _K p q n hp hq hn
    rw [df_deriv_laplace_moment_eq_2 hL hW p q, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi * ((q : ℝ) + 1) / L)]
    have hq1_le_X : ((q : ℝ) + 1) ≤ X := by
      have hqM : q + 1 ≤ Nat.floor (X ^ (1 / 5 : ℝ)) := hq
      have hM_le : (Nat.floor (X ^ (1 / 5 : ℝ)) : ℝ) ≤ X ^ (1 / 5 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
      have hX15_le : X ^ (1 / 5 : ℝ) ≤ X := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1 / 5 : ℝ) ≤ 1)
      have hqM' : ((q : ℝ) + 1) ≤ (Nat.floor (X ^ (1 / 5 : ℝ)) : ℝ) := by exact_mod_cast hqM
      exact (hqM'.trans hM_le).trans hX15_le
    calc (Real.pi * ((q : ℝ) + 1) / L) * _
        ≤ (Real.pi * X / L) *
            (C_mom2 * X ^ 3 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L)) :=
          mul_le_mul
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq1_le_X Real.pi_pos.le) hL.le)
            (hmom2 hX_ge p q n hp hq hn) (abs_nonneg _) (by positivity)
      _ = Cm2 * X ^ 4 * Real.exp (-γ * X) * Real.exp (((n : ℝ) + 2) * L) := by
          dsimp only [Cm2]; ring
  rw [df_boxIntegral_tangential_split hL 2 hW hφ hφ_bdry]
  have htri := abs_sub (∫ x in boxSetND b3 L, W0 x * ψ x)
    (∫ x in boxSetND b3 L, dirDerivR b3 2 W x * F x)
  have hX0_nn : 0 ≤ X₀ := le_trans (by norm_num) ((le_max_left _ _).trans hX₀_ge)
  have hC0_nn : 0 ≤ C0 := le_trans (by dsimp only [C0_s, M0]; positivity) (le_max_left _ _)
  have hC2_nn : 0 ≤ C2 := le_trans (by dsimp only [C2_s]; positivity) (le_max_left _ _)
  have hnorm_psi := df_norm_embH1_psi_le hL 2 hφ
  have hnorm_F := df_norm_embH1_antideriv_le hL 2 hφ
  have h0' : C0 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL ψ hψ_cd‖ ≤
      (2 * L + 2 * Real.pi ^ 2 / L + 1) * C0 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
    (mul_le_mul_of_nonneg_left hnorm_psi (by positivity)).trans_eq (by ring)
  have h2' : C2 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL F hF_cd‖ ≤
      2 * (L + 1) * C2 * X ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
    (mul_le_mul_of_nonneg_left hnorm_F (by positivity)).trans_eq (by ring)
  linarith

/-! ### Section 4C: Smooth `C¹` Cubic Ramp `H⁻¹ → L²` Interpolation -/

/-- `C¹` Hermite cubic step function `0 → 1` on `[0, 1]`. -/
private noncomputable def df_cubicStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else 3 * u ^ 2 - 2 * u ^ 3

/-- Exact derivative of `df_cubicStep`. -/
private noncomputable def df_cubicStep' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 6 * u * (1 - u)

private lemma df_cubicStep_bounds (u : ℝ) :
    0 ≤ df_cubicStep u ∧ df_cubicStep u ≤ 1 ∧
    0 ≤ df_cubicStep' u ∧ df_cubicStep' u ≤ 3 / 2 := by
  unfold df_cubicStep df_cubicStep'
  by_cases h0 : u ≤ 0
  · simp [h0]; norm_num
  · by_cases h1 : 1 ≤ u
    · simp [h0, h1]; norm_num
    · push Not at h0 h1
      simp only [not_le.mpr h0, not_le.mpr h1, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : 3 * u ^ 2 - 2 * u ^ 3 = u ^ 2 * (3 - 2 * u) := by ring
        rw [this]; nlinarith [sq_nonneg u]
      · have : 1 - (3 * u ^ 2 - 2 * u ^ 3) = (1 - u) ^ 2 * (2 * u + 1) := by ring
        nlinarith [sq_nonneg (1 - u)]
      · nlinarith
      · nlinarith [sq_nonneg (u - 1 / 2)]

private lemma df_continuous_cubicStep' : Continuous df_cubicStep' := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  by_cases h0 : u < 0
  · have hev : df_cubicStep' =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with t ht
      unfold df_cubicStep'; simp [ht.le]
    exact continuousAt_const.congr hev.symm
  · by_cases h1 : 1 < u
    · have hev : df_cubicStep' =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with t ht
        unfold df_cubicStep'
        simp [not_le.mpr (lt_trans zero_lt_one ht), ht.le]
      exact continuousAt_const.congr hev.symm
    · by_cases h0eq : u = 0
      · subst h0eq
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (1 / 2) (ε / 12), by positivity, fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero] at ht
        rw [Real.dist_eq, show df_cubicStep' 0 = 0 by unfold df_cubicStep'; simp, sub_zero]
        have hlt1 : t < 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).2]
        unfold df_cubicStep'
        by_cases ht0 : t ≤ 0
        · simp [ht0, hε]
        · push Not at ht0
          simp only [not_le.mpr ht0, not_le.mpr hlt1, ↓reduceIte]
          rw [abs_of_nonneg (by nlinarith)]
          have ht_le : t < ε / 12 := by
            have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).2
            linarith
          nlinarith
      · by_cases h1eq : u = 1
        · subst h1eq
          rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min (1 / 2) (ε / 12), by positivity, fun t ht => ?_⟩
          rw [Real.dist_eq] at ht
          rw [Real.dist_eq, show df_cubicStep' 1 = 0 by unfold df_cubicStep'; simp, sub_zero]
          have hgt0 : 0 < t := by linarith [(abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).1]
          unfold df_cubicStep'
          by_cases ht1 : 1 ≤ t
          · simp [not_le.mpr hgt0, ht1, hε]
          · push Not at ht1
            simp only [not_le.mpr hgt0, not_le.mpr ht1, ↓reduceIte]
            rw [abs_of_nonneg (by nlinarith)]
            have ht_le : 1 - t < ε / 12 := by
              have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))).1
              linarith
            nlinarith
        · have hgt0 : 0 < u := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
          have hlt1 : u < 1 := lt_of_le_of_ne (not_lt.mp h1) h1eq
          have hev : df_cubicStep' =ᶠ[𝓝 u] fun t => 6 * t * (1 - t) := by
            filter_upwards [Ioo_mem_nhds hgt0 hlt1] with t ht
            unfold df_cubicStep'
            simp [not_le.mpr ht.1, not_le.mpr ht.2]
          exact ((continuous_const.mul continuous_id).mul
            (continuous_const.sub continuous_id)).continuousAt.congr hev.symm

private lemma df_hasDerivAt_cubicStep (u : ℝ) : HasDerivAt df_cubicStep (df_cubicStep' u) u := by
  by_cases h0 : u < 0
  · have hev : df_cubicStep =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with t ht; unfold df_cubicStep; simp [ht.le]
    have hd : df_cubicStep' u = 0 := by unfold df_cubicStep'; simp [h0.le]
    rw [hd]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h1 : 1 < u
    · have hev : df_cubicStep =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with t ht
        unfold df_cubicStep; simp [not_le.mpr (lt_trans zero_lt_one ht), ht.le]
      have hd : df_cubicStep' u = 0 := by
        unfold df_cubicStep'; simp [not_le.mpr (lt_trans zero_lt_one h1), h1.le]
      rw [hd]; exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h0eq : u = 0
      · subst h0eq
        have hd : df_cubicStep' 0 = 0 := by unfold df_cubicStep'; simp
        rw [hd, hasDerivAt_iff_tendsto_slope_zero]
        rw [Metric.tendsto_nhds]
        intro ε hε
        refine Filter.eventually_iff.mpr ?_
        rw [Metric.mem_nhdsWithin_iff]
        refine ⟨min (1 / 2) (ε / 6), by positivity, fun t ⟨ht_ball, ht_ne⟩ => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
        change dist (t⁻¹ • (df_cubicStep (0 + t) - df_cubicStep 0)) 0 < ε
        rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add,
          show df_cubicStep 0 = 0 by unfold df_cubicStep; simp, sub_zero]
        have hlt1 : t < 1 := by linarith [(abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_left _ _))).2]
        unfold df_cubicStep
        by_cases ht0 : t ≤ 0
        · simp [ht0, hε]
        · push Not at ht0
          simp only [not_le.mpr ht0, not_le.mpr hlt1, ↓reduceIte]
          have hrew : t⁻¹ * (3 * t ^ 2 - 2 * t ^ 3) = t * (3 - 2 * t) := by
            field_simp [ht_ne]
          rw [hrew, abs_of_nonneg (by nlinarith)]
          have ht_le : t < ε / 6 := by
            have := (abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_right _ _))).2; linarith
          nlinarith
      · by_cases h1eq : u = 1
        · subst h1eq
          have hd : df_cubicStep' 1 = 0 := by unfold df_cubicStep'; simp
          rw [hd, hasDerivAt_iff_tendsto_slope_zero]
          rw [Metric.tendsto_nhds]
          intro ε hε
          refine Filter.eventually_iff.mpr ?_
          rw [Metric.mem_nhdsWithin_iff]
          refine ⟨min (1 / 2) (ε / 6), by positivity, fun t ⟨ht_ball, ht_ne⟩ => ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
          rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
          change dist (t⁻¹ • (df_cubicStep (1 + t) - df_cubicStep 1)) 0 < ε
          rw [Real.dist_eq, sub_zero, smul_eq_mul,
            show df_cubicStep 1 = 1 by unfold df_cubicStep; simp]
          have hgt0 : 0 < 1 + t := by
            linarith [(abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_left _ _))).1]
          unfold df_cubicStep
          by_cases ht1 : 1 ≤ 1 + t
          · simp [not_le.mpr hgt0, ht1, hε]
          · push Not at ht1
            simp only [not_le.mpr hgt0, not_le.mpr ht1, ↓reduceIte]
            have hrew : t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1) = (-t) * (3 + 2 * t) := by
              field_simp [ht_ne]; ring
            rw [hrew, abs_of_nonneg (by nlinarith)]
            have ht_le : -t < ε / 6 := by
              have := (abs_lt.mp (lt_of_lt_of_le ht_ball (min_le_right _ _))).1; linarith
            nlinarith
        · have hgt0 : 0 < u := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
          have hlt1 : u < 1 := lt_of_le_of_ne (not_lt.mp h1) h1eq
          have hev : df_cubicStep =ᶠ[𝓝 u] fun t => 3 * t ^ 2 - 2 * t ^ 3 := by
            filter_upwards [Ioo_mem_nhds hgt0 hlt1] with t ht
            unfold df_cubicStep; simp [not_le.mpr ht.1, not_le.mpr ht.2]
          have hd : df_cubicStep' u = 6 * u * (1 - u) := by
            unfold df_cubicStep'; simp [not_le.mpr hgt0, not_le.mpr hlt1]
          rw [hd]
          have hpoly : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * u * (1 - u)) u := by
            have h1' := ((hasDerivAt_pow 2 u).const_mul (3 : ℝ)).sub
              ((hasDerivAt_pow 3 u).const_mul (2 : ℝ))
            convert h1' using 1; ring
          exact hpoly.congr_of_eventuallyEq hev

private lemma df_contDiff_cubicStep : ContDiff ℝ 1 df_cubicStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (df_hasDerivAt_cubicStep u).differentiableAt, ?_⟩
  exact df_continuous_cubicStep'.congr fun u => (df_hasDerivAt_cubicStep u).deriv.symm

/-- 1D `C¹` collar ramp on `[-L/2, L/2]` with collar width `ρ`: vanishes at `±L/2`, equals `1` on
`[-L/2 + ρ, L/2 - ρ]`, and satisfies `0 ≤ df_ramp1D ≤ 1`, `|deriv| ≤ 3 / ρ`. -/
private noncomputable def df_ramp1D (L ρ t : ℝ) : ℝ :=
  df_cubicStep ((t + L / 2) / ρ) * df_cubicStep ((L / 2 - t) / ρ)

private lemma df_ramp1D_props {L ρ : ℝ} (_hL : 0 < L) (hρ : 0 < ρ) :
    ContDiff ℝ 1 (df_ramp1D L ρ) ∧
    df_ramp1D L ρ (-L / 2) = 0 ∧
    df_ramp1D L ρ (L / 2) = 0 ∧
    (∀ t, 0 ≤ df_ramp1D L ρ t ∧ df_ramp1D L ρ t ≤ 1) ∧
    (∀ t, -L / 2 + ρ ≤ t → t ≤ L / 2 - ρ → df_ramp1D L ρ t = 1) ∧
    (∀ t, |deriv (df_ramp1D L ρ) t| ≤ 3 / ρ) := by
  have h1_cd : ContDiff ℝ 1 (fun t : ℝ => df_cubicStep ((t + L / 2) / ρ)) :=
    df_contDiff_cubicStep.comp ((contDiff_id.add contDiff_const).div_const ρ)
  have h2_cd : ContDiff ℝ 1 (fun t : ℝ => df_cubicStep ((L / 2 - t) / ρ)) :=
    df_contDiff_cubicStep.comp ((contDiff_const.sub contDiff_id).div_const ρ)
  refine ⟨h1_cd.mul h2_cd, ?_, ?_, ?_, ?_, ?_⟩
  · unfold df_ramp1D df_cubicStep; rw [show -L / 2 + L / 2 = 0 by ring]; simp
  · unfold df_ramp1D df_cubicStep; rw [show L / 2 - L / 2 = 0 by ring]; simp
  · intro t; unfold df_ramp1D
    have ⟨a0, a1, _, _⟩ := df_cubicStep_bounds ((t + L / 2) / ρ)
    have ⟨b0, b1, _, _⟩ := df_cubicStep_bounds ((L / 2 - t) / ρ)
    exact ⟨mul_nonneg a0 b0, (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (mul_one _)⟩
  · intro t ht1 ht2; unfold df_ramp1D df_cubicStep
    have hge1 : 1 ≤ (t + L / 2) / ρ := by rw [one_le_div hρ]; linarith
    have hge2 : 1 ≤ (L / 2 - t) / ρ := by rw [one_le_div hρ]; linarith
    have hpos1 : ¬ (t + L / 2) / ρ ≤ 0 := by linarith
    have hpos2 : ¬ (L / 2 - t) / ρ ≤ 0 := by linarith
    simp [hpos1, hpos2, hge1, hge2]
  · intro t
    have ha : HasDerivAt (fun s : ℝ => (s + L / 2) / ρ) (1 / ρ) t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).div_const ρ
    have hb : HasDerivAt (fun s : ℝ => (L / 2 - s) / ρ) (-(1 / ρ)) t := by
      have hsub : HasDerivAt (fun s : ℝ => L / 2 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (L / 2)
      simpa [neg_div] using hsub.div_const ρ
    have hmul : HasDerivAt (df_ramp1D L ρ)
        (df_cubicStep' ((t + L / 2) / ρ) * (1 / ρ) * df_cubicStep ((L / 2 - t) / ρ) +
          df_cubicStep ((t + L / 2) / ρ) * (df_cubicStep' ((L / 2 - t) / ρ) * -(1 / ρ))) t := by
      have h0 := ((df_hasDerivAt_cubicStep ((t + L / 2) / ρ)).comp t ha).mul
        ((df_hasDerivAt_cubicStep ((L / 2 - t) / ρ)).comp t hb)
      have heq : df_ramp1D L ρ =
          ((df_cubicStep ∘ fun s => (s + L / 2) / ρ) *
            (df_cubicStep ∘ fun s => (L / 2 - s) / ρ)) := by
        ext s; simp only [df_ramp1D, Pi.mul_apply, Function.comp_apply]
      rw [heq]
      simpa only [Function.comp_apply] using h0
    rw [hmul.deriv]
    have ⟨a0, a1, ad0, ad1⟩ := df_cubicStep_bounds ((t + L / 2) / ρ)
    have ⟨b0, b1, bd0, bd1⟩ := df_cubicStep_bounds ((L / 2 - t) / ρ)
    have htri := abs_add_le
      (df_cubicStep' ((t + L / 2) / ρ) * (1 / ρ) * df_cubicStep ((L / 2 - t) / ρ))
      (df_cubicStep ((t + L / 2) / ρ) * (df_cubicStep' ((L / 2 - t) / ρ) * -(1 / ρ)))
    have ht1 : |df_cubicStep' ((t + L / 2) / ρ) * (1 / ρ) * df_cubicStep ((L / 2 - t) / ρ)| ≤
        (3 / 2) * (1 / ρ) := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ ((3 / 2) * (1 / ρ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right ad1 (by positivity)) b1 b0 (by positivity)
        _ = _ := mul_one _
    have ht2 : |df_cubicStep ((t + L / 2) / ρ) * (df_cubicStep' ((L / 2 - t) / ρ) * -(1 / ρ))| ≤
        (3 / 2) * (1 / ρ) := by
      rw [show df_cubicStep ((t + L / 2) / ρ) * (df_cubicStep' ((L / 2 - t) / ρ) * -(1 / ρ)) =
          -(df_cubicStep ((t + L / 2) / ρ) * df_cubicStep' ((L / 2 - t) / ρ) * (1 / ρ)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      calc _ ≤ (1 * (3 / 2)) * (1 / ρ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul a1 bd1 bd0 zero_le_one) (by positivity)
        _ = _ := by ring
    linarith [show (3 / 2) * (1 / ρ) + (3 / 2) * (1 / ρ) = 3 / ρ by ring]

/-- 3D `C¹` collar ramp `χ_ρ(x) = ramp1D(x 0) * ramp1D(x 1) * ramp1D(x 2)` on `Q_L`. -/
private noncomputable def df_ramp3D (L ρ : ℝ) (x : R3) : ℝ :=
  df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1) * df_ramp1D L ρ (x 2)

private lemma df_ramp3D_props {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) :
    ContDiff ℝ 1 (df_ramp3D L ρ) ∧
    VanishesBoxBdryR L (df_ramp3D L ρ) ∧
    (∀ x, 0 ≤ df_ramp3D L ρ x ∧ df_ramp3D L ρ x ≤ 1) ∧
    (∀ x, ‖gradR3 (df_ramp3D L ρ) x‖ ≤ 9 / ρ) := by
  have ⟨hr_cd, hr_neg, hr_pos, hr_01, _, hr_d⟩ := df_ramp1D_props hL hρ
  have hcd : ContDiff ℝ 1 (df_ramp3D L ρ) :=
    ((hr_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.of_le le_top)).mul
      (hr_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.of_le le_top))).mul
      (hr_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.of_le le_top))
  refine ⟨hcd, ?_, ?_, ?_⟩
  · intro i y _
    have hc_pos : (boxPoint b3 i (L / 2) y) i = L / 2 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i (L / 2) y
    have hc_neg : (boxPoint b3 i (-L / 2) y) i = -L / 2 := by
      simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 i (-L / 2) y
    match i with
    | 0 => exact ⟨by unfold df_ramp3D; rw [hc_pos, hr_pos, zero_mul, zero_mul],
        by unfold df_ramp3D; rw [hc_neg, hr_neg, zero_mul, zero_mul]⟩
    | 1 => exact ⟨by unfold df_ramp3D; rw [hc_pos, hr_pos, mul_zero, zero_mul],
        by unfold df_ramp3D; rw [hc_neg, hr_neg, mul_zero, zero_mul]⟩
    | 2 => exact ⟨by unfold df_ramp3D; rw [hc_pos, hr_pos, mul_zero],
        by unfold df_ramp3D; rw [hc_neg, hr_neg, mul_zero]⟩
  · intro x; unfold df_ramp3D
    have ⟨a0, a1⟩ := hr_01 (x 0)
    have ⟨b0, b1⟩ := hr_01 (x 1)
    have ⟨c0, c1⟩ := hr_01 (x 2)
    have hab1 : df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1) ≤ 1 :=
      (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (mul_one _)
    exact ⟨mul_nonneg (mul_nonneg a0 b0) c0,
      (mul_le_mul hab1 c1 c0 zero_le_one).trans_eq (mul_one _)⟩
  · intro x
    have hline : ∀ j : Fin 3, dirDerivR b3 j (df_ramp3D L ρ) x =
        deriv (fun t : ℝ => df_ramp3D L ρ (x + t • b3 j)) 0 := fun j => by
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
      have hfd0 : HasFDerivAt (df_ramp3D L ρ)
          (fderiv ℝ (df_ramp3D L ρ) (x + (0 : ℝ) • b3 j)) (x + (0 : ℝ) • b3 j) := by
        simpa using (hcd.differentiable one_ne_zero x).hasFDerivAt
      unfold dirDerivR; simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
    have hcomp_b : ∀ j : Fin 3, |dirDerivR b3 j (df_ramp3D L ρ) x| ≤ 3 / ρ := fun j => by
      rw [hline j]
      have ⟨a0, a1⟩ := hr_01 (x 0)
      have ⟨b0, b1⟩ := hr_01 (x 1)
      have ⟨c0, c1⟩ := hr_01 (x 2)
      match j with
      | 0 =>
        have hpt : (fun t : ℝ => df_ramp3D L ρ (x + t • b3 0)) =
            fun t => (df_ramp1D L ρ (x 1) * df_ramp1D L ρ (x 2)) * df_ramp1D L ρ (x 0 + t) := by
          ext t; unfold df_ramp3D
          simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
        rw [hpt]
        have hhd : HasDerivAt
            (fun t : ℝ => (df_ramp1D L ρ (x 1) * df_ramp1D L ρ (x 2)) * df_ramp1D L ρ (x 0 + t))
            ((df_ramp1D L ρ (x 1) * df_ramp1D L ρ (x 2)) *
              (deriv (df_ramp1D L ρ) (x 0 + 0) * 1)) 0 :=
          ((hr_cd.differentiable one_ne_zero (x 0 + 0)).hasDerivAt.comp (0 : ℝ)
            (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0))).const_mul
              (df_ramp1D L ρ (x 1) * df_ramp1D L ρ (x 2))
        rw [hhd.deriv, add_zero, mul_one, abs_mul, abs_of_nonneg (mul_nonneg b0 c0)]
        have hbc : df_ramp1D L ρ (x 1) * df_ramp1D L ρ (x 2) ≤ 1 :=
          (mul_le_mul b1 c1 c0 zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul hbc (hr_d (x 0)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      | 1 =>
        have hpt : (fun t : ℝ => df_ramp3D L ρ (x + t • b3 1)) =
            fun t => (df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 2)) * df_ramp1D L ρ (x 1 + t) := by
          ext t; unfold df_ramp3D
          simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
        rw [hpt]
        have hhd : HasDerivAt
            (fun t : ℝ => (df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 2)) * df_ramp1D L ρ (x 1 + t))
            ((df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 2)) *
              (deriv (df_ramp1D L ρ) (x 1 + 0) * 1)) 0 :=
          ((hr_cd.differentiable one_ne_zero (x 1 + 0)).hasDerivAt.comp (0 : ℝ)
            (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1))).const_mul
              (df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 2))
        rw [hhd.deriv, add_zero, mul_one, abs_mul, abs_of_nonneg (mul_nonneg a0 c0)]
        have hac : df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 2) ≤ 1 :=
          (mul_le_mul a1 c1 c0 zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul hac (hr_d (x 1)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      | 2 =>
        have hpt : (fun t : ℝ => df_ramp3D L ρ (x + t • b3 2)) =
            fun t => (df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1)) * df_ramp1D L ρ (x 2 + t) := by
          ext t; unfold df_ramp3D
          simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
        rw [hpt]
        have hhd : HasDerivAt
            (fun t : ℝ => (df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1)) * df_ramp1D L ρ (x 2 + t))
            ((df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1)) *
              (deriv (df_ramp1D L ρ) (x 2 + 0) * 1)) 0 :=
          ((hr_cd.differentiable one_ne_zero (x 2 + 0)).hasDerivAt.comp (0 : ℝ)
            (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2))).const_mul
              (df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1))
        rw [hhd.deriv, add_zero, mul_one, abs_mul, abs_of_nonneg (mul_nonneg a0 b0)]
        have hab : df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1) ≤ 1 :=
          (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul hab (hr_d (x 2)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsq : ‖gradR3 (df_ramp3D L ρ) x‖ ^ 2 ≤ (9 / ρ) ^ 2 := by
      rw [df_norm_gradR3_sq_eq, Fin.sum_univ_three]
      have h0 : dirDerivR b3 0 (df_ramp3D L ρ) x ^ 2 ≤ (3 / ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_b 0) 2
      have h1 : dirDerivR b3 1 (df_ramp3D L ρ) x ^ 2 ≤ (3 / ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_b 1) 2
      have h2 : dirDerivR b3 2 (df_ramp3D L ρ) x ^ 2 ≤ (3 / ρ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_b 2) 2
      have h9 : 3 * (3 / ρ) ^ 2 ≤ (9 / ρ) ^ 2 := by
        have h1' : (9 / ρ) ^ 2 = 9 * (3 / ρ) ^ 2 := by ring
        linarith [sq_nonneg (3 / ρ)]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Smooth `C¹` Ramp `H⁻¹ → L²` Interpolation Lemma:**
Converts any `H⁻¹(Q_L)` pairing bound `|∫_{Q_L} W φ| ≤ ε * ‖embH1 φ‖` (for all `C¹` `φ` vanishing
on `∂Q_L`) plus `C¹` bounds `|W| ≤ M_W, ‖∇W‖ ≤ M_dW` into an explicit `L²(Q_L)` bound
`√(∫_{Q_L} W²) ≤ C * ε^{1/4}` for ALL `0 < ε`. -/
lemma df_L2_le_of_Hminus1_and_C1 {L M_W M_dW ε : ℝ} (hL : 0 < L)
    (hMW : 0 ≤ M_W) (hMdW : 0 ≤ M_dW) (hε : 0 < ε)
    {W : R3 → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hdW_b : ∀ x ∈ closedBox3 L, ‖gradR3 W x‖ ≤ M_dW)
    (hH1 : ∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, W x * φ x| ≤ ε * ‖embH1 L hL φ hφ‖) :
    Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2) ≤
      (2 * (L + 36) * (M_W + M_dW) * Real.sqrt (L ^ 3) + 6 * M_W ^ 2 * L ^ 2 + 1) *
        ε ^ (1 / 4 : ℝ) := by
  set C_sq : ℝ := 2 * (L + 36) * (M_W + M_dW) * Real.sqrt (L ^ 3) + 6 * M_W ^ 2 * L ^ 2
  have hC_nn : 0 ≤ C_sq := by dsimp only [C_sq]; positivity
  suffices hsq : ∫ x in boxSetND b3 L, W x ^ 2 ≤ C_sq * Real.sqrt ε by
    have hsqrt_le : Real.sqrt C_sq ≤ C_sq + 1 := by
      have h1 : C_sq ≤ (C_sq + 1) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
    have hpow : Real.sqrt (Real.sqrt ε) = ε ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; norm_num
    calc Real.sqrt (∫ x in boxSetND b3 L, W x ^ 2)
        ≤ Real.sqrt (C_sq * Real.sqrt ε) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt C_sq * Real.sqrt (Real.sqrt ε) := Real.sqrt_mul hC_nn _
      _ = Real.sqrt C_sq * ε ^ (1 / 4 : ℝ) := by rw [hpow]
      _ ≤ (C_sq + 1) * ε ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hε.le _)
  by_cases hbig : L / 4 < Real.sqrt ε
  · have htriv : ∫ x in boxSetND b3 L, W x ^ 2 ≤ M_W ^ 2 * L ^ 3 := by
      have hcW2 : Continuous (fun x => W x ^ 2) := hW.continuous.pow 2
      refine (setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hcW2)
        (integrableOn_boxSetND_of_continuousR b3 L (continuous_const (y := M_W ^ 2)))
        (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_b x (boxSetND_subset_closedBox3 L hx)) 2
      · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity)]
        ring
    refine htriv.trans ?_
    have h4L : M_W ^ 2 * L ^ 3 ≤ 4 * M_W ^ 2 * L ^ 2 * Real.sqrt ε := by
      have := mul_le_mul_of_nonneg_left hbig.le (by positivity : 0 ≤ 4 * M_W ^ 2 * L ^ 2)
      linarith [show 4 * M_W ^ 2 * L ^ 2 * (L / 4) = M_W ^ 2 * L ^ 3 by ring]
    have h46 : 4 * M_W ^ 2 * L ^ 2 ≤ C_sq := by
      dsimp only [C_sq]; nlinarith [show 0 ≤ 2 * (L + 36) * (M_W + M_dW) * Real.sqrt (L ^ 3) by
        positivity, sq_nonneg M_W, sq_nonneg L]
    exact h4L.trans (mul_le_mul_of_nonneg_right h46 (Real.sqrt_nonneg _))
  · push Not at hbig
    set ρ : ℝ := Real.sqrt ε
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hε
    have hρ_sq : ρ ^ 2 = ε := Real.sq_sqrt hε.le
    have ⟨hχ_cd, hχ_bdry, hχ_01, hχ_grad⟩ := df_ramp3D_props hL hρ_pos
    have ⟨hr_cd, _, _, hr_01, hr_one, _⟩ := df_ramp1D_props hL hρ_pos
    let φ : R3 → ℝ := fun x => df_ramp3D L ρ x * W x
    have hφ_cd : ContDiff ℝ 1 φ := hχ_cd.mul hW
    have hφ_bdry : VanishesBoxBdryR L φ := fun i y hy => by
      have ⟨h1, h2⟩ := hχ_bdry i y hy
      exact ⟨by dsimp only [φ]; rw [h1, zero_mul], by dsimp only [φ]; rw [h2, zero_mul]⟩
    have hsplit : ∫ x in boxSetND b3 L, W x ^ 2 =
        (∫ x in boxSetND b3 L, W x * φ x) +
        ∫ x in boxSetND b3 L, (1 - df_ramp3D L ρ x) * W x ^ 2 := by
      have hc_a : Continuous (fun x => W x * φ x) := hW.continuous.mul hφ_cd.continuous
      have hc_b : Continuous (fun x => (1 - df_ramp3D L ρ x) * W x ^ 2) :=
        (continuous_const.sub hχ_cd.continuous).mul (hW.continuous.pow 2)
      rw [← integral_add (integrableOn_boxSetND_of_continuousR b3 L hc_a)
        (integrableOn_boxSetND_of_continuousR b3 L hc_b)]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      dsimp only [φ]; ring
    have hW_H1 : ‖embH1 L hL W hW‖ ≤ (M_W + M_dW) * Real.sqrt (L ^ 3) := by
      have hgc : Continuous (gradR3 W) := by
        unfold gradR3 gradVec
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hW.continuous_fderiv one_ne_zero)
      have hsqW : ‖embH1 L hL W hW‖ ^ 2 ≤ ((M_W + M_dW) * Real.sqrt (L ^ 3)) ^ 2 := by
        rw [df_norm_embH1_sq_eq hL hW]
        have hc_l : Continuous (fun x => W x ^ 2 + ‖gradR3 W x‖ ^ 2) :=
          (hW.continuous.pow 2).add (hgc.norm.pow 2)
        refine (setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L hc_l)
          (integrableOn_boxSetND_of_continuousR b3 L (continuous_const (y := (M_W + M_dW) ^ 2)))
          (measurableSet_boxSetND b3 L) fun x hx => ?_).trans_eq ?_
        · have hcl := boxSetND_subset_closedBox3 L hx
          have h1 : W x ^ 2 ≤ M_W ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW_b x hcl) 2
          have h2 : ‖gradR3 W x‖ ^ 2 ≤ M_dW ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hdW_b x hcl) 2
          nlinarith
        · rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsqW
    have hterm1 : ∫ x in boxSetND b3 L, W x * φ x ≤
        2 * (L + 36) * (M_W + M_dW) * Real.sqrt (L ^ 3) * ρ := by
      have h1 := (le_abs_self _).trans (hH1 hφ_cd hφ_bdry)
      have h2 := df_norm_embH1_mul_le hL zero_le_one (by positivity : 0 ≤ 9 / ρ) hχ_cd hW
        (fun x _ => by rw [abs_of_nonneg (hχ_01 x).1]; exact (hχ_01 x).2)
        (fun x _ => hχ_grad x)
      have h3 : 1 + 9 / ρ ≤ (L + 36) / ρ := by
        have h1L : 1 ≤ L / ρ := by rw [one_le_div hρ_pos]; linarith
        have h936 : 9 / ρ ≤ 36 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ_pos.le
        rw [add_div]
        exact add_le_add h1L h936
      calc ∫ x in boxSetND b3 L, W x * φ x
          ≤ ε * ‖embH1 L hL φ hφ_cd‖ := h1
        _ ≤ ε * (2 * (1 + 9 / ρ) * ‖embH1 L hL W hW‖) :=
            mul_le_mul_of_nonneg_left h2 hε.le
        _ ≤ ε * (2 * ((L + 36) / ρ) * ((M_W + M_dW) * Real.sqrt (L ^ 3))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) hW_H1 (norm_nonneg _)
                (by positivity)) hε.le
        _ = 2 * (L + 36) * (M_W + M_dW) * Real.sqrt (L ^ 3) * (ρ ^ 2 / ρ) := by
            rw [hρ_sq]; ring
        _ = 2 * (L + 36) * (M_W + M_dW) * Real.sqrt (L ^ 3) * ρ := by
            field_simp [hρ_pos.ne']
    have h1d_collar : ∫ t in (-L / 2)..(L / 2), (1 - df_ramp1D L ρ t) ≤ 2 * ρ := by
      have hc : Continuous (fun t : ℝ => 1 - df_ramp1D L ρ t) :=
        continuous_const.sub hr_cd.continuous
      have h12 : -L / 2 ≤ -L / 2 + ρ := by linarith
      have h23 : -L / 2 + ρ ≤ L / 2 - ρ := by linarith
      have h34 : L / 2 - ρ ≤ L / 2 := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-L / 2) (-L / 2 + ρ))
          (hc.intervalIntegrable (-L / 2 + ρ) (L / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-L / 2 + ρ) (L / 2 - ρ))
          (hc.intervalIntegrable (L / 2 - ρ) (L / 2))]
      have hmid : ∫ t in (-L / 2 + ρ)..(L / 2 - ρ), (1 - df_ramp1D L ρ t) = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le h23] at ht
        rw [hr_one t ht.1 ht.2, sub_self]
      have hleft : ∫ t in (-L / 2)..(-L / 2 + ρ), (1 - df_ramp1D L ρ t) ≤ ρ := by
        refine (intervalIntegral.integral_mono_on (g := fun _ => (1 : ℝ)) h12
          (hc.intervalIntegrable _ _) intervalIntegrable_const
          fun t _ => by linarith [(hr_01 t).1]).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hright : ∫ t in (L / 2 - ρ)..(L / 2), (1 - df_ramp1D L ρ t) ≤ ρ := by
        refine (intervalIntegral.integral_mono_on (g := fun _ => (1 : ℝ)) h34
          (hc.intervalIntegrable _ _) intervalIntegrable_const
          fun t _ => by linarith [(hr_01 t).1]).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith
    have hcoord_collar : ∀ j : Fin 3,
        ∫ x in boxSetND b3 L, (1 - df_ramp1D L ρ (x j)) ≤ 2 * L ^ 2 * ρ := fun j => by
      have hc : Continuous (fun x : R3 => 1 - df_ramp1D L ρ (x j)) :=
        continuous_const.sub (hr_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
      rw [df_integral_boxSetND_eq_iterated hL j hc]
      have hcongr : ∀ y : Fin 2 → ℝ,
          ∫ u in (-L / 2)..(L / 2), (1 - df_ramp1D L ρ ((boxPoint b3 j u y) j)) =
            ∫ u in (-L / 2)..(L / 2), (1 - df_ramp1D L ρ u) := fun y =>
        intervalIntegral.integral_congr fun u _ => by
          have hju : (boxPoint b3 j u y) j = u := by
            simpa [b3, EuclideanSpace.inner_single_left] using boxPoint_inner_same b3 j u y
          rw [hju]
      simp_rw [hcongr]
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hvol2 : (volume (boxCube 2 L)).toReal = L ^ 2 := by
        have hv : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
          unfold boxCube
          rw [volume_pi_pi]
          simp [Real.volume_Ioc, show L / 2 - -L / 2 = L by ring, sq,
            ENNReal.ofReal_mul hL.le]
        rw [hv, ENNReal.toReal_ofReal (by positivity)]
      rw [hvol2]
      calc L ^ 2 * (∫ u in (-L / 2)..(L / 2), (1 - df_ramp1D L ρ u))
          ≤ L ^ 2 * (2 * ρ) := mul_le_mul_of_nonneg_left h1d_collar (sq_nonneg L)
        _ = 2 * L ^ 2 * ρ := by ring
    have hterm2 : ∫ x in boxSetND b3 L, (1 - df_ramp3D L ρ x) * W x ^ 2 ≤
        6 * M_W ^ 2 * L ^ 2 * ρ := by
      have hpt : ∀ x ∈ boxSetND b3 L,
          (1 - df_ramp3D L ρ x) * W x ^ 2 ≤
            M_W ^ 2 * ((1 - df_ramp1D L ρ (x 0)) + (1 - df_ramp1D L ρ (x 1)) +
              (1 - df_ramp1D L ρ (x 2))) := fun x hx => by
        have hW2 : W x ^ 2 ≤ M_W ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hW_b x (boxSetND_subset_closedBox3 L hx)) 2
        have hchi : 1 - df_ramp3D L ρ x ≤
            (1 - df_ramp1D L ρ (x 0)) + (1 - df_ramp1D L ρ (x 1)) +
              (1 - df_ramp1D L ρ (x 2)) := by
          unfold df_ramp3D
          have ⟨a0, a1⟩ := hr_01 (x 0)
          have ⟨b0, b1⟩ := hr_01 (x 1)
          have ⟨c0, c1⟩ := hr_01 (x 2)
          have hab1 : df_ramp1D L ρ (x 0) * df_ramp1D L ρ (x 1) ≤ 1 :=
            (mul_le_mul a1 b1 b0 zero_le_one).trans_eq (mul_one _)
          nlinarith
        have h1chi_nn : 0 ≤ 1 - df_ramp3D L ρ x := by linarith [(hχ_01 x).2]
        calc (1 - df_ramp3D L ρ x) * W x ^ 2
            ≤ (1 - df_ramp3D L ρ x) * M_W ^ 2 := mul_le_mul_of_nonneg_left hW2 h1chi_nn
          _ ≤ ((1 - df_ramp1D L ρ (x 0)) + (1 - df_ramp1D L ρ (x 1)) +
                (1 - df_ramp1D L ρ (x 2))) * M_W ^ 2 :=
              mul_le_mul_of_nonneg_right hchi (sq_nonneg M_W)
          _ = _ := mul_comm _ _
      have hc0 : Continuous (fun x : R3 => 1 - df_ramp1D L ρ (x 0)) :=
        continuous_const.sub
          (hr_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
      have hc1 : Continuous (fun x : R3 => 1 - df_ramp1D L ρ (x 1)) :=
        continuous_const.sub
          (hr_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
      have hc2 : Continuous (fun x : R3 => 1 - df_ramp1D L ρ (x 2)) :=
        continuous_const.sub
          (hr_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hc_l : Continuous (fun x : R3 => (1 - df_ramp3D L ρ x) * W x ^ 2) :=
        (continuous_const.sub hχ_cd.continuous).mul (hW.continuous.pow 2)
      have hc01 : Continuous (fun x : R3 =>
          (1 - df_ramp1D L ρ (x 0)) + (1 - df_ramp1D L ρ (x 1))) := hc0.add hc1
      have hc012 : Continuous (fun x : R3 =>
          (1 - df_ramp1D L ρ (x 0)) + (1 - df_ramp1D L ρ (x 1)) + (1 - df_ramp1D L ρ (x 2))) :=
        hc01.add hc2
      have hc_r : Continuous (fun x : R3 => M_W ^ 2 *
          ((1 - df_ramp1D L ρ (x 0)) + (1 - df_ramp1D L ρ (x 1)) + (1 - df_ramp1D L ρ (x 2)))) :=
        continuous_const.mul hc012
      have hmono := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hc_l)
        (integrableOn_boxSetND_of_continuousR b3 L hc_r)
        (measurableSet_boxSetND b3 L) hpt
      refine hmono.trans ?_
      rw [integral_const_mul,
        integral_add (integrableOn_boxSetND_of_continuousR b3 L hc01)
          (integrableOn_boxSetND_of_continuousR b3 L hc2),
        integral_add (integrableOn_boxSetND_of_continuousR b3 L hc0)
          (integrableOn_boxSetND_of_continuousR b3 L hc1)]
      have hsum : (∫ x in boxSetND b3 L, (1 - df_ramp1D L ρ (x 0))) +
          (∫ x in boxSetND b3 L, (1 - df_ramp1D L ρ (x 1))) +
          (∫ x in boxSetND b3 L, (1 - df_ramp1D L ρ (x 2))) ≤ 6 * L ^ 2 * ρ := by
        linarith [hcoord_collar 0, hcoord_collar 1, hcoord_collar 2]
      calc M_W ^ 2 * _ ≤ M_W ^ 2 * (6 * L ^ 2 * ρ) :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg M_W)
        _ = _ := by ring
    rw [hsplit]; dsimp only [C_sq]; linarith

end MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionCore3D
