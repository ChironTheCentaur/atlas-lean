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
public import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionCore3D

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
open MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionCore3D

namespace MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D

/-! ### Section 4D: Background `C²` Bounds, `Ṽ`/`Q̃` `C¹` Bounds, & Stage 1 Stability -/

/-- Explicit `C²` pointwise bounds on `u₀ = topFaceHarm L 0 0` and its first partials on
`closedBox3 L`. -/
private lemma df_topFaceHarm_zero_zero_C2_bounds {L : ℝ} (hL : 0 < L) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let lam00 : ℝ := faceHarmFreq L 0 0
    let U₀ : ℝ := max 1 ((2 / L) * Real.exp (lam00 * L))
    let U₁ : ℝ := max 1 ((6 / L) * lam00 * Real.exp (lam00 * L))
    let U₂ : ℝ := max 1 ((6 / L) * lam00 ^ 2 * Real.exp (lam00 * L))
    (∀ x ∈ closedBox3 L, |u₀ x| ≤ U₀) ∧
    (∀ x ∈ closedBox3 L, ‖gradR3 u₀ x‖ ≤ U₁) ∧
    (∀ j : Fin 3, ContDiff ℝ 1 (fun x => gradR3 u₀ x j)) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, |gradR3 u₀ x j| ≤ U₁) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖gradR3 (fun y => gradR3 u₀ y j) x‖ ≤ U₂) := by
  intro u₀ lam00 U₀ U₁ U₂
  have hlam_pos : 0 < lam00 := faceHarmFreq_pos hL 0 0
  have hω_le : Real.pi / L ≤ lam00 := by
    have hsq : (Real.pi / L) ^ 2 ≤ lam00 ^ 2 := by
      dsimp only [lam00]; rw [faceHarmFreq_sq]
      simp only [Nat.cast_zero, zero_add, mul_one]; linarith [sq_nonneg (Real.pi / L)]
    exact (sq_le_sq₀ (by positivity) hlam_pos.le).mp hsq
  have hgrad_comp : ∀ j : Fin 3, (fun x : R3 => gradR3 u₀ x j) =
      match j with
      | 0 => fun x => lam00 * Real.cosh (lam00 * (x 0 + L / 2)) *
          dirSine1D L 0 (x 1) * dirSine1D L 0 (x 2)
      | 1 => fun x => Real.sinh (lam00 * (x 0 + L / 2)) *
          ((Real.pi / L) * dirCos1D L 0 (x 1)) * dirSine1D L 0 (x 2)
      | 2 => fun x => Real.sinh (lam00 * (x 0 + L / 2)) *
          dirSine1D L 0 (x 1) * ((Real.pi / L) * dirCos1D L 0 (x 2)) := by
    intro j; ext x
    dsimp only [u₀, lam00]; rw [gradR3_topFaceHarm]
    match j with
    | 0 => simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    | 1 => simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    | 2 => simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hcd_j : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => gradR3 u₀ x j) := fun j => by
    rw [hgrad_comp j]
    have hx0 : ContDiff ℝ 1 (fun x : R3 => faceHarmFreq L 0 0 * (x 0 + L / 2)) :=
      contDiff_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.of_le le_top).add contDiff_const)
    have hs1 : ContDiff ℝ 1 (fun x : R3 => dirSine1D L 0 (x 1)) :=
      ((dirSine1D_contDiff L 0).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.of_le le_top)
    have hs2 : ContDiff ℝ 1 (fun x : R3 => dirSine1D L 0 (x 2)) :=
      ((dirSine1D_contDiff L 0).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.of_le le_top)
    have hc1 : ContDiff ℝ 1 (fun x : R3 => dirCos1D L 0 (x 1)) :=
      ((contDiff_dirCos1D L 0).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.of_le le_top)
    have hc2 : ContDiff ℝ 1 (fun x : R3 => dirCos1D L 0 (x 2)) :=
      ((contDiff_dirCos1D L 0).of_le (by simp)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.of_le le_top)
    match j with
    | 0 => exact ((contDiff_const.mul (Real.contDiff_cosh.comp hx0)).mul hs1).mul hs2
    | 1 => exact ((Real.contDiff_sinh.comp hx0).mul (contDiff_const.mul hc1)).mul hs2
    | 2 => exact ((Real.contDiff_sinh.comp hx0).mul hs1).mul (contDiff_const.mul hc2)
  have hshch : ∀ {x : R3}, x ∈ closedBox3 L →
      |Real.sinh (lam00 * (x 0 + L / 2))| ≤ Real.exp (lam00 * L) ∧
      |Real.cosh (lam00 * (x 0 + L / 2))| ≤ Real.exp (lam00 * L) := fun {x} hx => by
    have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    dsimp only [x0Shift] at hs0 hsL
    have hsh : |Real.sinh (lam00 * (x 0 + L / 2))| ≤ Real.exp (lam00 * L) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam_pos.le hs0)), Real.sinh_eq]
      have h1 : Real.exp (lam00 * (x 0 + L / 2)) ≤ Real.exp (lam00 * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsL hlam_pos.le)
      linarith [Real.exp_pos (-(lam00 * (x 0 + L / 2))), Real.exp_pos (lam00 * L)]
    have hch : |Real.cosh (lam00 * (x 0 + L / 2))| ≤ Real.exp (lam00 * L) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      have h1 : Real.exp (lam00 * (x 0 + L / 2)) ≤ Real.exp (lam00 * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsL hlam_pos.le)
      have h2 : Real.exp (-(lam00 * (x 0 + L / 2))) ≤ Real.exp (lam00 * L) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg hlam_pos.le hs0, mul_nonneg hlam_pos.le hL.le])
      linarith
    exact ⟨hsh, hch⟩
  have hderiv_cos : ∀ t : ℝ,
      HasDerivAt (dirCos1D L 0) (-(Real.pi / L) * dirSine1D L 0 t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * ((0 : ℕ) + 1) * (s + L / 2) / L)
        (Real.pi / L) t := by
      have h1 := ((hasDerivAt_id t).add_const (L / 2)).const_mul (Real.pi * ((0 : ℕ) + 1))
      convert h1.div_const L using 1
      · simp
      · simp
    have hcos := (Real.hasDerivAt_cos _).comp t hlin
    have hmul := hcos.const_mul (Real.sqrt (2 / L))
    convert hmul using 1
    · ext s; unfold dirCos1D; rfl
    · unfold dirSine1D; ring
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hU1_ge : ∀ x ∈ closedBox3 L, ‖gradR3 u₀ x‖ ≤ U₁ := fun x hx =>
    (norm_gradR3_topFaceHarm_le hL 0 0 hx).trans (le_max_right _ _)
  have hcomp_grad : ∀ (j i : Fin 3) {x : R3}, x ∈ closedBox3 L →
      |dirDerivR b3 i (fun y => gradR3 u₀ y j) x| ≤ (2 / L) * lam00 ^ 2 * Real.exp (lam00 * L) := by
    intro j i x hx
    have ⟨hsh, hch⟩ := hshch hx
    have hline : dirDerivR b3 i (fun y => gradR3 u₀ y j) x =
        deriv (fun t : ℝ => gradR3 u₀ (x + t • b3 i) j) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 i) (b3 i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 i)).const_add x
      have hfd0 : HasFDerivAt (fun y => gradR3 u₀ y j)
          (fderiv ℝ (fun y => gradR3 u₀ y j) (x + (0 : ℝ) • b3 i)) (x + (0 : ℝ) • b3 i) := by
        simpa using ((hcd_j j).differentiable one_ne_zero x).hasFDerivAt
      unfold dirDerivR; simpa [Function.comp_def] using (hfd0.comp_hasDerivAt (0 : ℝ) hl).deriv.symm
    rw [hline]
    have hpt_j : ∀ y : R3, gradR3 u₀ y j = _ := congrFun (hgrad_comp j)
    simp_rw [hpt_j]
    have hprod_le : ∀ {c₁ c₂ f₁ f₂ : ℝ}, 0 ≤ c₁ → c₁ ≤ lam00 → 0 ≤ c₂ → c₂ ≤ lam00 →
        |f₁| ≤ Real.sqrt (2 / L) → |f₂| ≤ Real.sqrt (2 / L) →
        ∀ {h_hyp : ℝ}, |h_hyp| ≤ Real.exp (lam00 * L) →
        |c₁ * c₂ * h_hyp * f₁ * f₂| ≤ (2 / L) * lam00 ^ 2 * Real.exp (lam00 * L) := by
      intro c₁ c₂ f₁ f₂ hc1 hc1' hc2 hc2' hf1 hf2 h_hyp hhy
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
      calc c₁ * c₂ * |h_hyp| * |f₁| * |f₂|
          ≤ lam00 * lam00 * Real.exp (lam00 * L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hc1' hc2' hc2 hlam_pos.le)
              hhy (abs_nonneg _) (by positivity)) hf1 (abs_nonneg _) (by positivity))
              hf2 (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lam00 ^ 2 * Real.exp (lam00 * L) := by ring
        _ = (2 / L) * lam00 ^ 2 * Real.exp (lam00 * L) := by rw [hsq2L]
    have hlin0 : HasDerivAt (fun t : ℝ => lam00 * (x 0 + t + L / 2)) lam00 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).add_const (L / 2)).const_mul lam00
    have hadd1 : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hadd2 : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have hs1_hd : HasDerivAt (fun t : ℝ => dirSine1D L 0 (x 1 + t))
        ((Real.pi / L) * dirCos1D L 0 (x 1)) 0 := by
      have h := (hasDerivAt_dirSine1D L 0 (x 1 + 0)).comp (0 : ℝ) hadd1
      simpa [Function.comp_def, Nat.cast_zero, zero_add, mul_one, add_zero] using h
    have hs2_hd : HasDerivAt (fun t : ℝ => dirSine1D L 0 (x 2 + t))
        ((Real.pi / L) * dirCos1D L 0 (x 2)) 0 := by
      have h := (hasDerivAt_dirSine1D L 0 (x 2 + 0)).comp (0 : ℝ) hadd2
      simpa [Function.comp_def, Nat.cast_zero, zero_add, mul_one, add_zero] using h
    have hc1_hd : HasDerivAt (fun t : ℝ => dirCos1D L 0 (x 1 + t))
        (-(Real.pi / L) * dirSine1D L 0 (x 1)) 0 := by
      have h := (hderiv_cos (x 1 + 0)).comp (0 : ℝ) hadd1
      simpa [Function.comp_def, mul_one, add_zero] using h
    have hc2_hd : HasDerivAt (fun t : ℝ => dirCos1D L 0 (x 2 + t))
        (-(Real.pi / L) * dirSine1D L 0 (x 2)) 0 := by
      have h := (hderiv_cos (x 2 + 0)).comp (0 : ℝ) hadd2
      simpa [Function.comp_def, mul_one, add_zero] using h
    have hsh_hd : HasDerivAt (fun t : ℝ => Real.sinh (lam00 * (x 0 + t + L / 2)))
        (Real.cosh (lam00 * (x 0 + L / 2)) * lam00) 0 := by
      simpa [Function.comp_def, add_zero] using (Real.hasDerivAt_sinh _).comp (0 : ℝ) hlin0
    have hch_hd : HasDerivAt (fun t : ℝ => Real.cosh (lam00 * (x 0 + t + L / 2)))
        (Real.sinh (lam00 * (x 0 + L / 2)) * lam00) 0 := by
      simpa [Function.comp_def, add_zero] using (Real.hasDerivAt_cosh _).comp (0 : ℝ) hlin0
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    match j, i with
    | 0, 0 =>
      have hpt : (fun t : ℝ => lam00 * Real.cosh (lam00 * ((x + t • b3 0) 0 + L / 2)) *
          dirSine1D L 0 ((x + t • b3 0) 1) * dirSine1D L 0 ((x + t • b3 0) 2)) =
          fun t => (lam00 * dirSine1D L 0 (x 1) * dirSine1D L 0 (x 2)) *
            Real.cosh (lam00 * (x 0 + t + L / 2)) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hch_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le hlam_pos.le le_rfl hlam_pos.le le_rfl (df_abs_dirSine1D_le 0 (x 1))
          (df_abs_dirSine1D_le 0 (x 2)) hsh
    | 0, 1 =>
      have hpt : (fun t : ℝ => lam00 * Real.cosh (lam00 * ((x + t • b3 1) 0 + L / 2)) *
          dirSine1D L 0 ((x + t • b3 1) 1) * dirSine1D L 0 ((x + t • b3 1) 2)) =
          fun t => (lam00 * Real.cosh (lam00 * (x 0 + L / 2)) * dirSine1D L 0 (x 2)) *
            dirSine1D L 0 (x 1 + t) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hs1_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le hlam_pos.le le_rfl (by positivity) hω_le (abs_dirCos1D_le hL 0 (x 1))
          (df_abs_dirSine1D_le 0 (x 2)) hch
    | 0, 2 =>
      have hpt : (fun t : ℝ => lam00 * Real.cosh (lam00 * ((x + t • b3 2) 0 + L / 2)) *
          dirSine1D L 0 ((x + t • b3 2) 1) * dirSine1D L 0 ((x + t • b3 2) 2)) =
          fun t => (lam00 * Real.cosh (lam00 * (x 0 + L / 2)) * dirSine1D L 0 (x 1)) *
            dirSine1D L 0 (x 2 + t) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hpt, (hs2_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le hlam_pos.le le_rfl (by positivity) hω_le (df_abs_dirSine1D_le 0 (x 1))
          (abs_dirCos1D_le hL 0 (x 2)) hch
    | 1, 0 =>
      have hpt : (fun t : ℝ => Real.sinh (lam00 * ((x + t • b3 0) 0 + L / 2)) *
          ((Real.pi / L) * dirCos1D L 0 ((x + t • b3 0) 1)) * dirSine1D L 0 ((x + t • b3 0) 2)) =
          fun t => ((Real.pi / L) * dirCos1D L 0 (x 1) * dirSine1D L 0 (x 2)) *
            Real.sinh (lam00 * (x 0 + t + L / 2)) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hsh_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le (by positivity) hω_le hlam_pos.le le_rfl (abs_dirCos1D_le hL 0 (x 1))
          (df_abs_dirSine1D_le 0 (x 2)) hch
    | 1, 1 =>
      have hpt : (fun t : ℝ => Real.sinh (lam00 * ((x + t • b3 1) 0 + L / 2)) *
          ((Real.pi / L) * dirCos1D L 0 ((x + t • b3 1) 1)) * dirSine1D L 0 ((x + t • b3 1) 2)) =
          fun t => ((Real.pi / L) * Real.sinh (lam00 * (x 0 + L / 2)) * dirSine1D L 0 (x 2)) *
            dirCos1D L 0 (x 1 + t) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hc1_hd.const_mul _).deriv]
      rw [show (Real.pi / L * Real.sinh (lam00 * (x 0 + L / 2)) * dirSine1D L 0 (x 2)) *
          (-(Real.pi / L) * dirSine1D L 0 (x 1)) =
          -((Real.pi / L) * (Real.pi / L) * Real.sinh (lam00 * (x 0 + L / 2)) *
            dirSine1D L 0 (x 1) * dirSine1D L 0 (x 2)) by ring, abs_neg]
      exact hprod_le (by positivity) hω_le (by positivity) hω_le (df_abs_dirSine1D_le 0 (x 1))
        (df_abs_dirSine1D_le 0 (x 2)) hsh
    | 1, 2 =>
      have hpt : (fun t : ℝ => Real.sinh (lam00 * ((x + t • b3 2) 0 + L / 2)) *
          ((Real.pi / L) * dirCos1D L 0 ((x + t • b3 2) 1)) * dirSine1D L 0 ((x + t • b3 2) 2)) =
          fun t => ((Real.pi / L) * Real.sinh (lam00 * (x 0 + L / 2)) * dirCos1D L 0 (x 1)) *
            dirSine1D L 0 (x 2 + t) := by
        ext t
        simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, h12,
          mul_left_comm, mul_assoc]
      rw [hpt, (hs2_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le (by positivity) hω_le (by positivity) hω_le (abs_dirCos1D_le hL 0 (x 1))
          (abs_dirCos1D_le hL 0 (x 2)) hsh
    | 2, 0 =>
      have hpt : (fun t : ℝ => Real.sinh (lam00 * ((x + t • b3 0) 0 + L / 2)) *
          dirSine1D L 0 ((x + t • b3 0) 1) * ((Real.pi / L) * dirCos1D L 0 ((x + t • b3 0) 2))) =
          fun t => ((Real.pi / L) * dirSine1D L 0 (x 1) * dirCos1D L 0 (x 2)) *
            Real.sinh (lam00 * (x 0 + t + L / 2)) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hsh_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le (by positivity) hω_le hlam_pos.le le_rfl (df_abs_dirSine1D_le 0 (x 1))
          (abs_dirCos1D_le hL 0 (x 2)) hch
    | 2, 1 =>
      have hpt : (fun t : ℝ => Real.sinh (lam00 * ((x + t • b3 1) 0 + L / 2)) *
          dirSine1D L 0 ((x + t • b3 1) 1) * ((Real.pi / L) * dirCos1D L 0 ((x + t • b3 1) 2))) =
          fun t => ((Real.pi / L) * Real.sinh (lam00 * (x 0 + L / 2)) * dirCos1D L 0 (x 2)) *
            dirSine1D L 0 (x 1 + t) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hs1_hd.const_mul _).deriv]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hprod_le (by positivity) hω_le (by positivity) hω_le (abs_dirCos1D_le hL 0 (x 1))
          (abs_dirCos1D_le hL 0 (x 2)) hsh
    | 2, 2 =>
      have hpt : (fun t : ℝ => Real.sinh (lam00 * ((x + t • b3 2) 0 + L / 2)) *
          dirSine1D L 0 ((x + t • b3 2) 1) * ((Real.pi / L) * dirCos1D L 0 ((x + t • b3 2) 2))) =
          fun t => ((Real.pi / L) * Real.sinh (lam00 * (x 0 + L / 2)) * dirSine1D L 0 (x 1)) *
            dirCos1D L 0 (x 2 + t) := by
        ext t; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring
      rw [hpt, (hc2_hd.const_mul _).deriv]
      rw [show (Real.pi / L * Real.sinh (lam00 * (x 0 + L / 2)) * dirSine1D L 0 (x 1)) *
          (-(Real.pi / L) * dirSine1D L 0 (x 2)) =
          -((Real.pi / L) * (Real.pi / L) * Real.sinh (lam00 * (x 0 + L / 2)) *
            dirSine1D L 0 (x 1) * dirSine1D L 0 (x 2)) by ring, abs_neg]
      exact hprod_le (by positivity) hω_le (by positivity) hω_le (df_abs_dirSine1D_le 0 (x 1))
        (df_abs_dirSine1D_le 0 (x 2)) hsh
  refine ⟨fun x hx =>
      (DisjointFaceSemilinearStability3D.abs_topFaceHarm_le hL 0 0 hx).trans (le_max_right _ _),
    hU1_ge, hcd_j, fun j x hx => ?_, fun j x hx => ?_⟩
  · have hle : |gradR3 u₀ x j| ≤ ‖gradR3 u₀ x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradR3 u₀ x) j
    exact hle.trans (hU1_ge x hx)
  · refine (le_trans ?_ (le_max_right 1 _))
    set B := (2 / L) * lam00 ^ 2 * Real.exp (lam00 * L)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hsq : ‖gradR3 (fun y => gradR3 u₀ y j) x‖ ^ 2 ≤ (3 * B) ^ 2 := by
      rw [df_norm_gradR3_sq_eq, Fin.sum_univ_three]
      have h0 : dirDerivR b3 0 (fun y => gradR3 u₀ y j) x ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_grad j 0 hx) 2
      have h1 : dirDerivR b3 1 (fun y => gradR3 u₀ y j) x ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_grad j 1 hx) 2
      have h2 : dirDerivR b3 2 (fun y => gradR3 u₀ y j) x ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp_grad j 2 hx) 2
      nlinarith [sq_nonneg B]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans_eq (by dsimp only [B]; ring)

/-- Coordinatewise `C¹` and directional derivative bounds extracted from an intrinsic Fréchet
derivative bound `‖fderiv ℝ F x‖ ≤ M_dF` on a vector field `F : R3 → R3`. -/
private lemma df_C1_bounds_of_fderiv_vec {L M_F M_dF : ℝ} {F : R3 → R3}
    (hF_cd : ContDiff ℝ 1 F)
    (hF_b : ∀ x ∈ closedBox3 L, ‖F x‖ ≤ M_F)
    (hdF_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ F x‖ ≤ M_dF) :
    (∀ j : Fin 3, ContDiff ℝ 1 (fun x => F x j)) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, |F x j| ≤ M_F) ∧
    (∀ j i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i (fun y => F y j) x| ≤ M_dF) := by
  refine ⟨fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top).comp hF_cd,
    fun j x hx => by
      have h1 : |F x j| ≤ ‖F x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F x) j
      exact h1.trans (hF_b x hx),
    fun j i x hx => ?_⟩
  have hcomp : fderiv ℝ (fun y => F y j) x =
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ F x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      (hF_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
  unfold dirDerivR; rw [hcomp, ContinuousLinearMap.comp_apply]
  have h1 : |(fderiv ℝ F x (b3 i)) j| ≤ ‖fderiv ℝ F x (b3 i)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ F x (b3 i)) j
  have h2 : ‖fderiv ℝ F x (b3 i)‖ ≤ ‖fderiv ℝ F x‖ * ‖b3 i‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [b3.orthonormal.1 i, mul_one] at h2
  exact (h1.trans h2).trans (hdF_b x hx)

/-- Directional derivative bound extracted from `‖fderiv ℝ f x‖ ≤ M_df` on a scalar `f : R3 → ℝ`. -/
private lemma df_C1_bounds_of_fderiv_scalar {L M_df : ℝ} {f : R3 → ℝ}
    (hdf_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ f x‖ ≤ M_df) :
    ∀ i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i f x| ≤ M_df := fun i x hx => by
  unfold dirDerivR
  have h1 : |fderiv ℝ f x (b3 i)| ≤ ‖fderiv ℝ f x‖ * ‖b3 i‖ := by
    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (b3 i)
  rw [b3.orthonormal.1 i, mul_one] at h1
  exact h1.trans (hdf_b x hx)

/-- Explicit `C¹` bounds for the `(k + 1)`-th order effective convection field
`Ṽ x = u₀ x ^ (k - 1) • (A k x - B_vec k x)` and effective reaction potential
`Q̃ x = (k + 1) u₀ x ^ (k - 1) (q_{k+1} - p_{k+1}) + (k - 1) u₀ x ^ (k - 2) ⟨A_k - B_k, ∇u₀⟩`,
requiring ONLY `ContDiff ℝ 1` on `A_k, B_k, q_{k+1}, p_{k+1}`. -/
private lemma df_Vtilde_Qtilde_C1_bounds {L M_A M_dA M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    {k : ℕ} (hk1 : 1 ≤ k)
    {Ak Bk : R3 → R3} {qk1 pk1 : R3 → ℝ}
    (hA_cd : ContDiff ℝ 1 Ak) (hA_b : ∀ x ∈ closedBox3 L, ‖Ak x‖ ≤ M_A)
    (hdA_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ Ak x‖ ≤ M_dA)
    (hB_cd : ContDiff ℝ 1 Bk) (hB_b : ∀ x ∈ closedBox3 L, ‖Bk x‖ ≤ M_A)
    (hdB_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ Bk x‖ ≤ M_dA)
    (hq_cd : ContDiff ℝ 1 qk1) (hq_b : ∀ x ∈ closedBox3 L, |qk1 x| ≤ M_q)
    (hdq_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ qk1 x‖ ≤ M_dq)
    (hp_cd : ContDiff ℝ 1 pk1) (hp_b : ∀ x ∈ closedBox3 L, |pk1 x| ≤ M_q)
    (hdp_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ pk1 x‖ ≤ M_dq) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let lam00 : ℝ := faceHarmFreq L 0 0
    let U₀ : ℝ := max 1 ((2 / L) * Real.exp (lam00 * L))
    let U₁ : ℝ := max 1 ((6 / L) * lam00 * Real.exp (lam00 * L))
    let U₂ : ℝ := max 1 ((6 / L) * lam00 ^ 2 * Real.exp (lam00 * L))
    let M_V : ℝ := 2 * U₀ ^ k * M_A
    let M_dV : ℝ := 2 * U₀ ^ k * ((k : ℝ) * U₁ * M_A + M_dA)
    let M_Q : ℝ := 2 * ((k : ℝ) + 1) * U₀ ^ k * (M_q + U₁ * M_A)
    let M_dQ : ℝ := 6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k *
      (U₁ * M_q + M_dq + (U₁ ^ 2 + U₂) * M_A + U₁ * M_dA)
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (Ak x - Bk x)
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (qk1 x - pk1 x) +
        ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) * ⟪Ak x - Bk x, gradR3 u₀ x⟫_ℝ
    (∀ j : Fin 3, ContDiff ℝ 1 (fun x => Vtilde x j)) ∧
    ContDiff ℝ 1 Qtilde ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, |Vtilde x j| ≤ M_V) ∧
    (∀ j i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i (fun y => Vtilde y j) x| ≤ M_dV) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖gradR3 (fun y => Vtilde y j) x‖ ≤ 3 * M_dV) ∧
    (∀ x ∈ closedBox3 L, |Qtilde x| ≤ M_Q) ∧
    (∀ i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i Qtilde x| ≤ M_dQ) := by
  intro u₀ lam00 U₀ U₁ U₂ M_V M_dV M_Q M_dQ Vtilde Qtilde
  have ⟨hu₀_b, hgu₀_b, hgu₀_cd, hgu₀_cb, hggu₀_b⟩ := df_topFaceHarm_zero_zero_C2_bounds hL
  have hU₀_1 : 1 ≤ U₀ := le_max_left _ _
  have hU₁_1 : 1 ≤ U₁ := le_max_left _ _
  have hU₂_1 : 1 ≤ U₂ := le_max_left _ _
  have hpow_le : ∀ {m : ℕ}, m ≤ k → ∀ {x : R3}, x ∈ closedBox3 L → |u₀ x ^ m| ≤ U₀ ^ k := by
    intro m hm x hx
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hu₀_b x hx) m).trans
      (pow_le_pow_right₀ hU₀_1 hm)
  have hu₀_cd : ContDiff ℝ 1 u₀ := (contDiff_topFaceHarm L 0 0).of_le (by norm_num)
  have hAB_cd : ContDiff ℝ 1 (fun x => Ak x - Bk x) := hA_cd.sub hB_cd
  have hAB_b : ∀ x ∈ closedBox3 L, ‖Ak x - Bk x‖ ≤ 2 * M_A := fun x hx =>
    (norm_sub_le _ _).trans (by linarith [hA_b x hx, hB_b x hx])
  have hdAB_b : ∀ x ∈ closedBox3 L, ‖fderiv ℝ (fun y => Ak y - Bk y) x‖ ≤ 2 * M_dA := fun x hx => by
    have hfd := ((hA_cd.differentiable one_ne_zero x).hasFDerivAt.sub
      (hB_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change ‖fderiv ℝ (Ak - Bk) x‖ ≤ 2 * M_dA
    rw [hfd]
    exact (norm_sub_le _ _).trans (by linarith [hdA_b x hx, hdB_b x hx])
  have ⟨hAB_ccd, hAB_cb, hAB_cdb⟩ := df_C1_bounds_of_fderiv_vec hAB_cd hAB_b hdAB_b
  have hqp_cd : ContDiff ℝ 1 (fun x => qk1 x - pk1 x) := hq_cd.sub hp_cd
  have hqp_b : ∀ x ∈ closedBox3 L, |qk1 x - pk1 x| ≤ 2 * M_q := fun x hx =>
    (abs_sub _ _).trans (by linarith [hq_b x hx, hp_b x hx])
  have hdqp_b : ∀ i : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR b3 i (fun y => qk1 y - pk1 y) x| ≤ 2 * M_dq :=
    df_C1_bounds_of_fderiv_scalar fun x hx => by
      have hfd := ((hq_cd.differentiable one_ne_zero x).hasFDerivAt.sub
        (hp_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
      change ‖fderiv ℝ (qk1 - pk1) x‖ ≤ 2 * M_dq
      rw [hfd]; exact (norm_sub_le _ _).trans (by linarith [hdq_b x hx, hdp_b x hx])
  -- Helper: directional derivative of `u₀ ^ m * g`
  have hdir_pow_mul : ∀ (m : ℕ) (hm : m ≤ k) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g)
      {Mg Mdg : ℝ} (hMg : 0 ≤ Mg) (hMdg : 0 ≤ Mdg)
      (hg_b : ∀ x ∈ closedBox3 L, |g x| ≤ Mg)
      (hdg_b : ∀ i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i g x| ≤ Mdg),
      ∀ i : Fin 3, ∀ x ∈ closedBox3 L,
        |dirDerivR b3 i (fun y => u₀ y ^ m * g y) x| ≤
          U₀ ^ k * ((m : ℝ) * U₁ * Mg + Mdg) := by
    intro m hm g hg Mg Mdg hMg hMdg hg_b hdg_b i x hx
    have hfd_pow : HasFDerivAt (fun y => u₀ y ^ m)
        (((m : ℝ) * u₀ x ^ (m - 1)) • fderiv ℝ u₀ x) x :=
      (hasDerivAt_pow m (u₀ x)).comp_hasFDerivAt x
        (hu₀_cd.differentiable one_ne_zero x).hasFDerivAt
    have hfd_mul := (hfd_pow.mul (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
    unfold dirDerivR
    change |fderiv ℝ ((fun y => u₀ y ^ m) * g) x (b3 i)| ≤ _
    rw [hfd_mul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hdu : |fderiv ℝ u₀ x (b3 i)| ≤ U₁ := by
      have h1 : fderiv ℝ u₀ x (b3 i) = gradR3 u₀ x i := (df_gradR3_apply_eq_dirDerivR u₀ x i).symm
      rw [h1]; exact hgu₀_cb i x hx
    have h1 : |u₀ x ^ m * fderiv ℝ g x (b3 i)| ≤ U₀ ^ k * Mdg := by
      rw [abs_mul]
      exact mul_le_mul (hpow_le hm hx) (hdg_b i x hx) (abs_nonneg _) (by positivity)
    have h2 : |g x * ((m : ℝ) * u₀ x ^ (m - 1) * fderiv ℝ u₀ x (b3 i))| ≤
        U₀ ^ k * ((m : ℝ) * U₁ * Mg) := by
      rw [abs_mul, abs_mul, abs_mul,
        show |(m : ℝ)| = (m : ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]
      have hpm : |u₀ x ^ (m - 1)| ≤ U₀ ^ k := hpow_le (by omega) hx
      calc |g x| * ((m : ℝ) * |u₀ x ^ (m - 1)| * |fderiv ℝ u₀ x (b3 i)|)
          ≤ Mg * ((m : ℝ) * U₀ ^ k * U₁) :=
            mul_le_mul (hg_b x hx)
              (mul_le_mul (mul_le_mul_of_nonneg_left hpm (Nat.cast_nonneg m)) hdu
                (abs_nonneg _) (by positivity))
              (by positivity) hMg
        _ = U₀ ^ k * ((m : ℝ) * U₁ * Mg) := by ring
    linarith [abs_add_le (u₀ x ^ m * fderiv ℝ g x (b3 i))
      (g x * ((m : ℝ) * u₀ x ^ (m - 1) * fderiv ℝ u₀ x (b3 i)))]
  have hV_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => Vtilde x j) := fun j => by
    have hrew : (fun x => Vtilde x j) = fun x => u₀ x ^ (k - 1) * (Ak x - Bk x) j := by
      ext x; rfl
    rw [hrew]; exact (hu₀_cd.pow (k - 1)).mul (hAB_ccd j)
  have hV_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, |Vtilde x j| ≤ M_V := fun j x hx => by
    change |u₀ x ^ (k - 1) * (Ak x - Bk x) j| ≤ M_V
    rw [abs_mul]
    calc |u₀ x ^ (k - 1)| * |(Ak x - Bk x) j|
        ≤ U₀ ^ k * (2 * M_A) :=
          mul_le_mul (hpow_le (by omega) hx) (hAB_cb j x hx) (abs_nonneg _) (by positivity)
      _ = M_V := by dsimp only [M_V]; ring
  have hV_db : ∀ j i : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR b3 i (fun y => Vtilde y j) x| ≤ M_dV := fun j i x hx => by
    have hrew : (fun y => Vtilde y j) = fun y => u₀ y ^ (k - 1) * (Ak y - Bk y) j := by
      ext y; rfl
    rw [hrew]
    refine (hdir_pow_mul (k - 1) (by omega) (hAB_ccd j) (by positivity) (by positivity)
      (hAB_cb j) (hAB_cdb j) i x hx).trans ?_
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h1 : ((k - 1 : ℕ) : ℝ) * U₁ * (2 * M_A) ≤ (k : ℝ) * U₁ * (2 * M_A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le (by positivity)) (by positivity)
    calc U₀ ^ k * (((k - 1 : ℕ) : ℝ) * U₁ * (2 * M_A) + 2 * M_dA)
        ≤ U₀ ^ k * ((k : ℝ) * U₁ * (2 * M_A) + 2 * M_dA) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M_dV := by dsimp only [M_dV]; ring
  have hV_gb : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
      ‖gradR3 (fun y => Vtilde y j) x‖ ≤ 3 * M_dV := fun j x hx => by
    have hMdV_nn : 0 ≤ M_dV := by dsimp only [M_dV]; positivity
    have hsq : ‖gradR3 (fun y => Vtilde y j) x‖ ^ 2 ≤ (3 * M_dV) ^ 2 := by
      rw [df_norm_gradR3_sq_eq, Fin.sum_univ_three]
      have h0 : dirDerivR b3 0 (fun y => Vtilde y j) x ^ 2 ≤ M_dV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_db j 0 x hx) 2
      have h1 : dirDerivR b3 1 (fun y => Vtilde y j) x ^ 2 ≤ M_dV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_db j 1 x hx) 2
      have h2 : dirDerivR b3 2 (fun y => Vtilde y j) x ^ 2 ≤ M_dV ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_db j 2 x hx) 2
      nlinarith [sq_nonneg M_dV]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  -- Inner product term `g_in x = ⟪Ak x - Bk x, gradR3 u₀ x⟫_ℝ`:
  let g_in : R3 → ℝ := fun x => ∑ m : Fin 3, (Ak x - Bk x) m * gradR3 u₀ x m
  have hg_in_eq : ∀ x, ⟪Ak x - Bk x, gradR3 u₀ x⟫_ℝ = g_in x := fun x => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_; simp [mul_comm]
  have hg_in_cd : ContDiff ℝ 1 g_in :=
    ContDiff.sum fun m _ => (hAB_ccd m).mul (hgu₀_cd m)
  have hg_in_b : ∀ x ∈ closedBox3 L, |g_in x| ≤ 2 * U₁ * M_A := fun x hx => by
    rw [← hg_in_eq x]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hAB_b x hx) (hgu₀_b x hx) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hdg_in_b : ∀ i : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR b3 i g_in x| ≤ 6 * (U₁ * M_dA + U₂ * M_A) := fun i x hx => by
    have hfd_sum : fderiv ℝ g_in x =
        ∑ m : Fin 3, fderiv ℝ (fun y => (Ak y - Bk y) m * gradR3 u₀ y m) x := by
      have hhas : HasFDerivAt g_in
          (∑ m : Fin 3, fderiv ℝ (fun y => (Ak y - Bk y) m * gradR3 u₀ y m) x) x :=
        HasFDerivAt.fun_sum fun m _ =>
          (((hAB_ccd m).mul (hgu₀_cd m)).differentiable one_ne_zero x).hasFDerivAt
      exact hhas.fderiv
    unfold dirDerivR; rw [hfd_sum, sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m : Fin 3,
        |fderiv ℝ (fun y => (Ak y - Bk y) m * gradR3 u₀ y m) x (b3 i)| ≤
          2 * (U₁ * M_dA + U₂ * M_A) := fun m => by
      have hfdm := (((hAB_ccd m).differentiable one_ne_zero x).hasFDerivAt.mul
        ((hgu₀_cd m).differentiable one_ne_zero x).hasFDerivAt).fderiv
      change |fderiv ℝ ((fun y => (Ak y - Bk y) m) * (fun y => gradR3 u₀ y m)) x (b3 i)| ≤ _
      rw [hfdm]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hgg_i : |fderiv ℝ (fun y => gradR3 u₀ y m) x (b3 i)| ≤ U₂ := by
        have h1 : fderiv ℝ (fun y => gradR3 u₀ y m) x (b3 i) =
            gradR3 (fun y => gradR3 u₀ y m) x i :=
          (df_gradR3_apply_eq_dirDerivR (fun y => gradR3 u₀ y m) x i).symm
        rw [h1]
        have hle : |gradR3 (fun y => gradR3 u₀ y m) x i| ≤
            ‖gradR3 (fun y => gradR3 u₀ y m) x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradR3 (fun y => gradR3 u₀ y m) x) i
        exact hle.trans (hggu₀_b m x hx)
      have ha : |(Ak x - Bk x) m * fderiv ℝ (fun y => gradR3 u₀ y m) x (b3 i)| ≤
          2 * U₂ * M_A := by
        rw [abs_mul]
        exact (mul_le_mul (hAB_cb m x hx) hgg_i (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hb : |gradR3 u₀ x m * fderiv ℝ (fun y => (Ak y - Bk y) m) x (b3 i)| ≤
          2 * U₁ * M_dA := by
        rw [abs_mul]
        exact (mul_le_mul (hgu₀_cb m x hx) (hAB_cdb m i x hx)
          (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      linarith [abs_add_le ((Ak x - Bk x) m * fderiv ℝ (fun y => gradR3 u₀ y m) x (b3 i))
        (gradR3 u₀ x m * fderiv ℝ (fun y => (Ak y - Bk y) m) x (b3 i))]
    have hsum3 : ∑ m : Fin 3, (2 * (U₁ * M_dA + U₂ * M_A)) = 6 * (U₁ * M_dA + U₂ * M_A) := by
      rw [Fin.sum_univ_three]; ring
    exact (Finset.sum_le_sum fun m _ => hterm m).trans_eq hsum3
  have hQ_rew : Qtilde = fun x =>
      ((k : ℝ) + 1) * (u₀ x ^ (k - 1) * (qk1 x - pk1 x)) +
        ((k - 1 : ℕ) : ℝ) * (u₀ x ^ (k - 2) * g_in x) := by
    ext x; dsimp only [Qtilde]; rw [hg_in_eq x]; ring
  have hQ_cd : ContDiff ℝ 1 Qtilde := by
    rw [hQ_rew]
    exact (contDiff_const.mul ((hu₀_cd.pow (k - 1)).mul hqp_cd)).add
      (contDiff_const.mul ((hu₀_cd.pow (k - 2)).mul hg_in_cd))
  have hQ_b : ∀ x ∈ closedBox3 L, |Qtilde x| ≤ M_Q := fun x hx => by
    rw [hQ_rew]
    have h1 : |((k : ℝ) + 1) * (u₀ x ^ (k - 1) * (qk1 x - pk1 x))| ≤
        2 * ((k : ℝ) + 1) * U₀ ^ k * M_q := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      calc ((k : ℝ) + 1) * (|u₀ x ^ (k - 1)| * |qk1 x - pk1 x|)
          ≤ ((k : ℝ) + 1) * (U₀ ^ k * (2 * M_q)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hpow_le (by omega) hx) (hqp_b x hx) (abs_nonneg _) (by positivity))
              (by positivity)
        _ = 2 * ((k : ℝ) + 1) * U₀ ^ k * M_q := by ring
    have h2 : |((k - 1 : ℕ) : ℝ) * (u₀ x ^ (k - 2) * g_in x)| ≤
        2 * ((k : ℝ) + 1) * U₀ ^ k * (U₁ * M_A) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        linarith
      calc ((k - 1 : ℕ) : ℝ) * (|u₀ x ^ (k - 2)| * |g_in x|)
          ≤ ((k : ℝ) + 1) * (U₀ ^ k * (2 * U₁ * M_A)) :=
            mul_le_mul hk_le
              (mul_le_mul (hpow_le (by omega) hx) (hg_in_b x hx) (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * ((k : ℝ) + 1) * U₀ ^ k * (U₁ * M_A) := by ring
    have htri := abs_add_le (((k : ℝ) + 1) * (u₀ x ^ (k - 1) * (qk1 x - pk1 x)))
      (((k - 1 : ℕ) : ℝ) * (u₀ x ^ (k - 2) * g_in x))
    dsimp only [M_Q]; linarith
  have hQ_db : ∀ i : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 i Qtilde x| ≤ M_dQ := fun i x hx => by
    rw [hQ_rew]
    have hcd1 : ContDiff ℝ 1 (fun y => u₀ y ^ (k - 1) * (qk1 y - pk1 y)) :=
      (hu₀_cd.pow (k - 1)).mul hqp_cd
    have hcd2 : ContDiff ℝ 1 (fun y => u₀ y ^ (k - 2) * g_in y) :=
      (hu₀_cd.pow (k - 2)).mul hg_in_cd
    have hfd := (((hcd1.differentiable one_ne_zero x).hasFDerivAt.const_mul ((k : ℝ) + 1)).add
      ((hcd2.differentiable one_ne_zero x).hasFDerivAt.const_mul ((k - 1 : ℕ) : ℝ))).fderiv
    unfold dirDerivR
    change |fderiv ℝ ((fun y => ((k : ℝ) + 1) * (u₀ y ^ (k - 1) * (qk1 y - pk1 y))) +
      (fun y => ((k - 1 : ℕ) : ℝ) * (u₀ y ^ (k - 2) * g_in y))) x (b3 i)| ≤ _
    rw [hfd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hd1 := hdir_pow_mul (k - 1) (by omega) hqp_cd (by positivity) (by positivity) hqp_b hdqp_b
      i x hx
    have hd2 := hdir_pow_mul (k - 2) (by omega) hg_in_cd (by positivity) (by positivity) hg_in_b
      hdg_in_b i x hx
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have hk2_le : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      have : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
      linarith
    have ht1 : |((k : ℝ) + 1) * fderiv ℝ (fun y => u₀ y ^ (k - 1) * (qk1 y - pk1 y)) x (b3 i)| ≤
        6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k * (U₁ * M_q + M_dq) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hsub : ((k - 1 : ℕ) : ℝ) * U₁ * (2 * M_q) + 2 * M_dq ≤
          6 * ((k : ℝ) + 1) * (U₁ * M_q + M_dq) := by
        have h1 : ((k - 1 : ℕ) : ℝ) * (2 * U₁ * M_q) ≤ ((k : ℝ) + 1) * (2 * U₁ * M_q) :=
          mul_le_mul_of_nonneg_right hk1_le (by positivity)
        have h2 : 2 * M_dq ≤ 6 * ((k : ℝ) + 1) * M_dq := by
          nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]]
        have h3 : 0 ≤ 4 * ((k : ℝ) + 1) * (U₁ * M_q) := by positivity
        linarith [show ((k - 1 : ℕ) : ℝ) * U₁ * (2 * M_q) = ((k - 1 : ℕ) : ℝ) * (2 * U₁ * M_q) by
          ring]
      calc ((k : ℝ) + 1) * |dirDerivR b3 i (fun y => u₀ y ^ (k - 1) * (qk1 y - pk1 y)) x|
          ≤ ((k : ℝ) + 1) * (U₀ ^ k * (((k - 1 : ℕ) : ℝ) * U₁ * (2 * M_q) + 2 * M_dq)) :=
            mul_le_mul_of_nonneg_left hd1 (by positivity)
        _ ≤ ((k : ℝ) + 1) * (U₀ ^ k * (6 * ((k : ℝ) + 1) * (U₁ * M_q + M_dq))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
        _ = 6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k * (U₁ * M_q + M_dq) := by ring
    have ht2 : |((k - 1 : ℕ) : ℝ) * fderiv ℝ (fun y => u₀ y ^ (k - 2) * g_in y) x (b3 i)| ≤
        6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k * ((U₁ ^ 2 + U₂) * M_A + U₁ * M_dA) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsub : ((k - 2 : ℕ) : ℝ) * U₁ * (2 * U₁ * M_A) + 6 * (U₁ * M_dA + U₂ * M_A) ≤
          6 * ((k : ℝ) + 1) * ((U₁ ^ 2 + U₂) * M_A + U₁ * M_dA) := by
        have h1 : ((k - 2 : ℕ) : ℝ) * (2 * U₁ ^ 2 * M_A) ≤ ((k : ℝ) + 1) * (2 * U₁ ^ 2 * M_A) :=
          mul_le_mul_of_nonneg_right hk2_le (by positivity)
        have h1k : (1 : ℝ) ≤ (k : ℝ) + 1 := by
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have h2 : 6 * (U₁ * M_dA + U₂ * M_A) ≤ 6 * ((k : ℝ) + 1) * (U₁ * M_dA + U₂ * M_A) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 6) h1k) (by positivity)
        have h3 : 0 ≤ 4 * ((k : ℝ) + 1) * (U₁ ^ 2 * M_A) := by positivity
        linarith [show ((k - 2 : ℕ) : ℝ) * U₁ * (2 * U₁ * M_A) =
          ((k - 2 : ℕ) : ℝ) * (2 * U₁ ^ 2 * M_A) by ring]
      calc ((k - 1 : ℕ) : ℝ) * |dirDerivR b3 i (fun y => u₀ y ^ (k - 2) * g_in y) x|
          ≤ ((k : ℝ) + 1) * (U₀ ^ k * (((k - 2 : ℕ) : ℝ) * U₁ * (2 * U₁ * M_A) +
              6 * (U₁ * M_dA + U₂ * M_A))) :=
            mul_le_mul hk1_le hd2 (abs_nonneg _) (by positivity)
        _ ≤ ((k : ℝ) + 1) * (U₀ ^ k * (6 * ((k : ℝ) + 1) * ((U₁ ^ 2 + U₂) * M_A + U₁ * M_dA))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
        _ = 6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k * ((U₁ ^ 2 + U₂) * M_A + U₁ * M_dA) := by ring
    have htri := abs_add_le
      (((k : ℝ) + 1) * fderiv ℝ (fun y => u₀ y ^ (k - 1) * (qk1 y - pk1 y)) x (b3 i))
      (((k - 1 : ℕ) : ℝ) * fderiv ℝ (fun y => u₀ y ^ (k - 2) * g_in y) x (b3 i))
    dsimp only [M_dQ]
    linarith [show 6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k *
        (U₁ * M_q + M_dq + (U₁ ^ 2 + U₂) * M_A + U₁ * M_dA) =
      6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k * (U₁ * M_q + M_dq) +
      6 * ((k : ℝ) + 1) ^ 2 * U₀ ^ k * ((U₁ ^ 2 + U₂) * M_A + U₁ * M_dA) by ring]
  exact ⟨hV_cd, hQ_cd, hV_b, hV_db, hV_gb, hQ_b, hQ_db⟩

/-! #### Stage 1 Probe DtN Cancellation & Double-Log Convection Stability -/

/-- Elementary exponential/logarithm lower bounds for `0 < δ ≤ exp (-27)`. -/
private lemma df_log_log_log_gt_one {δ : ℝ} (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) :
    27 ≤ Real.log (1 / δ) ∧
    3 < Real.log (Real.log (1 / δ)) ∧
    1 < Real.log (Real.log (Real.log (1 / δ))) := by
  have h1 : 27 ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    have := Real.log_le_log hδ hδ27
    rwa [Real.log_exp] at this
  have he3 : Real.exp 3 < 27 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ he1 hpos (by decide)
      _ < 27 := by norm_num
  have h2 : 3 < Real.log (Real.log (1 / δ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have h3 : 1 < Real.log (Real.log (Real.log (1 / δ))) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  exact ⟨h1, h2, h3⟩

/-- Elementary Taylor monomial bounds `u ^ 2 / 2 ≤ exp u` and `u ^ 7 / 5040 ≤ exp u` for `0 ≤ u`. -/
private lemma df_pow_le_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 ≤ Real.exp u ∧ u ^ 4 / 24 ≤ Real.exp u ∧ u ^ 7 / 5040 ≤ Real.exp u := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum := Real.sum_le_exp_of_nonneg hu 3
    have hle : u ^ 2 / (Nat.factorial 2 : ℝ) ≤
        ∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => u ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 2 < 3))
    have hf : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf] at hle; linarith
  · have hsum := Real.sum_le_exp_of_nonneg hu 5
    have hle : u ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ i ∈ Finset.range 5, u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => u ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 4 < 5))
    have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf] at hle; linarith
  · have hsum := Real.sum_le_exp_of_nonneg hu 8
    have hle : u ^ 7 / (Nat.factorial 7 : ℝ) ≤
        ∑ i ∈ Finset.range 8, u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => u ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 7 < 8))
    have hf : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf] at hle; linarith

noncomputable def dfCB1 (L : ℝ) : ℝ :=
  max (dfBgHarmBound L) (((2 / L) + 30 * Real.pi / L ^ 2) * convVolConst L)

noncomputable def dfCdtn (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  convLinConst L M_A M_q N k * dfCB1 L ^ (k + 1) *
    (16 * Real.sqrt (L ^ 3) / L) * (1 + 18 * Real.pi / L)

private lemma dfCdtn_nonneg {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N k : ℕ) : 0 ≤ dfCdtn L M_A M_q N k := by
  unfold dfCdtn
  have hcl : 0 ≤ convLinConst L M_A M_q N k := convLinConst_nonneg hMA hMq N k
  have hcb1 : 0 ≤ dfCB1 L :=
    le_trans zero_le_one ((one_le_dfBgHarmBound L).trans (le_max_left _ _))
  positivity

/-- Shared opposite-face DtN probe bound with exact `exp(-lam0 * L) * exp(lam0 * L) = 1`
cancellation, valid for all 5 Stage-1 configurations AND Stage-2 symmetric probes! -/
private lemma df_oppositeFace_probe_dtn_bound
    {L M_A M_q δ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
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
    {a₁ a₂ b₁ b₂ d₁ d₂ N_idx : ℕ} (hN1 : 1 ≤ N_idx)
    (ha₁ : a₁ ≤ 2 * N_idx) (ha₂ : a₂ ≤ 2 * N_idx)
    (hb₁ : b₁ ≤ 2 * N_idx) (hb₂ : b₂ ≤ 2 * N_idx)
    (hd₁ : d₁ ≤ 5 * N_idx) (hd₂ : d₂ ≤ 5 * N_idx)
    (hN_le : (N_idx : ℝ) ≤ Real.log (1 / δ) / (80 * ((k : ℝ) + 2) ^ 2)) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
        ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) *
          ⟪A k x - B_vec k x, gradR3 (topFaceHarm L 0 0) x⟫_ℝ
    |8 * Real.exp (-faceHarmFreq L d₁ d₂ * L) * ∫ x in boxSetND b3 L,
        (⟪Vtilde x, topFaceHarm L b₁ b₂ x • gradR3 (topFaceHarm L a₁ a₂) x +
            topFaceHarm L a₁ a₂ x • gradR3 (topFaceHarm L b₁ b₂) x⟫_ℝ +
          Qtilde x * topFaceHarm L a₁ a₂ x * topFaceHarm L b₁ b₂ x) *
        botFaceHarm L d₁ d₂ x| ≤
      dfCdtn L M_A M_q N k * (N_idx : ℝ) *
        Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
  intro u₀ Vtilde Qtilde
  set C_B1 : ℝ := dfCB1 L
  set C_dtn : ℝ := dfCdtn L M_A M_q N k
  have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
  have hCB1_ge1 : 1 ≤ C_B1 := (one_le_dfBgHarmBound L).trans (le_max_left _ _)
  have hfreq_top : ∀ {m₁ m₂ : ℕ}, m₁ ≤ 2 * N_idx → m₂ ≤ 2 * N_idx →
      faceHarmFreq L m₁ m₂ ≤ (5 * Real.pi / L) * (N_idx : ℝ) := fun {m₁ m₂} hm1 hm2 => by
    have h1 : (m₁ : ℝ) + 1 ≤ 3 * (N_idx : ℝ) := by
      have : (m₁ : ℝ) ≤ 2 * (N_idx : ℝ) := by exact_mod_cast hm1
      linarith
    have h2 : (m₂ : ℝ) + 1 ≤ 3 * (N_idx : ℝ) := by
      have : (m₂ : ℝ) ≤ 2 * (N_idx : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq : faceHarmFreq L m₁ m₂ ^ 2 ≤ ((5 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
      rw [faceHarmFreq_sq]
      have ha : (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 ≤ ((3 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc Real.pi * ((m₁ : ℝ) + 1) / L ≤ Real.pi * (3 * (N_idx : ℝ)) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hL.le
          _ = (3 * Real.pi / L) * (N_idx : ℝ) := by ring
      have hb : (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 ≤ ((3 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc Real.pi * ((m₂ : ℝ) + 1) / L ≤ Real.pi * (3 * (N_idx : ℝ)) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le) hL.le
          _ = (3 * Real.pi / L) * (N_idx : ℝ) := by ring
      have hnn : 0 ≤ ((Real.pi / L) * (N_idx : ℝ)) ^ 2 := sq_nonneg _
      linarith [show ((3 * Real.pi / L) * (N_idx : ℝ)) ^ 2 =
          9 * ((Real.pi / L) * (N_idx : ℝ)) ^ 2 by ring,
        show ((5 * Real.pi / L) * (N_idx : ℝ)) ^ 2 =
          25 * ((Real.pi / L) * (N_idx : ℝ)) ^ 2 by ring]
    exact (sq_le_sq₀ (faceHarmFreq_pos hL m₁ m₂).le (by positivity)).mp hsq
  have hfreq_bot : faceHarmFreq L d₁ d₂ ≤ (9 * Real.pi / L) * (N_idx : ℝ) := by
    have h1 : (d₁ : ℝ) + 1 ≤ 6 * (N_idx : ℝ) := by
      have : (d₁ : ℝ) ≤ 5 * (N_idx : ℝ) := by exact_mod_cast hd₁
      linarith
    have h2 : (d₂ : ℝ) + 1 ≤ 6 * (N_idx : ℝ) := by
      have : (d₂ : ℝ) ≤ 5 * (N_idx : ℝ) := by exact_mod_cast hd₂
      linarith
    have hsq : faceHarmFreq L d₁ d₂ ^ 2 ≤ ((9 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
      rw [faceHarmFreq_sq]
      have ha : (Real.pi * ((d₁ : ℝ) + 1) / L) ^ 2 ≤ ((6 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc Real.pi * ((d₁ : ℝ) + 1) / L ≤ Real.pi * (6 * (N_idx : ℝ)) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hL.le
          _ = (6 * Real.pi / L) * (N_idx : ℝ) := by ring
      have hb : (Real.pi * ((d₂ : ℝ) + 1) / L) ^ 2 ≤ ((6 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc Real.pi * ((d₂ : ℝ) + 1) / L ≤ Real.pi * (6 * (N_idx : ℝ)) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le) hL.le
          _ = (6 * Real.pi / L) * (N_idx : ℝ) := by ring
      have hnn : 0 ≤ ((Real.pi / L) * (N_idx : ℝ)) ^ 2 := sq_nonneg _
      linarith [show ((6 * Real.pi / L) * (N_idx : ℝ)) ^ 2 =
          36 * ((Real.pi / L) * (N_idx : ℝ)) ^ 2 by ring,
        show ((9 * Real.pi / L) * (N_idx : ℝ)) ^ 2 =
          81 * ((Real.pi / L) * (N_idx : ℝ)) ^ 2 by ring]
    exact (sq_le_sq₀ (faceHarmFreq_pos hL d₁ d₂).le (by positivity)).mp hsq
  set B : ℝ := C_B1 * Real.exp (17 * (N_idx : ℝ))
  have hB_ge1 : 1 ≤ B := by
    have he : 1 ≤ Real.exp (17 * (N_idx : ℝ)) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le hCB1_ge1 he
  have hB₀ : harmLiftC1Norm hL (topFaceHarm L 0 0) (contDiff_topFaceHarm L 0 0) ≤ B := by
    have h1 : dfBgHarmBound L ≤ C_B1 := le_max_left _ _
    refine (harmLiftC1Norm_topFaceHarm_zero_zero_le hL).trans (h1.trans ?_)
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
  have hB_top : ∀ {m₁ m₂ : ℕ}, m₁ ≤ 2 * N_idx → m₂ ≤ 2 * N_idx →
      harmLiftC1Norm hL (topFaceHarm L m₁ m₂) (contDiff_topFaceHarm L m₁ m₂) ≤ B := by
    intro m₁ m₂ hm1 hm2
    refine (harmLiftC1Norm_topFaceHarm_le hL m₁ m₂).trans ?_
    have hfm := hfreq_top hm1 hm2
    have hcoeff : ((2 / L) + (6 / L) * faceHarmFreq L m₁ m₂) * convVolConst L ≤
        C_B1 * (N_idx : ℝ) := by
      have h1 : (2 / L) + (6 / L) * faceHarmFreq L m₁ m₂ ≤
          ((2 / L) + 30 * Real.pi / L ^ 2) * (N_idx : ℝ) := by
        have h6 : (6 / L) * faceHarmFreq L m₁ m₂ ≤ (30 * Real.pi / L ^ 2) * (N_idx : ℝ) := by
          calc (6 / L) * faceHarmFreq L m₁ m₂
              ≤ (6 / L) * ((5 * Real.pi / L) * (N_idx : ℝ)) :=
                mul_le_mul_of_nonneg_left hfm (by positivity)
            _ = (30 * Real.pi / L ^ 2) * (N_idx : ℝ) := by field_simp [hL.ne']; ring
        have h2L : 2 / L ≤ (2 / L) * (N_idx : ℝ) := le_mul_of_one_le_right (by positivity) hN_ge1
        linarith
      have hcv : 0 ≤ convVolConst L := by unfold convVolConst; positivity
      calc ((2 / L) + (6 / L) * faceHarmFreq L m₁ m₂) * convVolConst L
          ≤ (((2 / L) + 30 * Real.pi / L ^ 2) * (N_idx : ℝ)) * convVolConst L :=
            mul_le_mul_of_nonneg_right h1 hcv
        _ = (((2 / L) + 30 * Real.pi / L ^ 2) * convVolConst L) * (N_idx : ℝ) := by ring
        _ ≤ C_B1 * (N_idx : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hexp_le : faceHarmFreq L m₁ m₂ * L ≤ 5 * Real.pi * (N_idx : ℝ) := by
      calc faceHarmFreq L m₁ m₂ * L ≤ ((5 * Real.pi / L) * (N_idx : ℝ)) * L :=
            mul_le_mul_of_nonneg_right hfm hL.le
        _ = 5 * Real.pi * (N_idx : ℝ) := by field_simp [hL.ne']
    have hN_exp : (N_idx : ℝ) ≤ Real.exp (N_idx : ℝ) := by
      linarith [Real.add_one_le_exp (N_idx : ℝ)]
    have h5pi : 5 * Real.pi * (N_idx : ℝ) + (N_idx : ℝ) ≤ 17 * (N_idx : ℝ) := by
      have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
      nlinarith
    calc _ ≤ (C_B1 * (N_idx : ℝ)) * Real.exp (5 * Real.pi * (N_idx : ℝ)) :=
          mul_le_mul hcoeff (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
      _ ≤ (C_B1 * Real.exp (N_idx : ℝ)) * Real.exp (5 * Real.pi * (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_exp (by positivity))
            (Real.exp_pos _).le
      _ = C_B1 * Real.exp (5 * Real.pi * (N_idx : ℝ) + (N_idx : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C_B1 * Real.exp (17 * (N_idx : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h5pi) (by positivity)
  have hml := dfConvSchrod_multilinear_bound_of_DtN hL hMA hMq hδ hδ1 hB_ge1 N hk
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
    (contDiff_topFaceHarm L a₁ a₂) (contDiff_topFaceHarm L b₁ b₂) (contDiff_botFaceHarm L d₁ d₂)
    (topFaceHarm_vanishesOffTopFace hL a₁ a₂) (topFaceHarm_vanishesOffTopFace hL b₁ b₂)
    (botFaceHarm_vanishesOffBotFace hL d₁ d₂)
    (fun x _ => laplacianR_topFaceHarm_eq_zero L a₁ a₂ x)
    (fun x _ => laplacianR_topFaceHarm_eq_zero L b₁ b₂ x)
    (fun x _ => laplacianR_botFaceHarm_eq_zero L d₁ d₂ x)
    hB₀ (hB_top ha₁ ha₂) (hB_top hb₁ hb₂)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.exp (-faceHarmFreq L d₁ d₂ * L))]
  have hbot_n := norm_embH1_botFaceHarm_le hL d₁ d₂
  have hcancel : Real.exp (-faceHarmFreq L d₁ d₂ * L) *
      Real.exp (faceHarmFreq L d₁ d₂ * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h1lam : 1 + 2 * faceHarmFreq L d₁ d₂ ≤ (1 + 18 * Real.pi / L) * (N_idx : ℝ) := by
    have h2f : 2 * faceHarmFreq L d₁ d₂ ≤ (18 * Real.pi / L) * (N_idx : ℝ) := by
      calc 2 * faceHarmFreq L d₁ d₂ ≤ 2 * ((9 * Real.pi / L) * (N_idx : ℝ)) :=
            mul_le_mul_of_nonneg_left hfreq_bot zero_le_two
        _ = (18 * Real.pi / L) * (N_idx : ℝ) := by ring
    linarith
  have hδ_eq : δ ^ (1 / ((k : ℝ) + 2)) = Real.exp (-Real.log (1 / δ) / ((k : ℝ) + 2)) := by
    rw [Real.rpow_def_of_pos hδ, Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub]
    congr 1; ring
  have hexp_comb : Real.exp (17 * (N_idx : ℝ)) ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) ≤
      Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
    rw [← Real.exp_nat_mul, hδ_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h17 : ((k + 1 : ℕ) : ℝ) * (17 * (N_idx : ℝ)) ≤
        Real.log (1 / δ) / (2 * ((k : ℝ) + 2)) := by
      have hk12 : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by push_cast; linarith
      calc ((k + 1 : ℕ) : ℝ) * (17 * (N_idx : ℝ))
          ≤ ((k : ℝ) + 2) * (17 * (Real.log (1 / δ) / (80 * ((k : ℝ) + 2) ^ 2))) :=
            mul_le_mul hk12 (mul_le_mul_of_nonneg_left hN_le (by norm_num))
              (by positivity) hk2_pos.le
        _ = (17 / 40) * (Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
            field_simp [hk2_pos.ne']; ring
        _ ≤ 1 * (Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
            have hlog_nn : 0 ≤ Real.log (1 / δ) :=
              Real.log_nonneg ((one_le_div hδ).mpr hδ1)
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = Real.log (1 / δ) / (2 * ((k : ℝ) + 2)) := one_mul _
    linarith [show -Real.log (1 / δ) / ((k : ℝ) + 2) =
      -Real.log (1 / δ) / (2 * ((k : ℝ) + 2)) - Real.log (1 / δ) / (2 * ((k : ℝ) + 2)) by
        field_simp [hk2_pos.ne']; ring]
  have hBpow : B ^ (k + 1) = C_B1 ^ (k + 1) * Real.exp (17 * (N_idx : ℝ)) ^ (k + 1) :=
    mul_pow C_B1 _ (k + 1)
  have hcl_nn : 0 ≤ convLinConst L M_A M_q N k := convLinConst_nonneg hMA hMq N k
  have hCB1_nn : 0 ≤ C_B1 := by linarith
  have hB_nn : 0 ≤ B := by linarith
  have hlamd_pos : 0 < faceHarmFreq L d₁ d₂ := faceHarmFreq_pos hL d₁ d₂
  calc 8 * Real.exp (-faceHarmFreq L d₁ d₂ * L) * _
      ≤ 8 * Real.exp (-faceHarmFreq L d₁ d₂ * L) *
          (convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) *
            (Real.sqrt (L ^ 3) * (2 / L) * (1 + 2 * faceHarmFreq L d₁ d₂) *
              Real.exp (faceHarmFreq L d₁ d₂ * L))) :=
        mul_le_mul_of_nonneg_left
          (hml.trans (mul_le_mul_of_nonneg_left hbot_n
            (mul_nonneg (mul_nonneg hcl_nn (pow_nonneg hB_nn _))
              (Real.rpow_nonneg hδ.le _)))) (by positivity)
    _ = convLinConst L M_A M_q N k * (B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2))) *
          (16 * Real.sqrt (L ^ 3) / L) * (1 + 2 * faceHarmFreq L d₁ d₂) *
          (Real.exp (-faceHarmFreq L d₁ d₂ * L) * Real.exp (faceHarmFreq L d₁ d₂ * L)) := by ring
    _ = convLinConst L M_A M_q N k *
          (C_B1 ^ (k + 1) * (Real.exp (17 * (N_idx : ℝ)) ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)))) *
          (16 * Real.sqrt (L ^ 3) / L) * (1 + 2 * faceHarmFreq L d₁ d₂) := by
          rw [hcancel, mul_one, hBpow]; ring
    _ ≤ convLinConst L M_A M_q N k *
          (C_B1 ^ (k + 1) * Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) *
          (16 * Real.sqrt (L ^ 3) / L) * ((1 + 18 * Real.pi / L) * (N_idx : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_comb (by positivity)) hcl_nn)
              (by positivity))
            h1lam (by positivity) (by positivity)
    _ = dfCdtn L M_A M_q N k * (N_idx : ℝ) *
          Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
          unfold dfCdtn; dsimp only [C_B1]; ring

/-! #### Explicit Stage 1 Constants & Double-Log Convection Stability (`H⁻¹` and `L²`) -/

/-- Geometric real-Laplace Bernstein ratio `ρ_L = (3 e^L + 1) / (e^L - 1)`. -/
noncomputable def dfRho (L : ℝ) : ℝ :=
  (3 * Real.exp L + 1) / (Real.exp L - 1)

/-- Reusable closed-form constant matching `df_polyLog_Hminus1_of_expDecay_moments`. -/
noncomputable def dfPolyLogConst (L M_W C_mom γ X₀ : ℝ) : ℝ :=
  let ρ_L := dfRho L
  let C_small := M_W * Real.sqrt (L ^ 3) * X₀ ^ (1 / 5 : ℝ)
  let C_B1 := (4 / γ) * L ^ 2 * M_W * Real.exp L * (Real.exp L - 1) ^ 2 * Real.sqrt (2 / L) *
    ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log ρ_L
  let C_B2 := 120 * (2 / γ) ^ 5 * C_mom * Real.exp (2 * L) * Real.sqrt (2 / L)
  max C_small (C_B1 + C_B2 + (2 * L / Real.pi) * M_W * Real.sqrt (L ^ 3))

/-- Background `C⁰, C¹, C²` sup bounds for `u₀ = topFaceHarm L 0 0` on `closedBox3 L`. -/
noncomputable def dfBgU0 (L : ℝ) : ℝ :=
  max 1 ((2 / L) * Real.exp (faceHarmFreq L 0 0 * L))

noncomputable def dfBgU1 (L : ℝ) : ℝ :=
  max 1 ((6 / L) * faceHarmFreq L 0 0 * Real.exp (faceHarmFreq L 0 0 * L))

noncomputable def dfBgU2 (L : ℝ) : ℝ :=
  max 1 ((6 / L) * faceHarmFreq L 0 0 ^ 2 * Real.exp (faceHarmFreq L 0 0 * L))

noncomputable def dfMV (L M_A : ℝ) (k : ℕ) : ℝ :=
  2 * dfBgU0 L ^ k * M_A

noncomputable def dfMdV (L M_A M_dA : ℝ) (k : ℕ) : ℝ :=
  2 * dfBgU0 L ^ k * ((k : ℝ) * dfBgU1 L * M_A + M_dA)

noncomputable def dfMQ (L M_A M_q : ℝ) (k : ℕ) : ℝ :=
  2 * ((k : ℝ) + 1) * dfBgU0 L ^ k * (M_q + dfBgU1 L * M_A)

noncomputable def dfMdQ (L M_A M_dA M_q M_dq : ℝ) (k : ℕ) : ℝ :=
  6 * ((k : ℝ) + 1) ^ 2 * dfBgU0 L ^ k *
    (dfBgU1 L * M_q + M_dq + (dfBgU1 L ^ 2 + dfBgU2 L) * M_A + dfBgU1 L * M_dA)

/-- Explicit Stage-1 asymptotic threshold `T₀(L, k)`. -/
noncomputable def dfT0 (L : ℝ) (k : ℕ) : ℝ :=
  max (max 32 (8 * Real.log (dfRho L)))
    (max (4 * ((k : ℝ) + 2))
      (5040 * 160 * ((k : ℝ) + 2) ^ 2 * ((4 + 72 * Real.pi / L) * (3 * L + 35) ^ 3) ^ 2))

/-- Explicit Stage-1 raw moment prefactor before `3 × 3` separation. -/
noncomputable def dfStage1RawMom (L M_A M_dA M_q : ℝ) (N k : ℕ) : ℝ :=
  (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k +
    16 * ((k : ℝ) + 2) *
      (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
        (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k)

/-- Explicit strictly positive double-log `H⁻¹(Q_L)` stability constant for all 3 components of
`Ṽ = u₀^{k-1}(A_k - B_k)` from disjoint opposite-face (`F_+ × F_-`) DtN data. -/
noncomputable def dfConvDoubleLogConst (L M_A M_dA M_q : ℝ) (N k : ℕ) : ℝ :=
  let T0 := dfT0 L k
  let R0 := dfStage1RawMom L M_A M_dA M_q N k
  let C_v0 := dfPolyLogConst L (dfMV L M_A k) (45 * R0) (1 / 2) T0
  let C_t0 := dfPolyLogConst L (Real.sqrt (2 / L) * dfMV L M_A k)
    ((1 / Real.sqrt (2 * L)) * R0) (1 / 2) T0
  let C_t1 := dfPolyLogConst L (dfMdV L M_A M_dA k)
    ((Real.pi / L) * (45 * R0)) (1 / 2) T0
  let C_vt := (2 * L + 2 * Real.pi ^ 2 / L + 1) * C_t0 + 2 * (L + 1) * C_t1
  max C_v0 C_vt + 1

lemma dfConvDoubleLogConst_pos {L M_A M_dA M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (_hMdA : 0 ≤ M_dA) (_hMq : 0 ≤ M_q) (N k : ℕ) :
    0 < dfConvDoubleLogConst L M_A M_dA M_q N k := by
  unfold dfConvDoubleLogConst
  have hU0 : 1 ≤ dfBgU0 L := le_max_left _ _
  have hMV_nn : 0 ≤ dfMV L M_A k := by unfold dfMV; positivity
  have hT0_nn : 0 ≤ dfT0 L k :=
    le_trans (by norm_num : (0 : ℝ) ≤ 32) ((le_max_left _ _).trans (le_max_left _ _))
  have hCv0_nn : 0 ≤ dfPolyLogConst L (dfMV L M_A k)
      (45 * dfStage1RawMom L M_A M_dA M_q N k) (1 / 2) (dfT0 L k) := by
    unfold dfPolyLogConst; exact le_trans (by positivity) (le_max_left _ _)
  linarith [le_max_left (dfPolyLogConst L (dfMV L M_A k)
      (45 * dfStage1RawMom L M_A M_dA M_q N k) (1 / 2) (dfT0 L k))
    ((2 * L + 2 * Real.pi ^ 2 / L + 1) *
      dfPolyLogConst L (Real.sqrt (2 / L) * dfMV L M_A k)
        ((1 / Real.sqrt (2 * L)) * dfStage1RawMom L M_A M_dA M_q N k) (1 / 2) (dfT0 L k) +
      2 * (L + 1) *
      dfPolyLogConst L (dfMdV L M_A M_dA k)
        ((Real.pi / L) * (45 * dfStage1RawMom L M_A M_dA M_q N k)) (1 / 2) (dfT0 L k))]

/-- Explicit `L²(Q_L)` double-log stability constant for each `Ṽ_j` (`T^{-1/20}` rate). -/
noncomputable def dfConvL2Const (L M_A M_dA M_q : ℝ) (N k : ℕ) : ℝ :=
  (2 * (L + 36) * (dfMV L M_A k + 3 * dfMdV L M_A M_dA k) * Real.sqrt (L ^ 3) +
    6 * dfMV L M_A k ^ 2 * L ^ 2 + 1) *
    (dfConvDoubleLogConst L M_A M_dA M_q N k) ^ (1 / 4 : ℝ)

/-- Stage-1 asymptotic threshold inequalities for `N_idx = ⌊exp T / (80 (k + 2)^2)⌋`. -/
private lemma df_stage1_Nidx_bounds {L T : ℝ} (hL : 0 < L) (k p q n : ℕ)
    (hT_ge : dfT0 L k ≤ T)
    (hp : p < Nat.floor (T ^ (1 / 5 : ℝ)))
    (hq : q < Nat.floor (T ^ (1 / 5 : ℝ)))
    (hn : n ≤ Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L))) :
    let N_idx : ℕ := Nat.floor (Real.exp T / (80 * ((k : ℝ) + 2) ^ 2))
    1 ≤ N_idx ∧
    (N_idx : ℝ) ≤ Real.exp T / (80 * ((k : ℝ) + 2) ^ 2) ∧
    1 / Real.sqrt (N_idx : ℝ) ≤ 16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T) ∧
    (p : ℝ) ≤ T ∧ (q : ℝ) ≤ T ∧ (n : ℝ) ≤ T / 4 ∧
    (4 + 72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 ≤ Real.sqrt (N_idx : ℝ) ∧
    4 * (p + q + 6) ≤ N_idx ∧
    2 * ((k : ℝ) + 2) * T ≤ Real.exp T := by
  intro N_idx
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hρ_gt3 : 3 < dfRho L := by
    unfold dfRho; rw [lt_div_iff₀ (by linarith)]; linarith
  have hlog_rho : 1 < Real.log (dfRho L) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hT32 : 32 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_ge
  have hT_pos : 0 < T := by linarith
  have hT_4k : 4 * ((k : ℝ) + 2) ≤ T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
  set A1 : ℝ := (4 + 72 * Real.pi / L) * (3 * L + 35) ^ 3
  have hA1_ge1 : 1 ≤ A1 := by
    dsimp only [A1]
    have h1 : (1 : ℝ) ≤ 4 + 72 * Real.pi / L := by
      linarith [show (0 : ℝ) < 72 * Real.pi / L by positivity]
    have h2 : (1 : ℝ) ≤ (3 * L + 35) ^ 3 := by
      have : (1 : ℝ) ≤ 3 * L + 35 := by linarith
      exact one_le_pow₀ this
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hT_big : 5040 * 160 * ((k : ℝ) + 2) ^ 2 * A1 ^ 2 ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hT_ge
  have ⟨hpow2, _, hpow7⟩ := df_pow_le_exp hT_pos.le
  have h2kT : 2 * ((k : ℝ) + 2) * T ≤ Real.exp T := by
    have h1 : 2 * ((k : ℝ) + 2) * T ≤ T ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right hT_4k hT_pos.le
      linarith [show 4 * ((k : ℝ) + 2) * T = 2 * (2 * ((k : ℝ) + 2) * T) by ring,
        show T * T = T ^ 2 by ring]
    linarith [h1, hpow2]
  have hA1T6 : 160 * ((k : ℝ) + 2) ^ 2 * (A1 * T ^ 3) ^ 2 ≤ Real.exp T := by
    have h1 : 160 * ((k : ℝ) + 2) ^ 2 * (A1 * T ^ 3) ^ 2 =
        (5040 * 160 * ((k : ℝ) + 2) ^ 2 * A1 ^ 2) * (T ^ 6 / 5040) := by ring
    rw [h1]
    calc (5040 * 160 * ((k : ℝ) + 2) ^ 2 * A1 ^ 2) * (T ^ 6 / 5040)
        ≤ T * (T ^ 6 / 5040) := mul_le_mul_of_nonneg_right hT_big (by positivity)
      _ = T ^ 7 / 5040 := by ring
      _ ≤ Real.exp T := hpow7
  have hA1_ge4 : 4 ≤ A1 := by
    dsimp only [A1]
    have h1 : (4 : ℝ) ≤ 4 + 72 * Real.pi / L := by
      linarith [show (0 : ℝ) < 72 * Real.pi / L by positivity]
    have h2 : (1 : ℝ) ≤ (3 * L + 35) ^ 3 := one_le_pow₀ (by linarith)
    exact (by linarith : (4 : ℝ) ≤ 4 * 1).trans (mul_le_mul h1 h2 zero_le_one (by linarith))
  have hA1T3_ge4 : 4 ≤ A1 * T ^ 3 := by
    have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
    exact (by linarith : (4 : ℝ) ≤ 4 * 1).trans (mul_le_mul hA1_ge4 hT3 zero_le_one (by linarith))
  have hExp_ge_160 : 160 * ((k : ℝ) + 2) ^ 2 ≤ Real.exp T := by
    have h1 : 1 ≤ (A1 * T ^ 3) ^ 2 := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 160 * ((k : ℝ) + 2) ^ 2)
    linarith [h2, hA1T6]
  have hN_ge2 : 2 ≤ Real.exp T / (80 * ((k : ℝ) + 2) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hExp_ge_160]
  have hN1 : 1 ≤ N_idx := by
    rw [Nat.le_floor_iff (by positivity)]; push_cast; linarith [hN_ge2]
  have hN_ub : (N_idx : ℝ) ≤ Real.exp T / (80 * ((k : ℝ) + 2) ^ 2) :=
    Nat.floor_le (by positivity)
  have hN_lb : Real.exp T / (160 * ((k : ℝ) + 2) ^ 2) ≤ (N_idx : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp T / (80 * ((k : ℝ) + 2) ^ 2))
    have hhalf : Real.exp T / (160 * ((k : ℝ) + 2) ^ 2) =
        (Real.exp T / (80 * ((k : ℝ) + 2) ^ 2)) / 2 := by
      rw [div_div]; congr 1; ring
    dsimp only [N_idx]; linarith [hlt, hhalf, hN_ge2]
  have hsqN_ge_AT3 : A1 * T ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
    have hsq : (A1 * T ^ 3) ^ 2 ≤ (N_idx : ℝ) := by
      refine le_trans ?_ hN_lb
      rw [le_div_iff₀ (by positivity), mul_comm]; exact hA1T6
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hinv_sqN : 1 / Real.sqrt (N_idx : ℝ) ≤ 16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T) := by
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr hN_pos
    rw [div_le_iff₀ hsqN_pos]
    have h1 : (Real.exp ((1 / 2 : ℝ) * T) / (16 * ((k : ℝ) + 2))) ^ 2 ≤ (N_idx : ℝ) := by
      rw [div_pow, ← Real.exp_nat_mul]
      have he2 : (2 : ℕ) * ((1 / 2 : ℝ) * T) = T := by push_cast; ring
      rw [he2]
      refine le_trans ?_ hN_lb
      refine div_le_div_of_nonneg_left (Real.exp_pos T).le (by positivity) ?_
      have h256 : (16 * ((k : ℝ) + 2)) ^ 2 = 256 * ((k : ℝ) + 2) ^ 2 := by ring
      linarith [sq_nonneg ((k : ℝ) + 2)]
    have h2 : Real.exp ((1 / 2 : ℝ) * T) / (16 * ((k : ℝ) + 2)) ≤ Real.sqrt (N_idx : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T))
    have hlhs : 16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T) *
        (Real.exp ((1 / 2 : ℝ) * T) / (16 * ((k : ℝ) + 2))) = 1 := by
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2_ne]
      rw [← Real.exp_add]; simp
    linarith
  have hM_le_T : (Nat.floor (T ^ (1 / 5 : ℝ)) : ℝ) ≤ T := by
    refine (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
      (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have hp_le : (p : ℝ) ≤ T := le_trans (by exact_mod_cast hp.le) hM_le_T
  have hq_le : (q : ℝ) ≤ T := le_trans (by exact_mod_cast hq.le) hM_le_T
  have hn_le : (n : ℝ) ≤ T / 4 := by
    refine le_trans (by exact_mod_cast hn) ((Nat.floor_le (by positivity)).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    have hm := mul_le_mul_of_nonneg_left hlog_rho.le (by linarith : 0 ≤ T / 4)
    linarith [hm]
  have hpq_le : 4 * (p + q + 6) ≤ N_idx := by
    have hreal : (4 * (p + q + 6) : ℝ) ≤ (N_idx : ℝ) := by
      have h1 : (4 * (p + q + 6) : ℝ) ≤ A1 * T ^ 3 := by
        have hT1 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ (by linarith)
        have hT3 : T ≤ T ^ 3 := by
          simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_right hT1 hT_pos.le
        have h4A : (4 * (p + q + 6) : ℝ) ≤ 32 * T := by
          linarith [hp_le, hq_le, hT32]
        have hA32 : 32 ≤ A1 := by
          dsimp only [A1]
          have h1' : (4 : ℝ) ≤ 4 + 72 * Real.pi / L := by
            linarith [show (0 : ℝ) < 72 * Real.pi / L by positivity]
          have h2' : (8 : ℝ) ≤ (3 * L + 35) ^ 3 := by
            have : (2 : ℝ) ≤ 3 * L + 35 := by linarith
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ (3 * L + 35) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
          exact (by norm_num : (32 : ℝ) ≤ 4 * 8).trans
            (mul_le_mul h1' h2' (by norm_num) (by linarith))
        exact h4A.trans (mul_le_mul hA32 hT3 hT_pos.le (by linarith))
      have h2 : A1 * T ^ 3 ≤ (N_idx : ℝ) :=
        hsqN_ge_AT3.trans (by
          have hN1r : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
          have h1' : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_left hN1r (Nat.cast_nonneg N_idx)
          exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (Nat.cast_nonneg _)))
      exact h1.trans h2
    exact_mod_cast hreal
  refine ⟨hN1, hN_ub, hinv_sqN, hp_le, hq_le, hn_le, ?_, hpq_le, h2kT⟩
  have hrew : (4 + 72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 = A1 * T ^ 3 := by
    dsimp only [A1]; ring
  rwa [hrew]

/-- Stage-1 positive-config moment bounds (`M₀`, `M₁`, `M₂`). -/
private lemma df_stage1_pos_moments
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let T : ℝ := Real.log (Real.log (1 / δ))
    dfT0 L k ≤ T →
      let M := Nat.floor (T ^ (1 / 5 : ℝ))
      let K := Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L))
      ∀ p q n : ℕ, p < M → q < M → n ≤ K →
        let r : ℝ := 1 + (n : ℝ)
        let M₀ : ℝ := ∫ x in boxSetND b3 L, Vtilde x 0 * Real.exp (r * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirSine1D L q (x 2)
        let M₁ : ℝ := ∫ x in boxSetND b3 L, Vtilde x 1 * Real.exp (r * (x 0 + L / 2)) *
          dirCos1D L p (x 1) * dirSine1D L q (x 2)
        let M₂ : ℝ := ∫ x in boxSetND b3 L, Vtilde x 2 * Real.exp (r * (x 0 + L / 2)) *
          dirSine1D L p (x 1) * dirCos1D L q (x 2)
        |M₀| ≤ 45 * dfStage1RawMom L M_A M_dA M_q N k * T ^ 3 *
          Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) ∧
        |M₁| ≤ 45 * dfStage1RawMom L M_A M_dA M_q N k * T ^ 3 *
          Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) ∧
        |M₂| ≤ 45 * dfStage1RawMom L M_A M_dA M_q N k * T ^ 3 *
          Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
  intro u₀ Vtilde T
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ⟨hlog27, hT3, _⟩ := df_log_log_log_gt_one hδ hδ27
  have hT1 : 1 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have hδ1 : δ ≤ 1 := hδ27.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hExpT_eq : Real.exp T = Real.log (1 / δ) := Real.exp_log (by linarith)
  have ⟨hV_cd, hQ_cd, hV_b, hV_db, _, hQ_b, _⟩ :=
    df_Vtilde_Qtilde_C1_bounds hL hMA hMdA hMq hMdq hk1
      (hA_cd k hk) (hA_b k hk) (hdA_b k hk) (hB_cd k hk) (hB_b k hk) (hdB_b k hk)
      (hq_cd k hk) (hq_b k hk) (hdq_b k hk) (hp_cd k hk) (hp_b k hk) (hdp_b k hk)
  set T0 := dfT0 L k
  set R0 := dfStage1RawMom L M_A M_dA M_q N k
  have hMV_nn : 0 ≤ dfMV L M_A k := by
    unfold dfMV; have : 1 ≤ dfBgU0 L := le_max_left _ _; positivity
  have hMdV_nn : 0 ≤ dfMdV L M_A M_dA k := by
    unfold dfMdV; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  have hMQ_nn : 0 ≤ dfMQ L M_A M_q k := by
    unfold dfMQ; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  intro hT_ge M K p q n hp hq hn r M₀ M₁ M₂
  have ⟨hN1, hN_ub, hinv_sqN, hp_le, hq_le, hn_le, hAT3_le, hpq_le, h2kT⟩ :=
    df_stage1_Nidx_bounds hL k p q n hT_ge hp hq hn
  set N_idx : ℕ := Nat.floor (Real.exp T / (80 * ((k : ℝ) + 2) ^ 2))
  have hcfg : ∀ (α β : ℕ), 1 ≤ α → α ≤ 2 → 1 ≤ β → β ≤ 2 →
      |Real.sqrt ((α : ℝ) ^ 2 + (β : ℝ) ^ 2) * M₀ - (α : ℝ) * M₁ - (β : ℝ) * M₂| ≤
        R0 * T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    intro α β hα1 hα2 hβ1 hβ2
    set c := slopeRateParam L α β (p + 2) (q + 2) n
    set Kc := symK c N_idx
    have hc_nn : 0 ≤ c := slopeRateParam_nonneg L α β (p + 2) (q + 2) n
    have hc_le : c ≤ 3 * (L + (n : ℝ) + ((p + 2 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 2) :=
      slopeRateParam_le hL hα1 hα2 hβ1 hβ2 (by omega) (by omega) n
    have hL_le_LT : L ≤ L * T := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hT1.le hL.le
    have hLT_exp : (3 * L + 35) * T = 3 * (L * T) + 35 * T := by ring
    have hP_le : 3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 4 * (q : ℝ) + 26 ≤ (3 * L + 35) * T := by
      linarith [hp_le, hq_le, hn_le, hT1, hL_le_LT, hLT_exp]
    have hU_le : c + (p : ℝ) + (q : ℝ) + 8 ≤ (3 * L + 35) * T := by
      push_cast at hc_le; linarith [hc_le, hP_le]
    have hU1 : 1 ≤ (3 * L + 35) * T := by
      linarith [hL_le_LT, hLT_exp, hT1, hL]
    have hΔ_le : 4 * symDelta c N_idx ≤ N_idx := by
      have h1 : 4 * (symDelta c N_idx : ℝ) ≤ (N_idx : ℝ) := by
        have hfl : (symDelta c N_idx : ℝ) ≤ c * Real.sqrt (N_idx : ℝ) :=
          Nat.floor_le (by positivity)
        have h4c : 4 * c ≤ Real.sqrt (N_idx : ℝ) := by
          have h1' : 4 * c ≤ (4 + 72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 := by
            have hsq : 1 ≤ ((3 * L + 35) * T) ^ 2 := one_le_pow₀ hU1
            have h3 : (3 * L + 35) * T ≤ ((3 * L + 35) * T) ^ 3 := by
              simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_right hsq (by linarith)
            have h4le : 4 ≤ 4 + 72 * Real.pi / L := by
              linarith [show (0 : ℝ) < 72 * Real.pi / L by positivity]
            have hc_le_U : c ≤ (3 * L + 35) * T := by
              linarith [hU_le, (Nat.cast_nonneg p : (0 : ℝ) ≤ p),
                (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
            exact mul_le_mul h4le (hc_le_U.trans h3) hc_nn (by linarith)
          exact h1'.trans hAT3_le
        calc 4 * (symDelta c N_idx : ℝ) ≤ 4 * (c * Real.sqrt (N_idx : ℝ)) :=
              mul_le_mul_of_nonneg_left hfl (by norm_num)
          _ = (4 * c) * Real.sqrt (N_idx : ℝ) := by ring
          _ ≤ Real.sqrt (N_idx : ℝ) * Real.sqrt (N_idx : ℝ) :=
              mul_le_mul_of_nonneg_right h4c (Real.sqrt_nonneg _)
          _ = (N_idx : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      exact_mod_cast h1
    have hfreq_le : (72 * Real.pi / L) * (c + (p : ℝ) + (q : ℝ) + 8) ^ 3 ≤
        Real.sqrt (N_idx : ℝ) := by
      refine le_trans ?_ hAT3_le
      have h1 : (72 * Real.pi / L) * (c + (p : ℝ) + (q : ℝ) + 8) ^ 3 ≤
          (72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU_le 3) (by positivity)
      have h2 : (72 * Real.pi / L) ≤ 4 + 72 * Real.pi / L := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hKc_le : Kc ≤ N_idx := Nat.sub_le _ _
    have hd1_le : α * (N_idx + Kc) + p + 2 ≤ 5 * N_idx := by
      have h1 : α * (N_idx + Kc) ≤ 2 * (2 * N_idx) :=
        Nat.mul_le_mul hα2 (by omega)
      omega
    have hd2_le : β * (N_idx + Kc) + q + 2 ≤ 5 * N_idx := by
      have h1 : β * (N_idx + Kc) ≤ 2 * (2 * N_idx) :=
        Nat.mul_le_mul hβ2 (by omega)
      omega
    have hIN := df_oppositeFace_probe_dtn_bound hL hMA hMq hδ hδ1 N hk
      (fun j hj => (hA_cd j hj).continuous) hA_b
      (fun j hj => (hB_cd j hj).continuous) hB_b
      (fun j hj => (hq_cd j hj).continuous) hq_b
      (fun j hj => (hp_cd j hj).continuous) hp_b
      heqA heqq hDtN hN1
      (Nat.mul_le_mul_right N_idx hα2) (Nat.mul_le_mul hβ2 hKc_le)
      (Nat.mul_le_mul hα2 hKc_le) (Nat.mul_le_mul_right N_idx hβ2) hd1_le hd2_le
      (by rwa [← hExpT_eq])
    have heval := dfConv_posConfig_eval_le hL hMV_nn hMdV_nn hMQ_nn hV_cd hQ_cd.continuous
      hV_b (fun j i _ => hV_db j i) hQ_b hα1 hα2 hβ1 hβ2 hN1 hΔ_le hpq_le hfreq_le hIN
    refine heval.trans ?_
    have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdtn_term : (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) *
        (dfCdtn L M_A M_q N k * (N_idx : ℝ) *
          Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) ≤
        (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * T ^ 3 *
          Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
      have hrew : (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) *
          (dfCdtn L M_A M_q N k * (N_idx : ℝ) *
            Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) =
          (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
            Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
        field_simp [Real.pi_pos.ne', hN_pos.ne']
      rw [hrew]
      have hexp_dec : Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) ≤
          Real.exp (-(1 / 2 : ℝ) * T) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← hExpT_eq, neg_div, show -(1 / 2 : ℝ) * T = -((1 / 2 : ℝ) * T) by ring,
          neg_le_neg_iff]
        have hdiv : T ≤ Real.exp T / (2 * ((k : ℝ) + 2)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have h1T3 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT1.le
      have h1eL : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
      have hcd_nn : 0 ≤ dfCdtn L M_A M_q N k := dfCdtn_nonneg hL hMA hMq N k
      calc (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
            Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))
          ≤ (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * Real.exp (-(1 / 2 : ℝ) * T) :=
            mul_le_mul_of_nonneg_left hexp_dec (by positivity)
        _ ≤ (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
              (T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 := le_mul_of_one_le_left (Real.exp_pos (-(1 / 2 : ℝ) * T)).le h1T3
            exact h1.trans (le_mul_of_one_le_right (by positivity) h1eL)
        _ = _ := by ring
    have htrunc_term : ((28000 * L ^ 2 * Real.pi * dfMV L M_A k *
          (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 4 * (q : ℝ) + 26) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
          Real.exp (((n : ℝ) + 2) * L)) / Real.sqrt (N_idx : ℝ) ≤
        16 * ((k : ℝ) + 2) *
          (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
            (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
            (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
          T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
      have hP3 : (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 4 * (q : ℝ) + 26) ^ 3 ≤
          (3 * L + 35) ^ 3 * T ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hP_le 3
      have h1T3 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT1.le
      have hnum : 28000 * L ^ 2 * Real.pi * dfMV L M_A k *
            (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 4 * (q : ℝ) + 26) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k ≤
          (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
            (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
            (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) * T ^ 3 := by
        have ha := mul_le_mul_of_nonneg_left hP3
          (by positivity : 0 ≤ 28000 * L ^ 2 * Real.pi * dfMV L M_A k)
        have hb := le_mul_of_one_le_right
          (by positivity : 0 ≤ (1000 * L ^ 2 / Real.pi) *
            (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k))
          h1T3
        have hc := le_mul_of_one_le_right
          (by positivity : 0 ≤ (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) h1T3
        linarith
      rw [div_eq_mul_one_div]
      calc _ ≤ ((28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
            (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
            (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) * T ^ 3 *
            Real.exp (((n : ℝ) + 2) * L)) *
            (16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le) hinv_sqN
            (by positivity) (by positivity)
        _ = _ := by ring
    have hdist : R0 * T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) =
        (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * T ^ 3 *
          Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) +
        16 * ((k : ℝ) + 2) *
          (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
            (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
            (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
          T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
      dsimp only [R0]; unfold dfStage1RawMom; ring
    linarith [hdtn_term, htrunc_term, hdist]
  have h11 := hcfg 1 1 le_rfl (by omega) le_rfl (by omega)
  have h21 := hcfg 2 1 (by omega) le_rfl le_rfl (by omega)
  have h12 := hcfg 1 2 le_rfl (by omega) (by omega) le_rfl
  set E : ℝ := R0 * T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L)
  have hsep := df_three_by_three_sep (M₀ := M₀) (M₁ := M₁) (M₂ := M₂)
    (E₁ := E) (E₂ := E) (E₃ := E)
    (by norm_num at h11; exact h11)
    (by norm_num at h21; exact h21)
    (by norm_num at h12; exact h12)
  have h45 : 15 * (E + E + E) =
      45 * R0 * T ^ 3 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    dsimp only [E]; ring
  exact ⟨hsep.1.trans_eq h45, hsep.2.1.trans_eq h45, hsep.2.2.trans_eq h45⟩

/-- Stage-1 zero-mode config 1 moment bound (`M₁₀`). -/
private lemma df_stage1_zero1_moments
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let T : ℝ := Real.log (Real.log (1 / δ))
    dfT0 L k ≤ T →
      let M := Nat.floor (T ^ (1 / 5 : ℝ))
      let K := Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L))
      ∀ q n : ℕ, q < M → n ≤ K →
        |Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
            Vtilde x 1 * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * dirSine1D L q (x 2)| ≤
          dfStage1RawMom L M_A M_dA M_q N k * T ^ 4 *
            Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
  intro u₀ Vtilde T
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ⟨hlog27, hT3, _⟩ := df_log_log_log_gt_one hδ hδ27
  have hT1 : 1 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have hδ1 : δ ≤ 1 := hδ27.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hExpT_eq : Real.exp T = Real.log (1 / δ) := Real.exp_log (by linarith)
  have ⟨hV_cd, hQ_cd, hV_b, hV_db, _, hQ_b, _⟩ :=
    df_Vtilde_Qtilde_C1_bounds hL hMA hMdA hMq hMdq hk1
      (hA_cd k hk) (hA_b k hk) (hdA_b k hk) (hB_cd k hk) (hB_b k hk) (hdB_b k hk)
      (hq_cd k hk) (hq_b k hk) (hdq_b k hk) (hp_cd k hk) (hp_b k hk) (hdp_b k hk)
  set T0 := dfT0 L k
  set R0 := dfStage1RawMom L M_A M_dA M_q N k
  have hMV_nn : 0 ≤ dfMV L M_A k := by
    unfold dfMV; have : 1 ≤ dfBgU0 L := le_max_left _ _; positivity
  have hMdV_nn : 0 ≤ dfMdV L M_A M_dA k := by
    unfold dfMdV; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  have hMQ_nn : 0 ≤ dfMQ L M_A M_q k := by
    unfold dfMQ; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  intro hT_ge M K q n hq hn
  have h0M : 0 < M := lt_of_le_of_lt (Nat.zero_le q) hq
  have ⟨hN1, hN_ub, hinv_sqN, _, hq_le, hn_le, hAT3_le, hpq_le, h2kT⟩ :=
    df_stage1_Nidx_bounds hL k 0 q n hT_ge h0M hq hn
  set N_idx : ℕ := Nat.floor (Real.exp T / (80 * ((k : ℝ) + 2) ^ 2))
  set c := slopeRateParam L 1 1 1 (q + 2) n
  set Kc := symK c N_idx
  have hc_nn : 0 ≤ c := slopeRateParam_nonneg L 1 1 1 (q + 2) n
  have hc_le : c ≤ 3 * (L + (n : ℝ) + ((1 : ℕ) : ℝ) + ((q + 2 : ℕ) : ℝ) + 2) :=
    slopeRateParam_le hL le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) n
  have hL_le_LT : L ≤ L * T := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hT1.le hL.le
  have hLT_exp : (3 * L + 35) * T = 3 * (L * T) + 35 * T := by ring
  have hP_le : 3 * L + 3 * (n : ℝ) + 4 * (q : ℝ) + 22 ≤ (3 * L + 35) * T := by
    linarith [hq_le, hn_le, hT1, hL_le_LT, hLT_exp]
  have hU_le : c + (q : ℝ) + 7 ≤ (3 * L + 35) * T := by
    push_cast at hc_le; linarith [hc_le, hP_le]
  have hU1 : 1 ≤ (3 * L + 35) * T := by linarith [hL_le_LT, hLT_exp, hT1, hL]
  have hΔ_le : 4 * symDelta c N_idx ≤ N_idx := by
    have h1 : 4 * (symDelta c N_idx : ℝ) ≤ (N_idx : ℝ) := by
      have hfl : (symDelta c N_idx : ℝ) ≤ c * Real.sqrt (N_idx : ℝ) :=
        Nat.floor_le (by positivity)
      have h4c : 4 * c ≤ Real.sqrt (N_idx : ℝ) := by
        have h1' : 4 * c ≤ (4 + 72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 := by
          have hsq : 1 ≤ ((3 * L + 35) * T) ^ 2 := one_le_pow₀ hU1
          have h3 : (3 * L + 35) * T ≤ ((3 * L + 35) * T) ^ 3 := by
            simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_right hsq (by linarith)
          have h4le : 4 ≤ 4 + 72 * Real.pi / L := by
            linarith [show (0 : ℝ) < 72 * Real.pi / L by positivity]
          have hc_le_U : c ≤ (3 * L + 35) * T := by
            linarith [hU_le, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
          exact mul_le_mul h4le (hc_le_U.trans h3) hc_nn (by linarith)
        exact h1'.trans hAT3_le
      calc 4 * (symDelta c N_idx : ℝ) ≤ 4 * (c * Real.sqrt (N_idx : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (by norm_num)
        _ = (4 * c) * Real.sqrt (N_idx : ℝ) := by ring
        _ ≤ Real.sqrt (N_idx : ℝ) * Real.sqrt (N_idx : ℝ) :=
            mul_le_mul_of_nonneg_right h4c (Real.sqrt_nonneg _)
        _ = (N_idx : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hfreq_le : (72 * Real.pi / L) * (c + (q : ℝ) + 7) ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
    refine le_trans ?_ hAT3_le
    have h1 : (72 * Real.pi / L) * (c + (q : ℝ) + 7) ^ 3 ≤
        (72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU_le 3) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hKc_le : Kc ≤ N_idx := Nat.sub_le _ _
  have hIN := df_oppositeFace_probe_dtn_bound hL hMA hMq hδ hδ1 N hk
    (fun j hj => (hA_cd j hj).continuous) hA_b
    (fun j hj => (hB_cd j hj).continuous) hB_b
    (fun j hj => (hq_cd j hj).continuous) hq_b
    (fun j hj => (hp_cd j hj).continuous) hp_b
    heqA heqq hDtN
    (a₁ := N_idx) (a₂ := Kc) (b₁ := Kc) (b₂ := N_idx)
    (d₁ := N_idx + Kc + 1) (d₂ := N_idx + Kc + q + 2)
    hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rwa [← hExpT_eq])
  have heval := dfConv_zeroConfig1_eval_le hL hMV_nn hMdV_nn hMQ_nn hV_cd hQ_cd.continuous
    hV_b (fun j i _ => hV_db j i) hQ_b hN1 hΔ_le (by omega) hfreq_le hIN
  refine heval.trans ?_
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1T4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT1.le
  have hT34 : T ^ 3 ≤ T ^ 4 := by
    simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hT1.le (pow_nonneg hT_pos.le 3)
  have hdtn_term : (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) *
      (dfCdtn L M_A M_q N k * (N_idx : ℝ) *
        Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) ≤
      (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * T ^ 4 *
        Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    have hrew : (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) *
        (dfCdtn L M_A M_q N k * (N_idx : ℝ) *
          Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) =
        (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
          Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
      field_simp [Real.pi_pos.ne', hN_pos.ne']
    rw [hrew]
    have hexp_dec : Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) ≤
        Real.exp (-(1 / 2 : ℝ) * T) := by
      refine Real.exp_le_exp.mpr ?_
      rw [← hExpT_eq, neg_div, show -(1 / 2 : ℝ) * T = -((1 / 2 : ℝ) * T) by ring,
        neg_le_neg_iff]
      have hdiv : T ≤ Real.exp T / (2 * ((k : ℝ) + 2)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have h1eL : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
    have hcd_nn : 0 ≤ dfCdtn L M_A M_q N k := dfCdtn_nonneg hL hMA hMq N k
    calc _ ≤ (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * Real.exp (-(1 / 2 : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hexp_dec (by positivity)
      _ ≤ (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
            (T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_mul_of_one_le_left (Real.exp_pos _).le h1T4).trans
            (le_mul_of_one_le_right (by positivity) h1eL)
      _ = _ := by ring
  have htrunc_term : ((28000 * L ^ 2 * Real.pi * dfMV L M_A k *
        (3 * L + 3 * (n : ℝ) + 4 * (q : ℝ) + 22) ^ 3 +
        (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
        Real.exp (((n : ℝ) + 2) * L)) / Real.sqrt (N_idx : ℝ) ≤
      16 * ((k : ℝ) + 2) *
        (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
        T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    have hP3 : (3 * L + 3 * (n : ℝ) + 4 * (q : ℝ) + 22) ^ 3 ≤ (3 * L + 35) ^ 3 * T ^ 4 := by
      calc (3 * L + 3 * (n : ℝ) + 4 * (q : ℝ) + 22) ^ 3
          ≤ ((3 * L + 35) * T) ^ 3 := pow_le_pow_left₀ (by positivity) hP_le 3
        _ = (3 * L + 35) ^ 3 * T ^ 3 := mul_pow _ _ 3
        _ ≤ (3 * L + 35) ^ 3 * T ^ 4 := mul_le_mul_of_nonneg_left hT34 (by positivity)
    have hnum : 28000 * L ^ 2 * Real.pi * dfMV L M_A k *
          (3 * L + 3 * (n : ℝ) + 4 * (q : ℝ) + 22) ^ 3 +
        (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k ≤
        (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) * T ^ 4 := by
      have ha := mul_le_mul_of_nonneg_left hP3
        (by positivity : 0 ≤ 28000 * L ^ 2 * Real.pi * dfMV L M_A k)
      have hb := le_mul_of_one_le_right
        (by positivity : 0 ≤ (1000 * L ^ 2 / Real.pi) *
            (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k))
        h1T4
      have hc := le_mul_of_one_le_right
        (by positivity : 0 ≤ (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) h1T4
      linarith
    rw [div_eq_mul_one_div]
    calc _ ≤ ((28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) * T ^ 4 *
          Real.exp (((n : ℝ) + 2) * L)) *
          (16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le) hinv_sqN
          (by positivity) (by positivity)
      _ = _ := by ring
  have hdist : R0 * T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) =
      (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * T ^ 4 *
        Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) +
      16 * ((k : ℝ) + 2) *
        (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
        T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    dsimp only [R0]; unfold dfStage1RawMom; ring
  linarith [hdtn_term, htrunc_term, hdist]

/-- Stage-1 zero-mode config 2 moment bound (`M₂₀`). -/
private lemma df_stage1_zero2_moments
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let T : ℝ := Real.log (Real.log (1 / δ))
    dfT0 L k ≤ T →
      let M := Nat.floor (T ^ (1 / 5 : ℝ))
      let K := Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L))
      ∀ p n : ℕ, p < M → n ≤ K →
        |Real.sqrt (2 / L) * ∫ x in boxSetND b3 L,
            Vtilde x 2 * Real.exp ((1 + (n : ℝ)) * (x 0 + L / 2)) * dirSine1D L p (x 1)| ≤
          dfStage1RawMom L M_A M_dA M_q N k * T ^ 4 *
            Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
  intro u₀ Vtilde T
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ⟨hlog27, hT3, _⟩ := df_log_log_log_gt_one hδ hδ27
  have hT1 : 1 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have hδ1 : δ ≤ 1 := hδ27.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hExpT_eq : Real.exp T = Real.log (1 / δ) := Real.exp_log (by linarith)
  have ⟨hV_cd, hQ_cd, hV_b, hV_db, _, hQ_b, _⟩ :=
    df_Vtilde_Qtilde_C1_bounds hL hMA hMdA hMq hMdq hk1
      (hA_cd k hk) (hA_b k hk) (hdA_b k hk) (hB_cd k hk) (hB_b k hk) (hdB_b k hk)
      (hq_cd k hk) (hq_b k hk) (hdq_b k hk) (hp_cd k hk) (hp_b k hk) (hdp_b k hk)
  set T0 := dfT0 L k
  set R0 := dfStage1RawMom L M_A M_dA M_q N k
  have hMV_nn : 0 ≤ dfMV L M_A k := by
    unfold dfMV; have : 1 ≤ dfBgU0 L := le_max_left _ _; positivity
  have hMdV_nn : 0 ≤ dfMdV L M_A M_dA k := by
    unfold dfMdV; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  have hMQ_nn : 0 ≤ dfMQ L M_A M_q k := by
    unfold dfMQ; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  intro hT_ge M K p n hp hn
  have h0M : 0 < M := lt_of_le_of_lt (Nat.zero_le p) hp
  have ⟨hN1, hN_ub, hinv_sqN, hp_le, _, hn_le, hAT3_le, hpq_le, h2kT⟩ :=
    df_stage1_Nidx_bounds hL k p 0 n hT_ge hp h0M hn
  set N_idx : ℕ := Nat.floor (Real.exp T / (80 * ((k : ℝ) + 2) ^ 2))
  set c := slopeRateParam L 1 1 (p + 2) 1 n
  set Kc := symK c N_idx
  have hc_nn : 0 ≤ c := slopeRateParam_nonneg L 1 1 (p + 2) 1 n
  have hc_le : c ≤ 3 * (L + (n : ℝ) + ((p + 2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 2) :=
    slopeRateParam_le hL le_rfl (by omega) le_rfl (by omega) (by omega) le_rfl n
  have hL_le_LT : L ≤ L * T := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hT1.le hL.le
  have hLT_exp : (3 * L + 35) * T = 3 * (L * T) + 35 * T := by ring
  have hP_le : 3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 22 ≤ (3 * L + 35) * T := by
    linarith [hp_le, hn_le, hT1, hL_le_LT, hLT_exp]
  have hU_le : c + (p : ℝ) + 7 ≤ (3 * L + 35) * T := by
    push_cast at hc_le; linarith [hc_le, hP_le]
  have hU1 : 1 ≤ (3 * L + 35) * T := by linarith [hL_le_LT, hLT_exp, hT1, hL]
  have hΔ_le : 4 * symDelta c N_idx ≤ N_idx := by
    have h1 : 4 * (symDelta c N_idx : ℝ) ≤ (N_idx : ℝ) := by
      have hfl : (symDelta c N_idx : ℝ) ≤ c * Real.sqrt (N_idx : ℝ) :=
        Nat.floor_le (by positivity)
      have h4c : 4 * c ≤ Real.sqrt (N_idx : ℝ) := by
        have h1' : 4 * c ≤ (4 + 72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 := by
          have hsq : 1 ≤ ((3 * L + 35) * T) ^ 2 := one_le_pow₀ hU1
          have h3 : (3 * L + 35) * T ≤ ((3 * L + 35) * T) ^ 3 := by
            simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_right hsq (by linarith)
          have h4le : 4 ≤ 4 + 72 * Real.pi / L := by
            linarith [show (0 : ℝ) < 72 * Real.pi / L by positivity]
          have hc_le_U : c ≤ (3 * L + 35) * T := by
            linarith [hU_le, (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
          exact mul_le_mul h4le (hc_le_U.trans h3) hc_nn (by linarith)
        exact h1'.trans hAT3_le
      calc 4 * (symDelta c N_idx : ℝ) ≤ 4 * (c * Real.sqrt (N_idx : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (by norm_num)
        _ = (4 * c) * Real.sqrt (N_idx : ℝ) := by ring
        _ ≤ Real.sqrt (N_idx : ℝ) * Real.sqrt (N_idx : ℝ) :=
            mul_le_mul_of_nonneg_right h4c (Real.sqrt_nonneg _)
        _ = (N_idx : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hfreq_le : (72 * Real.pi / L) * (c + (p : ℝ) + 7) ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
    refine le_trans ?_ hAT3_le
    have h1 : (72 * Real.pi / L) * (c + (p : ℝ) + 7) ^ 3 ≤
        (72 * Real.pi / L) * ((3 * L + 35) * T) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU_le 3) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hKc_le : Kc ≤ N_idx := Nat.sub_le _ _
  have hIN := df_oppositeFace_probe_dtn_bound hL hMA hMq hδ hδ1 N hk
    (fun j hj => (hA_cd j hj).continuous) hA_b
    (fun j hj => (hB_cd j hj).continuous) hB_b
    (fun j hj => (hq_cd j hj).continuous) hq_b
    (fun j hj => (hp_cd j hj).continuous) hp_b
    heqA heqq hDtN
    (a₁ := N_idx) (a₂ := Kc) (b₁ := Kc) (b₂ := N_idx)
    (d₁ := N_idx + Kc + p + 2) (d₂ := N_idx + Kc + 1)
    hN1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rwa [← hExpT_eq])
  have heval := dfConv_zeroConfig2_eval_le hL hMV_nn hMdV_nn hMQ_nn hV_cd hQ_cd.continuous
    hV_b (fun j i _ => hV_db j i) hQ_b hN1 hΔ_le (by omega) hfreq_le hIN
  refine heval.trans ?_
  have hN_pos : (0 : ℝ) < (N_idx : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1T4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT1.le
  have hT34 : T ^ 3 ≤ T ^ 4 := by
    simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hT1.le (pow_nonneg hT_pos.le 3)
  have hdtn_term : (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) *
      (dfCdtn L M_A M_q N k * (N_idx : ℝ) *
        Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) ≤
      (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * T ^ 4 *
        Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    have hrew : (2 * L ^ 3 / (Real.pi * (N_idx : ℝ))) *
        (dfCdtn L M_A M_q N k * (N_idx : ℝ) *
          Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2)))) =
        (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
          Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) := by
      field_simp [Real.pi_pos.ne', hN_pos.ne']
    rw [hrew]
    have hexp_dec : Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) ≤
        Real.exp (-(1 / 2 : ℝ) * T) := by
      refine Real.exp_le_exp.mpr ?_
      rw [← hExpT_eq, neg_div, show -(1 / 2 : ℝ) * T = -((1 / 2 : ℝ) * T) by ring,
        neg_le_neg_iff]
      have hdiv : T ≤ Real.exp T / (2 * ((k : ℝ) + 2)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have h1eL : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
    have hcd_nn : 0 ≤ dfCdtn L M_A M_q N k := dfCdtn_nonneg hL hMA hMq N k
    calc _ ≤ (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * Real.exp (-(1 / 2 : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hexp_dec (by positivity)
      _ ≤ (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k *
            (T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_mul_of_one_le_left (Real.exp_pos _).le h1T4).trans
            (le_mul_of_one_le_right (by positivity) h1eL)
      _ = _ := by ring
  have htrunc_term : ((28000 * L ^ 2 * Real.pi * dfMV L M_A k *
        (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 22) ^ 3 +
        (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
        Real.exp (((n : ℝ) + 2) * L)) / Real.sqrt (N_idx : ℝ) ≤
      16 * ((k : ℝ) + 2) *
        (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
        T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    have hP3 : (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 22) ^ 3 ≤ (3 * L + 35) ^ 3 * T ^ 4 := by
      calc (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 22) ^ 3
          ≤ ((3 * L + 35) * T) ^ 3 := pow_le_pow_left₀ (by positivity) hP_le 3
        _ = (3 * L + 35) ^ 3 * T ^ 3 := mul_pow _ _ 3
        _ ≤ (3 * L + 35) ^ 3 * T ^ 4 := mul_le_mul_of_nonneg_left hT34 (by positivity)
    have hnum : 28000 * L ^ 2 * Real.pi * dfMV L M_A k *
          (3 * L + 3 * (n : ℝ) + 4 * (p : ℝ) + 22) ^ 3 +
        (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
        (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k ≤
        (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) * T ^ 4 := by
      have ha := mul_le_mul_of_nonneg_left hP3
        (by positivity : 0 ≤ 28000 * L ^ 2 * Real.pi * dfMV L M_A k)
      have hb := le_mul_of_one_le_right
        (by positivity : 0 ≤ (1000 * L ^ 2 / Real.pi) *
            (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k))
        h1T4
      have hc := le_mul_of_one_le_right
        (by positivity : 0 ≤ (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) h1T4
      linarith
    rw [div_eq_mul_one_div]
    calc _ ≤ ((28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) * T ^ 4 *
          Real.exp (((n : ℝ) + 2) * L)) *
          (16 * ((k : ℝ) + 2) * Real.exp (-(1 / 2 : ℝ) * T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le) hinv_sqN
          (by positivity) (by positivity)
      _ = _ := by ring
  have hdist : R0 * T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) =
      (2 * L ^ 3 / Real.pi) * dfCdtn L M_A M_q N k * T ^ 4 *
        Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) +
      16 * ((k : ℝ) + 2) *
        (28000 * L ^ 2 * Real.pi * dfMV L M_A k * (3 * L + 35) ^ 3 +
          (1000 * L ^ 2 / Real.pi) * (2 * dfMV L M_A k + L * dfMdV L M_A M_dA k) +
          (120 * L ^ 2 / Real.pi) * (L + 1) * dfMQ L M_A M_q k) *
        T ^ 4 * Real.exp (-(1 / 2 : ℝ) * T) * Real.exp (((n : ℝ) + 2) * L) := by
    dsimp only [R0]; unfold dfStage1RawMom; ring
  linarith [hdtn_term, htrunc_term, hdist]

/-- **Stage 1 Main Theorem — Double-Log `H⁻¹` & `L²` Stability for All 3 Convection Components:**
From disjoint opposite-face (`F_+ × F_-`) DtN measurements (`0 < δ ≤ exp(-27)`), recovers all 3
components of `Ṽ = u₀^{k-1}(A_k - B_k)` with explicit double-log `H⁻¹` rate
`O((log log(1/δ))^{-1/5})` AND explicit `L²` rate `O((log log(1/δ))^{-1/20})`! -/
private lemma df_stage1_doubleLog_convection_stability
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let T : ℝ := Real.log (Real.log (1 / δ))
    (∀ j : Fin 3, ∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, Vtilde x j * φ x| ≤
        dfConvDoubleLogConst L M_A M_dA M_q N k * T ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖) ∧
    (∀ j : Fin 3,
      Real.sqrt (∫ x in boxSetND b3 L, Vtilde x j ^ 2) ≤
        dfConvL2Const L M_A M_dA M_q N k * T ^ (-(1 / 20 : ℝ))) := by
  intro u₀ Vtilde T
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ⟨hlog27, hT3, _⟩ := df_log_log_log_gt_one hδ hδ27
  have hT1 : 1 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have ⟨hV_cd, _, hV_b, hV_db, hV_gb, _, _⟩ :=
    df_Vtilde_Qtilde_C1_bounds hL hMA hMdA hMq hMdq hk1
      (hA_cd k hk) (hA_b k hk) (hdA_b k hk) (hB_cd k hk) (hB_b k hk) (hdB_b k hk)
      (hq_cd k hk) (hq_b k hk) (hdq_b k hk) (hp_cd k hk) (hp_b k hk) (hdp_b k hk)
  set T0 := dfT0 L k
  set R0 := dfStage1RawMom L M_A M_dA M_q N k
  have hMV_nn : 0 ≤ dfMV L M_A k := by
    unfold dfMV; have : 1 ≤ dfBgU0 L := le_max_left _ _; positivity
  have hMdV_nn : 0 ≤ dfMdV L M_A M_dA k := by
    unfold dfMdV; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  have hMQ_nn : 0 ≤ dfMQ L M_A M_q k := by
    unfold dfMQ; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  have hR0_nn : 0 ≤ R0 := by
    dsimp only [R0]; unfold dfStage1RawMom
    have hcd : 0 ≤ dfCdtn L M_A M_q N k := dfCdtn_nonneg hL hMA hMq N k
    positivity
  have hT0_ge : max 32 ((4 / (1 / 2 : ℝ)) *
      Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1))) ≤ T0 := by
    have h4 : (4 / (1 / 2 : ℝ)) = 8 := by norm_num
    rw [h4]
    exact le_max_left _ _
  have hpos_mom := df_stage1_pos_moments hL hMA hMdA hMq hMdq hδ hδ27 N hk
    hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
  have hzero1_mom := df_stage1_zero1_moments hL hMA hMdA hMq hMdq hδ hδ27 N hk
    hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
  have hzero2_mom := df_stage1_zero2_moments hL hMA hMdA hMq hMdq hδ hδ27 N hk
    hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
  -- Assemble all 3 `H⁻¹` double-log bounds:
  have hH1_all : ∀ j : Fin 3, ∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, Vtilde x j * φ x| ≤
        dfConvDoubleLogConst L M_A M_dA M_q N k * T ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := by
    intro j φ hφ hφ_bdry
    have hTpow_nn : 0 ≤ T ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg hT_pos.le _
    match j with
    | 0 =>
      have h0 := df_polyLog_Hminus1_of_expDecay_moments hL hMV_nn (by positivity : 0 ≤ 45 * R0)
        (by norm_num : (0 : ℝ) < 1 / 2) hT1 hT0_ge (hV_cd 0).continuous (hV_b 0)
        (by
          intro hT_ge _ρ _M _K p q n hp hq hn
          have hn' : n ≤ Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L)) := by
            dsimp only [_K, _ρ] at hn
            unfold dfRho; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hn; exact hn
          have h1 := (hpos_mom hT_ge p q n hp hq hn').1
          have hT34 : T ^ 3 ≤ T ^ 4 := by
            simpa [pow_succ, mul_one] using
              mul_le_mul_of_nonneg_left hT1.le (pow_nonneg hT_pos.le 3)
          refine h1.trans ?_
          have := mul_le_mul_of_nonneg_left hT34 (by positivity : 0 ≤ 45 * R0)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le)
            (Real.exp_pos _).le)
        hφ hφ_bdry
      refine h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hTpow_nn)
        (norm_nonneg _))
      unfold dfConvDoubleLogConst dfPolyLogConst dfRho
      exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    | 1 =>
      have h1 := df_Hminus1_tangential_combine_1 hL hMV_nn hMdV_nn hR0_nn
        (by positivity : 0 ≤ 45 * R0) (by norm_num : (0 : ℝ) < 1 / 2) hT1 hT0_ge
        (hV_cd 1) (hV_b 1) (hV_db 1 1)
        (by
          intro hT_ge _ρ _M _K q n hq hn
          have hn' : n ≤ Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L)) := by
            dsimp only [_K, _ρ] at hn
            unfold dfRho; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hn; exact hn
          exact hzero1_mom hT_ge q n hq hn')
        (by
          intro hT_ge _ρ _M _K p q n hp hq hn
          have hn' : n ≤ Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L)) := by
            dsimp only [_K, _ρ] at hn
            unfold dfRho; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hn; exact hn
          exact (hpos_mom hT_ge p q n hp hq hn').2.1)
        hφ hφ_bdry
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hTpow_nn)
        (norm_nonneg _))
      unfold dfConvDoubleLogConst dfPolyLogConst dfRho
      exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    | 2 =>
      have h2 := df_Hminus1_tangential_combine_2 hL hMV_nn hMdV_nn hR0_nn
        (by positivity : 0 ≤ 45 * R0) (by norm_num : (0 : ℝ) < 1 / 2) hT1 hT0_ge
        (hV_cd 2) (hV_b 2) (hV_db 2 2)
        (by
          intro hT_ge _ρ _M _K p n hp hn
          have hn' : n ≤ Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L)) := by
            dsimp only [_K, _ρ] at hn
            unfold dfRho; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hn; exact hn
          exact hzero2_mom hT_ge p n hp hn')
        (by
          intro hT_ge _ρ _M _K p q n hp hq hn
          have hn' : n ≤ Nat.floor ((1 / 4 : ℝ) * T / Real.log (dfRho L)) := by
            dsimp only [_K, _ρ] at hn
            unfold dfRho; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hn; exact hn
          exact (hpos_mom hT_ge p q n hp hq hn').2.2)
        hφ hφ_bdry
      refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hTpow_nn)
        (norm_nonneg _))
      unfold dfConvDoubleLogConst dfPolyLogConst dfRho
      exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨hH1_all, fun j => ?_⟩
  have hC_pos : 0 < dfConvDoubleLogConst L M_A M_dA M_q N k :=
    dfConvDoubleLogConst_pos hL hMA hMdA hMq N k
  have hε_pos : 0 < dfConvDoubleLogConst L M_A M_dA M_q N k * T ^ (-(1 / 5 : ℝ)) :=
    mul_pos hC_pos (Real.rpow_pos_of_pos hT_pos _)
  have hL2 := df_L2_le_of_Hminus1_and_C1 hL hMV_nn (by positivity : 0 ≤ 3 * dfMdV L M_A M_dA k)
    hε_pos (hV_cd j) (hV_b j) (hV_gb j) (fun hφ hφ_b => hH1_all j hφ hφ_b)
  refine hL2.trans_eq ?_
  unfold dfConvL2Const
  rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
  norm_num; ring

/-! ### Section 5: Stage 2 Triple-Log Reaction Stability (`Q̃` and `u₀^k (q_{k+1} - p_{k+1})`) -/

/-- Explicit `s`-dependent (`s = x 0 + L / 2`) pointwise bounds on `topFaceHarm` and `botFaceHarm`
giving exact `exp(-lam0 * L) * exp(2 * lam1 * s) * exp(lam0 * (L - s)) = exp((2 * lam1 - lam0) * s)`
cancellation in the Stage-2 convection residual. -/
private lemma df_stage2_conv_residual_bound {L L2_bd : ℝ} (hL : 0 < L) (_hL2_nn : 0 ≤ L2_bd)
    {V : R3 → R3} (hV_c : ∀ j : Fin 3, Continuous (fun x => V x j))
    (hV_L2 : ∀ j : Fin 3, Real.sqrt (∫ x in boxSetND b3 L, V x j ^ 2) ≤ L2_bd)
    {N_idx K d_p d_q n : ℕ} (hN1 : 1 ≤ N_idx) (hK_le : K ≤ N_idx)
    (hrate : 2 * faceHarmFreq L N_idx K - faceHarmFreq L d_p d_q ≤ (n : ℝ) + 2) :
    let g₁ := topFaceHarm L N_idx K
    let g₂ := topFaceHarm L K N_idx
    let h := botFaceHarm L d_p d_q
    let lam0 := faceHarmFreq L d_p d_q
    |8 * Real.exp (-lam0 * L) * ∫ x in boxSetND b3 L,
        ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ * h x| ≤
      (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * (N_idx : ℝ) *
        Real.exp (((n : ℝ) + 2) * L) * L2_bd := by
  intro g₁ g₂ h lam0
  set lam1 := faceHarmFreq L N_idx K
  have hlam1_sym : faceHarmFreq L K N_idx = lam1 := by
    dsimp only [lam1]; unfold faceHarmFreq; congr 1; simp only [add_comm]
  have hlam1_pos : 0 < lam1 := faceHarmFreq_pos hL N_idx K
  have hlam0_pos : 0 < lam0 := faceHarmFreq_pos hL d_p d_q
  have hsq2L : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hN_ge1 : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
  have hlam1_le : lam1 ≤ (5 * Real.pi / L) * (N_idx : ℝ) := by
    have h1 : (N_idx : ℝ) + 1 ≤ 3 * (N_idx : ℝ) := by linarith
    have h2 : (K : ℝ) + 1 ≤ 3 * (N_idx : ℝ) := by
      have : (K : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hK_le
      linarith
    have hsq : lam1 ^ 2 ≤ ((5 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
      dsimp only [lam1]; rw [faceHarmFreq_sq]
      have ha : (Real.pi * ((N_idx : ℝ) + 1) / L) ^ 2 ≤ ((3 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc Real.pi * ((N_idx : ℝ) + 1) / L ≤ Real.pi * (3 * (N_idx : ℝ)) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hL.le
          _ = (3 * Real.pi / L) * (N_idx : ℝ) := by ring
      have hb : (Real.pi * ((K : ℝ) + 1) / L) ^ 2 ≤ ((3 * Real.pi / L) * (N_idx : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc Real.pi * ((K : ℝ) + 1) / L ≤ Real.pi * (3 * (N_idx : ℝ)) / L :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le) hL.le
          _ = (3 * Real.pi / L) * (N_idx : ℝ) := by ring
      have hnn : 0 ≤ ((Real.pi / L) * (N_idx : ℝ)) ^ 2 := sq_nonneg _
      linarith [show ((3 * Real.pi / L) * (N_idx : ℝ)) ^ 2 =
          9 * ((Real.pi / L) * (N_idx : ℝ)) ^ 2 by ring,
        show ((5 * Real.pi / L) * (N_idx : ℝ)) ^ 2 =
          25 * ((Real.pi / L) * (N_idx : ℝ)) ^ 2 by ring]
    exact (sq_le_sq₀ hlam1_pos.le (by positivity)).mp hsq
  have htop_pt : ∀ (m₁ m₂ : ℕ) {x : R3}, x ∈ closedBox3 L →
      |topFaceHarm L m₁ m₂ x| ≤ (2 / L) * Real.exp (faceHarmFreq L m₁ m₂ * (x 0 + L / 2)) ∧
      ‖gradR3 (topFaceHarm L m₁ m₂) x‖ ≤
        (6 / L) * faceHarmFreq L m₁ m₂ * Real.exp (faceHarmFreq L m₁ m₂ * (x 0 + L / 2)) := by
    intro m₁ m₂ x hx
    set lm := faceHarmFreq L m₁ m₂
    have hlm_pos : 0 < lm := faceHarmFreq_pos hL m₁ m₂
    have ⟨hs0, _⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    dsimp only [x0Shift] at hs0
    have hsh : |Real.sinh (lm * (x 0 + L / 2))| ≤ Real.exp (lm * (x 0 + L / 2)) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hlm_pos.le hs0)), Real.sinh_eq]
      linarith [Real.exp_pos (-(lm * (x 0 + L / 2))), Real.exp_pos (lm * (x 0 + L / 2))]
    have hch : |Real.cosh (lm * (x 0 + L / 2))| ≤ Real.exp (lm * (x 0 + L / 2)) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      have := Real.exp_le_exp.mpr
        (show -(lm * (x 0 + L / 2)) ≤ lm * (x 0 + L / 2) by linarith [mul_nonneg hlm_pos.le hs0])
      linarith
    have hω1 : Real.pi * ((m₁ : ℝ) + 1) / L ≤ lm := by
      have hsq : (Real.pi * ((m₁ : ℝ) + 1) / L) ^ 2 ≤ lm ^ 2 := by
        dsimp only [lm]; rw [faceHarmFreq_sq]; linarith [sq_nonneg (Real.pi * ((m₂ : ℝ) + 1) / L)]
      exact (sq_le_sq₀ (by positivity) hlm_pos.le).mp hsq
    have hω2 : Real.pi * ((m₂ : ℝ) + 1) / L ≤ lm := by
      have hsq : (Real.pi * ((m₂ : ℝ) + 1) / L) ^ 2 ≤ lm ^ 2 := by
        dsimp only [lm]; rw [faceHarmFreq_sq]; linarith [sq_nonneg (Real.pi * ((m₁ : ℝ) + 1) / L)]
      exact (sq_le_sq₀ (by positivity) hlm_pos.le).mp hsq
    constructor
    · unfold topFaceHarm; rw [abs_mul, abs_mul]
      calc |Real.sinh (lm * (x 0 + L / 2))| * |dirSine1D L m₁ (x 1)| * |dirSine1D L m₂ (x 2)|
          ≤ Real.exp (lm * (x 0 + L / 2)) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul hsh (df_abs_dirSine1D_le m₁ (x 1)) (abs_nonneg _)
              (Real.exp_pos _).le) (df_abs_dirSine1D_le m₂ (x 2)) (abs_nonneg _) (by positivity)
        _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (lm * (x 0 + L / 2)) := by ring
        _ = (2 / L) * Real.exp (lm * (x 0 + L / 2)) := by rw [hsq2L]
    · rw [gradR3_topFaceHarm]
      have ht1 := norm_add_le
        ((lm * Real.cosh (lm * (x 0 + L / 2)) * dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)) •
          b3 0 +
          (Real.sinh (lm * (x 0 + L / 2)) * ((Real.pi * ((m₁ : ℝ) + 1) / L) * dirCos1D L m₁ (x 1)) *
            dirSine1D L m₂ (x 2)) • b3 1)
        ((Real.sinh (lm * (x 0 + L / 2)) * dirSine1D L m₁ (x 1) *
          ((Real.pi * ((m₂ : ℝ) + 1) / L) * dirCos1D L m₂ (x 2))) • b3 2)
      have ht2 := norm_add_le
        ((lm * Real.cosh (lm * (x 0 + L / 2)) * dirSine1D L m₁ (x 1) * dirSine1D L m₂ (x 2)) • b3 0)
        ((Real.sinh (lm * (x 0 + L / 2)) * ((Real.pi * ((m₁ : ℝ) + 1) / L) * dirCos1D L m₁ (x 1)) *
          dirSine1D L m₂ (x 2)) • b3 1)
      have hc0 : ‖(lm * Real.cosh (lm * (x 0 + L / 2)) * dirSine1D L m₁ (x 1) *
            dirSine1D L m₂ (x 2)) • b3 0‖ ≤ (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) := by
        rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one, abs_mul, abs_mul, abs_mul,
          abs_of_pos hlm_pos]
        calc lm * |Real.cosh (lm * (x 0 + L / 2))| * |dirSine1D L m₁ (x 1)| * |dirSine1D L m₂ (x 2)|
            ≤ lm * Real.exp (lm * (x 0 + L / 2)) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hch hlm_pos.le)
                (df_abs_dirSine1D_le m₁ (x 1)) (abs_nonneg _) (by positivity))
                (df_abs_dirSine1D_le m₂ (x 2)) (abs_nonneg _) (by positivity)
          _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lm *
                Real.exp (lm * (x 0 + L / 2)) := by ring
          _ = (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) := by rw [hsq2L]
      have hc1 : ‖(Real.sinh (lm * (x 0 + L / 2)) * ((Real.pi * ((m₁ : ℝ) + 1) / L) *
            dirCos1D L m₁ (x 1)) * dirSine1D L m₂ (x 2)) • b3 1‖ ≤
            (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) := by
        rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 1, mul_one, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < Real.pi * ((m₁ : ℝ) + 1) / L)]
        calc _ ≤ Real.exp (lm * (x 0 + L / 2)) * (lm * Real.sqrt (2 / L)) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul hsh
                (mul_le_mul hω1 (abs_dirCos1D_le hL m₁ (x 1)) (abs_nonneg _) hlm_pos.le)
                (by positivity) (Real.exp_pos _).le)
                (df_abs_dirSine1D_le m₂ (x 2)) (abs_nonneg _) (by positivity)
          _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lm *
                Real.exp (lm * (x 0 + L / 2)) := by ring
          _ = (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) := by rw [hsq2L]
      have hc2 : ‖(Real.sinh (lm * (x 0 + L / 2)) * dirSine1D L m₁ (x 1) *
            ((Real.pi * ((m₂ : ℝ) + 1) / L) * dirCos1D L m₂ (x 2))) • b3 2‖ ≤
            (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) := by
        rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < Real.pi * ((m₂ : ℝ) + 1) / L)]
        calc _ ≤ Real.exp (lm * (x 0 + L / 2)) * Real.sqrt (2 / L) * (lm * Real.sqrt (2 / L)) :=
              mul_le_mul (mul_le_mul hsh (df_abs_dirSine1D_le m₁ (x 1)) (abs_nonneg _)
                (Real.exp_pos _).le)
                (mul_le_mul hω2 (abs_dirCos1D_le hL m₂ (x 2)) (abs_nonneg _) hlm_pos.le)
                (by positivity) (by positivity)
          _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * lm *
                Real.exp (lm * (x 0 + L / 2)) := by ring
          _ = (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) := by rw [hsq2L]
      linarith [show (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) +
        (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) +
        (2 / L) * lm * Real.exp (lm * (x 0 + L / 2)) =
        (6 / L) * lm * Real.exp (lm * (x 0 + L / 2)) by ring]
  have hbot_pt : ∀ {x : R3}, x ∈ closedBox3 L →
      |h x| ≤ (2 / L) * Real.exp (lam0 * (L / 2 - x 0)) := fun {x} hx => by
    have ⟨_, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    dsimp only [x0Shift] at hsL
    have hnn : 0 ≤ lam0 * (L / 2 - x 0) := mul_nonneg hlam0_pos.le (by linarith)
    have hsh : |Real.sinh (lam0 * (L / 2 - x 0))| ≤ Real.exp (lam0 * (L / 2 - x 0)) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hnn), Real.sinh_eq]
      linarith [Real.exp_pos (-(lam0 * (L / 2 - x 0))), Real.exp_pos (lam0 * (L / 2 - x 0))]
    dsimp only [h]; unfold botFaceHarm; rw [abs_mul, abs_mul]
    calc |Real.sinh (lam0 * (L / 2 - x 0))| * |dirSine1D L d_p (x 1)| * |dirSine1D L d_q (x 2)|
        ≤ Real.exp (lam0 * (L / 2 - x 0)) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
          mul_le_mul (mul_le_mul hsh (df_abs_dirSine1D_le d_p (x 1)) (abs_nonneg _)
            (Real.exp_pos _).le) (df_abs_dirSine1D_le d_q (x 2)) (abs_nonneg _) (by positivity)
      _ = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (lam0 * (L / 2 - x 0)) := by ring
      _ = (2 / L) * Real.exp (lam0 * (L / 2 - x 0)) := by rw [hsq2L]
  set Cfac : ℝ := (1920 * Real.pi / L ^ 4) * (N_idx : ℝ) * Real.exp (((n : ℝ) + 2) * L)
  have hpt : ∀ x ∈ boxSetND b3 L,
      |8 * Real.exp (-lam0 * L) * (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ * h x)| ≤
        Cfac * (|V x 0| + |V x 1| + |V x 2|) := fun x hx => by
    have hcl := boxSetND_subset_closedBox3 L hx
    have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hcl
    dsimp only [x0Shift] at hs0 hsL
    have ⟨hg1, hdg1⟩ := htop_pt N_idx K hcl
    have ⟨hg2, hdg2⟩ := htop_pt K N_idx hcl
    rw [hlam1_sym] at hg2 hdg2
    have hhb := hbot_pt hcl
    have hcomb_g : ‖g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x‖ ≤
        (24 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |g₂ x| * ‖gradR3 g₁ x‖ ≤
          (12 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) := by
        calc |g₂ x| * ‖gradR3 g₁ x‖
            ≤ ((2 / L) * Real.exp (lam1 * (x 0 + L / 2))) *
                ((6 / L) * lam1 * Real.exp (lam1 * (x 0 + L / 2))) :=
              mul_le_mul hg2 hdg1 (norm_nonneg _) (by positivity)
          _ = (12 / L ^ 2) * lam1 *
                (Real.exp (lam1 * (x 0 + L / 2)) * Real.exp (lam1 * (x 0 + L / 2))) := by ring
          _ = (12 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) := by
              rw [← Real.exp_add]; congr 2; ring
      have h2 : |g₁ x| * ‖gradR3 g₂ x‖ ≤
          (12 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) := by
        calc |g₁ x| * ‖gradR3 g₂ x‖
            ≤ ((2 / L) * Real.exp (lam1 * (x 0 + L / 2))) *
                ((6 / L) * lam1 * Real.exp (lam1 * (x 0 + L / 2))) :=
              mul_le_mul hg1 hdg2 (norm_nonneg _) (by positivity)
          _ = (12 / L ^ 2) * lam1 *
                (Real.exp (lam1 * (x 0 + L / 2)) * Real.exp (lam1 * (x 0 + L / 2))) := by ring
          _ = (12 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) := by
              rw [← Real.exp_add]; congr 2; ring
      linarith [h1, h2, show (12 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) +
        (12 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) =
        (24 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)) by ring]
    have hexp_c : Real.exp (-lam0 * L) * Real.exp (2 * lam1 * (x 0 + L / 2)) *
        Real.exp (lam0 * (L / 2 - x 0)) ≤ Real.exp (((n : ℝ) + 2) * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hrew : -lam0 * L + 2 * lam1 * (x 0 + L / 2) + lam0 * (L / 2 - x 0) =
          (2 * lam1 - lam0) * (x 0 + L / 2) := by ring
      rw [hrew]
      calc (2 * lam1 - lam0) * (x 0 + L / 2)
          ≤ ((n : ℝ) + 2) * (x 0 + L / 2) := mul_le_mul_of_nonneg_right hrate hs0
        _ ≤ ((n : ℝ) + 2) * L := mul_le_mul_of_nonneg_left hsL (by positivity)
    have hV_l1 : ‖V x‖ ≤ |V x 0| + |V x 1| + |V x 2| := by
      have hsq : ‖V x‖ ^ 2 ≤ (|V x 0| + |V x 1| + |V x 2|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (V x 0), abs_nonneg (V x 1), abs_nonneg (V x 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.exp (-lam0 * L)), abs_mul]
    calc 8 * Real.exp (-lam0 * L) * (|⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ| * |h x|)
        ≤ 8 * Real.exp (-lam0 * L) *
            ((‖V x‖ * ‖g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x‖) * |h x|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)) (by positivity)
      _ ≤ 8 * Real.exp (-lam0 * L) *
            (((|V x 0| + |V x 1| + |V x 2|) *
                ((24 / L ^ 2) * lam1 * Real.exp (2 * lam1 * (x 0 + L / 2)))) *
              ((2 / L) * Real.exp (lam0 * (L / 2 - x 0)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hV_l1 hcomb_g (norm_nonneg _) (by positivity)) hhb
              (abs_nonneg _) (by positivity)) (by positivity)
      _ = (384 / L ^ 3) * lam1 *
            (Real.exp (-lam0 * L) * Real.exp (2 * lam1 * (x 0 + L / 2)) *
              Real.exp (lam0 * (L / 2 - x 0))) * (|V x 0| + |V x 1| + |V x 2|) := by ring
      _ ≤ (384 / L ^ 3) * ((5 * Real.pi / L) * (N_idx : ℝ)) *
            Real.exp (((n : ℝ) + 2) * L) * (|V x 0| + |V x 1| + |V x 2|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hlam1_le (by positivity)) hexp_c
              (by positivity) (by positivity)) (by positivity)
      _ = Cfac * (|V x 0| + |V x 1| + |V x 2|) := by dsimp only [Cfac]; field_simp [hL.ne']; ring
  have hV_vec_c : Continuous V := by
    have hrew : V = fun x => WithLp.toLp 2 (fun j : Fin 3 => V x j) := by ext x j; rfl
    rw [hrew]; exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hV_c)
  have hgg_c : Continuous (fun x : R3 => g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x) := by
    have hgc : ∀ (m₁ m₂ : ℕ), Continuous (gradR3 (topFaceHarm L m₁ m₂)) := fun m₁ m₂ => by
      unfold gradR3 gradVec
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
        (((contDiff_topFaceHarm L m₁ m₂).of_le (by norm_num)).continuous_fderiv one_ne_zero)
    exact ((contDiff_topFaceHarm L K N_idx).continuous.smul (hgc N_idx K)).add
      ((contDiff_topFaceHarm L N_idx K).continuous.smul (hgc K N_idx))
  have hint_c : Continuous (fun x : R3 =>
      8 * Real.exp (-lam0 * L) * (⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ * h x)) :=
    continuous_const.mul ((hV_vec_c.inner hgg_c).mul (contDiff_botFaceHarm L d_p d_q).continuous)
  have hL1_le : ∀ j : Fin 3, ∫ x in boxSetND b3 L, |V x j| ≤ Real.sqrt (L ^ 3) * L2_bd := by
    intro j
    have h1_mem := memLp_two_μBox3_of_continuous L (continuous_const (y := (1 : ℝ)))
    have hV_mem := memLp_two_μBox3_of_continuous L (hV_c j).abs
    have hcs := abs_real_inner_le_norm
      (h1_mem.toLp (fun _ => (1 : ℝ))) (hV_mem.toLp (fun x => |V x j|))
    have hin : ⟪h1_mem.toLp (fun _ => (1 : ℝ)), hV_mem.toLp (fun x => |V x j|)⟫_ℝ =
        ∫ x in boxSetND b3 L, |V x j| := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1_mem.coeFn_toLp, hV_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
    have hn1 : ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ = Real.sqrt (L ^ 3) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      congr 1
      have heq : ∫ x, ⟪(h1_mem.toLp (fun _ => (1 : ℝ))) x,
          (h1_mem.toLp (fun _ => (1 : ℝ))) x⟫_ℝ ∂μBox3 L =
          ∫ _x in boxSetND b3 L, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [h1_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]; ring
      rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    have hnV : ‖hV_mem.toLp (fun x => |V x j|)‖ =
        Real.sqrt (∫ x in boxSetND b3 L, V x j ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hV_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
    rw [hin, hn1, hnV] at hcs
    exact (le_abs_self _).trans
      (hcs.trans (mul_le_mul_of_nonneg_left (hV_L2 j) (Real.sqrt_nonneg _)))
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have hc_01 : Continuous (fun x => |V x 0| + |V x 1|) := (hV_c 0).abs.add (hV_c 1).abs
  have hc_012 : Continuous (fun x => |V x 0| + |V x 1| + |V x 2|) := hc_01.add (hV_c 2).abs
  have hc_rhs : Continuous (fun x => Cfac * (|V x 0| + |V x 1| + |V x 2|)) :=
    continuous_const.mul hc_012
  have hmono := setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hint_c.abs)
    (integrableOn_boxSetND_of_continuousR b3 L hc_rhs)
    (measurableSet_boxSetND b3 L) hpt
  refine hmono.trans ?_
  rw [integral_const_mul,
    integral_add
      (integrableOn_boxSetND_of_continuousR b3 L hc_01)
      (integrableOn_boxSetND_of_continuousR b3 L (hV_c 2).abs),
    integral_add
      (integrableOn_boxSetND_of_continuousR b3 L (hV_c 0).abs)
      (integrableOn_boxSetND_of_continuousR b3 L (hV_c 1).abs)]
  have hsum : (∫ x in boxSetND b3 L, |V x 0|) + (∫ x in boxSetND b3 L, |V x 1|) +
      (∫ x in boxSetND b3 L, |V x 2|) ≤ 3 * (Real.sqrt (L ^ 3) * L2_bd) := by
    linarith [hL1_le 0, hL1_le 1, hL1_le 2]
  calc Cfac * _ ≤ Cfac * (3 * (Real.sqrt (L ^ 3) * L2_bd)) :=
        mul_le_mul_of_nonneg_left hsum (by dsimp only [Cfac]; positivity)
    _ = (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * (N_idx : ℝ) *
          Real.exp (((n : ℝ) + 2) * L) * L2_bd := by dsimp only [Cfac]; ring

/-- Explicit Stage-2 asymptotic threshold `U₀(L, k)`. -/
noncomputable def dfU0 (L : ℝ) (k : ℕ) : ℝ :=
  max (max 32 (240 * Real.log (dfRho L)))
    (max (60 * (160 * ((k : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) + 2) + 2))
      (48 * 60 ^ 4 * (4 + 2 * Real.pi / L) * (L + 10) ^ 3))

/-- Explicit Stage-2 raw Laplace moment prefactor for `Q̃`. -/
noncomputable def dfStage2RawMom (L M_A M_dA M_q M_dq : ℝ) (N k : ℕ) : ℝ :=
  4 * L ^ 2 * (dfCdtn L M_A M_q N k +
      (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) +
    2 * (64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k * (L + 10) ^ 3 +
      (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k +
      (30 * L ^ 2 / Real.pi) * (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k))

/-- Explicit strictly positive triple-log `H⁻¹(Q_L)` stability constant for `Q̃`. -/
noncomputable def dfQtildeTripleLogConst (L M_A M_dA M_q M_dq : ℝ) (N k : ℕ) : ℝ :=
  dfPolyLogConst L (dfMQ L M_A M_q k) (dfStage2RawMom L M_A M_dA M_q M_dq N k)
    (1 / 60) (dfU0 L k) + 1

lemma dfQtildeTripleLogConst_pos {L M_A M_dA M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (_hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (_hMdq : 0 ≤ M_dq) (N k : ℕ) :
    0 < dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k := by
  unfold dfQtildeTripleLogConst dfPolyLogConst
  have hU0 : 1 ≤ dfBgU0 L := le_max_left _ _
  have hU1 : 1 ≤ dfBgU1 L := le_max_left _ _
  have hMQ_nn : 0 ≤ dfMQ L M_A M_q k := by unfold dfMQ; positivity
  have hU0_nn : 0 ≤ dfU0 L k :=
    le_trans (by norm_num : (0 : ℝ) ≤ 32) ((le_max_left _ _).trans (le_max_left _ _))
  have hterm_nn : 0 ≤ dfMQ L M_A M_q k * Real.sqrt (L ^ 3) * dfU0 L k ^ (1 / 5 : ℝ) := by
    positivity
  linarith [hterm_nn, le_max_left (dfMQ L M_A M_q k * Real.sqrt (L ^ 3) * dfU0 L k ^ (1 / 5 : ℝ))
    ((4 / (1 / 60 : ℝ)) * L ^ 2 * dfMQ L M_A M_q k * Real.exp L * (Real.exp L - 1) ^ 2 *
      Real.sqrt (2 / L) * ((Real.pi / L) ^ 2 + 3 * (Real.pi / L) + 2) * Real.log (dfRho L) +
      120 * (2 / (1 / 60 : ℝ)) ^ 5 * dfStage2RawMom L M_A M_dA M_q M_dq N k *
        Real.exp (2 * L) * Real.sqrt (2 / L) +
      (2 * L / Real.pi) * dfMQ L M_A M_q k * Real.sqrt (L ^ 3))]

/-- Explicit strictly positive triple-log `H⁻¹(Q_L)` stability constant for
`u₀^k (q_{k+1} - p_{k+1})` (uniform for ALL `k ∈ Finset.Icc 1 N`). -/
noncomputable def dfReactTripleLogConst (L M_A M_dA M_q M_dq : ℝ) (N k : ℕ) : ℝ :=
  2 * (dfBgU0 L + dfBgU1 L) * dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k +
    6 * ((k : ℝ) + 1) * (dfBgU1 L + dfBgU2 L) * dfConvDoubleLogConst L M_A M_dA M_q N k

lemma dfReactTripleLogConst_pos {L M_A M_dA M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) (N k : ℕ) :
    0 < dfReactTripleLogConst L M_A M_dA M_q M_dq N k := by
  unfold dfReactTripleLogConst
  have hU0 : 1 ≤ dfBgU0 L := le_max_left _ _
  have hU1 : 1 ≤ dfBgU1 L := le_max_left _ _
  have hU2 : 1 ≤ dfBgU2 L := le_max_left _ _
  have hQ_pos := dfQtildeTripleLogConst_pos hL hMA hMdA hMq hMdq N k
  have hV_pos := dfConvDoubleLogConst_pos hL hMA hMdA hMq N k
  positivity

/-- Stage-2 asymptotic threshold inequalities (part 1: `N_idx` size and exponential decay). -/
private lemma df_stage2_Nidx_part1 {L U : ℝ} (_hL : 0 < L) (k : ℕ)
    (hU_ge : dfU0 L k ≤ U) :
    let T : ℝ := Real.exp U
    let N_idx : ℕ := Nat.floor (T ^ (1 / 30 : ℝ))
    1 ≤ N_idx ∧
    (N_idx : ℝ) ≤ Real.exp (U / 30) ∧
    (N_idx : ℝ) ≤ Real.exp T / (80 * ((k : ℝ) + 2) ^ 2) ∧
    (N_idx : ℝ) * T ^ (-(1 / 20 : ℝ)) ≤ Real.exp (-(1 / 60 : ℝ) * U) ∧
    (N_idx : ℝ) * Real.exp (-Real.exp T / (2 * ((k : ℝ) + 2))) ≤
      Real.exp (-(1 / 60 : ℝ) * U) ∧
    1 / Real.sqrt (N_idx : ℝ) ≤ 2 * Real.exp (-(1 / 60 : ℝ) * U) ∧
    (4 + 2 * Real.pi / L) * ((L + 10) * U) ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
  intro T N_idx
  have hU32 : 32 ≤ U := ((le_max_left _ _).trans (le_max_left _ _)).trans hU_ge
  have hU_pos : 0 < U := by linarith
  set u : ℝ := U / 60
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_ge2 : 2 ≤ u := by
    have hk_b : 60 * (160 * ((k : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) + 2) + 2) ≤ U :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hU_ge
    have hk2_nn : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    have hk2_sq : (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by positivity
    dsimp only [u]; linarith [hk_b, hk2_sq, hk2_nn]
  have hu_big : 48 * 60 ^ 3 * (4 + 2 * Real.pi / L) * (L + 10) ^ 3 ≤ u := by
    have h1 : 48 * 60 ^ 4 * (4 + 2 * Real.pi / L) * (L + 10) ^ 3 ≤ U :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hU_ge
    dsimp only [u]; linarith
  have hT_pos : 0 < T := Real.exp_pos U
  have hT_eq_pow : T ^ (1 / 30 : ℝ) = Real.exp (2 * u) := by
    dsimp only [T, u]; rw [← Real.exp_mul]; congr 1; ring
  have hT_exp2u : Real.exp (2 * u) = Real.exp (U / 30) := by dsimp only [u]; congr 1; ring
  have ⟨_, hpow4_u, _⟩ := df_pow_le_exp hu_pos.le
  have hexp2u_ge4 : 4 ≤ Real.exp (2 * u) := by
    have h1 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [show 2 * u = u + u by ring, Real.exp_add]
    exact (by norm_num : (4 : ℝ) ≤ 2 * 2).trans (mul_le_mul h1 h1 (by norm_num) (by linarith))
  have hN1 : 1 ≤ N_idx := by
    dsimp only [N_idx]; rw [hT_eq_pow, Nat.le_floor_iff (Real.exp_pos _).le]
    push_cast; linarith [hexp2u_ge4]
  have hN_ub : (N_idx : ℝ) ≤ Real.exp (U / 30) := by
    dsimp only [N_idx]; rw [hT_eq_pow, hT_exp2u]; exact Nat.floor_le (Real.exp_pos _).le
  have hN_lb : Real.exp (2 * u) / 2 ≤ (N_idx : ℝ) := by
    have hlt := Nat.lt_floor_add_one (T ^ (1 / 30 : ℝ))
    rw [hT_eq_pow] at hlt
    dsimp only [N_idx]; rw [hT_eq_pow]; linarith [hlt, hexp2u_ge4]
  have hsqN_lb : Real.exp u / 2 ≤ Real.sqrt (N_idx : ℝ) := by
    have hsq : (Real.exp u / 2) ^ 2 ≤ (N_idx : ℝ) := by
      rw [div_pow, ← Real.exp_nat_mul]
      have h2u : (2 : ℕ) * u = 2 * u := by push_cast; ring
      rw [h2u]
      refine le_trans ?_ hN_lb
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hinv_sqN : 1 / Real.sqrt (N_idx : ℝ) ≤ 2 * Real.exp (-(1 / 60 : ℝ) * U) := by
    have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [div_le_iff₀ hsqN_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqN_lb
      (by positivity : 0 ≤ 2 * Real.exp (-(1 / 60 : ℝ) * U))
    have h1 : 2 * Real.exp (-(1 / 60 : ℝ) * U) * (Real.exp u / 2) = 1 := by
      dsimp only [u]
      calc 2 * Real.exp (-(1 / 60 : ℝ) * U) * (Real.exp (U / 60) / 2)
          = Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (U / 60) := by ring
        _ = Real.exp (-(1 / 60 : ℝ) * U + U / 60) := (Real.exp_add _ _).symm
        _ = 1 := by ring_nf; simp
    linarith [hmul, h1]
  have hN_T20 : (N_idx : ℝ) * T ^ (-(1 / 20 : ℝ)) ≤ Real.exp (-(1 / 60 : ℝ) * U) := by
    have hT20 : T ^ (-(1 / 20 : ℝ)) = Real.exp (-(1 / 20 : ℝ) * U) := by
      dsimp only [T]; rw [← Real.exp_mul]; congr 1; ring
    rw [hT20]
    calc (N_idx : ℝ) * Real.exp (-(1 / 20 : ℝ) * U)
        ≤ Real.exp (U / 30) * Real.exp (-(1 / 20 : ℝ) * U) :=
          mul_le_mul_of_nonneg_right hN_ub (Real.exp_pos _).le
      _ = Real.exp (-(1 / 60 : ℝ) * U) := by rw [← Real.exp_add]; congr 1; ring
  have hT_ge_160 : 160 * ((k : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) + 2) + 2 ≤ T := by
    have hk_b : 60 * (160 * ((k : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) + 2) + 2) ≤ U :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hU_ge
    have hU_le_T : U ≤ T := by dsimp only [T]; linarith [Real.add_one_le_exp U]
    have hnn : 0 ≤ 160 * ((k : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) + 2) + 2 := by positivity
    linarith [hk_b, hU_le_T, hnn]
  have ⟨hpow2_T, _, _⟩ := df_pow_le_exp hT_pos.le
  have hN_le_expT : (N_idx : ℝ) ≤ Real.exp T / (80 * ((k : ℝ) + 2) ^ 2) := by
    have hN_le_T : (N_idx : ℝ) ≤ T := hN_ub.trans (Real.exp_le_exp.mpr (by linarith))
    refine hN_le_T.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h160 : 160 * ((k : ℝ) + 2) ^ 2 ≤ T := by
      linarith [hT_ge_160, show (0 : ℝ) ≤ 4 * ((k : ℝ) + 2) + 2 by positivity]
    have h1 : 80 * ((k : ℝ) + 2) ^ 2 * T ≤ T ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right h160 hT_pos.le
      linarith [hm, show T * T = T ^ 2 by ring]
    linarith [h1, hpow2_T]
  have hN_dtn_dec : (N_idx : ℝ) * Real.exp (-Real.exp T / (2 * ((k : ℝ) + 2))) ≤
      Real.exp (-(1 / 60 : ℝ) * U) := by
    have hN_le_eU : (N_idx : ℝ) ≤ Real.exp U := hN_ub.trans (Real.exp_le_exp.mpr (by linarith))
    have h2u_le : 2 * U ≤ Real.exp T / (2 * ((k : ℝ) + 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hU_le_T : U ≤ T := by dsimp only [T]; linarith [Real.add_one_le_exp U]
      have h8k : 8 * ((k : ℝ) + 2) ≤ T := by
        have hk2_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hk2_sq : 2 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_right hk2_ge (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
        linarith [hT_ge_160, hk2_sq, show (0 : ℝ) ≤ 4 * ((k : ℝ) + 2) + 2 by positivity]
      have h1 : 4 * ((k : ℝ) + 2) * T ≤ T ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_right h8k hT_pos.le
        linarith [hm, show T * T = T ^ 2 by ring]
      have h2 : 2 * U * (2 * ((k : ℝ) + 2)) ≤ 4 * ((k : ℝ) + 2) * T := by
        have hm := mul_le_mul_of_nonneg_left hU_le_T (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ) + 2))
        linarith [hm, show 2 * U * (2 * ((k : ℝ) + 2)) = 4 * ((k : ℝ) + 2) * U by ring]
      linarith [h1, h2, hpow2_T]
    calc (N_idx : ℝ) * Real.exp (-Real.exp T / (2 * ((k : ℝ) + 2)))
        ≤ Real.exp U * Real.exp (-2 * U) := by
          refine mul_le_mul hN_le_eU (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le (Real.exp_pos _).le
          rw [neg_div]; linarith [h2u_le]
      _ = Real.exp (-U) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 60 : ℝ) * U) := Real.exp_le_exp.mpr (by linarith)
  have hbig_sqN : (4 + 2 * Real.pi / L) * ((L + 10) * U) ^ 3 ≤ Real.sqrt (N_idx : ℝ) := by
    have h1 : (4 + 2 * Real.pi / L) * ((L + 10) * U) ^ 3 =
        (48 * 60 ^ 3 * (4 + 2 * Real.pi / L) * (L + 10) ^ 3) * (u ^ 3 / 48) := by
      dsimp only [u]; ring
    rw [h1]
    calc (48 * 60 ^ 3 * (4 + 2 * Real.pi / L) * (L + 10) ^ 3) * (u ^ 3 / 48)
        ≤ u * (u ^ 3 / 48) := mul_le_mul_of_nonneg_right hu_big (by positivity)
      _ = (u ^ 4 / 24) / 2 := by ring
      _ ≤ Real.exp u / 2 := div_le_div_of_nonneg_right hpow4_u (by norm_num)
      _ ≤ Real.sqrt (N_idx : ℝ) := hsqN_lb
  exact ⟨hN1, hN_ub, hN_le_expT, hN_T20, hN_dtn_dec, hinv_sqN, hbig_sqN⟩

/-- Stage-2 asymptotic threshold inequalities for `N_idx = ⌊T^{1/30}⌋` with `T = exp U`. -/
private lemma df_stage2_Nidx_bounds {L U : ℝ} (hL : 0 < L) (k p q n : ℕ)
    (hU_ge : dfU0 L k ≤ U)
    (hp : p < Nat.floor (U ^ (1 / 5 : ℝ)))
    (hq : q < Nat.floor (U ^ (1 / 5 : ℝ)))
    (hn : n ≤ Nat.floor ((1 / 120 : ℝ) * U / Real.log (dfRho L))) :
    let T : ℝ := Real.exp U
    let N_idx : ℕ := Nat.floor (T ^ (1 / 30 : ℝ))
    1 ≤ N_idx ∧
    (N_idx : ℝ) ≤ Real.exp (U / 30) ∧
    (N_idx : ℝ) ≤ Real.exp T / (80 * ((k : ℝ) + 2) ^ 2) ∧
    (N_idx : ℝ) * T ^ (-(1 / 20 : ℝ)) ≤ Real.exp (-(1 / 60 : ℝ) * U) ∧
    (N_idx : ℝ) * Real.exp (-Real.exp T / (2 * ((k : ℝ) + 2))) ≤
      Real.exp (-(1 / 60 : ℝ) * U) ∧
    1 / Real.sqrt (N_idx : ℝ) ≤ 2 * Real.exp (-(1 / 60 : ℝ) * U) ∧
    4 * symDelta (symRateParam L p q n) N_idx ≤ N_idx ∧
    4 * (p + q + 3) ≤ N_idx ∧
    (2 * Real.pi / L) * (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3 ≤
      Real.sqrt (N_idx : ℝ) ∧
    2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6 ≤ (L + 10) * U := by
  intro T N_idx
  have ⟨hN1, hN_ub, hN_le_expT, hN_T20, hN_dtn_dec, hinv_sqN, hbig_sqN⟩ :=
    df_stage2_Nidx_part1 hL k hU_ge
  have heL : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hρ_gt3 : 3 < dfRho L := by
    unfold dfRho; rw [lt_div_iff₀ (by linarith)]; linarith
  have hlog_rho : 1 < Real.log (dfRho L) := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hU32 : 32 ≤ U := ((le_max_left _ _).trans (le_max_left _ _)).trans hU_ge
  have hU_pos : 0 < U := by linarith
  have hM_le_U : (Nat.floor (U ^ (1 / 5 : ℝ)) : ℝ) ≤ U := by
    refine (Nat.floor_le (Real.rpow_nonneg hU_pos.le _)).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ U)
      (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have hp_le : (p : ℝ) ≤ U := le_trans (by exact_mod_cast hp.le) hM_le_U
  have hq_le : (q : ℝ) ≤ U := le_trans (by exact_mod_cast hq.le) hM_le_U
  have hn_le : (n : ℝ) ≤ U := by
    refine le_trans (by exact_mod_cast hn) ((Nat.floor_le (by positivity)).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    have hm := mul_le_mul_of_nonneg_left hlog_rho.le hU_pos.le
    linarith [hm, hU_pos]
  have hL_le_LU : L ≤ L * U := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ U) hL.le
  have hLU_exp : (L + 10) * U = L * U + 10 * U := by ring
  have hpoly_U : 2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6 ≤ (L + 10) * U := by
    linarith [hp_le, hq_le, hn_le, hU32, hL_le_LU, hLU_exp]
  have hc_le : symRateParam L p q n ≤ (p : ℝ) + (q : ℝ) + (n : ℝ) + L + 2 :=
    symRateParam_le hL p q n
  have hcpq_le : symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4 ≤ (L + 10) * U := by
    linarith [hc_le, hp_le, hq_le, hn_le, hU32, hL_le_LU, hLU_exp]
  have hLU1 : 1 ≤ (L + 10) * U := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ U) (by linarith : 0 ≤ L + 10)
    linarith
  have hLU3 : (L + 10) * U ≤ ((L + 10) * U) ^ 3 := by
    have hsq : 1 ≤ ((L + 10) * U) ^ 2 := one_le_pow₀ hLU1
    simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_right hsq (by linarith)
  have h4le : 4 ≤ 4 + 2 * Real.pi / L := by
    linarith [show (0 : ℝ) < 2 * Real.pi / L by positivity]
  have hc_nn : 0 ≤ symRateParam L p q n := symRateParam_nonneg L p q n
  have hΔ_le : 4 * symDelta (symRateParam L p q n) N_idx ≤ N_idx := by
    have h1 : 4 * (symDelta (symRateParam L p q n) N_idx : ℝ) ≤ (N_idx : ℝ) := by
      have hfl : (symDelta (symRateParam L p q n) N_idx : ℝ) ≤
          symRateParam L p q n * Real.sqrt (N_idx : ℝ) := Nat.floor_le (by positivity)
      have hc_le_LU : symRateParam L p q n ≤ (L + 10) * U := by
        linarith [hcpq_le, (Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
      have h4c : 4 * symRateParam L p q n ≤ Real.sqrt (N_idx : ℝ) :=
        (mul_le_mul h4le (hc_le_LU.trans hLU3) hc_nn (by linarith)).trans hbig_sqN
      calc 4 * (symDelta (symRateParam L p q n) N_idx : ℝ)
          ≤ 4 * (symRateParam L p q n * Real.sqrt (N_idx : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (by norm_num)
        _ = (4 * symRateParam L p q n) * Real.sqrt (N_idx : ℝ) := by ring
        _ ≤ Real.sqrt (N_idx : ℝ) * Real.sqrt (N_idx : ℝ) :=
            mul_le_mul_of_nonneg_right h4c (Real.sqrt_nonneg _)
        _ = (N_idx : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hpq_le : 4 * (p + q + 3) ≤ N_idx := by
    have h1 : (4 * (p + q + 3) : ℝ) ≤ (N_idx : ℝ) := by
      have hN1r : (1 : ℝ) ≤ (N_idx : ℝ) := by exact_mod_cast hN1
      have hsq_le_N : Real.sqrt (N_idx : ℝ) ≤ (N_idx : ℝ) := by
        have h1' : (N_idx : ℝ) ≤ (N_idx : ℝ) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_left hN1r (Nat.cast_nonneg N_idx)
        exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
      have hpq3 : ((p : ℝ) + (q : ℝ) + 3) ≤ (L + 10) * U := by
        linarith [hp_le, hq_le, hU32, hL_le_LU, hLU_exp]
      have hlt : (4 * (p + q + 3) : ℝ) ≤ (4 + 2 * Real.pi / L) * ((L + 10) * U) ^ 3 :=
        mul_le_mul h4le (hpq3.trans hLU3) (by positivity) (by linarith)
      exact hlt.trans (hbig_sqN.trans hsq_le_N)
    exact_mod_cast h1
  have hfreq_le : (2 * Real.pi / L) * (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3 ≤
      Real.sqrt (N_idx : ℝ) := by
    refine le_trans ?_ hbig_sqN
    have h1 : (2 * Real.pi / L) * (symRateParam L p q n + (p : ℝ) + (q : ℝ) + 4) ^ 3 ≤
        (2 * Real.pi / L) * ((L + 10) * U) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcpq_le 3) (by positivity)
    have h2 : (2 * Real.pi / L) * ((L + 10) * U) ^ 3 ≤
        (4 + 2 * Real.pi / L) * ((L + 10) * U) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  exact ⟨hN1, hN_ub, hN_le_expT, hN_T20, hN_dtn_dec, hinv_sqN, hΔ_le, hpq_le, hfreq_le, hpoly_U⟩

/-- **Stage 2A — Triple-Log `H⁻¹` Stability for `Q̃`:**
Subtracts the Stage-1 `L²` convection residual via Cauchy-Schwarz and feeds the resulting reaction
bound into `DisjointFaceSemilinearStability3D.disjointFace_laplace_moment_bound` +
`df_polyLog_Hminus1_of_expDecay_moments` (`X = U = log log log(1/δ)`, `γ = 1/60`). -/
private lemma df_stage2_Qtilde_stability
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
        ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) * ⟪A k x - B_vec k x, gradR3 u₀ x⟫_ℝ
    let U : ℝ := Real.log (Real.log (Real.log (1 / δ)))
    ∀ {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ), VanishesBoxBdryR L ψ →
      |∫ x in boxSetND b3 L, Qtilde x * ψ x| ≤
        dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL ψ hψ‖ := by
  intro u₀ Qtilde U
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ⟨hlog27, hT3, hU1⟩ := df_log_log_log_gt_one hδ hδ27
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_pos : 0 < T := by linarith
  have hU_pos : 0 < U := by linarith
  have hδ1 : δ ≤ 1 := hδ27.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hExpT_eq : Real.exp T = Real.log (1 / δ) := Real.exp_log (by linarith)
  have hExpU_eq : Real.exp U = T := Real.exp_log hT_pos
  have ⟨_, hL2_V⟩ := df_stage1_doubleLog_convection_stability hL hMA hMdA hMq hMdq hδ hδ27 N hk
    hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
  have ⟨hV_cd, hQ_cd, _, _, _, hQ_b, hQ_db⟩ :=
    df_Vtilde_Qtilde_C1_bounds hL hMA hMdA hMq hMdq hk1
      (hA_cd k hk) (hA_b k hk) (hdA_b k hk) (hB_cd k hk) (hB_b k hk) (hdB_b k hk)
      (hq_cd k hk) (hq_b k hk) (hdq_b k hk) (hp_cd k hk) (hp_b k hk) (hdp_b k hk)
  set Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
  have hMQ_nn : 0 ≤ dfMQ L M_A M_q k := by
    unfold dfMQ; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
  have hMdQ_nn : 0 ≤ dfMdQ L M_A M_dA M_q M_dq k := by
    unfold dfMdQ; have : 1 ≤ dfBgU0 L := le_max_left _ _
    have : 1 ≤ dfBgU1 L := le_max_left _ _; have : 1 ≤ dfBgU2 L := le_max_left _ _; positivity
  have hL2C_nn : 0 ≤ dfConvL2Const L M_A M_dA M_q N k := by
    unfold dfConvL2Const
    have h1 : 0 ≤ dfMV L M_A k := by
      unfold dfMV; have : 1 ≤ dfBgU0 L := le_max_left _ _; positivity
    have h2 : 0 ≤ dfMdV L M_A M_dA k := by
      unfold dfMdV; have : 1 ≤ dfBgU0 L := le_max_left _ _
      have : 1 ≤ dfBgU1 L := le_max_left _ _; positivity
    have h3 := (dfConvDoubleLogConst_pos hL hMA hMdA hMq N k).le
    positivity
  have hCmom2_nn : 0 ≤ dfStage2RawMom L M_A M_dA M_q M_dq N k := by
    unfold dfStage2RawMom dfCdtn
    have hcl : 0 ≤ convLinConst L M_A M_q N k := convLinConst_nonneg hMA hMq N k
    have hcb1 : 0 ≤ dfCB1 L :=
      le_trans zero_le_one ((one_le_dfBgHarmBound L).trans (le_max_left _ _))
    positivity
  have hU0_ge : max 32 ((4 / (1 / 60 : ℝ)) *
      Real.log ((3 * Real.exp L + 1) / (Real.exp L - 1))) ≤ dfU0 L k := by
    have h240 : (4 / (1 / 60 : ℝ)) = 240 := by norm_num
    rw [h240]; exact le_max_left _ _
  intro ψ hψ hψ_bdry
  have hbase := df_polyLog_Hminus1_of_expDecay_moments hL hMQ_nn hCmom2_nn
    (by norm_num : (0 : ℝ) < 1 / 60) hU1 hU0_ge hQ_cd.continuous hQ_b ?_ hψ hψ_bdry
  · refine hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hU_pos.le _)) (norm_nonneg _))
    unfold dfQtildeTripleLogConst dfPolyLogConst dfRho; linarith
  · intro hU_ge _ρ _M _K p q n hp hq hn
    have hn' : n ≤ Nat.floor ((1 / 120 : ℝ) * U / Real.log (dfRho L)) := by
      dsimp only [_K, _ρ] at hn
      unfold dfRho; rw [show (1 / 60 : ℝ) / 2 = 1 / 120 by norm_num] at hn; exact hn
    have ⟨hN1, _, hN_le_expT, hN_T20, hN_dtn_dec, hinv_sqN, hΔ_le, hpq_le, hfreq_le, hpoly_U⟩ :=
      df_stage2_Nidx_bounds hL k p q n hU_ge hp hq hn'
    rw [hExpU_eq] at hN1 hN_le_expT hN_T20 hN_dtn_dec hinv_sqN hΔ_le hpq_le hfreq_le
    set N_idx : ℕ := Nat.floor (T ^ (1 / 30 : ℝ))
    set c := symRateParam L p q n
    set Kc := symK c N_idx
    set d_p := N_idx + Kc + p + 2
    set d_q := N_idx + Kc + q + 2
    have hKc_le : Kc ≤ N_idx := Nat.sub_le _ _
    have hd_p_le : d_p ≤ 5 * N_idx := by dsimp only [d_p]; omega
    have hd_q_le : d_q ≤ 5 * N_idx := by dsimp only [d_q]; omega
    have hIN := df_oppositeFace_probe_dtn_bound hL hMA hMq hδ hδ1 N hk
      (fun j hj => (hA_cd j hj).continuous) hA_b
      (fun j hj => (hB_cd j hj).continuous) hB_b
      (fun j hj => (hq_cd j hj).continuous) hq_b
      (fun j hj => (hp_cd j hj).continuous) hp_b
      heqA heqq hDtN
      (a₁ := N_idx) (a₂ := Kc) (b₁ := Kc) (b₂ := N_idx) (d₁ := d_p) (d₂ := d_q)
      hN1 (by omega) (by omega) (by omega) (by omega) hd_p_le hd_q_le
      (by rw [← hExpT_eq]; exact hN_le_expT)
    have hrate_sym : 2 * faceHarmFreq L N_idx Kc - faceHarmFreq L d_p d_q ≤ (n : ℝ) + 2 := by
      have hc_nn : 0 ≤ c := symRateParam_nonneg L p q n
      have hr_eq : symLaplaceRatePlus L c p q = 1 + (n : ℝ) :=
        symLaplaceRatePlus_symRateParam hL p q n
      have hr_nn : 0 ≤ symLaplaceRatePlus L c p q := by rw [hr_eq]; positivity
      have herr := abs_sym_plus_freq_diff_sub_rate_le hL hc_nn p q N_idx hN1 hΔ_le hpq_le hr_nn
      rw [hr_eq] at herr
      have hsqN_pos : 0 < Real.sqrt (N_idx : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hle1 : |2 * faceHarmFreq L N_idx Kc - faceHarmFreq L d_p d_q - (1 + (n : ℝ))| ≤ 1 :=
        herr.trans ((div_le_one hsqN_pos).mpr hfreq_le)
      linarith [(abs_le.mp hle1).2]
    have hres := df_stage2_conv_residual_bound hL (by positivity)
      (fun j => (hV_cd j).continuous) hL2_V hN1 hKc_le hrate_sym
    -- Split total pairing = convection residual + pure reaction pairing:
    have hQ_pair_le : |8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
          Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x *
            botFaceHarm L d_p d_q x| ≤
        (dfCdtn L M_A M_q N k +
          (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) *
          Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by
      have hV_vec_c : Continuous Vtilde := by
        have hrew : Vtilde = fun x => WithLp.toLp 2 (fun j : Fin 3 => Vtilde x j) := by
          ext x j; rfl
        rw [hrew]; exact (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j => (hV_cd j).continuous)
      have hgc : ∀ (m₁ m₂ : ℕ), Continuous (gradR3 (topFaceHarm L m₁ m₂)) := fun m₁ m₂ => by
        unfold gradR3 gradVec
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (((contDiff_topFaceHarm L m₁ m₂).of_le (by norm_num)).continuous_fderiv one_ne_zero)
      have hc_conv : Continuous (fun x : R3 =>
          ⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
            topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ *
            botFaceHarm L d_p d_q x) :=
        (hV_vec_c.inner
          (((contDiff_topFaceHarm L Kc N_idx).continuous.smul (hgc N_idx Kc)).add
            ((contDiff_topFaceHarm L N_idx Kc).continuous.smul (hgc Kc N_idx)))).mul
          (contDiff_botFaceHarm L d_p d_q).continuous
      have hc_react : Continuous (fun x : R3 =>
          Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x *
            botFaceHarm L d_p d_q x) :=
        ((hQ_cd.continuous.mul (contDiff_topFaceHarm L N_idx Kc).continuous).mul
          (contDiff_topFaceHarm L Kc N_idx).continuous).mul
          (contDiff_botFaceHarm L d_p d_q).continuous
      have hadd := integral_add (integrableOn_boxSetND_of_continuousR b3 L hc_conv)
        (integrableOn_boxSetND_of_continuousR b3 L hc_react)
      have hcongr : ∫ x in boxSetND b3 L,
          (⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
              topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ +
            Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x) *
            botFaceHarm L d_p d_q x =
          (∫ x in boxSetND b3 L,
            ⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
              topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ *
              botFaceHarm L d_p d_q x) +
          ∫ x in boxSetND b3 L,
            Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x *
              botFaceHarm L d_p d_q x := by
        rw [← hadd]
        exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
      have htri : |8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
            Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x *
              botFaceHarm L d_p d_q x| ≤
          |8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
            (⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
                topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ +
              Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x) *
              botFaceHarm L d_p d_q x| +
          |8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
            ⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
                topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ *
              botFaceHarm L d_p d_q x| := by
        rw [hcongr, mul_add]
        have hsub := abs_sub
          ((8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
              ⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
                  topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ *
                botFaceHarm L d_p d_q x) +
            8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
              Qtilde x * topFaceHarm L N_idx Kc x * topFaceHarm L Kc N_idx x *
                botFaceHarm L d_p d_q x)
          (8 * Real.exp (-faceHarmFreq L d_p d_q * L) * ∫ x in boxSetND b3 L,
            ⟪Vtilde x, topFaceHarm L Kc N_idx x • gradR3 (topFaceHarm L N_idx Kc) x +
                topFaceHarm L N_idx Kc x • gradR3 (topFaceHarm L Kc N_idx) x⟫_ℝ *
              botFaceHarm L d_p d_q x)
        simpa only [add_sub_cancel_left] using hsub
      have hIN' : dfCdtn L M_A M_q N k * (N_idx : ℝ) *
            Real.exp (-Real.log (1 / δ) / (2 * ((k : ℝ) + 2))) ≤
          dfCdtn L M_A M_q N k * Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by
        have hcd_nn : 0 ≤ dfCdtn L M_A M_q N k := dfCdtn_nonneg hL hMA hMq N k
        rw [← hExpT_eq, mul_assoc]
        have h1e : 1 ≤ Real.exp (((n : ℝ) + 2) * L) := Real.one_le_exp (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hN_dtn_dec hcd_nn
        calc dfCdtn L M_A M_q N k *
              ((N_idx : ℝ) * Real.exp (-Real.exp T / (2 * ((k : ℝ) + 2))))
            ≤ dfCdtn L M_A M_q N k * Real.exp (-(1 / 60 : ℝ) * U) := h1
          _ ≤ dfCdtn L M_A M_q N k * Real.exp (-(1 / 60 : ℝ) * U) *
                Real.exp (((n : ℝ) + 2) * L) :=
              le_mul_of_one_le_right (by positivity) h1e
      have hres' : (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * (N_idx : ℝ) *
            Real.exp (((n : ℝ) + 2) * L) *
            (dfConvL2Const L M_A M_dA M_q N k * T ^ (-(1 / 20 : ℝ))) ≤
          (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k *
            Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by
        have hrew : (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * (N_idx : ℝ) *
              Real.exp (((n : ℝ) + 2) * L) *
              (dfConvL2Const L M_A M_dA M_q N k * T ^ (-(1 / 20 : ℝ))) =
            ((5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k *
              Real.exp (((n : ℝ) + 2) * L)) * ((N_idx : ℝ) * T ^ (-(1 / 20 : ℝ))) := by ring
        rw [hrew]
        calc _ ≤ ((5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) *
              dfConvL2Const L M_A M_dA M_q N k * Real.exp (((n : ℝ) + 2) * L)) *
              Real.exp (-(1 / 60 : ℝ) * U) :=
              mul_le_mul_of_nonneg_left hN_T20 (by positivity)
          _ = _ := by ring
      have hdist : (dfCdtn L M_A M_q N k +
            (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) *
            Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) =
          dfCdtn L M_A M_q N k * Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) +
          (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k *
            Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by ring
      linarith [htri, hIN, hres, hIN', hres', hdist]
    have hmom := disjointFace_laplace_moment_bound hL hMQ_nn hMdQ_nn hQ_cd hQ_b
      (hQ_db 1) (hQ_db 2) p q n N_idx hN1 hΔ_le hpq_le hfreq_le hQ_pair_le
    refine hmom.trans ?_
    have h1U4 : (1 : ℝ) ≤ U ^ 4 := one_le_pow₀ hU1.le
    have hU34 : U ^ 3 ≤ U ^ 4 := by
      simpa [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hU1.le (pow_nonneg hU_pos.le 3)
    have hP3 : (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 ≤ (L + 10) ^ 3 * U ^ 4 := by
      calc (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3
          ≤ ((L + 10) * U) ^ 3 := pow_le_pow_left₀ (by positivity) hpoly_U 3
        _ = (L + 10) ^ 3 * U ^ 3 := mul_pow _ _ 3
        _ ≤ (L + 10) ^ 3 * U ^ 4 := mul_le_mul_of_nonneg_left hU34 (by positivity)
    have hterm1 : 4 * L ^ 2 * ((dfCdtn L M_A M_q N k +
          (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) *
          Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L)) ≤
        4 * L ^ 2 * (dfCdtn L M_A M_q N k +
          (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) *
          U ^ 4 * Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by
      have hcd_nn : 0 ≤ dfCdtn L M_A M_q N k := dfCdtn_nonneg hL hMA hMq N k
      have h1 := le_mul_of_one_le_right
        (by positivity : 0 ≤ 4 * L ^ 2 * (dfCdtn L M_A M_q N k +
          (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k)) h1U4
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(1 / 60 : ℝ) * U)).le)
        (Real.exp_pos (((n : ℝ) + 2) * L)).le
      have hrew : 4 * L ^ 2 * ((dfCdtn L M_A M_q N k +
            (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) *
            Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L)) =
          4 * L ^ 2 * (dfCdtn L M_A M_q N k +
            (5760 * Real.pi / L ^ 4) * Real.sqrt (L ^ 3) * dfConvL2Const L M_A M_dA M_q N k) *
            Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by ring
      linarith [h2, hrew]
    have hterm2 : (64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k *
            (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
          (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k +
          (30 * L ^ 2 / Real.pi) * (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k)) *
          Real.exp (((n : ℝ) + 2) * L) / Real.sqrt (N_idx : ℝ) ≤
        2 * (64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k * (L + 10) ^ 3 +
          (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k +
          (30 * L ^ 2 / Real.pi) * (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k)) *
          U ^ 4 * Real.exp (-(1 / 60 : ℝ) * U) * Real.exp (((n : ℝ) + 2) * L) := by
      have hnum : 64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k *
            (2 * (p : ℝ) + 2 * (q : ℝ) + (n : ℝ) + L + 6) ^ 3 +
          (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k +
          (30 * L ^ 2 / Real.pi) * (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k) ≤
          (64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k * (L + 10) ^ 3 +
            (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k +
            (30 * L ^ 2 / Real.pi) *
              (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k)) * U ^ 4 := by
        have ha := mul_le_mul_of_nonneg_left hP3
          (by positivity : 0 ≤ 64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k)
        have hb := le_mul_of_one_le_right
          (by positivity : 0 ≤ (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k) h1U4
        have hc := le_mul_of_one_le_right
          (by positivity : 0 ≤ (30 * L ^ 2 / Real.pi) *
            (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k)) h1U4
        linarith
      rw [div_eq_mul_one_div]
      calc _ ≤ ((64 * Real.pi * L ^ 2 * dfMQ L M_A M_q k * (L + 10) ^ 3 +
            (112 * L ^ 2 / Real.pi) * dfMQ L M_A M_q k +
            (30 * L ^ 2 / Real.pi) *
              (2 * dfMQ L M_A M_q k + L * dfMdQ L M_A M_dA M_q M_dq k)) * U ^ 4 *
            Real.exp (((n : ℝ) + 2) * L)) * (2 * Real.exp (-(1 / 60 : ℝ) * U)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le)
            hinv_sqN (by positivity) (by positivity)
        _ = _ := by ring
    unfold dfStage2RawMom; linarith

/-- **Stage 2 Main Theorem — Triple-Log `H⁻¹` Stability for `Q̃` AND `u₀^k (q_{k+1} - p_{k+1})`:**
Subtracts the Stage-1 `L²` convection residual via Cauchy-Schwarz, feeds the resulting reaction
bound verbatim into `DisjointFaceSemilinearStability3D.disjointFace_laplace_moment_bound` +
`df_polyLog_Hminus1_of_expDecay_moments` (`X = U = log log log(1/δ)`, `γ = 1/60`), and then
isolates `u₀^k (q_{k+1} - p_{k+1})` uniformly for ALL `k ∈ Finset.Icc 1 N`! -/
private lemma df_stage2_tripleLog_reaction_stability
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
        ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) * ⟪A k x - B_vec k x, gradR3 u₀ x⟫_ℝ
    let U : ℝ := Real.log (Real.log (Real.log (1 / δ)))
    ∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, Qtilde x * φ x| ≤
        dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL φ hφ‖ ∧
      |∫ x in boxSetND b3 L, u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x| ≤
        dfReactTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL φ hφ‖ := by
  intro u₀ Qtilde U φ hφ hφ_bdry
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have ⟨_, hT3, hU1⟩ := df_log_log_log_gt_one hδ hδ27
  set T : ℝ := Real.log (Real.log (1 / δ))
  have hT_pos : 0 < T := by linarith
  have hU_pos : 0 < U := by linarith
  have hExpU_eq : Real.exp U = T := Real.exp_log hT_pos
  have ⟨hH1_V, _⟩ := df_stage1_doubleLog_convection_stability hL hMA hMdA hMq hMdq hδ hδ27 N hk
    hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
  have ⟨hV_cd, hQ_cd, _, _, _, _, _⟩ :=
    df_Vtilde_Qtilde_C1_bounds hL hMA hMdA hMq hMdq hk1
      (hA_cd k hk) (hA_b k hk) (hdA_b k hk) (hB_cd k hk) (hB_b k hk) (hdB_b k hk)
      (hq_cd k hk) (hq_b k hk) (hdq_b k hk) (hp_cd k hk) (hp_b k hk) (hdp_b k hk)
  set Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
  have hQ_stab : ∀ {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ), VanishesBoxBdryR L ψ →
      |∫ x in boxSetND b3 L, Qtilde x * ψ x| ≤
        dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL ψ hψ‖ := fun hψ hψ_b =>
    df_stage2_Qtilde_stability hL hMA hMdA hMq hMdq hδ hδ27 N hk
      hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN hψ hψ_b
  -- Step 2: Isolate `u₀^k (q_{k+1} - p_{k+1})` from `Q̃ * u₀ - (k - 1) ⟪Ṽ, ∇u₀⟫`:
  refine ⟨hQ_stab hφ hφ_bdry, ?_⟩
  have ⟨hu₀_b, hgu₀_b, hgu₀_cd, hgu₀_cb, hggu₀_b⟩ := df_topFaceHarm_zero_zero_C2_bounds hL
  have hu₀_cd : ContDiff ℝ 1 u₀ := (contDiff_topFaceHarm L 0 0).of_le (by norm_num)
  have hU0_nn : 0 ≤ dfBgU0 L := le_trans zero_le_one (le_max_left _ _)
  have hU1_nn : 0 ≤ dfBgU1 L := le_trans zero_le_one (le_max_left _ _)
  have hU2_nn : 0 ≤ dfBgU2 L := le_trans zero_le_one (le_max_left _ _)
  have hT_le_U : T ^ (-(1 / 5 : ℝ)) ≤ U ^ (-(1 / 5 : ℝ)) := by
    have hUT : U ≤ T := by rw [← hExpU_eq]; linarith [Real.add_one_le_exp U]
    rw [Real.rpow_neg hT_pos.le, Real.rpow_neg hU_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hU_pos _)
      (Real.rpow_le_rpow hU_pos.le hUT (by norm_num))
  have hident : ∀ x : R3,
      ((k : ℝ) + 1) * (u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x) =
        Qtilde x * (u₀ x * φ x) -
        ((k - 1 : ℕ) : ℝ) * (Vtilde x 0 * (gradR3 u₀ x 0 * φ x) +
          Vtilde x 1 * (gradR3 u₀ x 1 * φ x) + Vtilde x 2 * (gradR3 u₀ x 2 * φ x)) := fun x => by
    dsimp only [Qtilde, Vtilde]
    have hinner : ⟪A k x - B_vec k x, gradR3 u₀ x⟫_ℝ =
        (A k x - B_vec k x) 0 * gradR3 u₀ x 0 + (A k x - B_vec k x) 1 * gradR3 u₀ x 1 +
          (A k x - B_vec k x) 2 * gradR3 u₀ x 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [mul_comm]
    rw [hinner]
    have hpow1 : u₀ x ^ (k - 1) * u₀ x = u₀ x ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    by_cases hk1eq : k = 1
    · subst hk1eq; simp; ring
    · have hpow2 : u₀ x ^ (k - 2) * u₀ x = u₀ x ^ (k - 1) := by
        conv_rhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      simp only [PiLp.smul_apply, smul_eq_mul]
      calc ((k : ℝ) + 1) * (u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x)
          = ((k : ℝ) + 1) * (u₀ x ^ (k - 1) * u₀ x) * (q (k + 1) x - p (k + 1) x) * φ x := by
            rw [hpow1]; ring
        _ = ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) * (u₀ x * φ x) +
            ((k - 1 : ℕ) : ℝ) * (u₀ x ^ (k - 2) * u₀ x - u₀ x ^ (k - 1)) *
              ((A k x - B_vec k x) 0 * gradR3 u₀ x 0 + (A k x - B_vec k x) 1 * gradR3 u₀ x 1 +
                (A k x - B_vec k x) 2 * gradR3 u₀ x 2) * φ x := by
            rw [hpow2, sub_self, mul_zero, zero_mul, zero_mul, add_zero]; ring
        _ = _ := by ring
  have hint_eq : ((k : ℝ) + 1) * ∫ x in boxSetND b3 L,
        u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x =
      (∫ x in boxSetND b3 L, Qtilde x * (u₀ x * φ x)) -
      ((k - 1 : ℕ) : ℝ) * ((∫ x in boxSetND b3 L, Vtilde x 0 * (gradR3 u₀ x 0 * φ x)) +
        (∫ x in boxSetND b3 L, Vtilde x 1 * (gradR3 u₀ x 1 * φ x)) +
        (∫ x in boxSetND b3 L, Vtilde x 2 * (gradR3 u₀ x 2 * φ x))) := by
    have hq_c : Continuous (fun x => Qtilde x * (u₀ x * φ x)) :=
      hQ_cd.continuous.mul (hu₀_cd.continuous.mul hφ.continuous)
    have hv_c : ∀ j : Fin 3, Continuous (fun x => Vtilde x j * (gradR3 u₀ x j * φ x)) := fun j =>
      (hV_cd j).continuous.mul ((hgu₀_cd j).continuous.mul hφ.continuous)
    have hv01_c : Continuous (fun x =>
        Vtilde x 0 * (gradR3 u₀ x 0 * φ x) + Vtilde x 1 * (gradR3 u₀ x 1 * φ x)) :=
      (hv_c 0).add (hv_c 1)
    have hv012_c : Continuous (fun x =>
        Vtilde x 0 * (gradR3 u₀ x 0 * φ x) + Vtilde x 1 * (gradR3 u₀ x 1 * φ x) +
          Vtilde x 2 * (gradR3 u₀ x 2 * φ x)) :=
      hv01_c.add (hv_c 2)
    have hvk_c : Continuous (fun x =>
        ((k - 1 : ℕ) : ℝ) * (Vtilde x 0 * (gradR3 u₀ x 0 * φ x) +
          Vtilde x 1 * (gradR3 u₀ x 1 * φ x) + Vtilde x 2 * (gradR3 u₀ x 2 * φ x))) :=
      continuous_const.mul hv012_c
    rw [← integral_const_mul,
      ← integral_add (integrableOn_boxSetND_of_continuousR b3 L (hv_c 0))
        (integrableOn_boxSetND_of_continuousR b3 L (hv_c 1)),
      ← integral_add (integrableOn_boxSetND_of_continuousR b3 L hv01_c)
        (integrableOn_boxSetND_of_continuousR b3 L (hv_c 2)),
      ← integral_const_mul,
      ← integral_sub (integrableOn_boxSetND_of_continuousR b3 L hq_c)
        (integrableOn_boxSetND_of_continuousR b3 L hvk_c)]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hident x
  have hφu_bdry : VanishesBoxBdryR L (fun x => u₀ x * φ x) := fun i y hy => by
    have ⟨h1, h2⟩ := hφ_bdry i y hy
    exact ⟨by simp [h1], by simp [h2]⟩
  have hφg_bdry : ∀ j : Fin 3, VanishesBoxBdryR L (fun x => gradR3 u₀ x j * φ x) :=
    fun j i y hy => by
      have ⟨h1, h2⟩ := hφ_bdry i y hy
      exact ⟨by simp [h1], by simp [h2]⟩
  have hbd_Q := hQ_stab (hu₀_cd.mul hφ) hφu_bdry
  have hnorm_u : ‖embH1 L hL (fun x => u₀ x * φ x) (hu₀_cd.mul hφ)‖ ≤
      2 * (dfBgU0 L + dfBgU1 L) * ‖embH1 L hL φ hφ‖ :=
    df_norm_embH1_mul_le hL hU0_nn hU1_nn hu₀_cd hφ hu₀_b hgu₀_b
  have hbd_V : ∀ j : Fin 3, |∫ x in boxSetND b3 L, Vtilde x j * (gradR3 u₀ x j * φ x)| ≤
      2 * (dfBgU1 L + dfBgU2 L) * dfConvDoubleLogConst L M_A M_dA M_q N k *
        U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := fun j => by
    have h1 := hH1_V j ((hgu₀_cd j).mul hφ) (hφg_bdry j)
    have h2 := df_norm_embH1_mul_le hL hU1_nn hU2_nn (hgu₀_cd j) hφ (hgu₀_cb j) (hggu₀_b j)
    have hC_nn := (dfConvDoubleLogConst_pos hL hMA hMdA hMq N k).le
    calc |∫ x in boxSetND b3 L, Vtilde x j * (gradR3 u₀ x j * φ x)|
        ≤ dfConvDoubleLogConst L M_A M_dA M_q N k * T ^ (-(1 / 5 : ℝ)) *
            ‖embH1 L hL (fun x => gradR3 u₀ x j * φ x) ((hgu₀_cd j).mul hφ)‖ := h1
      _ ≤ dfConvDoubleLogConst L M_A M_dA M_q N k * U ^ (-(1 / 5 : ℝ)) *
            (2 * (dfBgU1 L + dfBgU2 L) * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT_le_U hC_nn) h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul_le : ((k : ℝ) + 1) * |∫ x in boxSetND b3 L,
        u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x| ≤
      ((k : ℝ) + 1) * (dfReactTripleLogConst L M_A M_dA M_q M_dq N k *
        U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖) := by
    rw [show ((k : ℝ) + 1) * |∫ x in boxSetND b3 L,
          u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x| =
        |((k : ℝ) + 1) * ∫ x in boxSetND b3 L,
          u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x| by
        rw [abs_mul, abs_of_pos hk1_pos], hint_eq]
    have htri := abs_sub (∫ x in boxSetND b3 L, Qtilde x * (u₀ x * φ x))
      (((k - 1 : ℕ) : ℝ) * ((∫ x in boxSetND b3 L, Vtilde x 0 * (gradR3 u₀ x 0 * φ x)) +
        (∫ x in boxSetND b3 L, Vtilde x 1 * (gradR3 u₀ x 1 * φ x)) +
        (∫ x in boxSetND b3 L, Vtilde x 2 * (gradR3 u₀ x 2 * φ x))))
    have hQt_le : |∫ x in boxSetND b3 L, Qtilde x * (u₀ x * φ x)| ≤
        ((k : ℝ) + 1) * (2 * (dfBgU0 L + dfBgU1 L) *
          dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL φ hφ‖) := by
      have hCQ_nn := (dfQtildeTripleLogConst_pos hL hMA hMdA hMq hMdq N k).le
      have h1 : |∫ x in boxSetND b3 L, Qtilde x * (u₀ x * φ x)| ≤
          2 * (dfBgU0 L + dfBgU1 L) * dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k *
            U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ :=
        hbd_Q.trans ((mul_le_mul_of_nonneg_left hnorm_u (by positivity)).trans_eq (by ring))
      exact h1.trans (le_mul_of_one_le_left (by positivity)
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
    have hVt_le : |((k - 1 : ℕ) : ℝ) * ((∫ x in boxSetND b3 L, Vtilde x 0 * (gradR3 u₀ x 0 * φ x)) +
          (∫ x in boxSetND b3 L, Vtilde x 1 * (gradR3 u₀ x 1 * φ x)) +
          (∫ x in boxSetND b3 L, Vtilde x 2 * (gradR3 u₀ x 2 * φ x)))| ≤
        ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) * (dfBgU1 L + dfBgU2 L) *
          dfConvDoubleLogConst L M_A M_dA M_q N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL φ hφ‖) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsum_abs : |(∫ x in boxSetND b3 L, Vtilde x 0 * (gradR3 u₀ x 0 * φ x)) +
            (∫ x in boxSetND b3 L, Vtilde x 1 * (gradR3 u₀ x 1 * φ x)) +
            (∫ x in boxSetND b3 L, Vtilde x 2 * (gradR3 u₀ x 2 * φ x))| ≤
          6 * (dfBgU1 L + dfBgU2 L) * dfConvDoubleLogConst L M_A M_dA M_q N k *
            U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖ := by
        have ht1 := abs_add_le
          ((∫ x in boxSetND b3 L, Vtilde x 0 * (gradR3 u₀ x 0 * φ x)) +
            (∫ x in boxSetND b3 L, Vtilde x 1 * (gradR3 u₀ x 1 * φ x)))
          (∫ x in boxSetND b3 L, Vtilde x 2 * (gradR3 u₀ x 2 * φ x))
        have ht2 := abs_add_le
          (∫ x in boxSetND b3 L, Vtilde x 0 * (gradR3 u₀ x 0 * φ x))
          (∫ x in boxSetND b3 L, Vtilde x 1 * (gradR3 u₀ x 1 * φ x))
        linarith [hbd_V 0, hbd_V 1, hbd_V 2]
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have h1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
          have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          linarith
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact h1.trans (by simpa [sq] using mul_le_mul_of_nonneg_left hk1 (by linarith))
      have hCV_nn := (dfConvDoubleLogConst_pos hL hMA hMdA hMq N k).le
      calc ((k - 1 : ℕ) : ℝ) * _
          ≤ ((k : ℝ) + 1) ^ 2 * (6 * (dfBgU1 L + dfBgU2 L) *
              dfConvDoubleLogConst L M_A M_dA M_q N k * U ^ (-(1 / 5 : ℝ)) *
              ‖embH1 L hL φ hφ‖) :=
            mul_le_mul hk_le hsum_abs (abs_nonneg _) (by positivity)
        _ = _ := by ring
    unfold dfReactTripleLogConst
    linarith [show ((k : ℝ) + 1) * ((2 * (dfBgU0 L + dfBgU1 L) *
          dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k +
        6 * ((k : ℝ) + 1) * (dfBgU1 L + dfBgU2 L) *
          dfConvDoubleLogConst L M_A M_dA M_q N k) * U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖) =
      ((k : ℝ) + 1) * (2 * (dfBgU0 L + dfBgU1 L) *
          dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖) +
      ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) * (dfBgU1 L + dfBgU2 L) *
          dfConvDoubleLogConst L M_A M_dA M_q N k * U ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖) by ring]
  exact le_of_mul_le_mul_left hmul_le hk1_pos

/-! ### Section 6: Headline Theorems 1 & 2 (Disjoint-Face Stability & Full-Box Uniqueness) -/

/-- Completeness of the 3D Dirichlet sine basis on `closedBox3 L` via Parseval (`dirSine3D_bessel`)
and radial contraction `(m / (m + 1)) • y`. -/
private lemma df_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero {L : ℝ} (hL : 0 < L)
    {W : R3 → ℝ} (hW : Continuous W) (h0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L W n = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  have hint0 : ∫ x in boxSetND b3 L, W x ^ 2 = 0 := by
    have h := (dirSine3D_bessel hL hW).tsum_eq
    have hzero : (∑' n : Fin 3 → ℕ, dirSineCoeff L W n ^ 2) = 0 := by simp [h0]
    linarith
  let U : Set R3 := {x : R3 | ∀ j : Fin 3, |x j| < L / 2}
  have hU_open : IsOpen U := by
    have hrew : U = ⋂ j : Fin 3, {x : R3 | |x j| < L / 2} := by ext x; simp [U]
    rw [hrew]
    refine isOpen_iInter_of_finite fun j =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs) continuous_const
  have hU_sub : U ⊆ boxSetND b3 L := fun x hx j => by
    rw [sl_inner_b3 j]
    have hlt := abs_lt.mp (hx j)
    exact ⟨by linarith [hlt.1], hlt.2.le⟩
  have hU_zero : ∀ x ∈ U, W x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < W x ^ 2 := sq_pos_of_ne_zero hne
    let V : Set R3 := U ∩ {y : R3 | W x ^ 2 / 2 < W y ^ 2}
    have hV_open : IsOpen V :=
      hU_open.inter (isOpen_lt continuous_const (hW.pow 2))
    have hV_nonempty : V.Nonempty := ⟨x, hx, by change W x ^ 2 / 2 < W x ^ 2; linarith⟩
    have hV_sub : V ⊆ boxSetND b3 L := Set.inter_subset_left.trans hU_sub
    have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_nonempty
    have hV_lt_top : volume V < ⊤ :=
      lt_of_le_of_lt (measure_mono (hV_sub.trans (boxSetND_subset_closedBox3 L)))
        (isCompact_closedBox3 L).measure_lt_top
    have hV_real_pos : 0 < (volume V).toReal := ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
    have hint_ge : (W x ^ 2 / 2) * (volume V).toReal ≤ ∫ y in boxSetND b3 L, W y ^ 2 := by
      have h1 : ∫ _y in V, (W x ^ 2 / 2) ≤ ∫ y in V, W y ^ 2 :=
        setIntegral_mono_on
          ((integrableOn_boxSetND_of_continuousR b3 L
            (continuous_const (y := W x ^ 2 / 2))).mono_set hV_sub)
          ((integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2)).mono_set hV_sub)
          hV_open.measurableSet (fun y hy => hy.2.le)
      have h2 : ∫ y in V, W y ^ 2 ≤ ∫ y in boxSetND b3 L, W y ^ 2 :=
        setIntegral_mono_set
          (integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2))
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hV_sub)
      have h3 : ∫ _y in V, (W x ^ 2 / 2) = (W x ^ 2 / 2) * (volume V).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      linarith
    have hprod_pos : 0 < (W x ^ 2 / 2) * (volume V).toReal := by positivity
    linarith
  intro x hx
  obtain ⟨c, hc, rfl⟩ := hx
  set y := boxCoordEquiv b3 c
  have hy_coord : ∀ j : Fin 3, |y j| ≤ L / 2 := fun j => by
    have hcoord : y j = c j := by
      dsimp only [y]
      have h1 : (boxCoordEquiv b3 c) j = ⟪b3 j, boxCoordEquiv b3 c⟫_ℝ := (sl_inner_b3 j _).symm
      rw [h1, boxCoordEquiv_inner]
    rw [hcoord]
    have hmem := hc j (Set.mem_univ j)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  let seq : ℕ → R3 := fun m => ((m : ℝ) / ((m : ℝ) + 1)) • y
  have hseq_mem : ∀ m : ℕ, seq m ∈ U := fun m j => by
    dsimp only [seq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc ((m : ℝ) / ((m : ℝ) + 1)) * |y j|
        ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (L / 2) :=
          mul_le_mul_of_nonneg_left (hy_coord j) (by positivity)
      _ < 1 * (L / 2) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = L / 2 := one_mul _
  have hseq_lim : Tendsto seq atTop (nhds y) := by
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (nhds (1 : ℝ)) := by
      have hrew : (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) =
          fun m : ℕ => 1 - 1 / ((m : ℝ) + 1) := funext fun m => by
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew]
      simpa [one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using hratio.smul (tendsto_const_nhds (x := y))
  have hW_lim : Tendsto (fun m => W (seq m)) atTop (nhds (W y)) :=
    (hW.tendsto y).comp hseq_lim
  have hW_zero : (fun m => W (seq m)) = fun _ => (0 : ℝ) :=
    funext fun m => hU_zero _ (hseq_mem m)
  rw [hW_zero] at hW_lim
  exact tendsto_nhds_unique hW_lim tendsto_const_nhds

/-- **HEADLINE THEOREM 1 — Disjoint Opposite-Face (`F_+ × F_-`) Quantitative Stability for 3D
Nonlinear Convection–Reaction Schrödinger Calderón:**
For `C¹` media `(A, q)` and `(B, p)` on `Q_L = (-L/2, L/2)³` with intrinsic `C⁰` and `‖fderiv‖`
bounds (ZERO `C²`, ZERO `div A_k = 0`, ZERO boundary vanishing, ZERO gauge ambiguity, ZERO CGOs,
ZERO Runge!), agreeing at all lower orders `j < k`, if their realizable weak `H¹` DtN maps
`weakConvSchrodDtN` agree within `δ ∈ (0, exp(-27)]` on disjoint opposite single-face data
(`supp g ⊆ F_+`, `supp h ⊆ F_-`, `dist(F_+, F_-) = L > 0`), then:
1. **Double-log `H⁻¹(Q_L)` stability (`O((log log(1/δ))^{-1/5})`)** for ALL 3 components of
   `Ṽ = u₀^{k-1} (A_k - B_k)` (unweighted `A_1 - B_1` at `k = 1`, zero gauge ambiguity!),
2. **Triple-log `H⁻¹(Q_L)` stability (`O((log log log(1/δ))^{-1/5})`)** for `Q̃` (unweighted
   `2(q_2 - p_2)` at `k = 1`), AND
3. **Triple-log `H⁻¹(Q_L)` stability (`O((log log log(1/δ))^{-1/5})`)** for
   `u₀^k (q_{k+1} - p_{k+1})` for all `k ∈ Finset.Icc 1 N`! -/
theorem disjointFace_nonlinear_convection_schrodinger_stability_3D
    {L M_A M_dA M_q M_dq δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (hδ : 0 < δ) (hδ27 : δ ≤ Real.exp (-27)) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      |weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let u₀ : R3 → ℝ := topFaceHarm L 0 0
    let Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
        ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) * ⟪A k x - B_vec k x, gradR3 u₀ x⟫_ℝ
    let T : ℝ := Real.log (Real.log (1 / δ))
    let U : ℝ := Real.log (Real.log (Real.log (1 / δ)))
    (∀ j : Fin 3, ∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, Vtilde x j * φ x| ≤
        dfConvDoubleLogConst L M_A M_dA M_q N k * T ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL φ hφ‖) ∧
    (∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, Qtilde x * φ x| ≤
        dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL φ hφ‖) ∧
    (∀ {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ), VanishesBoxBdryR L φ →
      |∫ x in boxSetND b3 L, u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x| ≤
        dfReactTripleLogConst L M_A M_dA M_q M_dq N k * U ^ (-(1 / 5 : ℝ)) *
          ‖embH1 L hL φ hφ‖) := by
  have h1 := (df_stage1_doubleLog_convection_stability hL hMA hMdA hMq hMdq hδ hδ27 N hk
    hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN).1
  exact ⟨h1,
    fun hφ hφ_b => (df_stage2_tripleLog_reaction_stability hL hMA hMdA hMq hMdq hδ hδ27 N hk
      hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
      hφ hφ_b).1,
    fun hφ hφ_b => (df_stage2_tripleLog_reaction_stability hL hMA hMdA hMq hMdq hδ hδ27 N hk
      hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heqA heqq hDtN
      hφ hφ_b).2⟩

/-- **HEADLINE THEOREM 2 — Simultaneous Full-Box (`closedBox3 L`) Inductive Uniqueness from
Disjoint Opposite-Face (`F_+ × F_-`) Weak `H¹` DtN Data:**
If the realizable weak `H¹` DtN maps of two `C¹` nonlinear convection–reaction Schrödinger media
`(A, q)` and `(B, p)` agree on all disjoint opposite-face pairs (`supp g ⊆ F_+`, `supp h ⊆ F_-`,
`supp g ∩ supp h = ∅`), then ALL convection fields `A_k = B_k` (zero gauge ambiguity!) and ALL
reaction potentials `q_{k+1} = p_{k+1}` coincide identically at EVERY point of `closedBox3 L` for
ALL `k ∈ Finset.Icc 1 N`! -/
theorem disjointFace_nonlinear_convection_schrodinger_uniqueness_3D
    {L M_A M_dA M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) (N : ℕ)
    {A B_vec : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
    (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B_vec j) x‖ ≤ M_dA)
    (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
    (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
      weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hA_cd j hj).continuous) hA_b
          (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvSchrodDtN hL hMA hMq N
          (fun j hj => (hB_cd j hj).continuous) hB_b
          (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L,
      A k x = B_vec k x ∧ q (k + 1) x = p (k + 1) x := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have heqA : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x :=
      fun j hj hjk x hx => (ih j hjk hj x hx).1
    have heqq : ∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x :=
      fun j hj hjk x hx => (ih j hjk hj x hx).2
    have hDtN_δ : ∀ {δ : ℝ}, 0 < δ →
        ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
          (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
          (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
          |weakConvSchrodDtN hL hMA hMq N
              (fun j hj => (hA_cd j hj).continuous) hA_b
              (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakConvSchrodDtN hL hMA hMq N
              (fun j hj => (hB_cd j hj).continuous) hB_b
              (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
            δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun {δ} hδ g hg hv_g hsm h hh hv_h => by
      rw [hDtN g hg hv_g hsm h hh hv_h, sub_self, abs_zero]
      exact mul_nonneg hδ.le (norm_nonneg _)
    -- Helper: `|val| ≤ C * (log log log (1 / δ))^{-1/5}` for all `δ ∈ (0, e^{-27}]` ⇒ `val = 0`.
    have hvan_of_tlog : ∀ {val C : ℝ}, 0 ≤ C →
        (∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-27) →
          |val| ≤ C * (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ))) →
        val = 0 := fun {val C} hC hbd => by
      by_contra hne
      have hpos : 0 < |val| := abs_pos.mpr hne
      set R : ℝ := max 4 ((C / |val|) ^ 5 + 1)
      have hR4 : 4 ≤ R := le_max_left _ _
      have hR_pos : 0 < R := by linarith
      set δ : ℝ := Real.exp (-Real.exp (Real.exp R))
      have hδ_pos : 0 < δ := Real.exp_pos _
      have heR : 27 ≤ Real.exp (Real.exp R) := by
        have h1 : 5 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
        have h2 : 27 ≤ Real.exp (Real.exp R) := by
          have h2a : (5 : ℝ) ≤ Real.exp R := h1
          have h2b : Real.exp (5 : ℝ) ≤ Real.exp (Real.exp R) := Real.exp_le_exp.mpr h2a
          have h2c : (27 : ℝ) ≤ Real.exp (5 : ℝ) := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hpow : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he2 5
            rw [← Real.exp_nat_mul] at hpow
            norm_num at hpow; linarith
          linarith
        exact h2
      have hδ27 : δ ≤ Real.exp (-27) := Real.exp_le_exp.mpr (by linarith)
      have hU_eq : Real.log (Real.log (Real.log (1 / δ))) = R := by
        dsimp only [δ]
        rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_exp, Real.log_exp]
      have hstep := hbd δ hδ_pos hδ27
      rw [hU_eq] at hstep
      have hR_gt : (C / |val|) ^ 5 < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hR_pow : C / |val| < R ^ (1 / 5 : ℝ) := by
        have h1 : ((C / |val|) ^ 5) ^ (1 / 5 : ℝ) < R ^ (1 / 5 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hR_gt (by norm_num)
        have h2 : ((C / |val|) ^ 5) ^ (1 / 5 : ℝ) = C / |val| := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rwa [h2] at h1
      have hC_lt : C * R ^ (-(1 / 5 : ℝ)) < |val| := by
        have hRp : 0 < R ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hR_pos _
        rw [Real.rpow_neg hR_pos.le, ← div_eq_mul_inv, div_lt_iff₀ hRp]
        have := (div_lt_iff₀ hpos).mp hR_pow
        linarith
      linarith
    set u₀ : R3 → ℝ := topFaceHarm L 0 0
    set Vtilde : R3 → R3 := fun x => u₀ x ^ (k - 1) • (A k x - B_vec k x)
    -- Step 1: All Dirichlet sine coefficients of `Vtilde · j` & `u₀^k (q_{k+1} - p_{k+1})` vanish!
    have hV_zero : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, Vtilde x j = 0 := fun j => by
      have hVj_c : Continuous (fun x => Vtilde x j) :=
        ((contDiff_topFaceHarm L 0 0).continuous.pow (k - 1)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            ((hA_cd k hk).continuous.sub (hB_cd k hk).continuous))
      refine df_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hVj_c fun n => ?_
      have hφ_cd : ContDiff ℝ 1 (dirSine3D L n) := (dirSine3D_contDiff L n).of_le (by simp)
      have hφ_bdry : VanishesBoxBdryR L (dirSine3D L n) := dirSine3D_vanishesBoxBdry hL n
      refine hvan_of_tlog
        (mul_nonneg (dfConvDoubleLogConst_pos hL hMA hMdA hMq N k).le
          (norm_nonneg (embH1 L hL (dirSine3D L n) hφ_cd)))
        fun δ hδ hδ27 => ?_
      have hst := (disjointFace_nonlinear_convection_schrodinger_stability_3D hL hMA hMdA hMq hMdq
        hδ hδ27 N hk hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b
        heqA heqq (hDtN_δ hδ)).1 j hφ_cd hφ_bdry
      have ⟨_, hT3, hU1⟩ := df_log_log_log_gt_one hδ hδ27
      have hU_le_T : Real.log (Real.log (Real.log (1 / δ))) ≤ Real.log (Real.log (1 / δ)) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hpow_le : (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) ≤
          (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hU_le_T (by norm_num))
      unfold dirSineCoeff
      calc |∫ x in boxSetND b3 L, Vtilde x j * dirSine3D L n x|
          ≤ dfConvDoubleLogConst L M_A M_dA M_q N k *
              (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL _ hφ_cd‖ := hst
        _ ≤ dfConvDoubleLogConst L M_A M_dA M_q N k *
              (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) *
              ‖embH1 L hL _ hφ_cd‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le
                (dfConvDoubleLogConst_pos hL hMA hMdA hMq N k).le)
              (norm_nonneg _)
        _ = dfConvDoubleLogConst L M_A M_dA M_q N k * ‖embH1 L hL _ hφ_cd‖ *
              (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) := by ring
    have hR_zero : ∀ x ∈ closedBox3 L, u₀ x ^ k * (q (k + 1) x - p (k + 1) x) = 0 := by
      have hR_c : Continuous (fun x => u₀ x ^ k * (q (k + 1) x - p (k + 1) x)) :=
        ((contDiff_topFaceHarm L 0 0).continuous.pow k).mul
          ((hq_cd k hk).continuous.sub (hp_cd k hk).continuous)
      refine df_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hR_c fun n => ?_
      have hφ_cd : ContDiff ℝ 1 (dirSine3D L n) := (dirSine3D_contDiff L n).of_le (by simp)
      have hφ_bdry : VanishesBoxBdryR L (dirSine3D L n) := dirSine3D_vanishesBoxBdry hL n
      refine hvan_of_tlog
        (mul_nonneg (dfReactTripleLogConst_pos hL hMA hMdA hMq hMdq N k).le
          (norm_nonneg (embH1 L hL (dirSine3D L n) hφ_cd)))
        fun δ hδ hδ27 => ?_
      have hst := (disjointFace_nonlinear_convection_schrodinger_stability_3D hL hMA hMdA hMq hMdq
        hδ hδ27 N hk hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b
        heqA heqq (hDtN_δ hδ)).2.2 hφ_cd hφ_bdry
      unfold dirSineCoeff
      linarith [show dfReactTripleLogConst L M_A M_dA M_q M_dq N k *
          (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) * ‖embH1 L hL _ hφ_cd‖ =
          dfReactTripleLogConst L M_A M_dA M_q M_dq N k * ‖embH1 L hL _ hφ_cd‖ *
          (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) by ring]
    -- Step 2: Divide by `u₀ x = topFaceHarm L 0 0 x > 0` on the open cube `(-L/2, L/2)³`:
    have hopen_eq : ∀ x : R3, (∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2) →
        A k x = B_vec k x ∧ q (k + 1) x = p (k + 1) x := fun x hx => by
      have hcl : x ∈ closedBox3 L :=
        ⟨fun j => x j, fun j _ => ⟨(hx j).1.le, (hx j).2.le⟩, by
          ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]⟩
      have hu_pos : 0 < u₀ x := topFaceHarm_zero_zero_pos hL hx
      have hAeq : A k x = B_vec k x := by
        ext j
        have hvj := hV_zero j x hcl
        dsimp only [Vtilde] at hvj
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hvj
        exact sub_eq_zero.mp ((mul_eq_zero.mp hvj).resolve_left (pow_ne_zero _ hu_pos.ne'))
      have hqeq : q (k + 1) x = p (k + 1) x :=
        sub_eq_zero.mp ((mul_eq_zero.mp (hR_zero x hcl)).resolve_left (pow_ne_zero _ hu_pos.ne'))
      exact ⟨hAeq, hqeq⟩
    -- Step 3: Extend to all `x ∈ closedBox3 L` by radial contraction `(1 - 1/(m+2)) • x`:
    intro x hx
    have hseq_mem : ∀ m : ℕ, ∀ j : Fin 3,
        -L / 2 < ((1 - 1 / ((m : ℝ) + 2)) • x) j ∧
        ((1 - 1 / ((m : ℝ) + 2)) • x) j < L / 2 := fun m j => by
      rcases hx with ⟨t, ht, rfl⟩
      have hcoord : (boxCoordEquiv b3 t) j = t j := by
        rw [← sl_inner_b3 j, boxCoordEquiv_inner]
      simp only [PiLp.smul_apply, smul_eq_mul, hcoord]
      have ⟨hl, hu⟩ := ht j (Set.mem_univ j)
      have hc0 : 0 < 1 - 1 / ((m : ℝ) + 2) := by
        have : 1 / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      have hc1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hseq_tendsto : Filter.Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) • x)
        Filter.atTop (𝓝 x) := by
      have hdiv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun m => by
            change (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) = 1 / ((m : ℝ) + 2); push_cast; ring
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2))
          Filter.atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdiv
      simpa only [sub_zero, one_smul] using h1.smul (tendsto_const_nhds (x := x))
    have hA_eq : A k x = B_vec k x :=
      tendsto_nhds_unique (((hA_cd k hk).continuous.continuousAt.tendsto).comp hseq_tendsto)
        ((((hB_cd k hk).continuous.continuousAt.tendsto).comp hseq_tendsto).congr
          fun m => (hopen_eq _ (hseq_mem m)).1.symm)
    have hq_eq : q (k + 1) x = p (k + 1) x :=
      tendsto_nhds_unique (((hq_cd k hk).continuous.continuousAt.tendsto).comp hseq_tendsto)
        ((((hp_cd k hk).continuous.continuousAt.tendsto).comp hseq_tendsto).congr
          fun m => (hopen_eq _ (hseq_mem m)).2.symm)
    exact ⟨hA_eq, hq_eq⟩

/-! ### Section 7: Concrete Non-Vacuous Disjoint Opposite-Face (`F_+ × F_-`) Witness -/

/-- **HEADLINE THEOREM 3 — Concrete Non-Vacuous Disjoint Opposite-Face (`F_+ × F_-`) Witness:**
Constructs an explicit non-constant, non-divergence-free, boundary-non-vanishing `C^∞` medium on
`Q_1 = (-1/2, 1/2)³` (`N = 1`, `M_A = 2`, `M_dA = 1`, `M_q = 1`, `M_dq = 1`):
`A_1(x) = ((1/2)(1 + x_0)) b3 0 + (1/2) b3 1 + (1/2) b3 2`, `q_2(x) = 1`, vs `B_1 = 0`, `p_2 = 0`,
and proves:
1. All `C¹` and intrinsic `‖fderiv‖` bounds hold,
2. `div A_1(x) = 1 / 2 ≠ 0` everywhere (explicitly non-divergence-free and non-vanishing on `∂Q_1`),
3. All three explicit stability constants (`dfConvDoubleLogConst`, `dfQtildeTripleLogConst`,
   `dfReactTripleLogConst`) are strictly positive,
4. `A_1 0 ≠ B_1 0` and `q_2 0 ≠ p_2 0`, AND
5. **Genuine disjoint opposite-face (`F_+ × F_-`) DtN separation:** there exist admissible `g, h`
   with `VanishesOffTopFace 1 g` and `VanishesOffBotFace 1 h` (`supp g ∩ supp h = ∅`) such that
   `weakConvSchrodDtN (A, q) ≠ weakConvSchrodDtN (B, p)`! -/
theorem concrete_disjointFace_nonlinear_convection_schrodinger_stability_witness_3D :
    let L : ℝ := 1
    let M_A : ℝ := 2
    let M_dA : ℝ := 1
    let M_q : ℝ := 1
    let M_dq : ℝ := 1
    let N : ℕ := 1
    let A1 : R3 → R3 := fun x =>
      ((1 / 2 : ℝ) * (1 + x 0)) • b3 0 + (1 / 2 : ℝ) • b3 1 + (1 / 2 : ℝ) • b3 2
    let A : ℕ → R3 → R3 := fun k x => if k = 1 then A1 x else 0
    let B : ℕ → R3 → R3 := fun _ _ => 0
    let q : ℕ → R3 → ℝ := fun m _ => if m = 2 then 1 else 0
    let p : ℕ → R3 → ℝ := fun _ _ => 0
    ∃ (hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j))
      (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
      (hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)
      (hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B j))
      (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
      (hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B j) x‖ ≤ M_dA)
      (hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)))
      (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
      (hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)
      (hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)))
      (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
      (_hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq),
      (∀ x : R3,
        dirDerivR b3 0 (fun y => A 1 y 0) x + dirDerivR b3 1 (fun y => A 1 y 1) x +
          dirDerivR b3 2 (fun y => A 1 y 2) x = 1 / 2) ∧
      (0 < dfConvDoubleLogConst L M_A M_dA M_q N 1 ∧
        0 < dfQtildeTripleLogConst L M_A M_dA M_q M_dq N 1 ∧
        0 < dfReactTripleLogConst L M_A M_dA M_q M_dq N 1) ∧
      (A 1 0 ≠ B 1 0 ∧ q 2 0 ≠ p 2 0) ∧
      (∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesOffTopFace L g)
         (hsm : harmLiftC1Norm (L := L) zero_lt_one g hg ≤ convSchrodRadius L M_A M_q N)
         (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesOffBotFace L h),
         weakConvSchrodDtN (L := L) zero_lt_one (by norm_num : (0 : ℝ) ≤ M_A) zero_le_one N
           (fun j hj => (hA_cd j hj).continuous) hA_b
           (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
           (embH1 L zero_lt_one h (hh.of_le (by norm_num))) ≠
         weakConvSchrodDtN (L := L) zero_lt_one (by norm_num : (0 : ℝ) ≤ M_A) zero_le_one N
           (fun j hj => (hB_cd j hj).continuous) hB_b
           (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
           (embH1 L zero_lt_one h (hh.of_le (by norm_num)))) := by
  intro L M_A M_dA M_q M_dq N A1 A B q p
  let L_A1 : R3 →L[ℝ] R3 :=
    ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (b3 0)
  have hproj0 : ∀ y : R3, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y = y 0 := fun _ => rfl
  have hA1_aff : ∀ x : R3,
      A1 x = L_A1 x + ((1 / 2 : ℝ) • b3 0 + (1 / 2 : ℝ) • b3 1 + (1 / 2 : ℝ) • b3 2) := fun x => by
    dsimp only [A1, L_A1]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hproj0, mul_add, mul_one, add_smul]
    abel
  have hA1_cd : ContDiff ℝ 1 A1 := by
    have hrew : A1 = fun x =>
        L_A1 x + ((1 / 2 : ℝ) • b3 0 + (1 / 2 : ℝ) • b3 1 + (1 / 2 : ℝ) • b3 2) := funext hA1_aff
    rw [hrew]
    exact (L_A1.contDiff.of_le le_top).add contDiff_const
  have hA1_fd : ∀ x : R3, fderiv ℝ A1 x = L_A1 := fun x => by
    have hrew : A1 = fun y =>
        L_A1 y + ((1 / 2 : ℝ) • b3 0 + (1 / 2 : ℝ) • b3 1 + (1 / 2 : ℝ) • b3 2) := funext hA1_aff
    rw [hrew]
    exact (L_A1.hasFDerivAt.add_const _).fderiv
  have hLA1_norm : ‖L_A1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    dsimp only [L_A1]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hproj0, norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one, one_mul]
    have hv0 : |v 0| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 3)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg v]
  have hA_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j) := fun j hj => by
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj; dsimp only [N] at this; omega
    subst hj1; simpa [A] using hA1_cd
  have hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A := fun j hj x hx => by
    have hj1 : j = 1 := by
      have := Finset.mem_Icc.mp hj; dsimp only [N] at this; omega
    subst hj1
    have hx0 : |x 0| ≤ 1 / 2 := by
      have ⟨h0, h1⟩ := x0Shift_bounds_of_mem_closedBox3 hx
      dsimp only [x0Shift, L] at h0 h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hA1_norm : ‖A1 x‖ ≤ 2 := by
      dsimp only [A1]
      have ht1 := norm_add_le (((1 / 2 : ℝ) * (1 + x 0)) • b3 0 + (1 / 2 : ℝ) • b3 1)
        ((1 / 2 : ℝ) • b3 2)
      have ht2 := norm_add_le (((1 / 2 : ℝ) * (1 + x 0)) • b3 0) ((1 / 2 : ℝ) • b3 1)
      have h0 : ‖((1 / 2 : ℝ) * (1 + x 0)) • b3 0‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := abs_le.mp hx0
        rw [abs_of_nonneg (by linarith)]; linarith
      have h1 : ‖(1 / 2 : ℝ) • b3 1‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 1, mul_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h2 : ‖(1 / 2 : ℝ) • b3 2‖ = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    simpa [A, M_A] using hA1_norm
  have hdA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA :=
    fun j hj x _ => by
      have hj1 : j = 1 := by
        have := Finset.mem_Icc.mp hj; dsimp only [N] at this; omega
      subst hj1
      have hrew : A 1 = A1 := funext fun y => by simp [A]
      rw [hrew, hA1_fd x]; exact hLA1_norm
  have hB_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B j) := fun _ _ => contDiff_const
  have hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A := fun _ _ _ _ => by
    simp [B, M_A]
  have hdB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B j) x‖ ≤ M_dA :=
    fun _ _ x _ => by
      dsimp only [B, M_dA]
      rw [fderiv_const_apply (0 : R3)]; simp
  have hq_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)) := fun _ _ => contDiff_const
  have hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q := fun j _ _ _ => by
    dsimp only [q, M_q]; split_ifs <;> norm_num
  have hdq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq :=
    fun j _ x _ => by
      dsimp only [q, M_dq]
      rw [fderiv_const_apply (if j + 1 = 2 then (1 : ℝ) else 0)]; simp
  have hp_cd : ∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1)) := fun _ _ => contDiff_const
  have hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q := fun _ _ _ _ => by
    simp [p, M_q]
  have hdp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq :=
    fun _ _ x _ => by
      dsimp only [p, M_dq]; rw [fderiv_const_apply (0 : ℝ)]; simp
  refine ⟨hA_cd, hA_b, hdA_b, hB_cd, hB_b, hdB_b, hq_cd, hq_b, hdq_b, hp_cd, hp_b, hdp_b,
    ?_, ?_, ?_, ?_⟩
  · intro x
    have hcomp0 : (fun y : R3 => A 1 y 0) = fun y => (1 / 2 : ℝ) * (1 + y 0) := funext fun y => by
      simp [A, A1, b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hcomp1 : (fun y : R3 => A 1 y 1) = fun _ => (1 / 2 : ℝ) := funext fun y => by
      simp [A, A1, b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hcomp2 : (fun y : R3 => A 1 y 2) = fun _ => (1 / 2 : ℝ) := funext fun y => by
      simp [A, A1, b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hd0 : dirDerivR b3 0 (fun y => A 1 y 0) x = 1 / 2 := by
      rw [hcomp0]
      have hfd : HasFDerivAt (fun y : R3 => (1 / 2 : ℝ) * (1 + y 0))
          ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_add
          (1 : ℝ)).const_mul (1 / 2 : ℝ)
      unfold dirDerivR; rw [hfd.fderiv]
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have hd1 : dirDerivR b3 1 (fun y => A 1 y 1) x = 0 := by
      rw [hcomp1]; unfold dirDerivR; rw [fderiv_const_apply (1 / 2 : ℝ)]; simp
    have hd2 : dirDerivR b3 2 (fun y => A 1 y 2) x = 0 := by
      rw [hcomp2]; unfold dirDerivR; rw [fderiv_const_apply (1 / 2 : ℝ)]; simp
    linarith
  · exact ⟨dfConvDoubleLogConst_pos zero_lt_one (by norm_num) zero_le_one zero_le_one N 1,
      dfQtildeTripleLogConst_pos zero_lt_one (by norm_num) zero_le_one zero_le_one zero_le_one N 1,
      dfReactTripleLogConst_pos zero_lt_one (by norm_num) zero_le_one zero_le_one zero_le_one N 1⟩
  · refine ⟨?_, by simp [q, p]⟩
    intro h
    have h0 := congrArg (fun u : R3 => u 0) h
    simp [A, A1, B, b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single] at h0
  · by_contra hno
    push Not at hno
    have h0mem : (0 : R3) ∈ closedBox3 L :=
      ⟨fun _ => 0, fun _ _ => by dsimp only [L]; constructor <;> norm_num, by
        ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]; rfl⟩
    have huniq := disjointFace_nonlinear_convection_schrodinger_uniqueness_3D
      (L := L) zero_lt_one (by norm_num : (0 : ℝ) ≤ M_A) zero_le_one zero_le_one zero_le_one N
      hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b hno 1 (by decide) 0 h0mem
    have hq0 := huniq.2
    simp [q, p] at hq0

end MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D
