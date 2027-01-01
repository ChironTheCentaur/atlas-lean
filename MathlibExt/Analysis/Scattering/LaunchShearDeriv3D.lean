/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchShearDet3D
public import MathlibExt.Analysis.Scattering.LaunchDensRel3D

/-!
# The derivative half of the shear determinant (K2B-4c, step 3, part y)

Generic in the parameter space `X`. With `E(y)` a `3 × 3` error and `g(y)` a shear vector, the
entries of `I + shearF g E` compare with the identity's:

* `cmp_shear_entry`: value `≤ ε₀ + 2γε₁`, derivative `≤ ε₀′ + 2 (L_g ε₁ + γ ε₁′)`, where `ε₀, ε₀′`
  bound every entry of `E, dE`, `ε₁, ε₁′` rows `1, 2`, `γ, L_g` bound `g₁, g₂` and their
  derivatives.
* `rel_det_shear`: the determinants `det (I + shearF g E)` against `1` as a `Rel`
  (through `rel_det3`).
-/

@[expose] public section

noncomputable section

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchDensRel3D (det3 det3_eq rel_det3)
open MathlibExt.Analysis.Scattering.LaunchShearDet3D (shearF abs_shearF_le)

namespace MathlibExt.Analysis.Scattering.LaunchShearDeriv3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of the entry `(i, j)` of `shearF g E`. -/
def shearF' (E : Fin 3 → Fin 3 → X → ℝ) (E' : Fin 3 → Fin 3 → X →L[ℝ] ℝ) (g : Fin 3 → X → ℝ)
    (g' : Fin 3 → X →L[ℝ] ℝ) (p : X) (i j : Fin 3) : X →L[ℝ] ℝ :=
  E' i j + if i = 0 then (g 1 p • E' 1 j + E 1 j p • g' 1) + (g 2 p • E' 2 j + E 2 j p • g' 2)
    else 0

/-- **One entry of `I + shearF g E` against the identity.** -/
theorem cmp_shear_entry {E : Fin 3 → Fin 3 → X → ℝ} {E' : Fin 3 → Fin 3 → X →L[ℝ] ℝ}
    {g : Fin 3 → X → ℝ} {g' : Fin 3 → X →L[ℝ] ℝ} {p : X} {ε₀ ε₁ ε₀' ε₁' γ Lg : ℝ}
    (hEd : ∀ i j, HasFDerivAt (E i j) (E' i j) p) (hgd : ∀ k, HasFDerivAt (g k) (g' k) p)
    (hE : ∀ i j, |E i j p| ≤ ε₀) (hE₁ : ∀ i j, i ≠ 0 → |E i j p| ≤ ε₁)
    (hE' : ∀ i j, ‖E' i j‖ ≤ ε₀') (hE₁' : ∀ i j, i ≠ 0 → ‖E' i j‖ ≤ ε₁')
    (hg1 : |g 1 p| ≤ γ) (hg2 : |g 2 p| ≤ γ) (hg1' : ‖g' 1‖ ≤ Lg) (hg2' : ‖g' 2‖ ≤ Lg)
    (i j : Fin 3) :
    Cmp (fun y => (if i = j then (1 : ℝ) else 0) + shearF (fun k => g k y) (fun k l => E k l y) i j)
      (fun _ => if i = j then (1 : ℝ) else 0) (shearF' E E' g g' p i j) 0 p
      (ε₀ + 2 * γ * ε₁) (ε₀' + 2 * (Lg * ε₁ + γ * ε₁')) 1 0 := by
  have hγ : 0 ≤ γ := (abs_nonneg _).trans hg1
  have hε₁ : 0 ≤ ε₁ := (abs_nonneg _).trans (hE₁ 1 0 (by decide))
  have hε₁' : 0 ≤ ε₁' := (norm_nonneg _).trans (hE₁' 1 0 (by decide))
  have hLg : 0 ≤ Lg := (norm_nonneg _).trans hg1'
  have hfd : HasFDerivAt
      (fun y => (if i = j then (1 : ℝ) else 0) + shearF (fun k => g k y) (fun k l => E k l y) i j)
      (shearF' E E' g g' p i j) p := by
    have h0 : HasFDerivAt (fun _ : X => if i = j then (1 : ℝ) else 0) (0 : X →L[ℝ] ℝ) p :=
      hasFDerivAt_const _ p
    by_cases hi : i = 0
    · subst hi
      have h := h0.add ((hEd 0 j).add (((hgd 1).mul (hEd 1 j)).add ((hgd 2).mul (hEd 2 j))))
      simp only [zero_add] at h
      have e : (fun y => (if (0 : Fin 3) = j then (1 : ℝ) else 0) +
          shearF (fun k => g k y) (fun k l => E k l y) 0 j) =
          fun y => (if (0 : Fin 3) = j then (1 : ℝ) else 0) +
            (E 0 j y + (g 1 y * E 1 j y + g 2 y * E 2 j y)) := by
        funext y; simp [shearF]
      rw [e]
      convert h using 1
      simp [shearF']
    · have h := h0.add (hEd i j)
      simp only [zero_add] at h
      have e : (fun y => (if i = j then (1 : ℝ) else 0) +
          shearF (fun k => g k y) (fun k l => E k l y) i j) =
          fun y => (if i = j then (1 : ℝ) else 0) + E i j y := by
        funext y; simp [shearF, hi]
      rw [e]
      convert h using 1
      simp [shearF', hi]
  refine ⟨hfd, hasFDerivAt_const _ p, ?_, ?_, ?_, by simp⟩
  · simp only [add_sub_cancel_left]
    exact abs_shearF_le (g := fun k => g k p) (E := fun k l => E k l p) hE hE₁ hg1 hg2 i j
  · rw [sub_zero]
    by_cases hi : i = 0
    · subst hi
      simp only [shearF', ite_true]
      have a1 : ‖g 1 p • E' 1 j + E 1 j p • g' 1‖ ≤ γ * ε₁' + ε₁ * Lg := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul hg1 (hE₁' 1 j (by decide)) (norm_nonneg _) hγ
        · exact mul_le_mul (hE₁ 1 j (by decide)) hg1' (norm_nonneg _) hε₁
      have a2 : ‖g 2 p • E' 2 j + E 2 j p • g' 2‖ ≤ γ * ε₁' + ε₁ * Lg := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul hg2 (hE₁' 2 j (by decide)) (norm_nonneg _) hγ
        · exact mul_le_mul (hE₁ 2 j (by decide)) hg2' (norm_nonneg _) hε₁
      calc _ ≤ ‖E' 0 j‖ + ‖(g 1 p • E' 1 j + E 1 j p • g' 1) + (g 2 p • E' 2 j + E 2 j p • g' 2)‖ :=
            norm_add_le _ _
        _ ≤ ‖E' 0 j‖ + (‖g 1 p • E' 1 j + E 1 j p • g' 1‖ + ‖g 2 p • E' 2 j + E 2 j p • g' 2‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ _ := by linarith [hE' 0 j]
    · simp only [shearF', hi, ite_false, add_zero]
      have := hE' i j
      nlinarith [mul_nonneg hLg hε₁, mul_nonneg hγ hε₁']
  · split_ifs <;> simp

/-- **The shear determinant against `1` as a relative comparison.** -/
theorem rel_det_shear {E : Fin 3 → Fin 3 → X → ℝ} {E' : Fin 3 → Fin 3 → X →L[ℝ] ℝ}
    {g : Fin 3 → X → ℝ} {g' : Fin 3 → X →L[ℝ] ℝ} {p : X} {ε₀ ε₁ ε₀' ε₁' γ Lg : ℝ}
    (hEd : ∀ i j, HasFDerivAt (E i j) (E' i j) p) (hgd : ∀ k, HasFDerivAt (g k) (g' k) p)
    (hE : ∀ i j, |E i j p| ≤ ε₀) (hE₁ : ∀ i j, i ≠ 0 → |E i j p| ≤ ε₁)
    (hE' : ∀ i j, ‖E' i j‖ ≤ ε₀') (hE₁' : ∀ i j, i ≠ 0 → ‖E' i j‖ ≤ ε₁')
    (hg1 : |g 1 p| ≤ γ) (hg2 : |g 2 p| ≤ γ) (hg1' : ‖g' 1‖ ≤ Lg) (hg2' : ‖g' 2‖ ≤ Lg) :
    let φ := ε₀ + 2 * γ * ε₁
    let φ' := ε₀' + 2 * (Lg * ε₁ + γ * ε₁')
    let G := 1 + φ + 1
    let L := 0 + φ'
    ∃ D₁ D₀ : X →L[ℝ] ℝ,
      Rel (fun y => det3 fun i j =>
          (if i = j then (1 : ℝ) else 0) + shearF (fun k => g k y) (fun k l => E k l y) i j)
        (fun _ => 1) D₁ D₀ p (6 * (G * G * G)) (φ + φ + φ)
        ((φ + φ) * L + φ' + φ * (L + L) + (φ * L + φ' + φ * L + φ')) (L + L + L) := by
  intro φ φ' G L
  have c := fun i j => cmp_shear_entry hEd hgd hE hE₁ hE' hE₁' hg1 hg2 hg1' hg2' i j
  have hφ : 0 ≤ φ := (c 0 0).eta_nonneg
  have hφ' : 0 ≤ φ' := (c 0 0).eta'_nonneg
  have hL : 0 ≤ L := by simp only [L, zero_add]; exact hφ'
  obtain ⟨D₁, D₀, r⟩ := rel_det3 (X := X)
    (A := fun i j y => (if i = j then (1 : ℝ) else 0) +
      shearF (fun k => g k y) (fun k l => E k l y) i j)
    (B := fun i j (_ : X) => if i = j then (1 : ℝ) else 0) hφ hφ' hL
    (fun i j => Rel.of_cmp (c i j))
  have e : (fun _ : X => det3 fun i j => if i = j then (1 : ℝ) else 0) = fun _ => 1 := by
    funext y; simp [det3]
  rw [e] at r
  exact ⟨D₁, D₀, r⟩

end MathlibExt.Analysis.Scattering.LaunchShearDeriv3D
