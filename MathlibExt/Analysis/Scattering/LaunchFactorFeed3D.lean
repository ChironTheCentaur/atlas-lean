/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D
public import MathlibExt.Analysis.Scattering.LaunchRelCalc3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# The tensors as relative comparisons, and `factor_bounds` from `Rel` (K2B-4c, step 3, part f)

* `rel_tensor`: every entry of `kernelTensorVec v w₁ w₂` (products of two entries, times `√2`
  off the diagonal) from `Rel` pairs of `v, w₁, w₂` with common constants: envelope `2G²`,
  `2η`, `2(ηL + η′)`, `2L`. Both tensors of the launch amplitude (`v = λ` and
  `v = λ + 2κs`) are instances.
* `factor_bounds_of_rel`: `BoxKernelFactorCompare3D.factor_bounds` with its six per-factor
  hypotheses replaced by one `Rel` per factor (common `η, η′, L`, use `Rel.mono`).
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D (factor_bounds factorConst)

namespace MathlibExt.Analysis.Scattering.LaunchFactorFeed3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sqrt_two_le_two : √2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- **The tensor entries.** -/
theorem rel_tensor {v₁ v₀ w₁ w₀ z₁ z₀ : X → ℝ} {v₁' v₀' w₁' w₀' z₁' z₀' : X →L[ℝ] ℝ} {p : X}
    {G η η' L : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η') (hL : 0 ≤ L)
    (hv : Rel v₁ v₀ v₁' v₀' p G η η' L) (hw : Rel w₁ w₀ w₁' w₀' p G η η' L)
    (hz : Rel z₁ z₀ z₁' z₀' p G η η' L) (i : Fin 6) :
    ∃ D₁ D₀ : X →L[ℝ] ℝ,
      Rel (fun y => kernelTensorVec (v₁ y) (w₁ y) (z₁ y) i)
        (fun y => kernelTensorVec (v₀ y) (w₀ y) (z₀ y) i) D₁ D₀ p
        (2 * (G * G)) (η + η) (η * L + η' + η * L + η') (L + L) := by
  have G0 := hv.G_nonneg
  have hGG : G * G ≤ 2 * (G * G) := by nlinarith [mul_nonneg G0 G0]
  have hs2 : |√2| * (G * G) ≤ 2 * (G * G) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_right sqrt_two_le_two (mul_nonneg G0 G0)
  have e1 : 0 ≤ η + η := by linarith
  have e2 : 0 ≤ η * L + η' + η * L + η' := by positivity
  have e3 : 0 ≤ L + L := by linarith
  -- diagonal entries
  have diag : ∀ {a₁ a₀ : X → ℝ} {a₁' a₀' : X →L[ℝ] ℝ}, Rel a₁ a₀ a₁' a₀' p G η η' L →
      ∃ D₁ D₀ : X →L[ℝ] ℝ, Rel (fun y => a₁ y ^ 2) (fun y => a₀ y ^ 2) D₁ D₀ p
        (2 * (G * G)) (η + η) (η * L + η' + η * L + η') (L + L) := fun {a₁ a₀ a₁' a₀'} ha => by
    have r := (ha.mul ha).mono hGG le_rfl le_rfl le_rfl e1 e2 e3
    have e : ∀ a : X → ℝ, (fun y => a y ^ 2) = fun y => a y * a y := fun a => by
      funext y; ring
    rw [e a₁, e a₀]
    exact ⟨_, _, r⟩
  -- off-diagonal entries
  have off : ∀ {a₁ a₀ b₁ b₀ : X → ℝ} {a₁' a₀' b₁' b₀' : X →L[ℝ] ℝ},
      Rel a₁ a₀ a₁' a₀' p G η η' L → Rel b₁ b₀ b₁' b₀' p G η η' L →
      ∃ D₁ D₀ : X →L[ℝ] ℝ, Rel (fun y => √2 * (a₁ y * b₁ y)) (fun y => √2 * (a₀ y * b₀ y)) D₁ D₀ p
        (2 * (G * G)) (η + η) (η * L + η' + η * L + η') (L + L) := fun ha hb =>
    ⟨_, _, ((ha.mul hb).const_mul √2).mono hs2 le_rfl le_rfl le_rfl e1 e2 e3⟩
  fin_cases i
  · exact diag hv
  · exact diag hw
  · exact diag hz
  · exact off hv hw
  · exact off hv hz
  · exact off hw hz

variable {ι : Type*}

/-- **`factor_bounds` from one `Rel` per factor.** -/
theorem factor_bounds_of_rel (s : Finset ι) {f g : ι → X → ℝ} {f' g' : ι → X →L[ℝ] ℝ}
    {Γ : X → ℝ} {Γ' : X →L[ℝ] ℝ} {p : X} {G : ι → ℝ} {η η' L B C₀ C₁ C₂ x d w : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hx : 0 ≤ x) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hR : ∀ i ∈ s, Rel (f i) (g i) (f' i) (g' i) p (G i) η η' L)
    (hΓ : HasFDerivAt Γ Γ' p) (hΓp : 0 < Γ p) (hΓ' : ‖Γ'‖ ≤ L * Γ p)
    (hη0 : η ≤ C₀ * x * d) (hη1 : η * L ≤ C₁ * x) (hη2 : η' ≤ C₂ * x)
    (henv : ∏ i ∈ s, G i ≤ B * Γ p * w) :
    |(∏ i ∈ s, f i p - ∏ i ∈ s, g i p) / Γ p| ≤
        factorConst s.card B C₀ C₁ C₂ * x * d * w ∧
    ∃ E' : X →L[ℝ] ℝ,
      HasFDerivAt (fun y => (∏ i ∈ s, f i y - ∏ i ∈ s, g i y) / Γ y) E' p ∧
      ‖E'‖ ≤ factorConst s.card B C₀ C₁ C₂ * x * w :=
  factor_bounds s hη hB hC₀ hC₁ hC₂ hx hd hw (fun i hi => (hR i hi).hfd)
    (fun i hi => (hR i hi).hgd) hΓ hΓp hΓ' (fun i hi => (hR i hi).hf) (fun i hi => (hR i hi).hg)
    (fun i hi => (hR i hi).hfg) (fun i hi => (hR i hi).hf') (fun i hi => (hR i hi).hg')
    (fun i hi => (hR i hi).hfg') hη0 hη1 hη2 henv

end MathlibExt.Analysis.Scattering.LaunchFactorFeed3D
