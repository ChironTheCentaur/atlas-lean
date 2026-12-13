/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/-!
# Spectral symmetry of the almost Mathieu operator

Let `U` be the staggering unitary `(U u)(n) = (-1)^n u(n)` on `ℓ²(ℤ)`. It flips the sign of the
hopping part of `H_{α, λ, θ}`, and the phase shift `θ ↦ θ + 1/2` flips the sign of the potential
`2 λ cos(2π(θ + nα))`. Hence

`U H_{α, λ, θ} U = -H_{α, λ, θ + 1/2}`,

so `σ(H_{α, λ, θ}) = -σ(H_{α, λ, θ + 1/2})`. For irrational `α` the spectrum does not depend on the
phase (`spectrum_almostMathieuCLM_eq_of_irrational`), so the spectrum is symmetric: `σ = -σ`.

* `staggerCLM_mul_self`: `U² = 1`;
* `staggerCLM_conj_almostMathieuCLM`: `U H_{α,λ,θ} U = -H_{α,λ,θ+1/2}`;
* `spectrum_almostMathieuCLM_eq_neg_add_half`: `σ(H_{α,λ,θ}) = -σ(H_{α,λ,θ+1/2})`;
* `neg_spectrum_almostMathieuCLM_of_irrational`: `-σ(H_{α,λ,θ}) = σ(H_{α,λ,θ})` for irrational `α`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open scoped Pointwise

/-- The staggering sign `n ↦ (-1)^n`. -/
noncomputable def staggerSign (n : ℤ) : ℝ := (-1 : ℝ) ^ n

theorem abs_staggerSign (n : ℤ) : |staggerSign n| ≤ 1 := by
  simp [staggerSign, abs_zpow]

theorem staggerSign_add_one (n : ℤ) : staggerSign (n + 1) = -staggerSign n := by
  rw [staggerSign, staggerSign, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_neg_one]

theorem staggerSign_sub_one (n : ℤ) : staggerSign (n - 1) = -staggerSign n := by
  rw [staggerSign, staggerSign, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0), inv_neg, inv_one,
    mul_neg_one]

theorem staggerSign_mul_self (n : ℤ) : staggerSign n * staggerSign n = 1 := by
  rw [staggerSign, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul]
  norm_num

/-- **The staggering unitary** `(U u)(n) = (-1)^n u(n)`. -/
noncomputable def staggerCLM : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM staggerSign 1 zero_le_one abs_staggerSign

theorem staggerCLM_apply (u : EllTwo) (n : ℤ) :
    staggerCLM u n = (staggerSign n : ℂ) * u n := rfl

/-- `U² = 1`. -/
theorem staggerCLM_mul_self : staggerCLM * staggerCLM = 1 := by
  ext u n
  change staggerCLM (staggerCLM u) n = u n
  rw [staggerCLM_apply, staggerCLM_apply, ← mul_assoc, ← Complex.ofReal_mul,
    staggerSign_mul_self, Complex.ofReal_one, one_mul]

/-- **Staggering conjugation.** `U H_{α, λ, θ} U = -H_{α, λ, θ + 1/2}`. -/
theorem staggerCLM_conj_almostMathieuCLM (α coupling θ : ℝ) :
    staggerCLM * almostMathieuCLM α coupling θ * staggerCLM =
      -almostMathieuCLM α coupling (θ + 1 / 2) := by
  ext u n
  change staggerCLM (almostMathieuCLM α coupling θ (staggerCLM u)) n =
    -(almostMathieuCLM α coupling (θ + 1 / 2) u n)
  rw [staggerCLM_apply, almostMathieuCLM_apply, almostMathieuCLM_apply, staggerCLM_apply,
    staggerCLM_apply, staggerCLM_apply, staggerSign_add_one, staggerSign_sub_one]
  have hcos : Real.cos (2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α)) =
      -Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) := by
    rw [show 2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α) = 2 * Real.pi * (θ + (n : ℝ) * α) + Real.pi
      by ring, Real.cos_add_pi]
  have hs : ((staggerSign n : ℝ) : ℂ) * (staggerSign n : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, staggerSign_mul_self, Complex.ofReal_one]
  rw [hcos]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  linear_combination (-(u (n + 1)) - u (n - 1) +
    2 * (coupling : ℂ) * (Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℂ) * u n) * hs

/-- **Spectral symmetry under the half-period phase shift.**
`σ(H_{α, λ, θ}) = -σ(H_{α, λ, θ + 1/2})`. -/
theorem spectrum_almostMathieuCLM_eq_neg_add_half (α coupling θ : ℝ) :
    spectrum ℂ (almostMathieuCLM α coupling θ) =
      -spectrum ℂ (almostMathieuCLM α coupling (θ + 1 / 2)) := by
  let U : (EllTwo →L[ℂ] EllTwo)ˣ := ⟨staggerCLM, staggerCLM, staggerCLM_mul_self,
    staggerCLM_mul_self⟩
  have h := spectrum.units_conjugate (R := ℂ) (a := almostMathieuCLM α coupling θ) (u := U)
  have hU : (↑U : EllTwo →L[ℂ] EllTwo) * almostMathieuCLM α coupling θ * ↑U⁻¹ =
      -almostMathieuCLM α coupling (θ + 1 / 2) := staggerCLM_conj_almostMathieuCLM α coupling θ
  rw [hU, ← spectrum.neg_eq] at h
  exact h.symm

/-- **The spectrum is symmetric for irrational frequency.** `-σ(H_{α, λ, θ}) = σ(H_{α, λ, θ})`. -/
theorem neg_spectrum_almostMathieuCLM_of_irrational {α : ℝ} (hα : Irrational α)
    (coupling θ : ℝ) :
    -spectrum ℂ (almostMathieuCLM α coupling θ) = spectrum ℂ (almostMathieuCLM α coupling θ) := by
  have h1 := spectrum_almostMathieuCLM_eq_neg_add_half α coupling θ
  rw [spectrum_almostMathieuCLM_eq_of_irrational hα coupling (θ + 1 / 2) θ] at h1
  exact h1.symm

/-- **Pointwise form.** For irrational `α`, `E ∈ σ(H)` iff `-E ∈ σ(H)`. -/
theorem neg_mem_spectrum_almostMathieuCLM_iff {α : ℝ} (hα : Irrational α) (coupling θ : ℝ)
    (z : ℂ) :
    -z ∈ spectrum ℂ (almostMathieuCLM α coupling θ) ↔
      z ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
  conv_rhs => rw [← neg_spectrum_almostMathieuCLM_of_irrational hα coupling θ]
  exact Set.mem_neg.symm

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
