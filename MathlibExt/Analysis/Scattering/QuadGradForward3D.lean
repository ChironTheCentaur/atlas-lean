/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Forward problem for `−Δu + ⟨A∇u,∇u⟩ + qu² = 0` on the cube, part 1: the `ℓ¹` convolution layer

Rung R1 (kill test) of the quadratic-gradient stability line (`quadgrad-stab-3d/PAPER_STEP.md`,
§3). This part proves the Wiener-algebra facts in coefficient space, for an arbitrary additive
commutative group of frequencies `ι` (later `ι = Fin 3 → ℤ`):

* `summable_norm_conv`, `tsum_norm_conv_le`: `‖c ⋆ d‖₁ ≤ ‖c‖₁ ‖d‖₁`;
* `tsum_mul_tsum_eq_tsum_conv`: for a multiplicative character-like `e` with `‖e k‖ = 1`,
  `(Σ c_l e_l)(Σ d_m e_m) = Σ (c ⋆ d)_k e_k` (the coefficients of a product are the convolution).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

variable {ι : Type*} [AddCommGroup ι]

/-- Convolution of coefficient families: `(c ⋆ d)_k = Σ_l c_l d_{k−l}`. -/
def conv (c d : ι → ℂ) (k : ι) : ℂ := ∑' l, c l * d (k - l)

/-- `(l, m) ↦ (l + m, l)`: reindexes the product family by (output frequency, first index). -/
def convEquiv : ι × ι ≃ ι × ι where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

lemma summable_pair_norm {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) :
    Summable fun p : ι × ι => ‖c p.2‖ * ‖d (p.1 - p.2)‖ := by
  have h : Summable fun p : ι × ι => ‖c p.1‖ * ‖d p.2‖ :=
    summable_mul_of_summable_norm (R := ℝ) (f := fun l => ‖c l‖) (g := fun m => ‖d m‖)
      (by simpa using hc) (by simpa using hd)
  rw [← (convEquiv (ι := ι)).summable_iff]
  convert h using 2 with p
  simp [convEquiv]

lemma summable_pair {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) :
    Summable fun p : ι × ι => c p.2 * d (p.1 - p.2) :=
  Summable.of_norm (by simpa using summable_pair_norm hc hd)

lemma norm_conv_le {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) (k : ι) :
    ‖conv c d k‖ ≤ ∑' l, ‖c l‖ * ‖d (k - l)‖ := by
  have hs : Summable fun l => ‖c l‖ * ‖d (k - l)‖ :=
    (summable_pair_norm hc hd).prod_factor k
  calc ‖conv c d k‖ ≤ ∑' l, ‖c l * d (k - l)‖ :=
        norm_tsum_le_tsum_norm (by simpa using hs)
    _ = ∑' l, ‖c l‖ * ‖d (k - l)‖ := by simp

theorem summable_norm_conv {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) : Summable fun k => ‖conv c d k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_conv_le hc hd)
    (summable_pair_norm hc hd).prod

theorem tsum_norm_conv_le {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) :
    ∑' k, ‖conv c d k‖ ≤ (∑' l, ‖c l‖) * ∑' m, ‖d m‖ := by
  have hP := summable_pair_norm hc hd
  calc ∑' k, ‖conv c d k‖ ≤ ∑' k, ∑' l, ‖c l‖ * ‖d (k - l)‖ :=
        Summable.tsum_le_tsum (norm_conv_le hc hd) (summable_norm_conv hc hd) hP.prod
    _ = ∑' p : ι × ι, ‖c p.2‖ * ‖d (p.1 - p.2)‖ := (hP.tsum_prod' fun k => hP.prod_factor k).symm
    _ = ∑' p : ι × ι, ‖c p.1‖ * ‖d p.2‖ := by
        rw [← (convEquiv (ι := ι)).tsum_eq]
        congr 1 with p
        simp [convEquiv]
    _ = (∑' l, ‖c l‖) * ∑' m, ‖d m‖ :=
        (tsum_mul_tsum_of_summable_norm (R := ℝ) (f := fun l => ‖c l‖) (g := fun m => ‖d m‖)
          (by simpa using hc) (by simpa using hd)).symm

/-- Coefficients of a product are the convolution: for `e` multiplicative with `‖e k‖ = 1`,
`(Σ c_l e_l)(Σ d_m e_m) = Σ_k (c ⋆ d)_k e_k`. -/
theorem tsum_mul_tsum_eq_tsum_conv {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) {e : ι → ℂ} (he : ∀ a b, e (a + b) = e a * e b)
    (he1 : ∀ a, ‖e a‖ = 1) :
    (∑' l, c l * e l) * (∑' m, d m * e m) = ∑' k, conv c d k * e k := by
  have hce : Summable fun l => ‖c l * e l‖ := by simpa [norm_mul, he1] using hc
  have hde : Summable fun m => ‖d m * e m‖ := by simpa [norm_mul, he1] using hd
  have hQ : Summable fun p : ι × ι => c p.2 * d (p.1 - p.2) * e p.1 :=
    Summable.of_norm (by simpa [norm_mul, he1] using summable_pair_norm hc hd)
  rw [tsum_mul_tsum_of_summable_norm hce hde]
  set g : ι × ι → ℂ := fun p => c p.2 * d (p.1 - p.2) * e p.1 with hg
  calc ∑' p : ι × ι, c p.1 * e p.1 * (d p.2 * e p.2)
      = ∑' p : ι × ι, g (convEquiv p) := by
        congr 1 with p
        simp only [hg, convEquiv, Equiv.coe_fn_mk, add_sub_cancel_left, he]
        ring
    _ = ∑' p : ι × ι, g p := Equiv.tsum_eq _ _
    _ = ∑' k, ∑' l, c l * d (k - l) * e k := hQ.tsum_prod' fun k => hQ.prod_factor k
    _ = ∑' k, conv c d k * e k := by
        congr 1 with k
        simp only [conv]
        exact tsum_mul_right

end MathlibExt.Analysis.Scattering.QuadGradForward3D
