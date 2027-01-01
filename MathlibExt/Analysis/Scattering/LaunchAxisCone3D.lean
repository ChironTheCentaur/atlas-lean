/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordCompare3D

/-!
# The near-axis cone of the box comparison (rung K2B-4c, step 3, item 5)

`LaunchCoordCompare3D.launch_lam_le` compares the true and frozen launch slopes `λ = v₀/s` only
where the box comparison `δ = t (2 M₂ |Δ|² + M₃/(2a) |Δ|³)` is at most `|Δ′|/2`. It fails on the
near-axis cone `|Δ′| < 2δ` (steepest endpoints). There the comparison is not needed: BOTH slopes
are large, so both `W′` Gaussians are smaller than any power of `δ/|Δ|` (which is `O(t|Δ|)`), and
the kernel remainder is paid by `|k − K| ≤ |k| + |K|` directly.

* `cone_frozen_lam_ge`: for the frozen launch `v = frozenPsi(a₁,a₂,b) 0 Δ`, if `0 < |Δ′| ≤ 2δ`,
  `8δ ≤ |Δ|` and `2Kδ ≤ 1` (`K = |a₁| + 2|b| + |a₂|`), then `|Δ|/(4δ) ≤ |λ(v)|`.
* `cone_true_lam_ge`: any `u` with `‖u − v‖ ≤ δ` and `s(u) > 0` (the true launch, off the
  true axis) has `|Δ|/(8δ) ≤ |λ(u)|`. (On the true axis `s(u) = 0` Lean's `launchDens` is
  `(0)⁻¹ = 0`, which is also the flat limit of the kernel there.)
* `pow_mul_gauss_le`: `l^{2k} e^{−cl²} ≤ k!/c^k`.
* `cone_gauss_le` (headline): on the cone, with `m := |Δ|/(8δ)`, both
  `e^{−cλ(v)²}` and `e^{−cλ(u)²}` are `≤ k! (64 δ² / (c |Δ|²))^k` for every `k`: any power of
  `δ/|Δ|`.

What this does NOT do: bound the full kernels on the cone (that multiplies the Gaussian smallness
by the density `s⁻²` and the polynomial factors, all polynomial in `λ` and `1/|Δ|`), nor region
(B) of `PAPER_AXIS_CONE.md` (`|Δ|` large in box units), which uses the far decay of K2B-5.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenPsi frozenPsi_apply)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS abs_bendForm_le
  abs_cylS_sub_le cylS_nonneg)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchAxisCone3D

theorem norm_le_abs0_add (Δ : E3) : ‖Δ‖ ≤ |Δ 0| + √(Δ 1 ^ 2 + Δ 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hr := Real.sq_sqrt (show 0 ≤ Δ 1 ^ 2 + Δ 2 ^ 2 by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (Δ 0), sq_abs (Δ 0), Real.sqrt_nonneg (Δ 1 ^ 2 + Δ 2 ^ 2)]

/-- On the cone the frozen normal component is at least half of `|Δ|`. -/
theorem cone_frozen_v0_ge (a₁ a₂ b : ℝ) {Δ : E3} {δ : ℝ}
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * δ) (h8 : 8 * δ ≤ ‖Δ‖)
    (hK : 2 * (|a₁| + 2 * |b| + |a₂|) * δ ≤ 1) :
    ‖Δ‖ / 2 ≤ |frozenPsi a₁ a₂ b 0 Δ 0| := by
  set r := √(Δ 1 ^ 2 + Δ 2 ^ 2)
  set K := |a₁| + 2 * |b| + |a₂|
  obtain ⟨h0, -, -⟩ := frozenPsi_apply a₁ a₂ b 0 Δ
  rw [zero_add] at h0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hδ : 0 ≤ δ := by linarith
  have hrsq : r ^ 2 = Δ 1 ^ 2 + Δ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hbend : |bendForm a₁ a₂ b (Δ 1) (Δ 2)| ≤ K * r ^ 2 := by
    rw [hrsq]; exact abs_bendForm_le _ _ _ _ _
  have hKr : K * r ^ 2 ≤ 2 * δ := by
    have : K * r ^ 2 ≤ K * (2 * δ) ^ 2 := by gcongr
    nlinarith
  have hn := norm_le_abs0_add Δ
  have hv : |Δ 0| ≤ |frozenPsi a₁ a₂ b 0 Δ 0| + |bendForm a₁ a₂ b (Δ 1) (Δ 2)| := by
    rw [h0]
    calc |Δ 0| = |(Δ 0 - bendForm a₁ a₂ b (Δ 1) (Δ 2)) + bendForm a₁ a₂ b (Δ 1) (Δ 2)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- **The frozen slope is large on the cone:** `|Δ|/(4δ) ≤ |λ(v)|`. -/
theorem cone_frozen_lam_ge (a₁ a₂ b : ℝ) {Δ : E3} {δ : ℝ}
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * δ) (h8 : 8 * δ ≤ ‖Δ‖)
    (hK : 2 * (|a₁| + 2 * |b| + |a₂|) * δ ≤ 1) :
    ‖Δ‖ / (4 * δ) ≤ |cylL (frozenPsi a₁ a₂ b 0 Δ)| := by
  set r := √(Δ 1 ^ 2 + Δ 2 ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hδ : 0 < δ := by linarith
  have hv0 := cone_frozen_v0_ge a₁ a₂ b hr h8 hK
  unfold cylL
  rw [frozen_cylS, abs_div, abs_of_pos hrp, div_le_div_iff₀ (by positivity) hrp]
  nlinarith [norm_nonneg Δ]

/-- **The true slope is large on the cone too:** `‖u − v‖ ≤ δ` and `s(u) > 0` give
`|Δ|/(8δ) ≤ |λ(u)|`. -/
theorem cone_true_lam_ge (a₁ a₂ b : ℝ) {Δ u : E3} {δ : ℝ}
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * δ) (h8 : 8 * δ ≤ ‖Δ‖)
    (hK : 2 * (|a₁| + 2 * |b| + |a₂|) * δ ≤ 1)
    (hu : ‖u - frozenPsi a₁ a₂ b 0 Δ‖ ≤ δ) (hs : 0 < cylS u) :
    ‖Δ‖ / (8 * δ) ≤ |cylL u| := by
  set v := frozenPsi a₁ a₂ b 0 Δ
  have hsu : cylS u ≤ 3 * δ := by
    have h1 := abs_cylS_sub_le u v
    have h2 : cylS v = √(Δ 1 ^ 2 + Δ 2 ^ 2) := frozen_cylS a₁ a₂ b Δ
    linarith [(abs_le.1 h1).2]
  have hδ : 0 < δ := by linarith
  have hv0 := cone_frozen_v0_ge a₁ a₂ b hr h8 hK
  have hu0 : |u 0 - v 0| ≤ δ := by
    have : |(u - v) 0| ≤ ‖u - v‖ := by
      simpa using PiLp.norm_apply_le (u - v) 0
    simp only [PiLp.sub_apply] at this
    linarith
  have hu0' : 3 * ‖Δ‖ / 8 ≤ |u 0| := by
    have := abs_sub_abs_le_abs_sub (v 0) (u 0)
    rw [abs_sub_comm (v 0)] at this
    linarith
  unfold cylL
  rw [abs_div, abs_of_pos hs, div_le_div_iff₀ (by positivity) hs]
  nlinarith [norm_nonneg Δ]

/-- **Polynomials die under the Gaussian:** `l^{2k} e^{−cl²} ≤ k!/c^k`. -/
theorem pow_mul_gauss_le {c : ℝ} (hc : 0 < c) (k : ℕ) (l : ℝ) :
    (l ^ 2) ^ k * rexp (-(c * l ^ 2)) ≤ k.factorial / c ^ k := by
  have h := Real.pow_div_factorial_le_exp (c * l ^ 2) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hck : 0 < c ^ k := pow_pos hc k
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hck]
  calc (l ^ 2) ^ k * c ^ k = (c * l ^ 2) ^ k := by ring
    _ ≤ _ := by linarith

/-- A Gaussian at a slope `|l| ≥ m ≥ 0` is at most `k! / (c m²)^k`. -/
theorem gauss_le_of_ge {c m l : ℝ} (hc : 0 < c) (hm : 0 < m) (hl : m ≤ |l|) (k : ℕ) :
    rexp (-(c * l ^ 2)) ≤ k.factorial / (c * m ^ 2) ^ k := by
  have hml : m ^ 2 ≤ l ^ 2 := by
    rw [← sq_abs l]; exact pow_le_pow_left₀ hm.le hl 2
  have h1 : rexp (-(c * l ^ 2)) ≤ rexp (-(c * m ^ 2)) := by
    apply Real.exp_le_exp.2; nlinarith
  have h2 := pow_mul_gauss_le hc k m
  have hmk : 0 < (m ^ 2) ^ k := by positivity
  have h3 : rexp (-(c * m ^ 2)) ≤ k.factorial / c ^ k / (m ^ 2) ^ k := by
    rw [le_div_iff₀ hmk]; linarith
  calc _ ≤ _ := h1
    _ ≤ _ := h3
    _ = _ := by rw [mul_pow, div_div, mul_comm]

/-- **Headline (item 5): on the near-axis cone both launch Gaussians are smaller than any power
of `δ/|Δ|`.** With `0 < |Δ′| ≤ 2δ`, `8δ ≤ |Δ|`, `2Kδ ≤ 1` and the true launch `u` within `δ`
of the frozen one and off the true axis, for every `k`:
`e^{−cλ(v)²} ≤ k! (64δ²/(c|Δ|²))^k` and `e^{−cλ(u)²} ≤ k! (64δ²/(c|Δ|²))^k`. -/
theorem cone_gauss_le (a₁ a₂ b : ℝ) {Δ u : E3} {δ c : ℝ} (hc : 0 < c)
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * δ) (h8 : 8 * δ ≤ ‖Δ‖)
    (hK : 2 * (|a₁| + 2 * |b| + |a₂|) * δ ≤ 1)
    (hu : ‖u - frozenPsi a₁ a₂ b 0 Δ‖ ≤ δ) (hs : 0 < cylS u) (k : ℕ) :
    rexp (-(c * cylL (frozenPsi a₁ a₂ b 0 Δ) ^ 2)) ≤
        k.factorial * (64 * δ ^ 2 / (c * ‖Δ‖ ^ 2)) ^ k ∧
      rexp (-(c * cylL u ^ 2)) ≤ k.factorial * (64 * δ ^ 2 / (c * ‖Δ‖ ^ 2)) ^ k := by
  have hrp : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hδ : 0 < δ := by linarith
  have hn : 0 < ‖Δ‖ := by linarith
  have hm : 0 < ‖Δ‖ / (8 * δ) := by positivity
  have hv := cone_frozen_lam_ge a₁ a₂ b hΔ hr h8 hK
  have hv' : ‖Δ‖ / (8 * δ) ≤ |cylL (frozenPsi a₁ a₂ b 0 Δ)| :=
    le_trans (div_le_div_of_nonneg_left hn.le (by positivity) (by linarith)) hv
  have hu' := cone_true_lam_ge a₁ a₂ b hr h8 hK hu hs
  have key : (k.factorial : ℝ) / (c * (‖Δ‖ / (8 * δ)) ^ 2) ^ k =
      k.factorial * (64 * δ ^ 2 / (c * ‖Δ‖ ^ 2)) ^ k := by
    rw [div_eq_mul_inv, ← inv_pow]
    congr 2
    field_simp
    ring
  exact ⟨key ▸ gauss_le_of_ge hc hm hv' k, key ▸ gauss_le_of_ge hc hm hu' k⟩

end MathlibExt.Analysis.Scattering.LaunchAxisCone3D
