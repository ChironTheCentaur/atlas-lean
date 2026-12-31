/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

/-!
# True versus frozen launch coordinates in box units (rung K2B-4c, step 3, first factors)

`launchKernel` reads its amplitude at the launch coordinates
`cylInv(D⁻¹ψ(y)) = (θ, λ, s)`, `s = |v′|`, `λ = v₀/s`, `(cos θ, sin θ) = v′/s`. In box units the
true launch vector is `u = diag(s)⁻¹ ψ(z, z + diag(s) Δ)` and the frozen one is
`v = frozenPsi(own) 0 Δ`, and `BoxModelOwnBend3D.box_model_le` gives `‖u − v‖ ≤ δ` with
`δ = t (2 M₂ |Δ|² + M₃/(2a) |Δ|³)`.

* `abs_cylS_sub_le`: `|s(u) − s(v)| ≤ ‖u − v‖`.
* `abs_cylL_sub_le`: `‖u − v‖ ≤ s(v)/2` gives `|λ(u) − λ(v)| ≤ 2 (1 + |λ(v)|) ‖u − v‖ / s(v)`;
  `abs_dir_sub_le`: the same for the direction `v′/s` with constant `4`.
* `norm_le_steep`: `|Δ| ≤ |Δ′| (1 + |λ(v)| + K |Δ′|)` (`K` bounds the own bend's coefficients),
  so `|Δ|²/|Δ′| ≤ |Δ| (1 + |λ| + K|Δ′|)`.
* `launch_lam_le` (headline): `|λ_true − λ_frozen| ≤ 2 (1 + |λ|)(1 + |λ| + K|Δ′|) ·
  t (2 M₂ |Δ| + M₃/(2a) |Δ|²)`: the steep-endpoint price. It is `O(t|Δ|)` times a polynomial in
  `λ` (and in `|Δ|`), NOT `O(t|Δ|)` uniformly: on steep endpoints `|Δ′| ≪ |Δ|` the factor
  `1 + |λ|` is large.
* `sq_mul_gauss_le`: `(1 + |λ|)² e^{−cλ²} ≤ 2 (1 + c⁻¹)`: the Gaussian of `W′` pays that
  polynomial, which is why `BoxKernelFactorCompare3D.factor_bounds` takes relative errors against
  an envelope `G` rather than against the frozen factor itself.

The remaining factor discharges (launch density from `box_model_fderiv_le`, `W′`'s Lipschitz bound
in `(κ, λ)`, the conjugation, the ratio, the tensors, the derivative versions) are listed in
`HANDOFF_K2B4C_STEP3B.md`.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA frozenPsi frozenPsi_apply
  norm_cyl)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB box_model_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchCoordCompare3D

theorem cylS_nonneg (v : E3) : 0 ≤ cylS v := Real.sqrt_nonneg _

theorem cylS_le_norm (w : E3) : cylS w ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  unfold cylS
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (w 0)]

theorem abs_apply_le_cylS (v : E3) (i : Fin 3) (hi : i ≠ 0) : |v i| ≤ cylS v := by
  unfold cylS
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i
  · exact absurd rfl hi
  · simp; nlinarith [sq_nonneg (v 2)]
  · simp; nlinarith [sq_nonneg (v 1)]

/-- `s = |v′|` is `1`-Lipschitz. -/
theorem abs_cylS_sub_le (u v : E3) : |cylS u - cylS v| ≤ ‖u - v‖ := by
  rw [← norm_cyl u, ← norm_cyl v]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have : (⟨u 1, u 2⟩ : ℂ) - ⟨v 1, v 2⟩ = ⟨(u - v) 1, (u - v) 2⟩ := by
    apply Complex.ext <;> simp
  rw [this, norm_cyl]
  exact cylS_le_norm _

/-- **The normal slope `λ = v₀/s` moves by `2 (1 + |λ|) |δv| / s`.** -/
theorem abs_cylL_sub_le {u v : E3} (hv : 0 < cylS v) (hδ : ‖u - v‖ ≤ cylS v / 2) :
    |cylL u - cylL v| ≤ 2 * (1 + |cylL v|) * ‖u - v‖ / cylS v := by
  set δ := ‖u - v‖
  have hS := abs_cylS_sub_le u v
  have hsu : cylS v / 2 ≤ cylS u := by
    have := (abs_le.1 hS).1; linarith
  have hu : 0 < cylS u := by linarith
  have h0 : |u 0 - v 0| ≤ δ := by
    have := MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.abs_apply_le (u - v) 0
    simpa using this
  have key : cylL u - cylL v = (u 0 - v 0) / cylS u + cylL v * ((cylS v - cylS u) / cylS u) := by
    unfold cylL; field_simp; ring
  rw [key]
  have hδ0 : 0 ≤ δ := norm_nonneg _
  calc _ ≤ |u 0 - v 0| / cylS u + |cylL v| * (|cylS v - cylS u| / cylS u) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hu, abs_mul, abs_div, abs_of_pos hu]
    _ ≤ δ / cylS u + |cylL v| * (δ / cylS u) := by
        gcongr
        rw [abs_sub_comm]; exact hS
    _ = (1 + |cylL v|) * δ / cylS u := by ring
    _ ≤ (1 + |cylL v|) * δ / (cylS v / 2) := by gcongr
    _ = _ := by field_simp

/-- **The direction `v′/s` moves by `4 |δv| / s`** (components `1`, `2`: `cos θ`, `sin θ`). -/
theorem abs_dir_sub_le {u v : E3} (hv : 0 < cylS v) (hδ : ‖u - v‖ ≤ cylS v / 2) (i : Fin 3)
    (hi : i ≠ 0) :
    |u i / cylS u - v i / cylS v| ≤ 4 * ‖u - v‖ / cylS v := by
  set δ := ‖u - v‖
  have hS := abs_cylS_sub_le u v
  have hsu : cylS v / 2 ≤ cylS u := by
    have := (abs_le.1 hS).1; linarith
  have hu : 0 < cylS u := by linarith
  have hi' : |u i - v i| ≤ δ := by
    have := MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.abs_apply_le (u - v) i
    simpa using this
  have hvi : |v i| / cylS v ≤ 1 := by
    rw [div_le_one hv]; exact abs_apply_le_cylS v i hi
  have key : u i / cylS u - v i / cylS v =
      (u i - v i) / cylS u + v i / cylS v * ((cylS v - cylS u) / cylS u) := by
    field_simp; ring
  rw [key]
  calc _ ≤ |u i - v i| / cylS u + |v i| / cylS v * (|cylS v - cylS u| / cylS u) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hu, abs_mul, abs_div, abs_of_pos hv, abs_div, abs_of_pos hu]
    _ ≤ δ / cylS u + 1 * (δ / cylS u) := by
        gcongr
        rw [abs_sub_comm]; exact hS
    _ = 2 * δ / cylS u := by ring
    _ ≤ 2 * δ / (cylS v / 2) := by gcongr
    _ = _ := by field_simp; ring

/-- The bend form is at most `K |w|²`, `K = |a₁| + 2|b| + |a₂|`. -/
theorem abs_bendForm_le (a₁ a₂ b w₁ w₂ : ℝ) :
    |bendForm a₁ a₂ b w₁ w₂| ≤ (|a₁| + 2 * |b| + |a₂|) * (w₁ ^ 2 + w₂ ^ 2) := by
  unfold bendForm
  have h1 : |w₁ * w₂| ≤ w₁ ^ 2 + w₂ ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|w₁| - |w₂|), sq_abs w₁, sq_abs w₂, abs_nonneg w₁,
      abs_nonneg w₂]
  calc _ ≤ |a₁ * w₁ ^ 2| + |2 * b * w₁ * w₂| + |a₂ * w₂ ^ 2| := abs_add_three _ _ _
    _ = |a₁| * w₁ ^ 2 + 2 * |b| * |w₁ * w₂| + |a₂| * w₂ ^ 2 := by
        simp only [abs_mul, abs_pow, sq_abs, abs_two]; ring
    _ ≤ |a₁| * (w₁ ^ 2 + w₂ ^ 2) + 2 * |b| * (w₁ ^ 2 + w₂ ^ 2) + |a₂| * (w₁ ^ 2 + w₂ ^ 2) := by
        gcongr
        · nlinarith [sq_nonneg w₂]
        · nlinarith [sq_nonneg w₁]
    _ = _ := by ring

/-- The frozen launch vector `v = frozenPsi(own) 0 Δ` has `s(v) = |Δ′|` and
`λ(v) = (Δ₀ − bendForm(Δ′)) / |Δ′|`. -/
theorem frozen_cylS (a₁ a₂ b : ℝ) (Δ : E3) :
    cylS (frozenPsi a₁ a₂ b 0 Δ) = √(Δ 1 ^ 2 + Δ 2 ^ 2) := by
  obtain ⟨-, h1, h2⟩ := frozenPsi_apply a₁ a₂ b 0 Δ
  rw [zero_add] at h1 h2
  simp [cylS, h1, h2]

/-- **Steep endpoints are where `λ` is large:** off the normal axis (`Δ′ ≠ 0`, where the kernel
lives), `|Δ| ≤ |Δ′| (1 + |λ(v)| + K |Δ′|)`. -/
theorem norm_le_steep (a₁ a₂ b : ℝ) {Δ : E3} (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0) :
    ‖Δ‖ ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) * (1 + |cylL (frozenPsi a₁ a₂ b 0 Δ)| +
      (|a₁| + 2 * |b| + |a₂|) * √(Δ 1 ^ 2 + Δ 2 ^ 2)) := by
  set r := √(Δ 1 ^ 2 + Δ 2 ^ 2) with hr
  set v := frozenPsi a₁ a₂ b 0 Δ
  set K := |a₁| + 2 * |b| + |a₂|
  obtain ⟨h0, -, -⟩ := frozenPsi_apply a₁ a₂ b 0 Δ
  rw [zero_add] at h0
  have hrp : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hrsq : r ^ 2 = Δ 1 ^ 2 + Δ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm : ‖Δ‖ ≤ |Δ 0| + r := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (Δ 0), sq_abs (Δ 0)]
  have hbend : |bendForm a₁ a₂ b (Δ 1) (Δ 2)| ≤ K * r ^ 2 := by
    rw [hrsq]; exact abs_bendForm_le _ _ _ _ _
  have hcl : cylL v = v 0 / r := by
    unfold cylL; rw [frozen_cylS]
  have hv0 : v 0 = cylL v * r := by rw [hcl]; field_simp
  have hΔ0 : |Δ 0| ≤ |cylL v| * r + K * r ^ 2 :=
    calc |Δ 0| = |v 0 + bendForm a₁ a₂ b (Δ 1) (Δ 2)| := by rw [h0]; ring_nf
      _ ≤ |v 0| + |bendForm a₁ a₂ b (Δ 1) (Δ 2)| := abs_add_le _ _
      _ ≤ |cylL v| * r + K * r ^ 2 := by
          rw [hv0, abs_mul, abs_of_pos hrp]; gcongr
  calc ‖Δ‖ ≤ |Δ 0| + r := hnorm
    _ ≤ |cylL v| * r + K * r ^ 2 + r := by linarith
    _ = _ := by ring

/-- **Headline: the steep-endpoint price of `λ`.** Under the hypotheses of `box_model_le`, off the
normal axis and with the comparison small against `|Δ′|`
(`t (2 M₂ |Δ|² + M₃/(2a) |Δ|³) ≤ |Δ′|/2`), the true and frozen normal slopes of the launch differ by
`2 (1 + |λ|)(1 + |λ| + K |Δ′|) · t (2 M₂ |Δ| + M₃/(2a) |Δ|²)`, `λ` the frozen slope and
`K = |A₁| + 2|B| + |A₂|` for the own-bend coefficients. -/
theorem launch_lam_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1) (hψ0 : ψ (z, z) = 0)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (hΔ : Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0)
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    |cylL (diagLin (fun i => (boxScaleA a t i)⁻¹) (ψ (z, z + diagLin (boxScaleA a t) Δ))) -
        cylL (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)| ≤
      2 * (1 + |cylL (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)|) *
        (1 + |cylL (frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ)| +
          (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * √(Δ 1 ^ 2 + Δ 2 ^ 2)) *
        (t * (2 * M₂ * ‖Δ‖ + M₃ / (2 * a) * ‖Δ‖ ^ 2)) := by
  set u := diagLin (fun i => (boxScaleA a t i)⁻¹) (ψ (z, z + diagLin (boxScaleA a t) Δ))
  set v := frozenPsi (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) 0 Δ
  set r := √(Δ 1 ^ 2 + Δ 2 ^ 2) with hr
  set lam := cylL v
  set K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hrp : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))
  have hsv : cylS v = r := frozen_cylS _ _ _ Δ
  have hδ := box_model_le ha ht hat hψ0 hψ1 hM₂ hψ hM₃
  have hδ2 : ‖u - v‖ ≤ cylS v / 2 := by rw [hsv]; exact hδ.trans hsmall
  have hl := abs_cylL_sub_le (hsv ▸ hrp) hδ2
  have hst := norm_le_steep (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) hΔ
  have hn := norm_nonneg Δ
  have hP : 0 ≤ 1 + |lam| := by positivity
  have hQ : 0 ≤ 1 + |lam| + K * r := by positivity
  have hX : 0 ≤ 2 * M₂ * ‖Δ‖ + M₃ / (2 * a) * ‖Δ‖ ^ 2 := by positivity
  rw [hsv] at hl
  calc _ ≤ 2 * (1 + |lam|) * ‖u - v‖ / r := hl
    _ ≤ 2 * (1 + |lam|) * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) / r := by gcongr
    _ = 2 * (1 + |lam|) * (‖Δ‖ / r) * (t * (2 * M₂ * ‖Δ‖ + M₃ / (2 * a) * ‖Δ‖ ^ 2)) := by
        field_simp
    _ ≤ 2 * (1 + |lam|) * (1 + |lam| + K * r) * (t * (2 * M₂ * ‖Δ‖ + M₃ / (2 * a) * ‖Δ‖ ^ 2)) := by
        gcongr
        rw [div_le_iff₀ hrp]; linarith

/-- **The Gaussian pays the slope polynomial:** `(1 + |λ|)² e^{−cλ²} ≤ 2 (1 + c⁻¹)`. -/
theorem sq_mul_gauss_le {c : ℝ} (hc : 0 < c) (l : ℝ) :
    (1 + |l|) ^ 2 * rexp (-(c * l ^ 2)) ≤ 2 * (1 + c⁻¹) := by
  have h1 : (1 + |l|) ^ 2 ≤ 2 * (1 + l ^ 2) := by
    nlinarith [sq_nonneg (1 - |l|), sq_abs l]
  have he : 1 + c * l ^ 2 ≤ rexp (c * l ^ 2) := by linarith [add_one_le_exp (c * l ^ 2)]
  have hp : 0 < rexp (c * l ^ 2) := exp_pos _
  have hinv : rexp (-(c * l ^ 2)) = (rexp (c * l ^ 2))⁻¹ := by rw [Real.exp_neg]
  have hq : (1 + l ^ 2) * rexp (-(c * l ^ 2)) ≤ 1 + c⁻¹ := by
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hp]
    have : 1 + l ^ 2 ≤ (1 + c⁻¹) * (1 + c * l ^ 2) := by
      have : (1 + c⁻¹) * (1 + c * l ^ 2) = 1 + c⁻¹ + c * l ^ 2 + l ^ 2 := by field_simp; ring
      rw [this]; nlinarith [inv_pos.2 hc, sq_nonneg l]
    nlinarith [inv_pos.2 hc]
  calc _ ≤ 2 * (1 + l ^ 2) * rexp (-(c * l ^ 2)) := by gcongr
    _ = 2 * ((1 + l ^ 2) * rexp (-(c * l ^ 2))) := by ring
    _ ≤ _ := by gcongr

end MathlibExt.Analysis.Scattering.LaunchCoordCompare3D
