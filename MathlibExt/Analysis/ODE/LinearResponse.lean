/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-order response of an ODE to a small forcing

Let `y' = F(y)` and `ŷ' = F(ŷ) + G(t)` start at the same point, and let `z` solve the linearized
equation `z' = DF(y) z + G₀(t)`, `z(0) = 0`. If `G` is close to `δ • G₀`, then `ŷ - y` is `δ • z`
up to a quadratic error:

`‖ŷ t - y t - δ • z t‖ ≤ gronwallBound 0 L (L₂ D² + η) t`,

where `L` bounds `DF`, `L₂` is a Lipschitz constant of `DF`, `D` bounds `‖ŷ - y‖` and `η` bounds
`‖G - δ • G₀‖`. This is the trajectory step of boundary jet determination (BR2 rung J): two metrics
agreeing to order `k - 1` at the boundary give rescaled geodesic systems that differ by a forcing
of size `δ = λ^{2k-2}`, and the linear response `z` carries the leading term of the return-time
difference.

## Main results

* `norm_sub_sub_smul_le_gronwallBound`: the estimate above, on any convex set `S` containing both
  trajectories, with one-sided derivatives on `[0, T)`.
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE.LinearResponse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor bound from a Lipschitz derivative, on a convex set:
`‖F b - F a - DF a (b - a)‖ ≤ L₂ ‖b - a‖²`. -/
theorem norm_sub_sub_fderiv_le {F : E → E} {DF : E → E →L[ℝ] E} {S : Set E} (hS : Convex ℝ S)
    (hF : ∀ x ∈ S, HasFDerivWithinAt F (DF x) S x) {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hDF₂ : ∀ x ∈ S, ∀ x' ∈ S, ‖DF x - DF x'‖ ≤ L₂ * ‖x - x'‖) {a b : E} (ha : a ∈ S)
    (hb : b ∈ S) : ‖F b - F a - DF a (b - a)‖ ≤ L₂ * ‖b - a‖ ^ 2 := by
  set φ : E → E := fun x => F x - DF a x with hφ
  have hseg : segment ℝ a b ⊆ S := hS.segment_subset ha hb
  have hφd : ∀ x ∈ segment ℝ a b, HasFDerivWithinAt φ (DF x - DF a) (segment ℝ a b) x := by
    intro x hx
    exact ((hF x (hseg hx)).mono hseg).sub (DF a).hasFDerivWithinAt
  have hbound : ∀ x ∈ segment ℝ a b, ‖DF x - DF a‖ ≤ L₂ * ‖b - a‖ := by
    intro x hx
    refine (hDF₂ x (hseg hx) a ha).trans (mul_le_mul_of_nonneg_left ?_ hL₂)
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := (segment_eq_image' ℝ a b) ▸ hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ1
  have key := (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le hφd hbound
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have hrw : φ b - φ a = F b - F a - DF a (b - a) := by
    simp only [hφ, map_sub]; abel
  rw [hrw] at key
  calc ‖F b - F a - DF a (b - a)‖ ≤ L₂ * ‖b - a‖ * ‖b - a‖ := key
    _ = L₂ * ‖b - a‖ ^ 2 := by ring

/-- **First-order response.** With `y' = F y`, `ŷ' = F ŷ + G`, `z' = DF(y) z + G₀`, `ŷ 0 = y 0`,
`z 0 = 0`, both trajectories in a convex `S` where `‖DF‖ ≤ L` and `DF` is `L₂`-Lipschitz,
`‖ŷ - y‖ ≤ D` and `‖G - δ • G₀‖ ≤ η`: `‖ŷ - y - δ • z‖ ≤ gronwallBound 0 L (L₂ D² + η) t`. -/
theorem norm_sub_sub_smul_le_gronwallBound {F : E → E} {DF : E → E →L[ℝ] E} {S : Set E}
    (hS : Convex ℝ S) (hF : ∀ x ∈ S, HasFDerivWithinAt F (DF x) S x) {L L₂ D δ η T : ℝ}
    (hL₂ : 0 ≤ L₂) (hDF : ∀ x ∈ S, ‖DF x‖ ≤ L)
    (hDF₂ : ∀ x ∈ S, ∀ x' ∈ S, ‖DF x - DF x'‖ ≤ L₂ * ‖x - x'‖)
    {y yh z G G₀ : ℝ → E}
    (hy : ContinuousOn y (Icc 0 T)) (hyh : ContinuousOn yh (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hy' : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (F (y t)) (Ici t) t)
    (hyh' : ∀ t ∈ Ico 0 T, HasDerivWithinAt yh (F (yh t) + G t) (Ici t) t)
    (hz' : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (DF (y t) (z t) + G₀ t) (Ici t) t)
    (h0 : yh 0 = y 0) (hz0 : z 0 = 0)
    (hyS : ∀ t ∈ Icc 0 T, y t ∈ S) (hyhS : ∀ t ∈ Icc 0 T, yh t ∈ S)
    (hD : ∀ t ∈ Icc 0 T, ‖yh t - y t‖ ≤ D) (hG : ∀ t ∈ Ico 0 T, ‖G t - δ • G₀ t‖ ≤ η) :
    ∀ t ∈ Icc 0 T, ‖yh t - y t - δ • z t‖ ≤ gronwallBound 0 L (L₂ * D ^ 2 + η) t := by
  set e : ℝ → E := fun t => yh t - y t - δ • z t with he
  have hec : ContinuousOn e (Icc 0 T) := (hyh.sub hy).sub (hz.const_smul δ)
  have he' : ∀ t ∈ Ico 0 T, HasDerivWithinAt e
      ((F (yh t) + G t) - F (y t) - δ • (DF (y t) (z t) + G₀ t)) (Ici t) t := fun t ht =>
    ((hyh' t ht).sub (hy' t ht)).sub ((hz' t ht).const_smul δ)
  have he0 : ‖e 0‖ ≤ 0 := by simp [he, h0, hz0]
  have hbound : ∀ t ∈ Ico 0 T,
      ‖(F (yh t) + G t) - F (y t) - δ • (DF (y t) (z t) + G₀ t)‖ ≤
        L * ‖e t‖ + (L₂ * D ^ 2 + η) := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hsplit : (F (yh t) + G t) - F (y t) - δ • (DF (y t) (z t) + G₀ t) =
        (F (yh t) - F (y t) - DF (y t) (yh t - y t)) + DF (y t) (e t) + (G t - δ • G₀ t) := by
      simp only [he, map_sub, map_smul, smul_add]; abel
    rw [hsplit]
    have h1 := norm_sub_sub_fderiv_le hS hF hL₂ hDF₂ (hyS t htI) (hyhS t htI)
    have hD' : ‖yh t - y t‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hD t htI) 2
    have h2 : ‖DF (y t) (e t)‖ ≤ L * ‖e t‖ :=
      ((DF (y t)).le_opNorm (e t)).trans
        (mul_le_mul_of_nonneg_right (hDF _ (hyS t htI)) (norm_nonneg _))
    calc _ ≤ ‖F (yh t) - F (y t) - DF (y t) (yh t - y t)‖ + ‖DF (y t) (e t)‖
          + ‖G t - δ • G₀ t‖ := norm_add₃_le
      _ ≤ L₂ * D ^ 2 + L * ‖e t‖ + η := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left hD' hL₂)
          · exact hG t ht
      _ = L * ‖e t‖ + (L₂ * D ^ 2 + η) := by ring
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le hec he' he0 hbound t ht
  simpa [he] using this

end MathlibExt.Analysis.ODE.LinearResponse
