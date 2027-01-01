/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-!
# Input 5 of the 5d headline from per-box bounds (tensor rigidity, kernel-free half)

The 5d headline (`LocalInjectivityWired3D.localInjectivity_five`) takes `NormalUpperBound K Bx Nt`
(input 4) and `HZero K Bx` (input 5) about a box system `Bx` (`LocalInjectivity3D.BoxSystem`). Both
are sums over an arbitrary, in general infinite, Whitney cover, in `ℝ≥0∞`. Their producers prove
per-box bounds: #1713's `NormalUpperBound3D.normal_upper_assembly` bounds the finite sums
`Σ_{j ∈ s} ‖φ_j N u‖²_{H¹_{F,j}}`, and #1714/#1729's H-zero bounds one box at a time
(`‖φ_j h‖_{(H¹_{F,j})*} ≤ ‖φ_j h‖_{L²}/F`, `DivL2Extension3D.hm1Meas_le`), with the overlap of the
cover bounding `Σ_j ‖φ_j h‖²_{L²}`. This file proves the two class-level inputs from those shapes:

* `h1Box_le_of_finite`: if every finite partial sum of `B.h1 j (B.cut j g) ^ 2` is `≤ C² a²`, then
  `B.h1Box g ≤ C a`, over any index type.
  (The abstract step input 4 needs from `normal_upper_assembly`'s finite sums; the class-level
  wrapper is held until the lateral-cut and geodesic-family rulings fix `NormalUpperBound`'s form.)
* `hm1Box_le_of_boxes`: `hm1 j (cutW j g) ≤ a j / F` for every box and `Σ_j a_j² ≤ Λ b²` give
  `B.hm1Box g ≤ (√Λ / F) b`.
* `hZero_of_boxes`: `HZero K Bx` from `HZeroBoxes K Bx` (per-box H-zero plus the overlap sum).

What this file does NOT do (priced in `t3-scat-4f/5d/INPUT_INSTANCES.md`): it does not build the
true box system `Bx` (the cover of the chart region, the transports to the box charts, `div` and
`one` with `compat`), and it proves none of the per-box bounds. The kernel factor bounds inside
`normal_upper_assembly`'s inputs (frozen part, tail, far part) belong to "Assemble kernel factor
bounds for tensor rigidity". No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.HeadlineInputReductions3D

open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-! ## Abstract box-norm lemmas -/

section Abstract

variable {ι V W : Type*} (B : BoxNorms ι V W)

/-- `x ^ (1/2)` of a square in `ℝ≥0∞`. -/
lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `ofReal` of a square of a nonnegative real. -/
lemma ofReal_sq {t : ℝ} (ht : 0 ≤ t) : ENNReal.ofReal (t ^ 2) = ENNReal.ofReal t ^ 2 := by
  rw [ENNReal.ofReal_pow ht]

/-- **Finite partial sums bound the box norm.** Over any index type, if every finite partial sum
of `‖φ_j g‖²_{H¹_{F,j}}` is at most `C² a²`, then `‖g‖_{H¹_box} ≤ C a`. -/
theorem h1Box_le_of_finite {g : V} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hfin : ∀ s : Finset ι, ∑ j ∈ s, B.h1 j (B.cut j g) ^ 2 ≤ C ^ 2 * a ^ 2) :
    B.h1Box g ≤ ENNReal.ofReal C * ENNReal.ofReal a := by
  have hsq : B.h1BoxSq g ≤ (ENNReal.ofReal C * ENNReal.ofReal a) ^ 2 := by
    unfold BoxNorms.h1BoxSq
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have h0 : ∀ j ∈ s, 0 ≤ B.h1 j (B.cut j g) ^ 2 := fun j _ => sq_nonneg _
    calc ∑ j ∈ s, ENNReal.ofReal (B.h1 j (B.cut j g)) ^ 2
        = ∑ j ∈ s, ENNReal.ofReal (B.h1 j (B.cut j g) ^ 2) :=
          Finset.sum_congr rfl fun j _ => (ofReal_sq (B.h1_nonneg _ _)).symm
      _ = ENNReal.ofReal (∑ j ∈ s, B.h1 j (B.cut j g) ^ 2) := (ENNReal.ofReal_sum_of_nonneg h0).symm
      _ ≤ ENNReal.ofReal (C ^ 2 * a ^ 2) := ENNReal.ofReal_le_ofReal (hfin s)
      _ = (ENNReal.ofReal C * ENNReal.ofReal a) ^ 2 := by
          rw [← mul_pow, ← ENNReal.ofReal_mul hC, ← ofReal_sq (mul_nonneg hC ha), mul_pow]
  calc B.h1Box g = B.h1BoxSq g ^ (1 / 2 : ℝ) := rfl
    _ ≤ ((ENNReal.ofReal C * ENNReal.ofReal a) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ENNReal.ofReal C * ENNReal.ofReal a := rpow_half_sq _

/-- **Per-box H-zero plus overlap bound the dual box norm.** If `‖φ_j g‖_{(H¹_{F,j})*} ≤ a_j / F`
on every box and `Σ_j a_j² ≤ Λ b²`, then `‖g‖_{H⁻¹_box} ≤ (√Λ / F) b`. -/
theorem hm1Box_le_of_boxes {g : W} {F Λ b : ℝ} (hF : 0 < F) (hΛ : 0 ≤ Λ)
    (a : ι → ℝ) (hbox : ∀ j, B.hm1 j (B.cutW j g) ≤ a j / F)
    (hovl : ∑' j, ENNReal.ofReal (a j) ^ 2 ≤ ENNReal.ofReal Λ * ENNReal.ofReal b ^ 2) :
    B.hm1Box g ≤ ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal b := by
  have hsq : B.hm1BoxSq g ≤ (ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal b) ^ 2 := by
    unfold BoxNorms.hm1BoxSq
    calc ∑' j, ENNReal.ofReal (B.hm1 j (B.cutW j g)) ^ 2
        ≤ ∑' j, (ENNReal.ofReal (1 / F) * ENNReal.ofReal (a j)) ^ 2 := by
          refine Summable.tsum_le_tsum (fun j => ?_) CompleteLattice.summable
            CompleteLattice.summable
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
          exact ENNReal.ofReal_le_ofReal (hbox j)
      _ = ENNReal.ofReal (1 / F) ^ 2 * ∑' j, ENNReal.ofReal (a j) ^ 2 := by
          rw [← ENNReal.tsum_mul_left]; simp only [mul_pow]
      _ ≤ ENNReal.ofReal (1 / F) ^ 2 * (ENNReal.ofReal Λ * ENNReal.ofReal b ^ 2) := by gcongr
      _ = (ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal b) ^ 2 := by
          have e : ENNReal.ofReal Λ = ENNReal.ofReal (Real.sqrt Λ) ^ 2 := by
            rw [← ofReal_sq (Real.sqrt_nonneg _), Real.sq_sqrt hΛ]
          have e2 : ENNReal.ofReal (Real.sqrt Λ / F) =
              ENNReal.ofReal (Real.sqrt Λ) * ENNReal.ofReal (1 / F) := by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_one_div]
          rw [e, e2]
          ring
  calc B.hm1Box g = B.hm1BoxSq g ^ (1 / 2 : ℝ) := rfl
    _ ≤ ((ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal b) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt Λ / F) * ENNReal.ofReal b := rpow_half_sq _

end Abstract

/-! ## Input 5 -/

/-- **`HZeroBoxes K Bx`**: H-zero box by box plus the overlap of the cover, in the W1 order. For
every `L²` one-form `h` there are weights `a_j` with `‖(one h)_j‖_{(H¹_{F,j})*} ≤ a_j / F`
(per-box H-zero: `a_j = ‖φ_j T_j h‖_{L²(box j)}` and #1729's `hm1Meas_le`) and
`Σ_j a_j² ≤ Λ ‖h‖²` (the overlap `Σ_j φ_j² ≤ Λ` times the measure comparison of `μ_r` with box
`j`'s Lebesgue measure). Kernel-free. -/
def HZeroBoxes (K : ChartClass) (Bx : BoxSystem K) : Prop :=
  ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ h : c.ch.L2F1 K.r, ∃ a : (Bx c F).ι → ℝ,
      (∀ j, (Bx c F).B.hm1 j ((Bx c F).B.cutW j ((Bx c F).one h)) ≤ a j / F) ∧
      ∑' j, ENNReal.ofReal (a j) ^ 2 ≤ ENNReal.ofReal Λ * ENNReal.ofReal ‖h‖ ^ 2

/-- **Input 5 from per-box H-zero and the overlap.** -/
theorem hZero_of_boxes {K : ChartClass} {Bx : BoxSystem K} (h : HZeroBoxes K Bx) : HZero K Bx := by
  obtain ⟨F₀, hF₀0, hF⟩ := h
  refine ⟨F₀, fun F hF₀ => ?_⟩
  obtain ⟨η₁, hη₁, Λ, hΛ, hc⟩ := hF F hF₀
  refine ⟨η₁, hη₁, Λ, fun c hcη h => ?_⟩
  obtain ⟨a, hbox, hovl⟩ := hc c hcη h
  exact hm1Box_le_of_boxes _ (hF₀0.trans_le hF₀) hΛ a hbox hovl

end MathlibExt.Analysis.Scattering.HeadlineInputReductions3D
