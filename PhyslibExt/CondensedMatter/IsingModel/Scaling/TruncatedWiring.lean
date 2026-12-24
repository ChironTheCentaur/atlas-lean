/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCost

/-!
# Continuous Truncations and the Difference Cost (wiring for the truncation route)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
proof of Lemma `lem:cost`: the slab action is defined by bounded truncations of the block
`B_{j,n}`, removed as the truncation level `L → ∞`. This file supplies the two pieces of that step
that do not depend on the concrete test family:

* `truncC L z = z · L / max L ‖z‖`, a **continuous** truncation (it replaces the indicator
  `1{|h²B| ≤ L}`, so a truncated cylinder block stays a bounded continuous cylinder function, as
  `LawSlab.insertion_mem_halfV` needs), with `‖truncC L z‖ ≤ ‖z‖`, `‖truncC L z‖ ≤ L`, and the
  difference bound `‖truncC L' z - truncC L z‖ ≤ ‖z‖ · 1{‖z‖ > L}` for `L ≤ L'`
  (`norm_truncC_sub_le`);
* `cost_of_polar_sub`: the **difference cost** of rung T2,
  `‖|D_{L'} - D_L|^N [W]‖ ≤ C_W M^N`, from `cost_of_polar` applied to `b_{L'} - b_L`
  (via `truncSlab_sub`), with the domination and eq.(polar) hypothesis for the difference.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SlabInsertion

open MeasureTheory ENNReal UniformSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.OddOrder (slabAbs)
open scoped ComplexConjugate

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ## A continuous truncation of complex numbers -/

/-- The continuous truncation `z ↦ z · L / max L ‖z‖` at level `L > 0`. -/
noncomputable def truncC (L : ℝ) (z : ℂ) : ℂ := z * ((L / max L ‖z‖ : ℝ) : ℂ)

theorem continuous_truncC {L : ℝ} (hL : 0 < L) : Continuous (truncC L) := by
  unfold truncC
  refine continuous_id.mul (Complex.continuous_ofReal.comp ?_)
  exact continuous_const.div (continuous_const.max continuous_norm)
    fun z => (lt_of_lt_of_le hL (le_max_left _ _)).ne'

theorem factor_mem {L : ℝ} (hL : 0 < L) (z : ℂ) : 0 ≤ L / max L ‖z‖ ∧ L / max L ‖z‖ ≤ 1 :=
  ⟨div_nonneg hL.le (hL.le.trans (le_max_left _ _)),
    (div_le_one (lt_of_lt_of_le hL (le_max_left _ _))).2 (le_max_left _ _)⟩

theorem norm_truncC_le {L : ℝ} (hL : 0 < L) (z : ℂ) : ‖truncC L z‖ ≤ ‖z‖ := by
  rw [truncC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_mem hL z).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (factor_mem hL z).2

theorem norm_truncC_le_level {L : ℝ} (hL : 0 < L) (z : ℂ) : ‖truncC L z‖ ≤ L := by
  rw [truncC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_mem hL z).1,
    mul_div_assoc', div_le_iff₀ (lt_of_lt_of_le hL (le_max_left _ _)), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hL.le

theorem truncC_of_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ L) : truncC L z = z := by
  rw [truncC, max_eq_left hz, div_self hL.ne', Complex.ofReal_one, mul_one]

/-- **The truncation difference**: `‖truncC L' z - truncC L z‖ ≤ ‖z‖ · 1{‖z‖ > L}` for `L ≤ L'`. -/
theorem norm_truncC_sub_le {L L' : ℝ} (hL : 0 < L) (hLL : L ≤ L') (z : ℂ) :
    ‖truncC L' z - truncC L z‖ ≤ if L < ‖z‖ then ‖z‖ else 0 := by
  split_ifs with h
  · rw [truncC, truncC, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have h1 := factor_mem (hL.trans_le hLL) z
    have h2 := factor_mem hL z
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [truncC_of_le hL (not_lt.1 h), truncC_of_le (hL.trans_le hLL) ((not_lt.1 h).trans hLL),
      sub_self, norm_zero]

/-! ## The difference cost -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The difference cost of rung T2**: for two truncation levels with insertions `b₁, b₂`
(reflected conjugates `b₁', b₂'`), if `b₁ - b₂` is dominated by `β` (in the route
`β = B 1{‖B‖ > L}`), `‖|D₁ - D₂|^N [W]‖ ≤ C_W M^N` under the eq.(polar) hypothesis for `β`. -/
theorem cost_of_polar_sub (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ)
    {V : Submodule ℂ (Lp ℂ 2 μ)}
    [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
    (b₁ b₁' b₂ b₂' : Lp ℂ ∞ μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ) (hV₁ : ∀ C ∈ V, insertion b₁ τ hτ C ∈ V)
    (hV₁' : ∀ C ∈ V, insertion b₁' τ' hτ' C ∈ V)
    (hadj₁ : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b₁ τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b₁' τ' hτ' C⟫)
    (hV₂ : ∀ C ∈ V, insertion b₂ τ hτ C ∈ V) (hV₂' : ∀ C ∈ V, insertion b₂' τ' hτ' C ∈ V)
    (hadj₂ : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion b₂ τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion b₂' τ' hτ' C⟫)
    (β β' : Ω → ℂ) (hb : ∀ᵐ ω ∂μ, ‖(b₁ - b₂ : Lp ℂ ∞ μ) ω‖ ≤ ‖β ω‖)
    (hb' : ∀ᵐ ω ∂μ, ‖(b₁' - b₂' : Lp ℂ ∞ μ) ω‖ ≤ ‖β' ω‖)
    (N : ℕ) {M CW : ℝ} (hM : 0 ≤ M) (hCW : 0 ≤ CW)
    (hpolar : MemLp (chainProd β β' τ τ' N) 2 μ ∧
      eLpNorm (chainProd β β' τ τ' N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N)))
    (W : OSVec (reflL2 Θ hΘ) V) (hW : MemLp (W.vec : Ω → ℂ) 4 μ ∧
      eLpNorm (W.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal CW) :
    ‖((slabAbs (truncSlab Θ hΘ b₁ b₁' τ τ' hτ hτ' hV₁ hV₁' hadj₁ -
        truncSlab Θ hΘ b₂ b₂' τ τ' hτ hτ' hV₂ hV₂' hadj₂)) ^ N :
        Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V))
      (W : Completion (OSVec (reflL2 Θ hΘ) V))‖ ≤ CW * M ^ N := by
  have hV : ∀ C ∈ V, insertion (b₁ - b₂) τ hτ C ∈ V := fun C hC => by
    rw [insertion_sub, sub_apply]
    exact V.sub_mem (hV₁ C hC) (hV₂ C hC)
  have hV' : ∀ C ∈ V, insertion (b₁' - b₂') τ' hτ' C ∈ V := fun C hC => by
    rw [insertion_sub, sub_apply]
    exact V.sub_mem (hV₁' C hC) (hV₂' C hC)
  have hadj : ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion (b₁ - b₂) τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (b₁' - b₂') τ' hτ' C⟫ := fun A hA C hC => by
    rw [insertion_sub, insertion_sub, sub_apply,
      sub_apply, map_sub, inner_sub_left, inner_sub_right,
      hadj₁ A hA C hC, hadj₂ A hA C hC]
  rw [← truncSlab_sub Θ hΘ b₁ b₁' b₂ b₂' τ τ' hτ hτ' hV₁ hV₁' hadj₁ hV₂ hV₂' hadj₂ hV hV' hadj]
  exact cost_of_polar Θ hΘ (b₁ - b₂) (b₁' - b₂') τ τ' hτ hτ' hV hV' hadj β β' hb hb' N hM hCW
    hpolar W hW

end StatMech.Ising.Scaling.SlabInsertion
