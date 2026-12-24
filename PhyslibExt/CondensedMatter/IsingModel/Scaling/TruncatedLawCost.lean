/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedWiring
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors

/-!
# The Truncation Route's Costs for Both Estimates (rung SR2, Qiu `lem:cost`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, proof of `lem:cost`: the slab operator of a block `B` is approximated by the slab
operators `D_L` of the truncated blocks, and "the differences cost `M` times a factor that goes to
zero" (the tail `B 1{|B| > L}` has small `L^p` norms). This file packages the two cost bounds of
that route, for a whole family of blocks, in one shape that serves both eq. `(one)` (rung T2,
`OddOrder.uniformCauchySeqOn_of_truncations`, weight `fourierWeight`) and eq. `(two)`
(`TruncatedEvenCharts.eq_two_of_truncations_qiu`, weight `(1 + |q|₁)^{-4}` of `CostRealInput`).

* `truncLp B L`: the continuous truncation `truncC (L + 1) ∘ B` of a measurable block, as an
  element of `L^∞`; `tail B L = B 1{|B| > L + 1}` dominates the differences
  (`ae_norm_truncLp_sub_le`).
* `truncBlockSlab`: the slab operator `D_L` of the truncated block (`SlabInsertion.truncSlab`).
* `norm_truncBlockSlab_cost` (S-cost per level, from `cost_of_polar`) and
  `norm_truncBlockSlab_sub_cost` (the difference cost, from `cost_of_polar_sub`):
  `‖|D_L|^N W‖ ≤ C_W M^N` and `‖|D_{L'} - D_L|^N W‖ ≤ C_W (M δ_L)^N` for `L ≤ L'`, with
  eq. `(polar)` for the block (`hpolar`) and for its tail at level `L` with `M δ_L` (`hpolarTail`).
* `WeightedCost D W a N M C₁ w`: the real-axis cost with any weight `w`;
  `costRealInput_iff_weightedCost` (eq. `(two)`), and the T2 `hcost` of eq. `(one)` is
  `WeightedCost` with `w = fourierWeight`.
* `weightedCost_trunc`, `weightedCost_trunc_sub` (**SR2**): both costs for every block index `n`,
  every truncation level, every coefficient `q` and every real `|x| ≤ a`, when the coefficient
  vectors on the real axis are local vectors with `‖W_q(x)‖₄ ≤ C₁ w_q`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedLawCost

open MeasureTheory ENNReal UniformSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Truncated blocks -/

/-- The truncation level of index `L`: `L + 1 > 0`. -/
def lev (L : ℕ) : ℝ := L + 1

theorem lev_pos (L : ℕ) : 0 < lev L := by unfold lev; positivity

theorem lev_mono {L L' : ℕ} (h : L ≤ L') : lev L ≤ lev L' := by
  unfold lev; exact_mod_cast Nat.add_le_add_right h 1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The truncated block `truncC (L + 1) ∘ B` as an element of `L^∞` (bounded by `L + 1`). -/
noncomputable def truncLp (B : Ω → ℂ) (hB : AEStronglyMeasurable B μ) (L : ℕ) : Lp ℂ ∞ μ :=
  (memLp_top_of_bound ((continuous_truncC (lev_pos L)).comp_aestronglyMeasurable hB) (lev L)
    (ae_of_all _ fun ω => norm_truncC_le_level (lev_pos L) (B ω))).toLp _

theorem coeFn_truncLp (B : Ω → ℂ) (hB : AEStronglyMeasurable B μ) (L : ℕ) :
    truncLp B hB L =ᵐ[μ] fun ω => truncC (lev L) (B ω) :=
  MemLp.coeFn_toLp _

/-- The tail `B 1{|B| > L + 1}` above the truncation level. -/
noncomputable def tail (B : Ω → ℂ) (L : ℕ) (ω : Ω) : ℂ := if lev L < ‖B ω‖ then B ω else 0

theorem ae_norm_truncLp_le (B : Ω → ℂ) (hB : AEStronglyMeasurable B μ) (L : ℕ) :
    ∀ᵐ ω ∂μ, ‖truncLp B hB L ω‖ ≤ ‖B ω‖ := by
  filter_upwards [coeFn_truncLp B hB L] with ω h
  rw [h]; exact norm_truncC_le (lev_pos L) _

/-- **The tail dominates the truncation differences**: `|b_{L'} - b_L| ≤ |B| 1{|B| > L + 1}`. -/
theorem ae_norm_truncLp_sub_le (B : Ω → ℂ) (hB : AEStronglyMeasurable B μ) {L L' : ℕ}
    (hLL : L ≤ L') :
    ∀ᵐ ω ∂μ, ‖(truncLp B hB L' - truncLp B hB L : Lp ℂ ∞ μ) ω‖ ≤ ‖tail B L ω‖ := by
  filter_upwards [Lp.coeFn_sub (truncLp B hB L') (truncLp B hB L), coeFn_truncLp B hB L',
    coeFn_truncLp B hB L] with ω h h1 h2
  rw [h, Pi.sub_apply, h1, h2]
  refine (norm_truncC_sub_le (lev_pos L) (lev_mono hLL) (B ω)).trans_eq ?_
  unfold tail
  split_ifs <;> simp

/-! ### The slab operators of the truncated blocks and their costs -/

variable (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **The slab operator `D_L` of the truncated block** (Qiu, proof of `lem:cost`): the block `B`
and its reflected conjugate `B'` truncated at level `L + 1`, inserted along `τ, τ'`. -/
noncomputable def truncBlockSlab (B B' : Ω → ℂ) (hB : AEStronglyMeasurable B μ)
    (hB' : AEStronglyMeasurable B' μ) (τ τ' : Ω → Ω) (hτ : MeasurePreserving τ μ μ)
    (hτ' : MeasurePreserving τ' μ μ)
    (hV : ∀ L, ∀ C ∈ V, insertion (truncLp B hB L) τ hτ C ∈ V)
    (hV' : ∀ L, ∀ C ∈ V, insertion (truncLp B' hB' L) τ' hτ' C ∈ V)
    (hadj : ∀ L, ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion (truncLp B hB L) τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (truncLp B' hB' L) τ' hτ' C⟫) (L : ℕ) :
    Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V) :=
  truncSlab Θ hΘ (truncLp B hB L) (truncLp B' hB' L) τ τ' hτ hτ' (hV L) (hV' L) (hadj L)

variable {Θ hΘ}

/-- **S-cost per truncation level** (Qiu `lem:cost`, real-axis step): eq. `(polar)` for the
untruncated block gives `‖|D_L|^N W‖ ≤ C_W M^N` at every level. -/
theorem norm_truncBlockSlab_cost {B B' : Ω → ℂ} {hB : AEStronglyMeasurable B μ}
    {hB' : AEStronglyMeasurable B' μ} {τ τ' : Ω → Ω} {hτ : MeasurePreserving τ μ μ}
    {hτ' : MeasurePreserving τ' μ μ}
    {hV : ∀ L, ∀ C ∈ V, insertion (truncLp B hB L) τ hτ C ∈ V}
    {hV' : ∀ L, ∀ C ∈ V, insertion (truncLp B' hB' L) τ' hτ' C ∈ V}
    {hadj : ∀ L, ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion (truncLp B hB L) τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (truncLp B' hB' L) τ' hτ' C⟫}
    (N : ℕ) {M CW : ℝ} (hM : 0 ≤ M) (hCW : 0 ≤ CW)
    (hpolar : MemLp (chainProd B B' τ τ' N) 2 μ ∧
      eLpNorm (chainProd B B' τ τ' N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N)))
    (W : OSVec (reflL2 Θ hΘ) V) (hW : MemLp (W.vec : Ω → ℂ) 4 μ ∧
      eLpNorm (W.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal CW) (L : ℕ) :
    ‖((slabAbs (truncBlockSlab Θ hΘ B B' hB hB' τ τ' hτ hτ' hV hV' hadj L)) ^ N :
        Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V))
      (W : Completion (OSVec (reflL2 Θ hΘ) V))‖ ≤ CW * M ^ N :=
  cost_of_polar Θ hΘ _ _ τ τ' hτ hτ' (hV L) (hV' L) (hadj L) B B'
    (ae_norm_truncLp_le B hB L) (ae_norm_truncLp_le B' hB' L) N hM hCW hpolar W hW

/-- **The difference cost** (Qiu, proof of `lem:cost`; rung T2): eq. `(polar)` for the tails at
level `L` with cost `M δ_L` gives `‖|D_{L'} - D_L|^N W‖ ≤ C_W (M δ_L)^N` for `L ≤ L'`. -/
theorem norm_truncBlockSlab_sub_cost {B B' : Ω → ℂ} {hB : AEStronglyMeasurable B μ}
    {hB' : AEStronglyMeasurable B' μ} {τ τ' : Ω → Ω} {hτ : MeasurePreserving τ μ μ}
    {hτ' : MeasurePreserving τ' μ μ}
    {hV : ∀ L, ∀ C ∈ V, insertion (truncLp B hB L) τ hτ C ∈ V}
    {hV' : ∀ L, ∀ C ∈ V, insertion (truncLp B' hB' L) τ' hτ' C ∈ V}
    {hadj : ∀ L, ∀ A ∈ V, ∀ C ∈ V, ⟪reflL2 Θ hΘ (insertion (truncLp B hB L) τ hτ A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (truncLp B' hB' L) τ' hτ' C⟫}
    (N : ℕ) {M δ CW : ℝ} (hM : 0 ≤ M * δ) (hCW : 0 ≤ CW) {L L' : ℕ} (hLL : L ≤ L')
    (hpolarTail : MemLp (chainProd (tail B L) (tail B' L) τ τ' N) 2 μ ∧
      eLpNorm (chainProd (tail B L) (tail B' L) τ τ' N) 2 μ ≤
        ENNReal.ofReal ((M * δ) ^ (2 * N)))
    (W : OSVec (reflL2 Θ hΘ) V) (hW : MemLp (W.vec : Ω → ℂ) 4 μ ∧
      eLpNorm (W.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal CW) :
    ‖((slabAbs (truncBlockSlab Θ hΘ B B' hB hB' τ τ' hτ hτ' hV hV' hadj L' -
        truncBlockSlab Θ hΘ B B' hB hB' τ τ' hτ hτ' hV hV' hadj L)) ^ N :
        Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V))
      (W : Completion (OSVec (reflL2 Θ hΘ) V))‖ ≤ CW * (M * δ) ^ N :=
  cost_of_polar_sub Θ hΘ _ _ _ _ τ τ' hτ hτ' (hV L') (hV' L') (hadj L') (hV L) (hV' L) (hadj L)
    (tail B L) (tail B' L) (ae_norm_truncLp_sub_le B hB hLL) (ae_norm_truncLp_sub_le B' hB' hLL)
    N hM hCW hpolarTail W hW

/-! ### The real-axis cost with any weight (both estimates) -/

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The real-axis cost with a weight `w`**: `‖|D_n|^N W_q(x)‖ ≤ C₁ w_q M^N` for `|x| ≤ a`.
Eq. `(two)` uses `w_q = (1 + |q|₁)^{-4}` (`CostRealInput`), eq. `(one)` uses `fourierWeight`
(the `hcost` of `OddOrder.uniformCauchySeqOn_of_truncations`). -/
def WeightedCost (D : ℤ × ℤ → E →L[ℂ] E) (Wc : ℤ × ℤ → ℂ → E) (a : ℝ) (N : ℕ) (M C₁ : ℝ)
    (w : ℤ × ℤ → ℝ) : Prop :=
  ∀ n q, ∀ x : ℝ, |x| ≤ a → ‖((slabAbs (D n)) ^ N : E →L[ℂ] E) (Wc q x)‖ ≤ C₁ * w q * M ^ N

/-- `CostRealInput` is `WeightedCost` with the weight `(1 + |q|₁)^{-4}`. -/
theorem costRealInput_iff_weightedCost (D : ℤ × ℤ → E →L[ℂ] E) (Wc : ℤ × ℤ → ℂ → E) (a : ℝ)
    (N : ℕ) (M C₁ : ℝ) :
    CostRealInput D Wc a N M C₁ ↔
      WeightedCost D Wc a N M C₁ (fun q => ((1 + (|(q.1 : ℝ)| + |(q.2 : ℝ)|)) ^ 4)⁻¹) :=
  Iff.rfl

end Weighted

variable (Θ hΘ) in
/-- The slab operators of a family of truncated blocks `B_n` (reflected conjugates `B'_n`,
insertion maps `τ_n, τ'_n`) at level `L`, as the family `n ↦ D_{n,L}` of `WeightedCost`. -/
noncomputable def truncFamily (B B' : ℤ × ℤ → Ω → ℂ) (hB : ∀ n, AEStronglyMeasurable (B n) μ)
    (hB' : ∀ n, AEStronglyMeasurable (B' n) μ) (τ τ' : ℤ × ℤ → Ω → Ω)
    (hτ : ∀ n, MeasurePreserving (τ n) μ μ) (hτ' : ∀ n, MeasurePreserving (τ' n) μ μ)
    (hV : ∀ n L, ∀ C ∈ V, insertion (truncLp (B n) (hB n) L) (τ n) (hτ n) C ∈ V)
    (hV' : ∀ n L, ∀ C ∈ V, insertion (truncLp (B' n) (hB' n) L) (τ' n) (hτ' n) C ∈ V)
    (hadj : ∀ n L, ∀ A ∈ V, ∀ C ∈ V,
      ⟪reflL2 Θ hΘ (insertion (truncLp (B n) (hB n) L) (τ n) (hτ n) A), C⟫ =
        ⟪reflL2 Θ hΘ A, insertion (truncLp (B' n) (hB' n) L) (τ' n) (hτ' n) C⟫) (L : ℕ)
    (n : ℤ × ℤ) :
    Completion (OSVec (reflL2 Θ hΘ) V) →L[ℂ] Completion (OSVec (reflL2 Θ hΘ) V) :=
  truncBlockSlab Θ hΘ (B n) (B' n) (hB n) (hB' n) (τ n) (τ' n) (hτ n) (hτ' n) (hV n) (hV' n)
    (hadj n) L

section Family

variable {B B' : ℤ × ℤ → Ω → ℂ} {hB : ∀ n, AEStronglyMeasurable (B n) μ}
  {hB' : ∀ n, AEStronglyMeasurable (B' n) μ} {τ τ' : ℤ × ℤ → Ω → Ω}
  {hτ : ∀ n, MeasurePreserving (τ n) μ μ} {hτ' : ∀ n, MeasurePreserving (τ' n) μ μ}
  {hV : ∀ n L, ∀ C ∈ V, insertion (truncLp (B n) (hB n) L) (τ n) (hτ n) C ∈ V}
  {hV' : ∀ n L, ∀ C ∈ V, insertion (truncLp (B' n) (hB' n) L) (τ' n) (hτ' n) C ∈ V}
  {hadj : ∀ n L, ∀ A ∈ V, ∀ C ∈ V,
    ⟪reflL2 Θ hΘ (insertion (truncLp (B n) (hB n) L) (τ n) (hτ n) A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (truncLp (B' n) (hB' n) L) (τ' n) (hτ' n) C⟫}

/-- **SR2, per level** (S-cost for every block, level, coefficient and real point): if the
coefficient vectors on the real chart are local vectors `W_q(x) = [w_{q,x}]` with
`‖w_{q,x}‖₄ ≤ C₁ w_q`, eq. `(polar)` for every block gives `WeightedCost` at cost `M`. -/
theorem weightedCost_trunc (N : ℕ) {M C₁ a : ℝ} (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁)
    {w : ℤ × ℤ → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hpolar : ∀ n, MemLp (chainProd (B n) (B' n) (τ n) (τ' n) N) 2 μ ∧
      eLpNorm (chainProd (B n) (B' n) (τ n) (τ' n) N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N)))
    (Wc : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
    (Wl : ℤ × ℤ → ℝ → OSVec (reflL2 Θ hΘ) V)
    (hWl : ∀ q, ∀ x : ℝ, |x| ≤ a → Wc q x = (Wl q x : Completion (OSVec (reflL2 Θ hΘ) V)))
    (hW4 : ∀ q, ∀ x : ℝ, |x| ≤ a → MemLp ((Wl q x).vec : Ω → ℂ) 4 μ ∧
      eLpNorm ((Wl q x).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁ * w q)) (L : ℕ) :
    WeightedCost (truncFamily Θ hΘ B B' hB hB' τ τ' hτ hτ' hV hV' hadj L) Wc a N M C₁ w :=
  fun n q x hx => by
    rw [hWl q x hx]
    exact norm_truncBlockSlab_cost N hM (mul_nonneg hC₁ (hw q)) (hpolar n) (Wl q x) (hW4 q x hx) L

/-- **SR2, differences** (the `hcost` of T2 for eq. `(one)` with `w = fourierWeight`, and the
difference hypotheses of `TruncatedEvenCharts.eq_two_of_truncations_qiu` with the `CostRealInput`
weight): eq. `(polar)` for the tails `B_n 1{|B_n| > L + 1}` at cost `M δ_L` gives
`WeightedCost (D_{L'} - D_L)` at cost `M δ_L` for `L ≤ L'`. -/
theorem weightedCost_trunc_sub (N : ℕ) {M C₁ a : ℝ} {δ : ℕ → ℝ} (hM : ∀ L, 0 ≤ M * δ L)
    (hC₁ : 0 ≤ C₁) {w : ℤ × ℤ → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hpolarTail : ∀ n L, MemLp (chainProd (tail (B n) L) (tail (B' n) L) (τ n) (τ' n) N) 2 μ ∧
      eLpNorm (chainProd (tail (B n) L) (tail (B' n) L) (τ n) (τ' n) N) 2 μ ≤
        ENNReal.ofReal ((M * δ L) ^ (2 * N)))
    (Wc : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
    (Wl : ℤ × ℤ → ℝ → OSVec (reflL2 Θ hΘ) V)
    (hWl : ∀ q, ∀ x : ℝ, |x| ≤ a → Wc q x = (Wl q x : Completion (OSVec (reflL2 Θ hΘ) V)))
    (hW4 : ∀ q, ∀ x : ℝ, |x| ≤ a → MemLp ((Wl q x).vec : Ω → ℂ) 4 μ ∧
      eLpNorm ((Wl q x).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁ * w q)) {L L' : ℕ}
    (hLL : L ≤ L') :
    WeightedCost (fun n => truncFamily Θ hΘ B B' hB hB' τ τ' hτ hτ' hV hV' hadj L' n -
      truncFamily Θ hΘ B B' hB hB' τ τ' hτ hτ' hV hV' hadj L n) Wc a N (M * δ L) C₁ w :=
  fun n q x hx => by
    rw [hWl q x hx]
    exact norm_truncBlockSlab_sub_cost N (hM L) (mul_nonneg hC₁ (hw q)) hLL (hpolarTail n L)
      (Wl q x) (hW4 q x hx)

end Family

end StatMech.Ising.Scaling.TruncatedLawCost
