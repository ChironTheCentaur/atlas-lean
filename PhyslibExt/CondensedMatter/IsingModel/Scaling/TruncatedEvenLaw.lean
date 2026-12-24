/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedLawCost
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenCharts

/-!
# Eq. `(two)` Through Truncations with the Costs Discharged (Qiu `sec:two`, `lem:cost`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587).
`TruncatedEvenCharts.eq_two_of_truncations_qiu` asks for `lem:cost` per truncation level and for
the truncation differences. Here the slab actions are the slab operators of truncated blocks on a
reflection space `Completion (OSVec (reflL2 Θ hΘ) V)` (`TruncatedLawCost.truncFamily`), and both
cost hypotheses are discharged by `TruncatedLawCost.weightedCost_trunc` and
`weightedCost_trunc_sub` (rung SR2) from eq. `(polar)` for the blocks and for their tails. Left as
inputs: eq. `(polar)` (`hpolar`, `hpolarTail`), the `L⁴` bounds of the coefficient vectors on the
real chart, and the real-axis limit (S-real).

* `TruncBlocks`: the data of one family of blocks `B_n` (reflected conjugates `B'_n`, insertion
  maps `τ_n, τ'_n`, invariance of the half-space and the adjoint relation at every level).
* `eq_two_of_polar_truncations_qiu`: eq. `(two)` on Qiu's chart with Qiu's kernel.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedEvenLaw

open Complex Set Filter Topology MeasureTheory ENNReal UniformSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.TruncatedLawCost StatMech.Ising.Scaling.TruncatedEvenCharts
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.KernelChart
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.AngleCharts
open scoped Real

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ}
  {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

variable (Θ hΘ V) in
/-- The reflection space `Completion (OSVec (reflL2 Θ hΘ) V)` under its own name, so that the
bilinear pairings `RS →L[ℂ] RS →L[ℂ] ℂ` get their operator norm (instance search fails on the
unfolded completion). -/
def RS : Type _ := Completion (OSVec (reflL2 Θ hΘ) V)

noncomputable instance : NormedAddCommGroup (RS Θ hΘ V) :=
  inferInstanceAs (NormedAddCommGroup (Completion (OSVec (reflL2 Θ hΘ) V)))

noncomputable instance : InnerProductSpace ℂ (RS Θ hΘ V) :=
  inferInstanceAs (InnerProductSpace ℂ (Completion (OSVec (reflL2 Θ hΘ) V)))

instance : CompleteSpace (RS Θ hΘ V) :=
  inferInstanceAs (CompleteSpace (Completion (OSVec (reflL2 Θ hΘ) V)))

variable (Θ hΘ V) in
/-- **One family of blocks** `B_n`, `n ∈ ℤ²` (Qiu eq. `(block)`), with reflected conjugates `B'_n`
and insertion maps `τ_n, τ'_n`: at every truncation level the truncated insertions keep the
half-space `V` and satisfy the adjoint relation (for the law: `LawSlab.insertion_mem_halfV`,
`hadj_law`). -/
structure TruncBlocks where
  B : ℤ × ℤ → Ω → ℂ
  B' : ℤ × ℤ → Ω → ℂ
  hB : ∀ n, AEStronglyMeasurable (B n) μ
  hB' : ∀ n, AEStronglyMeasurable (B' n) μ
  τ : ℤ × ℤ → Ω → Ω
  τ' : ℤ × ℤ → Ω → Ω
  hτ : ∀ n, MeasurePreserving (τ n) μ μ
  hτ' : ∀ n, MeasurePreserving (τ' n) μ μ
  hV : ∀ n L, ∀ C ∈ V, insertion (truncLp (B n) (hB n) L) (τ n) (hτ n) C ∈ V
  hV' : ∀ n L, ∀ C ∈ V, insertion (truncLp (B' n) (hB' n) L) (τ' n) (hτ' n) C ∈ V
  hadj : ∀ n L, ∀ A ∈ V, ∀ C ∈ V,
    ⟪reflL2 Θ hΘ (insertion (truncLp (B n) (hB n) L) (τ n) (hτ n) A), C⟫ =
      ⟪reflL2 Θ hΘ A, insertion (truncLp (B' n) (hB' n) L) (τ' n) (hτ' n) C⟫

/-- The slab actions `n ↦ D_{n,L}` of the truncated blocks at level `L`. -/
noncomputable def TruncBlocks.D (S : TruncBlocks Θ hΘ V) (L : ℕ) (n : ℤ × ℤ) :
    RS Θ hΘ V →L[ℂ] RS Θ hΘ V :=
  truncFamily Θ hΘ S.B S.B' S.hB S.hB' S.τ S.τ' S.hτ S.hτ' S.hV S.hV' S.hadj L n

/-- eq. `(polar)` for every block of the family at exponent `N` and cost `M`. -/
def TruncBlocks.Polar (S : TruncBlocks Θ hΘ V) (N : ℕ) (M : ℝ) : Prop :=
  ∀ n, MemLp (chainProd (S.B n) (S.B' n) (S.τ n) (S.τ' n) N) 2 μ ∧
    eLpNorm (chainProd (S.B n) (S.B' n) (S.τ n) (S.τ' n) N) 2 μ ≤ ENNReal.ofReal (M ^ (2 * N))

/-- eq. `(polar)` for the tails `B_n 1{|B_n| > L + 1}` at exponent `N` and cost `M`. -/
def TruncBlocks.PolarTail (S : TruncBlocks Θ hΘ V) (N L : ℕ) (M : ℝ) : Prop :=
  ∀ n, MemLp (chainProd (tail (S.B n) L) (tail (S.B' n) L) (S.τ n) (S.τ' n) N) 2 μ ∧
    eLpNorm (chainProd (tail (S.B n) L) (tail (S.B' n) L) (S.τ n) (S.τ' n) N) 2 μ ≤
      ENNReal.ofReal (M ^ (2 * N))

/-- The coefficient vectors are local vectors on the real chart with `‖W_q(x)‖₄ ≤ C₁ w_q`,
`w_q = fourierWeight q` (the offset Fourier weight of 2d-5D; until R6b11 this asked for
`(1 + |q|₁)^{-4}`). -/
def RealL4 (Wc : ℤ × ℤ → ℂ → RS Θ hΘ V) (a C₁ : ℝ) : Prop :=
  ∃ Wl : ℤ × ℤ → ℝ → OSVec (reflL2 Θ hΘ) V,
    (∀ q, ∀ x : ℝ, |x| ≤ a → Wc q x = (Wl q x : Completion (OSVec (reflL2 Θ hΘ) V))) ∧
    ∀ q, ∀ x : ℝ, |x| ≤ a → MemLp ((Wl q x).vec : Ω → ℂ) 4 μ ∧
      eLpNorm ((Wl q x).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁ * fourierWeight q)

/-- `CostRealInputW` is `TruncatedLawCost.WeightedCost` with `w = fourierWeight`. -/
theorem costRealInputW_iff_weightedCost (D : ℤ × ℤ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (Wc : ℤ × ℤ → ℂ → RS Θ hΘ V) (a : ℝ) (N : ℕ) (M C₁ : ℝ) :
    CostRealInputW D Wc a N M C₁ ↔ WeightedCost D Wc a N M C₁ fourierWeight :=
  Iff.rfl

theorem costRealInputW_of_polar (S : TruncBlocks Θ hΘ V) {N : ℕ} {M C₁ a : ℝ} (hM : 0 ≤ M)
    (hC₁ : 0 ≤ C₁) (hp : S.Polar N M) {Wc : ℤ × ℤ → ℂ → RS Θ hΘ V}
    (hW : RealL4 Wc a C₁) (L : ℕ) : CostRealInputW (S.D L) Wc a N M C₁ := by
  obtain ⟨Wl, hWl, hW4⟩ := hW
  exact (costRealInputW_iff_weightedCost _ _ _ _ _ _).2
    (weightedCost_trunc N hM hC₁ fourierWeight_nonneg hp Wc Wl hWl hW4 L)

theorem costRealInputW_sub_of_polar (S : TruncBlocks Θ hΘ V) {N : ℕ} {M C₁ a : ℝ} {δ : ℕ → ℝ}
    (hM : ∀ L, 0 ≤ M * δ L) (hC₁ : 0 ≤ C₁) (hp : ∀ L, S.PolarTail N L (M * δ L))
    {Wc : ℤ × ℤ → ℂ → RS Θ hΘ V} (hW : RealL4 Wc a C₁) {L L' : ℕ}
    (hLL : L ≤ L') :
    CostRealInputW (fun n => S.D L' n - S.D L n) Wc a N (M * δ L) C₁ := by
  obtain ⟨Wl, hWl, hW4⟩ := hW
  exact (costRealInputW_iff_weightedCost _ _ _ _ _ _).2
    (weightedCost_trunc_sub N hM hC₁ fourierWeight_nonneg (fun n L => hp L n) Wc Wl hWl hW4
      hLL)

/-- **Eq. `(two)` through truncations from eq. `(polar)`** (Qiu `sec:two` with `lem:cost`):
`TruncatedEvenCharts.eq_two_of_truncations_qiu` on the reflection space
`Completion (OSVec (reflL2 Θ hΘ) V)` with slab actions the truncated block slabs of families
`Sm, Sp` (one per frame `α`, height `k`, dyadic scale `j`). The four `lem:cost` hypotheses are
discharged: eq. `(polar)` for the blocks at cost `M = costM` and for their tails at `M δ_L`, with
`0 < δ_L → 0`, and `L⁴` bounds of the coefficient vectors on the real chart, replace them. -/
theorem eq_two_of_polar_truncations_qiu {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ∀ α, ‖B α‖ ≤ 1) (Sm Sp : ℝ → ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (hpm : ∀ α k j, (Sm α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j))
    (hpp : ∀ α k j, (Sp α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j))
    {δ : ℝ → ℕ → ℕ → ℝ} (hδ0 : ∀ α k L, 0 < δ α k L)
    (hδ : ∀ α k, Tendsto (δ α k) atTop (𝓝 0))
    (htm : ∀ α k j L, (Sm α k j).PolarTail (N k) L (costM C cs μ' (Y₀ k) (a k) j * δ α k L))
    (htp : ∀ α k j L, (Sp α k j).PolarTail (N k) L (costM C cs μ' (Y₀ k) (a k) j * δ α k L))
    (Φ : ℝ → ℕ → ℤ → ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V)
    (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (hreal : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      Tendsto (fun L => ∑' j : ℤ, blockFn (B α) (edge ((Sm α k j).D L) (Wm α k j))
        (edge ((Sp α k j).D L) (Wp α k j))
        (qiuKernel (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j)) ((2 : ℝ) ^ j) x) atTop
        (𝓝 (Q (α + x)))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) := by
  have hM : ∀ k j, 0 ≤ costM C cs μ' (Y₀ k) (a k) j := fun k j => (costM_pos hC hcs (ha k) j).le
  exact eq_two_of_truncations_qiu hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hl hK hY₀2 hY₀ hNK ha hlog
    B hB (fun α k j L => (Sm α k j).D L) (fun α k j L => (Sp α k j).D L) Wm Wp hWm hWp
    (fun α k j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpm α k j) (hWm4 α k j) L)
    (fun α k j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpp α k j) (hWp4 α k j) L)
    hδ0 hδ
    (fun α k j L L' hLL => costRealInputW_sub_of_polar _
      (fun L => mul_nonneg (hM k j) (hδ0 α k L).le) hC₁ (htm α k j) (hWm4 α k j) hLL)
    (fun α k j L L' hLL => costRealInputW_sub_of_polar _
      (fun L => mul_nonneg (hM k j) (hδ0 α k L).le) hC₁ (htp α k j) (hWp4 α k j) hLL)
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR hreal

end StatMech.Ising.Scaling.TruncatedEvenLaw
