/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqOne
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawJ
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularInduction

/-!
# Eq. `(two)` on the 3D Ising limit law

Qiu (arXiv:2612.26587, `angle.tex`, `sec:two`) runs eq. `(two)` through the truncated slab actions
`D_L` of two block families `B_{-,n}`, `B_{+,n}` per dyadic scale `2^j`, with Qiu's kernel between
them. `TruncatedEvenLawReal.eq_two_of_lawPolar_sepTwo` (#1192) does this for abstract block
families `TruncBlocks` on any law; this file instantiates it on the limit law
`isingLaw (suppFamily (sumBase base))`, half-space variables `halfV`, chart mirror `c`, with the
blocks given as `SlabBlockData` (e.g. Qiu's `qiuBlockData`), the same data as eq. `(one)`
(`LawEqOne.eq_one_law`, #1209).

* `ContBlocks.toTruncBlocks`: continuous blocks of the half-space coordinates as a `TruncBlocks`
  family on the law (`hV` from `insertion_mem_halfV` with the bounded continuous truncation
  `truncBCF`, `hadj` from `hadj_law`);
* `SlabBlockData.toTruncBlocks`, `SlabBlockData.lawPolarData`: **the `LawPolarData` producer** for
  slab blocks at box `chainBox A₀ N` and sup bound `Bd` (`hsum_slabBlocks`);
* `SlabBlockData.eLpNorm_B_le_four`: the `L⁴` bound `‖B_n‖₄ ≤ polarConst d A₀ 4 Bd + 1` (one way
  to discharge `hm4`, `hp4`);
* `lawPairRS`, `norm_lawPairRS_le`: Qiu's pairing `𝓑 = ⟪conj ·, ·⟫` on the reflection space, norm
  `≤ 1`;
* `eq_two_law`: **eq. `(two)` on the limit law**, `eq_two_of_lawPolar_sepTwoJ` with these
  producers, conclusion verbatim; `eq_two_law_contour` restates it with
  `AngularInduction.ContourGrowth` (the output shape of the `eqTwo` field of #1202).

Open inputs of `eq_two_law`, all explicit hypotheses: the strip vectors `Wm`, `Wp` with
`CoeffDecay` and `RealL4`, the `L⁴` bounds `K₄ α k j ≤ A₄ α k h_j^{-p}` of the blocks
(`hm4`, `hp4`, `hK₄h`), the cost condition `polarConst (chainBox) 4 Bd ≤ costM` (`hcm`, `hcp`,
the eq. `(two)` analogue of eq. `(one)`'s `hM4`), the transfer kernel data `Φ, χ, η, h`, the
tangential shift `U` of Qiu's eq. `(kernel)`, and per
real point Qiu's two-insertion block identity `TwoSepIdentity` (`hsep`). Nothing here goes through
the box-dense model isometries of `LawPairingHalf`/`ContinuumLawDense` or a density hypothesis on
the test family (box density is false for supported families), and no rotation invariance is
used.

Credit: Qiu, arXiv:2612.26587 (eq.(two), eq.(block), eq.(polar), `lem:slab`, `lem:cost`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate Real
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.TruncatedLawCost StatMech.Ising.Scaling.TruncatedEvenLaw
open StatMech.Ising.Scaling.TruncatedEvenLawPolar StatMech.Ising.Scaling.TruncatedEvenLawReal
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.OffCentreCharts
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.KernelChart
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.TruncatedEvenLawJ
open StatMech.Ising.Scaling.DyadicGaussianSum

variable {d : ℕ} {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}

/-! ## Continuous blocks as a `TruncBlocks` family on the law -/

section Cont

variable {F : FamilyReflection T c.real}

namespace ContBlocks

variable [MomentScales d]

variable (G : ContBlocks F)

/-- The block `B_n = blk n ∘ restr` on the law space. -/
noncomputable def lawBlk (n : ℤ × ℤ) : (ℕ → ℝ) → ℂ :=
  fun x => G.blk n (restr (posIdx T c.real) x)

/-- The reflected block `B'_n = blk' n ∘ restr` on the law space. -/
noncomputable def lawBlk' (n : ℤ × ℤ) : (ℕ → ℝ) → ℂ :=
  fun x => G.blk' n (restr (posIdx T c.real) x)

theorem continuous_lawBlk (n : ℤ × ℤ) : Continuous (G.lawBlk n) :=
  (G.hblk n).comp (continuous_restr _)

theorem continuous_lawBlk' (n : ℤ × ℤ) : Continuous (G.lawBlk' n) :=
  (G.hblk' n).comp (continuous_restr _)

/-- The truncation `truncLp B L` is the class of the bounded continuous cylinder function
`truncBCF (lev L) blk`. -/
theorem coeFn_truncLp_lawBlk (n : ℤ × ℤ) (L : ℕ) :
    (truncLp (μ := (isingLaw T hd'.out : Measure (ℕ → ℝ))) (G.lawBlk n)
      (G.continuous_lawBlk n).aestronglyMeasurable L : (ℕ → ℝ) → ℂ)
      =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun x => truncBCF (lev_pos L) (G.blk n) (G.hblk n) (restr (posIdx T c.real) x) :=
  coeFn_truncLp _ _ L

theorem coeFn_truncLp_lawBlk' (n : ℤ × ℤ) (L : ℕ) :
    (truncLp (μ := (isingLaw T hd'.out : Measure (ℕ → ℝ))) (G.lawBlk' n)
      (G.continuous_lawBlk' n).aestronglyMeasurable L : (ℕ → ℝ) → ℂ)
      =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
      fun x => truncBCF (lev_pos L) (G.blk' n) (G.hblk' n) (restr (posIdx T c.real) x) :=
  coeFn_truncLp _ _ L

/-- **Continuous blocks of the half-space coordinates as a `TruncBlocks` family** on the law:
`B_n = blk n ∘ restr`, `B'_n = blk' n ∘ restr`, `τ_n = lawRefl (σ n)`, `τ'_n = lawRefl (π n)`.
The truncation `truncC (L+1) ∘ B_n` is a bounded continuous cylinder function, so the insertions
keep `halfV` (`insertion_mem_halfV`) and satisfy the adjoint relation (`hadj_law`). -/
noncomputable def toTruncBlocks :
    TruncBlocks (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
      (halfV (T := T) (posIdx T c.real) hd'.out) where
  B := G.lawBlk
  B' := G.lawBlk'
  hB n := (G.continuous_lawBlk n).aestronglyMeasurable
  hB' n := (G.continuous_lawBlk' n).aestronglyMeasurable
  τ n := lawRefl (G.σ n)
  τ' n := lawRefl (G.π n)
  hτ := G.hσ
  hτ' := G.hπ
  hV n L := insertion_mem_halfV (truncBCF (lev_pos L) (G.blk n) (G.hblk n)) _
    (G.coeFn_truncLp_lawBlk n L) (G.σ n) (G.hσP n) (G.hσ n)
  hV' n L := insertion_mem_halfV (truncBCF (lev_pos L) (G.blk' n) (G.hblk' n)) _
    (G.coeFn_truncLp_lawBlk' n L) (G.π n) (G.hπP n) (G.hπ n)
  hadj n L A _ C _ := hadj_law F _ _ (G.σ n) (G.π n) (G.hσ n) (G.hπ n) (G.hrel n) (by
    have h2 := ((measurePreserving_lawRefl hd'.out F).comp
      (G.hπ n)).quasiMeasurePreserving.ae_eq_comp (G.coeFn_truncLp_lawBlk n L)
    filter_upwards [G.coeFn_truncLp_lawBlk' n L, h2] with x h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2]
    change truncC (lev L) (G.blk' n _) = conj (truncC (lev L) (G.blk n _))
    rw [G.hblk_rel, truncC_conj]) A C

@[simp] theorem toTruncBlocks_B (n : ℤ × ℤ) : G.toTruncBlocks.B n = G.lawBlk n := rfl

@[simp] theorem toTruncBlocks_B' (n : ℤ × ℤ) : G.toTruncBlocks.B' n = G.lawBlk' n := rfl

@[simp] theorem toTruncBlocks_τ (n : ℤ × ℤ) : G.toTruncBlocks.τ n = lawRefl (G.σ n) := rfl

@[simp] theorem toTruncBlocks_τ' (n : ℤ × ℤ) : G.toTruncBlocks.τ' n = lawRefl (G.π n) := rfl

end ContBlocks

end Cont

/-! ## Qiu's pairing on the reflection space -/

section Pair

variable (F : FamilyReflection T c.real)

/-- Qiu's pairing `𝓑(u, v) = ⟪ū, v⟫` (`lawB`) on the reflection space `RS` of the law. -/
noncomputable def lawPairRS [MomentScales d] :
    RS (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
        (halfV (T := T) (posIdx T c.real) hd'.out) →L[ℂ]
      RS (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
        (halfV (T := T) (posIdx T c.real) hd'.out) →L[ℂ] ℂ :=
  lawB (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F) star_mem_halfV

theorem norm_lawPairRS_le [MomentScales d] : ‖lawPairRS F‖ ≤ 1 :=
  norm_pairOf_le _

end Pair

/-! ## Slab blocks: `LawPolarData` and the `L⁴` bound -/

section Blocks

variable {B : Type*} [Countable B] {base : B → SuppBase d}

namespace SlabBlockData

variable (D : SlabBlockData base c)

/-- The slab blocks as a `TruncBlocks` family on the law. -/
noncomputable def toTruncBlocks [MomentScales d] :
    TruncBlocks (lawRefl (suppRefl (sumBase base) c).θ)
      (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
      (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
        hd'.out) :=
  D.toContBlocks.toTruncBlocks

theorem toTruncBlocks_B [MomentScales d] (n : ℤ × ℤ) : D.toTruncBlocks.B n = D.β n := rfl

theorem toTruncBlocks_B' [MomentScales d] (n : ℤ × ℤ) : D.toTruncBlocks.B' n = D.β' n := rfl

theorem toTruncBlocks_τ [MomentScales d] (n : ℤ × ℤ) : D.toTruncBlocks.τ n = lawRefl D.σB := rfl

theorem toTruncBlocks_τ' [MomentScales d] (n : ℤ × ℤ) : D.toTruncBlocks.τ' n = lawRefl D.πB := rfl

/-- **`LawPolarData` for the slab blocks** (Qiu, proof of `eq:polar`): the `2N` chain factors are
continuous and every signed sum of them is `X(a) + i X(b)` for tests of box `chainBox A₀ N` and
sup bound `Bd` (`hsum_slabBlocks`; disjointness of the chain tests is proved there). -/
theorem lawPolarData [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd)
    (hAr : ∀ n, (base (D.re n)).A ≤ A₀) (hAs : ∀ n, (base (D.im n)).A ≤ A₀)
    (hBr : ∀ n z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ n z, |(base (D.im n)).f z| ≤ Bd)
    (N : ℕ) :
    LawPolarData (suppFamily (sumBase base)) hd'.out D.toTruncBlocks N (D.chainBox A₀ N) Bd := by
  intro n
  refine ⟨fun ℓ => ?_, D.hsum_slabBlocks hA₀ hB0 n (hAr n) (hAs n) (hBr n) (hBs n) N⟩
  have : chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ = fun x =>
      ((1 : ℤ) : ℂ) * (x (D.chainIdx ℓ (D.rIdx n)) : ℂ) +
        Complex.I * ((chainSign ℓ : ℂ) * (x (D.chainIdx ℓ (D.sIdx n)) : ℂ)) :=
    funext (D.chainFactor_slabBlocks n ℓ)
  change AEStronglyMeasurable (chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ) _
  rw [this]
  exact (Continuous.add (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_apply _))) (continuous_const.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply _))))).aestronglyMeasurable

/-- **The `L⁴` bound of the slab blocks** (`hm4`, `hp4` of eq. `(two)`):
`‖B_n‖₄ ≤ polarConst d A₀ 4 Bd`. -/
theorem eLpNorm_B_le_four [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd)
    (hAr : ∀ n, (base (D.re n)).A ≤ A₀) (hAs : ∀ n, (base (D.im n)).A ≤ A₀)
    (hBr : ∀ n z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ n z, |(base (D.im n)).f z| ≤ Bd)
    (n : ℤ × ℤ) :
    eLpNorm (D.toTruncBlocks.B n) 4
        (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (polarConst d A₀ 4 Bd + 1) :=
  (D.eLpNorm_β_le_r hA₀ hB0 (r := 4) (by norm_num) n (hAr n) (hAs n) (hBr n) (hBs n)).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

end SlabBlockData

/-! ## Eq. `(two)` on the limit law -/

/-- **Eq. `(two)` on the 3D Ising limit law** (Qiu, `sec:two`): `eq_two_of_lawPolar_sepTwoJ`
(the #1192 chain with a scale-dependent `L⁴` constant and Qiu's tangential shift) applied
to the slab blocks `Dm α k j`, `Dp α k j` (frame `α`, height `k`, dyadic scale
`2^j`; one countable base and one chart mirror for all of them) on
`isingLaw (suppFamily (sumBase base))`, with Qiu's pairing `lawPairRS`. `LawPolarData` is
`SlabBlockData.lawPolarData` at box `chainBox (A₀ α k j) (N k)` and sup bound `Bd α k j` (box and
sup bound may depend on the scale `j`, as Qiu's `h⁻²`-normalised blocks do). The remaining inputs
are explicit: the strip vectors `Wm`, `Wp` (`CoeffDecay`, `RealL4`), the cost conditions `hcm`,
`hcp`, the `L⁴` bounds `hm4`, `hp4` of the blocks by `K₄ α k j`, which may grow with the scale as
`K₄ α k j ≤ A₄ α k · h_j^{-p}` (`SlabBlockData.eLpNorm_B_le_four` gives them with
`K₄ α k j = polarConst d (A₀ α k j) 4 (Bd α k j) + 1`), the kernel data `Φ, χ, η, h`, the
tangential shift `U` (`‖U v‖ ≤ 1`, strongly continuous; Qiu's eq. `(kernel)` is
`qiuKernelU = qiuKernel ∘ U(v)`), and `TwoSepIdentity` at every real point (`hsep`). The
conclusion is verbatim that of `eq_two_of_lawPolar_sepTwo`. -/
theorem eq_two_law [MomentScales d] {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (Dm Dp : ℝ → ℕ → ℤ → SlabBlockData base c) {A₀ : ℝ → ℕ → ℤ → ℕ}
    (hA₀ : ∀ α k j, 1 ≤ A₀ α k j) {Bd : ℝ → ℕ → ℤ → ℝ} (hB0 : ∀ α k j, 0 ≤ Bd α k j)
    (hAmr : ∀ α k j n, (base ((Dm α k j).re n)).A ≤ A₀ α k j)
    (hAms : ∀ α k j n, (base ((Dm α k j).im n)).A ≤ A₀ α k j)
    (hBmr : ∀ α k j n z, |(base ((Dm α k j).re n)).f z| ≤ Bd α k j)
    (hBms : ∀ α k j n z, |(base ((Dm α k j).im n)).f z| ≤ Bd α k j)
    (hApr : ∀ α k j n, (base ((Dp α k j).re n)).A ≤ A₀ α k j)
    (hAps : ∀ α k j n, (base ((Dp α k j).im n)).A ≤ A₀ α k j)
    (hBpr : ∀ α k j n z, |(base ((Dp α k j).re n)).f z| ≤ Bd α k j)
    (hBps : ∀ α k j n z, |(base ((Dp α k j).im n)).f z| ≤ Bd α k j)
    (hcm : ∀ α k j, polarConst d ((Dm α k j).chainBox (A₀ α k j) (N k)) 4 (Bd α k j) ≤
      costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ α k j, polarConst d ((Dp α k j).chainBox (A₀ α k j) (N k)) 4 (Bd α k j) ≤
      costM C cs μ' (Y₀ k) (a k) j)
    (K₄ : ℝ → ℕ → ℤ → ℝ) (hK₄ : ∀ α k j, 0 < K₄ α k j) {A₄ : ℝ → ℕ → ℝ} {p : ℕ}
    (hA₄ : ∀ α k, 0 ≤ A₄ α k)
    (hK₄h : ∀ α k j, K₄ α k j ≤ A₄ α k * (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p)
    (hm4 : ∀ α k j n, eLpNorm ((Dm α k j).β n) 4
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (hp4 : ∀ α k j n, eLpNorm ((Dp α k j).β n) 4
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ →
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out))
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (Φ : ℝ → ℕ → ℤ → ℂ →
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out) →L[ℂ]
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out))
    (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℝ → ℕ → ℤ → ℝ →
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out) →L[ℂ]
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out))
    (hU1 : ∀ α k j v, ‖U α k j v‖ ≤ 1) (hUc : ∀ α k j w, Continuous (fun v => U α k j v w))
    (hsep : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      TwoSepIdentity Q α x (lawPairRS (suppRefl (sumBase base) c))
        (fun j => (Dm α k j).toTruncBlocks) (fun j => (Dp α k j).toTruncBlocks) (Wm α k) (Wp α k)
        (fun j => qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) :=
  eq_two_of_lawPolar_sepTwoJ (T := suppFamily (sumBase base)) (hd := hd'.out) hμ hb0 ha₀π hb hba
    ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hY₀ hN1 hNK ha hlog
    (fun _ => lawPairRS (suppRefl (sumBase base) c))
    (fun _ => norm_lawPairRS_le (suppRefl (sumBase base) c))
    (fun α k j => (Dm α k j).toTruncBlocks) (fun α k j => (Dp α k j).toTruncBlocks) Wm Wp
    hWm hWp hWm4 hWp4
    (fun α k j => (Dm α k j).chainBox (A₀ α k j) (N k))
    (fun α k j => (Dp α k j).chainBox (A₀ α k j) (N k)) Bd Bd hB0 hB0
    (fun α k j => (Dm α k j).lawPolarData (hA₀ α k j) (hB0 α k j) (hAmr α k j) (hAms α k j)
      (hBmr α k j) (hBms α k j) (N k))
    (fun α k j => (Dp α k j).lawPolarData (hA₀ α k j) (hB0 α k j) (hApr α k j) (hAps α k j)
      (hBpr α k j) (hBps α k j) (N k))
    K₄ hK₄ hA₄ hK₄h hm4 hp4 hcm hcp Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc
    hsep

/-- **Eq. `(two)` on the limit law in the output shape of the assembly** (#1202,
`AngularInduction.AngularInputs.eqTwo`): `∃ F` entire, `F = Q` on `ℝ`, and a height sequence
`Y₀ → ∞` along which `F` has contour growth of rate `4 μ'` (`AngularInduction.ContourGrowth`, the
definition of #1202, merged here). -/
theorem eq_two_law_contour [MomentScales d] {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (Dm Dp : ℝ → ℕ → ℤ → SlabBlockData base c) {A₀ : ℝ → ℕ → ℤ → ℕ}
    (hA₀ : ∀ α k j, 1 ≤ A₀ α k j) {Bd : ℝ → ℕ → ℤ → ℝ} (hB0 : ∀ α k j, 0 ≤ Bd α k j)
    (hAmr : ∀ α k j n, (base ((Dm α k j).re n)).A ≤ A₀ α k j)
    (hAms : ∀ α k j n, (base ((Dm α k j).im n)).A ≤ A₀ α k j)
    (hBmr : ∀ α k j n z, |(base ((Dm α k j).re n)).f z| ≤ Bd α k j)
    (hBms : ∀ α k j n z, |(base ((Dm α k j).im n)).f z| ≤ Bd α k j)
    (hApr : ∀ α k j n, (base ((Dp α k j).re n)).A ≤ A₀ α k j)
    (hAps : ∀ α k j n, (base ((Dp α k j).im n)).A ≤ A₀ α k j)
    (hBpr : ∀ α k j n z, |(base ((Dp α k j).re n)).f z| ≤ Bd α k j)
    (hBps : ∀ α k j n z, |(base ((Dp α k j).im n)).f z| ≤ Bd α k j)
    (hcm : ∀ α k j, polarConst d ((Dm α k j).chainBox (A₀ α k j) (N k)) 4 (Bd α k j) ≤
      costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ α k j, polarConst d ((Dp α k j).chainBox (A₀ α k j) (N k)) 4 (Bd α k j) ≤
      costM C cs μ' (Y₀ k) (a k) j)
    (K₄ : ℝ → ℕ → ℤ → ℝ) (hK₄ : ∀ α k j, 0 < K₄ α k j) {A₄ : ℝ → ℕ → ℝ} {p : ℕ}
    (hA₄ : ∀ α k, 0 ≤ A₄ α k)
    (hK₄h : ∀ α k j, K₄ α k j ≤ A₄ α k * (hEven cs μ' (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ p)
    (hm4 : ∀ α k j n, eLpNorm ((Dm α k j).β n) 4
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (hp4 : ∀ α k j n, eLpNorm ((Dp α k j).β n) 4
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k j))
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ →
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out))
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (Φ : ℝ → ℕ → ℤ → ℂ →
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out) →L[ℂ]
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out))
    (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (U : ℝ → ℕ → ℤ → ℝ →
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out) →L[ℂ]
      RS (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c))
        (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
          hd'.out))
    (hU1 : ∀ α k j v, ‖U α k j v‖ ≤ 1) (hUc : ∀ α k j w, Continuous (fun v => U α k j v w))
    (hsep : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      TwoSepIdentity Q α x (lawPairRS (suppRefl (sumBase base) c))
        (fun j => (Dm α k j).toTruncBlocks) (fun j => (Dp α k j).toTruncBlocks) (Wm α k) (Wp α k)
        (fun j => qiuKernelU (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j) (U α k j))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ AngularInduction.ContourGrowth F (4 * μ') Y := by
  obtain ⟨F, hF, hFQ, hg⟩ := eq_two_law hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hY₀
    hN1 hNK ha hlog Dm Dp hA₀ hB0 hAmr hAms hBmr hBms hApr hAps hBpr hBps hcm hcp K₄ hK₄ hA₄ hK₄h
    hm4 hp4 Wm Wp hWm hWp hWm4 hWp4 Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR U hU1 hUc
    hsep
  exact ⟨F, hF, hFQ, Y₀, hY₀, hg⟩

end Blocks

/-- Qiu's `μ = 6/5` (`AngularInduction.qiuμ`, the rate of #1202's `eqTwo` field) satisfies the
`1 ≤ μ'` of `eq_two_law`. -/
theorem one_le_qiuμ : 1 ≤ AngularInduction.qiuμ := by
  norm_num [AngularInduction.qiuμ]

end StatMech.Ising.Scaling.Law
