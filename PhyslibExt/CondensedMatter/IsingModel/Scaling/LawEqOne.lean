/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuBlocks
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCharts

/-!
# Eq. `(one)` on the 3D Ising limit law

Qiu (arXiv:2612.26587, `angle.tex`, `sec:odd`, proof of `lem:cost`) runs eq. `(one)` through the
truncated slab actions `D_L` of the blocks `B_{j,n}`. `OddOrder.eq_one_of_truncations` does this
for abstract chart data; this file instantiates it with `lawChartPairing` on the limit law, for
slab blocks given as `SlabBlockData` (e.g. Qiu's `qiuBlockData`).

* `SlabBlockData.lawCost`: `hcost` of `lawChartPairing` for every truncation level, from
  `cost_real_of_polar` with the untruncated block as dominating function and `polar_slabBlocks`
  (eq. `(polar)`, `M = polarConst d (chainBox A₀ N) 2 Bd`);
* `SlabBlockData.tail`, `SlabBlockData.polar_tail`: the tail `B 1{‖B‖ > L+1}` and eq. `(polar)` for
  its chain (`polar_law_trunc`), at cost `polarConst d (chainBox A₀ N) 4 Bd · truncRate`;
* `SlabBlockData.lawCostSub`: **the difference cost** `‖|D_{L'} - D_L|^N W_q(x)‖ ≤ C₁ w(q)
  (M δ_L)^N` (`cost_of_polar_sub`, `δ_L = truncRate`), i.e. the SR2 input on this stack;
* `SlabBlockData.lawCharts_cauchy`: **`hcauchy`** of `eq_one_of_truncations`
  (`uniformCauchySeqOn_of_truncations`);
* `eq_one_law`: **eq. `(one)` on the limit law**, i.e. `eq_one_of_truncations` applied to
  `lawChartPairing`, with `hreal` from `hreal_of_sepBlockIdentity` (#1180).

Open inputs of `eq_one_law`, all explicit hypotheses: the strip vectors `Wm`, `Wp` with their
holomorphy and Fourier-weighted bounds (`hm`, `hp`), local `L⁴` representatives of `Wp` (`hrep`)
and of the real-axis coefficients (inside `hdata`), Qiu's separated block identity
`SepBlockIdentity` (inside `hdata`), and the size of the polar constants against the chart
constant `M k` (`hM2`, `hM4`). Nothing here goes through `toLawEₗᵢ` or a density hypothesis on the
test family.

Credit: Qiu, arXiv:2612.26587 (eq.(one), eq.(block), eq.(polar), `lem:slab`, `lem:cost`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate Real
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.OddOrder

variable {d : ℕ}

/-! ## The truncation rate -/

/-- The rate `δ_L = ((K₄ + 1)/(L + 1))^{1/(2N)}` of the difference cost, `K₄ = polarConst d A₀ 4 Bd`
the `L⁴` bound of one block. -/
noncomputable def truncRate (d A₀ : ℕ) (Bd : ℝ) (N L : ℕ) : ℝ :=
  ((polarConst d A₀ 4 Bd + 1) / ((L : ℝ) + 1)) ^ (1 / (2 * N : ℝ))

theorem truncRate_pos {A₀ : ℕ} {Bd : ℝ} (hB0 : 0 ≤ Bd) (N L : ℕ) : 0 < truncRate d A₀ Bd N L := by
  have := polarConst_nonneg d A₀ 4 hB0
  unfold truncRate
  exact Real.rpow_pos_of_pos (by positivity) _

theorem tendsto_truncRate (A₀ : ℕ) (Bd : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (truncRate d A₀ Bd N) atTop (𝓝 0) := by
  have h0 : Tendsto (fun L : ℕ => (polarConst d A₀ 4 Bd + 1) / ((L : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (polarConst d A₀ 4 Bd + 1)).comp
      (tendsto_add_atTop_nat 1)
    refine h.congr fun L => ?_
    simp only [Function.comp_apply]
    push_cast; rfl
  have hp : (0 : ℝ) < 1 / (2 * N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have h1 := h0.rpow_const (p := 1 / (2 * N : ℝ)) (Or.inr hp.le)
  rwa [Real.zero_rpow hp.ne'] at h1

section Blocks

variable {B : Type*} [Countable B] {base : B → SuppBase d} {c : ChartMirror d}
variable [hd' : Fact (2 < d)]

namespace SlabBlockData

variable (D : SlabBlockData base c)

theorem β_apply [MomentScales d] (n : ℤ × ℤ) (x : ℕ → ℝ) :
    D.β n x = (x (D.rIdx n) : ℂ) + Complex.I * (x (D.sIdx n) : ℂ) := by
  simp [SlabBlockData.β, SlabBlockData.toContBlocks, restr]

theorem continuous_β [MomentScales d] (n : ℤ × ℤ) : Continuous (D.β n) := by
  rw [show D.β n = fun x => (x (D.rIdx n) : ℂ) + Complex.I * (x (D.sIdx n) : ℂ) from
    funext (D.β_apply n)]
  exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))

/-- **The blocks are uniformly in `Lʳ`**, `‖B_n‖_r ≤ polarConst d A₀ r Bd` (`eLpNorm_β_le` is
`r = 2`; `r = 4` is the `K₄` of `polar_law_trunc`). -/
theorem eLpNorm_β_le_r [MomentScales d]
    {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd) {r : ℕ} (hr : 1 ≤ r)
    (n : ℤ × ℤ) (hAr : (base (D.re n)).A ≤ A₀) (hAs : (base (D.im n)).A ≤ A₀)
    (hBr : ∀ z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ z, |(base (D.im n)).f z| ≤ Bd) :
    eLpNorm (D.β n) r (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (polarConst d A₀ r Bd) := by
  have hfo : ∀ x, D.β n x = (((1 : ℤ) : ℂ) * (x (D.rIdx n) : ℂ) +
      Complex.I * (((1 : ℤ) : ℂ) * (x (D.sIdx n) : ℂ))) := fun x => by
    simp [SlabBlockData.β, SlabBlockData.toContBlocks, restr]
  have hmeas : AEStronglyMeasurable (D.β n)
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) :=
    (D.continuous_β n).aestronglyMeasurable
  have hrA : (suppFamily (sumBase base)).A (D.rIdx n) ≤ A₀ := by
    rw [SlabBlockData.rIdx, SlabBlockData.idx_A]; exact hAr
  have hsA : (suppFamily (sumBase base)).A (D.sIdx n) ≤ A₀ := by
    rw [SlabBlockData.sIdx, SlabBlockData.idx_A]; exact hAs
  have hsum := hsum_of_sumFamily base hd'.out (J := 1) (fun _ => D.β n) (fun _ => D.rIdx n)
    (fun _ => D.sIdx n) (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp) hA₀ hB0
    (fun _ => hrA) (fun _ => hsA)
    (fun _ y => by rw [SlabBlockData.rIdx, SlabBlockData.idx_f]; exact hBr y)
    (fun _ y => by rw [SlabBlockData.sIdx, SlabBlockData.idx_f]; exact hBs y)
    (fun ℓ ℓ' _ hne => absurd (Subsingleton.elim ℓ ℓ') hne)
    (fun ℓ ℓ' _ hne => absurd (Subsingleton.elim ℓ ℓ') hne)
    (fun _ => Eventually.of_forall hfo)
  have h := (eLpNorm_prod_le_law (suppFamily (sumBase base)) hd'.out (J := 1) le_rfl (r := r)
    hr hB0 (fun _ => D.β n) (fun _ => hmeas) hsum).2
  simpa using h

/-! ## The tail of a block and its eq. `(polar)` -/

/-- **The tail of block `n` above level `L + 1`**: `B_n 1{‖B_n‖ > L + 1}`. -/
noncomputable def tail [MomentScales d] (L : ℕ) (n : ℤ × ℤ) : (ℕ → ℝ) → ℂ :=
  {x | (L : ℝ) + 1 < ‖D.β n x‖}.indicator (D.β n)

theorem norm_tail [MomentScales d] (L : ℕ) (n : ℤ × ℤ) (x : ℕ → ℝ) :
    ‖D.tail L n x‖ = {x | (L : ℝ) + 1 < ‖D.β n x‖}.indicator (fun x => ‖D.β n x‖) x := by
  unfold tail
  by_cases h : (L : ℝ) + 1 < ‖D.β n x‖
  · rw [indicator_of_mem (show x ∈ {x | (L : ℝ) + 1 < ‖D.β n x‖} from h),
      indicator_of_mem (show x ∈ {x | (L : ℝ) + 1 < ‖D.β n x‖} from h)]
  · rw [indicator_of_notMem (show x ∉ {x | (L : ℝ) + 1 < ‖D.β n x‖} from h),
      indicator_of_notMem (show x ∉ {x | (L : ℝ) + 1 < ‖D.β n x‖} from h), norm_zero]

theorem aestronglyMeasurable_tail [MomentScales d] (L : ℕ) (n : ℤ × ℤ) :
    AEStronglyMeasurable (D.tail L n)
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) :=
  (D.continuous_β n).aestronglyMeasurable.indicator
    (measurableSet_lt measurable_const (D.continuous_β n).measurable.norm)

/-- **eq. `(polar)` for the tail chain** (`polar_law_trunc`): the chain of the tail `B 1{‖B‖ > L+1}`
against the untruncated reflected blocks has `‖·‖₂ ≤ (M₄ δ_L)^{2N}`, `M₄ = polarConst d
(chainBox A₀ N) 4 Bd`, `δ_L = truncRate d A₀ Bd N L`. -/
theorem polar_tail [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd) (n : ℤ × ℤ)
    (hAr : (base (D.re n)).A ≤ A₀) (hAs : (base (D.im n)).A ≤ A₀)
    (hBr : ∀ z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ z, |(base (D.im n)).f z| ≤ Bd)
    (N : ℕ) (hN : 1 ≤ N) (L : ℕ) :
    MemLp (chainProd (D.tail L n) (D.β' n) (lawRefl (D.toContBlocks.σ n))
        (lawRefl (D.toContBlocks.π n)) N) 2
        (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ∧
      eLpNorm (chainProd (D.tail L n) (D.β' n) (lawRefl (D.toContBlocks.σ n))
          (lawRefl (D.toContBlocks.π n)) N) 2
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal
          ((polarConst d (D.chainBox A₀ N) 4 Bd * truncRate d A₀ Bd N L) ^ (2 * N)) := by
  have hK := polarConst_nonneg d A₀ 4 hB0
  have hF : ∀ ℓ : Fin (2 * N), AEStronglyMeasurable
      (chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ)
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) := fun ℓ => by
    have : chainFactor (D.β n) (D.β' n) (lawRefl D.σB) (lawRefl D.πB) ℓ = fun x =>
        ((1 : ℤ) : ℂ) * (x (D.chainIdx ℓ (D.rIdx n)) : ℂ) +
          Complex.I * ((chainSign ℓ : ℂ) * (x (D.chainIdx ℓ (D.sIdx n)) : ℂ)) :=
      funext (D.chainFactor_slabBlocks n ℓ)
    rw [this]
    exact (Continuous.add (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_apply _))) (continuous_const.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply _))))).aestronglyMeasurable
  have h := polar_law_trunc (suppFamily (sumBase base)) hd'.out (D.tail L n) (D.β n) (D.β' n)
    (lawRefl D.σB) (lawRefl D.πB) (D.toContBlocks.hσ n) (D.toContBlocks.hπ n) N hN
    (L := (L : ℝ) + 1) (K₄ := polarConst d A₀ 4 Bd + 1) hB0 (by positivity) (by linarith)
    (D.aestronglyMeasurable_tail L n) (D.continuous_β n).aestronglyMeasurable
    (Eventually.of_forall fun x => (D.norm_tail L n x).le)
    ((D.eLpNorm_β_le_r hA₀ hB0 (r := 4) (by norm_num) n hAr hAs hBr hBs).trans
      (ENNReal.ofReal_le_ofReal (by linarith))) hF
    (D.hsum_slabBlocks hA₀ hB0 n hAr hAs hBr hBs N)
  exact h

/-! ## The costs of `lawChartPairing` for the truncated blocks -/

variable {μc C₁ M : ℝ} {N : ℕ}

/-- **`hcost` of `lawChartPairing` at every truncation level** (Qiu, `lem:cost`, real side):
the truncated block is dominated by the untruncated one (`norm_truncBlocks_le`), whose chain obeys
eq. `(polar)` (`polar_slabBlocks`) at a cost `≤ M`. -/
theorem lawCost [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd)
    (hAr : ∀ n, (base (D.re n)).A ≤ A₀) (hAs : ∀ n, (base (D.im n)).A ≤ A₀)
    (hBr : ∀ n z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ n z, |(base (D.im n)).f z| ≤ Bd)
    (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hM2 : polarConst d (D.chainBox A₀ N) 2 Bd ≤ M)
    (Wp : ℤ × ℤ → ℂ → lawE (suppRefl (sumBase base) c))
    (hrep : ∀ q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase base) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)))
          (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
            hd'.out),
        (W : lawE (suppRefl (sumBase base) c)) = Wp q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (L : ℕ) :
    ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((truncSlabData (suppRefl (sumBase base) c) D.toContBlocks L).D n)) ^ N :
        _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N := by
  have hP := polarConst_nonneg d (D.chainBox A₀ N) 2 hB0
  have hM : 0 ≤ M := hP.trans hM2
  exact cost_real_of_polar (lawRefl (suppRefl (sumBase base) c).θ)
    (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)) hC₁ hM
    (truncSlabData (suppRefl (sumBase base) c) D.toContBlocks L) Wp hrep D.β D.β'
    (fun n => norm_truncBlocks_le (suppRefl (sumBase base) c) D.toContBlocks _ n)
    (fun n => norm_truncBlocks_le' (suppRefl (sumBase base) c) D.toContBlocks _ n)
    (fun n => ⟨(D.polar_slabBlocks hA₀ hB0 n (hAr n) (hAs n) (hBr n) (hBs n) N hN).1,
      (D.polar_slabBlocks hA₀ hB0 n (hAr n) (hAs n) (hBr n) (hBs n) N hN).2.trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP hM2 _))⟩)

/-- **The difference cost of the truncation route** (SR2 on the eq.`(one)` stack; Qiu, proof of
`lem:cost`): for `L ≤ L'`, `b_{L'} - b_L` is dominated by the tail `B 1{‖B‖ > L+1}`
(`norm_truncC_sub_le`) and `b'_{L'} - b'_L` by `B'`, so `cost_of_polar_sub` with `polar_tail`
gives `‖|D_{L'} - D_L|^N W_q(x)‖ ≤ C₁ w(q) (M δ_L)^N`. -/
theorem lawCostSub [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd)
    (hAr : ∀ n, (base (D.re n)).A ≤ A₀) (hAs : ∀ n, (base (D.im n)).A ≤ A₀)
    (hBr : ∀ n z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ n z, |(base (D.im n)).f z| ≤ Bd)
    (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hM4 : polarConst d (D.chainBox A₀ N) 4 Bd ≤ M)
    (Wp : ℤ × ℤ → ℂ → lawE (suppRefl (sumBase base) c))
    (hrep : ∀ q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase base) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)))
          (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
            hd'.out),
        (W : lawE (suppRefl (sumBase base) c)) = Wp q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (L L' : ℕ) (hLL : L ≤ L') :
    ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((truncSlabData (suppRefl (sumBase base) c) D.toContBlocks L').D n -
          (truncSlabData (suppRefl (sumBase base) c) D.toContBlocks L).D n)) ^ N :
        _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * (M * truncRate d A₀ Bd N L) ^ N := by
  set F := suppRefl (sumBase base) c
  set S₁ := truncSlabData F D.toContBlocks L'
  set S₂ := truncSlabData F D.toContBlocks L
  intro n q x hx
  obtain ⟨W, hW, hW4⟩ := hrep q x hx
  rw [← hW]
  have hP4 := polarConst_nonneg d (D.chainBox A₀ N) 4 hB0
  have hδ := truncRate_pos (d := d) (A₀ := A₀) hB0 N L
  have hLL' : (L : ℝ) + 1 ≤ (L' : ℝ) + 1 := by
    have : (L : ℝ) ≤ L' := by exact_mod_cast hLL
    linarith
  have hb : ∀ᵐ ω ∂(isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)),
      ‖(S₁.b n - S₂.b n : Lp ℂ ∞ _) ω‖ ≤ ‖D.tail L n ω‖ := by
    filter_upwards [Lp.coeFn_sub (S₁.b n) (S₂.b n),
      coeFn_cylLinf (T := suppFamily (sumBase base)) (c := c)
        ((truncBlocks F D.toContBlocks (L := (L' : ℝ) + 1) (by positivity)).φ n),
      coeFn_cylLinf (T := suppFamily (sumBase base)) (c := c)
        ((truncBlocks F D.toContBlocks (L := (L : ℝ) + 1) (by positivity)).φ n)] with ω h0 h1 h2
    rw [h0, Pi.sub_apply]
    change ‖(cylLinf _ : (ℕ → ℝ) → ℂ) ω - (cylLinf _ : (ℕ → ℝ) → ℂ) ω‖ ≤ _
    rw [h1, h2, D.norm_tail]
    change ‖truncC ((L' : ℝ) + 1) (D.β n ω) - truncC ((L : ℝ) + 1) (D.β n ω)‖ ≤ _
    refine (norm_truncC_sub_le (by positivity) hLL' (D.β n ω)).trans (le_of_eq ?_)
    by_cases h : (L : ℝ) + 1 < ‖D.β n ω‖
    · rw [ite_eq_left_iff.mpr (fun h' => absurd h h'),
        indicator_of_mem (show ω ∈ {x | (L : ℝ) + 1 < ‖D.β n x‖} from h)]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h),
        indicator_of_notMem (show ω ∉ {x | (L : ℝ) + 1 < ‖D.β n x‖} from h)]
  have hb' : ∀ᵐ ω ∂(isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)),
      ‖(S₁.b' n - S₂.b' n : Lp ℂ ∞ _) ω‖ ≤ ‖D.β' n ω‖ := by
    filter_upwards [Lp.coeFn_sub (S₁.b' n) (S₂.b' n),
      coeFn_cylLinf (T := suppFamily (sumBase base)) (c := c)
        ((truncBlocks F D.toContBlocks (L := (L' : ℝ) + 1) (by positivity)).φ' n),
      coeFn_cylLinf (T := suppFamily (sumBase base)) (c := c)
        ((truncBlocks F D.toContBlocks (L := (L : ℝ) + 1) (by positivity)).φ' n)] with ω h0 h1 h2
    rw [h0, Pi.sub_apply]
    change ‖(cylLinf _ : (ℕ → ℝ) → ℂ) ω - (cylLinf _ : (ℕ → ℝ) → ℂ) ω‖ ≤ _
    rw [h1, h2]
    change ‖truncC ((L' : ℝ) + 1) (D.β' n ω) - truncC ((L : ℝ) + 1) (D.β' n ω)‖ ≤ _
    refine (norm_truncC_sub_le (by positivity) hLL' (D.β' n ω)).trans ?_
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have key := cost_of_polar_sub (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
    (S₁.b n) (S₁.b' n) (S₂.b n) (S₂.b' n) (S₁.τ n) (S₁.τ' n) (S₁.hτ n) (S₁.hτ' n)
    (S₁.hV n) (S₁.hV' n) (S₁.hadj n) (S₂.hV n) (S₂.hV' n) (S₂.hadj n)
    (D.tail L n) (D.β' n) hb hb' N (mul_nonneg hP4 hδ.le)
    (mul_nonneg hC₁ (fourierWeight_nonneg q))
    (D.polar_tail hA₀ hB0 n (hAr n) (hAs n) (hBr n) (hBs n) N hN L) W hW4
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hP4 hδ.le)
    (mul_le_mul_of_nonneg_right hM4 hδ.le) N) (mul_nonneg hC₁ (fourierWeight_nonneg q))

/-! ## `hcauchy` -/

/-- **`hcauchy` of `eq_one_of_truncations` for `lawChartPairing`** (T2 on the law): the chart
functions of the truncated slab blocks are uniformly Cauchy in the level on the rectangle. -/
theorem lawCharts_cauchy [MomentScales d] {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ} (hB0 : 0 ≤ Bd)
    (hAr : ∀ n, (base (D.re n)).A ≤ A₀) (hAs : ∀ n, (base (D.im n)).A ≤ A₀)
    (hBr : ∀ n z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ n z, |(base (D.im n)).f z| ≤ Bd)
    (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hM4 : polarConst d (D.chainBox A₀ N) 4 Bd ≤ M)
    {a₀ K₀ Y Cm C₀ : ℝ} (ha₀ : a₀ ≤ π / (2 * μc))
    (Wm Wp : ℤ × ℤ → ℂ → lawE (suppRefl (sumBase base) c))
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : ∀ L, ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((truncSlabData (suppRefl (sumBase base) c) D.toContBlocks L).D n)) ^ N :
        _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N)
    (hrep : ∀ q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase base) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)))
          (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
            hd'.out),
        (W : lawE (suppRefl (sumBase base) c)) = Wp q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (hMpos : 0 < M) (hμ : 0 < μc) (hY : 0 < Y) (hNK : K₀ * Real.exp (μc * Y) ≤ N)
    (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc)))) :
    UniformCauchySeqOn (fun L => (lawChartPairing (lawRefl (suppRefl (sumBase base) c).θ)
        (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)) star_mem_halfV
        (K₀ := K₀) ha₀ (truncSlabData (suppRefl (sumBase base) c) D.toContBlocks L) Wm Wp hm hp
        (hcost L)).pairing) atTop (rect a₀ (Y - 1)) :=
  uniformCauchySeqOn_of_truncations _
    (fun L => (lawChartPairing_B _ _ _ _ _ _ _ _ _ _).trans
      (lawChartPairing_B _ _ _ _ _ _ _ _ _ _).symm)
    (fun L => (lawChartPairing_Wm _ _ _ _ _ _ _ _ _ _).trans
      (lawChartPairing_Wm _ _ _ _ _ _ _ _ _ _).symm)
    (fun L => (lawChartPairing_Wp _ _ _ _ _ _ _ _ _ _).trans
      (lawChartPairing_Wp _ _ _ _ _ _ _ _ _ _).symm)
    (fun L => truncRate_pos hB0 N L) (tendsto_truncRate A₀ Bd hN)
    (fun L L' hLL => by
      simp only [lawChartPairing_D, lawChartPairing_Wp]
      exact D.lawCostSub hA₀ hB0 hAr hAs hBr hBs hN hC₁ hM4 Wp hrep L L' hLL)
    hMpos hμ hY ha₀ hNK hK

end SlabBlockData

/-! ## Eq. `(one)` on the limit law -/

/-- **Eq. `(one)` on the 3D Ising limit law** (Qiu, `sec:odd`, Theorem eq.(one) via `lem:cost`):
`eq_one_of_truncations` applied to `lawChartPairing` of the truncated slab blocks `D α k` (one
countable base and one chart mirror for all frames `α` and heights `k`). `hcauchy` is
`lawCharts_cauchy`, `hreal` is `hreal_of_sepBlockIdentity`; the remaining inputs are explicit:
`hM2`/`hM4` (polar constants `≤ M k`), the strip vectors `Wm`, `Wp` with `hm`, `hp`, their `L⁴`
representatives `hrep`, and per real-axis point `hdata` (`L⁴` representatives `A`, `C` of the
real-axis coefficients and Qiu's separated block identity). The conclusion is verbatim that of
`eq_one_of_truncations`. -/
theorem eq_one_law [MomentScales d]
    {Q : ℝ → ℂ} {μc a₀ K₀ : ℝ} (hμ : 0 < μc) (ha₀ : π / 8 < a₀) (ha₀μ : a₀ ≤ π / (2 * μc))
    (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN : ∀ k, K₀ * Real.exp (μc * Y₀ k) ≤ N k) (hN1 : ∀ k, 1 ≤ N k)
    {cs C : ℝ} (hcs : 0 < cs) (hC : 0 < C) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0)) {Cm C₀ C₁ : ℝ} (hCm : 0 < Cm)
    (hC₁ : 0 ≤ C₁)
    (D : ℝ → ℕ → SlabBlockData base c) {A₀ : ℕ → ℕ} (hA₀ : ∀ k, 1 ≤ A₀ k) {Bd : ℕ → ℝ}
    (hB0 : ∀ k, 0 ≤ Bd k)
    (hAr : ∀ α k n, (base ((D α k).re n)).A ≤ A₀ k) (hAs : ∀ α k n, (base ((D α k).im n)).A ≤ A₀ k)
    (hBr : ∀ α k n z, |(base ((D α k).re n)).f z| ≤ Bd k)
    (hBs : ∀ α k n z, |(base ((D α k).im n)).f z| ≤ Bd k)
    (hM2 : ∀ α k, polarConst d ((D α k).chainBox (A₀ k) (N k)) 2 (Bd k) ≤
      C * (cs * Real.exp (-(μc * Y₀ k))) ^ (-2 : ℤ) * a k)
    (hM4 : ∀ α k, polarConst d ((D α k).chainBox (A₀ k) (N k)) 4 (Bd k) ≤
      C * (cs * Real.exp (-(μc * Y₀ k))) ^ (-2 : ℤ) * a k)
    (Wm Wp : ℝ → ℕ → ℤ × ℤ → ℂ → lawE (suppRefl (sumBase base) c))
    (hm : ∀ α k i, DiffContOnCl ℂ (Wm α k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wm α k i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ α k i, DiffContOnCl ℂ (Wp α k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wp α k i z‖ ≤ C₀ * fourierWeight i)
    (hrep : ∀ α k q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase base) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)))
          (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
            hd'.out),
        (W : lawE (suppRefl (sumBase base) c)) = Wp α k q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (hdata : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      ∃ (A C' : ℤ × ℤ → OSVec (reflL2 (lawRefl (suppRefl (sumBase base) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)))
          (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
            hd'.out)) (Cm' C₁' : ℝ), 0 ≤ Cm' ∧ 0 ≤ C₁' ∧
        (∀ p, (A p : lawE (suppRefl (sumBase base) c)) = Wm α k p x) ∧
        (∀ q, (C' q : lawE (suppRefl (sumBase base) c)) = Wp α k q x) ∧
        (∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
            ENNReal.ofReal (Cm' * fourierWeight p)) ∧
        (∀ q, eLpNorm ((C' q).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
            ENNReal.ofReal (C₁' * fourierWeight q)) ∧
        SepBlockIdentity (suppRefl (sumBase base) c) Q α x (D α k).toContBlocks A C') :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((2 * μc + ε k) * (Y₀ k - 2)) := by
  have hMpos : ∀ k, 0 < C * (cs * Real.exp (-(μc * Y₀ k))) ^ (-2 : ℤ) * a k := fun k => by
    have := ha k; positivity
  have hcost := fun α k => (D α k).lawCost (μc := μc) (hA₀ k) (hB0 k) (hAr α k) (hAs α k)
    (hBr α k) (hBs α k) (hN1 k) hC₁ (hM2 α k) (Wp α k) (hrep α k)
  refine eq_one_of_truncations hμ ha₀ ha₀μ hK hY₀2 hY₀ hN hcs hC ha hlog hCm
    (fun α k L => lawChartPairing (lawRefl (suppRefl (sumBase base) c).θ)
      (measurePreserving_lawRefl hd'.out (suppRefl (sumBase base) c)) star_mem_halfV
      (K₀ := K₀) ha₀μ (truncSlabData (suppRefl (sumBase base) c) (D α k).toContBlocks L)
      (Wm α k) (Wp α k) (hm α k) (hp α k) (hcost α k L)) ?_ ?_
  · intro α _ k
    exact (D α k).lawCharts_cauchy (hA₀ k) (hB0 k) (hAr α k) (hAs α k) (hBr α k) (hBs α k)
      (hN1 k) hC₁ (hM4 α k) ha₀μ (Wm α k) (Wp α k) (hm α k) (hp α k) (hcost α k) (hrep α k)
      (hMpos k) hμ (by linarith [hY₀2 k]) (hN k) hK
  · intro α hα k x hx
    obtain ⟨A, C', Cm', C₁', hCm', hC₁', hA, hC', hA4, hC4, hsep⟩ := hdata α hα k x hx
    exact hreal_of_sepBlockIdentity (suppRefl (sumBase base) c) ha₀μ (D α k).toContBlocks
      (Wm α k) (Wp α k) (hm α k) (hp α k) (hcost α k)
      (polarConst_nonneg d (A₀ k) 2 (hB0 k))
      (fun n => (D α k).eLpNorm_β_le (hA₀ k) (hB0 k) n (hAr α k n) (hAs α k n) (hBr α k n)
        (hBs α k n))
      x A C' hA hC' hCm' hC₁' hA4 hC4 hsep

end Blocks

end StatMech.Ising.Scaling.Law
