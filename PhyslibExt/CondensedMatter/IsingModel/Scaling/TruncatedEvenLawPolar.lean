/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLaw
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPolar

/-!
# Eq. `(two)` on the Limit Law with Eq. `(polar)` Wired In (Qiu `sec:two`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587).
`TruncatedEvenLaw.eq_two_of_polar_truncations_qiu` asks for eq. `(polar)` for every block
(`TruncBlocks.Polar`) and for every tail (`TruncBlocks.PolarTail`). On the limit law
`isingLaw T hd` both follow from `LawPolar.polar_law` and `LawPolar.polar_law_trunc` once the
signed sums of the `2N` chain factors are test fields `X(a) + i X(b)` of one box `A` with sup bound
`Bd` (`LawPolarData`):

* `chainProd_norm_le`: the chain is monotone in the pointwise sizes of its factors;
* `polar_of_lawPolarData`: `Polar N M` when `polarConst d A 2 Bd ≤ M`;
* `polarTail_of_lawPolarData`: `PolarTail N L (M δ_L)`, `δ_L = (K₄ / (L + 1))^{1/(2N)}`, when
  `polarConst d A 4 Bd ≤ M` and `‖B_n‖₄ ≤ K₄` (the gain is on the first copy only; the second copy
  `tail B'_n` is dropped to `B'_n` by `chainProd_norm_le`);
* `eq_two_of_lawPolar_qiu`: eq. `(two)` with `Polar`/`PolarTail` replaced by `LawPolarData` and
  one cost condition `polarConst d A 4 Bd ≤ costM`, `δ` explicit. Left: `CoeffDecay`, `RealL4`
  and the real-axis limit `hreal`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedEvenLawPolar

open Complex Set Filter Topology MeasureTheory ENNReal UniformSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.TruncatedLawCost StatMech.Ising.Scaling.TruncatedEvenCharts
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.KernelChart
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.Law
open StatMech.Ising.Scaling.Law.Polar
open scoped Real

/-! ## Pointwise facts about chains and tails -/

section Pointwise

variable {Ω : Type*}

/-- **The chain is monotone in its factors**: `‖β‖ ≤ ‖β₁‖` and `‖β'‖ ≤ ‖β₁'‖` everywhere give
`‖chainProd β β'‖ ≤ ‖chainProd β₁ β₁'‖`. -/
theorem chainProd_norm_le {β β' β₁ β₁' : Ω → ℂ} (τ τ' : Ω → Ω) (N : ℕ)
    (h : ∀ ω, ‖β ω‖ ≤ ‖β₁ ω‖) (h' : ∀ ω, ‖β' ω‖ ≤ ‖β₁' ω‖) (ω : Ω) :
    ‖chainProd β β' τ τ' N ω‖ ≤ ‖chainProd β₁ β₁' τ τ' N ω‖ := by
  unfold chainProd
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  rw [norm_mul, norm_mul]
  exact mul_le_mul (h' _) (h _) (norm_nonneg _) (norm_nonneg _)

theorem norm_tail_le (B : Ω → ℂ) (L : ℕ) (ω : Ω) : ‖tail B L ω‖ ≤ ‖B ω‖ := by
  unfold tail; split_ifs <;> simp

/-- The tail is the `ℂ`-map `z ↦ z 1{|z| > L + 1}` after `B`. -/
theorem tail_eq_comp (B : Ω → ℂ) (L : ℕ) :
    tail B L = (fun z : ℂ => if lev L < ‖z‖ then z else 0) ∘ B := rfl

theorem measurable_tailMap (L : ℕ) : Measurable fun z : ℂ => if lev L < ‖z‖ then z else 0 :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id measurable_const

theorem aestronglyMeasurable_tail [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → ℂ}
    (hB : AEStronglyMeasurable B μ) (L : ℕ) : AEStronglyMeasurable (tail B L) μ := by
  rw [tail_eq_comp]
  exact ((measurable_tailMap L).comp_aemeasurable hB.aemeasurable).aestronglyMeasurable

/-- The tail is dominated by the indicator form `polar_law_trunc` asks for. -/
theorem norm_tail_le_indicator (B : Ω → ℂ) (L : ℕ) (ω : Ω) :
    ‖tail B L ω‖ ≤ {x | lev L < ‖B x‖}.indicator (fun x => ‖B x‖) ω := by
  unfold tail
  by_cases h : lev L < ‖B ω‖
  · simp only [h, ↓reduceIte]
    rw [Set.indicator_of_mem (show ω ∈ {x | lev L < ‖B x‖} from h)]
  · simp only [h, ↓reduceIte]
    rw [Set.indicator_of_notMem (show ω ∉ {x | lev L < ‖B x‖} from h)]; simp

/-- The chain of the tails is a product of tails of the chain factors. -/
theorem chainProd_tail_eq_prod (B B' : Ω → ℂ) (τ τ' : Ω → Ω) (N L : ℕ) (ω : Ω) :
    chainProd (tail B L) (tail B' L) τ τ' N ω =
      ∏ ℓ : Fin (2 * N), tail (chainFactor B B' τ τ' ℓ) L ω := by
  rw [chainProd_eq_prod]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  unfold chainFactor
  split_ifs <;> rfl

end Pointwise

/-! ## `Polar` and `PolarTail` on the limit law -/

section LawPolarSec

variable {d : ℕ} [MomentScales d] {T : TestFamily d} {hd : 2 < d} {Θ : (ℕ → ℝ) → (ℕ → ℝ)}
  {hΘ : MeasurePreserving Θ (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd : Measure (ℕ → ℝ))}
  {V : Submodule ℂ (Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)))}

variable (T hd) in
/-- **The input of eq. `(polar)` on the limit law** for every block of a family at exponent `N`:
the `2N` chain factors are a.e. strongly measurable, and every signed sum of them is a test field
`X(a) + i X(b)` with `a, b` of box `A` and sup bound `Bd` (Qiu, proof of `eq:polar`). -/
def LawPolarData (S : TruncBlocks Θ hΘ V) (N A : ℕ) (Bd : ℝ) : Prop :=
  ∀ n, (∀ ℓ : Fin (2 * N), AEStronglyMeasurable (chainFactor (S.B n) (S.B' n) (S.τ n) (S.τ' n) ℓ)
      (isingLaw T hd : Measure (ℕ → ℝ))) ∧
    ∀ ε : Fin (2 * N) → Bool, ∃ a b : ℕ, T.A a = A ∧ T.A b = A ∧ (∀ y, |T.f a y| ≤ Bd) ∧
      (∀ y, |T.f b y| ≤ Bd) ∧
      (fun x => ∑ ℓ, sgn (ε ℓ) * chainFactor (S.B n) (S.B' n) (S.τ n) (S.τ' n) ℓ x)
        =ᵐ[(isingLaw T hd : Measure (ℕ → ℝ))] fun x => (x a : ℂ) + Complex.I * x b

/-- `polarConst` grows with the moment `r`. -/
theorem polarConst_mono_r (d A : ℕ) {B : ℝ} (hB : 0 ≤ B) {r r' : ℕ} (hr : r ≤ r') :
    polarConst d A r B ≤ polarConst d A r' B := by
  unfold polarConst
  have h1 : Real.sqrt (boxConst d A * r) ≤ Real.sqrt (boxConst d A * r') :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (boxConst_nonneg d A))
  have h2 : 0 ≤ 4 * Real.exp 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) hB

/-- **eq. `(polar)` for the blocks** from `LawPolarData` (`LawPolar.polar_law`). -/
theorem polar_of_lawPolarData (S : TruncBlocks Θ hΘ V) {N A : ℕ} {Bd M : ℝ} (hN : 1 ≤ N)
    (hB0 : 0 ≤ Bd) (h : LawPolarData T hd S N A Bd) (hM : polarConst d A 2 Bd ≤ M) :
    S.Polar N M := by
  intro n
  obtain ⟨hF, hsum⟩ := h n
  obtain ⟨hm, hle⟩ := polar_law T hd (S.B n) (S.B' n) (S.τ n) (S.τ' n) N hN hB0 hF hsum
  refine ⟨hm, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact pow_le_pow_left₀ (polarConst_nonneg d A 2 hB0) hM _

/-- The tail gain `δ_L = (K₄ / (L + 1))^{1/(2N)}`. -/
noncomputable def tailGain (K₄ : ℝ) (N L : ℕ) : ℝ := (K₄ / lev L) ^ (1 / (2 * N : ℝ))

theorem tailGain_nonneg {K₄ : ℝ} (hK₄ : 0 ≤ K₄) (N L : ℕ) : 0 ≤ tailGain K₄ N L :=
  Real.rpow_nonneg (div_nonneg hK₄ (lev_pos L).le) _

theorem tailGain_pos {K₄ : ℝ} (hK₄ : 0 < K₄) (N L : ℕ) : 0 < tailGain K₄ N L :=
  Real.rpow_pos_of_pos (div_pos hK₄ (lev_pos L)) _

theorem tendsto_tailGain (K₄ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (tailGain K₄ N) atTop (𝓝 0) := by
  have hlev : Tendsto (fun L : ℕ => lev L) atTop atTop := by
    unfold lev
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun L : ℕ => K₄ / lev L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlev
  have hp : 0 < 1 / (2 * N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have := h0.rpow_const (p := 1 / (2 * N : ℝ)) (Or.inr hp.le)
  rwa [Real.zero_rpow hp.ne'] at this

/-- **eq. `(polar)` for the tails** from `LawPolarData` and `‖B_n‖₄ ≤ K₄`
(`LawPolar.polar_law_trunc` with `β = tail B_n`, `β₀ = B_n`, `β' = B'_n`, then `tail B'_n` for
`B'_n` by `chainProd_norm_le`). -/
theorem polarTail_of_lawPolarData (S : TruncBlocks Θ hΘ V) {N A : ℕ} {Bd M K₄ : ℝ} (hN : 1 ≤ N)
    (hB0 : 0 ≤ Bd) (hK₄ : 0 ≤ K₄) (h : LawPolarData T hd S N A Bd)
    (h4 : ∀ n, eLpNorm (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal K₄)
    (hM : polarConst d A 4 Bd ≤ M) (L : ℕ) :
    S.PolarTail N L (M * tailGain K₄ N L) := by
  intro n
  obtain ⟨hF, hsum⟩ := h n
  obtain ⟨hm, hle⟩ := polar_law_trunc T hd (tail (S.B n) L) (S.B n) (S.B' n) (S.τ n) (S.τ' n)
    (S.hτ n) (S.hτ' n) N hN hB0 (lev_pos L) hK₄ (aestronglyMeasurable_tail (S.hB n) L) (S.hB n)
    (Eventually.of_forall (norm_tail_le_indicator (S.B n) L)) (h4 n) hF hsum
  have hpt : ∀ ω, ‖chainProd (tail (S.B n) L) (tail (S.B' n) L) (S.τ n) (S.τ' n) N ω‖ ≤
      ‖chainProd (tail (S.B n) L) (S.B' n) (S.τ n) (S.τ' n) N ω‖ :=
    chainProd_norm_le _ _ N (fun _ => le_rfl) (norm_tail_le (S.B' n) L)
  have hmeas : AEStronglyMeasurable (chainProd (tail (S.B n) L) (tail (S.B' n) L) (S.τ n)
      (S.τ' n) N) (isingLaw T hd : Measure (ℕ → ℝ)) := by
    rw [show chainProd (tail (S.B n) L) (tail (S.B' n) L) (S.τ n) (S.τ' n) N =
        fun ω => ∏ ℓ : Fin (2 * N), tail (chainFactor (S.B n) (S.B' n) (S.τ n) (S.τ' n) ℓ) L ω
      from funext (chainProd_tail_eq_prod _ _ _ _ N L)]
    exact Finset.aestronglyMeasurable_fun_prod _ fun ℓ _ => aestronglyMeasurable_tail (hF ℓ) L
  refine ⟨hm.of_le hmeas (Eventually.of_forall hpt), ?_⟩
  refine (eLpNorm_mono hmeas hpt).trans (hle.trans (ENNReal.ofReal_le_ofReal ?_))
  refine pow_le_pow_left₀ (mul_nonneg (polarConst_nonneg d A 4 hB0) ?_) ?_ _
  · exact tailGain_nonneg hK₄ N L
  · exact mul_le_mul_of_nonneg_right hM (tailGain_nonneg hK₄ N L)

variable [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **Eq. `(two)` on the limit law with eq. `(polar)` wired in** (Qiu `sec:two`):
`TruncatedEvenLaw.eq_two_of_polar_truncations_qiu` with the reflection space over `isingLaw T hd`,
`Polar` from `polar_of_lawPolarData` and `PolarTail` from `polarTail_of_lawPolarData` with
`δ α k L = tailGain (K₄ α k) (N k) L`. Per block family `(α, k, j)` this asks for `LawPolarData`
(box `A`, sup bound `Bd`), `‖B_n‖₄ ≤ K₄ α k` uniformly in `j` and `n`, and the one cost condition
`polarConst d A 4 Bd ≤ costM` (the `r = 2` one follows, `polarConst_mono_r`). -/
theorem eq_two_of_lawPolar_qiu {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ')) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (hl : 4 < l) (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ'))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hN1 : ∀ k, 1 ≤ N k) (hNK : ∀ k, K₀ * Real.exp (μ' * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (hB : ∀ α, ‖B α‖ ≤ 1) (Sm Sp : ℝ → ℕ → ℤ → TruncBlocks Θ hΘ V)
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (hWm : ∀ α k j, CoeffDecay (Wm α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWp : ∀ α k j, CoeffDecay (Wp α k j) (π / (2 * μ')) (Y₀ k) C₀)
    (hWm4 : ∀ α k j, RealL4 (Wm α k j) (π / (2 * μ')) C₁)
    (hWp4 : ∀ α k j, RealL4 (Wp α k j) (π / (2 * μ')) C₁)
    (Am Ap : ℝ → ℕ → ℤ → ℕ) (Bm Bp : ℝ → ℕ → ℤ → ℝ) (hBm : ∀ α k j, 0 ≤ Bm α k j)
    (hBp : ∀ α k j, 0 ≤ Bp α k j)
    (hdm : ∀ α k j, LawPolarData T hd (Sm α k j) (N k) (Am α k j) (Bm α k j))
    (hdp : ∀ α k j, LawPolarData T hd (Sp α k j) (N k) (Ap α k j) (Bp α k j))
    (K₄ : ℝ → ℕ → ℝ) (hK₄ : ∀ α k, 0 < K₄ α k)
    (hm4 : ∀ α k j n, eLpNorm ((Sm α k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k))
    (hp4 : ∀ α k j n, eLpNorm ((Sp α k j).B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (K₄ α k))
    (hcm : ∀ α k j, polarConst d (Am α k j) 4 (Bm α k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
    (hcp : ∀ α k j, polarConst d (Ap α k j) 4 (Bp α k j) ≤ costM C cs μ' (Y₀ k) (a k) j)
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
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) :=
  eq_two_of_polar_truncations_qiu hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hY₀ hNK ha
    hlog B hB Sm Sp Wm Wp hWm hWp hWm4 hWp4
    (fun α k j => polar_of_lawPolarData _ (hN1 k) (hBm α k j) (hdm α k j)
      ((polarConst_mono_r d _ (hBm α k j) (by norm_num)).trans (hcm α k j)))
    (fun α k j => polar_of_lawPolarData _ (hN1 k) (hBp α k j) (hdp α k j)
      ((polarConst_mono_r d _ (hBp α k j) (by norm_num)).trans (hcp α k j)))
    (δ := fun α k L => tailGain (K₄ α k) (N k) L)
    (fun α k L => tailGain_pos (hK₄ α k) _ L) (fun α k => tendsto_tailGain _ (hN1 k))
    (fun α k j L => polarTail_of_lawPolarData _ (hN1 k) (hBm α k j) (hK₄ α k).le (hdm α k j)
      (hm4 α k j) (hcm α k j) L)
    (fun α k j L => polarTail_of_lawPolarData _ (hN1 k) (hBp α k j) (hK₄ α k).le (hdp α k j)
      (hp4 α k j) (hcp α k j) L)
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR hreal

end LawPolarSec

end StatMech.Ising.Scaling.TruncatedEvenLawPolar
