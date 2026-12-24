/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawRealLimit
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RealAxisPairing

/-!
# The Offset Resummation of the Limit on the Real Axis (rung SR3b of S-real)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: "Fourier-expand both of them in `A` with the cutoffs above. The central
insertion for indices `p, q` is eq. `(block)` with `n = p + q`. Indeed the two phases are evaluated
at the same central position." The block of index `n` is the offset average
`B_n = ∫ ρ(A) e^{iπ n·A/2} Blk(A) dA` (`blockAvg`), and on the real chart the moment is the
`ρ`-average over the offset of the expectation of the outer vectors across the block at that offset.

`LawRealLimit` removed the truncation: the chart function tends to
`∑_{p,q} 𝔼[A_p(Θω) β_{p+q}(ω) C_q(τ ω)]`. This file resums that limit:

* `hasSum_trilinear`: for a bounded trilinear form `T` and absolutely summable families,
  `∑_{p,q} T(u_p, v_q, B_{p+q}) = ∫ ρ(A) T(∑_p e_p(A) u_p, ∑_q e_q(A) v_q, Blk(A)) dA` (the two
  phases at the same central position give the index `p + q`); the bounded-insertion
  `hasSum_pairing` of `RealAxisPairing` with the insertion moved into a third slot, so that it may
  be unbounded;
* `triForm Θ τ`: the form `T(f, h, g) = 𝔼[f(Θω) g(ω) h(τω)]`, bounded on `L⁴ × L⁴ × L²` (Hölder);
* `tendsto_pairing_of_offsetAverage`: **`hreal` of `TruncatedCharts.eq_one_of_truncations`** for
  `lawChartPairing`, from the truncation limit of `LawRealLimit`, the `L⁴` classes `u_p`, `v_q` of
  the outer representatives, the block identity `β_n = B_n` a.e. (linearity a.e. of the smeared
  field), the offset Fourier inversion `∑_p e_p(A) u_p = W⁻(A)` on `supp ρ`, and the averaged
  representative formula `Q(α + x) = ∫ ρ(A) T(W⁻(A), W⁺(A), Blk(A)) dA` (stationarity + Lemma
  `slab`, named input `hav`).

The slab shift `τ` is the same for every block index here (the slab sits between the mirror and its
shift, Qiu `lem:slab`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawPairing

open Filter Topology UniformSpace MeasureTheory ENNReal Complex Set
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.RealAxisPairing
open scoped NNReal ComplexConjugate Real

/-! ## The trilinear resummation -/

section Trilinear

variable {E₁ E₃ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [CompleteSpace E₃]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **The block of index `n`** (eq. `(block)`): the offset average
`∫ ρ(A) e^{iπ n·A/2} Blk(A) dA` (Bochner integral in `G`). -/
noncomputable def blockAvg (ρ : ℝ × ℝ → ℝ) (Blk : ℝ × ℝ → G) (n : ℤ × ℤ) : G :=
  ∫ A, ((ρ A : ℂ) * offsetChar n A) • Blk A

omit [CompleteSpace G] in
theorem integrable_blockAvg_integrand {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) {Blk : ℝ × ℝ → G}
    (hBm : AEStronglyMeasurable Blk) {K : ℝ} (hK : ∀ A, ‖Blk A‖ ≤ K) (n : ℤ × ℤ) :
    Integrable fun A => ((ρ A : ℂ) * offsetChar n A) • Blk A := by
  have h1 : Integrable fun A => (ρ A : ℂ) := hρ.ofReal
  have h2 : Integrable fun A => (ρ A : ℂ) * offsetChar n A :=
    h1.mul_bdd (c := 1) (continuous_offsetChar n).aestronglyMeasurable
      (Eventually.of_forall fun A => (norm_offsetChar n A).le)
  exact h2.smul_of_top_left (memLp_top_of_bound hBm K (Eventually.of_forall hK))

omit [CompleteSpace G] in
/-- `‖B_n‖ ≤ K ∫ |ρ|`. -/
theorem norm_blockAvg_le {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) {Blk : ℝ × ℝ → G} {K : ℝ}
    (hK : ∀ A, ‖Blk A‖ ≤ K) (n : ℤ × ℤ) :
    ‖blockAvg ρ Blk n‖ ≤ K * ∫ A, |ρ A| := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine (norm_integral_le_of_norm_le (hρ.abs.const_mul K)
    (Eventually.of_forall fun A => ?_)).trans_eq (integral_const_mul _ _)
  rw [norm_smul, norm_mul, norm_offsetChar, Complex.norm_real, Real.norm_eq_abs, mul_one,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hK A) (abs_nonneg _)

/-- **The diagonal resummation with the block in a third slot** (Qiu: "the central insertion for
indices `p, q` is eq. `(block)` with `n = p + q`; indeed the two phases are evaluated at the same
central position"). -/
theorem hasSum_trilinear (T : E₁ →L[ℂ] E₃ →L[ℂ] G →L[ℂ] ℂ) {CT : ℝ} (hCT : 0 ≤ CT)
    (hT : ∀ x y, ‖T x y‖ ≤ CT * ‖x‖ * ‖y‖) {ρ : ℝ × ℝ → ℝ}
    (hρ : Integrable ρ) {Blk : ℝ × ℝ → G} (hBm : AEStronglyMeasurable Blk) {K : ℝ}
    (hK : ∀ A, ‖Blk A‖ ≤ K) {u : ℤ × ℤ → E₁} {v : ℤ × ℤ → E₃}
    (hu : Summable fun p => ‖u p‖) (hv : Summable fun q => ‖v q‖) :
    HasSum (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => T (u pq.1) (v pq.2) (blockAvg ρ Blk (pq.1 + pq.2)))
      (∫ A, (ρ A : ℂ) *
        T (∑' p, offsetChar p A • u p) (∑' q, offsetChar q A • v q) (Blk A)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hprod : Summable fun pq : (ℤ × ℤ) × (ℤ × ℤ) => ‖u pq.1‖ * ‖v pq.2‖ :=
    hu.mul_of_nonneg hv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hc := integrable_blockAvg_integrand hρ hBm hK
  set term : (ℤ × ℤ) × (ℤ × ℤ) → ℝ × ℝ → ℂ := fun pq A =>
    T (u pq.1) (v pq.2) (((ρ A : ℂ) * offsetChar (pq.1 + pq.2) A) • Blk A) with hterm_def
  have hterm : ∀ pq, Integrable (term pq) := fun pq =>
    (T (u pq.1) (v pq.2)).integrable_comp (hc _)
  have hint : ∀ pq, ∫ A, term pq A = T (u pq.1) (v pq.2) (blockAvg ρ Blk (pq.1 + pq.2)) :=
    fun pq => (T (u pq.1) (v pq.2)).integral_comp_comm (hc _)
  have hbd : ∀ pq A, ‖term pq A‖ ≤ CT * K * (‖u pq.1‖ * ‖v pq.2‖) * |ρ A| := by
    intro pq A
    calc ‖term pq A‖
        ≤ ‖T (u pq.1) (v pq.2)‖ * ‖((ρ A : ℂ) * offsetChar (pq.1 + pq.2) A) • Blk A‖ :=
          (T (u pq.1) (v pq.2)).le_opNorm _
      _ ≤ (CT * ‖u pq.1‖ * ‖v pq.2‖) * (|ρ A| * K) := by
          refine mul_le_mul (hT _ _) ?_ (norm_nonneg _) (by positivity)
          rw [norm_smul, norm_mul, norm_offsetChar, Complex.norm_real, Real.norm_eq_abs, mul_one]
          gcongr
          exact hK A
      _ = _ := by ring
  have hnorm : Summable fun pq => ∫ A, ‖term pq A‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun pq => ?_) ((hprod.mul_left (CT * K)).mul_right (∫ A, |ρ A|))
    calc ∫ A, ‖term pq A‖
        ≤ ∫ A, CT * K * (‖u pq.1‖ * ‖v pq.2‖) * |ρ A| :=
          integral_mono (hterm pq).norm (hρ.abs.const_mul _) (fun A => hbd pq A)
      _ = CT * K * (‖u pq.1‖ * ‖v pq.2‖) * ∫ A, |ρ A| := integral_const_mul _ _
      _ = _ := by ring
  have hswap := integral_tsum_of_summable_integral_norm hterm hnorm
  have hpt : ∀ A, ∑' pq, term pq A =
      (ρ A : ℂ) * T (∑' p, offsetChar p A • u p) (∑' q, offsetChar q A • v q) (Blk A) := by
    intro A
    have hsu : Summable fun p => offsetChar p A • u p :=
      Summable.of_norm (by simpa [norm_smul, norm_offsetChar] using hu)
    have hsv : Summable fun q => offsetChar q A • v q :=
      Summable.of_norm (by simpa [norm_smul, norm_offsetChar] using hv)
    have hfib : ∀ pq, term pq A =
        (ρ A : ℂ) * T (offsetChar pq.1 A • u pq.1) (offsetChar pq.2 A • v pq.2) (Blk A) := by
      intro pq
      simp only [term, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← offsetChar_add]
      ring
    have hsum2 : Summable fun pq => term pq A :=
      Summable.of_norm_bounded ((hprod.mul_left (CT * K)).mul_right |ρ A|) (fun pq => hbd pq A)
    rw [hsum2.tsum_prod]
    simp_rw [hfib]
    have hinner : ∀ p, ∑' q, (ρ A : ℂ) * T (offsetChar p A • u p) (offsetChar q A • v q) (Blk A) =
        (ρ A : ℂ) * T (offsetChar p A • u p) (∑' q, offsetChar q A • v q) (Blk A) := by
      intro p
      rw [tsum_mul_left]
      congr 1
      exact (((ContinuousLinearMap.apply ℂ ℂ (Blk A)).comp
        (T (offsetChar p A • u p))).map_tsum hsv).symm
    simp_rw [hinner]
    rw [tsum_mul_left]
    congr 1
    exact (((ContinuousLinearMap.apply ℂ ℂ (Blk A)).comp
      (T.flip (∑' q, offsetChar q A • v q))).map_tsum hsu).symm
  have hsI : Summable fun pq => ∫ A, term pq A :=
    Summable.of_norm_bounded hnorm (fun pq => norm_integral_le_integral_norm _)
  have hfin := hsI.hasSum
  rw [hswap, integral_congr_ae (Eventually.of_forall hpt)] at hfin
  simp_rw [hint] at hfin
  exact hfin

end Trilinear

/-! ## The expectation form across the slab -/

section TriForm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

instance fact_one_le_four_ennreal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

attribute [local instance] holderTriple_four_four_two

variable (Θ τ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) (hτ : MeasurePreserving τ μ μ)

/-- **The form across the slab**: `T(f, h, g) = 𝔼[f(Θω) g(ω) h(τω)]`, bounded on `L⁴ × L⁴ × L²`
(Hölder `(4, 4, 2)` then the `L²` pairing). -/
noncomputable def triForm : Lp ℂ 4 μ →L[ℂ] Lp ℂ 4 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ (Lp ℂ 4 μ) (Lp ℂ 2 μ) (Lp ℂ 2 μ →L[ℂ] ℂ)
      ((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2)).comp
    (((ContinuousLinearMap.mul ℂ ℂ).holderL μ 4 4 2).bilinearComp
      (Lp.compMeasurePreservingₗᵢ ℂ Θ hΘ).toContinuousLinearMap
      (Lp.compMeasurePreservingₗᵢ ℂ τ hτ).toContinuousLinearMap)

theorem triForm_apply (f h : Lp ℂ 4 μ) (g : Lp ℂ 2 μ) :
    triForm Θ τ hΘ hτ f h g = ∫ ω, f (Θ ω) * (g ω * h (τ ω)) ∂μ := by
  simp only [triForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.holderL_apply_apply]
  refine integral_congr_ae ?_
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((Lp.compMeasurePreservingₗᵢ ℂ Θ hΘ).toContinuousLinearMap f)
    ((Lp.compMeasurePreservingₗᵢ ℂ τ hτ).toContinuousLinearMap h)
  filter_upwards [h1, Lp.coeFn_compMeasurePreserving f hΘ,
    Lp.coeFn_compMeasurePreserving h hτ] with ω h1 h2 h3
  simp only [ContinuousLinearMap.mul_apply'] at h1 ⊢
  rw [h1]
  change (Lp.compMeasurePreserving Θ hΘ f) ω * (Lp.compMeasurePreserving τ hτ h) ω * g ω = _
  rw [h2, h3]
  simp only [Function.comp_apply]
  ring

theorem norm_triForm_le (f h : Lp ℂ 4 μ) : ‖triForm Θ τ hΘ hτ f h‖ ≤ 1 * ‖f‖ * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [triForm_apply]
  have hn : ∀ {p : ℝ≥0∞} (k : Lp ℂ p μ), eLpNorm (k : Ω → ℂ) p μ ≤ ENNReal.ofReal ‖k‖ := by
    intro p k
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hf4 : eLpNorm (fun ω => f (Θ ω)) 4 μ ≤ ENNReal.ofReal ‖f‖ := by
    rw [show (fun ω => f (Θ ω)) = (f : Ω → ℂ) ∘ Θ from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hΘ]
    exact hn f
  have hh4 : eLpNorm (fun ω => h (τ ω)) 4 μ ≤ ENNReal.ofReal ‖h‖ := by
    rw [show (fun ω => h (τ ω)) = (h : Ω → ℂ) ∘ τ from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hτ]
    exact hn h
  refine (norm_integral_triple_le ((Lp.aestronglyMeasurable _).comp_measurePreserving hΘ)
    (Lp.aestronglyMeasurable _) ((Lp.aestronglyMeasurable _).comp_measurePreserving hτ)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hf4 (hn g) hh4).trans_eq ?_
  ring

end TriForm

/-! ## `hreal` from the averaged representative formula -/

section Hreal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
  (hVs : ∀ a ∈ V, star a ∈ V)

theorem norm_le_of_eLpNorm_le {p : ℝ≥0∞} {f : Lp ℂ p μ} {g : Ω → ℂ} (hfg : g =ᵐ[μ] f) {C : ℝ}
    (hC : 0 ≤ C) (h : eLpNorm g p μ ≤ ENNReal.ofReal C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, ← eLpNorm_congr_ae hfg]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- **`hreal` of `TruncatedCharts.eq_one_of_truncations` for `lawChartPairing`** (Qiu `sec:odd`,
real chart): the chart function of the truncated slab data tends, as the truncation is removed, to
`Q(α + x)`, given the hypotheses of `LawRealLimit.tendsto_pairing_lawChartPairing` with one shift
`τ` for all blocks, and
* `hu`, `hv`: the `L⁴` classes `u p`, `v q` of the outer representatives `A p`, `C q`;
* `hβ`: the block identity `β_n = ∫ ρ(A) e_n(A) Blk(A) dA` a.e. (linearity a.e. of the smeared
  field), for offset blocks `Blk A ∈ L²` with `‖Blk A‖ ≤ K`;
* `hinvm`, `hinvp`: the offset Fourier inversion `∑_p e_p(A) u_p = W⁻(A)` and
  `∑_q e_q(A) v_q = W⁺(A)` on `supp ρ` (`RealAxisPairing.hasSum_offsetCoeff`);
* `hav`: the averaged representative formula `Q(α + x) = ∫ ρ(A) 𝔼[W⁻(A)(Θω) Blk(A)(ω)
  W⁺(A)(τω)] dA` (stationarity + Lemma `slab`). -/
theorem tendsto_pairing_of_offsetAverage {μc a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (ha₀ : a₀ ≤ π / (2 * μc)) (S : ℕ → SlabData Θ hΘ V)
    (Wm Wp : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : ∀ L, ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((S L).D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N)
    (τ : Ω → Ω) (hτm : MeasurePreserving τ μ μ) (hτ : ∀ L n, (S L).τ n = τ)
    (β : ℤ × ℤ → Ω → ℂ)
    (hlim : ∀ n, ∀ᵐ ω ∂μ, Tendsto (fun L => (S L).b n ω) atTop (𝓝 (β n ω)))
    (hdom : ∀ L n, ∀ᵐ ω ∂μ, ‖(S L).b n ω‖ ≤ ‖β n ω‖) (x : ℝ)
    (A C : ℤ × ℤ → OSVec (reflL2 Θ hΘ) V)
    (hA : ∀ p, (A p : Completion (OSVec (reflL2 Θ hΘ) V)) = Wm p x)
    (hC : ∀ q, (C q : Completion (OSVec (reflL2 Θ hΘ) V)) = Wp q x) {Cm' C₁' : ℝ} (hCm : 0 ≤ Cm')
    (hC₁ : 0 ≤ C₁')
    (hA4 : ∀ p, eLpNorm ((A p).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (Cm' * fourierWeight p))
    (hC4 : ∀ q, eLpNorm ((C q).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁' * fourierWeight q))
    (u v : ℤ × ℤ → Lp ℂ 4 μ) (hu : ∀ p, ((A p).vec : Ω → ℂ) =ᵐ[μ] u p)
    (hv : ∀ q, ((C q).vec : Ω → ℂ) =ᵐ[μ] v q)
    {ρ : ℝ × ℝ → ℝ} (hρ : Integrable ρ) {Blk : ℝ × ℝ → Lp ℂ 2 μ}
    (hBm : AEStronglyMeasurable Blk) {K : ℝ} (hK : ∀ A, ‖Blk A‖ ≤ K)
    (hβ : ∀ n, β n =ᵐ[μ] ((blockAvg ρ Blk n : Lp ℂ 2 μ) : Ω → ℂ))
    (Wm4 Wp4 : ℝ × ℝ → Lp ℂ 4 μ)
    (hinvm : ∀ A, ρ A ≠ 0 → HasSum (fun p => offsetChar p A • u p) (Wm4 A))
    (hinvp : ∀ A, ρ A ≠ 0 → HasSum (fun q => offsetChar q A • v q) (Wp4 A))
    {Q : ℝ → ℂ} {α : ℝ}
    (hav : Q (α + x) = ∫ A, (ρ A : ℂ) * triForm Θ τ hΘ hτm (Wm4 A) (Wp4 A) (Blk A)) :
    Tendsto (fun L => (lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ (S L) Wm Wp hm hp
        (hcost L)).pairing x) atTop (𝓝 (Q (α + x))) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hCβ : 0 ≤ K * ∫ A, |ρ A| := mul_nonneg hK0 (integral_nonneg fun _ => abs_nonneg _)
  have hβm : ∀ n, AEStronglyMeasurable (β n) μ := fun n =>
    (Lp.aestronglyMeasurable _).congr (hβ n).symm
  have hβ2 : ∀ n, eLpNorm (β n) 2 μ ≤ ENNReal.ofReal (K * ∫ A, |ρ A|) := by
    intro n
    rw [eLpNorm_congr_ae (hβ n), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal (norm_blockAvg_le hρ hK n)
  have hlimit := tendsto_pairing_lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ S Wm Wp hm hp hcost
    (fun _ => τ) (fun L n => hτ L n) β hβm hlim hdom hCβ hβ2 x A C hA hC hCm hC₁ hA4 hC4
  convert hlimit using 2
  -- identify the limit
  have hterm : ∀ pq : (ℤ × ℤ) × (ℤ × ℤ), ∫ ω, (A pq.1).vec (Θ ω) *
      (β (pq.1 + pq.2) ω * (C pq.2).vec (τ ω)) ∂μ =
      triForm Θ τ hΘ hτm (u pq.1) (v pq.2) (blockAvg ρ Blk (pq.1 + pq.2)) := by
    intro pq
    rw [triForm_apply]
    refine integral_congr_ae ?_
    filter_upwards [hΘ.quasiMeasurePreserving.ae_eq_comp (hu pq.1), hβ (pq.1 + pq.2),
      hτm.quasiMeasurePreserving.ae_eq_comp (hv pq.2)] with ω h1 h2 h3
    simp only [Function.comp_apply] at h1 h3
    rw [h1, h2, h3]
  have hsu : Summable fun p => ‖u p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => norm_le_of_eLpNorm_le (hu p) (mul_nonneg hCm (fourierWeight_nonneg p)) (hA4 p))
      (summable_fourierWeight.mul_left Cm')
  have hsv : Summable fun q => ‖v q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => norm_le_of_eLpNorm_le (hv q) (mul_nonneg hC₁ (fourierWeight_nonneg q)) (hC4 q))
      (summable_fourierWeight.mul_left C₁')
  simp_rw [hterm]
  rw [(hasSum_trilinear (triForm Θ τ hΘ hτm) zero_le_one (norm_triForm_le Θ τ hΘ hτm) hρ hBm hK
    hsu hsv).tsum_eq, hav]
  refine integral_congr_ae (Eventually.of_forall fun B => ?_)
  by_cases h0 : ρ B = 0
  · simp [h0]
  simp only
  rw [(hinvm B h0).tsum_eq, (hinvp B h0).tsum_eq]

end Hreal

end StatMech.Ising.Scaling.LawPairing
