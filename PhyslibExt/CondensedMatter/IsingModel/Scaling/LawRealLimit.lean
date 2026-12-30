/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairingHalf
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Removing the Truncation on the Real Axis (rung SR3a of S-real)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`: the bounded slab action is that of the TRUNCATED block
`B_{j,n} 1{|h² B_{j,n}| ≤ L}`, and the truncation is removed as `L → ∞`. On the real chart the
paired term is an expectation (`LawPairing.lawB_truncSlab`):
`𝓑(W⁻_p, D_L(p+q) W⁺_q) = 𝔼[W⁻_p(Θω) · b_L(p+q)(ω) · W⁺_q(τ ω)]`.

This file proves the limit `L → ∞` of the whole chart function on the real axis:

* `norm_integral_triple_le`, `integrable_triple`: Hölder `(4, 2, 4)` for the triple product;
* `tendsto_lawB_truncSlab`: one term converges (dominated convergence in `ω`, with
  `‖b_L‖ ≤ ‖β‖` a.e. and `L⁴` outer representatives) to `𝔼[W⁻_p(Θω) β(ω) W⁺_q(τω)]`;
* `norm_lawB_truncSlab_le`: the uniform term bound `C_m w(p) · C_β · C₁ w(q)`;
* `tendsto_tsum_lawB_truncSlab`: the double sum converges (Tannery: dominated convergence for
  series, the bound summable over `(p, q)`);
* `tendsto_pairing_lawChartPairing`: the same for `(lawChartPairing (S L)).pairing x`;
* on the limit law, the truncated continuous blocks `truncBlocks F B (L+1)` converge a.e. to the
  blocks (`tendsto_truncBlocks`), so the whole statement holds with `β n = B.blk n ∘ restr`
  (`tendsto_pairing_truncBlocks`).

What remains for `hreal` of `TruncatedCharts.eq_one_of_truncations` is the identification of the
limit `∑_{p,q} 𝔼[W⁻_p(Θ·) B_{p+q} W⁺_q(τ_{p+q} ·)]` with `Q(α + x)`: the offset Fourier
resummation (`RealAxisPairing.hasSum_offsetCoeff`), linearity a.e. of the smeared field, and
stationarity (rung SR3b).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawPairing

open Filter Topology UniformSpace MeasureTheory ENNReal Complex Set
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open scoped NNReal ComplexConjugate Real

/-! ## Hölder `(4, 2, 4)` -/

section Holder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Hölder `(4, 2, 4)`**: `‖f g h‖₁ ≤ ‖f‖₄ ‖g‖₂ ‖h‖₄`. -/
theorem eLpNorm_triple_le {f g h : Ω → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) {Cf Cg Ch : ℝ}
    (hf4 : eLpNorm f 4 μ ≤ ENNReal.ofReal Cf) (hg2 : eLpNorm g 2 μ ≤ ENNReal.ofReal Cg)
    (hh4 : eLpNorm h 4 μ ≤ ENNReal.ofReal Ch) :
    eLpNorm (fun ω => f ω * (g ω * h ω)) 1 μ ≤
      ENNReal.ofReal Cf * ENNReal.ofReal Cg * ENNReal.ofReal Ch := by
  have hmul : ∀ (u v : Ω → ℂ), ∀ᵐ ω ∂μ, ‖u ω * v ω‖ ≤ (1 : ℝ≥0) * ‖u ω‖ * ‖v ω‖ := fun u v =>
    ae_of_all _ fun ω => by simp
  have := holderTriple_four_four_two
  have h42 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    (fun x y : ℂ => x * y) 1 continuous_mul hf hh (hmul _ _)
  have h21 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
    (fun x y : ℂ => x * y) 1 continuous_mul (hf.mul hh) hg (hmul _ _)
  simp only [ENNReal.coe_one, one_mul] at h42 h21
  have heq : (fun ω => f ω * (g ω * h ω)) = fun ω => (f * h) ω * g ω := by
    funext ω; simp only [Pi.mul_apply]; ring
  rw [heq]
  calc _ ≤ eLpNorm (f * h) 2 μ * eLpNorm g 2 μ := h21
    _ ≤ (ENNReal.ofReal Cf * ENNReal.ofReal Ch) * ENNReal.ofReal Cg :=
        mul_le_mul' (h42.trans (mul_le_mul' hf4 hh4)) hg2
    _ = _ := by ring

theorem integrable_triple {f g h : Ω → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) {Cf Cg Ch : ℝ}
    (hf4 : eLpNorm f 4 μ ≤ ENNReal.ofReal Cf) (hg2 : eLpNorm g 2 μ ≤ ENNReal.ofReal Cg)
    (hh4 : eLpNorm h 4 μ ≤ ENNReal.ofReal Ch) :
    Integrable (fun ω => f ω * (g ω * h ω)) μ :=
  memLp_one_iff_integrable.1 ((eLpNorm_triple_le hf hg hh hf4 hg2 hh4).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top) ofReal_lt_top))

theorem norm_integral_triple_le {f g h : Ω → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) {Cf Cg Ch : ℝ}
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch)
    (hf4 : eLpNorm f 4 μ ≤ ENNReal.ofReal Cf) (hg2 : eLpNorm g 2 μ ≤ ENNReal.ofReal Cg)
    (hh4 : eLpNorm h 4 μ ≤ ENNReal.ofReal Ch) :
    ‖∫ ω, f ω * (g ω * h ω) ∂μ‖ ≤ Cf * Cg * Ch := by
  have hint : ‖∫ ω, f ω * (g ω * h ω) ∂μ‖ₑ ≤
      ENNReal.ofReal Cf * ENNReal.ofReal Cg * ENNReal.ofReal Ch := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have he := eLpNorm_one_eq_lintegral_eNorm (μ := μ) (f := fun ω => f ω * (g ω * h ω))
      (hf.mul (hg.mul hh))
    rw [← he]
    exact eLpNorm_triple_le hf hg hh hf4 hg2 hh4
  have := (ENNReal.toReal_le_toReal (by simp)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top) ofReal_ne_top)).2 hint
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf,
    ENNReal.toReal_ofReal hCg, ENNReal.toReal_ofReal hCh] at this

end Holder

/-! ## The limit of the truncated pairing on the real axis -/

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (Θ : Ω → Ω) (hΘ : MeasurePreserving Θ μ μ) {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
  (hVs : ∀ a ∈ V, star a ∈ V)

/-- The expectation form of one truncated term, with the shift `τ` of block `n` fixed. -/
theorem lawB_slabData_D (S : SlabData Θ hΘ V) (n : ℤ × ℤ) {τ : Ω → Ω} (hτ : S.τ n = τ)
    (a c : OSVec (reflL2 Θ hΘ) V) :
    lawB Θ hΘ hVs a (S.D n c) = ∫ ω, a.vec (Θ ω) * (S.b n ω * c.vec (τ ω)) ∂μ := by
  rw [SlabData.D, lawB_truncSlab, hτ]

/-- **One term, uniformly in the truncation**: `|𝓑(A, D_L(n) C)| ≤ C_A C_β C_C`. -/
theorem norm_lawB_truncSlab_le (S : SlabData Θ hΘ V) (n : ℤ × ℤ) (β : Ω → ℂ)
    (hdom : ∀ᵐ ω ∂μ, ‖S.b n ω‖ ≤ ‖β ω‖) {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ2 : eLpNorm β 2 μ ≤ ENNReal.ofReal Cβ) (a c : OSVec (reflL2 Θ hΘ) V) {Ca Cc : ℝ}
    (hCa : 0 ≤ Ca) (hCc : 0 ≤ Cc) (ha4 : eLpNorm (a.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal Ca)
    (hc4 : eLpNorm (c.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal Cc) :
    ‖lawB Θ hΘ hVs a (S.D n c)‖ ≤ Ca * Cβ * Cc := by
  rw [lawB_slabData_D Θ hΘ hVs S n rfl]
  refine norm_integral_triple_le ((Lp.aestronglyMeasurable _).comp_measurePreserving hΘ)
    (Lp.aestronglyMeasurable _) ((Lp.aestronglyMeasurable _).comp_measurePreserving (S.hτ n))
    hCa hCβ hCc ?_ ((eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hdom).trans hβ2) ?_
  · rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hΘ]
    exact ha4
  · rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) (S.hτ n)]
    exact hc4

/-- **One term converges as the truncation is removed** (dominated convergence in `ω`): if the
truncated blocks `b_L(n)` converge a.e. to `β`, are dominated by `‖β‖`, `β ∈ L²`, the shift is the
same for every `L`, and the outer vectors are in `L⁴`, then
`𝓑(A, D_L(n) C) → 𝔼[A(Θω) β(ω) C(τω)]`. -/
theorem tendsto_lawB_truncSlab (S : ℕ → SlabData Θ hΘ V) (n : ℤ × ℤ) (τ : Ω → Ω)
    (hτ : ∀ L, (S L).τ n = τ) (β : Ω → ℂ) (hβm : AEStronglyMeasurable β μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun L => (S L).b n ω) atTop (𝓝 (β ω)))
    (hdom : ∀ L, ∀ᵐ ω ∂μ, ‖(S L).b n ω‖ ≤ ‖β ω‖) {Cβ : ℝ}
    (hβ2 : eLpNorm β 2 μ ≤ ENNReal.ofReal Cβ) (a c : OSVec (reflL2 Θ hΘ) V) {Ca Cc : ℝ}
    (ha4 : eLpNorm (a.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal Ca)
    (hc4 : eLpNorm (c.vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal Cc) :
    Tendsto (fun L => lawB Θ hΘ hVs a ((S L).D n c)) atTop
      (𝓝 (∫ ω, a.vec (Θ ω) * (β ω * c.vec (τ ω)) ∂μ)) := by
  have hτm : MeasurePreserving τ μ μ := hτ 0 ▸ (S 0).hτ n
  simp_rw [fun L => lawB_slabData_D Θ hΘ hVs (S L) n (hτ L) a c]
  have haΘ : AEStronglyMeasurable (fun ω => a.vec (Θ ω)) μ :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving hΘ
  have hcτ : AEStronglyMeasurable (fun ω => c.vec (τ ω)) μ :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving hτm
  have ha4' : eLpNorm (fun ω => a.vec (Θ ω)) 4 μ ≤ ENNReal.ofReal Ca := by
    rw [show (fun ω => a.vec (Θ ω)) = a.vec ∘ Θ from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hΘ]
    exact ha4
  have hc4' : eLpNorm (fun ω => c.vec (τ ω)) 4 μ ≤ ENNReal.ofReal Cc := by
    rw [show (fun ω => c.vec (τ ω)) = c.vec ∘ τ from rfl,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hτm]
    exact hc4
  refine tendsto_integral_of_dominated_convergence
    (fun ω => ‖a.vec (Θ ω)‖ * (‖β ω‖ * ‖c.vec (τ ω)‖))
    (fun L => haΘ.mul ((Lp.aestronglyMeasurable _).mul hcτ)) ?_ (fun L => ?_) ?_
  · exact (integrable_triple haΘ hβm hcτ ha4' hβ2 hc4').norm.congr
      (ae_of_all _ fun ω => by simp only [norm_mul])
  · filter_upwards [hdom L] with ω h
    rw [norm_mul, norm_mul]
    gcongr
  · filter_upwards [hlim] with ω h
    exact tendsto_const_nhds.mul (h.mul tendsto_const_nhds)

/-- **The double sum converges as the truncation is removed** (Tannery): for outer vectors
`u p = [A p]`, `v q = [C q]` with `‖A p‖₄ ≤ C_m w(p)`, `‖C q‖₄ ≤ C₁ w(q)`, and blocks as in
`tendsto_lawB_truncSlab` with a uniform `L²` bound `C_β`,
`∑_{p,q} 𝓑(u p, D_L(p+q) v q) → ∑_{p,q} 𝔼[A_p(Θω) β_{p+q}(ω) C_q(τ_{p+q} ω)]`. -/
theorem tendsto_tsum_lawB_truncSlab (S : ℕ → SlabData Θ hΘ V) (τ : ℤ × ℤ → Ω → Ω)
    (hτ : ∀ L n, (S L).τ n = τ n) (β : ℤ × ℤ → Ω → ℂ) (hβm : ∀ n, AEStronglyMeasurable (β n) μ)
    (hlim : ∀ n, ∀ᵐ ω ∂μ, Tendsto (fun L => (S L).b n ω) atTop (𝓝 (β n ω)))
    (hdom : ∀ L n, ∀ᵐ ω ∂μ, ‖(S L).b n ω‖ ≤ ‖β n ω‖) {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ2 : ∀ n, eLpNorm (β n) 2 μ ≤ ENNReal.ofReal Cβ)
    (u v : ℤ × ℤ → Completion (OSVec (reflL2 Θ hΘ) V)) (A C : ℤ × ℤ → OSVec (reflL2 Θ hΘ) V)
    (hA : ∀ p, (A p : Completion (OSVec (reflL2 Θ hΘ) V)) = u p)
    (hC : ∀ q, (C q : Completion (OSVec (reflL2 Θ hΘ) V)) = v q) {Cm C₁ : ℝ} (hCm : 0 ≤ Cm)
    (hC₁ : 0 ≤ C₁)
    (hA4 : ∀ p, eLpNorm ((A p).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (Cm * fourierWeight p))
    (hC4 : ∀ q, eLpNorm ((C q).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁ * fourierWeight q)) :
    Tendsto (fun L => ∑' pq : (ℤ × ℤ) × (ℤ × ℤ),
        lawB Θ hΘ hVs (u pq.1) ((S L).D (pq.1 + pq.2) (v pq.2))) atTop
      (𝓝 (∑' pq : (ℤ × ℤ) × (ℤ × ℤ), ∫ ω, (A pq.1).vec (Θ ω) *
        (β (pq.1 + pq.2) ω * (C pq.2).vec (τ (pq.1 + pq.2) ω)) ∂μ)) := by
  simp_rw [← hA, ← hC]
  have hs : Summable fun pq : (ℤ × ℤ) × (ℤ × ℤ) =>
      Cm * fourierWeight pq.1 * Cβ * (C₁ * fourierWeight pq.2) := by
    have := (summable_fourierWeight.mul_left Cm).mul_of_nonneg
      (summable_fourierWeight.mul_left C₁) (fun p => mul_nonneg hCm (fourierWeight_nonneg p))
      (fun q => mul_nonneg hC₁ (fourierWeight_nonneg q))
    refine (this.mul_left Cβ).congr fun pq => ?_
    ring
  refine tendsto_tsum_of_dominated_convergence hs (fun pq => ?_)
    (Eventually.of_forall fun L pq => ?_)
  · exact tendsto_lawB_truncSlab Θ hΘ hVs S (pq.1 + pq.2) (τ (pq.1 + pq.2))
      (fun L => hτ L _) (β _) (hβm _) (hlim _) (fun L => hdom L _) (hβ2 _) (A pq.1) (C pq.2)
      (hA4 pq.1) (hC4 pq.2)
  · exact norm_lawB_truncSlab_le Θ hΘ hVs (S L) (pq.1 + pq.2) (β _) (hdom L _) hCβ
      (hβ2 _) (A pq.1) (C pq.2) (mul_nonneg hCm (fourierWeight_nonneg _))
      (mul_nonneg hC₁ (fourierWeight_nonneg _)) (hA4 pq.1) (hC4 pq.2)

/-- **The chart function on the real axis converges as the truncation is removed**:
`(lawChartPairing (S L)).pairing x → ∑_{p,q} 𝔼[A_p(Θω) β_{p+q}(ω) C_q(τ_{p+q} ω)]`, where `A p`,
`C q` are `L⁴` representatives of `Wm p x`, `Wp q x`. -/
theorem tendsto_pairing_lawChartPairing {μc a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (ha₀ : a₀ ≤ π / (2 * μc)) (S : ℕ → SlabData Θ hΘ V)
    (Wm Wp : ℤ × ℤ → ℂ → Completion (OSVec (reflL2 Θ hΘ) V))
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : ∀ L, ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((S L).D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤ C₁ * fourierWeight q * M ^ N)
    (τ : ℤ × ℤ → Ω → Ω) (hτ : ∀ L n, (S L).τ n = τ n) (β : ℤ × ℤ → Ω → ℂ)
    (hβm : ∀ n, AEStronglyMeasurable (β n) μ)
    (hlim : ∀ n, ∀ᵐ ω ∂μ, Tendsto (fun L => (S L).b n ω) atTop (𝓝 (β n ω)))
    (hdom : ∀ L n, ∀ᵐ ω ∂μ, ‖(S L).b n ω‖ ≤ ‖β n ω‖) {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ2 : ∀ n, eLpNorm (β n) 2 μ ≤ ENNReal.ofReal Cβ) (x : ℝ)
    (A C : ℤ × ℤ → OSVec (reflL2 Θ hΘ) V)
    (hA : ∀ p, (A p : Completion (OSVec (reflL2 Θ hΘ) V)) = Wm p x)
    (hC : ∀ q, (C q : Completion (OSVec (reflL2 Θ hΘ) V)) = Wp q x) {Cm' C₁' : ℝ} (hCm : 0 ≤ Cm')
    (hC₁ : 0 ≤ C₁')
    (hA4 : ∀ p, eLpNorm ((A p).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (Cm' * fourierWeight p))
    (hC4 : ∀ q, eLpNorm ((C q).vec : Ω → ℂ) 4 μ ≤ ENNReal.ofReal (C₁' * fourierWeight q)) :
    Tendsto (fun L => (lawChartPairing Θ hΘ hVs (K₀ := K₀) ha₀ (S L) Wm Wp hm hp
        (hcost L)).pairing x) atTop
      (𝓝 (∑' pq : (ℤ × ℤ) × (ℤ × ℤ), ∫ ω, (A pq.1).vec (Θ ω) *
        (β (pq.1 + pq.2) ω * (C pq.2).vec (τ (pq.1 + pq.2) ω)) ∂μ)) :=
  tendsto_tsum_lawB_truncSlab Θ hΘ hVs S τ hτ β hβm hlim hdom hCβ hβ2 (fun p => Wm p x)
    (fun q => Wp q x) A C hA hC hCm hC₁ hA4 hC4

end Limit

end StatMech.Ising.Scaling.LawPairing

/-! ## On the limit law: the truncated continuous blocks -/

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology UniformSpace
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.SlabCost
open scoped Real

variable {d : ℕ} {T : TestFamily d}
variable [hd' : Fact (2 < d)] {c : ChartMirror d} (F : FamilyReflection T c.real)

/-- `truncC (L + 1) z = z` eventually in `L : ℕ`. -/
theorem tendsto_truncC_nat (z : ℂ) :
    Tendsto (fun L : ℕ => truncC ((L : ℝ) + 1) z) atTop (𝓝 z) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop L₀] with L hL
  have : ‖z‖ ≤ (L : ℝ) + 1 := by
    have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  exact (truncC_of_le (by positivity) this).symm

/-- The slab data of the truncated continuous blocks at level `L + 1`, `L : ℕ`. -/
noncomputable abbrev truncSlabData [MomentScales d] (B : ContBlocks F) (L : ℕ) :=
  slabDataLaw F (truncBlocks F B (L := (L : ℝ) + 1) (by positivity))

/-- **The truncated blocks converge a.e. to the blocks** as the level `L + 1 → ∞`. -/
theorem tendsto_truncBlocks [MomentScales d] (B : ContBlocks F) (n : ℤ × ℤ) :
    ∀ᵐ x ∂(isingLaw T hd'.out : Measure (ℕ → ℝ)), Tendsto
      (fun L : ℕ => (truncSlabData F B L).b n x) atTop
      (𝓝 (B.blk n (restr (posIdx T c.real) x))) := by
  have h := ae_all_iff.2 fun L : ℕ => coeFn_cylLinf (T := T) (c := c)
    ((truncBlocks F B (L := (L : ℝ) + 1) (by positivity)).φ n)
  filter_upwards [h] with x hx
  refine (tendsto_truncC_nat (B.blk n (restr (posIdx T c.real) x))).congr fun L => ?_
  change _ = (cylLinf ((truncBlocks F B (L := (L : ℝ) + 1) (by positivity)).φ n) :
    (ℕ → ℝ) → ℂ) x
  rw [hx L]
  rfl

theorem aestronglyMeasurable_blk [MomentScales d] (B : ContBlocks F) (n : ℤ × ℤ) :
    AEStronglyMeasurable (fun x => B.blk n (restr (posIdx T c.real) x))
      (isingLaw T hd'.out : Measure (ℕ → ℝ)) :=
  ((B.hblk n).comp (continuous_restr _)).aestronglyMeasurable

/-- **SR3a on the limit law**: with the truncated continuous blocks at levels `L + 1`, the real-axis
chart function converges, as `L → ∞`, to `∑_{p,q} 𝔼[A_p(Θx) B_{p+q}(x) C_q(x ∘ σ_{p+q})]`, given a
uniform `L²` bound on the blocks and `L⁴` representatives of the outer coefficients. -/
theorem tendsto_pairing_truncBlocks [MomentScales d] {μc a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (ha₀ : a₀ ≤ π / (2 * μc)) (B : ContBlocks F) (Wm Wp : ℤ × ℤ → ℂ → lawE F)
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : ∀ L, ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((truncSlabData F B L).D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤
        C₁ * fourierWeight q * M ^ N)
    {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ2 : ∀ n, eLpNorm (fun x => B.blk n (restr (posIdx T c.real) x)) 2
      (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal Cβ) (x : ℝ)
    (A C : ℤ × ℤ → OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
      (halfV (T := T) (posIdx T c.real) hd'.out))
    (hA : ∀ p, (A p : lawE F) = Wm p x) (hC : ∀ q, (C q : lawE F) = Wp q x) {Cm' C₁' : ℝ}
    (hCm : 0 ≤ Cm') (hC₁ : 0 ≤ C₁')
    (hA4 : ∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (Cm' * fourierWeight p))
    (hC4 : ∀ q, eLpNorm ((C q).vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (C₁' * fourierWeight q)) :
    Tendsto (fun L => (lawChartPairing (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
        star_mem_halfV (K₀ := K₀) ha₀ (truncSlabData F B L) Wm Wp hm hp (hcost L)).pairing x)
      atTop (𝓝 (∑' pq : (ℤ × ℤ) × (ℤ × ℤ), ∫ ω, (A pq.1).vec (lawRefl F.θ ω) *
        (B.blk (pq.1 + pq.2) (restr (posIdx T c.real) ω) *
          (C pq.2).vec (lawRefl (B.σ (pq.1 + pq.2)) ω)) ∂(isingLaw T hd'.out : Measure (ℕ → ℝ)))) :=
  tendsto_pairing_lawChartPairing _ _ star_mem_halfV ha₀ (truncSlabData F B) Wm Wp hm hp hcost
    (fun n => lawRefl (B.σ n)) (fun _ _ => rfl) (fun n x => B.blk n (restr (posIdx T c.real) x))
    (aestronglyMeasurable_blk F B) (tendsto_truncBlocks F B)
    (fun _ n => norm_truncBlocks_le F B _ n) hCβ hβ2 x A C hA hC hCm hC₁ hA4 hC4

end StatMech.Ising.Scaling.Law
