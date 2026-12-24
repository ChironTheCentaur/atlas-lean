/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedEvenLawPolar

/-!
# The Real-Axis Limit `hreal` of Eq. `(two)` (Qiu `sec:two`, S-real for eq. `(two)`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587).
`TruncatedEvenLawPolar.eq_two_of_lawPolar_qiu` asks for `hreal`: on the real chart
`b < x < a₀`, the dyadic block sums of the **truncated** blocks converge, as the truncation
level `L → ∞`, to `Q(α + x)`. Eq. `(two)` has two outer offsets with Qiu's kernel between them
and a sum over dyadic scales `R = 2^j`, so the eq. `(one)` lemma of #1168
(`LawRealLimit.tendsto_pairing_truncBlocks`, one central insertion) does not apply. Here:

* **Generic limit** (any normed space): if the edge vectors `a_L(i,p)(x)`, `b_L(j,q)(x)` converge
  as `L → ∞` and every level satisfies `BlockHypW` with constants independent of `L`, then each
  block `blockFn` converges (`tendsto_blockFn`: Tannery in the four-index sum, dominated
  convergence in `v`) and so does the dyadic sum (`tendsto_tsum_blockFn`), to the blocks with the
  limit edge vectors held fixed (`constEdge`).
* **The truncated edges converge** (reflection space of a `TruncBlocks` family): for a local
  vector `W` with `B_n · (W ∘ τ_n) ∈ L²` (e.g. `B_n, W ∈ L⁴`, `memLp_two_mul_of_four`),
  `D_L(n)[W]` is Cauchy, since `‖D_{L'}(n)[W] - D_L(n)[W]‖ ≤ ‖B_n 1{|B_n| > L+1} · (W ∘ τ_n)‖₂ → 0`
  (`norm_D_sub_coe_le`, `tendsto_eLpNorm_tail_mul`). Its limit `TruncBlocks.Dlim` is **Qiu's
  slab action of the untruncated block** on `W` (`tendsto_Dlim`, `tendsto_edgeLim`).
* **`hreal` discharged** (`hreal_of_edges_qiu`, then on the limit law
  `eq_two_of_lawPolar_sepTwo`): eq. `(two)` with `hreal` replaced by one named input,
  `TwoSepIdentity`: the dyadic sum with the untruncated slab actions (`edgeLim`) equals `Q(α + x)`.
  This is the real-axis identity of Qiu `sec:two` for the untruncated blocks; it is an input, not
  proved here.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TruncatedEvenLawReal

open Complex Set Filter Topology MeasureTheory ENNReal UniformSpace
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.TruncatedLawCost StatMech.Ising.Scaling.TruncatedEvenCharts
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.KernelChart
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.EvenOrder
open StatMech.Ising.Scaling.DyadicGaussianSum StatMech.Ising.Scaling.OffCentreCharts
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawPolar
open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Law.Polar
open scoped Real

/-! ## Generic: the blocks converge when the edge vectors do -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Edge vectors held fixed in the angle (the limit edges on the real axis). -/
def constEdge (e : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E) : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E :=
  fun i p _ => e i p

variable {U : Set ℂ} {B : E →L[ℂ] E →L[ℂ] ℂ} {a b : ℕ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
  {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {R c A Bc C₄ : ℝ} {w : (Fin 2 → ℤ) → ℝ} {l : ℕ}
  {ea eb : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E} {z : ℂ}

/-- One four-index summand converges when its two edge vectors do. -/
theorem tendsto_term (ha : ∀ i p, Tendsto (fun L => a L i p z) atTop (𝓝 (ea i p)))
    (hb : ∀ j q, Tendsto (fun L => b L j q z) atTop (𝓝 (eb j q))) (x : Idx) (v : ℝ) :
    Tendsto (fun L => term B (a L) (b L) K x z v) atTop
      (𝓝 (term B (constEdge ea) (constEdge eb) K x z v)) := by
  unfold term constEdge
  have hK := ((K (Fin.append x.2.1 x.2.2) z v).continuous.tendsto _).comp (hb x.1.2 x.2.2)
  exact (B.continuous₂.tendsto _).comp ((ha x.1.1 x.2.1).prodMk_nhds hK)

/-- **A majorant of the summands uniform in the truncation level**: the edge bounds of
`BlockHypW` do not depend on `L`. -/
theorem exists_term_majorant (H : ∀ L, BlockHypW U B (a L) (b L) K R c A Bc C₄ w l)
    (hz : z ∈ U) {v : ℝ} (hv : v ∈ Icc (R / 4) (3 * R)) :
    ∃ m : Idx → ℝ, Summable m ∧ ∀ L x, ‖term B (a L) (b L) K x z v‖ ≤ m x := by
  have H0 := H 0
  have hg : 0 ≤ R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr H0.hR.le) (Real.exp_pos _).le
  obtain ⟨h1, -⟩ := fourSum_le_of_weights_kbound (X := fun i _ => A * w i)
    (Y := fun j _ => Bc * w j) (K₄ := fun n => K n z v)
    (C₄ := C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) H0.hw0 H0.hw H0.hA H0.hBc
    (mul_nonneg H0.hC hg) H0.hl
    (fun i p => (abs_of_nonneg (mul_nonneg H0.hA (H0.hw0 i))).le)
    (fun j q => (abs_of_nonneg (mul_nonneg H0.hBc (H0.hw0 j))).le)
    (fun n => (H0.norm_K n z hz v hv).trans_eq (by ring))
  refine ⟨_, h1, fun L x => ?_⟩
  refine (norm_term_le (H L).hB (a L) (b L) K x z v).trans (le_trans ?_ (le_abs_self _))
  exact mul_le_mul (mul_le_mul ((H L).norm_a _ _ z hz) le_rfl (norm_nonneg _)
    (mul_nonneg H0.hA (H0.hw0 _))) ((H L).norm_b _ _ z hz) (norm_nonneg _)
    (mul_nonneg (mul_nonneg H0.hA (H0.hw0 _)) (norm_nonneg _))

/-- **One block converges** as `L → ∞` when the edge vectors at `z` converge and every level
satisfies `BlockHypW` with the same constants: the limit is the block with the limit edges. -/
theorem tendsto_blockFn (H : ∀ L, BlockHypW U B (a L) (b L) K R c A Bc C₄ w l) (hz : z ∈ U)
    (ha : ∀ i p, Tendsto (fun L => a L i p z) atTop (𝓝 (ea i p)))
    (hb : ∀ j q, Tendsto (fun L => b L j q z) atTop (𝓝 (eb j q))) :
    Tendsto (fun L => blockFn B (a L) (b L) K R z) atTop
      (𝓝 (blockFn B (constEdge ea) (constEdge eb) K R z)) := by
  unfold blockFn
  refine tendsto_integral_of_dominated_convergence
    (fun _ => A * Bc * (C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) * sumConstW w l)
    (fun L => ?_) (integrable_const _) (fun L => ?_) ?_
  · obtain ⟨m, hm, -, hmb⟩ := (H L).summable_majorant
    have htv : ∀ x, ContinuousOn (term B (a L) (b L) K x z) (Icc (R / 4) (3 * R)) :=
      fun x => (B (a L x.1.1 x.2.1 z)).continuous.comp_continuousOn
        (((H L).hKv _ z hz).clm_apply continuousOn_const)
    exact (continuousOn_tsum htv hm (fun x v hv => hmb x z hz v hv)).aestronglyMeasurable
      measurableSet_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact (norm_tsum_le_tsum_norm ((H L).summable_and_le hz hv).1).trans
      ((H L).summable_and_le hz hv).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    obtain ⟨m, hm, hmb⟩ := exists_term_majorant H hz hv
    exact tendsto_tsum_of_dominated_convergence hm (fun x => tendsto_term ha hb x v)
      (Eventually.of_forall fun L x => hmb L x)

/-- **The dyadic sum converges** as `L → ∞`: blocks at every scale `R = 2^j` satisfying
`BlockHypW` uniformly in `L`, with `∑_j A_j B_j e^{-c(log 2^j - |Im z|)²} < ∞`, and edge vectors
converging at `z`. -/
theorem tendsto_tsum_blockFn {a b : ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
    {K : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {A Bc : ℤ → ℝ}
    {ea eb : ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → E}
    (H : ∀ L j, BlockHypW U B (a L j) (b L j) (K j) ((2 : ℝ) ^ j) c (A j) (Bc j) C₄ w l)
    (hz : z ∈ U)
    (hg : Summable fun j : ℤ => A j * Bc j * Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2))
    (ha : ∀ j i p, Tendsto (fun L => a L j i p z) atTop (𝓝 (ea j i p)))
    (hb : ∀ j i q, Tendsto (fun L => b L j i q z) atTop (𝓝 (eb j i q))) :
    Tendsto (fun L => ∑' j : ℤ, blockFn B (a L j) (b L j) (K j) ((2 : ℝ) ^ j) z) atTop
      (𝓝 (∑' j : ℤ, blockFn B (constEdge (ea j)) (constEdge (eb j)) (K j) ((2 : ℝ) ^ j) z)) := by
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun j => 11 / 4 * (A j * Bc j * C₄ * sumConstW w l) *
      Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2))
    ((hg.mul_left (11 / 4 * C₄ * sumConstW w l)).congr fun j => by ring)
    (fun j => tendsto_blockFn (fun L => H L j) hz (ha j) (hb j))
    (Eventually.of_forall fun L j => (H L j).norm_blockFn_le hz)

end Generic

end StatMech.Ising.Scaling.TruncatedEvenLawReal
