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

/-! ## The truncated edges converge in the reflection space -/

section Edge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- The tails decrease with the level: `|B 1{|B| > L'+1}| ≤ |B 1{|B| > L+1}|` for `L ≤ L'`. -/
theorem norm_tail_anti (B : Ω → ℂ) {L L' : ℕ} (hLL : L ≤ L') (ω : Ω) :
    ‖tail B L' ω‖ ≤ ‖tail B L ω‖ := by
  unfold tail
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (lev_mono hLL) h1) h2
  · simp
  · simp

/-- **The tail of a block times an `L²` partner tends to `0` in `L²`**: if `B · g ∈ L²`, then
`‖B 1{|B| > L+1} · g‖₂ → 0` (dominated convergence; the tail vanishes once `L + 1 ≥ |B(ω)|`). -/
theorem tendsto_eLpNorm_tail_mul {B g : Ω → ℂ} (hB : AEStronglyMeasurable B μ)
    (hg : AEStronglyMeasurable g μ) (hBg : MemLp (fun ω => B ω * g ω) 2 μ) :
    Tendsto (fun L => eLpNorm (fun ω => tail B L ω * g ω) 2 μ) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  refine (tendsto_congr fun L => eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2'
    ((aestronglyMeasurable_tail hB L).mul hg)).2 ?_
  have hfin : ∫⁻ ω, ‖B ω * g ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ ≠ ∞ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h2 h2' hBg.eLpNorm_lt_top).ne
  have hlim : Tendsto (fun L => ∫⁻ ω, ‖tail B L ω * g ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' _ (fun L => ?_) (fun L => ?_) hfin ?_
    · exact (((aestronglyMeasurable_tail hB L).mul hg).eNorm.pow_const _)
    · refine Eventually.of_forall fun ω => ?_
      change ‖tail B L ω * g ω‖ₑ ^ _ ≤ ‖B ω * g ω‖ₑ ^ _
      gcongr
      rw [eNorm_mul, eNorm_mul]
      gcongr
      exact eNorm_le_iff_norm_le.2 (norm_tail_le B L ω)
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      obtain ⟨L₀, hL₀⟩ := exists_nat_ge ‖B ω‖
      filter_upwards [eventually_ge_atTop L₀] with L hL
      have : ‖B ω‖ ≤ lev L := by
        unfold lev
        have : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      have ht : tail B L ω = 0 := by simp [tail, not_lt.2 this]
      rw [ht, zero_mul, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [lintegral_zero] at hlim
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- `L⁴ · L⁴ ⊆ L²` (Hölder), for the block and the shifted local vector. -/
theorem memLp_two_mul_of_four {f g : Ω → ℂ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω => f ω * g ω) 2 μ := by
  have := holderTriple_four_four_two
  exact hf.mul hg

variable {Θ : Ω → Ω} {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- `D_L(n)[W] = [b_L · (W ∘ τ_n)]` with `b_L = truncC (L + 1) ∘ B_n`. -/
theorem _root_.StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.D_coe
    (S : TruncBlocks Θ hΘ V) (L : ℕ) (n : ℤ × ℤ)
    (W : OSVec (reflL2 Θ hΘ) V) :
    S.D L n (W : Completion (OSVec (reflL2 Θ hΘ) V)) =
      ((mk (insertion (truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n) W.vec)
        (S.hV n L _ W.vec_mem) : OSVec (reflL2 Θ hΘ) V) :
          Completion (OSVec (reflL2 Θ hΘ) V)) :=
  truncSlab_coe Θ hΘ _ _ _ _ _ _ (S.hV n L) (S.hV' n L) (S.hadj n L) W

/-- **The truncation differences of one slab action on a local vector**:
`‖D_{L'}(n)[W] - D_L(n)[W]‖ ≤ ‖B_n 1{|B_n| > L+1} · (W ∘ τ_n)‖₂` for `L ≤ L'`. -/
theorem _root_.StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.norm_D_sub_coe_le
    (S : TruncBlocks Θ hΘ V) {L L' : ℕ} (hLL : L ≤ L')
    (n : ℤ × ℤ) (W : OSVec (reflL2 Θ hΘ) V)
    (hfin : eLpNorm (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) 2 μ ≠ ∞) :
    ‖S.D L' n (W : Completion (OSVec (reflL2 Θ hΘ) V)) -
        S.D L n (W : Completion (OSVec (reflL2 Θ hΘ) V))‖ ≤
      (eLpNorm (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) 2 μ).toReal := by
  rw [S.D_coe, S.D_coe]
  erw [← Completion.coe_sub, Completion.norm_coe]
  refine (norm_le _).trans ?_
  rw [vec_sub, vec_mk, vec_mk]
  have hsub : insertion (truncLp (S.B n) (S.hB n) L') (S.τ n) (S.hτ n) W.vec -
      insertion (truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n) W.vec =
      insertion (truncLp (S.B n) (S.hB n) L' - truncLp (S.B n) (S.hB n) L) (S.τ n) (S.hτ n)
        W.vec := by
    rw [insertion_sub]; rfl
  rw [hsub, Lp.norm_def]
  refine ENNReal.toReal_mono hfin (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  have hW := Lp.coeFn_compMeasurePreserving W.vec (S.hτ n)
  filter_upwards [coeFn_insertion (truncLp (S.B n) (S.hB n) L' - truncLp (S.B n) (S.hB n) L)
    (S.τ n) (S.hτ n) W.vec, ae_norm_truncLp_sub_le (S.B n) (S.hB n) hLL] with ω h1 h2
  rw [h1, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **The truncated slab actions on a local vector are Cauchy**, when `B_n · (W ∘ τ_n) ∈ L²`. -/
theorem _root_.StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.cauchySeq_D_coe
    (S : TruncBlocks Θ hΘ V) (n : ℤ × ℤ)
    (W : OSVec (reflL2 Θ hΘ) V)
    (hBW : MemLp (fun ω => S.B n ω * W.vec (S.τ n ω)) 2 μ) :
    CauchySeq fun L => S.D L n (W : Completion (OSVec (reflL2 Θ hΘ) V)) := by
  have hg : AEStronglyMeasurable (fun ω => W.vec (S.τ n ω)) μ :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving (S.hτ n)
  have hmT : ∀ L, AEStronglyMeasurable (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) μ :=
    fun L => (aestronglyMeasurable_tail (S.hB n) L).mul hg
  have hle : ∀ L L', L ≤ L' → eLpNorm (fun ω => tail (S.B n) L' ω * W.vec (S.τ n ω)) 2 μ ≤
      eLpNorm (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) 2 μ := fun L L' hLL =>
    eLpNorm_mono (hmT L') fun ω => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_tail_anti _ hLL ω) (norm_nonneg _)
  have hfin : ∀ L, eLpNorm (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) 2 μ ≠ ∞ := by
    intro L
    have h : eLpNorm (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) 2 μ ≤
        eLpNorm (fun ω => S.B n ω * W.vec (S.τ n ω)) 2 μ :=
      eLpNorm_mono (hmT L) fun ω => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_tail_le _ L ω) (norm_nonneg _)
    exact (lt_of_le_of_lt h hBW.eLpNorm_lt_top).ne
  refine cauchySeq_of_le_tendsto_0
    (fun L => (eLpNorm (fun ω => tail (S.B n) L ω * W.vec (S.τ n ω)) 2 μ).toReal)
    (fun L L' N hN hN' => ?_) ?_
  · rcases le_total L L' with h | h
    · rw [dist_comm, dist_eq_norm]
      exact (S.norm_D_sub_coe_le h n W (hfin L)).trans
        (ENNReal.toReal_mono (hfin N) (hle N L hN))
    · rw [dist_eq_norm]
      exact (S.norm_D_sub_coe_le h n W (hfin L')).trans
        (ENNReal.toReal_mono (hfin N) (hle N L' hN'))
  · have h := tendsto_eLpNorm_tail_mul (S.hB n) hg hBW
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

variable (S : TruncBlocks Θ hΘ V)

/-- **The slab action of the untruncated block** (Qiu's `D(B_n)`), on the vectors where the
truncated actions converge: `Dlim n w = lim_{L → ∞} D_L(n) w`. -/
noncomputable def _root_.StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.Dlim
    (n : ℤ × ℤ) (w : RS Θ hΘ V) : RS Θ hΘ V :=
  limUnder atTop fun L => S.D L n w

theorem _root_.StatMech.Ising.Scaling.TruncatedEvenLaw.TruncBlocks.tendsto_Dlim
    (n : ℤ × ℤ) (W : OSVec (reflL2 Θ hΘ) V)
    (hBW : MemLp (fun ω => S.B n ω * W.vec (S.τ n ω)) 2 μ) :
    Tendsto (fun L => S.D L n (W : Completion (OSVec (reflL2 Θ hΘ) V))) atTop
      (𝓝 (S.Dlim n (W : Completion (OSVec (reflL2 Θ hΘ) V)))) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (S.cauchySeq_D_coe n W hBW))

/-- **The limit edge vectors on the real axis** `a_{ip}(x) = D(B_{i+p}) W_i(x)` with Qiu's
untruncated slab action. -/
noncomputable def edgeLim (Wc : ℤ × ℤ → ℂ → RS Θ hΘ V) (x : ℝ) :
    (Fin 2 → ℤ) → (Fin 2 → ℤ) → RS Θ hΘ V :=
  fun i p => S.Dlim (toPair (i + p)) (Wc (toPair i) x)

/-- **The truncated edges converge to the limit edges** at every real point of the chart, when
the blocks and the coefficient representatives are in `L⁴` (`RealL4`). -/
theorem tendsto_edgeLim {Wc : ℤ × ℤ → ℂ → RS Θ hΘ V} {a C₁ : ℝ} (hW : RealL4 Wc a C₁)
    (hB4 : ∀ n, MemLp (S.B n) 4 μ) {x : ℝ} (hx : |x| ≤ a) (i p : Fin 2 → ℤ) :
    Tendsto (fun L => edge (S.D L) Wc i p (x : ℂ)) atTop (𝓝 (edgeLim S Wc x i p)) := by
  obtain ⟨Wl, hWl, hW4⟩ := hW
  have hWx := hWl (toPair i) x hx
  unfold edge edgeLim
  rw [hWx]
  refine S.tendsto_Dlim _ _ (memLp_two_mul_of_four (hB4 _) ?_)
  exact (hW4 (toPair i) x hx).1.comp_measurePreserving (S.hτ _)

end Edge

/-! ## `hreal` from the untruncated real-axis identity -/

section Qiu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The dyadic sum of eq. `(two)` with Qiu's kernel converges on the real chart** as the
truncation is removed, once the truncated edge vectors converge at the real point `x`: the
hypotheses of `TruncatedEvenCharts.eq_two_of_truncations_qiu` for one frame and one height
(`lem:cost` per level at `costM`), the kernel facts of K3/K4 on `offRect b a₀ (Y₀ - 1)`, and
`BlockHypW` uniformly in `L` (`blockHyp_of_cost₂`), summed over `j` with the Gaussian factor at
`Im x = 0` (`summable_hEven_gauss`). -/
theorem tendsto_dyadic_of_edges_qiu {μ b a₀ cs C C₀ C₁ K₀ Y₀ aK : ℝ} {N l : ℕ}
    (hμ : 1 ≤ μ) (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b)
    (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hC : 0 < C) (haK : 0 < aK) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ)))) (hY₀2 : 2 ≤ Y₀)
    (hNK : K₀ * Real.exp (μ * Y₀) ≤ N)
    (B : H →L[ℂ] H →L[ℂ] ℂ) (hB : ‖B‖ ≤ 1)
    (Dm Dp : ℤ → ℕ → ℤ × ℤ → H →L[ℂ] H) (Wm Wp : ℤ → ℤ × ℤ → ℂ → H)
    (hWm : ∀ j, CoeffDecay (Wm j) (π / (2 * μ)) Y₀ C₀)
    (hWp : ∀ j, CoeffDecay (Wp j) (π / (2 * μ)) Y₀ C₀)
    (hcm : ∀ j L, CostRealInputW (Dm j L) (Wm j) (π / (2 * μ)) N (costM C cs μ Y₀ aK j) C₁)
    (hcp : ∀ j L, CostRealInputW (Dp j L) (Wp j) (π / (2 * μ)) N (costM C cs μ Y₀ aK j) C₁)
    (Φ : ℤ → ℂ → H →L[ℂ] H) (hΦ : ∀ j, DifferentiableOn ℂ (Φ j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ j, ∀ w : ℂ, 0 < w.re → ‖Φ j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℤ → ℝ) (hh : ∀ j, 0 ≤ h j)
    (hhR : ∀ j, 32 * h j ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ - 1))) * (2 : ℝ) ^ j)
    {x : ℝ} (hx : x ∈ Ioo b a₀) (em ep : ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → H)
    (hem : ∀ j i p, Tendsto (fun L => edge (Dm j L) (Wm j) i p (x : ℂ)) atTop (𝓝 (em j i p)))
    (hep : ∀ j i q, Tendsto (fun L => edge (Dp j L) (Wp j) i q (x : ℂ)) atTop (𝓝 (ep j i q))) :
    Tendsto (fun L => ∑' j : ℤ, blockFn B (edge (Dm j L) (Wm j)) (edge (Dp j L) (Wp j))
        (qiuKernel (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j)) ((2 : ℝ) ^ j) x) atTop
      (𝓝 (∑' j : ℤ, blockFn B (constEdge (em j)) (constEdge (ep j))
        (qiuKernel (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j)) ((2 : ℝ) ^ j) x)) := by
  have hμ0 : 0 < μ := by linarith
  have hsb : 0 < Real.sin b :=
    Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos, hx.1, hx.2])
  have hM0 : 0 ≤ Mχ * Mη := mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
    ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0))
  have hc1 := chartConst_one_nonneg (l := l) hM0 σ m hsb
  have hNU : 0 ≤ CΦ := (norm_nonneg _).trans (hΦb 0 1 (by simp))
  have hC₄ : 0 < chartConst l Mχ Mη σ m b CΦ + 1 := by
    rw [chartConst_eq_mul]; positivity
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  have hc : 0 < 1 / (8 * σ ^ 2) := by positivity
  set U := offRect b a₀ (Y₀ - 1)
  have hKz : ∀ j n, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      DifferentiableOn ℂ (fun z => qiuKernel (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) n z v) U :=
    fun j n v _ => differentiableOn_qiuKernel (Φ j) (hΦ j) (hΦb j) hχ hη hMχ hMη hχbox hηsupp
      hσ hb0 ha₀π (hR j) (hh j) (hhR j) n
  have hKv : ∀ j n, ∀ z ∈ U, ContinuousOn (qiuKernel (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) n z)
      (Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j)) := fun j n z hz => by
    obtain ⟨h0, h1, h2⟩ := offRect_facts hz
    exact (continuous_qiuKernel (Φ j) (hΦ j) (hΦb j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
      h0 h1 h2 (hR j) (hh j) (hhR j) n).continuousOn
  have hKb : ∀ j n, ∀ z ∈ U, ∀ v ∈ Icc ((2 : ℝ) ^ j / 4) (3 * (2 : ℝ) ^ j),
      ‖qiuKernel (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j) n z v‖ ≤
        (chartConst l Mχ Mη σ m b CΦ + 1) / (1 + ∑ i, |(n i : ℝ)|) ^ l *
          (((2 : ℝ) ^ j)⁻¹ * Real.exp (-(1 / (8 * σ ^ 2)) *
            (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)) := fun j n z hz v _ => by
    obtain ⟨h0, h1, h2⟩ := offRect_facts hz
    refine (kbound_qiuKernel (Φ j) (hΦ j) (hΦb j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
      h0 h1 h2 (hR j) (hh j) (hhR j) n).trans ?_
    have hR0 := hR j
    gcongr
    linarith
  set sq : ℝ := Real.sqrt (C₀ ^ 2 + C₁ ^ 2)
  set M : ℤ → ℝ := fun j => costM C cs μ Y₀ aK j
  have HL : ∀ L j, BlockHypW U B (edge (Dm j L) (Wm j)) (edge (Dp j L) (Wp j))
      (qiuKernel (Φ j) χ η σ m (h j) ((2 : ℝ) ^ j)) ((2 : ℝ) ^ j) (1 / (8 * σ ^ 2))
      (M j * sq) (M j * sq) (chartConst l Mχ Mη σ m b CΦ + 1) fw l := fun L j =>
    blockHyp_of_cost₂ hB (offRect_subset_rect hb) (costM_pos hC hcs haK j)
      (costM_pos hC hcs haK j) hμ0 (by linarith) ha₀' hNK hK (hWm j) (hWp j) (hcm j L)
      (hcp j L) (hR j) hc.le hC₄.le hl (hKz j) (hKv j) (hKb j)
  have hz : (x : ℂ) ∈ U := ofReal_mem_offRect (by linarith) hx
  have hg : Summable fun j : ℤ => M j * sq * (M j * sq) *
      Real.exp (-(1 / (8 * σ ^ 2)) * (Real.log ((2 : ℝ) ^ j) - |(x : ℂ).im|) ^ 2) := by
    have hs := (summable_hEven_gauss hcs hμ (by linarith : 0 ≤ Y₀ - 2) hc).mul_left
      (C ^ 2 * (C₀ ^ 2 + C₁ ^ 2) * aK ^ 2)
    refine hs.congr fun j => ?_
    simp only [M, sq, costM_sq_mul, ofReal_im, abs_zero, sub_zero]
    ring
  exact tendsto_tsum_blockFn HL hz hg hem hep

end Qiu

/-! ## On the limit law -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **The real-axis identity of eq. `(two)` for the untruncated blocks** (Qiu `sec:two`, the
resummation with the slab actions `D(B_{±,n})` of the blocks themselves, `edgeLim`): at the real
point `x` of frame `α`, the dyadic sum of the blocks with Qiu's kernel `K j` equals `Q(α + x)`.
A **named input**, not proved here. -/
def TwoSepIdentity (Q : ℝ → ℂ) (α x : ℝ) (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ)
    (Sm Sp : ℤ → TruncBlocks Θ hΘ V) (Wm Wp : ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V)
    (K : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V) : Prop :=
  ∑' j : ℤ, blockFn B (constEdge (edgeLim (Sm j) (Wm j) x)) (constEdge (edgeLim (Sp j) (Wp j) x))
    (K j) ((2 : ℝ) ^ j) x = Q (α + x)

end Law

section LawPolarSec

variable {d : ℕ} {T : TestFamily d} {hd : 2 < d} {Θ : (ℕ → ℝ) → (ℕ → ℝ)}
  {hΘ : MeasurePreserving Θ (isingLaw T hd : Measure (ℕ → ℝ)) (isingLaw T hd : Measure (ℕ → ℝ))}
  {V : Submodule ℂ (Lp ℂ 2 (isingLaw T hd : Measure (ℕ → ℝ)))}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

/-- **Eq. `(two)` on the limit law with `hreal` discharged** (Qiu `sec:two`):
`TruncatedEvenLawPolar.eq_two_of_lawPolar_qiu` with the real-axis limit `hreal` proved from
`TwoSepIdentity`, the identity for the untruncated slab actions (`edgeLim`), by
`tendsto_dyadic_of_edges_qiu` and `tendsto_edgeLim`. The truncated edges converge because the
blocks are in `L⁴` (`hm4`, `hp4`, already inputs) and the coefficients have `L⁴`
representatives (`RealL4`). Inputs left: `CoeffDecay`, `RealL4`, `LawPolarData` with the cost
condition, and `TwoSepIdentity`. -/
theorem eq_two_of_lawPolar_sepTwo {Q : ℝ → ℂ} {μ' b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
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
    (hsep : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo b a₀,
      TwoSepIdentity Q α x (B α) (Sm α k) (Sp α k) (Wm α k) (Wp α k)
        (fun j => qiuKernel (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ' + ε k) * (Y₀ k - 2)) := by
  have hM : ∀ k j, 0 ≤ costM C cs μ' (Y₀ k) (a k) j := fun k j => (costM_pos hC hcs (ha k) j).le
  have hpolm : ∀ α k j, (Sm α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j) := fun α k j =>
    polar_of_lawPolarData _ (hN1 k) (hBm α k j) (hdm α k j)
      ((polarConst_mono_r d _ (hBm α k j) (by norm_num)).trans (hcm α k j))
  have hpolp : ∀ α k j, (Sp α k j).Polar (N k) (costM C cs μ' (Y₀ k) (a k) j) := fun α k j =>
    polar_of_lawPolarData _ (hN1 k) (hBp α k j) (hdp α k j)
      ((polarConst_mono_r d _ (hBp α k j) (by norm_num)).trans (hcp α k j))
  have hB4 : ∀ (S : TruncBlocks Θ hΘ V) (K : ℝ),
      (∀ n, eLpNorm (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal K) →
      ∀ n, MemLp (S.B n) 4 (isingLaw T hd : Measure (ℕ → ℝ)) := fun S K h4 n =>
    lt_of_le_of_lt (h4 n) ENNReal.ofReal_lt_top
  refine eq_two_of_lawPolar_qiu (m := m) hμ hb0 ha₀π hb hba ha₀' hcs hC hC₀ hC₁ hl hK hY₀2 hY₀
    hN1 hNK ha hlog B hB Sm Sp Wm Wp hWm hWp hWm4 hWp4 Am Ap Bm Bp hBm hBp hdm hdp K₄ hK₄ hm4 hp4
    hcm hcp
    Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ h hh hhR ?_
  intro α hα k x hx
  have hxa : |x| ≤ π / (2 * μ') := by
    rw [abs_of_pos (hb0.trans hx.1)]; exact hx.2.le.trans ha₀'
  rw [← hsep α hα k x hx]
  exact tendsto_dyadic_of_edges_qiu hμ hb0 ha₀π hb ha₀' hcs hC (ha k) hl hK (hY₀2 k) (hNK k)
    (B α) (hB α) (fun j L => (Sm α k j).D L) (fun j L => (Sp α k j).D L) (Wm α k) (Wp α k)
    (hWm α k) (hWp α k)
    (fun j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpolm α k j) (hWm4 α k j) L)
    (fun j L => costRealInputW_of_polar _ (hM k j) hC₁ (hpolp α k j) (hWp4 α k j) L)
    (Φ α k) (hΦ α k) (hΦb α k) hχ hη hMχ hMη hχbox hηsupp hσ (h α k) (hh α k) (hhR α k) hx
    (fun j => edgeLim (Sm α k j) (Wm α k j) x) (fun j => edgeLim (Sp α k j) (Wp α k j) x)
    (fun j i p => tendsto_edgeLim _ (hWm4 α k j) (hB4 _ _ (hm4 α k j)) hxa i p)
    (fun j i q => tendsto_edgeLim _ (hWp4 α k j) (hB4 _ _ (hp4 α k j)) hxa i q)

end LawPolarSec

end StatMech.Ising.Scaling.TruncatedEvenLawReal
