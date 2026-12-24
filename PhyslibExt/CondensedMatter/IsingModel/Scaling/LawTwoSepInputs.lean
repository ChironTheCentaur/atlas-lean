/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepEdge
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenQCont

/-!
# Summability, Dyadic Partition and `Q_g` for `TwoSepIdentity`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`. Three inputs of `LawTwoSep.blockFn_eq_integral` and
`LawTwoSep.twoSepIdentity_of_blocks` are discharged here.

* **Four-index summability at the limit edges** (`hsum`). `summable_term_of_tendsto`: the
  truncated blocks satisfy `BlockHypW` with constants that do not depend on the truncation level,
  so the summands at the limit edges are bounded by the same summable majorant.
  `summable_term_edgeLim_qiuKernelU` is this for `edgeLim` and Qiu's kernel `qiuKernelU`, from the
  hypotheses of `eq_two_of_lawPolar_sepTwoJ` at one scale.
* **The dyadic partition of unity** `Σ_{R ∈ 2^ℤ} η(u/R) = 1` on `u > 0` (Qiu: "Take a smooth
  dyadic partition of unity ... with `η` supported in `(1/2,2)`"): `dyadicBump`, smooth,
  nonnegative, supported in `[5/8, 7/4]`, with the bounds on its derivatives that `qiuKernel` asks
  for.
* **Eq. `(qg)` in the variable `u = r sin z`** (`hQ`): `evenQ_eq_integral_profile`,
  `Q_g(α + x) = ∫_{u > 0} ψ(u) du` with `ψ(u) = κ b_x(u) Q_{u / sin x}(α + x)`. The weight
  `gaussLog ((2σ²)⁻¹) (log sin x + m) u = exp(-(log u - log sin x - m)²/(2σ²))/u` of `qiuKernel`
  is not normalised, the Gaussian density `g` of eq. `(qg)` is, and `κ = (√(2πσ²))⁻¹`
  (`gaussNorm`) is the quotient. The cutoff `χ` of `qiuKernel` therefore has to equal `κ`, not `1`,
  on the support of `ρ ⊗ ρ`.

`twoSepIdentity_evenQ_of_blocks` is `twoSepIdentity_of_blocks` with the partition, the profile and
`hQ` filled in; `twoSepIdentity_evenQ_of_blocks_sep` also derives the measurability and the bound of
`r ↦ Q_r` from a density that is continuous on separated configurations and bounded uniformly in
the diameter (`SepUniformBound`), for centre tests disjoint after the axis projection.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open Complex Set Filter Topology MeasureTheory
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum
open StatMech.Ising.Scaling.TruncatedEvenLawReal StatMech.Ising.Scaling.TruncatedEvenLaw
open StatMech.Ising.Scaling.TruncatedEvenLawJ StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OffCentreCharts
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.TorusFourierDecay
open StatMech.Ising.Scaling.KernelChart StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.KernelDerivative StatMech.Ising.Scaling.AngularInduction
open scoped Real

/-! ## Four-index summability at the limit edges -/

section Summable

/-- **The four-index sum converges absolutely at limits of edge vectors**: if every level `L`
satisfies `BlockHypW` with the same constants and the edge vectors converge at `z`, the summands
with the limit edges have the summable majorant of `exists_term_majorant`. -/
theorem summable_term_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ}
    {B : E →L[ℂ] E →L[ℂ] ℂ} {a b : ℕ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
    {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {R c A Bc C₄ : ℝ} {w : (Fin 2 → ℤ) → ℝ} {l : ℕ}
    {ea eb : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E} {z : ℂ}
    (H : ∀ L, BlockHypW U B (a L) (b L) K R c A Bc C₄ w l) (hz : z ∈ U)
    (ha : ∀ i p, Tendsto (fun L => a L i p z) atTop (𝓝 (ea i p)))
    (hb : ∀ j q, Tendsto (fun L => b L j q z) atTop (𝓝 (eb j q)))
    {v : ℝ} (hv : v ∈ Icc (R / 4) (3 * R)) :
    Summable fun y : Idx => term B (constEdge ea) (constEdge eb) K y z v := by
  obtain ⟨m, hm, hmb⟩ := exists_term_majorant H hz hv
  exact hm.of_norm_bounded fun y =>
    le_of_tendsto (tendsto_term ha hb y v).norm (Eventually.of_forall fun L => hmb L y)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]

omit [IsProbabilityMeasure μ] in
/-- **Input `hsum` of `blockFn_eq_integral`** for the limit edges and Qiu's kernel with the
tangential shift, at one scale `R` and one real point `x` of the chart. The hypotheses are those of
`eq_two_of_lawPolar_sepTwoJ` at that scale: `lem:cost` for the two block families (`Polar`,
`RealL4`, `CoeffDecay`), blocks in `L⁴`, the kernel data, and `‖U v‖ ≤ 1`. -/
theorem summable_term_edgeLim_qiuKernelU {μ' b a₀ C₀ C₁ K₀ Y₀ Mm Mp : ℝ} {N l : ℕ}
    (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (ha₀' : a₀ ≤ π / (2 * μ'))
    (hC₁ : 0 ≤ C₁) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ')))) (hY₀2 : 2 ≤ Y₀)
    (hNK : K₀ * Real.exp (μ' * Y₀) ≤ N)
    {B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ} (hB : ‖B‖ ≤ 1) {Sm Sp : TruncBlocks Θ hΘ V}
    {Wm Wp : ℤ × ℤ → ℂ → RS Θ hΘ V}
    (hWm : CoeffDecay Wm (π / (2 * μ')) Y₀ C₀) (hWp : CoeffDecay Wp (π / (2 * μ')) Y₀ C₀)
    (hWm4 : RealL4 Wm (π / (2 * μ')) C₁) (hWp4 : RealL4 Wp (π / (2 * μ')) C₁)
    (hMm : 0 < Mm) (hMp : 0 < Mp) (hpm : Sm.Polar N Mm) (hpp : Sp.Polar N Mp)
    (hm4 : ∀ n, MemLp (Sm.B n) 4 μ) (hp4 : ∀ n, MemLp (Sp.B n) 4 μ)
    {Φ : ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V} (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {h R : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ - 1))) * R)
    {U : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V} (hU1 : ∀ v, ‖U v‖ ≤ 1)
    (hUc : ∀ w, Continuous fun v => U v w) {x : ℝ} (hx : x ∈ Ioo b a₀)
    {v : ℝ} (hv : v ∈ Icc (R / 4) (3 * R)) :
    Summable fun y : Idx => term B (constEdge (edgeLim Sm Wm x)) (constEdge (edgeLim Sp Wp x))
      (qiuKernelU Φ χ η σ m h R U) y x v := by
  have hμ0 : 0 < μ' := by linarith
  have hsb : 0 < Real.sin b :=
    Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos, hx.1, hx.2])
  have hM0 : 0 ≤ Mχ * Mη := mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
    ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0))
  have hc1 := chartConst_one_nonneg (l := l) hM0 σ m hsb
  have hNU : 0 ≤ CΦ := (norm_nonneg _).trans (hΦb 1 (by simp))
  have hC₄ : 0 ≤ chartConst l Mχ Mη σ m b CΦ := by rw [chartConst_eq_mul]; positivity
  have H : ∀ L, BlockHypW (offRect b a₀ (Y₀ - 1)) B (edge (Sm.D L) Wm) (edge (Sp.D L) Wp)
      (qiuKernelU Φ χ η σ m h R U) R (1 / (8 * σ ^ 2)) (Mm * Real.sqrt (C₀ ^ 2 + C₁ ^ 2))
      (Mp * Real.sqrt (C₀ ^ 2 + C₁ ^ 2)) (chartConst l Mχ Mη σ m b CΦ) fw l := fun L => by
    refine blockHyp_of_cost₂S hB (offRect_subset_rect hb) hMm hMp hμ0 (by linarith) ha₀' hNK hK
      hWm hWp (costRealInputW_of_polar _ hMm.le hC₁ hpm hWm4 L)
      (costRealInputW_of_polar _ hMp.le hC₁ hpp hWp4 L) hR (by positivity) hC₄ hl
      (fun n v _ => DifferentiableOn.clm_comp (differentiableOn_qiuKernel Φ hΦ hΦb hχ hη hMχ hMη
        hχbox hηsupp hσ hb0 ha₀π hR hh hhR n) (differentiableOn_const _))
      (fun n z hz w => ?_) (fun n z hz v _ => ?_)
    · obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (continuous_qiuKernel Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π h0 h1 h2 hR hh
        hhR n).continuousOn.clm_apply (hUc w).continuousOn
    · obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hU1 v))).trans
        (kbound_qiuKernel Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π h0 h1 h2 hR hh hhR n)
  have hxa : |x| ≤ π / (2 * μ') := by
    rw [abs_of_pos (hb0.trans hx.1)]; exact hx.2.le.trans ha₀'
  exact summable_term_of_tendsto H (ofReal_mem_offRect (by linarith) hx)
    (tendsto_edgeLim Sm hWm4 hm4 hxa) (tendsto_edgeLim Sp hWp4 hp4 hxa) hv

end Summable

/-! ## The dyadic partition of unity -/

section Partition

/-- The smooth step `0` on `t ≤ 5/8`, `1` on `t ≥ 7/8`. -/
noncomputable def dyadicStep (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 5 / 2)

/-- **The dyadic bump** `η₀(t) = s(t) - s(t/2)` with the smooth step `s = dyadicStep`. -/
noncomputable def dyadicBump (t : ℝ) : ℝ := dyadicStep t - dyadicStep (t / 2)

theorem dyadicStep_of_le {t : ℝ} (h : t ≤ 5 / 8) : dyadicStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem dyadicStep_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : dyadicStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_dyadicStep {n : ℕ∞} : ContDiff ℝ n dyadicStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_dyadicBump {n : ℕ∞} : ContDiff ℝ n dyadicBump :=
  contDiff_dyadicStep.sub (contDiff_dyadicStep.comp (contDiff_id.div_const 2))

theorem dyadicBump_nonneg (t : ℝ) : 0 ≤ dyadicBump t := by
  unfold dyadicBump
  rcases le_total (7 / 8) t with h | h
  · rw [dyadicStep_of_ge h]
    exact sub_nonneg.2 (Real.smoothTransition.le_one _)
  · rw [dyadicStep_of_le (by linarith : t / 2 ≤ 5 / 8), sub_zero]
    exact Real.smoothTransition.nonneg _

theorem dyadicBump_eq_zero_of_le {t : ℝ} (h : t ≤ 5 / 8) : dyadicBump t = 0 := by
  unfold dyadicBump
  rcases le_total t 0 with h0 | h0 <;>
    rw [dyadicStep_of_le h, dyadicStep_of_le (by linarith), sub_zero]

theorem dyadicBump_eq_zero_of_ge {t : ℝ} (h : 7 / 4 ≤ t) : dyadicBump t = 0 := by
  unfold dyadicBump
  rw [dyadicStep_of_ge (by linarith), dyadicStep_of_ge (by linarith), sub_self]

theorem support_dyadicBump_subset : Function.support dyadicBump ⊆ Icc (5 / 8) (7 / 4) :=
  fun _ ht => ⟨le_of_not_ge fun h => ht (dyadicBump_eq_zero_of_le h),
    le_of_not_ge fun h => ht (dyadicBump_eq_zero_of_ge h)⟩

/-- **The dyadic partition of unity** `Σ_{j ∈ ℤ} η₀(u/2^j) = 1` on `u > 0`. -/
theorem hasSum_dyadicBump {u : ℝ} (hu : 0 < u) :
    HasSum (fun j : ℤ => dyadicBump (u / 2 ^ j)) 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hu one_lt_two
  have hp : ∀ j : ℤ, (0 : ℝ) < 2 ^ j := fun j => zpow_pos two_pos j
  have h2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [zpow_add_one₀ two_ne_zero]; ring
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ)
    (f := fun j : ℤ => dyadicBump (u / 2 ^ j)) (s := {n, n + 1}) fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases lt_or_gt_of_ne hj.1 with h | h
      · refine dyadicBump_eq_zero_of_ge ?_
        have h3 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ n := zpow_le_zpow_right₀ one_le_two (by lia)
        rw [zpow_add_one₀ two_ne_zero] at h3
        rw [le_div_iff₀ (hp j)]
        linarith [hp j]
      · refine dyadicBump_eq_zero_of_le ?_
        have h3 : (2 : ℝ) ^ (n + 1 + 1) ≤ 2 ^ j :=
          zpow_le_zpow_right₀ one_le_two (by have := hj.2; lia)
        rw [zpow_add_one₀ two_ne_zero] at h3
        rw [div_le_iff₀ (hp j)]
        linarith [hp j]
  convert hs using 1
  rw [Finset.sum_pair (by lia)]
  have e : u / 2 ^ (n + 1) = u / 2 ^ n / 2 := by rw [h2, div_div]; ring_nf
  have h1 : 1 ≤ u / 2 ^ n := (one_le_div (hp n)).2 hn1
  have h4 : u / 2 ^ n < 2 := by rw [div_lt_iff₀ (hp n), ← h2]; exact hn2
  rw [e]
  unfold dyadicBump
  rw [dyadicStep_of_ge (by linarith), dyadicStep_of_le (by linarith : u / 2 ^ n / 2 / 2 ≤ 5 / 8)]
  ring

/-- The complex-valued bump, the `η` of `qiuKernel`. -/
noncomputable def dyadicBumpC (t : ℝ) : ℂ := (dyadicBump t : ℂ)

theorem contDiff_dyadicBumpC {n : ℕ∞} : ContDiff ℝ n dyadicBumpC :=
  Complex.ofRealCLM.contDiff.comp contDiff_dyadicBump

theorem tsupport_dyadicBumpC_subset : tsupport dyadicBumpC ⊆ Icc (1 / 2) 2 := by
  have h : Function.support dyadicBumpC ⊆ Icc (5 / 8) (7 / 4) := fun _ ht =>
    support_dyadicBump_subset fun h => ht (by simp [dyadicBumpC, h])
  exact (closure_minimal h isClosed_Icc).trans (Icc_subset_Icc (by norm_num) (by norm_num))

/-- **The derivative bounds of `η` asked by `qiuKernel`** (`hMη`). -/
theorem exists_bound_iteratedFDeriv_dyadicBumpC (l : ℕ) :
    ∃ Mη : ℝ, ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i dyadicBumpC t‖ ≤ Mη := by
  have hcs : HasCompactSupport dyadicBumpC :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) tsupport_dyadicBumpC_subset
  have hb : ∀ i : ℕ, ∃ M : ℝ, ∀ t, ‖iteratedFDeriv ℝ i dyadicBumpC t‖ ≤ M := fun i =>
    (hcs.iteratedFDeriv i).exists_bound_of_continuous
      ((contDiff_dyadicBumpC (n := (i : ℕ∞))).continuous_iteratedFDeriv le_rfl)
  choose M hM using hb
  refine ⟨∑ i ∈ Finset.range (l + 1), |M i|,
    fun i hi t => (hM i t).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by lia))

end Partition

/-! ## Eq. `(qg)` in the variable `u = r sin z` -/

section Qg

/-- The normalisation `κ = (√(2πσ²))⁻¹` of the Gaussian density. -/
noncomputable def gaussNorm (σ : ℝ) : ℝ := (√(2 * π * σ ^ 2))⁻¹

/-- **Qiu's weight on the real axis**:
`κ gaussLog ((2σ²)⁻¹) (log sin x + m) u = g(log u - log sin x)/u` for `g` the Gaussian
density of mean `m` and variance `σ²`. -/
theorem gaussNorm_mul_gaussLog {σ m x u : ℝ} (hs : 0 < Real.sin x) (hu : 0 < u) {var : NNReal}
    (hvar : (var : ℝ) = σ ^ 2) :
    (gaussNorm σ : ℂ) * gaussLog ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin x) + m) u =
      ((ProbabilityTheory.gaussianPDFReal m var (Real.log (u / Real.sin x)) / u : ℝ) : ℂ) := by
  unfold gaussNorm gaussLog ProbabilityTheory.gaussianPDFReal
  rw [← Complex.ofReal_sin, ← Complex.ofReal_log hs.le, ← Complex.ofReal_log hu.le, hvar,
    Real.log_div hu.ne' hs.ne']
  have e : -(Real.log u - Real.log (Real.sin x) - m) ^ 2 / (2 * σ ^ 2) =
      -(2 * σ ^ 2)⁻¹ * (Real.log u - (Real.log (Real.sin x) + m)) ^ 2 := by
    rw [neg_div, div_eq_inv_mul]; ring
  rw [e]
  push_cast
  ring

variable {d : ℕ} {i j : Fin d}

/-- **The profile of eq. `(qg)`** in the variable `u = r sin x`:
`ψ(u) = κ b_x(u) Q_{u / sin x}(θ)`, with `b_x` the weight of `qiuKernel` at the real angle `x`. -/
noncomputable def qgProfile (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (n : ℕ) (c : TwoConfig d n i j) (σ m x θ u : ℝ) : ℂ :=
  (gaussNorm σ : ℂ) * gaussLog ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin x) + m) u *
    (evenQr hij S n c (u / Real.sin x) θ : ℂ)

/-- The profile is the integrand of eq. `(qg)` at `r = u / sin x`, times `dr/du = 1 / sin x`. -/
theorem qgProfile_eq (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) {n : ℕ}
    (c : TwoConfig d n i j) {σ : ℝ} (hvar : (c.var : ℝ) = σ ^ 2) {x : ℝ} (hs : 0 < Real.sin x)
    (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    qgProfile hij S n c σ c.mean x θ u = (((Real.sin x)⁻¹ *
      (evenQr hij S n c ((Real.sin x)⁻¹ * u) θ * ProbabilityTheory.gaussianPDFReal c.mean c.var
        (Real.log ((Real.sin x)⁻¹ * u)) / ((Real.sin x)⁻¹ * u)) : ℝ) : ℂ) := by
  unfold qgProfile
  rw [gaussNorm_mul_gaussLog hs hu hvar, ← Complex.ofReal_mul, ← div_eq_inv_mul u]
  congr 1
  field_simp

/-- **Input `hQ` of `twoSepIdentity_of_blocks`** (Qiu, eq. `(qg)` after `u = r sin z`):
`Q_g(θ) = ∫_{u > 0} ψ(u) du`. -/
theorem evenQ_eq_integral_profile (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) {n : ℕ}
    (c : TwoConfig d n i j) {σ : ℝ} (hvar : (c.var : ℝ) = σ ^ 2) {x : ℝ} (hs : 0 < Real.sin x)
    (θ : ℝ) : evenQ hij S n c θ = ∫ u in Ioi 0, qgProfile hij S n c σ c.mean x θ u := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => qgProfile_eq hij S c hvar hs θ hu,
    integral_complex_ofReal, integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun r => evenQr hij S n c r θ *
    ProbabilityTheory.gaussianPDFReal c.mean c.var (Real.log r) / r) 0 (inv_pos.2 hs)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  rw [h, inv_mul_cancel_left₀ hs.ne']
  rfl

/-- The log-Gaussian weight of eq. `(qg)` is integrable on `r > 0`. -/
theorem integrableOn_gaussianPDFReal_log_div (m : ℝ) (var : NNReal) :
    IntegrableOn (fun r => ProbabilityTheory.gaussianPDFReal m var (Real.log r) / r) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => ProbabilityTheory.gaussianPDFReal m var (Real.log r) / r)
  rw [image_univ, Real.range_exp] at h
  refine h.2 ?_
  refine (ProbabilityTheory.integrable_gaussianPDFReal m var).integrableOn.congr_fun
    (fun t _ => ?_) MeasurableSet.univ
  simp only [Real.log_exp, smul_eq_mul, abs_of_pos (Real.exp_pos t)]
  field_simp

/-- **Input `hψ` of `twoSepIdentity_of_blocks`**: the profile is integrable on `u > 0` when
`r ↦ Q_r(θ)` is measurable and bounded on `r > 0` (`AngularInduction.EvenQBounded`). -/
theorem integrableOn_qgProfile (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) {n : ℕ}
    (c : TwoConfig d n i j) {σ : ℝ} (hvar : (c.var : ℝ) = σ ^ 2) {x : ℝ} (hs : 0 < Real.sin x)
    (θ : ℝ) (hm : AEStronglyMeasurable (fun r => evenQr hij S n c r θ) (volume.restrict (Ioi 0)))
    {C : ℝ} (hC : ∀ r > 0, ‖evenQr hij S n c r θ‖ ≤ C) :
    IntegrableOn (qgProfile hij S n c σ c.mean x θ) (Ioi 0) := by
  have h1 : IntegrableOn (fun r => evenQr hij S n c r θ *
      ProbabilityTheory.gaussianPDFReal c.mean c.var (Real.log r) / r) (Ioi 0) := by
    simp_rw [mul_div_assoc]
    exact (integrableOn_gaussianPDFReal_log_div c.mean c.var).bdd_mul hm
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => hC r hr)
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun r => evenQr hij S n c r θ *
    ProbabilityTheory.gaussianPDFReal c.mean c.var (Real.log r) / r) 0 (inv_pos.2 hs)).2
      (by rwa [mul_zero])
  exact IntegrableOn.congr_fun (h2.const_mul _).ofReal
    (fun u hu => (qgProfile_eq hij S c hvar hs θ hu).symm) measurableSet_Ioi

/-- The dyadic piece `η₀(u/R) ψ(u)` lives on `R/2 ≤ u ≤ 2R` (`hφs` of `blockFn_eq_integral`). -/
theorem support_dyadicBump_mul_subset {R : ℝ} (hR : 0 < R) (ψ : ℝ → ℂ) :
    Function.support (fun u => (dyadicBump (u / R) : ℂ) * ψ u) ⊆ Icc (R / 2) (2 * R) := by
  intro u hu
  have h : dyadicBump (u / R) ≠ 0 := fun h => hu (by simp [h])
  obtain ⟨h1, h2⟩ := support_dyadicBump_subset h
  rw [le_div_iff₀ hR] at h1
  rw [div_le_iff₀ hR] at h2
  exact ⟨by linarith, by linarith⟩

/-- The dyadic piece `η₀(u/R) ψ(u)` of the profile is continuous on `ℝ` (`hφ` of
`blockFn_eq_integral`) when `r ↦ Q_r(θ)` is continuous on `r > 0`. -/
theorem continuous_dyadicBump_mul_qgProfile (hij : i ≠ j)
    (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) {n : ℕ} (c : TwoConfig d n i j) (σ m : ℝ) {x : ℝ}
    (hs : 0 < Real.sin x) (θ : ℝ) (hc : ContinuousOn (fun r => evenQr hij S n c r θ) (Ioi 0))
    {R : ℝ} (hR : 0 < R) :
    Continuous fun u => (dyadicBump (u / R) : ℂ) * qgProfile hij S n c σ m x θ u := by
  have hη : Continuous fun u : ℝ => (dyadicBump (u / R) : ℂ) := Complex.continuous_ofReal.comp
    ((contDiff_dyadicBump (n := 0)).continuous.comp (continuous_id.div_const R))
  have hψ : ContinuousOn (qgProfile hij S n c σ m x θ) (Ioi 0) := by
    unfold qgProfile
    refine (continuousOn_const.mul ?_).mul (Complex.continuous_ofReal.comp_continuousOn
      (hc.comp (continuousOn_id.div_const _) fun u hu => div_pos hu hs))
    exact (differentiableOn_gaussLog _ _).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => by simpa using hu
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_ge 0 u with hu | hu
  · exact hη.continuousAt.mul (hψ.continuousAt (Ioi_mem_nhds hu))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu (half_pos hR))] with t ht
    by_contra h
    exact absurd (support_dyadicBump_mul_subset hR _ (Ne.symm h)).1 (not_le.2 ht)

end Qg

/-! ## Assembly -/

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, reflL2 Θ hΘ (reflL2 Θ hΘ x) = x) ∧ IsRP (reflL2 Θ hΘ) V)]
  {d : ℕ} {i j : Fin d}

/-- **`TwoSepIdentity` for `Q = Q_g`** (`evenQ`) from the dyadic blocks: the partition of unity is
`dyadicBump`, the profile is `qgProfile`, and eq. `(qg)` gives `hQ`. Left: every block of scale
`2^k` is `∫ η₀(u/2^k) ψ(u) du` (`blockFn_eq_integral_of_edgeData`), and `r ↦ Q_r(α + x)` is
measurable and bounded on `r > 0`. -/
theorem twoSepIdentity_evenQ_of_blocks (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    {n : ℕ} (c : TwoConfig d n i j) {σ : ℝ} (hvar : (c.var : ℝ) = σ ^ 2) {α x : ℝ}
    (hx0 : 0 < x) (hxπ : x < π)
    (hm : AEStronglyMeasurable (fun r => evenQr hij S n c r (α + x)) (volume.restrict (Ioi 0)))
    {C : ℝ} (hC : ∀ r > 0, ‖evenQr hij S n c r (α + x)‖ ≤ C)
    {B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ} {Sm Sp : ℤ → TruncBlocks Θ hΘ V}
    {Wm Wp : ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V}
    {K : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V}
    (hblock : ∀ k : ℤ, blockFn B (constEdge (edgeLim (Sm k) (Wm k) x))
      (constEdge (edgeLim (Sp k) (Wp k) x)) (K k) ((2 : ℝ) ^ k) x =
        ∫ u, (dyadicBump (u / 2 ^ k) : ℂ) * qgProfile hij S n c σ c.mean x (α + x) u) :
    TwoSepIdentity (evenQ hij S n c) α x B Sm Sp Wm Wp K := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  exact twoSepIdentity_of_blocks (contDiff_dyadicBump (n := 0)).continuous dyadicBump_nonneg
    (fun t ht => lt_of_lt_of_le (by norm_num) (support_dyadicBump_subset ht).1)
    (fun u hu => hasSum_dyadicBump hu) (integrableOn_qgProfile hij S c hvar hs _ hm hC) hblock
    (evenQ_eq_integral_profile hij S c hvar hs _)

/-- **`TwoSepIdentity` for `Q = Q_g`, with the conditions on `r ↦ Q_r` discharged**: the density is
continuous on separated configurations and satisfies `SepUniformBound`, and the two centre tests
stay disjoint after the axis projection. Left: the blocks of scale `2^k`. -/
theorem twoSepIdentity_evenQ_of_blocks_sep (hij : i ≠ j) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    {n : ℕ} (hSc : ContinuousOn (S (n + (2 + n))) (SepDensity.sepSet d (n + (2 + n))))
    (hSb : SepUniformBound S) (c : TwoConfig d n i j)
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport c.fm)
      ((coordFrame hij).perp '' tsupport c.fp))
    {σ : ℝ} (hvar : (c.var : ℝ) = σ ^ 2) {α x : ℝ} (hx0 : 0 < x) (hxπ : x < π)
    {B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ} {Sm Sp : ℤ → TruncBlocks Θ hΘ V}
    {Wm Wp : ℤ → ℤ × ℤ → ℂ → RS Θ hΘ V}
    {K : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V}
    (hblock : ∀ k : ℤ, blockFn B (constEdge (edgeLim (Sm k) (Wm k) x))
      (constEdge (edgeLim (Sp k) (Wp k) x)) (K k) ((2 : ℝ) ^ k) x =
        ∫ u, (dyadicBump (u / 2 ^ k) : ℂ) * qgProfile hij S n c σ c.mean x (α + x) u) :
    TwoSepIdentity (evenQ hij S n c) α x B Sm Sp Wm Wp K := by
  obtain ⟨C, hC⟩ := evenQr_bounded hij hSb c hperp (α + x)
  exact twoSepIdentity_evenQ_of_blocks hij S c hvar hx0 hxπ
    (((continuousOn_evenQr hij hSc c hperp (α + x)).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) hC hblock

end Assembly

end StatMech.Ising.Scaling.Law.TwoSep
