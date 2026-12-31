/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.CollarAssembly3D

/-!
# A graph-norm limit that vanishes on an open set has vanishing `dsF` there (tensor rigidity 5d)

Step 5 of rung 5d needs: if test fields `w n → v` and `dsF (w n) → p` in `L²(μ_r)`, and `v = 0` a.e.
on an open `U ⊆ region`, then `p = 0` a.e. on `U`. The proof pairs with `u = g • e` (`g` smooth with
compact support in `U`, `e ∈ Sym6` fixed): `∫ ⟪dsF w_n, u⟫ = ∫ ⟪w_n, dsFAdj u⟫`
(`inner_dsF_dsFAdj`),
both sides pass to the `L²` limit, the right side is `∫ ⟪v, dsFAdj u⟫ = 0` since `dsFAdj u` vanishes
off `tsupport g ⊆ U`, and the fundamental lemma
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) finishes.

## Main results

* `tendsto_integral_inner`: `L²` convergence passes through the pairing with a fixed `L²` field.
* `memLp_dsFAdj_smul`: `dsFAdj (g • e) ∈ L²(μ_r)` and it vanishes off `tsupport g`.
* `ae_eq_zero_of_graph_limit`: the local lemma.

No mathematical novelty is claimed (distributional uniqueness of the weak derivative).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

namespace MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D

/-! ## Pairing with a fixed `L²` field -/

section Pairing

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- `L²` convergence `a n → a` passes through `∫ ⟪·, B⟫` for a fixed `B ∈ L²`. -/
theorem tendsto_integral_inner {a : ℕ → α → V} {a₀ B : α → V} (ha : ∀ n, MemLp (a n) 2 μ)
    (ha₀ : MemLp a₀ 2 μ) (hB : MemLp B 2 μ)
    (ht : Tendsto (fun n => eLpNorm (a n - a₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, ⟪a n z, B z⟫_ℂ ∂μ) atTop (𝓝 (∫ z, ⟪a₀ z, B z⟫_ℂ ∂μ)) := by
  have hL : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (ha₀.toLp a₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine ht.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(ha n).coeFn_toLp, ha₀.coeFn_toLp] with z h1 h2
    simp [h1, h2]
  have hi := Filter.Tendsto.inner (𝕜 := ℂ) hL (tendsto_const_nhds (x := hB.toLp B))
  have he : ∀ (f : α → V) (hf : MemLp f 2 μ),
      ⟪hf.toLp f, hB.toLp B⟫_ℂ = ∫ z, ⟪f z, B z⟫_ℂ ∂μ := fun f hf => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hB.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  simpa only [he] using hi

end Pairing

/-! ## The chart -/

variable (ch : ScatChart)

/-- A field continuous on the region and vanishing off a compact `S ⊆ region` is in `L²(μ_r)`. -/
theorem memLp_of_continuousOn {X : Type*} [NormedAddCommGroup X] {S : Set E3} (hSc : IsCompact S)
    (hSr : S ⊆ ch.region) (r : ℝ) {f : E3 → X} (hf : ContinuousOn f ch.region)
    (hS : ∀ z ∉ S, f z = 0) : MemLp f 2 (ch.measureF r) := by
  have hfc := PotentialsDensity3D.continuous_of_continuousOn ch hSc hSr hf hS
  have h1 := CollarAssembly3D.memLp_restrict (ch := ch) hSc hSr (r := r) hfc hS
  have hind : S.indicator f = f := by
    funext z; by_cases hz : z ∈ S
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz, hS z hz]
  rw [← hind]
  exact (memLp_indicator_iff_restrict hSc.measurableSet.nullMeasurableSet).2 h1

lemma unsym_zero (i j : Fin 3) : unsym 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [unsym]

/-- The smooth scalar multiple `g • e` of a fixed tensor. -/
def gsmul (g : E3 → ℝ) (e : Sym6) (z : E3) : Sym6 := ((g z : ℝ) : ℂ) • e

theorem contDiff_gsmul {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (e : Sym6) {n : ℕ∞} :
    ContDiff ℝ n (gsmul g e) :=
  ((Complex.ofRealCLM.contDiff.comp hg).smul contDiff_const).of_le (by exact_mod_cast le_top)

theorem gsmul_eq_zero {g : E3 → ℝ} (e : Sym6) {z : E3} (hz : z ∉ tsupport g) : gsmul g e z = 0 := by
  simp [gsmul, image_eq_zero_of_notMem_tsupport hz]

/-- `dsFAdj (g • e)` vanishes off `tsupport g`. -/
theorem dsFAdj_gsmul_eq_zero (F r : ℝ) {g : E3 → ℝ} (e : Sym6) {z : E3} (hz : z ∉ tsupport g) :
    ch.dsFAdj F r (gsmul g e) z = 0 := by
  have hev : ∀ᶠ y in 𝓝 z, y ∉ tsupport g := (isClosed_tsupport g).isOpen_compl.mem_nhds hz
  have hw : ∀ i j, ch.wU F r (gsmul g e) i j =ᶠ[𝓝 z] fun _ => 0 := fun i j => by
    filter_upwards [hev] with y hy
    simp [ScatChart.wU, gsmul_eq_zero e hy, unsym_zero]
  have hd : ∀ i j, fderiv ℝ (ch.wU F r (gsmul g e) i j) z = 0 := fun i j => by
    rw [(hw i j).fderiv_eq]; simp
  have h0 : ∀ i j, ch.wU F r (gsmul g e) i j z = 0 := fun i j => (hw i j).eq_of_nhds
  ext j
  simp [ScatChart.dsFAdj, hd, h0, gsmul_eq_zero e hz, unsym_zero]

/-- `dsFAdj (g • e)` is continuous on the region. -/
theorem continuousOn_dsFAdj_gsmul (F r : ℝ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (e : Sym6) :
    ContinuousOn (ch.dsFAdj F r (gsmul g e)) ch.region := by
  have hu : ContDiff ℝ 1 (gsmul g e) := contDiff_gsmul hg e
  have hreg := ch.isOpen_region
  have hwU : ∀ i j, ContDiffOn ℝ 1 (ch.wU F r (gsmul g e) i j) ch.region := fun i j =>
    ch.contDiffOn_wU F r hu i j
  have hfr : ∀ i, Continuous fun z => ch.frame z i := fun i =>
    (ch.contDiff_frame i).continuous
  have hD : ∀ i j, ContinuousOn
      (fun z => fderiv ℝ (ch.wU F r (gsmul g e) i j) z (ch.frame z i)) ch.region := fun i j =>
    ((hwU i j).continuousOn_fderiv_of_isOpen hreg le_rfl).clm_apply (hfr i).continuousOn
  have hdiv : ∀ i, Continuous (divE fun z => ch.frame z i) := fun i => by
    unfold divE
    refine continuous_finsetSum _ fun k _ => ?_
    have hk : ContDiff ℝ 2 fun z => ch.frame z i k :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).contDiff).comp (ch.contDiff_frame i)
    exact (hk.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcoef : ContinuousOn (fun z => ((rexp (F / ch.x z) / ch.weight r z : ℝ) : ℂ)) ch.region :=
    Complex.continuous_ofReal.comp_continuousOn
      (((Real.continuous_exp.comp_continuousOn ((ch.contDiffOn_div_x F).continuousOn))).div
        (ch.contDiffOn_weight r).continuousOn fun z hz => (ch.weight_pos r hz).ne')
  have hΓ : ∀ j i l, Continuous fun z => ch.Γs z j i l := fun j i l =>
    (((ch.contDiff_Γ j i l).continuous).add ((ch.contDiff_Γ j l i).continuous)).div_const 2
  have hus : ∀ i l, Continuous fun z => unsym (gsmul g e z) i l := fun i l => by
    have hc : ∀ k : Fin 6, Continuous fun z => gsmul g e z k := fun k =>
      ((EuclideanSpace.proj (𝕜 := ℂ) k : Sym6 →L[ℂ] ℂ).continuous).comp hu.continuous
    fin_cases i <;> fin_cases l <;> simp only [unsym] <;>
      first | exact hc _ | exact (hc _).div_const _
  unfold ScatChart.dsFAdj
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  refine ContinuousOn.sub (ContinuousOn.neg (hcoef.mul (continuousOn_finsetSum _ fun i _ =>
    (hD i j).add ((Complex.continuous_ofReal.comp (hdiv i)).continuousOn.mul
      (hwU i j).continuousOn)))) ?_
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (Complex.continuous_ofReal.comp (hΓ j i l)).mul (hus i l)).continuousOn

theorem memLp_dsFAdj_gsmul (F r : ℝ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgr : tsupport g ⊆ ch.region) (e : Sym6) :
    MemLp (ch.dsFAdj F r (gsmul g e)) 2 (ch.measureF r) :=
  memLp_of_continuousOn ch hgc hgr r (continuousOn_dsFAdj_gsmul ch F r hg e)
    fun _ hz => dsFAdj_gsmul_eq_zero ch F r e hz

theorem memLp_gsmul (r : ℝ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgr : tsupport g ⊆ ch.region) (e : Sym6) : MemLp (gsmul g e) 2 (ch.measureF r) :=
  memLp_of_continuousOn ch hgc hgr r (contDiff_gsmul hg e (n := 0)).continuous.continuousOn
    fun _ hz => gsmul_eq_zero e hz

theorem memLp_testField (r : ℝ) {v : E3 → Vec3C} (hv : ch.IsTestField v) :
    MemLp v 2 (ch.measureF r) :=
  memLp_of_continuousOn ch hv.2.1 hv.2.2 r hv.1.continuous.continuousOn
    fun _ hz => image_eq_zero_of_notMem_tsupport hz

/-- `μ_r ≪ volume`. -/
theorem measureF_ac (r : ℝ) : ch.measureF r ≪ volume := withDensity_absolutelyContinuous _ _

/-- An `L²` limit of `L²` fields is `L²`. -/
theorem memLp_of_tendsto {X : Type*} [NormedAddCommGroup X] {r : ℝ} {a : ℕ → E3 → X} {a₀ : E3 → X}
    (ha : ∀ n, MemLp (a n) 2 (ch.measureF r))
    (ht : Tendsto (fun n => eLpNorm (a n - a₀) 2 (ch.measureF r)) atTop (𝓝 0)) :
    MemLp a₀ 2 (ch.measureF r) := by
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
  have hd : MemLp (a n - a₀) 2 (ch.measureF r) := lt_trans hn ENNReal.one_lt_top
  simpa using (ha n).sub hd

/-! ## The local lemma -/

/-- **Step 5's local lemma.** Test fields `w n → v` and `dsF (w n) → p` in `L²(μ_r)`, and `v = 0`
a.e. on an open `U ⊆ region`. Then `p = 0` (`μ_r`-a.e., equivalently `volume`-a.e.) on `U`. -/
theorem ae_eq_zero_of_graph_limit (F r : ℝ) {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region)
    {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C} {p : E3 → Sym6} (hw : ∀ n, ch.IsTestField (w n))
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0))
    (hv0 : ∀ᵐ z ∂volume.restrict U, v z = 0) :
    ∀ᵐ z ∂(ch.measureF r).restrict U, p z = 0 := by
  set μ := ch.measureF r
  have hac := measureF_ac ch r
  have hwL : ∀ n, MemLp (w n) 2 μ := fun n => memLp_testField ch r (hw n)
  have hDL : ∀ n, MemLp (ch.dsF F (w n)) 2 μ := fun n =>
    PotentialsDensity3D.memLp_dsF ch F r ((hw n).1.of_le (by exact_mod_cast le_top)) (hw n).2.1
      (hw n).2.2
  have hvL : MemLp v 2 μ := memLp_of_tendsto ch hwL hv
  have hpL : MemLp p 2 μ := memLp_of_tendsto ch hDL hp
  have hv0' : ∀ᵐ z ∂μ.restrict U, v z = 0 := (hac.restrict U).ae_le hv0
  -- (1) the pairing with `g • e` vanishes
  have hpair : ∀ g : E3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ e : Sym6, ∫ z, ⟪p z, gsmul g e z⟫_ℂ ∂μ = 0 := by
    intro g hg hgc hgU e
    have hgr := hgU.trans hUr
    have hA := memLp_dsFAdj_gsmul ch F r hg hgc hgr e
    have hB := memLp_gsmul ch r hg hgc hgr e
    have h1 := tendsto_integral_inner hDL hpL hB hp
    have h2 := tendsto_integral_inner hwL hvL hA hv
    have heq : ∀ n, ∫ z, ⟪ch.dsF F (w n) z, gsmul g e z⟫_ℂ ∂μ =
        ∫ z, ⟪w n z, ch.dsFAdj F r (gsmul g e) z⟫_ℂ ∂μ := fun n =>
      ch.inner_dsF_dsFAdj F r (hw n) (contDiff_gsmul hg e)
    have h0 : ∫ z, ⟪v z, ch.dsFAdj F r (gsmul g e) z⟫_ℂ ∂μ = 0 := by
      have hz : (fun z => ⟪v z, ch.dsFAdj F r (gsmul g e) z⟫_ℂ) =ᵐ[μ] 0 := by
        have hU' : ∀ᵐ z ∂μ, z ∈ U → v z = 0 :=
          (ae_restrict_iff' hU.measurableSet).1 hv0'
        filter_upwards [hU'] with z hz
        by_cases hzU : z ∈ U
        · simp [hz hzU]
        · have : z ∉ tsupport g := fun h => hzU (hgU h)
          simp [dsFAdj_gsmul_eq_zero ch F r e this]
      rw [integral_congr_ae hz]; simp
    rw [← h0]
    exact tendsto_nhds_unique (h1.congr heq) h2
  -- (2) the fundamental lemma
  have hloc : LocallyIntegrableOn p U μ := by
    intro z hz
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU z hz
    have hcl : Metric.closedBall z (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hδU
    refine ⟨Metric.closedBall z (δ / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds z (half_pos hδ)), ?_⟩
    have : IsFiniteMeasure (μ.restrict (Metric.closedBall z (δ / 2))) :=
      isFiniteMeasure_restrict.2 (PotentialsDensity3D.measureF_lt_top ch r
        (isCompact_closedBall z (δ / 2)) (hcl.trans hUr)).ne
    exact (hpL.restrict _).integrable one_le_two
  have hmain := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU => by
    set X := ∫ z, g z • p z ∂μ
    have hint : Integrable (fun z => g z • p z) μ := by
      have hgr := hgU.trans hUr
      have hfin : IsFiniteMeasure (μ.restrict (tsupport g)) :=
        isFiniteMeasure_restrict.2 (PotentialsDensity3D.measureF_lt_top ch r hgc hgr).ne
      have hpI : Integrable p (μ.restrict (tsupport g)) := (hpL.restrict _).integrable one_le_two
      obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
      have hI : IntegrableOn (fun z => g z • p z) (tsupport g) μ :=
        hpI.bdd_smul C hg.continuous.aestronglyMeasurable (Eventually.of_forall hC)
      refine (integrableOn_iff_integrable_of_support_subset ?_).1 hI
      intro z hz
      by_contra h
      exact hz (by simp [image_eq_zero_of_notMem_tsupport h])
    have hX : ⟪X, X⟫_ℂ = 0 := by
      have h := hpair g hg hgc hgU X
      have hc : ∀ z, ⟪X, g z • p z⟫_ℂ = conj ⟪p z, gsmul g X z⟫_ℂ := fun z => by
        simp only [gsmul, inner_smul_right, Complex.conj_ofReal, map_mul, inner_conj_symm]
        rw [← Complex.coe_smul, inner_smul_right]
      calc ⟪X, X⟫_ℂ = ∫ z, ⟪X, g z • p z⟫_ℂ ∂μ := (integral_inner hint X).symm
        _ = ∫ z, conj ⟪p z, gsmul g X z⟫_ℂ ∂μ := integral_congr_ae (Eventually.of_forall hc)
        _ = conj (∫ z, ⟪p z, gsmul g X z⟫_ℂ ∂μ) := integral_conj
        _ = 0 := by rw [h, map_zero]
    exact inner_self_eq_zero.1 hX
  exact (ae_restrict_iff' hU.measurableSet).2 hmain

/-- The `volume` form (`μ_r` and `volume` have the same null sets on the region). -/
theorem ae_eq_zero_of_graph_limit_vol (F r : ℝ) {U : Set E3} (hU : IsOpen U)
    (hUr : U ⊆ ch.region) {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C} {p : E3 → Sym6}
    (hw : ∀ n, ch.IsTestField (w n))
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0))
    (hv0 : ∀ᵐ z ∂volume.restrict U, v z = 0) :
    ∀ᵐ z ∂volume.restrict U, p z = 0 := by
  have h := ae_eq_zero_of_graph_limit ch F r hU hUr hw hv hp hv0
  rw [ae_restrict_iff' hU.measurableSet] at h ⊢
  rw [ScatChart.measureF, ae_withDensity_iff (ch.measurable_dens r).coe_nnreal_ennreal] at h
  filter_upwards [h] with z hz hzU
  refine hz ?_ hzU
  simp only [ScatChart.dens, indicator_of_mem (hUr hzU), ne_eq, ENNReal.coe_eq_zero,
    Real.toNNReal_eq_zero, not_le]
  exact ch.weight_pos r (hUr hzU)

end MathlibExt.Analysis.Scattering.GraphLimitLocalZero3D
