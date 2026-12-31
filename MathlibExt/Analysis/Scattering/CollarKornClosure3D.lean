/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CollarPoincareDensity3D

/-!
# Full-gradient convergence of the approximants from Korn (tensor rigidity, rung 5bd-korn)

`CollarPoincareDensity3D.closure_weak` turns `L¹_loc` convergence of `C¹` approximants `v n → v₀`
*and of their full gradients* into a weak gradient of `v₀` and the identity `wdsF v₀ Dv₀ = g`.
The density step only controls `v n` and `dsF (v n)` in the weighted `L²(μ_r)`. This file supplies
the missing gradient convergence from Korn's inequality.

## Main results

* `exists_L2_limit`: a sequence with `‖f n − f m‖₂ ≤ β n + β m`, `β → 0`, has an `L²` limit.
* `exists_frameD_limit`: Korn for the differences makes the frame gradients `frameD (v n)`
  converge in `L²(μ_r|_S)`.
* `fderiv_eq_sum`, `L1locTendsto_fderiv`: through a continuous coframe `θ`, frame-gradient
  convergence gives coordinate-gradient convergence in `L¹_loc(U)`, to `Σᵢ G_{ij} θⁱ`.
* `locallyIntegrableOn_of_L1locTendsto`: `L¹_loc` limits of locally integrable functions are
  locally integrable.
* `measureF_ac_region`: `μ_r ≪ volume|_region`.
* `korn_closure`: the assembly. From `L²(μ_r|_S)` convergence of `v n` and `dsF (v n)` plus Korn
  for the differences, `v₀` has a weak gradient `Dv₀` on `U` with `wdsF v₀ Dv₀ = g` a.e. on `U`.

Korn's inequality is a hypothesis here (`hK`), in the difference form that
`ScatKornGlobal3D.scat_korn_box` gives for `C²` compactly supported fields by linearity; that module
is on an unmerged branch, so it is not imported.

No mathematical novelty is claimed: this is the standard closure argument behind the
Stefanov–Uhlmann–Vasy tensor-rigidity proof.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
open MathlibExt.Analysis.Scattering.CollarPoincareDensity3D

namespace MathlibExt.Analysis.Scattering.CollarKornClosure3D

section Abstract

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]

theorem lintegral_sq_eq {f : α → V} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num) hf
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact_mod_cast h.symm

/-- **An `L²` limit from a Cauchy bound.** If `‖f n − f m‖₂ ≤ β n + β m` with `β → 0`, the
`f n` converge in `L²` to some `g`. -/
theorem exists_L2_limit [CompleteSpace V] {f : ℕ → α → V} (hm : ∀ n, MemLp (f n) 2 μ)
    {β : ℕ → ℝ≥0∞} (hβ : Tendsto β atTop (𝓝 0))
    (hle : ∀ n m, eLpNorm (f n - f m) 2 μ ≤ β n + β m) :
    ∃ g, MemLp g 2 μ ∧ Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0) := by
  set F : ℕ → Lp V 2 μ := fun n => (hm n).toLp (f n)
  have hc : CauchySeq F := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hβ.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨N, fun m hm' n hn => ?_⟩
    rw [Lp.edist_toLp_toLp]
    calc eLpNorm (f m - f n) 2 μ ≤ β m + β n := hle m n
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN m hm') (hN n hn)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, Lp.memLp L, ?_⟩
  rw [← Lp.toLp_coeFn L (Lp.memLp L)] at hL
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hm _ (Lp.memLp L)).1 hL

theorem eLpNorm_sub_sub_le (a b c : α → V) :
    eLpNorm (a - b) 2 μ ≤ eLpNorm (a - c) 2 μ + eLpNorm (b - c) 2 μ := by
  have e : a - b = (a - c) - (b - c) := by abel
  rw [e]
  exact eLpNorm_sub_le (by norm_num)

end Abstract

section Korn

variable {ch : ScatChart} {F r : ℝ}

/-- **The frame gradients of the approximants converge (Korn).** On a set `S`, with
`μ = μ_r|_S`: if `v n → v₀` and `dsF (v n) → g` in `L²(μ)`, and Korn's inequality holds for the
differences, `‖∇_V (v n) − ∇_V (v m)‖ ≤ C (‖dsF (v n) − dsF (v m)‖ + ‖v n − v m‖)`, then the frame
gradients `∇_V (v n) = frameD (v n)` converge in `L²(μ)` to some `G`. -/
theorem exists_frameD_limit {S : Set E3} {v : ℕ → E3 → Vec3C} {v₀ : E3 → Vec3C}
    {g : E3 → Sym6} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmD : ∀ n, MemLp (ch.frameD (v n)) 2 ((ch.measureF r).restrict S))
    (hK : ∀ n m, eLpNorm (ch.frameD (v n) - ch.frameD (v m)) 2 ((ch.measureF r).restrict S) ≤
      C * (eLpNorm (ch.dsF F (v n) - ch.dsF F (v m)) 2 ((ch.measureF r).restrict S) +
        eLpNorm (v n - v m) 2 ((ch.measureF r).restrict S)))
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    ∃ G : E3 → Fin 3 → Fin 3 → ℂ, MemLp G 2 ((ch.measureF r).restrict S) ∧
      Tendsto (fun n => eLpNorm (ch.frameD (v n) - G) 2 ((ch.measureF r).restrict S)) atTop
        (𝓝 0) := by
  set μ := (ch.measureF r).restrict S
  set β : ℕ → ℝ≥0∞ := fun n =>
    C * (eLpNorm (ch.dsF F (v n) - g) 2 μ + eLpNorm (v n - v₀) 2 μ)
  have hβ : Tendsto β atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (htg.add htv) (Or.inr hC) (a := C)
    simpa using h
  refine exists_L2_limit hmD hβ fun n m => (hK n m).trans ?_
  calc C * (eLpNorm (ch.dsF F (v n) - ch.dsF F (v m)) 2 μ + eLpNorm (v n - v m) 2 μ) ≤
      C * ((eLpNorm (ch.dsF F (v n) - g) 2 μ + eLpNorm (ch.dsF F (v m) - g) 2 μ) +
        (eLpNorm (v n - v₀) 2 μ + eLpNorm (v m - v₀) 2 μ)) := by
        gcongr
        · exact eLpNorm_sub_sub_le _ _ _
        · exact eLpNorm_sub_sub_le _ _ _
    _ = β n + β m := by simp only [β]; ring

end Korn

section Gradient

variable {ch : ScatChart}

theorem continuous_frameD {w : E3 → Vec3C} (hw : ContDiff ℝ 1 w) : Continuous (ch.frameD w) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hc : ContDiff ℝ 1 fun y => w y j :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp hw
  exact (hc.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous

/-- The coordinate derivative in terms of the frame derivatives: `dw_j = Σᵢ (V_i w_j) θⁱ`. -/
theorem fderiv_eq_sum {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {U : Set E3} (hθ : IsCoframe ch θ U)
    {z : E3} (hz : z ∈ U) (w : E3 → Vec3C) (j : Fin 3) :
    fderiv ℝ (fun y => w y j) z = ∑ i, (θ z i).smulRight (ch.frameD w z i j) := by
  refine ContinuousLinearMap.ext fun a => ?_
  conv_lhs => rw [hθ.span z hz a]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ScatChart.frameD]

/-- **Coordinate gradients from frame gradients.** If the frame gradients `frameD (v n)` converge
in `L¹_loc(U)` to `G`, the coordinate gradients `d(v n)_j` converge in `L¹_loc(U)` to
`Σᵢ G_{ij} θⁱ`, for a coframe `θ` continuous on `U`. -/
theorem L1locTendsto_fderiv {U : Set E3} {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)}
    (hθ : IsCoframe ch θ U) (hθc : ∀ i, ContinuousOn (fun z => θ z i) U)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ContDiff ℝ 1 (v n)) {G : E3 → Fin 3 → Fin 3 → ℂ}
    (hG : StronglyMeasurable G) (h : L1locTendsto (fun n => ch.frameD (v n)) G U) (j : Fin 3) :
    L1locTendsto (fun n z => fderiv ℝ (fun y => v n y j) z)
      (fun z => ∑ i, (θ z i).smulRight (G z i j)) U := fun K hKU hK => by
  have hKm := hK.isClosed.measurableSet
  choose Θ hΘ using fun i => hK.exists_bound_of_continuousOn ((hθc i).mono hKU)
  set d : ℕ → Fin 3 → E3 → ℝ≥0∞ := fun n i z => ‖ch.frameD (v n) z i j - G z i j‖ₑ
  have hGij : ∀ i, AEStronglyMeasurable (fun z => G z i j) (volume.restrict K) := fun i =>
    ((continuous_apply j).comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable hG)).aestronglyMeasurable
  have hdm : ∀ n i, AEMeasurable (d n i) (volume.restrict K) := fun n i =>
    ((((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_frameD (hv n)))).aestronglyMeasurable.sub (hGij i)).eNorm)
  have hpt : ∀ n, ∀ z ∈ K, ‖fderiv ℝ (fun y => v n y j) z - ∑ i, (θ z i).smulRight (G z i j)‖ₑ ≤
      ∑ i, ENNReal.ofReal (Θ i) * d n i z := fun n z hz => by
    have e : ∀ i, (θ z i).smulRight (ch.frameD (v n) z i j) - (θ z i).smulRight (G z i j) =
        (θ z i).smulRight (ch.frameD (v n) z i j - G z i j) := fun i => by
      ext a; simp [smul_sub]
    rw [fderiv_eq_sum hθ (hKU hz), ← Finset.sum_sub_distrib]
    simp only [e]
    refine (eNorm_sum_le (Finset.univ : Finset (Fin 3))
      (fun i => (θ z i).smulRight (ch.frameD (v n) z i j - G z i j))).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← ofReal_norm,
      ContinuousLinearMap.norm_smulRight_apply, ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [d, ← ofReal_norm]
    gcongr
    exact hΘ i z hz
  have hint : ∀ n, ∫⁻ z in K, ‖fderiv ℝ (fun y => v n y j) z -
      ∑ i, (θ z i).smulRight (G z i j)‖ₑ ≤
      ∑ i, ENNReal.ofReal (Θ i) * ∫⁻ z in K, d n i z := fun n => by
    refine (lintegral_mono_ae ((ae_restrict_iff' hKm).2 (Eventually.of_forall (hpt n)))).trans ?_
    rw [lintegral_finsetSum' _ fun i _ => (hdm n i).const_mul _]
    exact Finset.sum_le_sum fun i _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
  have hdi : ∀ i, Tendsto (fun n => ∫⁻ z in K, d n i z) atTop (𝓝 0) := fun i => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hKU hK)
      (fun _ => bot_le) fun n => lintegral_mono fun z => ?_
    have hn := (norm_le_pi_norm ((ch.frameD (v n) z - G z) i) j).trans
      (norm_le_pi_norm (ch.frameD (v n) z - G z) i)
    exact eNorm_le_iff_norm_le.2 hn
  have hsum : Tendsto (fun n => ∑ i, ENNReal.ofReal (Θ i) * ∫⁻ z in K, d n i z) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      ENNReal.Tendsto.const_mul (hdi i) (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (Θ i))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) hint

/-- An `L¹_loc(U)` limit of locally integrable functions is locally integrable on `U`. -/
theorem locallyIntegrableOn_of_L1locTendsto {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {U : Set E3} (hU : IsOpen U)
    {f : ℕ → E3 → V} {f₀ : E3 → V} (hf : ∀ n, LocallyIntegrableOn (f n) U)
    (hf₀ : AEStronglyMeasurable f₀ (volume.restrict U)) (h : L1locTendsto f f₀ U) :
    LocallyIntegrableOn f₀ U := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK => ?_
  obtain ⟨n, hn⟩ := ((h K hKU hK).eventually (gt_mem_nhds zero_lt_one)).exists
  have hfn := (hf n).integrableOn_compact_subset hKU hK
  have hm : AEStronglyMeasurable f₀ (volume.restrict K) :=
    hf₀.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hd : IntegrableOn (fun z => f n z - f₀ z) K := ⟨hfn.1.sub hm, hn.trans ENNReal.one_lt_top⟩
  exact (hfn.sub hd).congr_fun (fun z _ => sub_sub_cancel _ _) hK.measurableSet

end Gradient

section Closure

variable {ch : ScatChart} {r : ℝ}

theorem tendsto_lintegral_sq {V : Type*} [NormedAddCommGroup V] {μ : Measure E3}
    {f : ℕ → E3 → V} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ‖f n z‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  simp only [fun n => lintegral_sq_eq (hf n)]
  have := ((ENNReal.continuous_pow 2).tendsto 0).comp h
  simpa [Function.comp_def] using this

/-- `μ_r` lives on the region. -/
theorem measureF_ac_region (r : ℝ) : ch.measureF r ≪ volume.restrict ch.region := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hr := ch.isOpen_region.measurableSet
  rw [Measure.restrict_apply hA] at h0
  have e : (fun z => (ch.dens r z : ℝ≥0∞)) =
      ch.region.indicator fun z => ((ch.weight r z).toNNReal : ℝ≥0∞) := funext fun z => by
    by_cases hz : z ∈ ch.region <;> simp [ScatChart.dens, hz]
  rw [ScatChart.measureF, withDensity_apply _ hA, e, lintegral_indicator hr,
    Measure.restrict_restrict hr, Measure.restrict_eq_zero.2 (by rwa [inter_comm]),
    lintegral_zero_measure]

/-- **Korn closure (rung 5bd-korn).** On an open `U ⊆ S ∩ region` carrying a continuous coframe:
let `C¹` fields `v n` converge to `v₀`, and `dsF (v n)` to `g`, in `L²(μ_r|_S)`, and let Korn's
inequality hold for the differences (with the frame gradients in `L²(μ_r|_S)`). Then there is a
`Dv₀` that is a weak gradient of every component of `v₀` on `U`, with `wdsF v₀ Dv₀ = g` a.e. on
`U`. These are exactly the conclusions `closure_weak` draws from its `L¹_loc` hypotheses; here the
gradient hypothesis is replaced by Korn. -/
theorem korn_closure {S U : Set E3} (hU : IsOpen U) (hUS : U ⊆ S) (hUr : U ⊆ ch.region) (F : ℝ)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ContDiff ℝ 1 (v n)) {v₀ : E3 → Vec3C}
    (hv₀m : AEStronglyMeasurable v₀ volume) {g : E3 → Sym6} (hgm : AEStronglyMeasurable g volume)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmD : ∀ n, MemLp (ch.frameD (v n)) 2 ((ch.measureF r).restrict S))
    (hK : ∀ n m, eLpNorm (ch.frameD (v n) - ch.frameD (v m)) 2 ((ch.measureF r).restrict S) ≤
      C * (eLpNorm (ch.dsF F (v n) - ch.dsF F (v m)) 2 ((ch.measureF r).restrict S) +
        eLpNorm (v n - v m) 2 ((ch.measureF r).restrict S)))
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ, (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, wdsF ch F v₀ Dv₀ z = g z := by
  set μ := (ch.measureF r).restrict S
  have hac : μ ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict S).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hUm := hU.measurableSet
  have hacr : μ ≪ volume.restrict ch.region :=
    ((measureF_ac_region r).restrict S).trans Measure.restrict_le_self.absolutelyContinuous
  -- the frame-gradient limit, made strongly measurable
  obtain ⟨G₁, hG₁⟩ := exists_frameD_limit hC hmD hK htv htg
  have hG₁a : AEStronglyMeasurable G₁ μ := hG₁.1.aestronglyMeasurable
  have htG₁ := hG₁.2
  set G := hG₁a.mk G₁
  have hGs : StronglyMeasurable G := hG₁a.stronglyMeasurable_mk
  have htG : Tendsto (fun n => eLpNorm (ch.frameD (v n) - G) 2 μ) atTop (𝓝 0) := by
    refine htG₁.congr fun n => eLpNorm_congr_ae ?_
    exact (EventuallyEq.refl _ _).sub hG₁a.ae_eq_mk
  set Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ := fun j z => ∑ i, (θ z i).smulRight (G z i j)
  -- `L²(μ_r|_S)` convergence gives `L¹_loc(U)` convergence
  have hvc : ∀ n, AEStronglyMeasurable (v n) (volume.restrict U) := fun n =>
    (hv n).continuous.aestronglyMeasurable
  have hL1v : L1locTendsto v v₀ U :=
    L1locTendsto_of_measureF hUS hUr hvc hv₀m.restrict
      (tendsto_lintegral_sq (fun n => (hv n).continuous.aestronglyMeasurable.sub
        (hv₀m.mono_ac hac)) htv)
  have hL1D : L1locTendsto (fun n => ch.frameD (v n)) G U :=
    L1locTendsto_of_measureF hUS hUr (fun n => (continuous_frameD (hv n)).aestronglyMeasurable)
      hGs.aestronglyMeasurable
      (tendsto_lintegral_sq (fun n => (continuous_frameD (hv n)).aestronglyMeasurable.sub
        hGs.aestronglyMeasurable) htG)
  have hL1g : L1locTendsto (fun n => ch.dsF F (v n)) g U :=
    L1locTendsto_of_measureF hUS hUr
      (fun n => ((continuousOn_dsF ch F (hv n)).mono hUr).aestronglyMeasurable hUm) hgm.restrict
      (tendsto_lintegral_sq (fun n => (((continuousOn_dsF ch F (hv n)).aestronglyMeasurable
        ch.isOpen_region.measurableSet).mono_ac hacr).sub (hgm.mono_ac hac)) htg)
  have htD : ∀ j, L1locTendsto (fun n z => fderiv ℝ (fun y => v n y j) z) (Dv₀ j) U :=
    L1locTendsto_fderiv hθ hθc hv hGs hL1D
  -- measurability and local integrability of the limits
  have hc : ∀ n j, ContDiff ℝ 1 fun y => v n y j := fun n j =>
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp (hv n)
  have hDm : ∀ j, AEStronglyMeasurable (Dv₀ j) (volume.restrict U) := fun j => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ E3 ℂ).aestronglyMeasurable_comp₂
      ((hθc i).aestronglyMeasurable hUm)
      ((continuous_apply j).comp_stronglyMeasurable
        ((continuous_apply i).comp_stronglyMeasurable hGs)).aestronglyMeasurable
  have hv₀j : ∀ j, LocallyIntegrableOn (fun z => v₀ z j) U := fun j =>
    locallyIntegrableOn_of_L1locTendsto hU
      (fun n => (hc n j).continuous.locallyIntegrable.locallyIntegrableOn U)
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hv₀m.restrict)
      (L1locTendsto_coord hL1v j)
  have hDv₀ : ∀ j, LocallyIntegrableOn (Dv₀ j) U := fun j =>
    locallyIntegrableOn_of_L1locTendsto hU
      (fun n => ((hc n j).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn U)
      (hDm j) (htD j)
  obtain ⟨h1, h2⟩ := closure_weak hU hUr F hv hv₀j hDv₀ hv₀m.restrict hDm hL1v htD
  exact ⟨Dv₀, h1, h2 g hgm hL1g⟩

end Closure

end MathlibExt.Analysis.Scattering.CollarKornClosure3D
