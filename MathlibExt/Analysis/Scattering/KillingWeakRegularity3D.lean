/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Unique continuation for weak Killing fields (rung 5e-reg)

Rung 5e-core (`KillingUniqueContinuation3D`) proves unique continuation for `C²` solutions of
the coordinate Killing equation `∂ᵢ wⱼ + ∂ⱼ wᵢ = 2 Γˡᵢⱼ wₗ`. Here the smoothness assumption is
removed: `w` only needs to be locally integrable with a locally integrable weak gradient `G`
(so `W^{1,1}_loc`, which contains `H¹_loc`), the equation `G u v + G v u = 2 w (Γ u v)` only
holds almost everywhere, and the conclusion is `w = 0` a.e.

Route (mollification, no ACL representatives and no Fubini along lines):
* `HasWeakGradOn.contDiff_one`, `HasWeakGradOn.vec`, `HasWeakGradOn.product`: the weak gradient
  may be tested against `C¹` (scalar or vector) test fields, which gives the weak product rule
  with a `C¹` coefficient `Γ`.
* `HasWeakGradOn.killing_second`: the **weak Hessian identity**
  `∫ ∂ₐψ G(b)(c) = -∫ ψ (Y(a,b,c) + Y(b,a,c) - Y(c,a,b))`, `Y(p,q,r) = G p (Γ q r) + w (∂ₚΓ q r)`,
  from the symmetry of `D²ψ` alone.
* `weakSys_jet`: hence the 1-jet `J = (w, G)` solves the first-order system `∂ᵤ J = A u J`
  weakly, with `A = kA Γ` continuous; `weakSys_jet_on` and `continuousOn_kA` need `Γ` to be
  `C¹` only on `U`, by a cutoff `exists_contDiff_eqOn` near each compact subset.
* `WeakSys.uniqueContinuation`: **unique continuation for weak solutions of a first-order system
  with continuous coefficients.** For the mollified `Jε = ρε ⋆ J`, `∂ᵤ Jε = ρε ⋆ (A u J)`
  (`fderiv_mollify_apply`), so the commutator is at most `ω_A(ε) ‖u‖ (ρε ⋆ ‖J‖)`
  (`norm_commutator_le`), which is small in `L¹` only. Grönwall is run on
  `t ↦ ∫_{B} ‖Jε(y + z + t e)‖ dz`, i.e. on translates of a ball (`mollify_translate_le`), and
  `ε → 0` by Fatou and a.e. convergence of mollifiers (`local_step`). A clopen argument ends it.
* `killing_weak_uniqueContinuation`: the headline.
* Control `killing_weak_uc_needs_connected`: on `(0,1) ∪ (2,3) ⊆ ℝ` with `Γ = 0`, a locally
  constant covector satisfies every hypothesis except preconnectedness, vanishes on `(0,1)`, and
  is not a.e. zero.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016));
unique continuation of Killing fields from their 1-jet and the mollification argument are
classical.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory Function
open scoped ContDiff Convolution

-- the norm on three-fold nested continuous linear maps needs one more pending level
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `J` solves the first-order system `∂ᵤ J = A u J` weakly on `U`. -/
def WeakSys (J : E → F) (A : E → E →L[ℝ] F →L[ℝ] F) (U : Set E) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ u : E,
    ∫ x, fderiv ℝ ψ x u • J x = -∫ x, ψ x • A x u (J x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reflected bump `q ↦ ρ (x - q)`. -/
theorem fderiv_reflect {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (x q u : E) :
    fderiv ℝ (fun q => ρ (x - q)) q u = -fderiv ℝ ρ (x - q) u := by
  have h1 : HasFDerivAt (fun q : E => x - q) (-ContinuousLinearMap.id ℝ E) q := by
    exact (hasFDerivAt_id (𝕜 := ℝ) q).const_sub x
  have h2 := ((hρ.differentiable one_ne_zero) (x - q)).hasFDerivAt.comp q h1
  have h3 : fderiv ℝ (fun q => ρ (x - q)) q = _ := h2.fderiv
  rw [h3]
  simp

omit [CompleteSpace F] in
/-- **Derivative of a mollification.** If `J = Jt` on `closedBall x r`, `closedBall x r ⊆ U`
and `ρ` is a smooth bump supported in `closedBall 0 r`, then
`D(ρ ⋆ Jt)(x) u = ∫ ρ(x - q) • A q u (J q)`. -/
theorem fderiv_mollify_apply {J Jt : E → F} {A : E → E →L[ℝ] F →L[ℝ] F} {U : Set E}
    (hW : WeakSys J A U) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {r : ℝ} (hρs : tsupport ρ ⊆ closedBall 0 r) (hJt : LocallyIntegrable Jt)
    {x : E} (hxU : closedBall x r ⊆ U) (hJJ : ∀ q ∈ closedBall x r, Jt q = J q) (u : E) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt) x u =
      ∫ q, ρ (x - q) • A q u (J q) := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hD := hρc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ1 hJt x
  rw [hD.fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ ρ) Jt x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E) volume :=
    (hρc.fderiv ℝ).convolutionExists_left _ (hρ1.continuous_fderiv one_ne_zero) hJt x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
  -- change variables `t = x - q`
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  -- `Jt = J` where the integrand lives
  have hsupp : ∀ q, fderiv ℝ ρ (x - q) u • Jt q = fderiv ℝ ρ (x - q) u • J q := by
    intro q
    by_cases hq : q ∈ closedBall x r
    · rw [hJJ q hq]
    · have : x - q ∉ tsupport ρ := by
        intro h
        apply hq
        have := hρs h
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using this
      have h0 : fderiv ℝ ρ (x - q) = 0 :=
        fderiv_of_notMem_tsupport (𝕜 := ℝ) this
      simp [h0]
  simp_rw [hsupp]
  -- the weak equation with the test `ψ q = ρ (x - q)`
  set ψ : E → ℝ := fun q => ρ (x - q)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := by
    have := hρc.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft x))
    convert this using 1
    funext q
    simp [ψ, sub_eq_add_neg]
  have hψs : tsupport ψ ⊆ U := by
    intro q hq
    apply hxU
    have : x - q ∈ tsupport ρ := by
      have := tsupport_comp_subset_preimage ρ (f := fun q => x - q)
        (continuous_const.sub continuous_id) hq
      simpa using this
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hρs this
  have hw := hW ψ hψ hψc hψs u
  simp only [ψ, fderiv_reflect hρ1, neg_smul, integral_neg] at hw
  rw [← neg_eq_iff_eq_neg.mpr hw, neg_neg]


/-- **Commutator bound.** With `A` continuous and `‖A q - A x‖ ≤ η` on `closedBall x r`, the
mollified field solves the system up to `η ‖u‖ (ρ ⋆ ‖Jt‖)(x)`. -/
theorem norm_commutator_le {J Jt : E → F} {A : E → E →L[ℝ] F →L[ℝ] F} {U : Set E}
    (hW : WeakSys J A U) (hA : Continuous A) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : ∀ q, 0 ≤ ρ q)
    {r : ℝ} (hρs : tsupport ρ ⊆ closedBall 0 r) (hJt : Integrable Jt)
    {x : E} (hxU : closedBall x r ⊆ U) (hJJ : ∀ q ∈ closedBall x r, Jt q = J q) {η : ℝ}
    (hη : ∀ q ∈ closedBall x r, ‖A q - A x‖ ≤ η) (u : E) :
    ‖fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt) x u -
        A x u ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt) x)‖ ≤
      η * ‖u‖ * (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun q => ‖Jt q‖) x := by
  rw [fderiv_mollify_apply hW hρ hρc hρs hJt.locallyIntegrable hxU hJJ u]
  simp only [convolution_lsmul_swap]
  -- the integrand vanishes off `closedBall x r`
  have hoff : ∀ q, q ∉ closedBall x r → ρ (x - q) = 0 := by
    intro q hq
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hq
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hρs h
  have e1 : ∀ q, ρ (x - q) • A q u (J q) = ρ (x - q) • A q u (Jt q) := by
    intro q
    by_cases hq : q ∈ closedBall x r
    · rw [hJJ q hq]
    · simp [hoff q hq]
  simp_rw [e1]
  have hρb : ∃ C, ∀ q, ‖ρ q‖ ≤ C := (hρ.continuous.bounded_above_of_compact_support hρc)
  obtain ⟨C, hC⟩ := hρb
  have hmeasρ : AEStronglyMeasurable (fun q => ρ (x - q)) volume :=
    (hρ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hI1 : Integrable (fun q => ρ (x - q) • Jt q) :=
    hJt.bdd_smul C hmeasρ (Eventually.of_forall fun q => hC _)
  -- `A q u (Jt q)` is integrable on the compact set where `ρ (x - ·) ≠ 0`
  have hAb : ∃ M, ∀ q ∈ closedBall x r, ‖A q‖ ≤ M :=
    (isCompact_closedBall x r).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨M, hM⟩ := hAb
  have hI2 : Integrable (fun q => ρ (x - q) • A q u (Jt q)) := by
    refine Integrable.mono' (hI1.norm.const_mul (M * ‖u‖)) ?_ ?_
    · exact hmeasρ.smul ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA.clm_apply continuous_const).aestronglyMeasurable.prodMk hJt.aestronglyMeasurable))
    · refine Eventually.of_forall fun q => ?_
      by_cases hq : q ∈ closedBall x r
      · rw [norm_smul, norm_smul]
        have h1 : ‖A q u (Jt q)‖ ≤ M * ‖u‖ * ‖Jt q‖ := by
          refine ((A q u).le_opNorm _).trans ?_
          gcongr
          exact ((A q).le_opNorm u).trans (by gcongr; exact hM q hq)
        calc ‖ρ (x - q)‖ * ‖A q u (Jt q)‖ ≤ ‖ρ (x - q)‖ * (M * ‖u‖ * ‖Jt q‖) := by gcongr
          _ = _ := by ring
      · simp [hoff q hq]
  rw [← ContinuousLinearMap.integral_comp_comm _ hI1, ← integral_sub hI2
    ((A x u).integrable_comp hI1)]
  have hI3 : Integrable (fun q => ρ (x - q) * ‖Jt q‖) :=
    hJt.norm.bdd_mul hmeasρ (Eventually.of_forall fun q => hC _)
  calc ‖∫ q, (ρ (x - q) • A q u (Jt q) - A x u (ρ (x - q) • Jt q))‖
      ≤ ∫ q, η * ‖u‖ * (ρ (x - q) * ‖Jt q‖) := by
        refine norm_integral_le_of_norm_le (hI3.const_mul _) (Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ closedBall x r
        · rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (hρ0 _)]
          have : ‖A q u (Jt q) - A x u (Jt q)‖ ≤ η * ‖u‖ * ‖Jt q‖ := by
            rw [← sub_apply, ← sub_apply]
            refine ((A q - A x) u).le_opNorm _ |>.trans ?_
            gcongr
            exact ((A q - A x).le_opNorm u).trans (by gcongr; exact hη q hq)
          calc ρ (x - q) * ‖A q u (Jt q) - A x u (Jt q)‖ ≤ ρ (x - q) * (η * ‖u‖ * ‖Jt q‖) := by
                gcongr; exact hρ0 _
            _ = _ := by ring
        · simp [hoff q hq]
    _ = η * ‖u‖ * ∫ q, ρ (x - q) • ‖Jt q‖ := by
        rw [integral_const_mul]; simp [smul_eq_mul]


/-- **Integrated Grönwall.** If `h z t ≤ ∫₀ᵗ (K h z s + g z s) ds` for `z ∈ C`, `t ∈ [0,1]`
and `∫_C g(·, s) ≤ B`, then `∫_C h(·, 1) ≤ gronwallBound 0 K B 1`. -/
theorem setIntegral_le_gronwall {h g : E → ℝ → ℝ} (hh : Continuous h.uncurry)
    (hg : Continuous g.uncurry) {C : Set E} (hC : IsCompact C) {K B : ℝ} (hK : 0 ≤ K)
    (h0 : ∀ z s, 0 ≤ h z s) (hg0 : ∀ z s, 0 ≤ g z s)
    (hpt : ∀ z ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, h z t ≤ ∫ s in (0 : ℝ)..t, (K * h z s + g z s))
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∫ z in C, g z s ≤ B) :
    ∫ z in C, h z 1 ≤ gronwallBound 0 K B 1 := by
  set f : ℝ → ℝ := fun t => ∫ z in C, h z t with hf_def
  have hswap : Continuous fun p : ℝ × E => h p.2 p.1 :=
    hh.comp (continuous_snd.prodMk continuous_fst)
  have hfc : Continuous f := continuous_parametric_integral_of_continuous hswap hC
  have hgswap : Continuous fun p : ℝ × E => g p.2 p.1 :=
    hg.comp (continuous_snd.prodMk continuous_fst)
  have hGc : Continuous fun s => ∫ z in C, g z s :=
    continuous_parametric_integral_of_continuous hgswap hC
  have hB0 : 0 ≤ B := (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall
    fun z => hg0 z 0)).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hf0 : ∀ t, 0 ≤ f t := fun t => setIntegral_nonneg_of_ae_restrict
    (Eventually.of_forall fun z => h0 z t)
  have : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.2 hC.measure_lt_top.ne
  -- `f t ≤ ∫₀ᵗ (K f + B)`
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ ∫ s in (0 : ℝ)..t, (K * f s + B) := by
    intro t ht
    have hint : Integrable (fun p : ℝ × E => K * h p.2 p.1 + g p.2 p.1)
        ((volume.restrict (uIoc 0 t)).prod (volume.restrict C)) := by
      rw [Measure.prod_restrict]
      refine IntegrableOn.mono_set ?_ (prod_mono uIoc_subset_uIcc subset_rfl)
      exact ((continuous_const.mul hswap).add hgswap).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod hC)
    have hzint : ∀ z, IntervalIntegrable (fun s => K * h z s + g z s) volume 0 t := fun z =>
      ((continuous_const.mul (hh.comp (continuous_const.prodMk continuous_id))).add
        (hg.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    calc f t ≤ ∫ z in C, ∫ s in (0 : ℝ)..t, (K * h z s + g z s) := by
          refine setIntegral_mono_on ?_ ?_ hC.measurableSet fun z hz => hpt z hz t ht
          · exact (hh.comp (continuous_id.prodMk continuous_const)).continuousOn
              |>.integrableOn_compact hC
          · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (((continuous_const.mul hh).add hg)) 0 t).continuousOn.integrableOn_compact hC
      _ = ∫ s in (0 : ℝ)..t, ∫ z in C, (K * h z s + g z s) :=
          (intervalIntegral_integral_swap hint).symm
      _ = ∫ s in (0 : ℝ)..t, (K * f s + ∫ z in C, g z s) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          simp only [hf_def]
          rw [integral_add, integral_const_mul]
          · exact ((hh.comp (continuous_id.prodMk continuous_const)).continuousOn
              |>.integrableOn_compact hC).const_mul K
          · exact (hg.comp (continuous_id.prodMk continuous_const)).continuousOn
              |>.integrableOn_compact hC
      _ ≤ ∫ s in (0 : ℝ)..t, (K * f s + B) := by
          refine intervalIntegral.integral_mono_on ht.1
            (((continuous_const.mul hfc).add hGc).intervalIntegrable _ _)
            (((continuous_const.mul hfc).add continuous_const).intervalIntegrable _ _)
            fun s hs => ?_
          have := hB s ⟨hs.1, hs.2.trans ht.2⟩
          linarith
  -- Grönwall for `Φ t = ∫₀ᵗ (K f + B)`
  set Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (K * f s + B)
  have hΦd : ∀ t, HasDerivAt Φ (K * f t + B) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (((continuous_const.mul hfc).add continuous_const).intervalIntegrable _ _)
      (((continuous_const.mul hfc).add continuous_const).stronglyMeasurableAtFilter _ _)
      ((continuous_const.mul hfc).add continuous_const).continuousAt
  have hΦ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Φ t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s _ => by
      have := hf0 s; positivity
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := Φ) (f' := fun t => K * f t + B)
    (δ := 0) (K := K) (ε := B) (a := 0) (b := 1)
    (fun t _ => (hΦd t).continuousAt.continuousWithinAt)
    (fun t _ => (hΦd t).hasDerivWithinAt)
    (by simp [Φ])
    (by
      intro t ht
      have hft := hstep t (Ico_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (by have := hf0 t; positivity),
        Real.norm_of_nonneg (hΦ0 t (Ico_subset_Icc_self ht))]
      have : K * f t ≤ K * Φ t := mul_le_mul_of_nonneg_left hft hK
      linarith)
  have h1 := hG 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_of_nonneg (hΦ0 1 ⟨zero_le_one, le_rfl⟩), sub_zero] at h1
  exact (hstep 1 ⟨zero_le_one, le_rfl⟩).trans h1


/-- **Translation step at a fixed mollification scale.** -/
theorem mollify_translate_le {J Jt : E → F} {A : E → E →L[ℝ] F →L[ℝ] F} {U : Set E}
    (hW : WeakSys J A U) (hA : Continuous A) {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρ0 : ∀ q, 0 ≤ ρ q) (hρ1 : ∫ q, ρ q = 1)
    {r : ℝ} (hρs : tsupport ρ ⊆ closedBall 0 r) (hJt : Integrable Jt)
    {y e : E} {δ M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hreg : ∀ z ∈ closedBall (0 : E) δ, ∀ s ∈ Icc (0 : ℝ) 1,
      closedBall (y + z + s • e) r ⊆ U ∧ ‖A (y + z + s • e)‖ ≤ M ∧
      ∀ q ∈ closedBall (y + z + s • e) r, Jt q = J q ∧ ‖A q - A (y + z + s • e)‖ ≤ η)
    (h0 : ∀ z ∈ closedBall (0 : E) δ,
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt) (y + z) = 0) :
    ∫ z in closedBall (0 : E) δ, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt) (y + z + e)‖ ≤
      gronwallBound 0 (M * ‖e‖) (η * ‖e‖ * ∫ q, ‖Jt q‖) 1 := by
  set Je := (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt) with hJe
  set gJ := (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun q => ‖Jt q‖) with hgJ
  have hρ1' : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hJeC : ContDiff ℝ 1 Je :=
    hρc.contDiff_convolution_left _ hρ1' hJt.locallyIntegrable
  have hgJc : Continuous gJ :=
    hρc.continuous_convolution_left _ hρ.continuous hJt.norm.locallyIntegrable
  set p : E → ℝ → E := fun z s => y + z + s • e with hp
  have hpc : Continuous fun q : E × ℝ => p q.1 q.2 :=
    (continuous_const.add continuous_fst).add (continuous_snd.smul continuous_const)
  have hpd : ∀ z s, HasDerivAt (fun s => p z s) e s := by
    intro z s
    have := ((hasDerivAt_id s).smul_const e).const_add (y + z)
    rw [one_smul] at this
    exact this
  set h : E → ℝ → ℝ := fun z s => ‖Je (p z s)‖
  set g : E → ℝ → ℝ := fun z s => η * ‖e‖ * gJ (p z s)
  have hgJ0 : ∀ q, 0 ≤ gJ q := fun q => by
    simp only [hgJ, convolution_lsmul_swap, smul_eq_mul]
    exact integral_nonneg fun t => mul_nonneg (hρ0 _) (norm_nonneg _)
  have hDc : Continuous fun q : E × ℝ => fderiv ℝ Je (p q.1 q.2) e :=
    ((hJeC.continuous_fderiv one_ne_zero).comp hpc).clm_apply continuous_const
  have key := setIntegral_le_gronwall (h := h) (g := g) (C := closedBall (0 : E) δ)
    (K := M * ‖e‖) (B := η * ‖e‖ * ∫ q, ‖Jt q‖)
    ((hJeC.continuous.comp hpc).norm) (continuous_const.mul (hgJc.comp hpc))
    (isCompact_closedBall _ _) (by positivity) (fun z s => norm_nonneg _)
    (fun z s => by have := hgJ0 (p z s); positivity) ?_ ?_
  · simpa [h, p] using key
  · -- pointwise: FTC along the segment and the commutator bound
    intro z hz t ht
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => Je (p z s))
        (fderiv ℝ Je (p z s) e) s := fun s _ =>
      ((hJeC.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s (hpd z s)
    have hcont : Continuous fun s => fderiv ℝ Je (p z s) e :=
      by have := hDc.comp (Continuous.prodMk_right (X := E) (Y := ℝ) z); exact this
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _)
    have hz0 : Je (p z 0) = 0 := by simpa [p] using h0 z hz
    rw [hz0, sub_zero] at hftc
    calc h z t = ‖∫ s in (0 : ℝ)..t, fderiv ℝ Je (p z s) e‖ := by rw [hftc]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖fderiv ℝ Je (p z s) e‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (M * ‖e‖ * h z s + g z s) := by
          refine intervalIntegral.integral_mono_on ht.1 (hcont.norm.intervalIntegrable _ _)
            (((continuous_const.mul ((hJeC.continuous.comp hpc).norm.comp
              (continuous_const.prodMk continuous_id))).add (continuous_const.mul
              ((hgJc.comp hpc).comp (continuous_const.prodMk continuous_id)))).intervalIntegrable
              _ _) fun s hs => ?_
          obtain ⟨hU, hMs, hq⟩ := hreg z hz s ⟨hs.1, hs.2.trans ht.2⟩
          have hcomm := norm_commutator_le hW hA hρ hρc hρ0 hρs hJt hU
            (fun q hq' => (hq q hq').1) (fun q hq' => (hq q hq').2) e
          have hAe : ‖A (p z s) e (Je (p z s))‖ ≤ M * ‖e‖ * h z s := by
            refine ((A (p z s) e).le_opNorm _).trans ?_
            gcongr
            exact ((A (p z s)).le_opNorm e).trans (by gcongr)
          calc ‖fderiv ℝ Je (p z s) e‖
              ≤ ‖A (p z s) e (Je (p z s))‖ +
                ‖fderiv ℝ Je (p z s) e - A (p z s) e (Je (p z s))‖ := by
                have := norm_add_le (A (p z s) e (Je (p z s)))
                  (fderiv ℝ Je (p z s) e - A (p z s) e (Je (p z s)))
                simpa using this
            _ ≤ M * ‖e‖ * h z s + g z s := by
                gcongr
  · -- the forcing term integrates to at most `η ‖e‖ ∫ ‖Jt‖`
    intro s hs
    have hgI : Integrable gJ :=
      (integrable_of_integral_eq_one hρ1).integrable_convolution _ hJt.norm
    have hgI' : Integrable fun z => gJ (z + (y + s • e)) := hgI.comp_add_right _
    calc ∫ z in closedBall (0 : E) δ, g z s
        = η * ‖e‖ * ∫ z in closedBall (0 : E) δ, gJ (z + (y + s • e)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
          simp only [g, p]; congr 2; abel
      _ ≤ η * ‖e‖ * ∫ z, gJ (z + (y + s • e)) := by
          exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hgI' (Eventually.of_forall fun z => hgJ0 _)) (by positivity)
      _ = η * ‖e‖ * ∫ q, ‖Jt q‖ := by
          rw [integral_add_right_eq_self (fun z => gJ z), hgJ,
            integral_convolution _ (integrable_of_integral_eq_one hρ1) hJt.norm, hρ1]
          simp


/-- The bump of outer radius `δ / (n + 2)`. -/
def bump (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨δ / (n + 2) / 2, δ / (n + 2), by positivity, half_lt_self (by positivity)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bump_rOut_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (bump (E := E) δ hδ n).rOut) atTop (𝓝 0) := by
  simp only [bump]
  have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.div_atTop this

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bump_rOut_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : (bump (E := E) δ hδ n).rOut ≤ δ := by
  simp only [bump]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- **Local step.** On a compact ball `closedBall c R ⊆ U` where `J` is integrable, a weak
solution vanishing on `ball y (2δ)` vanishes on the translated ball `closedBall (y + e) δ`,
provided every translate `closedBall (y + z + s e) δ` stays in `closedBall c R`. -/
theorem local_step {J : E → F} {A : E → E →L[ℝ] F →L[ℝ] F} {U : Set E}
    (hW : WeakSys J A U) (hA : Continuous A) {c : E} {R : ℝ} (hcR : closedBall c R ⊆ U)
    (hJK : IntegrableOn J (closedBall c R)) {y e : E} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ z ∈ closedBall (0 : E) δ, ∀ s ∈ Icc (0 : ℝ) 1,
      closedBall (y + z + s • e) δ ⊆ closedBall c R)
    (hy : ∀ᵐ q ∂volume.restrict (ball y (2 * δ)), J q = 0) :
    ∀ᵐ z ∂volume.restrict (closedBall (0 : E) δ), J (y + z + e) = 0 := by
  set K := closedBall c R
  set Jt : E → F := K.indicator J with hJt_def
  have hJt : Integrable Jt := hJK.integrable_indicator measurableSet_closedBall
  obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ K, ‖A q‖ ≤ M :=
    (isCompact_closedBall c R).exists_bound_of_continuousOn hA.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hin 0 (mem_closedBall_self hδ.le) 0
    ⟨le_rfl, zero_le_one⟩ (mem_closedBall_self hδ.le)))
  have huc : UniformContinuousOn A K :=
    (isCompact_closedBall c R).uniformContinuousOn_of_continuous hA.continuousOn
  set N := ∫ q, ‖Jt q‖
  set Je : ℕ → E → F := fun n =>
    ((bump δ hδ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Jt)
  -- the bound at every scale small enough for `η`
  have hbound : ∀ η > 0, ∀ᶠ n in atTop,
      ∫ z in closedBall (0 : E) δ, ‖Je n (y + z + e)‖ ≤
        gronwallBound 0 (M * ‖e‖) (η * ‖e‖ * N) 1 := by
    intro η hη
    obtain ⟨ε₀, hε₀, hε⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
    filter_upwards [(bump_rOut_tendsto (E := E) δ hδ).eventually (gt_mem_nhds hε₀)] with n hn
    set φ := bump (E := E) δ hδ n
    have hr : φ.rOut ≤ δ := bump_rOut_le δ hδ n
    refine mollify_translate_le hW hA φ.contDiff_normed φ.hasCompactSupport_normed
      φ.nonneg_normed φ.integral_normed (r := φ.rOut) (by rw [φ.tsupport_normed_eq]) hJt
      hM0 hη.le ?_ ?_
    · intro z hz s hs
      have hsub : closedBall (y + z + s • e) φ.rOut ⊆ K :=
        (closedBall_subset_closedBall hr).trans (hin z hz s hs)
      have hpK : y + z + s • e ∈ K := hsub (mem_closedBall_self φ.rOut_pos.le)
      refine ⟨hsub.trans hcR, hM _ hpK, fun q hq => ⟨indicator_of_mem (hsub hq) J, ?_⟩⟩
      have := hε q (hsub hq) _ hpK (lt_of_le_of_lt hq hn)
      rw [dist_eq_norm] at this
      exact this.le
    · intro z hz
      simp only [convolution_lsmul_swap]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_iff' measurableSet_ball |>.1 hy] with q hq
      by_cases hqb : q ∈ ball y (2 * δ)
      · simp [Jt, hq hqb]
      · have : (φ.normed volume) (y + z - q) = 0 := by
          apply Function.notMem_support.1
          rw [φ.support_normed_eq]
          intro h
          apply hqb
          rw [mem_ball, dist_eq_norm, sub_zero] at h
          rw [mem_ball, dist_eq_norm]
          rw [mem_closedBall, dist_zero_right] at hz
          calc ‖q - y‖ = ‖z - (y + z - q)‖ := by congr 1; abel
            _ ≤ ‖z‖ + ‖y + z - q‖ := norm_sub_le _ _
            _ < δ + δ := by linarith [hr]
            _ = 2 * δ := by ring
        simp [this]
  -- a.e. convergence of the mollifications, along the translate
  have hJec : ∀ n, Continuous (Je n) := fun n =>
    ((bump (E := E) δ hδ n).hasCompactSupport_normed.contDiff_convolution_left
      (n := 0) _ (bump (E := E) δ hδ n).contDiff_normed hJt.locallyIntegrable).continuous
  have hae : ∀ᵐ q, Tendsto (fun n => Je n q) atTop (𝓝 (Jt q)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      (bump_rOut_tendsto δ hδ) (Eventually.of_forall fun n => by simp only [bump]; linarith)
      hJt.locallyIntegrable
  have hae' : ∀ᵐ z ∂volume.restrict (closedBall (0 : E) δ),
      Tendsto (fun n => ‖Je n (y + z + e)‖ₑ) atTop (𝓝 ‖J (y + z + e)‖ₑ) := by
    have h1 := (measurePreserving_add_right (volume : Measure E) (y + e)).quasiMeasurePreserving.ae
      hae
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_closedBall] with z hz hzC
    have hK : y + z + e ∈ K := by
      have := hin z hzC 1 ⟨zero_le_one, le_rfl⟩ (mem_closedBall_self hδ.le)
      simpa using this
    have heq : z + (y + e) = y + z + e := by abel
    rw [heq, show Jt (y + z + e) = J (y + z + e) from indicator_of_mem hK J] at hz
    exact (continuous_eNorm.tendsto _).comp hz
  have hmeas : ∀ n, AEMeasurable (fun z => ‖Je n (y + z + e)‖ₑ)
      (volume.restrict (closedBall (0 : E) δ)) := fun n =>
    ((hJec n).comp (continuous_const.add continuous_id |>.add continuous_const)).eNorm.aemeasurable
  have hint : ∀ n, ∫⁻ z in closedBall (0 : E) δ, ‖Je n (y + z + e)‖ₑ =
      ENNReal.ofReal (∫ z in closedBall (0 : E) δ, ‖Je n (y + z + e)‖) := fun n =>
    (ofReal_integral_norm_eq_lintegral_eNorm
      (((hJec n).comp (continuous_const.add continuous_id |>.add continuous_const)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _))).symm
  have hfat : ∫⁻ z in closedBall (0 : E) δ, ‖J (y + z + e)‖ₑ ≤
      liminf (fun n => ∫⁻ z in closedBall (0 : E) δ, ‖Je n (y + z + e)‖ₑ) atTop :=
    calc ∫⁻ z in closedBall (0 : E) δ, ‖J (y + z + e)‖ₑ
        = ∫⁻ z in closedBall (0 : E) δ, liminf (fun n => ‖Je n (y + z + e)‖ₑ) atTop :=
          lintegral_congr_ae (hae'.mono fun z hz => hz.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' hmeas
  have hη' : ∀ η > 0, ∫⁻ z in closedBall (0 : E) δ, ‖J (y + z + e)‖ₑ ≤
      ENNReal.ofReal (gronwallBound 0 (M * ‖e‖) (η * ‖e‖ * N) 1) := by
    intro η hη
    refine hfat.trans (liminf_le_of_frequently_le' ((hbound η hη).mono fun n hn => ?_).frequently)
    rw [hint]
    exact ENNReal.ofReal_le_ofReal hn
  have htend : Tendsto (fun η => ENNReal.ofReal (gronwallBound 0 (M * ‖e‖) (η * ‖e‖ * N) 1))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) := by
    have hc : Continuous fun η => gronwallBound 0 (M * ‖e‖) (η * ‖e‖ * N) 1 :=
      (gronwallBound_continuous_ε 0 (M * ‖e‖) 1).comp
        ((continuous_id.mul continuous_const).mul continuous_const)
    have := (ENNReal.continuous_ofReal.comp hc).tendsto 0
    simp only [Function.comp_def, zero_mul, gronwallBound_ε0_δ0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hzero : ∫⁻ z in closedBall (0 : E) δ, ‖J (y + z + e)‖ₑ = 0 := by
    refine le_antisymm ?_ zero_le
    have := ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun η hη => hη' η hη)
    simpa using this
  have hJm : AEMeasurable (fun z => ‖J (y + z + e)‖ₑ) (volume.restrict (closedBall (0 : E) δ)) :=
    aemeasurable_of_tendsto_metrizable_ae' hmeas hae'
  filter_upwards [(lintegral_eq_zero_iff' hJm).1 hzero] with z hz
  simpa using hz


omit [CompleteSpace F] in
/-- Restricting the coefficient to a smaller set where it is unchanged. -/
theorem WeakSys.congr {J : E → F} {A A' : E → E →L[ℝ] F →L[ℝ] F} {U S : Set E}
    (hW : WeakSys J A U) (hSU : S ⊆ U) (hAA : ∀ q ∈ S, A' q = A q) : WeakSys J A' S := by
  intro ψ hψ hψc hψs u
  rw [hW ψ hψ hψc (hψs.trans hSU) u]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ tsupport ψ
  · simp only [hAA q (hψs hq)]
  · simp [image_eq_zero_of_notMem_tsupport hq]

/-- The radial retraction of `E` onto `closedBall c R`. -/
def retract (c : E) (R : ℝ) (q : E) : E := c + (R / max R ‖q - c‖) • (q - c)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_retract (c : E) {R : ℝ} (hR : 0 < R) : Continuous (retract c R) := by
  unfold retract
  refine continuous_const.add (Continuous.smul ?_ (continuous_id.sub continuous_const))
  exact continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
    fun q => (lt_max_of_lt_left hR).ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem retract_mem (c : E) {R : ℝ} (hR : 0 < R) (q : E) : retract c R q ∈ closedBall c R := by
  rw [mem_closedBall, dist_eq_norm, retract, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le (hR.le.trans (le_max_left _ _)))]
  have hm : 0 < max R ‖q - c‖ := lt_max_of_lt_left hR
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem retract_eq (c : E) {R : ℝ} (hR : 0 < R) {q : E} (hq : q ∈ closedBall c R) :
    retract c R q = q := by
  rw [mem_closedBall, dist_eq_norm] at hq
  simp [retract, max_eq_left hq, div_self hR.ne']

/-- Translating an a.e. statement on a ball. -/
theorem ae_ball_of_shift {P : E → Prop} {x : E} {δ : ℝ}
    (h : ∀ᵐ z ∂volume.restrict (closedBall (0 : E) δ), P (x + z)) :
    ∀ᵐ q ∂volume.restrict (ball x δ), P q := by
  rw [ae_restrict_iff' measurableSet_closedBall] at h
  rw [ae_restrict_iff' measurableSet_ball]
  have h1 := (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving.ae h
  filter_upwards [h1] with q hq hqb
  have hmem : q + -x ∈ closedBall (0 : E) δ := by
    rw [mem_ball, dist_eq_norm] at hqb
    rw [mem_closedBall, dist_zero_right, ← sub_eq_add_neg]
    exact hqb.le
  simpa using hq hmem

/-- **Unique continuation for weak solutions of a first-order system.** If `U` is open and
preconnected, `J` is locally integrable on `U`, `A` is continuous on `U`, `∂ᵤ J = A u J` holds
weakly on `U` and `J = 0` a.e. on a nonempty open `W ⊆ U`, then `J = 0` a.e. on `U`. -/
theorem WeakSys.uniqueContinuation {J : E → F} {A : E → E →L[ℝ] F →L[ℝ] F} {U W : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hJ : LocallyIntegrableOn J U)
    (hA : ContinuousOn A U) (hW : WeakSys J A U) (hWo : IsOpen W) (hWU : W ⊆ U)
    (hWne : W.Nonempty) (hJ0 : ∀ᵐ q ∂volume.restrict W, J q = 0) :
    ∀ᵐ q ∂volume.restrict U, J q = 0 := by
  set V : Set E := {x | ∃ δ > 0, ∀ᵐ q ∂volume.restrict (ball x δ), J q = 0}
  have hVo : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro x ⟨δ, hδ, hx⟩
    refine ⟨δ, hδ, fun x' hx' => ⟨δ - dist x' x, sub_pos.2 hx', ?_⟩⟩
    refine ae_restrict_of_ae_restrict_of_subset (fun q hq => ?_) hx
    rw [mem_ball] at hq ⊢
    linarith [dist_triangle q x' x]
  have hcl : ∀ x ∈ U, x ∈ closure V → x ∈ V := by
    intro x hx hxV
    obtain ⟨R₁, hR₁, hR₁U⟩ := Metric.isOpen_iff.1 hU x hx
    set R := R₁ / 2
    have hR : 0 < R := by positivity
    have hRU : closedBall x R ⊆ U :=
      (closedBall_subset_ball (half_lt_self hR₁)).trans hR₁U
    set r := R / 4
    have hr : 0 < r := by positivity
    obtain ⟨y, hyb, ⟨δ₀, hδ₀, hy⟩⟩ := (mem_closure_iff_nhds.1 hxV) _ (ball_mem_nhds x hr)
    set δ := min (δ₀ / 2) r
    have hδ : 0 < δ := lt_min (by positivity) hr
    have hy2 : ∀ᵐ q ∂volume.restrict (ball y (2 * δ)), J q = 0 :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by
        have := min_le_left (δ₀ / 2) r; linarith)) hy
    set A' : E → E →L[ℝ] F →L[ℝ] F := fun q => A (retract x R q)
    have hA' : Continuous A' :=
      hA.comp_continuous (continuous_retract x hR) fun q => hRU (retract_mem x hR q)
    have hW' : WeakSys J A' (closedBall x R) :=
      hW.congr hRU fun q hq => by simp only [A', retract_eq x hR hq]
    have hstep := local_step hW' hA' subset_rfl
      (hJ.integrableOn_compact_subset hRU (isCompact_closedBall x R)) (e := x - y) hδ
      (by
        intro z hz s hs q hq
        rw [mem_closedBall, dist_eq_norm] at hq hz ⊢
        rw [sub_zero] at hz
        rw [mem_ball, dist_eq_norm] at hyb
        have hseg : ‖y + s • (x - y) - x‖ ≤ r := by
          have : y + s • (x - y) - x = (1 - s) • (y - x) := by
            simp only [sub_smul, one_smul, smul_sub]; abel
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
          calc (1 - s) * ‖y - x‖ ≤ 1 * ‖y - x‖ := by
                gcongr; linarith [hs.1]
            _ ≤ r := by linarith
        have hδr : δ ≤ r := min_le_right _ _
        calc ‖q - x‖ = ‖(q - (y + z + s • (x - y))) + z + (y + s • (x - y) - x)‖ := by
              congr 1; abel
          _ ≤ ‖q - (y + z + s • (x - y))‖ + ‖z‖ + ‖y + s • (x - y) - x‖ := norm_add₃_le
          _ ≤ R := by
              have hr4 : r = R / 4 := rfl
              linarith)
      hy2
    refine ⟨δ, hδ, ae_ball_of_shift ?_⟩
    filter_upwards [hstep] with z hz
    have : y + z + (x - y) = x + z := by abel
    rwa [this] at hz
  obtain ⟨p, hp⟩ := hWne
  have hpV : p ∈ V := by
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hWo p hp
    exact ⟨δ, hδ, ae_restrict_of_ae_restrict_of_subset hδW hJ0⟩
  have hsub : U ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure V
    · exact Or.inl (hcl x hx h)
    · exact Or.inr h
  have hUV : U ⊆ V := hUc.subset_left_of_subset_union hVo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure))
    hsub ⟨p, hWU hp, hpV⟩
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨δ, hδ, hδJ⟩ := hUV (not_imp.1 hx).1
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hδJ
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x hδ), measure_mono_null ?_ hδJ⟩
  intro q hq
  exact fun h => (not_imp.1 hq.1).2 (h hq.2)


section TestUpgrade

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- `G` is a weak gradient of `w` on `U`, tested against smooth compactly supported functions. -/
def HasWeakGradOn (w : E → V) (G : E → E →L[ℝ] V) (U : Set E) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ u : E,
    ∫ x, fderiv ℝ ψ x u • w x = -∫ x, ψ x • G x u

omit [CompleteSpace V] in
/-- A continuous compactly supported multiplier inside `U` keeps a locally integrable function
integrable. -/
theorem integrable_smul_of_tsupport {f : E → ℝ} {g : E → V} {U : Set E} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) (hg : LocallyIntegrableOn g U) :
    Integrable fun x => f x • g x := by
  have hK : IntegrableOn g (tsupport f) := hg.integrableOn_compact_subset hfs hfc
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have : IntegrableOn (fun x => f x • g x) (tsupport f) :=
    Integrable.bdd_smul hK C hf.aestronglyMeasurable.restrict (Eventually.of_forall fun x => hC x)
  refine this.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem norm_mollify_le {ρ : E → ℝ} (hρ0 : ∀ q, 0 ≤ ρ q) (hρ1 : ∫ q, ρ q = 1)
    {g : E → ℝ} {C : ℝ} (hg : ∀ q, |g q| ≤ C) (x : E) :
    |(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x| ≤ C := by
  rw [convolution_lsmul, ← Real.norm_eq_abs]
  have hρI : Integrable ρ := integrable_of_integral_eq_one hρ1
  calc ‖∫ t, ρ t • g (x - t)‖ ≤ ∫ t, ρ t * C := by
        refine norm_integral_le_of_norm_le (hρI.mul_const C) (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hρ0 t), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg _) (hρ0 t)
    _ = C := by rw [integral_mul_const, hρ1, one_mul]

omit [CompleteSpace V] in
/-- **Upgrading the test class.** A weak gradient tested against smooth functions is also one
against `C¹` compactly supported functions. -/
theorem HasWeakGradOn.contDiff_one {w : E → V} {G : E → E →L[ℝ] V} {U : Set E} (hU : IsOpen U)
    (hwG : HasWeakGradOn w G U) (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U)
    (u : E) : ∫ x, fderiv ℝ φ x u • w x = -∫ x, φ x • G x u := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := hφc.isCompact.exists_cthickening_subset_open hU hφs
  set K₁ := cthickening r₀ (tsupport φ)
  have hK₁ : IsCompact K₁ := hφc.isCompact.cthickening
  have hwK : IntegrableOn w K₁ := hw.integrableOn_compact_subset hr₀U hK₁
  have hGK : IntegrableOn (fun x => G x u) K₁ :=
    ((ContinuousLinearMap.apply ℝ V u).integrable_comp
      (hG.integrableOn_compact_subset hr₀U hK₁))
  set ρ : ℕ → E → ℝ := fun n => (bump r₀ hr₀ n).normed volume
  set φn : ℕ → E → ℝ := fun n => ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hφd : Continuous fun x => fderiv ℝ φ x u :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the mollified tests
  have hsm : ∀ n, ContDiff ℝ ∞ (φn n) := fun n =>
    (bump (E := E) r₀ hr₀ n).hasCompactSupport_normed.contDiff_convolution_left _
      (bump (E := E) r₀ hr₀ n).contDiff_normed hφ.continuous.locallyIntegrable
  have hsupp : ∀ n, support (φn n) ⊆ K₁ := by
    intro n x hx
    by_contra hxK
    apply hx
    simp only [φn, convolution_lsmul]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ ball (0 : E) (bump (E := E) r₀ hr₀ n).rOut
    · have : φ (x - t) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        apply hxK
        refine mem_cthickening_of_dist_le x (x - t) r₀ _ h ?_
        rw [mem_ball, dist_zero_right] at ht
        rw [dist_eq_norm, sub_sub_cancel]
        exact ht.le.trans (bump_rOut_le r₀ hr₀ n)
      simp [this]
    · have : ρ n t = 0 := by
        apply Function.notMem_support.1
        rw [(bump (E := E) r₀ hr₀ n).support_normed_eq]
        exact ht
      simp [this]
  have hts : ∀ n, tsupport (φn n) ⊆ K₁ := fun n =>
    closure_minimal (hsupp n) isClosed_cthickening
  have hcs : ∀ n, HasCompactSupport (φn n) := fun n =>
    HasCompactSupport.of_support_subset_isCompact hK₁ (hsupp n)
  -- derivative of the mollified test
  have hder : ∀ n x, fderiv ℝ (φn n) x u =
      (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => fderiv ℝ φ y u) x := by
    intro n x
    have hD := hφc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) (bump (E := E) r₀ hr₀ n).integrable_normed.locallyIntegrable hφ x
    rw [hD.fderiv, convolution_def, ContinuousLinearMap.integral_apply]
    · simp [convolution_def, ρ]
    · exact (hφc.fderiv ℝ).convolutionExists_right _
        (bump (E := E) r₀ hr₀ n).integrable_normed.locallyIntegrable
        (hφ.continuous_fderiv one_ne_zero) x
  -- the identity at every scale, as set integrals over `K₁`
  have hoff : ∀ {f : E → ℝ} {g : E → V}, support f ⊆ K₁ →
      ∫ x, f x • g x = ∫ x in K₁, f x • g x := fun {f g} hf =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [Function.notMem_support.1 fun h => hx (hf h)]).symm
  have hid : ∀ n, ∫ x in K₁, fderiv ℝ (φn n) x u • w x = -∫ x in K₁, φn n x • G x u := by
    intro n
    have hsd : support (fun x => fderiv ℝ (φn n) x u) ⊆ K₁ := fun x hx => by
      by_contra hxK
      exact hx (by simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hxK (hts n h)])
    rw [← hoff hsd, ← hoff (hsupp n)]
    exact hwG _ (hsm n) (hcs n) ((hts n).trans hr₀U) u
  -- pass to the limit on `K₁`
  obtain ⟨C₀, hC₀⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨C₁, hC₁⟩ := hφd.bounded_above_of_compact_support (hφc.fderiv_apply (𝕜 := ℝ) u)
  have hρ := fun n => (bump (E := E) r₀ hr₀ n)
  have hlimL : Tendsto (fun n => ∫ x in K₁, fderiv ℝ (φn n) x u • w x) atTop
      (𝓝 (∫ x in K₁, fderiv ℝ φ x u • w x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C₁ * ‖w x‖)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      (hwK.norm.const_mul C₁) ?_
    · exact (((hsm n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.smul hwK.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_smul, hder]
      exact mul_le_mul_of_nonneg_right (by
        simpa using norm_mollify_le (bump (E := E) r₀ hr₀ n).nonneg_normed
          (bump (E := E) r₀ hr₀ n).integral_normed (fun q => by simpa using hC₁ q) x)
        (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      simp_rw [hder]
      exact (ContDiffBump.convolution_tendsto_right_of_continuous (bump_rOut_tendsto r₀ hr₀)
        hφd x).smul_const _
  have hlimR : Tendsto (fun n => ∫ x in K₁, φn n x • G x u) atTop
      (𝓝 (∫ x in K₁, φ x • G x u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C₀ * ‖G x u‖)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      (hGK.norm.const_mul C₀) ?_
    · exact (hsm n).continuous.aestronglyMeasurable.smul hGK.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (by
        simpa using norm_mollify_le (bump (E := E) r₀ hr₀ n).nonneg_normed
          (bump (E := E) r₀ hr₀ n).integral_normed (fun q => by simpa using hC₀ q) x)
        (norm_nonneg _)
    · exact Eventually.of_forall fun x =>
        (ContDiffBump.convolution_tendsto_right_of_continuous (bump_rOut_tendsto r₀ hr₀)
          hφ.continuous x).smul_const _
  have hK := tendsto_nhds_unique (hlimL.congr hid) hlimR.neg
  have hsd : support (fun x => fderiv ℝ φ x u) ⊆ K₁ := fun x hx => by
    by_contra hxK
    exact hx (by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hxK (self_subset_cthickening _ h)])
  rw [hoff hsd, hoff (subset_tsupport φ |>.trans (self_subset_cthickening _)), hK]

end TestUpgrade


section WeakCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {U : Set E}

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace V] in
/-- A field `C¹` on an open `U` agrees, on an open neighbourhood `V ⊆ U` of any compact `K ⊆ U`,
with a field `C¹` on all of `E` (multiply by a smooth cutoff equal to `1` on `V`). -/
theorem exists_contDiff_eqOn (hU : IsOpen U) {f : E → V} (hf : ContDiffOn ℝ 1 f U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ∃ f' : E → V, ContDiff ℝ 1 f' ∧ ∀ x ∈ O, f' x = f x := by
  obtain ⟨O₁, hO₁o, hKO₁, hO₁U, -⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨O, hOo, hKO, hOO₁, -⟩ := exists_open_between_and_isCompact_closure hK hO₁o hKO₁
  obtain ⟨η, hη, -, hηs, hη1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hO₁o isClosed_closure hOO₁
  refine ⟨O, hOo, hKO, (subset_closure.trans hOO₁).trans (subset_closure.trans hO₁U),
    fun x => η x • f x, ?_, fun x hx => by simp [(hη1 x).1 (subset_closure hx)]⟩
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hη.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hxt : x ∉ tsupport η := by
      rw [tsupport, hηs]; exact fun h => hx (hO₁U h)
    have h0 : (fun x => η x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxt] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

omit [CompleteSpace V] in
/-- A continuous-on-`U` operator field applied to a locally integrable field. -/
theorem locallyIntegrableOn_clm_continuousOn {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hU : IsOpen U)
    {M : E → V →L[ℝ] W} (hM : ContinuousOn M U) {g : E → V} (hg : LocallyIntegrableOn g U) :
    LocallyIntegrableOn (fun x => M x (g x)) U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hg ⊢
  intro k hkU hk
  have hgk := hg k hkU hk
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hM.mono hkU)
  refine Integrable.mono' (hgk.norm.const_mul C) ?_ ?_
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((hM.mono hkU).aestronglyMeasurable hk.measurableSet).prodMk hgk.aestronglyMeasurable)
  · refine (ae_restrict_iff' hk.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    exact ((M x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

omit [CompleteSpace V] in
theorem HasWeakGradOn.congr {f : E → V} {g g' : E → E →L[ℝ] V} (h : HasWeakGradOn f g U)
    (hgg : ∀ x ∈ U, g x = g' x) : HasWeakGradOn f g' U := by
  intro ψ hψ hψc hψs u
  rw [h ψ hψ hψc hψs u]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · simp only [hgg x hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hψs h)]

omit [CompleteSpace V] in
/-- Weak gradients add. -/
theorem HasWeakGradOn.sum {ι : Type*} (s : Finset ι) {f : ι → E → V} {g : ι → E → E →L[ℝ] V}
    (h : ∀ i ∈ s, HasWeakGradOn (f i) (g i) U) (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) U)
    (hg : ∀ i ∈ s, LocallyIntegrableOn (g i) U) :
    HasWeakGradOn (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) U := by
  intro ψ hψ hψc hψs u
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp_rw [Finset.smul_sum, sum_apply, Finset.smul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_smul_of_tsupport hdψ
      (hψc.fderiv_apply (𝕜 := ℝ) u) ((tsupport_fderiv_apply_subset ℝ u).trans hψs) (hf i hi),
    integral_finsetSum _ fun i hi => integrable_smul_of_tsupport hψ1.continuous hψc hψs
      (fun x hx => by
        obtain ⟨t, ht, hi'⟩ := hg i hi x hx
        exact ⟨t, ht, (ContinuousLinearMap.apply ℝ V u).integrable_comp hi'⟩),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi ψ hψ hψc hψs u

omit [CompleteSpace V] in
/-- **Weak product rule** with a real coefficient that is `C¹` on `U`:
`∂(a f) = a ∂f + (∂a) f`. -/
theorem HasWeakGradOn.smul_contDiffOn (hU : IsOpen U) {f : E → V} {g : E → E →L[ℝ] V}
    (hfg : HasWeakGradOn f g U) (hf : LocallyIntegrableOn f U) (hg : LocallyIntegrableOn g U)
    {a : E → ℝ} (ha : ContDiffOn ℝ 1 a U) :
    HasWeakGradOn (fun x => a x • f x) (fun x => a x • g x + (fderiv ℝ a x).smulRight (f x)) U := by
  intro ψ hψ hψc hψs u
  obtain ⟨O, hOo, hKO, hOU, a', ha', hEq⟩ := exists_contDiff_eqOn hU ha hψc hψs
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hd : ∀ x ∈ O, fderiv ℝ a' x = fderiv ℝ a x := fun x hx =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hOo.mem_nhds hx) hEq)
  have hz : ∀ x, x ∉ O → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hKO h),
      fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hKO h)⟩
  have e1 : (fun x => fderiv ℝ ψ x u • a x • f x) =
      fun x => fderiv ℝ (fun y => ψ y * a' y) x u • f x - (ψ x * fderiv ℝ a' x u) • f x := by
    funext x
    rw [fderiv_fun_mul (hψ1.differentiable one_ne_zero x) (ha'.differentiable one_ne_zero x)]
    by_cases hx : x ∈ O
    · simp only [add_apply, smul_apply, smul_eq_mul, hEq x hx, smul_smul]
      rw [← sub_smul]; congr 1; ring
    · simp [(hz x hx).1, (hz x hx).2]
  have e2 : (fun x => ψ x • (a x • g x + (fderiv ℝ a x).smulRight (f x)) u) =
      fun x => (ψ x * a' x) • g x u + (ψ x * fderiv ℝ a' x u) • f x := by
    funext x
    by_cases hx : x ∈ O
    · simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hEq x hx,
        hd x hx, smul_add, smul_smul]
    · simp [(hz x hx).1]
  have hφ : ContDiff ℝ 1 fun y => ψ y * a' y := hψ1.mul ha'
  have hφc : HasCompactSupport fun y => ψ y * a' y := hψc.mul_right
  have hφs : tsupport (fun y => ψ y * a' y) ⊆ U := (tsupport_mul_subset_left).trans hψs
  have h := hfg.contDiff_one hU hf hg hφ hφc hφs u
  have hb : Continuous fun x => ψ x * fderiv ℝ a' x u :=
    hψ1.continuous.mul ((ha'.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have i1 : Integrable fun x => fderiv ℝ (fun y => ψ y * a' y) x u • f x :=
    integrable_smul_of_tsupport ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) u) ((tsupport_fderiv_apply_subset ℝ u).trans hφs) hf
  have i2 : Integrable fun x => (ψ x * fderiv ℝ a' x u) • f x :=
    integrable_smul_of_tsupport hb (hψc.mul_right) ((tsupport_mul_subset_left).trans hψs) hf
  have i3 : Integrable fun x => (ψ x * a' x) • g x u :=
    integrable_smul_of_tsupport hφ.continuous hφc hφs (fun x hx => by
      obtain ⟨t, ht, hi'⟩ := hg x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ V u).integrable_comp hi'⟩)
  rw [e1, e2, integral_sub i1 i2, integral_add i3 i2, h]
  abel

end WeakCalculus

section Killing

theorem locallyIntegrableOn_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {f : E → V} {U : Set E}
    (hf : LocallyIntegrableOn f U) : LocallyIntegrableOn (fun x => L (f x)) U := fun x hx => by
  obtain ⟨t, ht, hi⟩ := hf x hx
  exact ⟨t, ht, L.integrable_comp hi⟩

variable {w : E → E →L[ℝ] ℂ} {G : E → E →L[ℝ] E →L[ℝ] ℂ} {U : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∂_b ∂_a ψ = D²ψ (b, a)`. -/
theorem fderiv_fderiv_apply' {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x a b : E) :
    fderiv ℝ (fun y => fderiv ℝ ψ y a) x b = fderiv ℝ (fderiv ℝ ψ) x b a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hd (differentiableAt_const a)]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_fderiv_apply {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a : E) :
    ContDiff ℝ ∞ fun y => fderiv ℝ ψ y a :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- **Weak second derivatives**: `∫ ∂ₐψ G(b)(c) = -∫ ∂_b∂ₐψ w(c)`. -/
theorem HasWeakGradOn.second (hwG : HasWeakGradOn w G U) (hw : LocallyIntegrableOn w U)
    (hG : LocallyIntegrableOn G U) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ U) (a b c : E) :
    ∫ x, fderiv ℝ ψ x a • G x b c = -∫ x, fderiv ℝ (fderiv ℝ ψ) x b a • w x c := by
  have hψa := contDiff_fderiv_apply hψ a
  have hs : tsupport (fun y => fderiv ℝ ψ y a) ⊆ U := (tsupport_fderiv_apply_subset ℝ a).trans hψs
  have h := hwG _ hψa (hψc.fderiv_apply (𝕜 := ℝ) a) hs b
  have hI1 : Integrable fun x => fderiv ℝ (fun y => fderiv ℝ ψ y a) x b • w x :=
    integrable_smul_of_tsupport ((hψa.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψc.fderiv_apply (𝕜 := ℝ) a).fderiv_apply (𝕜 := ℝ) b)
      ((tsupport_fderiv_apply_subset ℝ b).trans hs) hw
  have hI2 : Integrable fun x => fderiv ℝ ψ x a • G x b :=
    integrable_smul_of_tsupport hψa.continuous (hψc.fderiv_apply (𝕜 := ℝ) a) hs
      (locallyIntegrableOn_clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) b) hG)
  have hc := congrArg (fun L : E →L[ℝ] ℂ => L c) h
  rw [ContinuousLinearMap.integral_apply hI1, neg_apply,
    ContinuousLinearMap.integral_apply hI2] at hc
  simp only [smul_apply, fderiv_fderiv_apply' hψ] at hc
  rw [← neg_eq_iff_eq_neg.mpr hc]

/-- A continuous compactly supported operator field inside `U` applied to a locally
integrable field is integrable. -/
theorem integrable_clm_of_tsupport {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {M : E → V →L[ℝ] W} (hM : Continuous M)
    (hMc : HasCompactSupport M) {U : Set E} (hMs : tsupport M ⊆ U) {g : E → V}
    (hg : LocallyIntegrableOn g U) : Integrable fun x => M x (g x) := by
  have hK : IntegrableOn g (tsupport M) := hg.integrableOn_compact_subset hMs hMc
  obtain ⟨C, hC⟩ := hM.norm.bounded_above_of_compact_support hMc.norm
  have : IntegrableOn (fun x => M x (g x)) (tsupport M) := by
    refine Integrable.mono' (hK.norm.const_mul C) ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hM.aestronglyMeasurable.prodMk hK.aestronglyMeasurable)
    · refine ((M x).le_opNorm _).trans ?_
      have := hC x
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  refine this.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The weak gradient against a `C¹` compactly supported **vector** test field. -/
theorem HasWeakGradOn.vec (hU : IsOpen U) (hwG : HasWeakGradOn w G U)
    (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U) {Φ : E → E}
    (hΦ : ContDiff ℝ 1 Φ) (hΦc : HasCompactSupport Φ) (hΦs : tsupport Φ ⊆ U) (a : E) :
    ∫ x, w x (fderiv ℝ Φ x a) = -∫ x, G x a (Φ x) := by
  set b := stdOrthonormalBasis ℝ E
  set f : Fin (Module.finrank ℝ E) → E → ℝ := fun l x => innerSL ℝ (b l) (Φ x)
  have hf : ∀ l, ContDiff ℝ 1 (f l) := fun l => (innerSL ℝ (b l)).contDiff.comp hΦ
  have hfc : ∀ l, HasCompactSupport (f l) := fun l => hΦc.comp_left (map_zero _)
  have hfs : ∀ l, tsupport (f l) ⊆ U := fun l =>
    (tsupport_comp_subset (g := fun v => innerSL ℝ (b l) v) (map_zero _) Φ).trans hΦs
  have hfd : ∀ l x, fderiv ℝ (f l) x a = innerSL ℝ (b l) (fderiv ℝ Φ x a) := by
    intro l x
    have := ((innerSL ℝ (b l)).hasFDerivAt.comp x
      ((hΦ.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    simp only [f]
    rw [show (fun x => innerSL ℝ (b l) (Φ x)) = (innerSL ℝ (b l)) ∘ Φ from rfl, this]
    rfl
  have key : ∀ l, ∫ x, fderiv ℝ (f l) x a • w x (b l) = -∫ x, f l x • G x a (b l) := by
    intro l
    have h := hwG.contDiff_one hU hw hG (hf l) (hfc l) (hfs l) a
    have hI1 : Integrable fun x => fderiv ℝ (f l) x a • w x :=
      integrable_smul_of_tsupport (((hf l).continuous_fderiv one_ne_zero).clm_apply
        continuous_const) ((hfc l).fderiv_apply (𝕜 := ℝ) a)
        ((tsupport_fderiv_apply_subset ℝ a).trans (hfs l)) hw
    have hI2 : Integrable fun x => f l x • G x a :=
      integrable_smul_of_tsupport (hf l).continuous (hfc l) (hfs l)
        (locallyIntegrableOn_clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) a) hG)
    have hc := congrArg (fun L : E →L[ℝ] ℂ => L (b l)) h
    rw [ContinuousLinearMap.integral_apply hI1, neg_apply,
      ContinuousLinearMap.integral_apply hI2] at hc
    simpa only [smul_apply] using hc
  have hint1 : ∀ l, Integrable fun x => fderiv ℝ (f l) x a • w x (b l) := fun l =>
    integrable_smul_of_tsupport (((hf l).continuous_fderiv one_ne_zero).clm_apply
      continuous_const) ((hfc l).fderiv_apply (𝕜 := ℝ) a)
      ((tsupport_fderiv_apply_subset ℝ a).trans (hfs l))
      (locallyIntegrableOn_clm_comp (ContinuousLinearMap.apply ℝ ℂ (b l)) hw)
  have hint2 : ∀ l, Integrable fun x => f l x • G x a (b l) := fun l =>
    integrable_smul_of_tsupport (hf l).continuous (hfc l) (hfs l)
      (locallyIntegrableOn_clm_comp ((ContinuousLinearMap.apply ℝ ℂ (b l)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) a)) hG)
  have e1 : ∀ x, w x (fderiv ℝ Φ x a) = ∑ l, fderiv ℝ (f l) x a • w x (b l) := by
    intro x
    conv_lhs => rw [← b.sum_repr' (fderiv ℝ Φ x a)]
    simp [hfd, map_sum, map_smul]
  have e2 : ∀ x, G x a (Φ x) = ∑ l, f l x • G x a (b l) := by
    intro x
    conv_lhs => rw [← b.sum_repr' (Φ x)]
    simp [f, map_sum, map_smul]
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun l _ => hint1 l, integral_finsetSum _ fun l _ => hint2 l,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => key l

/-- Integrability of `ψ • K x (g x)` for a continuous operator field `K`. -/
theorem integrable_smul_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ψ : E → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {U : Set E} (hψs : tsupport ψ ⊆ U) {K : E → V →L[ℝ] W}
    (hK : Continuous K) {g : E → V} (hg : LocallyIntegrableOn g U) :
    Integrable fun x => ψ x • K x (g x) := by
  have := integrable_clm_of_tsupport (M := fun x => ψ x • K x) (hψ.smul hK)
    (hψc.smul_right (f' := K)) ((tsupport_smul_subset_left ψ K).trans hψs) hg
  simpa using this

variable {Γ : E → E →L[ℝ] E →L[ℝ] E}

/-- **Weak product rule** with a `C¹` coefficient:
`∫ ∂ₐψ w(Γ b c) = -∫ ψ (G a (Γ b c) + w (∂ₐΓ b c))`. -/
theorem HasWeakGradOn.product (hU : IsOpen U) (hwG : HasWeakGradOn w G U)
    (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U) (hΓ : ContDiff ℝ 1 Γ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U)
    (a b c : E) :
    ∫ x, fderiv ℝ ψ x a • w x (Γ x b c) =
      -∫ x, ψ x • (G x a (Γ x b c) + w x (fderiv ℝ Γ x a b c)) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  set Φ : E → E := fun x => ψ x • Γ x b c
  have hΓbc : ContDiff ℝ 1 fun x => Γ x b c :=
    (hΓ.clm_apply contDiff_const).clm_apply contDiff_const
  have hΦ : ContDiff ℝ 1 Φ := hψ1.smul hΓbc
  have hΦc : HasCompactSupport Φ := hψc.smul_right (f' := fun x => Γ x b c)
  have hΦs : tsupport Φ ⊆ U := (tsupport_smul_subset_left ψ fun x => Γ x b c).trans hψs
  have hd : ∀ x, fderiv ℝ Φ x a = fderiv ℝ ψ x a • Γ x b c + ψ x • fderiv ℝ Γ x a b c := by
    intro x
    have h1 : HasFDerivAt (fun x => Γ x b c)
        ((ContinuousLinearMap.apply ℝ E c).comp ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b).comp
          (fderiv ℝ Γ x))) x :=
      ((ContinuousLinearMap.apply ℝ E c).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b))
        |>.hasFDerivAt.comp x ((hΓ.differentiable one_ne_zero) x).hasFDerivAt
    have h2 := ((hψ1.differentiable one_ne_zero) x).hasFDerivAt.smul h1
    have h3 : fderiv ℝ Φ x = _ := h2.fderiv
    rw [h3]
    simp [add_comm]
  have hv := hwG.vec hU hw hG hΦ hΦc hΦs a
  simp only [hd, map_add, map_smul, Φ] at hv
  have hΓc : Continuous Γ := hΓ.continuous
  have hΓ'c : Continuous (fderiv ℝ Γ) := hΓ.continuous_fderiv one_ne_zero
  have hdψ : Continuous fun x => fderiv ℝ ψ x a :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun x => fderiv ℝ ψ x a • w x (Γ x b c) :=
    integrable_smul_clm hdψ (hψc.fderiv_apply (𝕜 := ℝ) a)
      ((tsupport_fderiv_apply_subset ℝ a).trans hψs)
      (K := fun x => ContinuousLinearMap.apply ℝ ℂ (Γ x b c))
      ((ContinuousLinearMap.apply ℝ ℂ).continuous.comp
        ((hΓc.clm_apply continuous_const).clm_apply continuous_const)) hw
  have i2 : Integrable fun x => ψ x • w x (fderiv ℝ Γ x a b c) :=
    integrable_smul_clm hψ1.continuous hψc hψs
      (K := fun x => ContinuousLinearMap.apply ℝ ℂ (fderiv ℝ Γ x a b c))
      ((ContinuousLinearMap.apply ℝ ℂ).continuous.comp
        (((hΓ'c.clm_apply continuous_const).clm_apply continuous_const).clm_apply
          continuous_const)) hw
  have i3 : Integrable fun x => ψ x • G x a (Γ x b c) :=
    integrable_smul_clm hψ1.continuous hψc hψs
      (K := fun x => (ContinuousLinearMap.apply ℝ ℂ (Γ x b c)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) a))
      (((ContinuousLinearMap.compL ℝ (E →L[ℝ] E →L[ℝ] ℂ) (E →L[ℝ] ℂ) ℂ).flip
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) a)).continuous.comp
        ((ContinuousLinearMap.apply ℝ ℂ).continuous.comp
          ((hΓc.clm_apply continuous_const).clm_apply continuous_const))) hG
  rw [integral_add i1 i2] at hv
  simp_rw [smul_add]
  rw [integral_add i3 i2]
  linear_combination hv

/-- The first derivative of `Γ`-terms: `Y(p, q, r) = G p (Γ q r) + w (∂ₚΓ q r)`. -/
def kY (w : E → E →L[ℝ] ℂ) (G : E → E →L[ℝ] E →L[ℝ] ℂ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (x p q r : E) : ℂ :=
  G x p (Γ x q r) + w x (fderiv ℝ Γ x p q r)

theorem integrable_kY (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U)
    (hΓ : ContDiff ℝ 1 Γ) {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ U) (p q r : E) : Integrable fun x => ψ x • kY w G Γ x p q r := by
  have hΓc : Continuous Γ := hΓ.continuous
  have hΓ'c : Continuous (fderiv ℝ Γ) := hΓ.continuous_fderiv one_ne_zero
  simp_rw [kY, smul_add]
  refine Integrable.add ?_ ?_
  · exact integrable_smul_clm hψ hψc hψs
      (K := fun x => (ContinuousLinearMap.apply ℝ ℂ (Γ x q r)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) p))
      (((ContinuousLinearMap.compL ℝ (E →L[ℝ] E →L[ℝ] ℂ) (E →L[ℝ] ℂ) ℂ).flip
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) p)).continuous.comp
        ((ContinuousLinearMap.apply ℝ ℂ).continuous.comp
          ((hΓc.clm_apply continuous_const).clm_apply continuous_const))) hG
  · exact integrable_smul_clm hψ hψc hψs
      (K := fun x => ContinuousLinearMap.apply ℝ ℂ (fderiv ℝ Γ x p q r))
      ((ContinuousLinearMap.apply ℝ ℂ).continuous.comp
        (((hΓ'c.clm_apply continuous_const).clm_apply continuous_const).clm_apply
          continuous_const)) hw

/-- **Weak Hessian identity for the Killing equation.** -/
theorem HasWeakGradOn.killing_second (hU : IsOpen U) (hwG : HasWeakGradOn w G U)
    (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U) (hΓ : ContDiff ℝ 1 Γ)
    (hK : ∀ᵐ x ∂volume.restrict U, ∀ u v, G x u v + G x v u = 2 * w x (Γ x u v))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U)
    (a b c : E) :
    ∫ x, fderiv ℝ ψ x a • G x b c =
      -∫ x, ψ x • (kY w G Γ x a b c + kY w G Γ x b a c - kY w G Γ x c a b) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : ∀ p, Continuous fun x => fderiv ℝ ψ x p := fun p =>
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsp : ∀ p, tsupport (fun x => fderiv ℝ ψ x p) ⊆ U := fun p =>
    (tsupport_fderiv_apply_subset ℝ p).trans hψs
  -- second derivatives and their symmetry
  have R1 := fun p q r => hwG.second hw hG hψ hψc hψs p q r
  have hsym : ∀ x p q, fderiv ℝ (fderiv ℝ ψ) x p q = fderiv ℝ (fderiv ℝ ψ) x q p := fun x =>
    (hψ.contDiffAt).isSymmSndFDerivAt (by simp)
  have T : ∀ p q r, ∫ x, fderiv ℝ (fderiv ℝ ψ) x p q • w x r =
      ∫ x, fderiv ℝ (fderiv ℝ ψ) x q p • w x r := fun p q r => by simp_rw [hsym _ p q]
  -- the Killing equation, integrated
  have hIG : ∀ p q r, Integrable fun x => fderiv ℝ ψ x p • G x q r := fun p q r =>
    integrable_smul_of_tsupport (hdψ p) (hψc.fderiv_apply (𝕜 := ℝ) p) (hsp p)
      (locallyIntegrableOn_clm_comp ((ContinuousLinearMap.apply ℝ ℂ r).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) q)) hG)
  have hKae := (ae_restrict_iff' hU.measurableSet).1 hK
  have Kil : ∀ p q r, (∫ x, fderiv ℝ ψ x p • G x q r) + ∫ x, fderiv ℝ ψ x p • G x r q =
      2 * ∫ x, fderiv ℝ ψ x p • w x (Γ x q r) := fun p q r => by
    rw [← integral_add (hIG p q r) (hIG p r q), ← integral_const_mul]
    refine integral_congr_ae (hKae.mono fun x hx => ?_)
    by_cases hxU : x ∈ U
    · beta_reduce
      rw [← smul_add, hx hxU]
      simp only [Complex.real_smul]
      ring
    · have : fderiv ℝ ψ x p = 0 := by
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hxU (hψs h)]; rfl
      simp [this]
  have Pr := fun p q r => hwG.product hU hw hG hΓ hψ hψc hψs p q r
  have hY := fun p q r => integrable_kY hw hG hΓ hψ1.continuous hψc hψs p q r
  have hs1 := integral_sub (f := fun x => ψ x • kY w G Γ x a b c + ψ x • kY w G Γ x b a c)
    (g := fun x => ψ x • kY w G Γ x c a b) ((hY a b c).add (hY b a c)) (hY c a b)
  have hs2 := integral_add (hY a b c) (hY b a c)
  simp_rw [smul_sub, smul_add]
  rw [hs1, hs2]
  simp only [kY] at Pr ⊢
  have e1 := Kil a b c
  have e2 := Kil b a c
  have e3 := Kil c a b
  rw [Pr] at e1 e2 e3
  rw [R1 a b c, R1 a c b] at e1
  rw [R1 b a c, R1 b c a] at e2
  rw [R1 c a b, R1 c b a] at e3
  rw [R1 a b c]
  have t1 := T c a b
  have t2 := T c b a
  have t3 := T a b c
  linear_combination (e1 + e2 - e3) / 2 + t1 / 2 + t2 / 2 + t3 / 2

/-- The `Γ`-dependent second-derivative operator `p ↦ (b, c) ↦ Y(u,b,c) + Y(b,u,c) − Y(c,u,b)`
on 1-jets `p = (w, G)`. -/
def kH (Γ : E → E →L[ℝ] E →L[ℝ] E) (x u : E)
    (p : (E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ)) : E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E E ℂ (p.2 u)).comp (Γ x) +
    (ContinuousLinearMap.compL ℝ E E ℂ p.1).comp (fderiv ℝ Γ x u) +
    ((ContinuousLinearMap.compL ℝ E E ℂ).flip (Γ x u)).comp p.2 +
    (ContinuousLinearMap.compL ℝ E E ℂ p.1).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).comp (fderiv ℝ Γ x)) -
    (((ContinuousLinearMap.compL ℝ E E ℂ).flip (Γ x u)).comp p.2).flip -
    ((ContinuousLinearMap.compL ℝ E E ℂ p.1).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).comp (fderiv ℝ Γ x))).flip

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem kH_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (x u : E)
    (p : (E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ)) (b c : E) :
    kH Γ x u p b c = p.2 u (Γ x b c) + p.1 (fderiv ℝ Γ x u b c) + p.2 b (Γ x u c) +
      p.1 (fderiv ℝ Γ x b u c) - p.2 c (Γ x u b) - p.1 (fderiv ℝ Γ x c u b) := by
  simp [kH]

/-- The jet system's coefficient `A x u (w, G) = (G u, kH Γ x u (w, G))`. -/
def kA (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E) :
    E →L[ℝ] ((E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ)) →L[ℝ] ((E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun p => (p.2 u, kH Γ x u p)
          map_add' := fun p q => by
            ext b c <;> simp; ring
          map_smul' := fun r p => by
            ext b c <;> simp; ring }
      map_add' := fun u v => by
        ext p b c <;> simp <;> ring
      map_smul' := fun r u => by
        ext p b c <;> simp <;> ring }

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem kA_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (x u : E)
    (p : (E →L[ℝ] ℂ) × (E →L[ℝ] E →L[ℝ] ℂ)) : kA Γ x u p = (p.2 u, kH Γ x u p) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_kA (hΓ : ContDiff ℝ 1 Γ) : Continuous (kA Γ) := by
  have hΓc : Continuous Γ := hΓ.continuous
  have hΓ'c : Continuous (fderiv ℝ Γ) := hΓ.continuous_fderiv one_ne_zero
  refine continuous_clm_apply.2 fun u => continuous_clm_apply.2 fun p => ?_
  simp only [kA_apply]
  refine continuous_const.prodMk ?_
  refine continuous_clm_apply.2 fun b => continuous_clm_apply.2 fun c => ?_
  simp only [kH_apply]
  fun_prop

/-- **The 1-jet of a weak Killing field solves the weak first-order system.** -/
theorem weakSys_jet (hU : IsOpen U) (hwG : HasWeakGradOn w G U)
    (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U) (hΓ : ContDiff ℝ 1 Γ)
    (hK : ∀ᵐ x ∂volume.restrict U, ∀ u v, G x u v + G x v u = 2 * w x (Γ x u v)) :
    WeakSys (fun x => (w x, G x)) (kA Γ) U := by
  intro ψ hψ hψc hψs u
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsu := (tsupport_fderiv_apply_subset ℝ u).trans hψs
  have hcu := hψc.fderiv_apply (𝕜 := ℝ) u
  have i1 : Integrable fun x => fderiv ℝ ψ x u • w x :=
    integrable_smul_of_tsupport hdψ hcu hsu hw
  have i2 : Integrable fun x => fderiv ℝ ψ x u • G x :=
    integrable_smul_of_tsupport hdψ hcu hsu hG
  have i3 : Integrable fun x => ψ x • G x u :=
    integrable_smul_of_tsupport hψ1.continuous hψc hψs
      (locallyIntegrableOn_clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) u) hG)
  have hJ : LocallyIntegrableOn (fun x => (w x, G x)) U := fun x hx => by
    obtain ⟨s, hs, hi⟩ := hw x hx
    obtain ⟨t, ht, hj⟩ := hG x hx
    exact ⟨s ∩ t, Filter.inter_mem hs ht,
      (hi.mono_set inter_subset_left).prodMk (hj.mono_set inter_subset_right)⟩
  have i4 : Integrable fun x => ψ x • kH Γ x u (w x, G x) := by
    have := integrable_smul_clm hψ1.continuous hψc hψs
      (K := fun x => (ContinuousLinearMap.snd ℝ (E →L[ℝ] ℂ) (E →L[ℝ] E →L[ℝ] ℂ)).comp
        (kA Γ x u))
      (((ContinuousLinearMap.compL ℝ _ _ _ (ContinuousLinearMap.snd ℝ (E →L[ℝ] ℂ)
        (E →L[ℝ] E →L[ℝ] ℂ)))).continuous.comp ((continuous_kA hΓ).clm_apply continuous_const))
      hJ
    simpa using this
  simp only [Prod.smul_mk, kA_apply]
  rw [integral_pair i1 i2, integral_pair i3 i4, Prod.neg_mk]
  congr 1
  · exact hwG ψ hψ hψc hψs u
  · ext b c
    rw [ContinuousLinearMap.integral_apply i2, ContinuousLinearMap.integral_apply
      (by simpa using (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) b).integrable_comp i2),
      neg_apply, neg_apply, ContinuousLinearMap.integral_apply i4,
      ContinuousLinearMap.integral_apply
        (by simpa using (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) b).integrable_comp i4)]
    simp only [smul_apply]
    rw [hwG.killing_second hU hw hG hΓ hK hψ hψc hψs u b c]
    congr 2
    funext x
    simp only [kH_apply, kY]
    ring_nf

omit [MeasurableSpace E] [BorelSpace E] in
theorem kA_congr {Γ' : E → E →L[ℝ] E →L[ℝ] E} {x : E} (h1 : Γ' x = Γ x)
    (h2 : fderiv ℝ Γ' x = fderiv ℝ Γ x) : kA Γ' x = kA Γ x := by
  ext u p b c <;> simp [h1, h2]

omit [MeasurableSpace E] [BorelSpace E] in
theorem kA_eq_of_eqOn {Γ' : E → E →L[ℝ] E →L[ℝ] E} {V : Set E} (hV : IsOpen V)
    (h : ∀ x ∈ V, Γ' x = Γ x) {x : E} (hx : x ∈ V) : kA Γ' x = kA Γ x :=
  kA_congr (h x hx) (Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (hV.mem_nhds hx) h))

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_kA {U : Set E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ 1 Γ U) :
    ContinuousOn (kA Γ) U := by
  intro x hx
  obtain ⟨V, hVo, hxV, -, Γ', hΓ', hEq⟩ :=
    exists_contDiff_eqOn hU hΓ isCompact_singleton (singleton_subset_iff.2 hx)
  have hxV' : x ∈ V := hxV rfl
  refine ((continuous_kA hΓ').continuousAt.congr ?_).continuousWithinAt
  filter_upwards [hVo.mem_nhds hxV'] with y hy
  exact kA_eq_of_eqOn hVo hEq hy

/-- `weakSys_jet` with `Γ` only `C¹` on `U`. -/
theorem weakSys_jet_on (hU : IsOpen U) (hwG : HasWeakGradOn w G U)
    (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U) (hΓ : ContDiffOn ℝ 1 Γ U)
    (hK : ∀ᵐ x ∂volume.restrict U, ∀ u v, G x u v + G x v u = 2 * w x (Γ x u v)) :
    WeakSys (fun x => (w x, G x)) (kA Γ) U := by
  intro ψ hψ hψc hψs u
  obtain ⟨V, hVo, hKV, hVU, Γ', hΓ', hEq⟩ := exists_contDiff_eqOn hU hΓ hψc hψs
  have hK' : ∀ᵐ x ∂volume.restrict V, ∀ u v, G x u v + G x v u = 2 * w x (Γ' x u v) := by
    have h := ae_restrict_of_ae_restrict_of_subset hVU hK
    rw [ae_restrict_iff' hVo.measurableSet] at h ⊢
    filter_upwards [h] with x hx hxV
    rw [hEq x hxV]
    exact hx hxV
  have hwG' : HasWeakGradOn w G V := fun φ h1 h2 h3 => hwG φ h1 h2 (h3.trans hVU)
  rw [weakSys_jet hVo hwG' (hw.mono_set hVU) (hG.mono_set hVU) hΓ' hK' ψ hψ hψc hKV u]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ V
  · simp only [kA_eq_of_eqOn hVo hEq hx]
  · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hKV h)
    simp [this]

/-- **Unique continuation for weak Killing fields.** Let `U` be open and preconnected, `Γ` a
field that is `C¹` on `U` (only there: a scattering connection is singular at `x = 0`),
`w` locally integrable on `U` with a locally integrable weak gradient `G`
(so `w ∈ W^{1,1}_loc(U)`; `H¹_loc` is a special case), and suppose the coordinate Killing
equation `G u v + G v u = 2 w (Γ u v)` holds a.e. on `U`. If `w = 0` a.e. on a nonempty open
`W ⊆ U`, then `w = 0` a.e. on `U`. -/
theorem killing_weak_uniqueContinuation (hΓ : ContDiffOn ℝ 1 Γ U) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hw : LocallyIntegrableOn w U) (hG : LocallyIntegrableOn G U)
    (hwG : HasWeakGradOn w G U)
    (hK : ∀ᵐ x ∂volume.restrict U, ∀ u v, G x u v + G x v u = 2 * w x (Γ x u v))
    {W : Set E} (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hw0 : ∀ᵐ x ∂volume.restrict W, w x = 0) :
    ∀ᵐ x ∂volume.restrict U, w x = 0 := by
  have hJ : LocallyIntegrableOn (fun x => (w x, G x)) U := fun x hx => by
    obtain ⟨s, hs, hi⟩ := hw x hx
    obtain ⟨t, ht, hj⟩ := hG x hx
    exact ⟨s ∩ t, Filter.inter_mem hs ht,
      (hi.mono_set inter_subset_left).prodMk (hj.mono_set inter_subset_right)⟩
  -- the weak gradient vanishes where `w` does
  have hw0' := (ae_restrict_iff' hWo.measurableSet).1 hw0
  have hG0 : ∀ᵐ x, x ∈ W → G x = 0 := by
    refine hWo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.mono_set hWU) fun g hg hgc hgs => ?_
    refine ContinuousLinearMap.ext fun u => ?_
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    have hI : Integrable fun x => g x • G x :=
      integrable_smul_of_tsupport hg1.continuous hgc hgs (hG.mono_set hWU)
    rw [ContinuousLinearMap.integral_apply hI]
    simp only [smul_apply, zero_apply]
    rw [← neg_neg (∫ x, g x • G x u), ← hwG g hg hgc (hgs.trans hWU) u, neg_eq_zero]
    refine integral_eq_zero_of_ae (hw0'.mono fun x hx => ?_)
    by_cases hxW : x ∈ W
    · simp [hx hxW]
    · have : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hxW (hgs h)
      simp [this]
  have hJ0 : ∀ᵐ x ∂volume.restrict W, (w x, G x) = 0 := by
    rw [ae_restrict_iff' hWo.measurableSet]
    filter_upwards [hw0', hG0] with x h1 h2 hx
    simp [h1 hx, h2 hx]
  have := (weakSys_jet_on hU hwG hw hG hΓ hK).uniqueContinuation hU hUc hJ
    (continuousOn_kA hU hΓ) hWo hWU hWne hJ0
  filter_upwards [this] with x hx
  exact (Prod.mk_eq_zero.1 hx).1

end Killing

section Control

/-- Control witness on `ℝ`: the constant covector `ofReal` on `(2,3)`, zero elsewhere. -/
def ctrlW (x : ℝ) : ℝ →L[ℝ] ℂ := (Ioo (2 : ℝ) 3).indicator (fun _ => Complex.ofRealCLM) x

/-- The disconnected open set `(0,1) ∪ (2,3)`. -/
def ctrlU : Set ℝ := Ioo 0 1 ∪ Ioo 2 3

theorem ctrl_weakGrad : HasWeakGradOn ctrlW (fun _ => 0) ctrlU := by
  intro ψ hψ hψc hψs u
  simp only [zero_apply, smul_zero, integral_zero, neg_zero]
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have h2 : ψ 2 = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    rcases hψs h with h | h <;> simp at h
  have h3 : ψ 3 = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    rcases hψs h with h | h <;> simp at h
  have he : ∀ x, fderiv ℝ ψ x u • ctrlW x =
      (Ioo (2 : ℝ) 3).indicator (fun x => (u * deriv ψ x) • Complex.ofRealCLM) x := by
    intro x
    simp only [ctrlW, indicator_apply]
    split_ifs
    · congr 1
      rw [← fderiv_apply_one_eq_deriv]
      conv_rhs => rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    · simp
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioo, integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hψ1.differentiable one_ne_zero) x)
      ((hψ1.continuous_deriv le_rfl).intervalIntegrable _ _), h2, h3]
  simp

/-- **Control: connectedness cannot be dropped.** On `(0,1) ∪ (2,3)` with `Γ = 0` and
`G = 0`, `ctrlW` satisfies every hypothesis of `killing_weak_uniqueContinuation` except
preconnectedness, vanishes on `(0,1)`, and is not a.e. zero on the union. -/
theorem killing_weak_uc_needs_connected :
    ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ctrlU ∧ IsOpen ctrlU ∧
      LocallyIntegrableOn ctrlW ctrlU ∧
      LocallyIntegrableOn (fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℂ)) ctrlU ∧
      HasWeakGradOn ctrlW (fun _ => 0) ctrlU ∧
      (∀ᵐ x ∂volume.restrict ctrlU, ∀ u v : ℝ,
        (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℂ) u v + (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℂ) v u =
          2 * ctrlW x ((0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) u v)) ∧
      IsOpen (Ioo (0 : ℝ) 1) ∧ Ioo (0 : ℝ) 1 ⊆ ctrlU ∧ (Ioo (0 : ℝ) 1).Nonempty ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ctrlW x = 0) ∧
      ¬ ∀ᵐ x ∂volume.restrict ctrlU, ctrlW x = 0 := by
  have hloc : LocallyIntegrableOn ctrlW ctrlU := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (Integrable.locallyIntegrable ?_)
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  refine ⟨contDiffOn_const, isOpen_Ioo.union isOpen_Ioo, hloc,
    (integrable_zero _ _ _).locallyIntegrable.locallyIntegrableOn _, ctrl_weakGrad,
    Eventually.of_forall fun x u v => by simp, isOpen_Ioo, subset_union_left,
    ⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx => ?_
    simp only [ctrlW]
    exact indicator_of_notMem (fun h => by linarith [hx.2, h.1]) _
  · intro h
    have h' := ae_restrict_of_ae_restrict_of_subset (subset_union_right (s := Ioo (0 : ℝ) 1)) h
    rw [ae_restrict_iff' measurableSet_Ioo] at h'
    have hpos : volume.restrict (Ioo (2 : ℝ) 3) univ ≠ 0 := by simp; norm_num
    have : ∀ᵐ x ∂volume.restrict (Ioo (2 : ℝ) 3), False := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [h'] with x hx hxI
      have := hx hxI
      simp only [ctrlW, indicator_of_mem hxI] at this
      simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) this
    exact hpos (by simpa using ae_iff.1 this)

end Control

end MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
