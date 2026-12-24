/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncChartMetric3D

/-!
# Boundary distances through the boundary normal chart (BR2, handoff J8b)

`BncBoundaryDistance3D` proves local rigidity for two metrics that are **already** in boundary
normal form in the **same** coordinates. `BncCoordinates3D` and `BncChartMetric3D` build, for any
smooth metric `g` on `ℝ³` with boundary the plane `x₀ = 0`, the boundary normal chart `ψ` and a bnc
metric `H` with `ψ^*g = bncMat H` near a boundary point. This file carries boundary **distances**
through `ψ`, so that the rigidity theorem can be stated for two metrics given in the original
coordinates.

* `riemDist_congr`: the distance on `Ω` only sees the metric on `Ω`.
* `riemDist_pullback_image`: for a global `C¹` map `Φ` with a `C¹` inverse `Ψ` on an open set
  containing `Φ '' S`, `riemDist S (Φ^*g) p q = riemDist (Φ '' S) g (Φ p) (Φ q)`. Curves in
  `Φ '' S` are lifted after reparametrising by `Real.smoothTransition`, which keeps them inside
  the image for all times (the admissible curves are `C¹` on all of `ℝ`).

A machine check of classical facts; nothing here is new mathematics.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BncDistanceTransport3D

open Real Metric Set Filter _root_.Topology Function MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

noncomputable section

variable {d : ℕ}

/-! ## Generic facts about `riemDist` -/

lemma riemCurveLen_congr {A B : AnisoMatR d} {γ : ℝ → Rd d}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, quadF A (γ t) u = quadF B (γ t) u) :
    riemCurveLen A γ 0 1 = riemCurveLen B γ 0 1 := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [riemSpeed_eq, h t ht]

/-- The distance on `Ω` only depends on the metric at points of `Ω`. -/
theorem riemDist_congr {Ω : Set (Rd d)} {A B : AnisoMatR d}
    (h : ∀ x ∈ Ω, ∀ u, quadF A x u = quadF B x u) (p q : Rd d) :
    riemDist Ω A p q = riemDist Ω B p q := by
  unfold riemDist
  congr 1
  refine image_congr fun γ hγ => riemCurveLen_congr fun t ht u => h _ (hγ.2.2.1 t ht) u

/-- Reparametrising a `C¹` curve by `smoothTransition` does not change its length on `[0, 1]`. -/
lemma riemCurveLen_comp_smoothTransition {g : AnisoMatR d} (hg : Continuous g) {η : ℝ → Rd d}
    (hη : ContDiff ℝ 1 η) :
    riemCurveLen g (η ∘ smoothTransition) 0 1 = riemCurveLen g η 0 1 := by
  set σ := smoothTransition
  have hσ : ContDiff ℝ 1 σ := smoothTransition.contDiff
  have hσd : ∀ t, HasDerivAt σ (deriv σ t) t := fun t =>
    (hσ.differentiable one_ne_zero t).hasDerivAt
  have hσ0 : ∀ t, 0 ≤ deriv σ t := fun t => smoothTransition.monotone.deriv_nonneg
  have hd : ∀ t, deriv (η ∘ σ) t = deriv σ t • deriv η (σ t) := fun t =>
    (((hη.differentiable one_ne_zero (σ t)).hasDerivAt).scomp t (hσd t)).deriv
  have hf : Continuous fun s => riemSpeed g (η s) (deriv η s) := continuous_speed_curve hg hη
  unfold riemCurveLen
  have := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
    (fun t _ => hσd t) (hσ.continuous_deriv le_rfl).continuousOn hf
  have e0 : σ 0 = 0 := smoothTransition.zero
  have e1 : σ 1 = 1 := smoothTransition.one
  rw [e0, e1] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [comp_apply, hd, riemSpeed_smul, abs_of_nonneg (hσ0 t)]
  ring

/-- **Distances through a map with a local inverse.** Let `Φ` be a global `C¹` map, `Ψ` a `C¹`
map on an open set `T ⊇ Φ '' S` with `Ψ ∘ Φ = id` on `S`. Then the distance of the pull-back
metric on `S` is the distance of `g` on `Φ '' S`. -/
theorem riemDist_pullback_image {g : AnisoMatR d} (hg : Continuous g) {Φ Ψ : Rd d → Rd d}
    {S T : Set (Rd d)} (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiffOn ℝ 1 Ψ T) (hST : Φ '' S ⊆ T)
    (hleft : ∀ x ∈ S, Ψ (Φ x) = x) {p q : Rd d} (hp : p ∈ S) (hq : q ∈ S) :
    riemDist S (pullbackMetric Φ g) p q = riemDist (Φ '' S) g (Φ p) (Φ q) := by
  unfold riemDist
  congr 1
  ext ℓ
  constructor
  · rintro ⟨γ, ⟨h0, h1, hmem, hγ⟩, rfl⟩
    exact ⟨Φ ∘ γ, ⟨by simp [h0], by simp [h1], fun t ht => mem_image_of_mem Φ (hmem t ht),
      hΦ.comp hγ⟩, (riemCurveLen_pullback_eq hΦ hγ).symm⟩
  · rintro ⟨η, ⟨h0, h1, hmem, hη⟩, rfl⟩
    set σ := smoothTransition
    have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
    have hηS : ∀ t, (η ∘ σ) t ∈ Φ '' S := fun t => hmem _ (hσI t)
    have hηc : ContDiff ℝ 1 (η ∘ σ) := hη.comp smoothTransition.contDiff
    have hγ : ContDiff ℝ 1 (Ψ ∘ (η ∘ σ)) := hΨ.comp_contDiff hηc fun t => hST (hηS t)
    have hlift : ∀ t, Ψ ((η ∘ σ) t) ∈ S ∧ Φ (Ψ ((η ∘ σ) t)) = (η ∘ σ) t := fun t => by
      obtain ⟨x, hx, hxe⟩ := hηS t
      rw [← hxe, hleft x hx]; exact ⟨hx, rfl⟩
    refine ⟨Ψ ∘ (η ∘ σ), ⟨?_, ?_, fun t _ => (hlift t).1, hγ⟩, ?_⟩
    · simp [σ, smoothTransition.zero, h0, hleft p hp]
    · simp [σ, smoothTransition.one, h1, hleft q hq]
    · change riemCurveLen (pullbackMetric Φ g) (Ψ ∘ (η ∘ σ)) 0 1 = riemCurveLen g η 0 1
      rw [riemCurveLen_pullback_eq hΦ hγ]
      have heq : Φ ∘ (Ψ ∘ (η ∘ σ)) = η ∘ σ := funext fun t => (hlift t).2
      rw [heq, riemCurveLen_comp_smoothTransition hg hη]

/-! ## Localisation: short distances only see a neighbourhood -/

/-- **A curve that leaves a ball is long.** If `g` has speed at least `c` on `closedBall p r` and the
`C¹` curve `γ` from `x` reaches distance `r` from `p` at some time in `[0, 1]`, its length is at
least `c (r - ‖x - p‖)`. -/
lemma exit_length {g : AnisoMatR d} (hg : Continuous g) {p x : Rd d} {c r : ℝ} (hc : 0 < c)
    (hball : ∀ z ∈ closedBall p r, ∀ u : Rd d, c * ‖u‖ ≤ riemSpeed g z u) (hxr : ‖x - p‖ < r)
    {γ : ℝ → Rd d} (hγ : ContDiff ℝ 1 γ) (hγ0 : γ 0 = x)
    (hout : ∃ s ∈ Icc (0 : ℝ) 1, r ≤ ‖γ s - p‖) :
    c * (r - ‖x - p‖) ≤ riemCurveLen g γ 0 1 := by
  set f := fun s => riemSpeed g (γ s) (deriv γ s)
  have hf : Continuous f := continuous_speed_curve hg hγ
  have hf0 : ∀ s, 0 ≤ f s := fun s => Real.sqrt_nonneg _
  obtain ⟨s₁, hs₁, hs₁out⟩ := hout
  have hr : 0 < r := (norm_nonneg _).trans_lt hxr
  set T := Icc (0 : ℝ) 1 ∩ {s | r ≤ ‖γ s - p‖}
  have hTc : IsClosed T := isClosed_Icc.inter
    (isClosed_le continuous_const ((hγ.continuous.sub continuous_const).norm))
  have hTne : T.Nonempty := ⟨s₁, hs₁, hs₁out⟩
  have hTb : BddBelow T := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf T
  have hτT : τ ∈ T := hTc.csInf_mem hTne hTb
  have hτr : r ≤ ‖γ τ - p‖ := hτT.2
  have hτ0 : 0 < τ := by
    rcases hτT.1.1.eq_or_lt with h | h
    · rw [← h, hγ0] at hτr; linarith
    · exact h
  have hτ1 : τ ≤ 1 := hτT.1.2
  have hinτ : ∀ s ∈ Icc 0 τ, γ s ∈ closedBall p r := by
    have hsub : Ico 0 τ ⊆ {s | ‖γ s - p‖ ≤ r} := by
      intro s hs
      have : s ∉ T := notMem_of_lt_csInf hs.2 hTb
      simp only [T, mem_inter_iff, mem_Icc, mem_ofPred_eq, not_and, not_le] at this
      exact (this ⟨hs.1, hs.2.le.trans hτ1⟩).le
    have hC : IsClosed {s | ‖γ s - p‖ ≤ r} :=
      isClosed_le ((hγ.continuous.sub continuous_const).norm) continuous_const
    intro s hs
    rw [← closure_Ico hτ0.ne] at hs
    have := hC.closure_subset_iff.2 hsub hs
    rw [mem_closedBall, dist_eq_norm]; exact this
  set e : Rd d := ‖γ τ - p‖⁻¹ • (γ τ - p)
  have hnτ : 0 < ‖γ τ - p‖ := hr.trans_le hτr
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hnτ.ne']
  set ℓ : Rd d →L[ℝ] ℝ := c • innerSL ℝ e
  have hpt : ∀ s ∈ Icc (0 : ℝ) τ, ℓ (deriv γ s) ≤ f s := by
    intro s hs
    have h1 := hball (γ s) (hinτ s hs) (deriv γ s)
    have : ⟪e, deriv γ s⟫ ≤ ‖deriv γ s‖ := by
      have := real_inner_le_norm e (deriv γ s); rwa [he, one_mul] at this
    simp only [ℓ, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left this hc.le).trans h1
  have hint := intervalIntegral.integral_mono_on (f := fun s => ℓ (deriv γ s)) hτ0.le
    ((ℓ.continuous.comp (hγ.continuous_deriv le_rfl)).intervalIntegrable (μ := volume) _ _)
    (hf.intervalIntegrable _ _) hpt
  rw [integral_clm_deriv hγ ℓ, hγ0, ← map_sub] at hint
  have hval : ℓ (γ τ - x) = c * (‖γ τ - p‖ - ⟪e, x - p⟫) := by
    have : γ τ - x = (γ τ - p) - (x - p) := by abel
    rw [this, map_sub]
    simp only [ℓ, e, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [hval] at hint
  have hex : ⟪e, x - p⟫ ≤ ‖x - p‖ := by
    have := real_inner_le_norm e (x - p); rwa [he, one_mul] at this
  have hsplit : ∫ s in (0 : ℝ)..1, f s = (∫ s in (0 : ℝ)..τ, f s) + ∫ s in τ..1, f s :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have hrest : 0 ≤ ∫ s in τ..1, f s := intervalIntegral.integral_nonneg hτ1 fun s _ => hf0 s
  have hlen : riemCurveLen g γ 0 1 = ∫ s in (0 : ℝ)..1, f s := rfl
  have : c * (r - ‖x - p‖) ≤ c * (‖γ τ - p‖ - ⟪e, x - p⟫) :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  rw [hlen, hsplit]; linarith

/-- **Localisation of the distance.** Let `W ⊆ M` with `M ∩ ball p r ⊆ W`, and let `g` have speed
at least `c` on `closedBall p r`. Between points `x, z ∈ W` close to `p` whose `W`-distance is less
than `c (r - ‖x - p‖)`, the distances on `M` and on `W` agree: every curve leaving `W` leaves the
ball, so it is too long to matter. -/
theorem riemDist_eq_of_local {g : AnisoMatR d} (hg : Continuous g) {M W : Set (Rd d)}
    (hWM : W ⊆ M) {p : Rd d} {c r : ℝ} (hc : 0 < c) (hMW : M ∩ ball p r ⊆ W)
    (hball : ∀ z ∈ closedBall p r, ∀ u : Rd d, c * ‖u‖ ≤ riemSpeed g z u) {x z : Rd d}
    (hxr : ‖x - p‖ < r) (hne : {γ | AdmissibleCurve W x z γ}.Nonempty)
    (hd : riemDist W g x z < c * (r - ‖x - p‖)) :
    riemDist M g x z = riemDist W g x z := by
  have hbdd : ∀ S : Set (Rd d), BddBelow ((fun γ => riemCurveLen g γ 0 1) ''
      {γ | AdmissibleCurve S x z γ}) := fun S =>
    ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact riemCurveLen_nonneg g γ⟩
  have hsub : {γ | AdmissibleCurve W x z γ} ⊆ {γ | AdmissibleCurve M x z γ} :=
    fun γ ⟨h0, h1, hm, hγ⟩ => ⟨h0, h1, fun t ht => hWM (hm t ht), hγ⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf (hbdd M) (hne.image _) (image_mono hsub)
  · refine le_riemDist_of_forall g (hne.mono hsub) fun γ ⟨h0, h1, hm, hγ⟩ => ?_
    by_cases hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W
    · exact csInf_le (hbdd W) ⟨γ, ⟨h0, h1, hin, hγ⟩, rfl⟩
    · push Not at hin
      obtain ⟨t, ht, htW⟩ := hin
      have hout : r ≤ ‖γ t - p‖ := by
        by_contra hlt
        exact htW (hMW ⟨hm t ht, by rw [mem_ball, dist_eq_norm]; exact lt_of_not_ge hlt⟩)
      exact hd.le.trans (exit_length hg hc hball hxr hγ h0 ⟨t, ht, hout⟩)

/-- Uniform upper bound for the speed of a continuous metric on a closed ball. -/
lemma exists_speed_upper {g : AnisoMatR d} (hg : Continuous g) (p : Rd d) (r : ℝ) :
    ∃ K, ∀ z ∈ closedBall p r, ∀ u : Rd d, riemSpeed g z u ≤ K * ‖u‖ := by
  rcases (sphere (0 : Rd d) 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨0, fun z _ u => ?_⟩
    by_cases hu : u = 0
    · subst hu; simp [riemSpeed]
    · exfalso
      have : ‖u‖⁻¹ • u ∈ sphere (0 : Rd d) 1 := by
        simp [norm_smul, norm_ne_zero_iff.2 hu]
      rw [hS] at this; exact this
  have hK : IsCompact (closedBall p r ×ˢ sphere (0 : Rd d) 1) :=
    (isCompact_closedBall p r).prod (isCompact_sphere 0 1)
  rcases (closedBall p r).eq_empty_or_nonempty with hB | hB
  · exact ⟨0, fun z hz => by rw [hB] at hz; exact absurd hz (notMem_empty z)⟩
  obtain ⟨m, -, hm⟩ := hK.exists_isMaxOn (hB.prod hS) (continuous_riemSpeed hg).continuousOn
  refine ⟨riemSpeed g m.1 m.2, fun z hz u => ?_⟩
  by_cases hu : u = 0
  · subst hu; simp [riemSpeed]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set w : Rd d := ‖u‖⁻¹ • u
  have hw : w ∈ sphere (0 : Rd d) 1 := by simp [w, norm_smul, hn.ne']
  have huw : u = ‖u‖ • w := by simp [w, smul_smul, hn.ne']
  have := hm (show (z, w) ∈ closedBall p r ×ˢ sphere (0 : Rd d) 1 from ⟨hz, hw⟩)
  simp only [mem_ofPred_eq] at this
  rw [huw, riemSpeed_smul, abs_of_pos hn, norm_smul, norm_norm, (mem_sphere_zero_iff_norm.1 hw),
    mul_one]
  nlinarith

/-! ## Metrics given as fields of operators -/

/-- The matrix field of an operator-valued metric `g`: `quadF (clmMetric g) x u = ⟪g x u, u⟫`. -/
def clmMetric (g : Rd d → Rd d →L[ℝ] Rd d) : AnisoMatR d := fun x => clmToMat (g x)

lemma clmToMat_mulVec (L : Rd d →L[ℝ] Rd d) (v : Rd d) :
    (clmToMat L).mulVec v.ofLp = (L v).ofLp := by
  have hv : v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, clmToMat, map_smul]
  rw [show (∑ j : Fin d, v j • L (EuclideanSpace.single j 1)).ofLp i =
      ∑ j : Fin d, v j * (L (EuclideanSpace.single j 1)).ofLp i by
    simp [Pi.smul_apply, smul_eq_mul]]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma quadF_clmMetric (g : Rd d → Rd d →L[ℝ] Rd d) (x u : Rd d) :
    quadF (clmMetric g) x u = ⟪g x u, u⟫ := by
  rw [quadF, clmMetric, clmToMat_mulVec, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

lemma quadF_pullbackMetric (Φ : Rd d → Rd d) (g : AnisoMatR d) (x u : Rd d) :
    quadF (pullbackMetric Φ g) x u = quadF g (Φ x) (fderiv ℝ Φ x u) := by
  unfold quadF pullbackMetric
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    clmToMat_mulVec]

lemma quadF_pullback_clmMetric (Φ : Rd d → Rd d) (g : Rd d → Rd d →L[ℝ] Rd d) (x u : Rd d) :
    quadF (pullbackMetric Φ (clmMetric g)) x u = ⟪g (Φ x) (fderiv ℝ Φ x u), fderiv ℝ Φ x u⟫ := by
  rw [quadF_pullbackMetric, quadF_clmMetric]

/-! ## Boundary distances in the chart -/

section Chart

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.ODE.BncGeodesicField

/-- The half box `{(t, a) : |a - y| < ρ, 0 ≤ t < ρ}` in chart coordinates (normal coordinate
first): the inner side of the boundary patch of radius `ρ` around `y`. -/
def halfBox (y : V2) (ρ : ℝ) : Set (Rd 3) := {x | dist (tanPart x) y < ρ ∧ 0 ≤ x 0 ∧ x 0 < ρ}

lemma emb_tanPart (x : Rd 3) : emb (tanPart x) (x 0) = x := by
  ext i; fin_cases i <;> simp [emb, tanPart]

lemma emb_mem_halfBox {y a : V2} {ρ : ℝ} (ha : dist a y < ρ) (hρ : 0 < ρ) :
    emb a 0 ∈ halfBox y ρ := ⟨by simpa using ha, by simp, by simpa using hρ⟩

lemma tanPart_linear : ∃ L : Rd 3 →L[ℝ] V2, ∀ x, L x = tanPart x :=
  ⟨⟨⟨⟨tanPart, fun x y => by ext i; fin_cases i <;> simp [tanPart]⟩,
    fun c x => by ext i; fin_cases i <;> simp [tanPart]⟩, continuous_tanPart⟩, fun _ => rfl⟩

lemma convex_halfBox (y : V2) (ρ : ℝ) : Convex ℝ (halfBox y ρ) := by
  obtain ⟨L, hL⟩ := tanPart_linear
  have h1 : Convex ℝ {x : Rd 3 | dist (tanPart x) y < ρ} := by
    have := (convex_ball y ρ).linear_preimage L.toLinearMap
    convert this using 1; ext x; simp [hL, mem_ball]
  have h2 : Convex ℝ {x : Rd 3 | 0 ≤ x 0} := by
    have := (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 3) : Rd 3 →L[ℝ] ℝ).toLinearMap
    convert this using 1; ext x; simp
  have h3 : Convex ℝ {x : Rd 3 | x 0 < ρ} := by
    have := (convex_Iio ρ).linear_preimage (EuclideanSpace.proj (0 : Fin 3) : Rd 3 →L[ℝ] ℝ).toLinearMap
    convert this using 1; ext x; simp
  have : halfBox y ρ = {x : Rd 3 | dist (tanPart x) y < ρ} ∩ ({x | 0 ≤ x 0} ∩ {x | x 0 < ρ}) := by
    ext x; simp [halfBox]
  rw [this]; exact h1.inter (h2.inter h3)

lemma halfBox_mono {y : V2} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : halfBox y ρ ⊆ halfBox y ρ' :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2.1, hx.2.2.trans_le h⟩

lemma continuous_clmMetric {g : Rd 3 → Rd 3 →L[ℝ] Rd 3} (hg : Continuous g) :
    Continuous (clmMetric g) := by
  refine continuous_pi fun j => continuous_pi fun k => ?_
  simp only [clmMetric, clmToMat]
  exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp (hg.clm_apply continuous_const))

variable {G : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
/-- **Boundary distances in boundary normal coordinates.** For a smooth metric `g` with cometric
`G` and a boundary point `y` with `‖(0, y)‖ < R`, the bnc metric `H` of `exists_bncMetric_of_chart`
can be chosen so that, for every small `ρ`, the boundary distance of `H` on the half box of
radius `ρ` equals the boundary distance of `g` on the image `ψ(halfBox y ρ)` of the half box under
the boundary normal chart `ψ`, between the same boundary points (`ψ` is the identity on the
boundary). -/
theorem exists_chart_bdist {g : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hg : IsCometric g)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) {y : V2}
    (hy : ‖emb y 0‖ < R) :
    ∃ H : V2 → ℝ → (V2 →L[ℝ] V2), IsBncMetric H ∧ ∃ ρ₀ > 0,
      (∀ a : V2, ∀ t : ℝ, dist a y < ρ₀ → |t| < ρ₀ → ∀ u : Ed 3,
        pb hG hR g (emb a t) u u = quadF (bncMat H) (emb a t) u) ∧
      ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ a b : V2, dist a y < ρ → dist b y < ρ →
        bdist (halfBox y ρ) H a b =
          riemDist (bncMap hG hR '' halfBox y ρ) (clmMetric g) (emb a 0) (emb b 0) := by
  obtain ⟨H, hH, ρ₁, hρ₁, hagree⟩ := exists_bncMetric_of_chart hG hR hg hgG hy
  set p := emb y 0
  have hp0 : p 0 = 0 := emb_zero y 0
  obtain ⟨e, hpe, hψe, -, -, -⟩ := exists_boundaryNormalCoordinates hG hR hgG hp0 hy
  set ψ := bncMap hG hR
  -- points where `ψ` is a local diffeomorphism through `e`
  set Inv : Set (Ed 3) := e.source ∩ (fderiv ℝ ψ) ⁻¹' range ((↑) : (Ed 3 ≃L[ℝ] Ed 3) → Ed 3 →L[ℝ] Ed 3)
  have hInv : IsOpen Inv := e.open_source.inter
    (ContinuousLinearEquiv.isOpen.preimage (contDiff_fderiv_bncMap hG hR).continuous)
  have hpInv : p ∈ Inv := ⟨hpe, bncDerivEquiv hG hR hp0 hy.le, ContinuousLinearMap.ext fun w => rfl⟩
  set E : V2 × ℝ → Ed 3 := fun z => emb z.1 z.2
  have hEc : Continuous E := contDiff_emb.continuous
  obtain ⟨r, hr, hrInv⟩ := Metric.isOpen_iff.1 (hInv.preimage hEc) ((y, 0) : V2 × ℝ)
    (by simpa [E] using hpInv)
  refine ⟨H, hH, min r ρ₁, lt_min hr hρ₁, fun a t ha ht => hagree a t (ha.trans_le (min_le_right _ _))
    (ht.trans_le (min_le_right _ _)), fun ρ hρ hρ₀ a b ha hb => ?_⟩
  have hbox : ∀ x ∈ halfBox y ρ, x ∈ Inv ∧ dist (tanPart x) y < ρ₁ ∧ |x 0| < ρ₁ := by
    intro x hx
    have h1 : dist (tanPart x) y < min r ρ₁ := hx.1.trans_le hρ₀
    have h2 : |x 0| < min r ρ₁ := by rw [abs_of_nonneg hx.2.1]; exact hx.2.2.trans_le hρ₀
    refine ⟨?_, h1.trans_le (min_le_right _ _), h2.trans_le (min_le_right _ _)⟩
    have hm : ((tanPart x, x 0) : V2 × ℝ) ∈ ball ((y, 0) : V2 × ℝ) r := by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
    have := hrInv hm
    simpa [E, emb_tanPart] using this
  -- the inverse chart is smooth on an open set containing `ψ(halfBox)`
  set T : Set (Ed 3) := e.target ∩ e.symm ⁻¹' Inv
  have hΨ : ContDiffOn ℝ 1 e.symm T := by
    intro z hz
    obtain ⟨L, hL⟩ := hz.2.2
    have hzs : e.symm z ∈ e.source := hz.2.1
    have hev : (ψ : Ed 3 → Ed 3) =ᶠ[𝓝 (e.symm z)] e :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hzs) hψe
    have hd : HasFDerivAt e (L : Ed 3 →L[ℝ] Ed 3) (e.symm z) := by
      rw [hL]
      exact (((contDiff_bncMap_top hG hR).differentiable (by simp)) _).hasFDerivAt.congr_of_eventuallyEq
        hev.symm
    have hc : ContDiffAt ℝ 1 e (e.symm z) :=
      ((contDiff_bncMap_top hG hR).contDiffAt.of_le (by simp)).congr_of_eventuallyEq hev.symm
    exact (e.contDiffAt_symm hz.1 hd hc).contDiffWithinAt
  have hST : ψ '' halfBox y ρ ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    have hxs : x ∈ e.source := (hbox x hx).1.1
    rw [hψe hxs]
    exact ⟨e.map_source hxs, by simpa [e.left_inv hxs] using (hbox x hx).1⟩
  have hleft : ∀ x ∈ halfBox y ρ, e.symm (ψ x) = x := fun x hx => by
    rw [hψe (hbox x hx).1.1]; exact e.left_inv (hbox x hx).1.1
  have hcg : Continuous (clmMetric g) := continuous_clmMetric hg.smooth.continuous
  have hpa := emb_mem_halfBox ha hρ
  have hpb := emb_mem_halfBox hb hρ
  rw [bdist, riemDist_congr (B := pullbackMetric ψ (clmMetric g)) ?_,
    riemDist_pullback_image hcg ((contDiff_bncMap_top hG hR).of_le (by simp)) hΨ hST hleft hpa hpb,
    bncMap_boundary hG hR _ (emb_zero a 0), bncMap_boundary hG hR _ (emb_zero b 0)]
  intro x hx u
  obtain ⟨-, h1, h2⟩ := hbox x hx
  rw [quadF_pullback_clmMetric, ← emb_tanPart x, ← hagree _ _ h1 h2 u]
  rfl

end Chart

end

end MathlibExt.Analysis.Scattering.BncDistanceTransport3D
