/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnitFamFlow3D
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# unitFam steps 2-4: the truncated geodesic spray, its flow, the band, the density

RULING_UNITFAM steps 2, 3, 4. A metric `G` and a bilinear field `Γ` on a finite-dimensional real
inner product space `E` (`E3` in the application, `Γ = chrBil G`) with

* `G`, `Γ` of class `C¹`, `G x` symmetric, `c_G ‖v‖² ≤ G x v v` (`0 < c_G ≤ 1`);
* `G x = ⟪·,·⟫`, `Γ x = 0` for `‖x‖ ≥ R` (the rest condition `hrest`);
* the **Koszul identity** `DG(x)(v)(v, v) = 2 G x v (Γ x v v)` (what Levi-Civita gives);

and a `C¹` cut-off `ρ` with `ρ = 1` on `[1/4, 4]` and `ρ = 0` on `[8, ∞)`. The truncated spray
`X̃(x, v) = ρ(G x v v) • (v, -Γ x v v)` is

* **globally Lipschitz and bounded** (`spray_lipschitz`, `spray_bounded`): it is `C¹` and splits
  into a compactly supported part and the `x`-independent `ρ(‖v‖²) • (v, 0)`;
* so it has a **global flow** `sflow` (`UnitFamFlow3D.exists_isGlobalFlow`);
* the **energy** `G x v v` is constant along it (`energy_const`, step 3), so the **band**
  `1/4 ≤ G x v v ≤ 4` is invariant (`mapsTo_band`) and on it the flow is the **true geodesic flow**
  (`geodesic_of_mem_band`: `ẋ = v`, `v̇ = -Γ x v v`);
* the **launch-time density** of `ν = vol|_band` is at most
  `imageConst · exp (K |t|) ^ (2 dim E) · vol (closedBall 0 r_G)`, `r_G = √(4 / c_G)`
  (`map_fst_sflow_le`, step 4; no Liouville).

`K` and `C` (Lipschitz and sup bounds) are the chosen constants `sprayK`, `sprayC`; `c_G`, `R` and
`ρ` are explicit inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TruncatedSpray3D

open Set Filter Topology Metric Real MeasureTheory
open scoped NNReal ENNReal InnerProductSpace
open MathlibExt.Analysis.Scattering.UnitFamFlow3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The data of the truncated spray.** -/
structure SprayData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The metric. -/
  G : E → E →L[ℝ] E →L[ℝ] ℝ
  /-- The Christoffel field `Γ(x)(u, w)`. -/
  Γ : E → E →L[ℝ] E →L[ℝ] E
  /-- The cut-off. -/
  ρ : ℝ → ℝ
  /-- Radius beyond which the metric is Euclidean. -/
  R : ℝ
  /-- Uniform coercivity constant. -/
  cG : ℝ
  contDiff_G : ContDiff ℝ 1 G
  contDiff_Γ : ContDiff ℝ 1 Γ
  contDiff_ρ : ContDiff ℝ 1 ρ
  symm : ∀ x u w, G x u w = G x w u
  cG_pos : 0 < cG
  cG_le_one : cG ≤ 1
  coercive : ∀ x v, cG * ‖v‖ ^ 2 ≤ G x v v
  rest_G : ∀ x, R ≤ ‖x‖ → ∀ u w, G x u w = ⟪u, w⟫_ℝ
  rest_Γ : ∀ x, R ≤ ‖x‖ → Γ x = 0
  koszul : ∀ x v, fderiv ℝ G x v v v = 2 * G x v (Γ x v v)
  ρ_one : ∀ s ∈ Icc (1 / 4 : ℝ) 4, ρ s = 1
  ρ_zero : ∀ s, 8 ≤ s → ρ s = 0

/-- The cut-off: a smooth bump, `1` on `[1/4, 4]` (= `closedBall (17/8) (15/8)`), `0` off
`(1/8, 33/8)`. -/
def cutBump : ContDiffBump (17 / 8 : ℝ) := ⟨15 / 8, 2, by norm_num, by norm_num⟩

lemma cutBump_one {s : ℝ} (hs : s ∈ Icc (1 / 4 : ℝ) 4) : cutBump s = 1 :=
  cutBump.one_of_mem_closedBall (by
    rw [Real.closedBall_eq_Icc]; simp only [cutBump]; constructor <;> linarith [hs.1, hs.2])

lemma cutBump_zero {s : ℝ} (hs : 8 ≤ s) : cutBump s = 0 :=
  cutBump.zero_of_le_dist (by
    simp only [cutBump, Real.dist_eq]; rw [abs_of_nonneg (by linarith)]; linarith)

namespace SprayData

variable (D : SprayData E)

/-- **The truncated spray** `X̃(x, v) = ρ(G x v v) • (v, -Γ x v v)`. -/
def spray (p : E × E) : E × E :=
  D.ρ (D.G p.1 p.2 p.2) • (p.2, -D.Γ p.1 p.2 p.2)

/-- Its far field `ρ(‖v‖²) • (v, 0)`, equal to it where `‖x‖ ≥ R`. -/
def sprayInf (v : E) : E × E := D.ρ ⟪v, v⟫_ℝ • (v, 0)

omit [FiniteDimensional ℝ E] in
lemma contDiff_energy : ContDiff ℝ 1 fun p : E × E => D.G p.1 p.2 p.2 :=
  ((D.contDiff_G.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd

omit [FiniteDimensional ℝ E] in
lemma contDiff_spray : ContDiff ℝ 1 D.spray :=
  (D.contDiff_ρ.comp D.contDiff_energy).smul
    (contDiff_snd.prodMk
      (((D.contDiff_Γ.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg)

omit [FiniteDimensional ℝ E] in
lemma contDiff_sprayInf : ContDiff ℝ 1 D.sprayInf :=
  (D.contDiff_ρ.comp (contDiff_id.inner ℝ contDiff_id)).smul (contDiff_id.prodMk contDiff_const)

/-- The velocity radius beyond which the spray vanishes: `√(8 / c_G)`. -/
def rOut : ℝ := Real.sqrt (8 / D.cG)

omit [FiniteDimensional ℝ E] in
lemma eight_le_of_rOut_le {v : E} (hv : D.rOut ≤ ‖v‖) : 8 ≤ ‖v‖ ^ 2 * D.cG := by
  have h0 : (0 : ℝ) ≤ 8 / D.cG := by have := D.cG_pos; positivity
  have h1 : Real.sqrt (8 / D.cG) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  rw [Real.sq_sqrt h0, div_le_iff₀ D.cG_pos] at h1
  exact h1

omit [FiniteDimensional ℝ E] in
lemma spray_eq_zero_of_rOut_le {p : E × E} (hv : D.rOut ≤ ‖p.2‖) : D.spray p = 0 := by
  have h8 := D.eight_le_of_rOut_le hv
  have := D.coercive p.1 p.2
  simp [spray, D.ρ_zero _ (by nlinarith)]

omit [FiniteDimensional ℝ E] in
lemma sprayInf_eq_zero_of_rOut_le {v : E} (hv : D.rOut ≤ ‖v‖) : D.sprayInf v = 0 := by
  have h8 := D.eight_le_of_rOut_le hv
  have : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hc := D.cG_le_one
  simp only [sprayInf, this]
  rw [D.ρ_zero _ (by nlinarith [sq_nonneg ‖v‖]), zero_smul]

omit [FiniteDimensional ℝ E] in
lemma spray_eq_sprayInf {p : E × E} (hx : D.R ≤ ‖p.1‖) : D.spray p = D.sprayInf p.2 := by
  simp [spray, sprayInf, D.rest_G _ hx, D.rest_Γ _ hx]

lemma hasCompactSupport_sprayInf : HasCompactSupport D.sprayInf :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) D.rOut) fun v hv => by
    refine D.sprayInf_eq_zero_of_rOut_le ?_
    simp only [mem_closedBall, dist_zero_right, not_le] at hv; exact hv.le

lemma hasCompactSupport_core :
    HasCompactSupport fun p : E × E => D.spray p - D.sprayInf p.2 :=
  HasCompactSupport.intro ((isCompact_closedBall (0 : E) D.R).prod
    (isCompact_closedBall (0 : E) D.rOut)) fun p hp => by
    simp only [mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
    rcases hp with h | h
    · rw [D.spray_eq_sprayInf h.le, sub_self]
    · rw [D.spray_eq_zero_of_rOut_le h.le, D.sprayInf_eq_zero_of_rOut_le h.le, sub_self]

/-- **The truncated spray is globally Lipschitz** (RULING_UNITFAM step 2). -/
theorem exists_spray_lipschitz : ∃ K : ℝ≥0, LipschitzWith K D.spray := by
  obtain ⟨K₁, h₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport D.hasCompactSupport_core
    (D.contDiff_spray.sub (D.contDiff_sprayInf.comp contDiff_snd)) one_ne_zero
  obtain ⟨K₂, h₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport D.hasCompactSupport_sprayInf
    D.contDiff_sprayInf one_ne_zero
  have h := h₁.add (h₂.comp LipschitzWith.prod_snd)
  exact ⟨_, by simpa [Function.comp_def] using h⟩

/-- **The truncated spray is bounded.** -/
theorem exists_spray_bounded : ∃ C : ℝ≥0, ∀ p, ‖D.spray p‖ ≤ C := by
  obtain ⟨C₁, h₁⟩ := (D.contDiff_spray.sub (D.contDiff_sprayInf.comp contDiff_snd)).continuous
    |>.bounded_above_of_compact_support D.hasCompactSupport_core
  obtain ⟨C₂, h₂⟩ := D.contDiff_sprayInf.continuous.bounded_above_of_compact_support
    D.hasCompactSupport_sprayInf
  refine ⟨⟨max (C₁ + C₂) 0, le_max_right _ _⟩, fun p => ?_⟩
  have h1 := h₁ p; have h2 := h₂ p.2
  simp only [Function.comp_apply] at h1
  calc ‖D.spray p‖ = ‖(D.spray p - D.sprayInf p.2) + D.sprayInf p.2‖ := by rw [sub_add_cancel]
    _ ≤ C₁ + C₂ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ _ := le_max_left _ _

/-- The Lipschitz constant of the spray (chosen). -/
def sprayK : ℝ≥0 := D.exists_spray_lipschitz.choose
/-- The sup bound of the spray (chosen). -/
def sprayC : ℝ≥0 := D.exists_spray_bounded.choose

lemma spray_lipschitz : LipschitzWith D.sprayK D.spray := D.exists_spray_lipschitz.choose_spec
lemma spray_bounded (p : E × E) : ‖D.spray p‖ ≤ D.sprayC := D.exists_spray_bounded.choose_spec p

/-- **The global flow of the truncated spray.** -/
def sflow : ℝ → E × E → E × E := flow D.spray_lipschitz D.spray_bounded

theorem isGlobalFlow_sflow : IsGlobalFlow D.spray D.sflow :=
  isGlobalFlow_flow D.spray_lipschitz D.spray_bounded

/-! ## Step 3: energy conservation and the band -/

/-- The energy `G x v v`. -/
def energy (p : E × E) : ℝ := D.G p.1 p.2 p.2

lemma hasDerivAt_fst_sflow (p : E × E) (t : ℝ) :
    HasDerivAt (fun s => (D.sflow s p).1) (D.spray (D.sflow t p)).1 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
    (D.isGlobalFlow_sflow.hasDerivAt p t)

lemma hasDerivAt_snd_sflow (p : E × E) (t : ℝ) :
    HasDerivAt (fun s => (D.sflow s p).2) (D.spray (D.sflow t p)).2 t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
    (D.isGlobalFlow_sflow.hasDerivAt p t)

/-- The energy has derivative `0` along the flow (Koszul + symmetry). -/
lemma hasDerivAt_energy (p : E × E) (t : ℝ) :
    HasDerivAt (fun s => D.energy (D.sflow s p)) 0 t := by
  have hx := D.hasDerivAt_fst_sflow p t
  have hv := D.hasDerivAt_snd_sflow p t
  have hGx : HasDerivAt (fun s => D.G (D.sflow s p).1)
      (fderiv ℝ D.G (D.sflow t p).1 (D.spray (D.sflow t p)).1) t := by
    simpa [Function.comp_def] using
      ((D.contDiff_G.differentiable one_ne_zero) (D.sflow t p).1).hasFDerivAt.comp_hasDerivAt t hx
  have h := (hGx.clm_apply hv).clm_apply hv
  have hf : (fun s => D.energy (D.sflow s p)) =
      fun y => D.G (D.sflow y p).1 (D.sflow y p).2 (D.sflow y p).2 := rfl
  rw [hf]
  convert h using 1
  obtain ⟨x, v⟩ := D.sflow t p
  have e1 : (D.spray (x, v)).1 = D.ρ (D.G x v v) • v := rfl
  have e2 : (D.spray (x, v)).2 = D.ρ (D.G x v v) • -D.Γ x v v := rfl
  rw [e1, e2]
  simp only [map_smul, map_neg, add_apply, smul_apply,
    neg_apply, smul_eq_mul]
  rw [D.koszul, D.symm x (D.Γ x v v) v]
  ring

/-- **Energy conservation** (RULING_UNITFAM step 3). -/
theorem energy_const (p : E × E) (t : ℝ) : D.energy (D.sflow t p) = D.energy p := by
  have h := is_const_of_deriv_eq_zero (f := fun s => D.energy (D.sflow s p))
    (fun s => (D.hasDerivAt_energy p s).differentiableAt) (fun s => (D.hasDerivAt_energy p s).deriv)
    t 0
  simpa [D.isGlobalFlow_sflow.zero] using h

/-- **The band** `1/4 ≤ G x v v ≤ 4`. -/
def band : Set (E × E) := {p | D.energy p ∈ Icc (1 / 4 : ℝ) 4}

lemma mapsTo_band (t : ℝ) : MapsTo (D.sflow t) D.band D.band := fun p hp => by
  simpa [band, D.energy_const] using hp

omit [FiniteDimensional ℝ E] in
lemma isClosed_band : IsClosed D.band :=
  isClosed_Icc.preimage D.contDiff_energy.continuous

lemma measurableSet_band [MeasurableSpace E] [BorelSpace E] : MeasurableSet D.band :=
  D.isClosed_band.measurableSet

/-- The velocity radius of the band: `√(4 / c_G)`. -/
def rBand : ℝ := Real.sqrt (4 / D.cG)

omit [FiniteDimensional ℝ E] in
lemma norm_snd_le_of_mem_band {p : E × E} (hp : p ∈ D.band) : ‖p.2‖ ≤ D.rBand := by
  have h1 := D.coercive p.1 p.2
  have h2 : D.G p.1 p.2 p.2 ≤ 4 := hp.2
  rw [rBand, Real.le_sqrt (norm_nonneg _) (by have := D.cG_pos; positivity), le_div_iff₀ D.cG_pos]
  linarith

/-- **On the band the flow is the true geodesic flow**: `ẋ = v`, `v̇ = -Γ x v v`, for all time. -/
theorem geodesic_of_mem_band {p : E × E} (hp : p ∈ D.band) (t : ℝ) :
    HasDerivAt (fun s => (D.sflow s p).1) (D.sflow t p).2 t ∧
      HasDerivAt (fun s => (D.sflow s p).2)
        (-D.Γ (D.sflow t p).1 (D.sflow t p).2 (D.sflow t p).2) t := by
  have hb := D.mapsTo_band t hp
  have hρ : D.ρ (D.G (D.sflow t p).1 (D.sflow t p).2 (D.sflow t p).2) = 1 := D.ρ_one _ hb
  have h1 := D.hasDerivAt_fst_sflow p t
  have h2 := D.hasDerivAt_snd_sflow p t
  simp only [spray, hρ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-! ## Step 4: the launch-time density -/

/-- **The density bound** (RULING_UNITFAM step 4): for `ν = (μ × μ)|_band` and any add-Haar `μ`,
the position at time `t` has density `≤ imageConst · exp (K |t|) ^ d · μ (closedBall 0 r_G)`. -/
theorem map_fst_sflow_le [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [SFinite μ] (t : ℝ) :
    ((μ.prod μ).restrict D.band).map (fun p => (D.sflow t p).1) ≤
      ((imageConst (E × E) : ℝ≥0∞) * (expK D.sprayK t : ℝ≥0∞) ^ Module.finrank ℝ (E × E) *
        μ (Metric.closedBall 0 D.rBand)) • μ :=
  map_fst_flow_le μ D.spray_lipschitz D.isGlobalFlow_sflow D.mapsTo_band
    (fun _ hp => D.norm_snd_le_of_mem_band hp) t

/-- The density bound uniformly for `|t| ≤ T` (the `GeoLaunchFamily.density` shape). -/
theorem density [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [SFinite μ] (T : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t, |t| ≤ T →
      ((μ.prod μ).restrict D.band).map (fun p => (D.sflow t p).1) ≤ C • μ := by
  refine ⟨(imageConst (E × E) : ℝ≥0∞) * (expK D.sprayK T : ℝ≥0∞) ^ Module.finrank ℝ (E × E) *
    μ (Metric.closedBall 0 D.rBand), ?_, fun t ht => (D.map_fst_sflow_le μ t).trans ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ?_)
      (isCompact_closedBall _ _).measure_lt_top.ne
    exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  · gcongr
    exact_mod_cast expK_mono D.sprayK ht

/-- `sflow` is jointly measurable. -/
theorem measurable_sflow [MeasurableSpace E] [BorelSpace E] :
    Measurable fun q : ℝ × (E × E) => D.sflow q.1 q.2 :=
  D.isGlobalFlow_sflow.measurable_uncurry D.spray_lipschitz D.spray_bounded

end SprayData

end MathlibExt.Analysis.Scattering.TruncatedSpray3D
