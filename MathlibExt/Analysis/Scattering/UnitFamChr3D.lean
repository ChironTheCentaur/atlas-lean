/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D
public import MathlibExt.Analysis.Scattering.TruncatedSpray3D

/-!
# unitFam for a metric on `E3`: the spray data of `chr G`

RULING_UNITFAM steps 2-4 for the coordinate Christoffel symbols `chr G` of `PolarCapScatChart3D`:

* `chrB G z u w = Σₖ Σᵢⱼ Γᵏᵢⱼ uⁱ wʲ eₖ` (the same map as `ShellGlobalChart3D.chrBil`);
* `koszul_chr`: `DG(z)(v)(v, v) = 2 G z v (chrB G z v v)` for a symmetric, positive `C¹` metric;
* `UnitMetric.of_extension`, `UnitMetric.of_isCoercive` (E1): one constant `c_G` by compactness;
* `UnitMetric`: a `C²` symmetric metric, uniformly coercive with constant `c_G ≤ 1`, equal to the
  Euclidean inner product for `‖z‖ ≥ R₀` (the rest condition);
* `UnitMetric.sprayData`: the truncated spray data (`R = R₀ + 1`, the cut-off `ρ` a smooth bump
  equal to `1` on `[1/4, 4]`, `0` beyond `33/8`);
* `UnitMetric.unitFam_*`: the facts a `GeoLaunchFamily (E3 × E3)` needs, with launches
  `ν = vol|_band`, `γ m t = (φ_t m).1`, `vel m t = (φ_t m).2`: s-finiteness, joint measurability,
  the density bound per time bound, and the coordinate geodesic equation for all time.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnitFamChr3D

open Set Filter Topology Metric Real MeasureTheory
open scoped NNReal ENNReal InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e gmat dg chrL chr isUnit_det_gmat)
open MathlibExt.Analysis.Scattering.TruncatedSpray3D
open MathlibExt.Analysis.Scattering.UnitFamFlow3D

/-- The Christoffel symbols of `G` as a bilinear map (`= ShellGlobalChart3D.chrBil G`). -/
def chrB (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  ∑ k, ∑ i, ∑ j, chr G z k i j •
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).smulRight (e k))

lemma chrB_apply (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z u v : E3) :
    chrB G z u v = ∑ k, ∑ i, ∑ j, (chr G z k i j * u i * v j) • e k := by
  simp only [chrB]
  simp [smul_smul]

lemma sum_smul_e (a : E3) : ∑ i, a i • e i = a := by
  ext l; simp [e, Pi.single_apply]

/-- A bilinear form in coordinates (first slot). -/
lemma bil_coord_left (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (u w : E3) :
    B u w = ∑ i, u i * B (e i) w := by
  conv_lhs => rw [← sum_smul_e u]
  simp [map_sum, smul_eq_mul]

/-- A bilinear form in coordinates. -/
lemma bil_coord (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (u w : E3) :
    B u w = ∑ i, ∑ j, u i * w j * B (e i) (e j) := by
  rw [bil_coord_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← sum_smul_e w]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- A trilinear form in coordinates. -/
lemma tri_coord (B : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) (u v w : E3) :
    B u v w = ∑ k, ∑ i, ∑ j, u k * v i * w j * B (e k) (e i) (e j) := by
  have h : B u = ∑ k, u k • B (e k) := by
    conv_lhs => rw [← sum_smul_e u]
    simp [map_sum]
  rw [h]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bil_coord (B (e k)) v w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- `Γ(v, v) = Σₖ (g⁻¹ Q)ₖ eₖ`, `Q_n = Σ_ab Γ_{n,ab} vᵃ vᵇ`. -/
lemma chrB_eq_mulVec (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z v : E3) :
    chrB G z v v = ∑ k, ((gmat G z)⁻¹.mulVec
      (fun n => ∑ a, ∑ b, chrL G z n a b * v a * v b)) k • e k := by
  rw [chrB_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, chr, Finset.mul_sum, Finset.sum_mul]
  congr 1
  simp only [Fin.sum_univ_three]
  ring

/-- **The Koszul identity for `chr`**: `DG(z)(v)(v, v) = 2 G z v (Γ(v, v))`. -/
theorem koszul_chr {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hpos : ∀ w a, a ≠ 0 → 0 < G w a a)
    (z v : E3) : fderiv ℝ G z v v v = 2 * G z v (chrB G z v v) := by
  set Q : Fin 3 → ℝ := fun n => ∑ a, ∑ b, chrL G z n a b * v a * v b with hQ
  set A := gmat G z
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_gmat hpos z)
  have hR : G z v (chrB G z v v) = ∑ l, v l * Q l := by
    rw [chrB_eq_mulVec]
    simp only [map_sum, map_smul, smul_eq_mul]
    have h1 : ∀ k, G z v (e k) = ∑ l, v l * A l k := fun k => by
      rw [bil_coord_left]; rfl
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : (A.mulVec (A⁻¹.mulVec Q)) l = Q l := by
      rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    rw [← h2]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, hQ]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdg : ∀ k i j, fderiv ℝ G z (e k) (e i) (e j) = dg G z k i j := fun _ _ _ => rfl
  rw [hR, tri_coord]
  simp only [hdg, hQ, chrL, Fin.sum_univ_three]
  ring

/-- **A metric for the unit family**: `C²`, symmetric, uniformly coercive (`c_G ≤ 1`), Euclidean
for `‖z‖ ≥ R₀`. -/
structure UnitMetric (G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (R₀ cG : ℝ) : Prop where
  smooth : ContDiff ℝ 2 G
  symm : ∀ x u w, G x u w = G x w u
  cG_pos : 0 < cG
  cG_le_one : cG ≤ 1
  coercive : ∀ x v, cG * ‖v‖ ^ 2 ≤ G x v v
  rest : ∀ x, R₀ ≤ ‖x‖ → ∀ u w, G x u w = ⟪u, w⟫_ℝ

/-- **E1: one coercivity constant** from pointwise positivity and a Euclidean rest (compactness of
`closedBall 0 (max R₀ 0) × sphere 0 1`, then `min · 1`). -/
theorem exists_cG_of_pos {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ : ℝ} (hc : Continuous G)
    (hpos : ∀ x v, v ≠ 0 → 0 < G x v v)
    (hrest : ∀ x, R₀ ≤ ‖x‖ → ∀ u w, G x u w = ⟪u, w⟫_ℝ) :
    ∃ cG, 0 < cG ∧ cG ≤ 1 ∧ ∀ x v, cG * ‖v‖ ^ 2 ≤ G x v v := by
  set K : Set (E3 × E3) := closedBall 0 (max R₀ 0) ×ˢ sphere 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne : K.Nonempty := ⟨(0, EuclideanSpace.single 0 1), by
    simp [K]⟩
  have hf : Continuous fun p : E3 × E3 => G p.1 p.2 p.2 := by
    have h1 : Continuous fun p : E3 × E3 => G p.1 := hc.comp continuous_fst
    exact (h1.clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  have hp₀2 : p₀.2 ≠ 0 := by
    intro h; have := hp₀.2; simp [h] at this
  set c₁ := G p₀.1 p₀.2 p₀.2
  have hc₁ : 0 < c₁ := hpos _ _ hp₀2
  refine ⟨min c₁ 1, lt_min hc₁ one_pos, min_le_right _ _, fun x v => ?_⟩
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  by_cases hx : ‖x‖ ≤ max R₀ 0
  · -- scale to the unit sphere
    set u : E3 := ‖v‖⁻¹ • v
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : (x, u) ∈ K := ⟨by simpa using hx, by
      simp [u, norm_smul, hnv.ne']⟩
    have h1 : c₁ ≤ G x u u := hmin hu
    have h2 : G x v v = ‖v‖ ^ 2 * G x u u := by
      have hv' : v = ‖v‖ • u := by simp [u, smul_smul, hnv.ne']
      conv_lhs => rw [hv']
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h2]
    calc min c₁ 1 * ‖v‖ ^ 2 ≤ c₁ * ‖v‖ ^ 2 := by gcongr; exact min_le_left _ _
      _ ≤ ‖v‖ ^ 2 * G x u u := by nlinarith [sq_nonneg ‖v‖]
  · push Not at hx
    rw [hrest x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx)), real_inner_self_eq_norm_sq]
    calc min c₁ 1 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by gcongr; exact min_le_right _ _
      _ = ‖v‖ ^ 2 := one_mul _

/-- **E1, packaged** (`UnitMetric.of_extension` of REVIEW_1800_SECOND): a `C²` symmetric metric,
positive definite at each point and Euclidean for `‖z‖ ≥ R₀`, is a `UnitMetric` for some `c_G`.
For the convex extension of `exists_convex_extension_full` use `R₀ := R - 1` (the extension is
Euclidean only from `R - 1`, not from the end theorem's `R₀`). -/
theorem UnitMetric.of_extension {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ : ℝ} (hsm : ContDiff ℝ 2 G)
    (hsymm : ∀ x u w, G x u w = G x w u) (hpos : ∀ x v, v ≠ 0 → 0 < G x v v)
    (hrest : ∀ x, R₀ ≤ ‖x‖ → ∀ u w, G x u w = ⟪u, w⟫_ℝ) : ∃ cG, UnitMetric G R₀ cG := by
  obtain ⟨cG, h0, h1, hco⟩ := exists_cG_of_pos hsm.continuous hpos hrest
  exact ⟨cG, ⟨hsm, hsymm, h0, h1, hco, hrest⟩⟩

/-- The same from pointwise `IsCoercive` (the form of `ThinCapDefs3D.SmoothMetric.coercive`). -/
theorem UnitMetric.of_isCoercive {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ : ℝ} (hsm : ContDiff ℝ 2 G)
    (hsymm : ∀ x u w, G x u w = G x w u) (hco : ∀ x, IsCoercive (G x))
    (hrest : ∀ x, R₀ ≤ ‖x‖ → ∀ u w, G x u w = ⟪u, w⟫_ℝ) : ∃ cG, UnitMetric G R₀ cG := by
  refine UnitMetric.of_extension hsm hsymm (fun x v hv => ?_) hrest
  obtain ⟨C, hC, hCu⟩ := hco x
  have := hCu v
  have : 0 < C * ‖v‖ * ‖v‖ := by have := norm_pos_iff.2 hv; positivity
  linarith

namespace UnitMetric

variable {G : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {R₀ cG : ℝ} (hG : UnitMetric G R₀ cG)
include hG

lemma pos : ∀ w a, a ≠ 0 → 0 < G w a a := fun w a ha => by
  have := hG.coercive w a
  have : 0 < cG * ‖a‖ ^ 2 := mul_pos hG.cG_pos (by positivity)
  linarith

/-- The metric is constant (Euclidean) on the open set `‖z‖ > R₀`, so its derivative vanishes
there, and so does `chr`. -/
lemma chrB_eq_zero {x : E3} (hx : R₀ + 1 ≤ ‖x‖) : chrB G x = 0 := by
  have hev : G =ᶠ[𝓝 x] fun _ => innerSL ℝ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show R₀ < ‖x‖ by linarith)] with y hy
    ext u w; rw [hG.rest y hy.le]; rfl
  have hd : fderiv ℝ G x = 0 := by rw [hev.fderiv_eq]; simp
  have : ∀ k i j, chr G x k i j = 0 := fun k i j => by
    simp [chr, chrL, dg, hd]
  ext u w : 2
  rw [chrB_apply]
  simp [this]

/-- **The spray data of `chr G`.** -/
def sprayData : SprayData E3 where
  G := G
  Γ := chrB G
  ρ := cutBump
  R := R₀ + 1
  cG := cG
  contDiff_G := hG.smooth.of_le (by norm_num)
  contDiff_Γ := by
    unfold chrB
    refine ContDiff.sum fun k _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.comp
      (PolarCapScatChart3D.contDiff_chr (n := 1) hG.smooth hG.pos k i j)
  contDiff_ρ := cutBump.contDiff
  symm := hG.symm
  cG_pos := hG.cG_pos
  cG_le_one := hG.cG_le_one
  coercive := hG.coercive
  rest_G x hx := hG.rest x (by linarith)
  rest_Γ x hx := hG.chrB_eq_zero hx
  koszul := koszul_chr hG.pos
  ρ_one _ hs := cutBump_one hs
  ρ_zero _ hs := cutBump_zero hs

/-! ## The unit family's facts (the `GeoLaunchFamily (E3 × E3)` fields) -/

/-- The launch measure: Lebesgue on the band `1/4 ≤ G x v v ≤ 4`. -/
def ν : Measure (E3 × E3) := (volume.prod volume).restrict hG.sprayData.band

/-- The curves: positions of the flow. -/
def γ (m : E3 × E3) (t : ℝ) : E3 := (hG.sprayData.sflow t m).1
/-- Their velocities. -/
def vel (m : E3 × E3) (t : ℝ) : E3 := (hG.sprayData.sflow t m).2

lemma sFinite_ν : SFinite hG.ν := by unfold ν; infer_instance

lemma measurable_γ : Measurable fun p : (E3 × E3) × ℝ => hG.γ p.1 p.2 := by
  have h := (hG.sprayData.measurable_sflow (E := E3)).comp measurable_swap
  exact measurable_fst.comp h

lemma measurable_vel : Measurable fun p : (E3 × E3) × ℝ => hG.vel p.1 p.2 := by
  have h := (hG.sprayData.measurable_sflow (E := E3)).comp measurable_swap
  exact measurable_snd.comp h

/-- **The density field** (RULING_UNITFAM step 4). -/
theorem density (T : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t, |t| ≤ T →
    hG.ν.map (fun m => hG.γ m t) ≤ C • volume :=
  hG.sprayData.density volume T

/-- **Geodesic equation on the band, for all time** (RULING_UNITFAM step 3), in the coordinate
form of `ShellGlobalChart3D.IsGGeodesicOn`. -/
theorem geodesic {m : E3 × E3} (hm : m ∈ hG.sprayData.band) (t : ℝ) :
    HasDerivAt (hG.γ m) (hG.vel m t) t ∧
      HasDerivAt (hG.vel m) (WithLp.toLp 2 fun k =>
        -∑ i, ∑ j, chr G (hG.γ m t) k i j * hG.vel m t i * hG.vel m t j) t := by
  obtain ⟨h1, h2⟩ := hG.sprayData.geodesic_of_mem_band hm t
  refine ⟨h1, h2.congr_deriv ?_⟩
  ext k
  change -(chrB G _ _ _) k = _
  rw [chrB_apply]
  simp [e, Pi.single_apply, γ, vel, sprayData]

/-- **Unit speed**: the energy is conserved, so a launch with `G x v v = 1` stays unit-speed. -/
theorem energy_const (m : E3 × E3) (t : ℝ) :
    G (hG.γ m t) (hG.vel m t) (hG.vel m t) = G m.1 m.2 m.2 :=
  hG.sprayData.energy_const m t

/-- The flow at time `t` is a bijection of `E3 × E3` (inverse: time `-t`). -/
theorem bijective_flow (t : ℝ) : Function.Bijective (hG.sprayData.sflow t) :=
  hG.sprayData.isGlobalFlow_sflow.bijective hG.sprayData.spray_lipschitz t

/-- The flow at time `t` is Lipschitz with constant `exp (K |t|)`. -/
theorem lipschitz_flow (t : ℝ) :
    LipschitzWith (expK hG.sprayData.sprayK t) (hG.sprayData.sflow t) :=
  hG.sprayData.isGlobalFlow_sflow.lipschitzWith hG.sprayData.spray_lipschitz t

/-- The band is invariant. -/
theorem mapsTo_band (t : ℝ) : MapsTo (hG.sprayData.sflow t) hG.sprayData.band hG.sprayData.band :=
  hG.sprayData.mapsTo_band t

end UnitMetric

end MathlibExt.Analysis.Scattering.UnitFamChr3D
