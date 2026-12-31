/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensBoundaryGauge3D
public import MathlibExt.Analysis.Scattering.LocalGeodesicPullback3D
public import MathlibExt.Analysis.Scattering.LensJetFlat3D
public import MathlibExt.Analysis.Calculus.FlatGlue

/-!
# The cut-off metric of the first gauge and `boundary_gauge` (`BR-NL` piece `A1-W`, W3b-W4)

`ψ₀ = E₂ ∘ E₁⁻¹` (`LensFirstGauge3D`) is defined only on a collar of `S_R`, while the jet rung
`LensJetFlat3D.jetsFromLens` asks for a metric smooth on a neighbourhood of the CLOSED ball. So:

* **W3b** `cutMetric D c = g₁ + χ • (ψ₀^* g₂ - g₁)`, `χ(z) = 0` for `‖z‖ ≤ R - 3c/4`, `χ(z) = 1`
  for `‖z‖ ≥ R - c/4`: smooth on `U = source ∪ ball (R - 3c/4) ⊇ closedBall R`, symmetric,
  coercive on the closed ball, `= ψ₀^* g₂` near `S_R`, in the `g₁`-normal gauge there, `= g₁` on
  `S_R`; and `S_R` is strictly convex for it (`boundaryStrictlyConvex_cutMetric`): the
  `ψ₀^* g₂`-acceleration `a` of a tangent geodesic and the `g₂`-acceleration
  `a₂ = D²ψ₀(v, v) + Dψ₀ a` satisfy `‖v‖² + ⟪z, a₂⟫ = μ (‖v‖² + ⟪z, a⟫)`,
  `μ = ⟪z, Dψ₀ z⟫ / R² > 0` (`fderiv_fderiv_tangent`: `D²ψ₀(v, v) = ‖v‖²/R² (Dψ₀ z - z)`).
* **W3c** `sameLensCovectorShort_cutMetric`: short `g₁`-chords have `cutMetric`-partners: the
  `g₂`-partner `η` stays in a thin collar, where `Φ = E₁ ∘ E₂⁻¹` inverts `ψ₀`, and `Φ ∘ η` is a
  `cutMetric`-geodesic by `LocalGeodesicPullback3D.comp_local` with the same ends and covectors.
* **W4** `boundary_gauge_of_pairHyp`: the jets of `cutMetric` on `S_R` are those of `g₁`
  (`jetsFromLens` with `N₁ = normalField g₁ R`), so it glues with `g₁` to a `C^∞` metric
  (`contDiff_glue_norm_le`), which is the carried metric of `ψ₀` near `S_R`: `GoodFirstGauge`.

Standard (Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021), §2); no novelty claimed.
-/

set_option autoImplicit false

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensCutoffMetric3D

open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.LevelNormalField3D
open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.LensBoundaryGauge3D
open MathlibExt.Analysis.Scattering.LocalGeodesicPullback3D
open MathlibExt.Analysis.Scattering.LensJetFlat3D
open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D (contDiffOn_pull_of_contDiffOn)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The cut-off function -/

/-- `χ(z) = s((‖z‖² - a)/(b - a))` for the smooth transition `s`: `0` for `‖z‖² ≤ a`, `1` for
`‖z‖² ≥ b`. -/
def cutoff (a b : ℝ) (z : E3) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - a) / (b - a))

theorem contDiff_cutoff (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem cutoff_nonneg (a b : ℝ) (z : E3) : 0 ≤ cutoff a b z := Real.smoothTransition.nonneg _

theorem cutoff_le_one (a b : ℝ) (z : E3) : cutoff a b z ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_zero {a b : ℝ} (hab : a < b) {z : E3} (h : ‖z‖ ^ 2 ≤ a) : cutoff a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cutoff_eq_one {a b : ℝ} (hab : a < b) {z : E3} (h : b ≤ ‖z‖ ^ 2) : cutoff a b z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-! ## Coercivity from continuity on the closed ball -/

/-- A field of forms continuous on the closed ball and positive definite there is uniformly
coercive there (`exists_coerciveOnBall` with `ContinuousOn`). -/
theorem exists_coerciveOnBall_of_continuousOn {g : Form3D} {R : ℝ}
    (hg : ContinuousOn g (closedBall 0 R))
    (hm : ∀ z : E3, ‖z‖ ≤ R → ∀ v : E3, v ≠ 0 → 0 < g z v v) : ∃ c₀, CoerciveOnBall g c₀ R := by
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    exact absurd ((norm_nonneg z).trans hz) (not_le.2 hR)
  set K : Set (E3 × E3) := closedBall (0 : E3) R ×ˢ sphere (0 : E3) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKn : K.Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 zero_le_one
    exact ⟨(0, v), by simpa using hR, hv⟩
  have hf : ContinuousOn (fun q : E3 × E3 => g q.1 q.2 q.2) K := by
    have h1 : ContinuousOn (fun q : E3 × E3 => g q.1) K :=
      hg.comp continuousOn_fst fun q hq => hq.1
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn hKn hf
  have hq₀1 : ‖q₀.2‖ = 1 := by simpa using hq₀.2
  have hq₀R : ‖q₀.1‖ ≤ R := by simpa using hq₀.1
  have hpos : 0 < g q₀.1 q₀.2 q₀.2 :=
    hm _ hq₀R _ (by intro h; rw [h, norm_zero] at hq₀1; exact zero_ne_one hq₀1)
  refine ⟨g q₀.1 q₀.2 q₀.2, hpos, fun z hz v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hs : (z, ‖v‖⁻¹ • v) ∈ K := ⟨by simpa using hz, by simp [norm_smul, hn.ne']⟩
  have hle : g q₀.1 q₀.2 q₀.2 ≤ g z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hs
  simp only [map_smul, smul_apply, smul_eq_mul] at hle
  have e : g z v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * g z v v)) := by field_simp
  rw [e]; nlinarith [sq_nonneg ‖v‖]

/-- Injective endomorphisms of `ℝ³` are onto. -/
theorem surj_of_injective {L : E3 →L[ℝ] E3} (h : Function.Injective L) (w : E3) :
    ∃ u, L u = w :=
  (LinearMap.injective_iff_surjective (f := (L : E3 →ₗ[ℝ] E3))).1 h w

end MathlibExt.Analysis.Scattering.LensCutoffMetric3D

namespace MathlibExt.Analysis.Scattering.LensFirstGauge3D.GaugeData

open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.LevelNormalField3D
open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.LensBoundaryGauge3D
open MathlibExt.Analysis.Scattering.LocalGeodesicPullback3D
open MathlibExt.Analysis.Scattering.LensJetFlat3D
open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D (contDiffOn_pull_of_contDiffOn)

open MathlibExt.Analysis.Scattering.LensCutoffMetric3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Shortcut instances (as in `NonlinearGaugeStep3D`): synthesis on `E3 →L E3 →L ℝ` fails without. -/
local instance instNACGBilin3 : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
local instance instNSBilin3 : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance

variable {g₁ g₂ : Metric3} {R : ℝ} (D : GaugeData g₁ g₂ R)

/-! ## `E₂` on the sphere (the `E₁` facts of `LensFirstGauge3D`, for `E₂`) -/

theorem sphere_mem_source₂ {p : E3} (hp : ‖p‖ = R) : p ∈ D.e₂.source := by
  rw [D.e₂_source]; exact mem_annulus_of_sphere (R := R) D.tube₂.pos hp

theorem e₂_sphere {p : E3} (hp : ‖p‖ = R) : D.e₂ p = p := by
  rw [D.e₂_eq (D.sphere_mem_source₂ hp)]
  exact normalExp_of_mem_sphere D.set₂ (by simpa using hp)

theorem sphere_mem_target₂ {p : E3} (hp : ‖p‖ = R) : p ∈ D.e₂.target := by
  have := D.e₂.map_source (D.sphere_mem_source₂ hp); rwa [D.e₂_sphere hp] at this

theorem e₂_symm_sphere {p : E3} (hp : ‖p‖ = R) : D.e₂.symm p = p := by
  have := D.e₂.left_inv (D.sphere_mem_source₂ hp); rwa [D.e₂_sphere hp] at this

/-- `E₂⁻¹` keeps the closed ball side. -/
theorem norm_e₂_symm_le {x : E3} (hx : x ∈ D.e₂.target) (hxR : ‖x‖ ≤ R) :
    ‖D.e₂.symm x‖ ≤ R := by
  by_contra h
  push Not at h
  have hy : D.e₂.symm x ∈ annulus R D.η₂ := by rw [← D.e₂_source]; exact D.e₂.map_target hx
  have hout : R < ‖D.E₂ (D.e₂.symm x)‖ := D.tube₂.outside _ hy h
  have hE : D.E₂ (D.e₂.symm x) = x := by
    rw [← D.e₂_eq' (D.e₂.map_target hx)]; exact D.e₂.right_inv hx
  rw [hE] at hout; linarith

/-- `E₁` keeps the closed ball side of its tube. -/
theorem norm_E₁_le {y : E3} (hy : y ∈ annulus R D.η₁) (hyR : ‖y‖ ≤ R) : ‖D.E₁ y‖ ≤ R := by
  rcases hyR.lt_or_eq with h | h
  · exact (D.tube₁.inside _ hy h).le
  · have hp : y ∈ sphere (0 : E3) R := by simpa using h
    show ‖normalExp g₁ R D.ρ₁ D.V₁ y‖ ≤ R
    rw [normalExp_of_mem_sphere D.set₁ hp, h]

/-! ## The collar -/

/-- A collar `R - c ≤ ‖z‖ ≤ R` inside the source of `ψ₀`, on which `ψ₀^* g₂` is in the
`g₁`-normal gauge for `normalField g₁ R` (`normalGauged_normalField`). -/
structure Collar (c : ℝ) : Prop where
  pos : 0 < c
  lt : c < R
  sub : outerShell3D (R - c) R ⊆ D.firstGauge.source
  gauge : NormalGauged g₁ (pull D.firstGauge.toFun g₂) (normalField g₁ R) R (2 * c)

theorem exists_collar : ∃ c, D.Collar c := by
  obtain ⟨c, hc, hcR, hsub, hg⟩ := D.normalGauged_normalField
  exact ⟨c, ⟨hc, hcR, hsub, hg⟩⟩

/-! ## W3b: the cut-off metric -/

/-- **The cut-off metric** `g₁ + χ • (ψ₀^* g₂ - g₁)`, `χ = 0` on `‖z‖ ≤ R - 3c/4`, `χ = 1` on
`‖z‖ ≥ R - c/4`. -/
def cutMetric (c : ℝ) : Form3D := fun z =>
  g₁ z + cutoff ((R - 3 * c / 4) ^ 2) ((R - c / 4) ^ 2) z • (pull D.firstGauge.toFun g₂ z - g₁ z)

/-- Where `cutMetric` is smooth: the source of `ψ₀` and the inner ball. -/
def cutDomain (c : ℝ) : Set E3 := D.firstGauge.source ∪ ball 0 (R - 3 * c / 4)

/-- Its derivative field. -/
def cutDeriv (c : ℝ) : DForm3D := fun x a b => fderiv ℝ (fun y => D.cutMetric c y a b) x

variable {D} {c : ℝ}

theorem Collar.cut_lt (hC : D.Collar c) : (R - 3 * c / 4) ^ 2 < (R - c / 4) ^ 2 := by
  have h1 : 0 < R - 3 * c / 4 := by linarith [hC.pos, hC.lt]
  have h2 : R - 3 * c / 4 < R - c / 4 := by linarith [hC.pos]
  exact pow_lt_pow_left₀ h2 h1.le (by norm_num)

theorem Collar.cutMetric_eq_pull (hC : D.Collar c) {z : E3} (hz : R - c / 4 ≤ ‖z‖) :
    D.cutMetric c z = pull D.firstGauge.toFun g₂ z := by
  have h0 : 0 ≤ R - c / 4 := by linarith [hC.pos, hC.lt]
  have h : (R - c / 4) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ h0 hz 2
  simp only [cutMetric, cutoff_eq_one hC.cut_lt h, one_smul]
  abel

set_option synthInstance.maxHeartbeats 400000 in
theorem Collar.cutMetric_eq_g₁ (hC : D.Collar c) {z : E3} (hz : ‖z‖ ≤ R - 3 * c / 4) :
    D.cutMetric c z = g₁ z := by
  have h : ‖z‖ ^ 2 ≤ (R - 3 * c / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  simp only [cutMetric, cutoff_eq_zero hC.cut_lt h]
  rw [zero_smul, add_zero]

theorem Collar.eventually_eq_pull (hC : D.Collar c) {z : E3} (hz : R - c / 4 < ‖z‖) :
    D.cutMetric c =ᶠ[𝓝 z] pull D.firstGauge.toFun g₂ := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
  exact hC.cutMetric_eq_pull (le_of_lt hy)

theorem Collar.mem_source (hC : D.Collar c) {z : E3} (h1 : R - c ≤ ‖z‖) (h2 : ‖z‖ ≤ R) :
    z ∈ D.firstGauge.source := hC.sub ⟨h1, h2⟩

theorem isOpen_cutDomain : IsOpen (D.cutDomain c) :=
  D.firstGauge.isOpen_source.union isOpen_ball

theorem Collar.closedBall_subset (hC : D.Collar c) : closedBall (0 : E3) R ⊆ D.cutDomain c := by
  intro z hz
  have hzR : ‖z‖ ≤ R := by simpa using hz
  rcases lt_or_ge ‖z‖ (R - 3 * c / 4) with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl (hC.mem_source (by linarith [hC.pos]) hzR)

theorem sphere_subset_cutDomain (hC : D.Collar c) : sphere (0 : E3) R ⊆ D.cutDomain c :=
  sphere_subset_closedBall.trans hC.closedBall_subset

variable (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
include hg₁ hg₂

theorem Collar.contDiffOn_cutMetric (hC : D.Collar c) :
    ContDiffOn ℝ ∞ (D.cutMetric c) (D.cutDomain c) := by
  have hpull : ContDiffOn ℝ ∞ (pull D.firstGauge.toFun g₂) D.firstGauge.source :=
    contDiffOn_pull_of_contDiffOn D.firstGauge.isOpen_source D.firstGauge.contDiffOn hg₂
  have hsrc : ContDiffOn ℝ ∞ (D.cutMetric c) D.firstGauge.source :=
    hg₁.contDiffOn.add ((contDiff_cutoff _ _).contDiffOn.smul (hpull.sub hg₁.contDiffOn))
  have hball : ContDiffOn ℝ ∞ (D.cutMetric c) (ball 0 (R - 3 * c / 4)) :=
    hg₁.contDiffOn.congr fun z hz => hC.cutMetric_eq_g₁ ((le_of_lt (mem_ball_zero_iff.1 hz)))
  intro z hz
  rcases hz with h | h
  · exact (hsrc.contDiffAt (D.firstGauge.isOpen_source.mem_nhds h)).contDiffWithinAt
  · exact (hball.contDiffAt (isOpen_ball.mem_nhds h)).contDiffWithinAt

theorem Collar.hasFDerivAt_cutMetric (hC : D.Collar c) {x : E3} (hx : x ∈ D.cutDomain c)
    (a b : E3) : HasFDerivAt (fun y => D.cutMetric c y a b) (D.cutDeriv c x a b) x := by
  have hd : DifferentiableAt ℝ (D.cutMetric c) x :=
    ((hC.contDiffOn_cutMetric hg₁ hg₂).contDiffAt (isOpen_cutDomain.mem_nhds hx)).differentiableAt
      (by simp)
  exact ((hd.clm_apply (differentiableAt_const a)).clm_apply
    (differentiableAt_const b)).hasFDerivAt

omit hg₁ hg₂ in
theorem isSymmForm_cutMetric (hs₁ : IsSymmForm g₁) (hs₂ : IsSymmForm g₂) :
    IsSymmForm (D.cutMetric c) := by
  intro z a b
  simp only [cutMetric, add_apply, smul_apply,
    sub_apply, pull_apply]
  rw [hs₁ z a b, hs₂ _ (fderiv ℝ D.firstGauge.toFun z a)]

omit hg₁ hg₂ in
/-- `cutMetric` is positive definite on the closed ball. -/
theorem Collar.cutMetric_pos (hC : D.Collar c) (hm₁ : IsMetricOnBall g₁ R)
    (hm₂ : IsMetricOnBall g₂ R) {z : E3} (hz : ‖z‖ ≤ R) {v : E3} (hv : v ≠ 0) :
    0 < D.cutMetric c z v v := by
  have hp₁ : 0 < g₁ z v v := hm₁.2 z hz v hv
  by_cases h : R - c ≤ ‖z‖
  · have hzs := hC.mem_source h hz
    have hψ : ‖D.firstGauge.toFun z‖ ≤ R := D.firstGauge.mapsTo_ball z hzs hz
    have hDv : fderiv ℝ D.firstGauge.toFun z v ≠ 0 := fun h0 =>
      hv (D.firstGauge.fderiv_injective z hzs (by rw [h0, map_zero]))
    have hp₂ : 0 < pull D.firstGauge.toFun g₂ z v v := hm₂.2 _ hψ _ hDv
    set χ := cutoff ((R - 3 * c / 4) ^ 2) ((R - c / 4) ^ 2) z
    have h0 : 0 ≤ χ := cutoff_nonneg _ _ _
    have h1 : χ ≤ 1 := cutoff_le_one _ _ _
    have e : D.cutMetric c z v v = (1 - χ) * g₁ z v v + χ * pull D.firstGauge.toFun g₂ z v v := by
      simp only [cutMetric, add_apply, smul_apply,
        sub_apply, smul_eq_mul, χ]
      ring
    rw [e]
    rcases h0.lt_or_eq with h0 | h0
    · nlinarith
    · rw [← h0]; simpa using hp₁
  · rw [hC.cutMetric_eq_g₁ (by linarith [hC.pos])]; exact hp₁

theorem Collar.exists_coerciveOnBall_cutMetric (hC : D.Collar c) (hm₁ : IsMetricOnBall g₁ R)
    (hm₂ : IsMetricOnBall g₂ R) : ∃ c₀, CoerciveOnBall (D.cutMetric c) c₀ R :=
  exists_coerciveOnBall_of_continuousOn
    ((hC.contDiffOn_cutMetric hg₁ hg₂).continuousOn.mono hC.closedBall_subset)
    fun _ hz _ hv => hC.cutMetric_pos hm₁ hm₂ hz hv

omit hg₁ hg₂ in
/-- `cutMetric` is in the `g₁`-normal gauge on the collar `R - c/4 ≤ ‖z‖ ≤ R`. -/
theorem Collar.normalGauged_cutMetric (hC : D.Collar c) :
    NormalGauged g₁ (D.cutMetric c) (normalField g₁ R) R (2 * (c / 4)) := by
  intro z hz w
  have h1 : R - c / 4 ≤ ‖z‖ := by have := hz.1; linarith
  rw [hC.cutMetric_eq_pull h1]
  exact hC.gauge z ⟨by have := hz.1; linarith [hC.pos], hz.2⟩ w

omit hg₁ hg₂ in
theorem Collar.cutMetric_sphere (hC : D.Collar c)
    (htan : ∀ z : E3, ‖z‖ = R → ∀ u w : E3, inner ℝ u z = 0 → inner ℝ w z = 0 →
      g₂ z u w = g₁ z u w) {z : E3} (hz : ‖z‖ = R) : D.cutMetric c z = g₁ z := by
  rw [hC.cutMetric_eq_pull (by linarith [hC.pos]), D.pull_firstGauge_eq htan hz]


/-! ## W3b: strict convexity of `S_R` transfers from `g₂` -/

omit hg₁ hg₂ in
/-- The rotation field `A y = R⁻² (⟪p, y⟫ v - ⟪v, y⟫ p)`: tangent to every sphere, `A p = v`. -/
def rotField (R : ℝ) (p v : E3) : E3 →L[ℝ] E3 :=
  (R ^ 2)⁻¹ • ((innerSL ℝ p).smulRight v - (innerSL ℝ v).smulRight p)

omit hg₁ hg₂ in
theorem rotField_apply (R : ℝ) (p v y : E3) :
    rotField R p v y = (R ^ 2)⁻¹ • (inner ℝ p y • v - inner ℝ v y • p) := by
  simp [rotField]

omit hg₁ hg₂ in
theorem inner_rotField_self (R : ℝ) (p v y : E3) : inner ℝ y (rotField R p v y) = 0 := by
  rw [rotField_apply, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_comm v y, real_inner_comm p y]
  ring

omit hg₁ hg₂ in
/-- **The second derivative of `ψ₀` along `S_R`**: `D²ψ₀(p)(v, v) = ‖v‖²/R² (Dψ₀(p) p - p)` for
`v ⊥ p` (differentiate `Dψ₀(y) (A y) = A y`, true on `S_R`, along `v`). -/
theorem fderiv_fderiv_tangent {p v : E3} (hp : ‖p‖ = R) (hv : inner ℝ p v = 0) :
    fderiv ℝ (fderiv ℝ D.firstGauge.toFun) p v v =
      (‖v‖ ^ 2 / R ^ 2) • (fderiv ℝ D.firstGauge.toFun p p - p) := by
  set ψ := D.firstGauge.toFun with hψdef
  have hR := D.R_pos
  have hps : p ∈ D.firstGauge.source := D.sphere_subset_src hp
  have hψ : ContDiffAt ℝ 2 ψ p :=
    (D.firstGauge.contDiffOn.contDiffAt (D.firstGauge.isOpen_source.mem_nhds hps)).of_le
      (by simp)
  have h2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) p) p :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  set A := rotField R p v with hA
  have hk : HasFDerivAt (fun y => fderiv ℝ ψ y (A y) - A y)
      ((fderiv ℝ ψ p).comp A + (fderiv ℝ (fderiv ℝ ψ) p).flip (A p) - A) p :=
    (h2.clm_apply A.hasFDerivAt).sub A.hasFDerivAt
  have hk0 : ∀ z : E3, ‖z‖ = R → fderiv ℝ ψ z (A z) - A z = 0 := fun z hz => by
    rw [hψdef, D.fderiv_firstGauge_tangent hz (inner_rotField_self R p v z), sub_self]
  have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hv
  have hz := fderiv_tangent_eq_zero hR hk0 hp hvp hk.differentiableAt
  rw [hk.fderiv] at hz
  have hAp : A p = v := by
    rw [hA, rotField_apply, real_inner_self_eq_norm_sq, hp, hvp, zero_smul, sub_zero, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hAv : A v = -((‖v‖ ^ 2 / R ^ 2) • p) := by
    rw [hA, rotField_apply, hv, real_inner_self_eq_norm_sq, zero_smul, zero_sub, smul_neg,
      smul_smul, div_eq_inv_mul]
  simp only [ContinuousLinearMap.coe_sub', ContinuousLinearMap.coe_add', Pi.sub_apply,
    Pi.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, hAp, hAv, map_neg, map_smul] at hz
  rw [smul_sub]
  rw [← sub_eq_zero, ← hz]
  abel

/-- **W3b: `S_R` is strictly convex for the cut-off metric**, from its convexity for `g₂`: the
geodesic equation pushes forward by `ψ₀` (`ode_comp_at`), and the margins differ by the factor
`⟪z, Dψ₀ z⟫ / R² > 0` (RULING 28). -/
theorem Collar.boundaryStrictlyConvex_cutMetric (hC : D.Collar c) (hs₂ : IsSymmForm g₂)
    {Dg₂ : DForm3D} (hD₂ : IsDerivField g₂ Dg₂) (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R) :
    BoundaryStrictlyConvex (D.cutMetric c) (D.cutDeriv c) R := by
  intro z v a hz hzv hunit hode
  set ψ := D.firstGauge.toFun with hψdef
  have hR := D.R_pos
  have hzs : z ∈ D.firstGauge.source := D.sphere_subset_src hz
  have hev : D.cutMetric c =ᶠ[𝓝 z] pull ψ g₂ :=
    hC.eventually_eq_pull (by rw [hz]; linarith [hC.pos])
  have hGz : D.cutMetric c z = pull ψ g₂ z := hev.eq_of_nhds
  have hψ : ContDiffAt ℝ 2 ψ z :=
    (D.firstGauge.contDiffOn.contDiffAt (D.firstGauge.isOpen_source.mem_nhds hzs)).of_le
      (by simp)
  have hH : ∀ a b, HasFDerivAt (fun y => pull ψ g₂ y a b) (D.cutDeriv c z a b) z := fun a b =>
    (hC.hasFDerivAt_cutMetric hg₁ hg₂ (sphere_subset_cutDomain hC (by simpa using hz)) a b)
      |>.congr_of_eventuallyEq (hev.mono fun y (hy : D.cutMetric c y = pull ψ g₂ y) =>
        (by rw [hy] : pull ψ g₂ y a b = D.cutMetric c y a b))
  have hsurj : ∀ w, ∃ u, fderiv ℝ ψ z u = w :=
    surj_of_injective (D.firstGauge.fderiv_injective z hzs)
  have ho : ∀ w, pull ψ g₂ z a w + koszulForm (D.cutDeriv c) z v w = 0 := fun w => by
    rw [← hGz]; exact hode w
  have key : ∀ w, g₂ (ψ z) (fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z a) w
      + koszulForm Dg₂ (ψ z) (fderiv ℝ ψ z v) w = 0 := fun w =>
    ode_comp_at hψ ((hg₂.differentiable (by simp)) _) (fun a b => hD₂ (ψ z) a b) hH
      (fun u w => hs₂ _ u w) hsurj ho w
  have hfix : ψ z = z := D.firstGauge_fix hz
  have hDv : fderiv ℝ ψ z v = v := D.fderiv_firstGauge_tangent hz hzv
  have hunit₂ : g₂ z v v = 1 := by
    have := hunit; rw [hGz, pull_apply, hfix, hDv] at this; exact this
  have hode₂ : ∀ w, g₂ z (fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z a) w
      + koszulForm Dg₂ z v w = 0 := fun w => by
    have := key w; rwa [hfix, hDv] at this
  have hpos := hconv₂ z v _ hz hzv hunit₂ hode₂
  have hzz : inner ℝ z z = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hz]
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  set s := inner ℝ z a / R ^ 2 with hs
  have haT : inner ℝ z (a - s • z) = 0 := by
    rw [inner_sub_right, inner_smul_right, hzz, hs]; field_simp; ring
  have hDa : fderiv ℝ ψ z a = (a - s • z) + s • fderiv ℝ ψ z z := by
    conv_lhs => rw [show a = (a - s • z) + s • z by abel]
    rw [map_add, map_smul, hψdef, D.fderiv_firstGauge_tangent hz haT]
  have hD2 := D.fderiv_fderiv_tangent hz hzv
  rw [← hψdef] at hD2
  set m := inner ℝ z (fderiv ℝ ψ z z) with hm_def
  have hm : 0 < m := by rw [hm_def, real_inner_comm]; exact D.inner_fderiv_firstGauge_pos hz
  have hid : ‖v‖ ^ 2 + inner ℝ z (fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z a) =
      m / R ^ 2 * (‖v‖ ^ 2 + inner ℝ z a) := by
    rw [inner_add_right, hD2, hDa, inner_add_right, haT, inner_smul_right, inner_sub_right, hzz,
      inner_smul_right, ← hm_def, hs]
    field_simp; ring
  rw [hid] at hpos
  by_contra h
  push Not at h
  have : 0 < m / R ^ 2 := div_pos hm hR2
  nlinarith

end MathlibExt.Analysis.Scattering.LensFirstGauge3D.GaugeData
