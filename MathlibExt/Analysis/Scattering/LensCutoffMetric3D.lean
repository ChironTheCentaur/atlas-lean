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
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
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
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.LensBoundaryGauge3D
open MathlibExt.Analysis.Scattering.LocalGeodesicPullback3D
open MathlibExt.Analysis.Scattering.LensJetFlat3D
open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D (contDiffOn_pull_of_contDiffOn)

open MathlibExt.Analysis.Scattering.LensCutoffMetric3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Shortcut instances (as in `NonlinearGaugeStep3D`): synthesis on `E3 →L E3 →L ℝ` fails
without them. -/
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
    change ‖normalExp g₁ R D.ρ₁ D.V₁ y‖ ≤ R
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

theorem Collar.cutMetric_eq_g₁ (hC : D.Collar c) {z : E3} (hz : ‖z‖ ≤ R - 3 * c / 4) :
    D.cutMetric c z = g₁ z := by
  have h : ‖z‖ ^ 2 ≤ (R - 3 * c / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  ext a b
  simp only [cutMetric, add_apply, smul_apply, sub_apply, smul_eq_mul,
    cutoff_eq_zero hC.cut_lt h, zero_mul, add_zero]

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
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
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


/-! ## W3c: short lens data for the cut-off metric -/

omit hg₁ hg₂ in
/-- `Φ = E₁ ∘ E₂⁻¹`, the local inverse of `ψ₀` near `S_R`. -/
def invGauge (x : E3) : E3 := D.e₁ (D.e₂.symm x)

omit hg₁ hg₂ in
/-- Where `Φ` is defined: `E₂⁻¹ x` lies in the source of `E₁`. -/
def invDom : Set E3 := D.e₂.target ∩ D.e₂.symm ⁻¹' D.e₁.source

omit hg₁ hg₂ in
/-- Where moreover `Φ` lands in the region `‖·‖ > R - c/4` (`cutMetric = ψ₀^* g₂` there). -/
def invGood (c : ℝ) : Set E3 := D.invDom ∩ D.invGauge ⁻¹' {x | R - c / 4 < ‖x‖}

omit hg₁ hg₂ in
theorem isOpen_invDom : IsOpen D.invDom := D.e₂.isOpen_inter_preimage_symm D.e₁.open_source

omit hg₁ hg₂ in
theorem continuousOn_invGauge : ContinuousOn D.invGauge D.invDom :=
  D.e₁.continuousOn.comp (D.e₂.continuousOn_symm.mono inter_subset_left) fun _ hx => hx.2

omit hg₁ hg₂ in
theorem isOpen_invGood : IsOpen (D.invGood c) :=
  D.continuousOn_invGauge.isOpen_inter_preimage D.isOpen_invDom
    (isOpen_lt continuous_const continuous_norm)

omit hg₁ hg₂ in
theorem invGauge_sphere {p : E3} (hp : ‖p‖ = R) : D.invGauge p = p := by
  simp only [invGauge, D.e₂_symm_sphere hp, D.e₁_sphere hp]

omit hg₁ hg₂ in
theorem Collar.sphere_mem_invGood (hC : D.Collar c) {p : E3} (hp : ‖p‖ = R) :
    p ∈ D.invGood c := by
  refine ⟨⟨D.sphere_mem_target₂ hp, ?_⟩, ?_⟩
  · change D.e₂.symm p ∈ D.e₁.source
    rw [D.e₂_symm_sphere hp]; exact D.sphere_mem_source₁ hp
  · change R - c / 4 < ‖D.invGauge p‖
    rw [D.invGauge_sphere hp, hp]; linarith [hC.pos]

omit hg₁ hg₂ in
theorem invGauge_mem_src {x : E3} (hx : x ∈ D.invDom) : D.invGauge x ∈ D.firstGauge.source := by
  refine ⟨D.e₁.map_source hx.2, ?_⟩
  change D.e₁.symm (D.e₁ (D.e₂.symm x)) ∈ annulus R D.η₂
  rw [D.e₁.left_inv hx.2, ← D.e₂_source]; exact D.e₂.map_target hx.1

omit hg₁ hg₂ in
theorem firstGauge_invGauge {x : E3} (hx : x ∈ D.invDom) :
    D.firstGauge.toFun (D.invGauge x) = x := by
  have hs : D.e₂.symm x ∈ D.e₂.source := D.e₂.map_target hx.1
  change D.E₂ (D.e₁.symm (D.e₁ (D.e₂.symm x))) = x
  rw [D.e₁.left_inv hx.2, ← D.e₂_eq' hs]; exact D.e₂.right_inv hx.1

omit hg₁ hg₂ in
theorem leftInv_invGauge {x : E3} (hx : x ∈ D.invDom) :
    D.firstGauge.toFun ∘ D.invGauge =ᶠ[𝓝 x] id := by
  filter_upwards [D.isOpen_invDom.mem_nhds hx] with y hy
  exact D.firstGauge_invGauge hy

omit hg₁ hg₂ in
theorem contDiffAt_invGauge {x : E3} (hx : x ∈ D.invDom) : ContDiffAt ℝ ∞ D.invGauge x :=
  (D.e₁_smooth.comp (D.e₂_symm_smooth.mono inter_subset_left) fun _ hy => hy.2).contDiffAt
    (D.isOpen_invDom.mem_nhds hx)

omit hg₁ hg₂ in
theorem fderiv_firstGauge_invGauge {x : E3} (hx : x ∈ D.invDom) (u : E3) :
    fderiv ℝ D.firstGauge.toFun (D.invGauge x) (fderiv ℝ D.invGauge x u) = u :=
  fderiv_leftInverse_apply ((D.contDiffAt_invGauge hx).differentiableAt (by simp))
    (D.firstGauge.differentiableAt (D.invGauge_mem_src hx)) (D.leftInv_invGauge hx) u

omit hg₁ hg₂ in
theorem surj_fderiv_invGauge {x : E3} (hx : x ∈ D.invDom) (w : E3) :
    ∃ u, fderiv ℝ D.invGauge x u = w :=
  surj_of_injective (injective_fderiv_of_leftInverse
    ((D.contDiffAt_invGauge hx).differentiableAt (by simp))
    (D.firstGauge.differentiableAt (D.invGauge_mem_src hx)) (D.leftInv_invGauge hx)) w

omit hg₁ hg₂ in
theorem norm_invGauge_le {x : E3} (hx : x ∈ D.invDom) (hxR : ‖x‖ ≤ R) :
    ‖D.invGauge x‖ ≤ R := by
  have h1 := D.norm_e₂_symm_le hx.1 hxR
  have h2 : D.e₂.symm x ∈ annulus R D.η₁ := by rw [← D.e₁_source]; exact hx.2
  change ‖D.e₁ (D.e₂.symm x)‖ ≤ R
  rw [D.e₁_eq' hx.2]; exact D.norm_E₁_le h2 h1

omit hg₁ hg₂ in
/-- `Φ^* cutMetric = g₂` where `Φ` lands in the region `cutMetric = ψ₀^* g₂`. -/
theorem Collar.pull_invGauge_cutMetric (hC : D.Collar c) {x : E3} (hx : x ∈ D.invGood c) :
    pull D.invGauge (D.cutMetric c) x = g₂ x := by
  have hd := hx.1
  have hG : D.cutMetric c (D.invGauge x) = pull D.firstGauge.toFun g₂ (D.invGauge x) :=
    hC.cutMetric_eq_pull (le_of_lt hx.2)
  ext u w
  rw [pull_apply, hG, pull_apply, D.fderiv_firstGauge_invGauge hd,
    D.fderiv_firstGauge_invGauge hd, D.firstGauge_invGauge hd]

omit hg₁ hg₂ in
theorem Collar.eventually_g₂_eq (hC : D.Collar c) {x : E3} (hx : x ∈ D.invGood c) :
    g₂ =ᶠ[𝓝 x] pull D.invGauge (D.cutMetric c) := by
  filter_upwards [D.isOpen_invGood.mem_nhds hx] with y hy
  exact (hC.pull_invGauge_cutMetric hy).symm

omit hg₁ hg₂ in
/-- Tangential covectors at `S_R`: `cutMetric(p)(DΦ u, w) = g₂(p)(u, w)` for `w ⊥ p`. -/
theorem Collar.cutMetric_invGauge_covector (hC : D.Collar c) {p : E3} (hp : ‖p‖ = R)
    (u w : E3) (hw : inner ℝ w p = 0) :
    D.cutMetric c p (fderiv ℝ D.invGauge p u) w = g₂ p u w := by
  have hd : p ∈ D.invDom := (hC.sphere_mem_invGood hp).1
  rw [hC.cutMetric_eq_pull (by rw [hp]; linarith [hC.pos]), pull_apply]
  have h1 := D.fderiv_firstGauge_invGauge hd u
  rw [D.invGauge_sphere hp] at h1
  rw [h1, D.fderiv_firstGauge_tangent hp (by rw [real_inner_comm]; exact hw), D.firstGauge_fix hp]

/-- **W3c: short lens data for the cut-off metric.** From the covector lens relation of `g₁`
and `g₂`: for chords of time `2T < 2T₀` the `g₂`-partner `η` stays in a collar where
`Φ = E₁ ∘ E₂⁻¹` inverts `ψ₀`, and `Φ ∘ η` is a unit `cutMetric`-geodesic of the ball
(`comp_local`) with the same ends and tangential covectors. -/
theorem Collar.sameLensCovectorShort_cutMetric (hC : D.Collar c) (hs₁ : IsSymmForm g₁)
    (hs₂ : IsSymmForm g₂) {Dg₁ Dg₂ : DForm3D} (hD₂ : IsDerivField g₂ Dg₂) {c₂ M₂ r₀ : ℝ}
    (hc₂ : CoerciveOnBall g₂ c₂ R) (hM₂ : DerivBoundOnBall Dg₂ M₂ R)
    (hlens : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ SameLensCovectorShort g₁ (D.cutMetric c) Dg₁ (D.cutDeriv c) r₀ R T₀ := by
  obtain ⟨c', hc', -, hsub⟩ := exists_collar_subset D.isOpen_invGood D.R_pos
    fun p hp => hC.sphere_mem_invGood (by simpa using hp)
  set L := 1 / c₂ + 1 with hLdef
  have hc₂0 : 0 < 1 / c₂ := by have := hc₂.1; positivity
  have hL : 0 < L := by linarith
  refine ⟨c' / (2 * L), by positivity, ?_⟩
  intro γ γ' γ'' T hT hγ h0 h1
  obtain ⟨η, η', η'', hη, e0, e1, cv0, cv1⟩ := hlens γ γ' γ'' T hγ h0 h1
  have hsp : ∀ t ∈ Icc (-T) T, ‖η' t‖ ≤ L := fun t ht => by
    have := (unit_geod_bounds hη hc₂ hM₂ ht).1
    nlinarith [sq_nonneg (‖η' t‖ - 1), norm_nonneg (η' t)]
  have hdist : ∀ t ∈ Icc (-T) T, ‖η t - η (-T)‖ ≤ L * (t - -T) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hη.hasDeriv_γ
      fun t ht => hsp t (Ico_subset_Icc_self ht)
  have hin : ∀ t ∈ Icc (-T) T, η t ∈ D.invGood c := fun t ht => by
    apply hsub
    have hηR : ‖η t‖ ≤ R := (hη.in_shell t ht).2
    have h0' : ‖η (-T)‖ = R := by rw [← e0]; exact h0
    have hd := hdist t ht
    have hsmall : L * (t - -T) < c' := by
      have h2 : t - -T ≤ 2 * T := by linarith [ht.2]
      calc L * (t - -T) ≤ L * (2 * T) := by gcongr
        _ < L * (2 * (c' / (2 * L))) := by gcongr
        _ = c' := by field_simp
    have := norm_sub_norm_le (η (-T)) (η t)
    rw [norm_sub_rev] at this
    exact ⟨by linarith, hηR⟩
  have hdom : ∀ t ∈ Icc (-T) T, D.invGauge (η t) ∈ D.cutDomain c := fun t ht =>
    Or.inl (D.invGauge_mem_src (hin t ht).1)
  have hgeo := IsUnitShellGeodesic3D.comp_local hη (φ := D.invGauge) (M := D.cutMetric c)
    (DM := D.cutDeriv c)
    (r₀' := 0) (R' := R)
    (fun t ht => (D.contDiffAt_invGauge (hin t ht).1).of_le (by simp))
    (fun t ht => ((hC.contDiffOn_cutMetric hg₁ hg₂).contDiffAt
      (isOpen_cutDomain.mem_nhds (hdom t ht))).differentiableAt (by simp))
    (fun t ht a b => hC.hasFDerivAt_cutMetric hg₁ hg₂ (hdom t ht) a b)
    (fun t _ a b => hD₂ (η t) a b)
    (fun t ht => hC.eventually_g₂_eq (hin t ht))
    (isSymmForm_cutMetric hs₁ hs₂)
    (fun t ht => D.surj_fderiv_invGauge (hin t ht).1)
    (fun t ht => ⟨norm_nonneg _, D.norm_invGauge_le (hin t ht).1 (hη.in_shell t ht).2⟩)
  refine ⟨_, _, _, hgeo, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, ← e0, D.invGauge_sphere h0]
  · simp only [Function.comp_apply, ← e1, D.invGauge_sphere h1]
  · intro w hw
    rw [cv0 w hw, Function.comp_apply, ← e0, D.invGauge_sphere h0,
      hC.cutMetric_invGauge_covector h0 _ w hw]
  · intro w hw
    rw [cv1 w hw, Function.comp_apply, ← e1, D.invGauge_sphere h1,
      hC.cutMetric_invGauge_covector h1 _ w hw]

/-! ## W4: the normal field `N₁ = normalField g₁ R` near `S_R` -/

omit hg₁ hg₂ in
/-- `N₁` is smooth on an open set containing `S_R`. -/
theorem exists_contDiffOn_normalField (Dd : GaugeData g₁ g₂ R) :
    ∃ U₁ : Set E3, IsOpen U₁ ∧ sphere (0 : E3) R ⊆ U₁ ∧
    ContDiffOn ℝ ∞ (normalField g₁ R) U₁ := by
  obtain ⟨ε, hε, hspec⟩ := normalField_spec Dd.goodInverse
  refine ⟨annulus R ε ∩ Dd.e₁.target, (isOpen_annulus R ε).inter Dd.e₁.open_target, fun p hp =>
    ⟨mem_annulus_of_sphere (R := R) hε (by simpa using hp),
      Dd.sphere_mem_target₁ (by simpa using hp)⟩,
    ?_⟩
  have hF : ContDiffOn ℝ ∞ (fieldOf g₁ R Dd.ρ₁ Dd.V₁ Dd.e₁) Dd.e₁.target := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hy : Dd.e₁.symm x ∈ annulus R Dd.η₁ := Dd.symm_mem_source₁ hx
    have hy0 : Dd.e₁.symm x ≠ 0 := ne_zero_of_mem_annulus (Dd.tube₁.le.trans Dd.set₁.ρ_lt.le) hy
    have hσ : ContDiffAt ℝ ∞ Dd.e₁.symm x :=
      Dd.e₁_symm_smooth.contDiffAt (Dd.e₁.open_target.mem_nhds hx)
    have hDE : ContDiffAt ℝ ∞ (fderiv ℝ Dd.E₁) (Dd.e₁.symm x) :=
      (Dd.tube₁.contDiffOn.fderiv_of_isOpen (isOpen_annulus R Dd.η₁) (by simp)).contDiffAt
        ((isOpen_annulus R Dd.η₁).mem_nhds hy)
    have hn : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖⁻¹ • y) (Dd.e₁.symm x) :=
      ((contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0)).smul contDiffAt_id
    change ContDiffAt ℝ ∞
      (fun x => fderiv ℝ Dd.E₁ (Dd.e₁.symm x) (‖Dd.e₁.symm x‖⁻¹ • Dd.e₁.symm x)) x
    exact (hDE.comp x hσ).clm_apply (hn.comp x hσ)
  exact (hF.mono inter_subset_right).congr fun z hz => (hspec z hz.1).2.2.1

omit hg₁ hg₂ in
/-- `N₁` is transversal to `S_R`: on `S_R` it is `-ν₁`. -/
theorem inner_normalField_ne (Dd : GaugeData g₁ g₂ R) {p : E3} (hp : ‖p‖ = R) :
    inner ℝ (normalField g₁ R p) p ≠ 0 := by
  obtain ⟨ε, hε, hspec⟩ := normalField_spec Dd.goodInverse
  have hpA : p ∈ annulus R ε := mem_annulus_of_sphere (R := R) hε hp
  rw [(hspec p hpA).2.2.1]
  change inner ℝ (fderiv ℝ Dd.E₁ (Dd.e₁.symm p) (‖Dd.e₁.symm p‖⁻¹ • Dd.e₁.symm p)) p ≠ 0
  have hR := Dd.R_pos
  rw [Dd.e₁_symm_sphere hp, hp, map_smul, Dd.fderiv_E₁_sphere hp, sphereDeriv_radial hp hR,
    real_inner_smul_left, inner_neg_left, real_inner_smul_left]
  obtain ⟨c₁, hc₁, hlo₁, hs₁⟩ := Dd.coercive₁ hp
  have hin := inwardUnitMetricNormal3D_inward hc₁ hs₁ hlo₁ (Dd.p_ne_zero hp)
  have e : R⁻¹ * -(R * inner ℝ (inwardUnitMetricNormal3D g₁ p) p) =
      -inner ℝ (inwardUnitMetricNormal3D g₁ p) p := by field_simp
  rw [e]; exact neg_ne_zero.2 hin.ne

end MathlibExt.Analysis.Scattering.LensFirstGauge3D.GaugeData

namespace MathlibExt.Analysis.Scattering.LensCutoffMetric3D

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.LevelNormalField3D (normalField)
open MathlibExt.Analysis.Scattering.LensFirstGauge3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.LensBoundaryGauge3D
open MathlibExt.Analysis.Scattering.LensJetFlat3D (jetsFromLens)
open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D (shortChords_of_convex)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **W4: the skeleton field `boundary_gauge`.** From the hypotheses of the end theorem, the first
gauge `ψ₀ = E₂ ∘ E₁⁻¹` is a good first gauge: it fixes `S_R`, `ψ₀^* g₂ = g₁` on `S_R`, and the
carried metric is `C^∞` near `S_R` (all jets of `ψ₀^* g₂` on `S_R` are those of `g₁`). -/
theorem boundary_gauge_of_pairHyp {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) : ∃ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ := by
  have hR : 0 < R := H.pos.trans H.lt
  obtain ⟨D⟩ := exists_gaugeData_of_metric hR H.smooth₁ H.metric₁ H.smooth₂ H.metric₂
  obtain ⟨c, hC⟩ := D.exists_collar
  have htan := tangential_of_pairHyp H
  obtain ⟨c₁, hc₁⟩ := exists_coerciveOnBall H.smooth₁.continuous H.metric₁
  obtain ⟨c₂, hc₂⟩ := exists_coerciveOnBall H.smooth₂.continuous H.metric₂
  obtain ⟨M₂, hM₂⟩ := exists_derivBoundOnBall (R := R) (H.smooth₂.of_le (by simp)) H.deriv₂
  obtain ⟨cG, hcG⟩ := hC.exists_coerciveOnBall_cutMetric H.smooth₁ H.smooth₂ H.metric₁ H.metric₂
  obtain ⟨U₁, hU₁, hSU₁, hN₁⟩ := D.exists_contDiffOn_normalField
  have hsc : ShortChords g₁ Dg₁ r₀ R :=
    shortChords_of_convex H.lt hR H.smooth₁ H.metric₁ H.deriv₁ H.convex₁
  have hGs := hC.contDiffOn_cutMetric H.smooth₁ H.smooth₂
  have hjets := jetsFromLens (N₁ := normalField g₁ R) hsc c₁ H.smooth₁ H.metric₁.1 hc₁ H.convex₁
    H.deriv₁ H.lt U₁ hU₁ hSU₁ hN₁ (fun p hp => D.inner_normalField_ne hp)
    (D.cutMetric c) (D.cutDeriv c) cG (c / 4) (D.cutDomain c) (by linarith [hC.pos])
    GaugeData.isOpen_cutDomain hC.closedBall_subset hGs
    (GaugeData.isSymmForm_cutMetric H.metric₁.1 H.metric₂.1) hcG
    (fun x hx a b => hC.hasFDerivAt_cutMetric H.smooth₁ H.smooth₂ hx a b)
    hC.normalGauged_cutMetric (fun z hz => hC.cutMetric_sphere htan hz)
    (hC.boundaryStrictlyConvex_cutMetric H.smooth₁ H.smooth₂ H.metric₂.1 H.deriv₂ H.convex₂)
    (hC.sameLensCovectorShort_cutMetric H.smooth₁ H.smooth₂ H.metric₁.1 H.metric₂.1 H.deriv₂
      hc₂ hM₂ (sameLensCovector_of_relation H.lens))
  have hglue := MathlibExt.Analysis.Calculus.FlatGlue.contDiff_glue_norm_le
    GaugeData.isOpen_cutDomain hC.closedBall_subset hGs
    H.smooth₁ hjets
  refine ⟨D.firstGauge, fun z hz => D.firstGauge_fix hz,
    ⟨D.firstGauge.source ∩ {z | R - c / 4 < ‖z‖},
      D.firstGauge.isOpen_source.inter (isOpen_lt continuous_const continuous_norm),
      fun z hz => ⟨D.sphere_subset_src (by simpa using hz), ?_⟩,
      hglue.contDiffOn.congr fun z hz => ?_⟩,
    fun z hz => D.pull_firstGauge_eq htan hz⟩
  · have hz' : ‖z‖ = R := by simpa using hz
    change R - c / 4 < ‖z‖
    rw [hz']; linarith [hC.pos]
  · split_ifs with hzR
    · rw [carried_eq_pull _ hz.1 hzR, hC.cutMetric_eq_pull (le_of_lt hz.2)]
    · exact carried_eq_of_lt _ (not_le.1 hzR)

end MathlibExt.Analysis.Scattering.LensCutoffMetric3D
