/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.SphereNormalExpMap3D

/-!
# The normal field of a level sphere (BR-NL-2 part 3, piece G1)

For a metric `g` and a level `τ`, `normalField g τ` is the field `N` of the nonlinear gauge
condition `(G - g)(N, ·) = 0` (`NormalGauged` in `NonlinearBoundaryRigiditySkeleton3D`). It
replaces a free field of the skeleton (review finding J2: with a free field, `N = 0` made the
gauge condition vacuous).

`normalExp g τ ρ V` (`SphereNormalExpMap3D`) maps the Euclidean radial segment through `p ∈ S_τ`
to the `g`-geodesic from `p` with the inward unit `g`-normal, `E z = γ_{τ ẑ}(τ - ‖z‖)`. So the
Euclidean radial unit vector `ẑ` is mapped by `D E` to a `g`-UNIT vector that is `g`-orthogonal
to the image of the tangent spaces of the spheres (Gauss lemma, `normalExp_gauss`). The field is
`N z = D E (y) (ŷ)` with `y = e⁻¹ z`, `e` the thin-tube inverse of `E`: minus the velocity of the
unit-speed normal `g`-geodesic through `z`.

The cut-offs `(ρ, V)` and the inverse `e` are chosen (`Classical.choose`); `fieldOf_eq` shows the
choice does not matter on a thin tube, and `normalField_spec` gives, for ANY good choice, the
value, the unit length and the orthogonality on a thin tube, so no user unfolds the choice.

## Main results

* `normalExp_eq_of_settings`: two cut-offs give the same normal exponential map on a thin tube.
* `fieldOf_eq`: two good inverses give the same field on a thin tube.
* `normalField_spec`: value, `g`-unit length and `g`-orthogonality to the level spheres.

No novelty is claimed (Lee, *Introduction to Riemannian Manifolds*, Ch. 6).
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.LevelNormalField3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {g : Metric3} {τ ρ V ρ₁ V₁ ρ₂ V₂ : ℝ}

/-- A good thin-tube inverse `e` of `normalExp g τ ρ V`: the setting, a good tube of width `η`
that is `e`'s source, `e = E` there, and an annulus around `S_τ` inside `e`'s target. -/
def GoodInverse (g : Metric3) (τ ρ V : ℝ) (e : OpenPartialHomeomorph E3 E3) : Prop :=
  NormalExpSetting g τ ρ V ∧ ∃ η, IsNormalTube g τ ρ V η ∧ e.source = annulus τ η ∧
    EqOn e (normalExp g τ ρ V) e.source ∧ ∃ ε, 0 < ε ∧ annulus τ ε ⊆ e.target

/-- A good inverse is smooth both ways (kept outside `GoodInverse` so that its anonymous
constructor stays short). -/
def SmoothInverse (e : OpenPartialHomeomorph E3 E3) : Prop :=
  ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target

theorem exists_goodInverse (h : NormalExpSetting g τ ρ V) :
    ∃ e : OpenPartialHomeomorph E3 E3, GoodInverse g τ ρ V e ∧ SmoothInverse e := by
  obtain ⟨η, ht, e, hs, hE, hc, hcs, ε, hε, hεt⟩ := exists_normalExp_inverse h
  exact ⟨e, ⟨h, η, ht, hs, hE, ε, hε, hεt⟩, hc, hcs⟩

/-- The field of one good inverse: `D E (e⁻¹ z) (ŷ)`, `ŷ = e⁻¹ z / ‖e⁻¹ z‖`. -/
def fieldOf (g : Metric3) (τ ρ V : ℝ) (e : OpenPartialHomeomorph E3 E3) (z : E3) : E3 :=
  fderiv ℝ (normalExp g τ ρ V) (e.symm z) (‖e.symm z‖⁻¹ • e.symm z)

open Classical in
/-- **The normal field of the level sphere `S_τ` of `g`**: `D E (y) (ŷ)` for `y = e⁻¹ z`, where
`E = normalExp g τ ρ V` and `e` is a chosen good inverse (`0` if there is none). The radial
coordinate of `E` is unit speed: `N` is `g`-unit and `g`-orthogonal to the level spheres of the
normal chart (`normalField_spec`). -/
def normalField (g : Metric3) (τ : ℝ) (z : E3) : E3 :=
  if h : ∃ x : (ℝ × ℝ) × OpenPartialHomeomorph E3 E3, GoodInverse g τ x.1.1 x.1.2 x.2 then
    fieldOf g τ h.choose.1.1 h.choose.1.2 h.choose.2 z
  else 0

/-! ## Independence of the cut-off -/

/-- Where both bumps are `1`, the cut-off field is the geodesic field. -/
theorem cutField_eq_geodesicField (h : NormalExpSetting g τ ρ V) {q : E3 × E3}
    (h1 : |‖q.1‖ - τ| ≤ ρ) (h2 : ‖q.2‖ ≤ V + 1) :
    cutField g τ ρ V q = geodesicField g (metricDeriv g) q := by
  simp [cutField, posBump_eq_one h.ρ_pos h.ρ_lt h1, velBump_eq_one h.V_nonneg h2]

/-- **Cut-off independence of the launch curves.** For two settings of the same metric there is
`δ > 0` such that the two cut-off flows from every launch datum `launch g τ z`, `z ≠ 0`, agree for
`|t| < δ`: the curve of the second stays where both pairs of bumps are `1`. -/
theorem cutFlow_launch_eq_of_settings (h₁ : NormalExpSetting g τ ρ₁ V₁)
    (h₂ : NormalExpSetting g τ ρ₂ V₂) :
    ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ρ₁ ∧ ∀ z : E3, z ≠ 0 → ∀ t ∈ Ioo (-δ) δ,
      cutFlow g τ ρ₁ V₁ (launch g τ z) t = cutFlow g τ ρ₂ V₂ (launch g τ z) t := by
  obtain ⟨K, hK⟩ := exists_lipschitz_cutField h₁
  obtain ⟨C, hC⟩ := exists_bound_cutField h₂
  have hρ₁ := h₁.ρ_pos
  have hρ₂ := h₂.ρ_pos
  have hτ := h₁.rc_pos
  set D := |C| + 1 with hD
  have hD0 : 0 < D := by positivity
  set m := min (min ρ₁ ρ₂) 1 with hm
  have hm0 : 0 < m := lt_min (lt_min hρ₁ hρ₂) one_pos
  refine ⟨m / D, div_pos hm0 hD0, ?_, ?_, ?_⟩
  · exact (div_le_self hm0.le (by linarith [abs_nonneg C])).trans (min_le_right _ _)
  · exact (div_le_self hm0.le (by linarith [abs_nonneg C])).trans
      ((min_le_left _ _).trans (min_le_left _ _))
  intro z hz t ht
  have hδ1 : m / D ≤ 1 :=
    (div_le_self hm0.le (by linarith [abs_nonneg C])).trans (min_le_right _ _)
  have hI : Ioo (-(m / D)) (m / D) ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo (by linarith) hδ1
  set q := launch g τ z with hq
  have hp : q.1 ∈ sphere (0 : E3) τ := sphereProj3D_mem_sphere hτ hz
  have hpn : ‖q.1‖ = τ := by simpa using hp
  -- the second curve stays where both bumps are one
  have hstay : ∀ s ∈ Ioo (-(m / D)) (m / D),
      cutField g τ ρ₂ V₂ (cutFlow g τ ρ₂ V₂ q s) = cutField g τ ρ₁ V₁ (cutFlow g τ ρ₂ V₂ q s) := by
    intro s hs
    have hsI : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hI hs)
    have hb := norm_cutFlow_sub_le h₂ hC q hsI
    have hs' : |s| < m / D := abs_lt.2 ⟨hs.1, hs.2⟩
    have hCs : C * |s| ≤ m := by
      calc C * |s| ≤ D * |s| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); linarith [le_abs_self C]
        _ ≤ D * (m / D) := by apply mul_le_mul_of_nonneg_left hs'.le hD0.le
        _ = m := by field_simp
    set x := cutFlow g τ ρ₂ V₂ q s
    have h1 : ‖x.1 - q.1‖ ≤ m := ((norm_fst_le (x - q)).trans hb).trans hCs
    have h2 : ‖x.2 - q.2‖ ≤ m := ((norm_snd_le (x - q)).trans hb).trans hCs
    have hpos : |‖x.1‖ - τ| ≤ m := by
      rw [← hpn]; exact (abs_norm_sub_norm_le _ _).trans h1
    have hv : ∀ Vi : ℝ, ‖q.2‖ ≤ Vi → ‖x.2‖ ≤ Vi + 1 := fun Vi hVi => by
      have := norm_le_norm_add_norm_sub' x.2 q.2
      linarith [min_le_right (min ρ₁ ρ₂) 1]
    have hq2₁ : ‖q.2‖ ≤ V₁ := h₁.speed _ hp
    have hq2₂ : ‖q.2‖ ≤ V₂ := h₂.speed _ hp
    rw [cutField_eq_geodesicField h₂ (hpos.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (hv V₂ hq2₂),
      cutField_eq_geodesicField h₁ (hpos.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (hv V₁ hq2₁)]
  have h0 : (0 : ℝ) ∈ Ioo (-(m / D)) (m / D) := ⟨by linarith [div_pos hm0 hD0], div_pos hm0 hD0⟩
  have huniq := ODE_solution_unique_of_mem_Ioo (v := fun _ => cutField g τ ρ₁ V₁)
    (s := fun _ => univ) (K := K) (fun _ _ => hK.lipschitzOnWith) h0
    (fun s hs => ⟨hasDerivAt_cutFlow h₁ q (hI hs), mem_univ _⟩)
    (fun s hs => ⟨by rw [← hstay s hs]; exact hasDerivAt_cutFlow h₂ q (hI hs), mem_univ _⟩)
    (by rw [cutFlow_zero h₁, cutFlow_zero h₂])
  exact huniq ht

/-- **Cut-off independence of the normal exponential map**: two settings of the same metric give
the same `normalExp` on a thin annulus. -/
theorem normalExp_eq_of_settings (h₁ : NormalExpSetting g τ ρ₁ V₁)
    (h₂ : NormalExpSetting g τ ρ₂ V₂) :
    ∃ δ > 0, EqOn (normalExp g τ ρ₁ V₁) (normalExp g τ ρ₂ V₂) (annulus τ δ) := by
  obtain ⟨δ, hδ, -, hδρ, hE⟩ := cutFlow_launch_eq_of_settings h₁ h₂
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := ne_zero_of_mem_annulus (hδρ.trans h₁.ρ_lt.le) hz
  have ht : τ - ‖z‖ ∈ Ioo (-δ) δ := by
    have := abs_lt.1 (show |‖z‖ - τ| < δ from hz); constructor <;> linarith
  simp only [normalExp, hE z hz0 _ ht]

/-- On an open set where two maps agree, so do their derivatives. -/
theorem fderiv_eq_of_eqOn_open {f₁ f₂ : E3 → E3} {s : Set E3} (hs : IsOpen s) (h : EqOn f₁ f₂ s)
    {y : E3} (hy : y ∈ s) : fderiv ℝ f₁ y = fderiv ℝ f₂ y :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hs.mem_nhds hy) h)

/-- The distance from `z ≠ 0` to its radial projection on `S_τ` is `|‖z‖ - τ|`. -/
theorem dist_sphereProj3D {z : E3} (hz : z ≠ 0) : dist z (sphereProj3D τ z) = |‖z‖ - τ| := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : z - sphereProj3D τ z = (1 - τ * ‖z‖⁻¹) • z := by
    rw [sphereProj3D, smul_smul, sub_smul, one_smul]
  rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, ← abs_of_pos hzn, ← abs_mul,
    abs_of_pos hzn]
  congr 1
  field_simp

/-- A thin annulus around `S_τ` lies in every open set containing `S_τ`. -/
theorem exists_annulus_subset {U : Set E3} (hτ : 0 < τ) (hU : IsOpen U)
    (hSU : sphere (0 : E3) τ ⊆ U) : ∃ ε > 0, annulus τ ε ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_sphere (0 : E3) τ).exists_thickening_subset_open hU hSU
  refine ⟨min ε τ, lt_min hε hτ, fun z hz => hεU ?_⟩
  have hz0 : z ≠ 0 := ne_zero_of_mem_annulus (min_le_right ε τ) hz
  rw [Metric.mem_thickening_iff]
  refine ⟨sphereProj3D τ z, sphereProj3D_mem_sphere hτ hz0, ?_⟩
  rw [dist_sphereProj3D hz0]
  exact lt_of_lt_of_le hz (min_le_left _ _)

/-! ## The field does not depend on the choice -/

/-- `e⁻¹` of a good inverse maps a thin annulus into any given thin annulus. -/
theorem GoodInverse.exists_symm_mapsTo {e : OpenPartialHomeomorph E3 E3}
    (he : GoodInverse g τ ρ V e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, annulus τ ε ⊆ e.target ∧ MapsTo e.symm (annulus τ ε) (annulus τ δ) := by
  obtain ⟨h, η, ht, hs, hE, ε₀, hε₀, hεt⟩ := he
  have hτ := h.rc_pos
  have hU : IsOpen (e.target ∩ e.symm ⁻¹' annulus τ δ) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_annulus τ δ)
  have hS : sphere (0 : E3) τ ⊆ e.target ∩ e.symm ⁻¹' annulus τ δ := by
    intro p hp
    have hpn : ‖p‖ = τ := by simpa using hp
    have hps : p ∈ e.source := by
      rw [hs]; change |‖p‖ - τ| < η; rw [hpn, sub_self, abs_zero]; exact ht.pos
    have hep : e p = p := (hE hps).trans (normalExp_of_mem_sphere h hp)
    have ht' : p ∈ e.target := hep ▸ e.map_source hps
    refine ⟨ht', ?_⟩
    change |‖e.symm p‖ - τ| < δ
    have : e.symm p = p := by
      conv_lhs => rw [← hep]
      exact e.left_inv hps
    rw [this, hpn, sub_self, abs_zero]; exact hδ
  obtain ⟨ε, hε, hεU⟩ := exists_annulus_subset hτ hU hS
  exact ⟨ε, hε, fun z hz => (hεU hz).1, fun z hz => (hεU hz).2⟩

/-- **Two good inverses give the same field on a thin annulus**, with the same `e⁻¹`. -/
theorem fieldOf_eq {e₁ e₂ : OpenPartialHomeomorph E3 E3} (he₁ : GoodInverse g τ ρ₁ V₁ e₁)
    (he₂ : GoodInverse g τ ρ₂ V₂ e₂) :
    ∃ ε > 0, ∀ z ∈ annulus τ ε, e₁.symm z = e₂.symm z ∧
      fieldOf g τ ρ₁ V₁ e₁ z = fieldOf g τ ρ₂ V₂ e₂ z := by
  obtain ⟨δ, hδ, hEq⟩ := normalExp_eq_of_settings he₁.1 he₂.1
  have hη₁ : ∃ η₁, IsNormalTube g τ ρ₁ V₁ η₁ ∧ e₁.source = annulus τ η₁ := by
    obtain ⟨-, η₁, ht₁, hs₁, -⟩ := he₁; exact ⟨η₁, ht₁, hs₁⟩
  obtain ⟨η₁, ht₁, hs₁⟩ := hη₁
  set δ' := min δ η₁ with hδ'
  obtain ⟨ε, hε, hεt, hmaps⟩ := he₂.exists_symm_mapsTo (lt_min hδ ht₁.pos)
  obtain ⟨-, -, -, -, hE₁, -⟩ := he₁
  obtain ⟨-, η₂, ht₂, hs₂, hE₂, -⟩ := he₂
  refine ⟨ε, hε, fun z hz => ?_⟩
  set y := e₂.symm z with hy
  have hyA : y ∈ annulus τ δ' := hmaps hz
  have hyA' : |‖y‖ - τ| < δ' := hyA
  have hyδ : y ∈ annulus τ δ := show |‖y‖ - τ| < δ from lt_of_lt_of_le hyA' (min_le_left _ _)
  have hy₁ : y ∈ e₁.source := by
    rw [hs₁]; exact show |‖y‖ - τ| < η₁ from lt_of_lt_of_le hyA' (min_le_right _ _)
  have hy₂ : y ∈ e₂.source := e₂.map_target (hεt hz)
  have hzy : e₁ y = z := by
    rw [hE₁ hy₁, hEq hyδ, ← hE₂ hy₂, hy, e₂.right_inv (hεt hz)]
  have hsy : e₁.symm z = y := by rw [← hzy]; exact e₁.left_inv hy₁
  refine ⟨hsy, ?_⟩
  simp only [fieldOf, hsy, ← hy]
  rw [fderiv_eq_of_eqOn_open (isOpen_annulus τ δ) hEq hyδ]

/-- **The normal field, for any good inverse** (review N2: users never unfold the choice). On a
thin annulus: `N z = D E (y) ŷ` with `y = e⁻¹ z` and `E y = z`; `N` is `g`-unit; and `N` is
`g`-orthogonal to `D E (y) w` for every `w ⊥ y` (the level spheres of the normal chart). -/
theorem normalField_spec {e : OpenPartialHomeomorph E3 E3} (he : GoodInverse g τ ρ V e) :
    ∃ ε > 0, ∀ z ∈ annulus τ ε, e.symm z ∈ e.source ∧ normalExp g τ ρ V (e.symm z) = z ∧
      normalField g τ z = fieldOf g τ ρ V e z ∧ g z (normalField g τ z) (normalField g τ z) = 1 ∧
      ∀ w : E3, inner ℝ (e.symm z) w = 0 →
        g z (normalField g τ z) (fderiv ℝ (normalExp g τ ρ V) (e.symm z) w) = 0 := by
  classical
  have hex : ∃ x : (ℝ × ℝ) × OpenPartialHomeomorph E3 E3, GoodInverse g τ x.1.1 x.1.2 x.2 :=
    ⟨((ρ, V), e), he⟩
  obtain ⟨ε₁, hε₁, hf⟩ := fieldOf_eq hex.choose_spec he
  obtain ⟨h, η, ht, hs, hE, ε₂, hε₂, hεt⟩ := he
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz => ?_⟩
  have hz' : |‖z‖ - τ| < min ε₁ ε₂ := hz
  have hz₁ : z ∈ annulus τ ε₁ := show |‖z‖ - τ| < ε₁ from lt_of_lt_of_le hz' (min_le_left _ _)
  have hzt : z ∈ e.target :=
    hεt (show |‖z‖ - τ| < ε₂ from lt_of_lt_of_le hz' (min_le_right _ _))
  have hys : e.symm z ∈ e.source := e.map_target hzt
  have hEz : normalExp g τ ρ V (e.symm z) = z := by rw [← hE hys, e.right_inv hzt]
  have hN : normalField g τ z = fieldOf g τ ρ V e z := by
    simp only [normalField, hex, ↓reduceDIte]; exact (hf z hz₁).2
  have hyA : e.symm z ∈ annulus τ η := by rw [← hs]; exact hys
  obtain ⟨hu, ho⟩ := normalExp_gauss h ht hyA
  rw [hEz] at hu ho
  refine ⟨hys, hEz, hN, ?_, fun w hw => ?_⟩
  · rw [hN]; exact hu
  · rw [hN]; exact ho w hw

end MathlibExt.Analysis.Scattering.LevelNormalField3D
