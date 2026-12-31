/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShellConvexExtension3D

/-!
# Chords of an extension with convex spheres carry the data of the inner metric

NOTE_CONVEX_EXTENSION §4 with the 22:30Z radii. Let `G = g` on the open ball `‖z‖ < R₀ + ε/2`
and let every sphere `S_τ`, `τ ≥ τlo` (`τlo ≤ R₀`), be strictly `G`-convex. Then along a
`G`-geodesic `‖γ‖²` has no interior local maximum at a level `≥ τlo`, so a `G`-chord of the ball
`R` meets the closed ball `R₀ + ε/3` in ONE interval, on which it is a `g`-geodesic with ends on
the sphere `R₀ + ε/3`, i.e. a `g`-chord of the closed ball `R₀ + ε/4`. With `f = 0` off
`Mset ⊆ closedBall 0 R₀`:

* `nullG_of_innerChordData`: `NullG (R₀ + ε/4) g f → NullG R G f`.

On the way:

* `accel_eq_neg_chrBil`: the geodesic acceleration of `IsGGeodesicOn` is `-Γ(γ', γ')`.
* `energy_const`: `G(γ)(γ', γ')` is constant along a `G`-geodesic (Koszul formula).
* `not_isMaxOn_of_sphereConvex`: no interior maximum of `‖γ‖²` at a level `≥ τlo`.
* `chr_congr`: `Γ` depends only on the germ of the metric.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D

open Set Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e chr chrL dg gmat Form3D
  isUnit_det_gmat)
open MathlibExt.Analysis.Scattering.ShellGlobalChart3D (chrBil chrBil_apply IsGGeodesicOn IsChord
  IgRay NullG metric_pos)
open MathlibExt.Analysis.Scattering.ShellConvexExtension3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The acceleration and the germ of `Γ` -/

lemma accel_eq_neg_chrBil (G : Form3D) (z u : E3) :
    (WithLp.toLp 2 fun k => -∑ i, ∑ j, chr G z k i j * u i * u j : E3) = -chrBil G z u u := by
  rw [chrBil_apply]
  ext k
  fin_cases k <;> simp [e, Fin.sum_univ_three]

/-- `Γ` at `z` depends only on the germ of the metric at `z`. -/
lemma chr_congr {G g : Form3D} {z : E3} (h : G =ᶠ[𝓝 z] g) : chr G z = chr g z := by
  funext k i j
  simp only [chr, chrL, dg, gmat, h.eq_of_nhds, h.fderiv_eq]

/-! ## Energy -/

/-- **Energy conservation.** `G(γ)(γ', γ')` is constant along a `G`-geodesic. -/
theorem energy_const {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) {γ γ' : ℝ → E3}
    {a b : ℝ} (h : IsGGeodesicOn G γ γ' a b) :
    ∀ t ∈ Icc a b, G (γ t) (γ' t) (γ' t) = G (γ a) (γ' a) (γ' a) := by
  have hdiff : Differentiable ℝ G := hG.smooth.differentiable (by norm_num)
  have hder : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => G (γ s) (γ' s) (γ' s)) 0 (Icc a b) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := h t ht
    have hc := HasFDerivAt.comp_hasDerivWithinAt (l := G) (f := γ) t (hdiff (γ t)).hasFDerivAt h1
    have hE := (hc.clm_apply h2).clm_apply h2
    rw [accel_eq_neg_chrBil] at hE
    have hdet := isUnit_det_gmat (metric_pos hG) (γ t)
    have hk := metric_chrBil hG.symm hdet (γ' t) (γ' t)
    have hval : fderiv ℝ G (γ t) (γ' t) (γ' t) (γ' t) +
        G (γ t) (-chrBil G (γ t) (γ' t) (γ' t)) (γ' t) +
          G (γ t) (γ' t) (-chrBil G (γ t) (γ' t) (γ' t)) = 0 := by
      rw [hG.symm (γ t) (-chrBil G (γ t) (γ' t) (γ' t)) (γ' t), map_neg, hk]
      ring
    refine hE.congr_deriv ?_
    simp only [Function.comp_apply, ContinuousLinearMap.add_apply]
    exact hval
  intro t ht
  refine constant_of_has_deriv_right_zero (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin ?_) t ht
  exact mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)

/-- On a geodesic whose velocity vanishes once, the velocity vanishes everywhere. -/
theorem velocity_ne_zero {G : Form3D} (hG : ThinCapDefs3D.SmoothMetric G) {γ γ' : ℝ → E3}
    {a b : ℝ} (h : IsGGeodesicOn G γ γ' a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (h0 : γ' t₀ = 0) :
    ∀ t ∈ Icc a b, γ' t = 0 := by
  have hE := energy_const hG h
  have ha : G (γ a) (γ' a) (γ' a) = 0 := by rw [← hE t₀ ht₀, h0]; simp
  intro t ht
  by_contra hne
  have := metric_pos hG (γ t) (γ' t) hne
  rw [hE t ht, ha] at this
  exact lt_irrefl _ this

/-- A geodesic with zero velocity is constant. -/
theorem const_of_velocity_zero {G : Form3D} {γ γ' : ℝ → E3} {a b : ℝ}
    (h : IsGGeodesicOn G γ γ' a b) (h0 : ∀ t ∈ Icc a b, γ' t = 0) :
    ∀ t ∈ Icc a b, γ t = γ a := by
  refine constant_of_has_deriv_right_zero (fun s hs => (h s hs).1.continuousWithinAt)
    (fun s hs => ?_)
  have h1 := (h s (Ico_subset_Icc_self hs)).1
  rw [h0 s (Ico_subset_Icc_self hs)] at h1
  exact h1.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))

/-! ## No interior maximum of `‖γ‖²` -/

/-- **No interior maximum.** If every sphere of radius `≥ τlo` is strictly `G`-convex, then along a
`G`-geodesic with nonvanishing velocity `t ↦ ⟪γ t, γ t⟫` has no maximum on `[t₁, t₂]` at an interior
time `t*` with `τlo ≤ ‖γ t*‖`. -/
theorem not_isMaxOn_of_sphereConvex {G : Form3D} {τlo : ℝ} (hconv : SpheresConvexFrom G τlo)
    {γ γ' : ℝ → E3} {a b : ℝ} (h : IsGGeodesicOn G γ γ' a b)
    (hne : ∀ t ∈ Icc a b, γ' t ≠ 0) {t₁ t₂ ts : ℝ} (h₁ : a ≤ t₁) (h₂ : t₂ ≤ b)
    (hts : ts ∈ Ioo t₁ t₂) (hmax : IsMaxOn (fun t => inner ℝ (γ t) (γ t)) (Icc t₁ t₂) ts)
    (hτ : τlo ≤ ‖γ ts‖) : False := by
  -- interior derivatives
  have hIoo : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t ∧ HasDerivAt γ' (-chrBil G (γ t) (γ' t) (γ' t)) t := by
    intro t ht
    have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    obtain ⟨h1, h2⟩ := h t (Ioo_subset_Icc_self ht)
    rw [accel_eq_neg_chrBil] at h2
    exact ⟨h1.hasDerivAt hn, h2.hasDerivAt hn⟩
  set ρ : ℝ → ℝ := fun t => inner ℝ (γ t) (γ t)
  set q : ℝ → ℝ := fun t => 2 * inner ℝ (γ t) (γ' t)
  have hρ : ∀ t ∈ Ioo a b, HasDerivAt ρ (q t) t := by
    intro t ht
    have := (hIoo t ht).1.inner ℝ (hIoo t ht).1
    convert this using 1
    simp only [q, real_inner_comm (γ' t) (γ t)]; ring
  have hq : ∀ t ∈ Ioo a b, HasDerivAt q (2 * sphereForm G (γ t) (γ' t)) t := by
    intro t ht
    have := ((hIoo t ht).1.inner ℝ (hIoo t ht).2).const_mul 2
    convert this using 1
    simp only [sphereForm, inner_neg_right, real_inner_self_eq_norm_sq]; ring
  have htsab : ts ∈ Ioo a b := ⟨lt_of_le_of_lt h₁ hts.1, lt_of_lt_of_le hts.2 h₂⟩
  -- Fermat: q ts = 0
  have hloc : IsLocalMax ρ ts := hmax.isLocalMax (Icc_mem_nhds hts.1 hts.2)
  have hq0 : q ts = 0 := hloc.hasDerivAt_eq_zero (hρ ts htsab)
  have htan : inner ℝ (γ ts) (γ' ts) = 0 := by
    have : 2 * inner ℝ (γ ts) (γ' ts) = 0 := hq0
    linarith
  have hpos : 0 < 2 * sphereForm G (γ ts) (γ' ts) := by
    have := hconv (γ ts) hτ (γ' ts) (hne ts (Ioo_subset_Icc_self htsab)) htan
    linarith
  -- q > 0 just to the right of ts
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hq ts htsab)
  have hev : ∀ᶠ t in 𝓝[>] ts, 0 < slope q ts t :=
    (hslope.eventually (lt_mem_nhds hpos)).filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set u' := min u t₂
  have hu' : ts < u' := lt_min hu hts.2
  set t₀ := (ts + u') / 2
  have ht₀ : ts < t₀ := by simp only [t₀]; linarith
  have ht₀u : t₀ < u' := by simp only [t₀]; linarith
  have hu't₂ : u' ≤ t₂ := min_le_right _ _
  have huu : u' ≤ u := min_le_left _ _
  have hqpos : ∀ x ∈ Ioo ts t₀, 0 < q x := by
    intro x hx
    have hs : 0 < slope q ts x := hsub ⟨hx.1, by linarith [hx.2]⟩
    rw [slope_def_field, hq0, sub_zero] at hs
    have hd : 0 < x - ts := by linarith [hx.1]
    exact (div_pos_iff_of_pos_right hd).1 hs
  have hsub' : Icc ts t₀ ⊆ Ioo a b := fun x hx =>
    ⟨lt_of_lt_of_le htsab.1 hx.1, by linarith [hx.2, h₂]⟩
  have hmono : StrictMonoOn ρ (Icc ts t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hρ x (hsub' hx)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hρ x (hsub' (Ioo_subset_Icc_self hx))).deriv]
    exact hqpos x hx
  have hlt : ρ ts < ρ t₀ :=
    hmono ⟨le_rfl, ht₀.le⟩ ⟨ht₀.le, le_rfl⟩ ht₀
  have hle : ρ t₀ ≤ ρ ts := hmax ⟨by linarith [hts.1], by linarith⟩
  linarith

/-! ## The transfer -/

/-- **Chord data of `g` give chord data of the extension `G`** (NOTE §4, fixes 22:30Z). -/
theorem nullG_of_innerChordData {g G : Form3D} {f : E3 → Sym6} {Mset : Set E3}
    {R₀ ε R τlo : ℝ} (hG : ThinCapDefs3D.SmoothMetric G)
    (hgG : ∀ z : E3, ‖z‖ < R₀ + ε / 2 → G z = g z) (hconv : SpheresConvexFrom G τlo)
    (hτ : τlo ≤ R₀) (hε : 0 < ε) (hR : R₀ + ε / 2 ≤ R)
    (hM : Mset ⊆ Metric.closedBall 0 R₀) (hf : ∀ z ∉ Mset, f z = 0)
    (hdata : NullG (R₀ + ε / 4) g f) : NullG R G f := by
  intro γ γ' a b hch
  obtain ⟨hab, hgeo, ha, hb⟩ := hch
  set r₁ := R₀ + ε / 3
  have hr₁R : r₁ < R := by simp only [r₁]; linarith
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hgeo t ht).1.continuousWithinAt
  have hcontn : ContinuousOn (fun t => ‖γ t‖) (Icc a b) := continuous_norm.comp_continuousOn hcont
  -- f vanishes outside the closed ball `R₀`
  have hfz : ∀ z : E3, R₀ < ‖z‖ → f z = 0 := by
    intro z hz
    refine hf z fun hzM => ?_
    have := hM hzM
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  set T := {t ∈ Icc a b | ‖γ t‖ ≤ r₁}
  by_cases hT : T.Nonempty
  swap
  · -- the chord never comes near `M`: the integrand vanishes
    have hz : ∀ t ∈ Icc a b, f (γ t) = 0 := by
      intro t ht
      refine hfz _ ?_
      have : ¬ ‖γ t‖ ≤ r₁ := fun h' => hT ⟨t, ht, h'⟩
      simp only [r₁] at this; linarith
    simp only [IgRay]
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℂ)) fun t ht => by
      simp [hz t ht]]
    simp
  -- the interval `[a', b']`
  have hTb : BddBelow T := ⟨a, fun t ht => ht.1.1⟩
  have hTa : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  have hTc : IsClosed T := by
    have : T = Icc a b ∩ (fun t => ‖γ t‖) ⁻¹' Iic r₁ := rfl
    rw [this]
    exact hcontn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set a' := sInf T
  set b' := sSup T
  have ha'T : a' ∈ T := hTc.csInf_mem hT hTb
  have hb'T : b' ∈ T := hTc.csSup_mem hT hTa
  have ha'b' : a' ≤ b' := csInf_le_csSup hT hTb hTa
  have hsubI : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'T.1.1 hb'T.1.2
  -- velocity never vanishes (else the chord is constant, outside the ball)
  have hne : ∀ t ∈ Icc a b, γ' t ≠ 0 := by
    intro t ht h0
    have hc := const_of_velocity_zero hgeo (velocity_ne_zero hG hgeo ht h0) a' ha'T.1
    have := ha'T.2
    rw [hc] at this
    linarith
  -- outside `[a', b']` the chord is outside the closed ball `r₁`
  have hout : ∀ t ∈ Icc a b, t ∉ Icc a' b' → r₁ < ‖γ t‖ := by
    intro t ht htn
    by_contra hle
    push_neg at hle
    have htT : t ∈ T := ⟨ht, hle⟩
    exact htn ⟨csInf_le hTb htT, le_csSup hTa htT⟩
  -- inside `[a', b']` it stays in the closed ball `r₁` (no interior maximum)
  have hin : ∀ t ∈ Icc a' b', ‖γ t‖ ≤ r₁ := by
    intro t ht
    by_contra hgt
    push_neg at hgt
    obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ha'b')
      (((hcont.inner hcont) : ContinuousOn (fun s => inner ℝ (γ s) (γ s)) (Icc a b)).mono hsubI)
    have hρts : ‖γ t‖ ^ 2 ≤ ‖γ ts‖ ^ 2 := by
      have h' : inner ℝ (γ t) (γ t) ≤ inner ℝ (γ ts) (γ ts) := hmax ht
      rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h'
    have hts_big : r₁ < ‖γ ts‖ := by
      by_contra h'
      push_neg at h'
      have hlt : ‖γ ts‖ < ‖γ t‖ := lt_of_le_of_lt h' hgt
      nlinarith [norm_nonneg (γ ts), mul_pos (sub_pos.2 hlt)
        (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg _) hlt) (norm_nonneg (γ ts)))]
    have hends : ∀ s ∈ T, s ≠ ts := fun s hs hst => by
      rw [← hst] at hts_big; linarith [hs.2]
    have htsIoo : ts ∈ Ioo a' b' :=
      ⟨lt_of_le_of_ne hts.1 (hends a' ha'T), lt_of_le_of_ne hts.2 fun h' => hends b' hb'T h'.symm⟩
    exact not_isMaxOn_of_sphereConvex hconv hgeo hne ha'T.1.1 hb'T.1.2 htsIoo hmax
      (by simp only [r₁] at hts_big; linarith)
  -- the ends lie on the sphere `r₁`
  have ha'r : ‖γ a'‖ = r₁ := by
    have haa' : a ≤ a' := ha'T.1.1
    obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc' haa' (hcontn.mono (Icc_subset_Icc le_rfl
      ha'T.1.2)) ⟨ha'T.2, by linarith⟩
    have hcT : c ∈ T := ⟨⟨hc.1, hc.2.trans ha'T.1.2⟩, (show ‖γ c‖ = r₁ from hcv).le⟩
    have : a' ≤ c := csInf_le hTb hcT
    have hcv' : ‖γ c‖ = r₁ := hcv
    rw [← le_antisymm hc.2 this, hcv']
  have hb'r : ‖γ b'‖ = r₁ := by
    have hb'b : b' ≤ b := hb'T.1.2
    obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hb'b (hcontn.mono (Icc_subset_Icc hb'T.1.1
      le_rfl)) ⟨hb'T.2, by linarith⟩
    have hcT : c ∈ T := ⟨⟨hb'T.1.1.trans hc.1, hc.2⟩, (show ‖γ c‖ = r₁ from hcv).le⟩
    have : c ≤ b' := le_csSup hTa hcT
    have hcv' : ‖γ c‖ = r₁ := hcv
    rw [← le_antisymm this hc.1, hcv']
  -- on `[a', b']` the chord is a `g`-geodesic
  have hgeo' : IsGGeodesicOn g γ γ' a' b' := by
    intro t ht
    obtain ⟨h1, h2⟩ := hgeo t (hsubI ht)
    have hev : G =ᶠ[𝓝 (γ t)] g := by
      have hlt : ‖γ t‖ < R₀ + ε / 2 := by
        have := hin t ht; simp only [r₁] at this; linarith
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz
      exact hgG z hz
    rw [chr_congr hev] at h2
    exact ⟨h1.mono hsubI, h2.mono hsubI⟩
  have hchord : IsChord (R₀ + ε / 4) g γ γ' a' b' :=
    ⟨ha'b', hgeo', by rw [ha'r]; simp only [r₁]; linarith,
      by rw [hb'r]; simp only [r₁]; linarith⟩
  have h0 := hdata γ γ' a' b' hchord
  -- the two integrals agree
  simp only [IgRay] at h0 ⊢
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsubI
    fun t ht => by rw [hfz _ (by have := hout t ht.1 ht.2; simp only [r₁] at this; linarith)]; simp]
  rw [← h0]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  by_cases hft : f (γ t) = 0
  · simp [hft]
  · have hγM : γ t ∈ Mset := by_contra fun h' => hft (hf _ h')
    have hγR₀ := hM hγM
    rw [Metric.mem_closedBall, dist_zero_right] at hγR₀
    have h1 : γ t ∈ Metric.ball (0 : E3) R := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have h2 : γ t ∈ Metric.ball (0 : E3) (R₀ + ε / 4) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]

end MathlibExt.Analysis.Scattering.ShellConvexChordTransfer3D
