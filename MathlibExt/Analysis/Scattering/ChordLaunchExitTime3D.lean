/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordTransversalExit3D
public import MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D

/-!
# Launch chords and their first exit time (BR-12c-2, V1-ii)

For a `C²` pointwise-coercive metric `G` with the collar bounds on `r₀ ≤ ‖x‖ ≤ R'`, a point `p`
of `S_{r_c}` and a depth `0 < δ ≤ r_c - r₀`: every `G`-unit launch `(z, v)` with `z` near `p`
and small radial slope `⟪z, v⟫² ≤ σ² ‖z‖² ‖v‖²` lies on a unit chord of the shell
`r_c - δ ≤ ‖x‖ ≤ R'` with both ends on `S_{R'}`, and ONE function of the launch, #1634's first
exit time `exitT hX R' (z, v)` of the cut-off spray `geoField (cutAccel R' V G)`, is the time
`T - t₀` from the launch to the forward exit.

This is the body of `LaunchChordsOn G DG (r_c - δ) R' exitT U σ` (#1632's `VecThinCapHybrid3D`
@ `a082080977`), written out because that branch is not below this one, for every `U` inside the
ball `B(p, ρ₀)`.

## Main results

* `chordSpeed c₀ = √(1 / c₀)`: on the shell every `G`-unit vector has `‖v‖ ≤ chordSpeed c₀`, so
  the cut-off `cutAccel R' (chordSpeed c₀) G` is the geodesic acceleration along every chord.
* `fwdFlow_eq_chord`: the cut-off flow from `(γ t₀, γ' t₀)` is `(γ, γ')` shifted by `t₀`, up to the
  forward exit (ODE uniqueness, `fwdFlow_eq_of_solution`).
* `exitT_eq_chord`: hence `exitT hX R' (γ t₀, γ' t₀) = T - t₀` when `γ` is strictly inside
  `S_{R'}` on `(-T, T)` and `t₀ ∈ (-T, T)`.
* `launchChords_exitT`: the `LaunchChordsOn` body, for a given Lipschitz constant of the cut-off
  spray, with `σ = slope₀` and `ρ₀ = radius₀` of #1637 at offset `d = 0`.
* `exists_launchChords`: the same with `∃ σ ρ₀ exitT`, in the form the V1c assembly asks for.

## References

No mathematical novelty is claimed: ODE uniqueness and #1637's chords.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ChordExitTimeSmooth3D
open MathlibExt.Analysis.Scattering.ChordTransversalExit3D

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D

variable {G : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}

/-- The speed bound of `G`-unit vectors on the shell: `c₀ ‖v‖² ≤ 1` gives `‖v‖ ≤ √(1 / c₀)`. -/
def chordSpeed (c₀ : ℝ) : ℝ := √(1 / c₀)

lemma norm_le_chordSpeed (hc₀ : 0 < c₀) (hg : CollarMetricBounds G Dg r₀ R c₀ C M) {x v : E3}
    (hx : x ∈ outerShell3D r₀ R) (hv : G x v v = 1) : ‖v‖ ≤ chordSpeed c₀ := by
  have h := hg.lower x hx v
  rw [hv] at h
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hc₀]; linarith

/-- A unit geodesic of the shell `r₀ .. R` that stays in `‖x‖ ≥ r₁` is one of the shell
`r₁ .. R`. -/
lemma IsUnitShellGeodesic3D.of_ge {γ γ' γ'' : ℝ → E3} {τ r₁ : ℝ}
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r₀ R τ) (h : ∀ t ∈ Icc (-τ) τ, r₁ ≤ ‖γ t‖) :
    IsUnitShellGeodesic3D G Dg γ γ' γ'' r₁ R τ :=
  ⟨hγ.hτ, fun t ht => ⟨h t ht, (hγ.in_shell t ht).2⟩, hγ.hasDeriv_γ, hγ.hasDeriv_γ', hγ.ode,
    hγ.unit⟩

section Flow

variable {K : ℝ≥0} (hX : LipschitzWith K (geoField (cutAccel R (chordSpeed c₀) G)))

/-- Along a unit geodesic of the shell the cut-off acceleration is the geodesic one. -/
lemma cutAccel_eq (hR : 0 < R) (hc₀ : 0 < c₀) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hG2 : ContDiff ℝ 2 G) (hco : PointwiseCoercive G) {γ γ' γ'' : ℝ → E3} {τ : ℝ}
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r₀ R τ) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    cutAccel R (chordSpeed c₀) G (γ t) (γ' t) = γ'' t := by
  have hs := hγ.in_shell t ht
  refine eq_of_coercive hc₀ (hg.lower _ hs) fun w => ?_
  have h1 := cutAccel_spec hR hg hG2 hco hs (norm_le_chordSpeed hc₀ hg hs (hγ.unit t ht)) w
  have h2 := hγ.ode t ht w
  linarith

/-- **The cut-off flow follows the chord.** From `(γ t₀, γ' t₀)`, for times up to `τ - t₀`. -/
theorem fwdFlow_eq_chord (hR : 0 < R) (hc₀ : 0 < c₀) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hG2 : ContDiff ℝ 2 G) (hco : PointwiseCoercive G) {γ γ' γ'' : ℝ → E3} {τ t₀ : ℝ}
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r₀ R τ) (ht₀ : t₀ ∈ Icc (-τ) τ) {t : ℝ}
    (ht : t ∈ Icc 0 (τ - t₀)) :
    fwdFlow hX (γ t₀, γ' t₀) t = (γ (t₀ + t), γ' (t₀ + t)) := by
  have hm : MapsTo (fun s : ℝ => t₀ + s) (Icc 0 (τ - t₀)) (Icc (-τ) τ) := fun s hs =>
    ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2]⟩
  have hd : ∀ s, HasDerivWithinAt (fun s : ℝ => t₀ + s) 1 (Icc 0 (τ - t₀)) s := fun s =>
    ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
  refine fwdFlow_eq_of_solution hX (α := fun s => (γ (t₀ + s), γ' (t₀ + s))) (by simp)
    (fun s hs => ?_) ht
  have h1 := (hγ.hasDeriv_γ _ (hm hs)).scomp s (hd s) hm
  have h2 := (hγ.hasDeriv_γ' _ (hm hs)).scomp s (hd s) hm
  rw [one_smul] at h1 h2
  have h3 := h1.prodMk h2
  have e : geoField (cutAccel R (chordSpeed c₀) G) (γ (t₀ + s), γ' (t₀ + s)) =
      (γ' (t₀ + s), γ'' (t₀ + s)) := by
    simp only [geoField]
    rw [cutAccel_eq hR hc₀ hg hG2 hco hγ (hm hs)]
  convert h3 using 1
  · rfl

/-- **The first exit time is the chord's.** If `γ` is strictly inside `S_R` on `(-τ, τ)`,
reaches it at `τ`, and `t₀ ∈ (-τ, τ)`, then `exitT hX R (γ t₀, γ' t₀) = τ - t₀`. -/
theorem exitT_eq_chord (hR : 0 < R) (hc₀ : 0 < c₀) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hG2 : ContDiff ℝ 2 G) (hco : PointwiseCoercive G) {γ γ' γ'' : ℝ → E3} {τ t₀ : ℝ}
    (hγ : IsUnitShellGeodesic3D G Dg γ γ' γ'' r₀ R τ) (ht₀ : t₀ ∈ Ioo (-τ) τ)
    (hτR : ‖γ τ‖ = R) (hin : ∀ t ∈ Ioo (-τ) τ, ‖γ t‖ < R) :
    exitT hX R (γ t₀, γ' t₀) = τ - t₀ := by
  have ht₀' : t₀ ∈ Icc (-τ) τ := Ioo_subset_Icc_self ht₀
  have hfl := fun {t : ℝ} (ht : t ∈ Icc 0 (τ - t₀)) =>
    fwdFlow_eq_chord hX hR hc₀ hg hG2 hco hγ ht₀' ht
  refine IsLeast.csInf_eq ⟨⟨by linarith [ht₀.2], ?_⟩, fun t ht => ?_⟩
  · rw [hfl ⟨by linarith [ht₀.2], le_rfl⟩]
    simp only [add_sub_cancel, hτR, le_refl]
  · by_contra hlt
    push Not at hlt
    have htI : t ∈ Icc 0 (τ - t₀) := ⟨ht.1, hlt.le⟩
    have h1 := ht.2
    rw [hfl htI] at h1
    have h2 := hin (t₀ + t) ⟨by linarith [ht.1, ht₀.1], by linarith⟩
    exact absurd h1 (not_le.2 h2)

end Flow

/-! ## The launch chords -/

section Launch

variable {p : E3} {r_c δ : ℝ} {K : ℝ≥0}

/-- **Launch chords with the first exit time** (the body of `LaunchChordsOn`). For every Lipschitz
constant `K` of the cut-off spray, every `G`-unit launch at `z ∈ B(p, ρ₀)` with radial slope at
most `σ₀` lies on a unit chord of the shell `r_c - δ ≤ ‖x‖ ≤ R` with both ends on `S_R`, and the
forward exit time `exitT hX R (z, v)` is `T - t₀`. Here `σ₀ = slope₀ c₀ C M R 0 δ` and
`ρ₀ = radius₀ c₀ C M R r_c 0 δ` (#1637 at offset `0`). -/
theorem launchChords_exitT (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hG2 : ContDiff ℝ 2 G) (hco : PointwiseCoercive G) (hr₀ : 0 ≤ r₀) (hp : ‖p‖ = r_c)
    (hrc : r_c < R) (hδ : 0 < δ) (hδr : δ ≤ r_c - r₀)
    (hX : LipschitzWith K (geoField (cutAccel R (chordSpeed c₀) G))) :
    ∀ z ∈ ball p (radius₀ c₀ C M R r_c 0 δ), ∀ v : E3, G z v v = 1 →
      inner ℝ z v ^ 2 ≤ slope₀ c₀ C M R 0 δ ^ 2 * ‖z‖ ^ 2 * ‖v‖ ^ 2 →
      ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D G Dg γ γ' γ'' (r_c - δ) R T ∧
        ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧ t₀ ∈ Icc (-T) T ∧ γ t₀ = z ∧ γ' t₀ = v ∧
        exitT hX R (z, v) = T - t₀ := by
  intro z hz v hunit hslope
  have hR : 0 < R := by linarith [norm_nonneg p]
  obtain ⟨K', hK0, hK⟩ := exists_derivLipschitz_of_contDiff hG2 hR hg
  have hs : inner ℝ (z + (0 : ℝ) • p) v ^ 2 ≤
      slope₀ c₀ C M R 0 δ ^ 2 * ‖z + (0 : ℝ) • p‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa only [zero_smul, add_zero] using hslope
  obtain ⟨γ, γ', γ'', T, t₀, hu, hmT, hT, ht₀, h0, h0', hge, hin, -, -⟩ :=
    exists_transversal_unit_chord hc₀ hC hM hK0 hconv hg hK hp hrc le_rfl hδ hr₀
      (by linarith) hz hunit hs
  refine ⟨γ, γ', γ'', T, t₀, IsUnitShellGeodesic3D.of_ge hu hge, hmT, hT,
    Ioo_subset_Icc_self ht₀, h0, h0', ?_⟩
  rw [← h0, ← h0']
  exact exitT_eq_chord hX hR hc₀ hg hG2 hco hu ht₀ hT hin

/-- **The V1c form**: some slope `σ > 0`, radius `ρ₀ > 0` and one exit-time function, the
first exit time of the cut-off spray, such that the `LaunchChordsOn` body holds on every
`U ⊆ B(p, ρ₀)`. -/
theorem exists_launchChords (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds G Dg r₀ R c₀ C M)
    (hG2 : ContDiff ℝ 2 G) (hco : PointwiseCoercive G) (hr₀ : 0 ≤ r₀) (hp : ‖p‖ = r_c)
    (hrc : r_c < R) (hδ : 0 < δ) (hδr : δ ≤ r_c - r₀) :
    ∃ (σ ρ₀ : ℝ) (exitT' : E3 → E3 → ℝ), 0 < σ ∧ 0 < ρ₀ ∧ ∀ U ⊆ ball p ρ₀,
      ∀ z ∈ U, ∀ v : E3, G z v v = 1 → inner ℝ z v ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 * ‖v‖ ^ 2 →
        ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D G Dg γ γ' γ'' (r_c - δ) R T ∧
          ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧ t₀ ∈ Icc (-T) T ∧ γ t₀ = z ∧ γ' t₀ = v ∧
          exitT' z v = T - t₀ := by
  have hR : 0 < R := by linarith [norm_nonneg p]
  obtain ⟨K, hX⟩ := exists_lipschitz_geoField_cutAccel (R := R) (V := chordSpeed c₀) hG2 hco
  exact ⟨slope₀ c₀ C M R 0 δ, radius₀ c₀ C M R r_c 0 δ, fun z v => exitT hX R (z, v),
    slope₀_pos hc₀ hC hconv hR le_rfl hδ, radius₀_pos hc₀ hC hconv hrc le_rfl hδ,
    fun U hU z hz => launchChords_exitT hc₀ hC hM hconv hg hG2 hco hr₀ hp hrc hδ hδr hX z
      (hU hz)⟩

end Launch

end MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D
