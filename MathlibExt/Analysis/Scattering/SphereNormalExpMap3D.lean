/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowSmoothDependence3D
public import MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Normal exponential map of a sphere and its thin-tube inverse (BR-NL-2, part NL-2a)

For a smooth metric `g` on `ℝ³`, symmetric and coercive near the sphere `Σ = S_{r_c}`, the
two-sided normal exponential map
`E_g z = γ_{r_c ẑ}(r_c - ‖z‖)`, where `γ_p` is the `g`-geodesic from `p ∈ Σ` with initial
velocity the inward unit `g`-normal `ν_g p`, sends the radial segment through `p` to the normal
geodesic through `p`. This file builds `E_g` and the facts the boundary-fixing normal gauge
`ψ = E_{g₂} ∘ E_{g₁}⁻¹` needs.

## Construction

The geodesic field is cut off by a smooth bump in `‖x‖²` (equal to `1` on `|‖x‖ - r_c| ≤ ρ`,
supported in `|‖x‖ - r_c| < 3ρ`) times a bump in `‖v‖²` (equal to `1` on `‖v‖ ≤ V + 1`,
supported in `‖v‖ < V + 2`, where `V` bounds `‖ν_g‖` on `Σ`), built from
`Real.smoothTransition`. The cut-off field `cutField` is smooth with compact support, so
Picard–Lindelöf gives a solution on `[-1, 1]` from every launch point
(`cutFlow`), and `ODE.contDiffOn_solutions` (#1723) makes the flow smooth in launch data and
time. For short times the curves from `Σ` stay where the bumps are `1`, so they are true
`g`-geodesics. Both metrics of a pair use the same bumps, so the cut-off fields agree wherever the
metrics agree.

## Main results

* `normalExp_of_mem_sphere`: `E_g p = p` on `Σ`.
* `exists_isNormalTube`: a width `η > 0` on whose annulus `E_g` is `C^∞`, the launch curves are
  `g`-geodesics, and `E_g` keeps the inner and the outer side of `Σ` (`IsNormalTube`).
* `hasFDerivAt_normalExp_sphere`: on `Σ`, `D E_g p v = v - ⟪p̂, v⟫ p̂ - ⟪p̂, v⟫ ν_g p`.
* `normalExp_eq_of_eqOn_outer`: if `g₁ = g₂` on `r_c ≤ ‖x‖ ≤ r_c + 3ρ`, then `E_{g₁} = E_{g₂}`
  on the outer half `r_c ≤ ‖z‖` of the tube (outward normal geodesics never see the inside).
* `fderiv_normalExp_eq_of_eqOn_outer`: then also `D E_{g₁} = D E_{g₂}` on `Σ`.
* `exists_normalExp_inverse`: on a thinner tube `E_g` is an open partial homeomorphism, smooth
  both ways, whose target contains an annulus around `Σ`.
* `normalExp_gauss`: the Gauss lemma, `E_g^* g` is in semigeodesic form: the radial unit vector
  has `g`-length `1` and is `g`-orthogonal to the spheres.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Ch. 6 (normal
  neighbourhoods, Gauss lemma).
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021) 1–95 (the normal gauge).
No novelty is claimed.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphereNormalExpMap3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A metric field on `ℝ³`. -/
abbrev Metric3 := E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ

/-- The open annulus `|‖z‖ - r_c| < η`. -/
def annulus (rc η : ℝ) : Set E3 := {z | |‖z‖ - rc| < η}

/-- The closed annulus `|‖z‖ - r_c| ≤ η`. -/
def closedAnnulus (rc η : ℝ) : Set E3 := {z | |‖z‖ - rc| ≤ η}

/-- Standing hypotheses: `g` smooth, symmetric and coercive on an open set containing the closed
annulus of half-width `3ρ` around `S_{r_c}`, `3ρ < r_c`, and `V` bounds the speed of the launch
normals. -/
structure NormalExpSetting (g : Metric3) (rc ρ V : ℝ) : Prop where
  ρ_pos : 0 < ρ
  three_ρ_lt : 3 * ρ < rc
  smooth : ContDiff ℝ ∞ g
  nhd : ∃ W : Set E3, IsOpen W ∧ closedAnnulus rc (3 * ρ) ⊆ W ∧
    ∀ x ∈ W, IsCoercive (g x) ∧ ∀ u w : E3, g x u w = g x w u
  speed : ∀ p ∈ sphere (0 : E3) rc, ‖inwardUnitMetricNormal3D g p‖ ≤ V

/-- The position bump: `1` on `|‖x‖ - r_c| ≤ ρ`, `0` off `|‖x‖ - r_c| < 3ρ`, smooth in `‖x‖²`. -/
def posBump (rc ρ : ℝ) (x : E3) : ℝ :=
  Real.smoothTransition (((3 * ρ * rc) ^ 2 - (‖x‖ ^ 2 - rc ^ 2) ^ 2) /
    ((3 * ρ * rc) ^ 2 - (ρ * (2 * rc + ρ)) ^ 2))

/-- The velocity bump: `1` on `‖v‖ ≤ V + 1`, `0` off `‖v‖ < V + 2`. -/
def velBump (V : ℝ) (v : E3) : ℝ :=
  Real.smoothTransition (((V + 2) ^ 2 - ‖v‖ ^ 2) / ((V + 2) ^ 2 - (V + 1) ^ 2))

/-- The cut-off geodesic field. -/
def cutField (g : Metric3) (rc ρ V : ℝ) (q : E3 × E3) : E3 × E3 :=
  (posBump rc ρ q.1 * velBump V q.2) • geodesicField g (metricDeriv g) q

open Classical in
/-- A solution of the cut-off field on `[-1, 1]` from `q` (chosen; it exists and is unique). -/
def cutFlow (g : Metric3) (rc ρ V : ℝ) (q : E3 × E3) : ℝ → E3 × E3 :=
  if h : ∃ α : ℝ → E3 × E3, α 0 = q ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt α (cutField g rc ρ V (α t)) (Icc (-1) 1) t then h.choose
  else fun _ => q

/-- The launch datum `(p, ν_g p)` at the radial projection `p = r_c ẑ` of `z`. -/
def launch (g : Metric3) (rc : ℝ) (z : E3) : E3 × E3 :=
  (sphereProj3D rc z, inwardUnitMetricNormal3D g (sphereProj3D rc z))

/-- **The normal exponential map of `S_{r_c}`**: `E_g z = γ_{r_c ẑ}(r_c - ‖z‖)`. -/
def normalExp (g : Metric3) (rc ρ V : ℝ) (z : E3) : E3 :=
  (cutFlow g rc ρ V (launch g rc z) (rc - ‖z‖)).1

/-- A good tube width `η` for `E_g`. -/
structure IsNormalTube (g : Metric3) (rc ρ V η : ℝ) : Prop where
  pos : 0 < η
  le : η ≤ ρ
  le_one : η ≤ 1
  contDiffOn : ContDiffOn ℝ ∞ (normalExp g rc ρ V) (annulus rc η)
  /-- The launch curves are true `g`-geodesics for `|t| < η`. -/
  geodesic : ∀ p ∈ sphere (0 : E3) rc, ∀ t ∈ Ioo (-η) η,
    HasDerivAt (cutFlow g rc ρ V (launch g rc p))
      (geodesicField g (metricDeriv g) (cutFlow g rc ρ V (launch g rc p) t)) t
  /-- The image stays in the annulus where the position bump is `1`. -/
  mapsTo : MapsTo (normalExp g rc ρ V) (annulus rc η) (annulus rc ρ)
  inside : ∀ z ∈ annulus rc η, ‖z‖ < rc → ‖normalExp g rc ρ V z‖ < rc
  outside : ∀ z ∈ annulus rc η, rc < ‖z‖ → rc < ‖normalExp g rc ρ V z‖

variable {g g₁ g₂ : Metric3} {rc ρ V η : ℝ}

/-! ## Part 1: the bumps and the cut-off field -/

section Bumps

theorem contDiff_posBump (rc ρ : ℝ) : ContDiff ℝ ∞ (posBump rc ρ) := by
  unfold posBump
  refine Real.smoothTransition.contDiff.comp ?_
  exact ((contDiff_const.sub (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)).div_const _)

theorem contDiff_velBump (V : ℝ) : ContDiff ℝ ∞ (velBump V) := by
  unfold velBump
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

lemma posBump_denom_pos (hρ : 0 < ρ) (hrc : ρ < rc) :
    0 < (3 * ρ * rc) ^ 2 - (ρ * (2 * rc + ρ)) ^ 2 := by
  have h1 : 0 < ρ * (2 * rc + ρ) := by nlinarith
  have h2 : ρ * (2 * rc + ρ) < 3 * ρ * rc := by nlinarith
  nlinarith

theorem posBump_eq_one (hρ : 0 < ρ) (hrc : ρ < rc) {x : E3} (hx : |‖x‖ - rc| ≤ ρ) :
    posBump rc ρ x = 1 := by
  unfold posBump
  apply Real.smoothTransition.one_of_one_le
  have hd := posBump_denom_pos hρ hrc
  rw [one_le_div hd]
  have hsq : (‖x‖ ^ 2 - rc ^ 2) ^ 2 ≤ (ρ * (2 * rc + ρ)) ^ 2 := by
    have hfac : ‖x‖ ^ 2 - rc ^ 2 = (‖x‖ - rc) * (‖x‖ + rc) := by ring
    have hab := abs_le.1 hx
    have hn := norm_nonneg x
    rw [hfac, mul_pow]
    have h1 : (‖x‖ - rc) ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : (‖x‖ + rc) ^ 2 ≤ (2 * rc + ρ) ^ 2 := by nlinarith
    calc (‖x‖ - rc) ^ 2 * (‖x‖ + rc) ^ 2 ≤ ρ ^ 2 * (2 * rc + ρ) ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = (ρ * (2 * rc + ρ)) ^ 2 := by ring
  linarith

theorem posBump_eq_zero (hρ : 0 < ρ) (hrc : ρ < rc) {x : E3} (hx : 3 * ρ ≤ |‖x‖ - rc|) :
    posBump rc ρ x = 0 := by
  unfold posBump
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (posBump_denom_pos hρ hrc).le
  have hfac : ‖x‖ ^ 2 - rc ^ 2 = (‖x‖ - rc) * (‖x‖ + rc) := by ring
  have hn := norm_nonneg x
  have h3 : 3 * ρ * rc ≤ |‖x‖ ^ 2 - rc ^ 2| := by
    rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ‖x‖ + rc)]
    have : 0 ≤ 3 * ρ := by linarith
    nlinarith [abs_nonneg (‖x‖ - rc)]
  have h0 : 0 ≤ 3 * ρ * rc := by nlinarith
  have := pow_le_pow_left₀ h0 h3 2
  rw [sq_abs] at this
  linarith

theorem velBump_eq_one (hV : 0 ≤ V) {v : E3} (hv : ‖v‖ ≤ V + 1) : velBump V v = 1 := by
  unfold velBump
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by nlinarith)]
  nlinarith [norm_nonneg v]

theorem velBump_eq_zero (hV : 0 ≤ V) {v : E3} (hv : V + 2 ≤ ‖v‖) : velBump V v = 0 := by
  unfold velBump
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by nlinarith)
  nlinarith

end Bumps

section CutField

variable (h : NormalExpSetting g rc ρ V)
include h

theorem NormalExpSetting.V_nonneg : 0 ≤ V := by
  have hrc : 0 < rc := by linarith [h.ρ_pos, h.three_ρ_lt]
  obtain ⟨p, hp⟩ : ∃ p : E3, p ∈ sphere (0 : E3) rc := by
    refine ⟨rc • EuclideanSpace.single 0 1, ?_⟩
    simp [norm_smul, abs_of_pos hrc]
  exact (norm_nonneg _).trans (h.speed p hp)

theorem NormalExpSetting.ρ_lt : ρ < rc := by linarith [h.ρ_pos, h.three_ρ_lt]

theorem contDiff_cutField : ContDiff ℝ ∞ (cutField g rc ρ V) := by
  obtain ⟨W, hWo, hAW, hWc⟩ := h.nhd
  have hgeo : ContDiffOn ℝ ∞ (geodesicField g (metricDeriv g)) (W ×ˢ univ) :=
    GeodesicFlowSmoothDependence3D.contDiffOn_geodesicField_of_le (n := ⊤) hWo
      (h.smooth.contDiffOn.of_le (by simp)) fun x hx => (hWc x hx).1
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.1 ∈ W
  · have hb : ContDiffAt ℝ ∞ (fun q : E3 × E3 => posBump rc ρ q.1 * velBump V q.2) q :=
      (((contDiff_posBump rc ρ).comp contDiff_fst).mul
        ((contDiff_velBump V).comp contDiff_snd)).contDiffAt
    exact hb.smul (hgeo.contDiffAt ((hWo.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩))
  · have hout : 3 * ρ < |‖q.1‖ - rc| := by
      by_contra hc
      exact hq (hAW (show q.1 ∈ closedAnnulus rc (3 * ρ) from not_lt.1 hc))
    have hopen : IsOpen {p : E3 × E3 | 3 * ρ < |‖p.1‖ - rc|} :=
      isOpen_lt continuous_const ((continuous_norm.comp continuous_fst).sub continuous_const).abs
    refine (contDiffAt_const (c := (0 : E3 × E3))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hout] with p hp
    simp [cutField, posBump_eq_zero h.ρ_pos h.ρ_lt (le_of_lt hp)]

theorem hasCompactSupport_cutField : HasCompactSupport (cutField g rc ρ V) := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : E3) (rc + 3 * ρ)).prod
    (isCompact_closedBall (0 : E3) (V + 2))) fun q hq => ?_
  simp only [mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hq
  rcases hq with hq | hq
  · have : 3 * ρ ≤ |‖q.1‖ - rc| := by
      rw [abs_of_nonneg (by linarith [h.ρ_pos])]; linarith
    simp [cutField, posBump_eq_zero h.ρ_pos h.ρ_lt this]
  · simp [cutField, velBump_eq_zero h.V_nonneg hq.le]

theorem exists_lipschitz_cutField : ∃ K, LipschitzWith K (cutField g rc ρ V) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_cutField h)
    (contDiff_cutField h) (by simp)

theorem exists_bound_cutField : ∃ C, ∀ q, ‖cutField g rc ρ V q‖ ≤ C :=
  (hasCompactSupport_cutField h).exists_bound_of_continuous (contDiff_cutField h).continuous

/-- Picard–Lindelöf for the cut-off field on `[-1, 1]` from every launch point. -/
theorem exists_cutSolution (q : E3 × E3) : ∃ α : ℝ → E3 × E3, α 0 = q ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    HasDerivWithinAt α (cutField g rc ρ V (α t)) (Icc (-1) 1) t := by
  obtain ⟨K, hK⟩ := exists_lipschitz_cutField h
  obtain ⟨C, hC⟩ := exists_bound_cutField h
  let L : NNReal := ⟨max C 0, le_max_right _ _⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hP : IsPicardLindelof (fun _ => cutField g rc ρ V) (⟨0, h0⟩ : Icc (-1 : ℝ) 1) q L 0 L K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => (hC x).trans (le_max_left _ _)
      mul_max_le := by
        change (L : ℝ) * max (1 - 0) (0 - -1) ≤ (L : ℝ) - 0
        norm_num }
  exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem cutFlow_spec (q : E3 × E3) : cutFlow g rc ρ V q 0 = q ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    HasDerivWithinAt (cutFlow g rc ρ V q) (cutField g rc ρ V (cutFlow g rc ρ V q t))
      (Icc (-1) 1) t := by
  have hex := exists_cutSolution h q
  unfold cutFlow
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd hex h'

theorem cutFlow_zero (q : E3 × E3) : cutFlow g rc ρ V q 0 = q := (cutFlow_spec h q).1

theorem hasDerivAt_cutFlow (q : E3 × E3) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (cutFlow g rc ρ V q) (cutField g rc ρ V (cutFlow g rc ρ V q t)) t :=
  ((cutFlow_spec h q).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The cut-off flow is smooth in launch data and time on `E3 × E3 × (-1, 1)`. -/
theorem contDiffOn_cutFlow :
    ContDiffOn ℝ ∞ (fun z : (E3 × E3) × ℝ => cutFlow g rc ρ V z.1 z.2) (univ ×ˢ Ioo (-1) 1) := by
  have hθ : ContDiffOn ℝ ∞ (fun p : ℝ × (E3 × E3) => cutFlow g rc ρ V p.2 p.1)
      (Ioo (-1 : ℝ) 1 ×ˢ univ) :=
    ODE.contDiffOn_solutions (U := univ) (t₀ := 0) le_top isOpen_univ isOpen_univ isOpen_Ioo
      ordConnected_Ioo (contDiff_cutField h).contDiffOn (mapsTo_univ _ _)
      (fun q _ => cutFlow_zero h q)
      (fun q _ s hs => (hasDerivAt_cutFlow h q hs).hasDerivWithinAt)
      ⟨by norm_num, by norm_num⟩
  have hswap : ContDiffOn ℝ ∞ (fun z : (E3 × E3) × ℝ => (z.2, z.1)) (univ ×ˢ Ioo (-1) 1) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  exact hθ.comp hswap fun z hz => ⟨hz.2, mem_univ _⟩

end CutField

/-! ## Part 2: smoothness of the launch data -/

section Launch

/-- A coercive form has a lower bound `c₀ ‖v‖² ≤ B v v` with `c₀ > 0`. -/
theorem exists_lower_of_isCoercive {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hB : IsCoercive B) :
    ∃ c₀, 0 < c₀ ∧ ∀ v : E3, c₀ * ‖v‖ ^ 2 ≤ B v v := by
  obtain ⟨C, hC, hle⟩ := hB
  exact ⟨C, hC, fun v => by rw [sq, ← mul_assoc]; exact hle v⟩

theorem contDiff_metricOp3D {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (metricOp3D g) := by
  unfold metricOp3D
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((hg.clm_apply contDiff_const).clm_apply contDiff_const).smul contDiff_const

/-- The inward unit normal is smooth at every nonzero point where `g` is symmetric and
coercive. -/
theorem contDiffAt_inwardUnitMetricNormal3D (hg : ContDiff ℝ ∞ g) {x : E3} (hx : x ≠ 0)
    (hcoer : IsCoercive (g x)) (hsymm : ∀ u w : E3, g x u w = g x w u) :
    ContDiffAt ℝ ∞ (inwardUnitMetricNormal3D g) x := by
  obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive hcoer
  have hU := metricOp3D_isUnit hc₀ hsymm hlo
  have hA : ContDiffAt ℝ ∞ (metricOp3DInv g) x := by
    unfold metricOp3DInv
    have : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ _
    have : HasSummableGeomSeries (E3 →L[ℝ] E3) := inferInstance
    have h1 := contDiffAt_ringInverse ℝ (n := ∞) hU.unit
    rw [IsUnit.unit_spec] at h1
    exact h1.comp x (contDiff_metricOp3D hg).contDiffAt
  have hAx : ContDiffAt ℝ ∞ (fun y => metricOp3DInv g y y) x := hA.clm_apply contDiffAt_id
  have hα : ContDiffAt ℝ ∞ (fun y => inner ℝ y (metricOp3DInv g y y)) x :=
    contDiffAt_id.inner ℝ hAx
  have hpos := inner_metricOp3DInv_pos hc₀ hsymm hlo hx
  have hs : ContDiffAt ℝ ∞ (fun y => √(inner ℝ y (metricOp3DInv g y y))) x := hα.sqrt hpos.ne'
  have hsi : ContDiffAt ℝ ∞ (fun y => (√(inner ℝ y (metricOp3DInv g y y)))⁻¹) x :=
    hs.inv (Real.sqrt_pos.2 hpos).ne'
  exact (hsi.neg.smul hAx).congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [inwardUnitMetricNormal3D, neg_smul])

theorem contDiffAt_sphereProj3D (rc : ℝ) {z : E3} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (sphereProj3D rc) z := by
  unfold sphereProj3D
  have hn : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖⁻¹) z :=
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)
  exact (contDiffAt_const (c := rc)).smul (hn.smul contDiffAt_id)

theorem norm_sphereProj3D (hrc : 0 < rc) {z : E3} (hz : z ≠ 0) : ‖sphereProj3D rc z‖ = rc := by
  simpa [Metric.mem_sphere, dist_zero_right] using sphereProj3D_mem_sphere hrc hz

lemma ne_zero_of_mem_annulus (hη : η ≤ rc) {z : E3} (hz : z ∈ annulus rc η) : z ≠ 0 := by
  rintro rfl
  have := le_abs_self rc
  simp only [annulus, mem_ofPred_eq, norm_zero, zero_sub, abs_neg] at hz
  linarith

end Launch

theorem IsNormalTube.mono (h : IsNormalTube g rc ρ V η) {η' : ℝ} (h0 : 0 < η') (hle : η' ≤ η) :
    IsNormalTube g rc ρ V η' where
  pos := h0
  le := hle.trans h.le
  le_one := hle.trans h.le_one
  contDiffOn := h.contDiffOn.mono fun z hz => lt_of_lt_of_le hz hle
  geodesic := fun p hp t ht => h.geodesic p hp t ⟨by linarith [ht.1], ht.2.trans_le hle⟩
  mapsTo := h.mapsTo.mono_left fun z hz => lt_of_lt_of_le hz hle
  inside := fun z hz => h.inside z (lt_of_lt_of_le hz hle)
  outside := fun z hz => h.outside z (lt_of_lt_of_le hz hle)

section Tube

variable (h : NormalExpSetting g rc ρ V)
include h

theorem NormalExpSetting.rc_pos : 0 < rc := by linarith [h.ρ_pos, h.three_ρ_lt]

theorem NormalExpSetting.sphere_subset {W : Set E3} (hAW : closedAnnulus rc (3 * ρ) ⊆ W) :
    sphere (0 : E3) rc ⊆ W := fun p hp => hAW (by
  have : ‖p‖ = rc := by simpa using hp
  simp only [closedAnnulus, mem_ofPred_eq, this, sub_self, abs_zero]
  linarith [h.ρ_pos])

theorem launch_sphereProj3D {z : E3} (hz : z ≠ 0) :
    launch g rc (sphereProj3D rc z) = launch g rc z := by
  have hp := sphereProj3D_mem_sphere h.rc_pos hz
  simp only [launch, sphereProj3D_of_sphere h.rc_pos hp]

/-- `E_g = id` on `Σ`. -/
theorem normalExp_of_mem_sphere {p : E3} (hp : p ∈ sphere (0 : E3) rc) :
    normalExp g rc ρ V p = p := by
  have hn : ‖p‖ = rc := by simpa using hp
  simp only [normalExp, hn, sub_self, cutFlow_zero h, launch, sphereProj3D_of_sphere h.rc_pos hp]

theorem norm_cutFlow_sub_le {C : ℝ} (hC : ∀ q, ‖cutField g rc ρ V q‖ ≤ C) (q : E3 × E3) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : ‖cutFlow g rc ρ V q t - q‖ ≤ C * |t| := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := cutFlow g rc ρ V q) (fun s hs => (cutFlow_spec h q).2 s hs) (fun s _ => hC _) h0 ht
  simpa [cutFlow_zero h q, Real.norm_eq_abs] using this

/-- **Existence of a good tube.** -/
theorem exists_isNormalTube : ∃ η, IsNormalTube g rc ρ V η := by
  obtain ⟨W, hWo, hAW, hWc⟩ := h.nhd
  have hrc := h.rc_pos
  have hρ := h.ρ_pos
  have hSW := h.sphere_subset hAW
  obtain ⟨C, hC⟩ := exists_bound_cutField h
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hne : ∀ p ∈ sphere (0 : E3) rc, p ≠ 0 := fun p hp h0 => by
    rw [h0] at hp; simp at hp; linarith
  have hν : ∀ p ∈ sphere (0 : E3) rc, ContDiffAt ℝ ∞ (inwardUnitMetricNormal3D g) p :=
    fun p hp => contDiffAt_inwardUnitMetricNormal3D h.smooth (hne p hp) (hWc p (hSW hp)).1
      (hWc p (hSW hp)).2
  -- uniform inward margin `⟪ν p, p⟫ ≤ -m`
  obtain ⟨p₀, hp₀, hmax⟩ := (isCompact_sphere (0 : E3) rc).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hrc.le)
    (fun p hp => ((hν p hp).continuousAt.inner continuousAt_id).continuousWithinAt :
      ContinuousOn (fun p => inner ℝ (inwardUnitMetricNormal3D g p) p) (sphere (0 : E3) rc))
  obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive (hWc p₀ (hSW hp₀)).1
  set m := -inner ℝ (inwardUnitMetricNormal3D g p₀) p₀ with hm_def
  have hm : 0 < m := by
    have := inwardUnitMetricNormal3D_inward hc₀ (hWc p₀ (hSW hp₀)).2 hlo (hne p₀ hp₀)
    linarith
  have hmarg : ∀ p ∈ sphere (0 : E3) rc, inner ℝ (inwardUnitMetricNormal3D g p) p ≤ -m :=
    fun p hp => by
      have := hmax hp; simp only [mem_ofPred_eq, id] at this; linarith
  set η := min (1 / 2) (min (ρ / (C + 1)) (min (1 / (C + 1))
    (m / ((C + 1) * (V + rc + 1) * 2)))) with hη_def
  have hV := h.V_nonneg
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hηρ : (C + 1) * η ≤ ρ := by
    have : η ≤ ρ / (C + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' (by linarith)] at this
  have hηC : (C + 1) * η ≤ 1 := by
    have : η ≤ 1 / (C + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' (by linarith)] at this
  have hηm : (C + 1) * η * (V + rc + 1) * 2 ≤ m := by
    have : η ≤ m / ((C + 1) * (V + rc + 1) * 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀' (by positivity)] at this
    linarith
  -- along a launch curve, `|t| < η` keeps us where both bumps are `1`
  have hIcc : ∀ t ∈ Ioo (-η) η, t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hclose : ∀ p ∈ sphere (0 : E3) rc, ∀ t ∈ Ioo (-η) η,
      ‖(cutFlow g rc ρ V (launch g rc p) t).1 - p‖ ≤ C * |t| ∧
      ‖(cutFlow g rc ρ V (launch g rc p) t).2 - inwardUnitMetricNormal3D g p‖ ≤ C * |t| := by
    intro p hp t ht
    have hb := norm_cutFlow_sub_le h hC (launch g rc p) (hIcc t ht)
    have hl : launch g rc p = (p, inwardUnitMetricNormal3D g p) := by
      simp [launch, sphereProj3D_of_sphere hrc hp]
    rw [hl] at hb ⊢
    exact ⟨(norm_fst_le _).trans hb, (norm_snd_le _).trans hb⟩
  have hCt : ∀ t ∈ Ioo (-η) η, C * |t| < (C + 1) * η := fun t ht => by
    have : |t| < η := abs_lt.2 ht
    nlinarith [abs_nonneg t]
  have hgood : ∀ p ∈ sphere (0 : E3) rc, ∀ t ∈ Ioo (-η) η,
      |‖(cutFlow g rc ρ V (launch g rc p) t).1‖ - rc| < ρ ∧
      cutField g rc ρ V (cutFlow g rc ρ V (launch g rc p) t) =
        geodesicField g (metricDeriv g) (cutFlow g rc ρ V (launch g rc p) t) := by
    intro p hp t ht
    obtain ⟨h1, h2⟩ := hclose p hp t ht
    have hpn : ‖p‖ = rc := by simpa using hp
    have hpos : |‖(cutFlow g rc ρ V (launch g rc p) t).1‖ - rc| < ρ := by
      have := abs_norm_sub_norm_le (cutFlow g rc ρ V (launch g rc p) t).1 p
      rw [hpn] at this
      linarith [hCt t ht]
    have hvel : ‖(cutFlow g rc ρ V (launch g rc p) t).2‖ ≤ V + 1 := by
      have := norm_le_insert' (cutFlow g rc ρ V (launch g rc p) t).2 (inwardUnitMetricNormal3D g p)
      linarith [h.speed p hp, hCt t ht]
    refine ⟨hpos, ?_⟩
    simp [cutField, posBump_eq_one hρ h.ρ_lt hpos.le, velBump_eq_one hV hvel]
  have hgeo : ∀ p ∈ sphere (0 : E3) rc, ∀ t ∈ Ioo (-η) η,
      HasDerivAt (cutFlow g rc ρ V (launch g rc p))
        (geodesicField g (metricDeriv g) (cutFlow g rc ρ V (launch g rc p) t)) t := by
    intro p hp t ht
    have hd := hasDerivAt_cutFlow h (launch g rc p) (t := t)
      ⟨by linarith [ht.1, hη1], by linarith [ht.2, hη1]⟩
    rwa [(hgood p hp t ht).2] at hd
  -- the radial function `‖x(t)‖²` is strictly decreasing
  have hanti : ∀ p ∈ sphere (0 : E3) rc,
      StrictAntiOn (fun t => ‖(cutFlow g rc ρ V (launch g rc p) t).1‖ ^ 2) (Ioo (-η) η) := by
    intro p hp
    have hder : ∀ t ∈ Ioo (-η) η, HasDerivAt
        (fun t => ‖(cutFlow g rc ρ V (launch g rc p) t).1‖ ^ 2)
        (2 * inner ℝ (cutFlow g rc ρ V (launch g rc p) t).1
          (cutFlow g rc ρ V (launch g rc p) t).2) t := by
      intro t ht
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)
        (p := cutFlow g rc ρ V (launch g rc p) t)).comp_hasDerivAt t (hgeo p hp t ht)
      have h2 := h1.norm_sq
      simpa [geodesicField] using h2
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    intro t ht
    rw [(hder t ht).deriv]
    obtain ⟨h1, h2⟩ := hclose p hp t ht
    have hpn : ‖p‖ = rc := by simpa using hp
    set x := (cutFlow g rc ρ V (launch g rc p) t).1
    set v := (cutFlow g rc ρ V (launch g rc p) t).2
    set ν := inwardUnitMetricNormal3D g p
    have hνV := h.speed p hp
    have hdec : inner ℝ x v = inner ℝ ν p + inner ℝ (x - p) ν + inner ℝ p (v - ν) +
        inner ℝ (x - p) (v - ν) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm p ν]; ring
    have e1 := real_inner_le_norm (x - p) ν
    have e2 := real_inner_le_norm p (v - ν)
    have e3 := real_inner_le_norm (x - p) (v - ν)
    have hCt' := hCt t ht
    have hk : C * |t| ≤ 1 := by linarith
    have hb1 : ‖x - p‖ * ‖ν‖ ≤ C * |t| * V :=
      mul_le_mul h1 hνV (norm_nonneg _) (by positivity)
    have hb2 : ‖p‖ * ‖v - ν‖ ≤ rc * (C * |t|) := by
      rw [hpn]; exact mul_le_mul_of_nonneg_left h2 hrc.le
    have hb3 : ‖x - p‖ * ‖v - ν‖ ≤ C * |t| * (C * |t|) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hb4 : C * |t| * (C * |t|) ≤ C * |t| := by
      nlinarith [mul_nonneg hC0 (abs_nonneg t)]
    have := hmarg p hp
    have hsum : C * |t| * (V + rc + 1) < m := by
      have : C * |t| * (V + rc + 1) ≤ (C + 1) * η * (V + rc + 1) :=
        mul_le_mul_of_nonneg_right hCt'.le (by positivity)
      nlinarith [hηm]
    nlinarith
  refine ⟨η, ⟨hη, ?_, hη1.trans (by norm_num), ?_, hgeo, ?_, ?_, ?_⟩⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_le_self hρ.le (by linarith)))
  · -- smoothness
    intro z hz
    have hηrc : η ≤ rc := by linarith [hη1, (show (C + 1) * η ≤ ρ from hηρ), h.ρ_lt,
      (show η ≤ (C + 1) * η by nlinarith)]
    have hz0 := ne_zero_of_mem_annulus hηrc hz
    have hp := sphereProj3D_mem_sphere hrc hz0
    have hL : ContDiffAt ℝ ∞ (launch g rc) z :=
      (contDiffAt_sphereProj3D rc hz0).prodMk ((hν _ hp).comp z (contDiffAt_sphereProj3D rc hz0))
    have hT : ContDiffAt ℝ ∞ (fun z : E3 => rc - ‖z‖) z :=
      contDiffAt_const.sub (contDiffAt_norm ℝ hz0)
    have hzt : rc - ‖z‖ ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_lt.1 (show |‖z‖ - rc| < η from hz); constructor <;> linarith
    have hF : ContDiffAt ℝ ∞ (fun w : (E3 × E3) × ℝ => cutFlow g rc ρ V w.1 w.2)
        (launch g rc z, rc - ‖z‖) :=
      (contDiffOn_cutFlow h).contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzt⟩)
    exact (contDiffAt_fst.comp z (hF.comp z (hL.prodMk hT))).contDiffWithinAt
  · -- image in the annulus of width `ρ`
    intro z hz
    have hηrc : η ≤ rc := by nlinarith [h.ρ_lt]
    have hz0 := ne_zero_of_mem_annulus hηrc hz
    have hp := sphereProj3D_mem_sphere hrc hz0
    have ht : rc - ‖z‖ ∈ Ioo (-η) η := by
      have := abs_lt.1 (show |‖z‖ - rc| < η from hz); constructor <;> linarith
    have := (hgood _ hp _ ht).1
    rw [launch_sphereProj3D h hz0] at this
    exact this
  · intro z hz hlt
    have hηrc : η ≤ rc := by nlinarith [h.ρ_lt]
    have hz0 := ne_zero_of_mem_annulus hηrc hz
    have hp := sphereProj3D_mem_sphere hrc hz0
    have ht : rc - ‖z‖ ∈ Ioo (-η) η := by
      have := abs_lt.1 (show |‖z‖ - rc| < η from hz); constructor <;> linarith
    have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
    have hlt' := hanti _ hp h0 ht (by linarith)
    have hpn : ‖sphereProj3D rc z‖ = rc := by simpa using hp
    simp only at hlt'
    rw [launch_sphereProj3D h hz0, cutFlow_zero h] at hlt'
    have hl1 : (launch g rc z).1 = sphereProj3D rc z := rfl
    rw [hl1, hpn] at hlt'
    have : ‖normalExp g rc ρ V z‖ ^ 2 < rc ^ 2 := hlt'
    exact lt_of_pow_lt_pow_left₀ 2 hrc.le this
  · intro z hz hlt
    have hηrc : η ≤ rc := by nlinarith [h.ρ_lt]
    have hz0 := ne_zero_of_mem_annulus hηrc hz
    have hp := sphereProj3D_mem_sphere hrc hz0
    have ht : rc - ‖z‖ ∈ Ioo (-η) η := by
      have := abs_lt.1 (show |‖z‖ - rc| < η from hz); constructor <;> linarith
    have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
    have hlt' := hanti _ hp ht h0 (by linarith)
    have hpn : ‖sphereProj3D rc z‖ = rc := by simpa using hp
    simp only at hlt'
    rw [launch_sphereProj3D h hz0, cutFlow_zero h] at hlt'
    have hl1 : (launch g rc z).1 = sphereProj3D rc z := rfl
    rw [hl1, hpn] at hlt'
    have : rc ^ 2 < ‖normalExp g rc ρ V z‖ ^ 2 := hlt'
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

end Tube

/-- The derivative of `E_g` on `Σ`: `v ↦ v - ⟪p̂, v⟫ p̂ - ⟪p̂, v⟫ ν_g p`. -/
def sphereDeriv (g : Metric3) (rc : ℝ) (p : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 -
    (rc⁻¹ • innerSL ℝ p).smulRight (rc⁻¹ • p + inwardUnitMetricNormal3D g p)

lemma sphereProj3DDeriv_tangent {p w : E3} (hp : ‖p‖ = rc) (hrc : 0 < rc)
    (hw : inner ℝ p w = 0) : sphereProj3DDeriv rc p w = w := by
  simp [sphereProj3DDeriv, hp, hw, mul_inv_cancel₀ hrc.ne']

theorem sphereDeriv_apply (p v : E3) : sphereDeriv g rc p v =
    v - (rc⁻¹ * inner ℝ p v) • (rc⁻¹ • p + inwardUnitMetricNormal3D g p) := by
  simp [sphereDeriv, smul_eq_mul]

theorem hasFDerivAt_normalExp_sphere (h : NormalExpSetting g rc ρ V)
    (ht : IsNormalTube g rc ρ V η) {p : E3} (hp : p ∈ sphere (0 : E3) rc) :
    HasFDerivAt (normalExp g rc ρ V) (sphereDeriv g rc p) p := by
  have hrc := h.rc_pos
  have hpn : ‖p‖ = rc := by simpa using hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpn; linarith
  have hpA : p ∈ annulus rc η := by simp [annulus, hpn, ht.pos]
  have hopen : IsOpen (annulus rc η) :=
    isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const
  have hdiff : DifferentiableAt ℝ (normalExp g rc ρ V) p :=
    (ht.contDiffOn.contDiffAt (hopen.mem_nhds hpA)).differentiableAt (by simp)
  set D := fderiv ℝ (normalExp g rc ρ V) p
  have hD : HasFDerivAt (normalExp g rc ρ V) D p := hdiff.hasFDerivAt
  -- tangential directions
  have htan : ∀ w : E3, inner ℝ p w = 0 → D w = w := by
    intro w hw
    have hc : HasDerivAt (fun s : ℝ => sphereProj3D rc (p + s • w)) w 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
      have h2 := (sphereProj3D_hasFDerivAt (R := rc) hp0)
      have := h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
      rw [sphereProj3DDeriv_tangent hpn hrc hw] at this
      exact this
    have hev : (fun s : ℝ => normalExp g rc ρ V (sphereProj3D rc (p + s • w))) =ᶠ[𝓝 0]
        (fun s : ℝ => sphereProj3D rc (p + s • w)) := by
      have hcont : ContinuousAt (fun s : ℝ => p + s • w) 0 := by fun_prop
      have hne : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • w ≠ 0 :=
        hcont.eventually_ne (by simpa using hp0)
      filter_upwards [hne] with s hs
      exact normalExp_of_mem_sphere h (sphereProj3D_mem_sphere hrc hs)
    have hcomp := hD.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp [sphereProj3D_of_sphere hrc hp])
    have hcomp' : HasDerivAt (fun s : ℝ => sphereProj3D rc (p + s • w)) (D w) 0 :=
      hcomp.congr_of_eventuallyEq hev.symm
    exact hcomp'.unique hc
  -- the radial direction
  have hrad : D (rc⁻¹ • p) = -inwardUnitMetricNormal3D g p := by
    have hr : HasDerivAt (fun s : ℝ => p + s • (rc⁻¹ • p)) (rc⁻¹ • p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rc⁻¹ • p)).const_add p
    have hcomp := hD.comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp)
    have hη := ht.pos
    have hflow := hasDerivAt_cutFlow h (launch g rc p) (t := 0) ⟨by norm_num, by norm_num⟩
    have hneg : HasDerivAt (fun s : ℝ => (cutFlow g rc ρ V (launch g rc p) (rc - (rc + s))).1)
        (-(cutField g rc ρ V (cutFlow g rc ρ V (launch g rc p) 0)).1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => rc - (rc + s)) (-1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add rc).const_sub rc
      have h2 := (hflow.scomp_of_eq (0 : ℝ) h1 (by ring))
      have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) h2
      have h4 : HasDerivAt (fun s : ℝ => (cutFlow g rc ρ V (launch g rc p) (rc - (rc + s))).1)
          ((ContinuousLinearMap.fst ℝ E3 E3)
            ((-1 : ℝ) • cutField g rc ρ V (cutFlow g rc ρ V (launch g rc p) 0))) 0 := h3
      simpa using h4
    have hev : (fun s : ℝ => normalExp g rc ρ V (p + s • (rc⁻¹ • p))) =ᶠ[𝓝 0]
        (fun s : ℝ => (cutFlow g rc ρ V (launch g rc p) (rc - (rc + s))).1) := by
      filter_upwards [Ioo_mem_nhds (show -rc < (0 : ℝ) by linarith) hrc] with s hs
      have hpos : 0 < 1 + rc⁻¹ * s := by
        have : -1 < rc⁻¹ * s := by
          rw [← div_eq_inv_mul, lt_div_iff₀ hrc]; linarith [hs.1]
        linarith
      have hvec : p + s • (rc⁻¹ • p) = (1 + rc⁻¹ * s) • p := by
        rw [smul_smul, add_smul, one_smul, mul_comm]
      have hnorm : ‖p + s • (rc⁻¹ • p)‖ = rc + s := by
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hpn]
        field_simp
      have hne : p + s • (rc⁻¹ • p) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm; linarith [hs.1]
      have hproj : sphereProj3D rc (p + s • (rc⁻¹ • p)) = p := by
        rw [sphereProj3D, hnorm, hvec, smul_smul, smul_smul]
        have : rc * (rc + s)⁻¹ * (1 + rc⁻¹ * s) = 1 := by
          have : rc + s ≠ 0 := by linarith [hs.1]
          field_simp
        rw [this, one_smul]
      simp only [normalExp, launch, hnorm, hproj, sphereProj3D_of_sphere hrc hp]
    have hf := (hcomp.congr_of_eventuallyEq hev.symm)
    have hD' : D (rc⁻¹ • p) = -(cutField g rc ρ V (cutFlow g rc ρ V (launch g rc p) 0)).1 :=
      (hf.unique hneg)
    rw [hD', cutFlow_zero h]
    have hl : launch g rc p = (p, inwardUnitMetricNormal3D g p) := by
      simp [launch, sphereProj3D_of_sphere hrc hp]
    have hb1 : posBump rc ρ p = 1 := posBump_eq_one h.ρ_pos h.ρ_lt (by simp [hpn, h.ρ_pos.le])
    have hb2 : velBump V (inwardUnitMetricNormal3D g p) = 1 :=
      velBump_eq_one h.V_nonneg (by linarith [h.speed p hp])
    simp [hl, cutField, hb1, hb2, geodesicField]
  -- assemble
  have hDeq : D = sphereDeriv g rc p := by
    ext1 v
    have hsplit : v = (v - (rc⁻¹ * inner ℝ p v) • (rc⁻¹ • p)) +
        (rc⁻¹ * inner ℝ p v) • (rc⁻¹ • p) := by abel
    have htv : inner ℝ p (v - (rc⁻¹ * inner ℝ p v) • (rc⁻¹ • p)) = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hpn]
      field_simp
      ring
    rw [sphereDeriv_apply]
    conv_lhs => rw [hsplit]
    rw [map_add, htan _ htv, map_smul, hrad]
    rw [smul_add, smul_neg]
    abel
  rwa [hDeq] at hD

/-- `D E_g p` is invertible on `Σ`. -/
theorem isUnit_sphereDeriv (h : NormalExpSetting g rc ρ V) {p : E3}
    (hp : p ∈ sphere (0 : E3) rc) : IsUnit (sphereDeriv g rc p) := by
  obtain ⟨W, -, hAW, hWc⟩ := h.nhd
  have hrc := h.rc_pos
  have hpn : ‖p‖ = rc := by simpa using hp
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpn; linarith
  obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive (hWc p (h.sphere_subset hAW hp)).1
  have hin := inwardUnitMetricNormal3D_inward hc₀ (hWc p (h.sphere_subset hAW hp)).2 hlo hp0
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (sphereDeriv g rc p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [sphereDeriv_apply, sub_eq_zero] at hv
    set c := rc⁻¹ * inner ℝ p v
    have h1 : inner ℝ p v = c * (rc + inner ℝ p (inwardUnitMetricNormal3D g p)) := by
      conv_lhs => rw [hv]
      rw [inner_smul_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hpn]
      field_simp
    have hc : c * inner ℝ p (inwardUnitMetricNormal3D g p) = 0 := by
      have : inner ℝ p v = c * rc := by simp only [c]; field_simp
      nlinarith
    rw [real_inner_comm] at hin
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 hc with h0 | h0
      · exact h0
      · linarith
    rw [hv, hc0, zero_smul]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

theorem inwardUnitMetricNormal3D_congr {x : E3} (hx : g₁ x = g₂ x) :
    inwardUnitMetricNormal3D g₁ x = inwardUnitMetricNormal3D g₂ x := by
  simp [inwardUnitMetricNormal3D, metricOp3DInv, metricOp3D, hx]

set_option maxSynthPendingDepth 3 in
/-- On the closed outer collar the two metrics have the same derivative, sphere included. -/
theorem fderiv_eq_of_eqOn_outer (hrc : 0 < rc)
    (heq : ∀ x : E3, rc ≤ ‖x‖ → ‖x‖ ≤ rc + 3 * ρ → g₁ x = g₂ x)
    (hd₁ : Differentiable ℝ g₁) (hd₂ : Differentiable ℝ g₂) {x : E3} (hx1 : rc ≤ ‖x‖)
    (hx2 : ‖x‖ < rc + 3 * ρ) : fderiv ℝ g₁ x = fderiv ℝ g₂ x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  -- the half-space beyond the tangent plane, near `x`
  set ε := rc + 3 * ρ - ‖x‖
  have hε : 0 < ε := by simp only [ε]; linarith
  set H : Set E3 := {y | ‖x‖ ^ 2 ≤ inner ℝ y x} ∩ ball x ε
  have hHsub : ∀ y ∈ H, g₁ y = g₂ y := by
    intro y hy
    apply heq
    · have h1 := hy.1
      have h2 := real_inner_le_norm y x
      have : ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by simp only [mem_ofPred_eq] at h1; linarith
      nlinarith
    · have := norm_le_insert' y x
      have hd : dist y x < ε := hy.2
      rw [dist_eq_norm] at hd
      simp only [ε] at hd
      linarith
  have hconv : Convex ℝ H := by
    refine Convex.inter ?_ (convex_ball x ε)
    intro a ha b hb s t hs ht hst
    simp only [mem_ofPred_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real] at ha hb ⊢
    nlinarith
  have hint : (interior H).Nonempty := by
    set y := x + (ε / (2 * ‖x‖)) • x
    have hopen : IsOpen ({y | ‖x‖ ^ 2 < inner ℝ y x} ∩ ball x ε) :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter isOpen_ball
    refine ⟨y, interior_maximal (fun z (hz : z ∈ {y | ‖x‖ ^ 2 < inner ℝ y x} ∩ ball x ε) =>
      (show z ∈ H from ⟨(show ‖x‖ ^ 2 ≤ inner ℝ z x from le_of_lt hz.1), hz.2⟩)) hopen ⟨?_, ?_⟩⟩
    · simp only [mem_ofPred_eq, y, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      have : 0 < ε / (2 * ‖x‖) * ‖x‖ ^ 2 := by positivity
      linarith
    · rw [mem_ball, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      field_simp
      linarith
  have hxH0 : x ∈ H := ⟨by simp, mem_ball_self hε⟩
  have hxH : x ∈ closure H := subset_closure hxH0
  have hU := uniqueDiffWithinAt_convex hconv hint hxH
  have h1 : HasFDerivWithinAt (fun y => g₁ y - g₂ y) (fderiv ℝ g₁ x - fderiv ℝ g₂ x) H x :=
    ((hd₁ x).hasFDerivAt.sub (hd₂ x).hasFDerivAt).hasFDerivWithinAt
  have h0 : HasFDerivWithinAt (fun y => g₁ y - g₂ y) (0 : E3 →L[ℝ] (E3 →L[ℝ] E3 →L[ℝ] ℝ)) H x :=
    (hasFDerivWithinAt_const (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ) x H).congr
      (fun y hy => by simp [hHsub y hy]) (by simp [hHsub x hxH0])
  exact sub_eq_zero.1 (hU.eq h1 h0)

/-- The two cut-off fields agree on `rc ≤ ‖x‖`. -/
theorem cutField_eq_of_eqOn_outer (h₁ : NormalExpSetting g₁ rc ρ V)
    (h₂ : NormalExpSetting g₂ rc ρ V)
    (heq : ∀ x : E3, rc ≤ ‖x‖ → ‖x‖ ≤ rc + 3 * ρ → g₁ x = g₂ x) {q : E3 × E3}
    (hq : rc ≤ ‖q.1‖) : cutField g₁ rc ρ V q = cutField g₂ rc ρ V q := by
  have hρ := h₁.ρ_pos
  by_cases hfar : rc + 3 * ρ ≤ ‖q.1‖
  · have : 3 * ρ ≤ |‖q.1‖ - rc| := by rw [abs_of_nonneg (by linarith)]; linarith
    simp [cutField, posBump_eq_zero hρ h₁.ρ_lt this]
  · push Not at hfar
    have hgx := heq q.1 hq hfar.le
    have hD := fderiv_eq_of_eqOn_outer h₁.rc_pos heq
      (h₁.smooth.differentiable (by simp)) (h₂.smooth.differentiable (by simp)) hq hfar
    have hK : koszulForm (metricDeriv g₁) q.1 q.2 = koszulForm (metricDeriv g₂) q.1 q.2 := by
      funext w; simp [koszulForm, metricDeriv_apply, hD]
    have hKC : koszulCLM (metricDeriv g₁) q.1 q.2 = koszulCLM (metricDeriv g₂) q.1 q.2 := by
      unfold koszulCLM; rw [hK]
    simp only [cutField, geodesicField, christoffel, hgx, hKC]

/-- **Outer-side agreement.** If `g₁ = g₂` on the outer collar `r_c ≤ ‖x‖ ≤ r_c + 3ρ`, the two
normal exponential maps agree on the outer half of any common good tube. -/
theorem normalExp_eq_of_eqOn_outer (h₁ : NormalExpSetting g₁ rc ρ V)
    (h₂ : NormalExpSetting g₂ rc ρ V)
    (heq : ∀ x : E3, rc ≤ ‖x‖ → ‖x‖ ≤ rc + 3 * ρ → g₁ x = g₂ x)
    (ht₁ : IsNormalTube g₁ rc ρ V η) (ht₂ : IsNormalTube g₂ rc ρ V η) :
    ∀ z ∈ annulus rc η, rc ≤ ‖z‖ → normalExp g₁ rc ρ V z = normalExp g₂ rc ρ V z := by
  intro z hz hzr
  have hrc := h₁.rc_pos
  have hηrc : η ≤ rc := ht₁.le.trans h₁.ρ_lt.le
  have hz0 := ne_zero_of_mem_annulus hηrc hz
  have hp := sphereProj3D_mem_sphere hrc hz0
  set p := sphereProj3D rc z
  have hpn : ‖p‖ = rc := by simpa using hp
  have hzη : ‖z‖ - rc < η := (abs_lt.1 (show |‖z‖ - rc| < η from hz)).2
  set a := rc - ‖z‖
  have ha0 : a ≤ 0 := by simp only [a]; linarith
  have haη : -η < a := by simp only [a]; linarith
  have hη1 : η ≤ 1 := ht₁.le_one
  have hgp : g₁ p = g₂ p := heq p hpn.ge (by linarith [h₁.ρ_pos])
  have hL : launch g₁ rc z = launch g₂ rc z := by
    simp only [launch]; rw [inwardUnitMetricNormal3D_congr hgp]
  -- positions of the launch curve at times in `[a, 0]` are outer points of the form `E_g y`
  have hpos : ∀ (gi : Metric3), NormalExpSetting gi rc ρ V → IsNormalTube gi rc ρ V η →
      ∀ s ∈ Icc a 0, rc ≤ ‖(cutFlow gi rc ρ V (launch gi rc z) s).1‖ := by
    intro gi hi hti s hs
    set y := (rc - s) • (rc⁻¹ • p)
    have hy : ‖y‖ = rc - s := by
      simp only [y, norm_smul, Real.norm_eq_abs, hpn, abs_inv, abs_of_pos hrc,
        abs_of_nonneg (show 0 ≤ rc - s by linarith [hs.2])]
      field_simp
    have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy; linarith [hs.2]
    have hyp : sphereProj3D rc y = p := by
      simp only [sphereProj3D]
      rw [hy]
      simp only [y, smul_smul]
      have : rc * ((rc - s)⁻¹ * ((rc - s) * rc⁻¹)) = 1 := by
        have : rc - s ≠ 0 := by linarith [hs.2]
        field_simp
      rw [this, one_smul]
    have hyA : y ∈ annulus rc η := by
      simp only [annulus, mem_ofPred_eq, hy]
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have hE : normalExp gi rc ρ V y = (cutFlow gi rc ρ V (launch gi rc z) s).1 := by
      simp only [normalExp, hy, sub_sub_cancel]
      rw [← launch_sphereProj3D hi hy0, hyp, launch_sphereProj3D hi hz0]
    rw [← hE]
    rcases eq_or_lt_of_le hs.2 with hs0 | hs0
    · rw [hs0] at hy
      have : y ∈ sphere (0 : E3) rc := by simpa using (show ‖y‖ = rc by linarith)
      rw [normalExp_of_mem_sphere hi this]; simp at hy; linarith
    · exact (hti.outside y hyA (by linarith)).le
  -- ODE uniqueness on `[a, 0]` for the field of `g₁`
  obtain ⟨K, hK⟩ := exists_lipschitz_cutField h₁
  have hIcc : Icc a 0 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by norm_num)
  have hnhd : ∀ t ∈ Ioc a 0, Icc (-1 : ℝ) 1 ∈ 𝓝[Iic t] t := fun t ht =>
    mem_nhdsWithin.2 ⟨Ioi (-1), isOpen_Ioi, by simp only [mem_Ioi]; linarith [ht.1],
      fun u hu => ⟨le_of_lt hu.1, (show u ≤ t from hu.2).trans (by linarith [ht.2])⟩⟩
  have hsol₁ : ∀ t ∈ Ioc a 0, HasDerivWithinAt (cutFlow g₁ rc ρ V (launch g₁ rc z))
      (cutField g₁ rc ρ V (cutFlow g₁ rc ρ V (launch g₁ rc z) t)) (Iic t) t := fun t ht =>
    ((cutFlow_spec h₁ (launch g₁ rc z)).2 t (hIcc (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (hnhd t ht)
  have hsol₂ : ∀ t ∈ Ioc a 0, HasDerivWithinAt (cutFlow g₂ rc ρ V (launch g₂ rc z))
      (cutField g₁ rc ρ V (cutFlow g₂ rc ρ V (launch g₂ rc z) t)) (Iic t) t := by
    intro t ht
    have hd := (cutFlow_spec h₂ (launch g₂ rc z)).2 t (hIcc (Ioc_subset_Icc_self ht))
    rw [← cutField_eq_of_eqOn_outer h₁ h₂ heq (hpos g₂ h₂ ht₂ t (Ioc_subset_Icc_self ht))] at hd
    exact hd.mono_of_mem_nhdsWithin (hnhd t ht)
  have hc : ∀ (gi : Metric3), NormalExpSetting gi rc ρ V →
      ContinuousOn (cutFlow gi rc ρ V (launch gi rc z)) (Icc a 0) := fun gi hi t ht =>
    (((cutFlow_spec hi (launch gi rc z)).2 t (hIcc ht)).continuousWithinAt).mono hIcc
  have huniq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => cutField g₁ rc ρ V)
    (s := fun _ => univ) (K := K) (fun _ _ => hK.lipschitzOnWith) (hc g₁ h₁) hsol₁
    (fun _ _ => mem_univ _) (hc g₂ h₂) hsol₂ (fun _ _ => mem_univ _)
    (by rw [cutFlow_zero h₁, cutFlow_zero h₂, hL])
  have hmem : a ∈ Icc a 0 := ⟨le_rfl, ha0⟩
  exact congrArg Prod.fst (huniq hmem)

/-- Under the same hypotheses the derivatives agree on `Σ`. -/
theorem fderiv_normalExp_eq_of_eqOn_outer (h₁ : NormalExpSetting g₁ rc ρ V)
    (h₂ : NormalExpSetting g₂ rc ρ V)
    (heq : ∀ x : E3, rc ≤ ‖x‖ → ‖x‖ ≤ rc + 3 * ρ → g₁ x = g₂ x) {p : E3}
    (hp : p ∈ sphere (0 : E3) rc) :
    fderiv ℝ (normalExp g₁ rc ρ V) p = fderiv ℝ (normalExp g₂ rc ρ V) p := by
  obtain ⟨η₁, ht₁⟩ := exists_isNormalTube h₁
  obtain ⟨η₂, ht₂⟩ := exists_isNormalTube h₂
  have hpn : ‖p‖ = rc := by simpa using hp
  rw [(hasFDerivAt_normalExp_sphere h₁ ht₁ hp).fderiv,
    (hasFDerivAt_normalExp_sphere h₂ ht₂ hp).fderiv]
  simp only [sphereDeriv, inwardUnitMetricNormal3D_congr (heq p hpn.ge (by linarith [h₁.ρ_pos]))]

lemma isOpen_annulus (rc η : ℝ) : IsOpen (annulus rc η) :=
  isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const

lemma isCompact_closedAnnulus (rc η : ℝ) : IsCompact (closedAnnulus rc η) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := rc + η)).subset fun z hz => ?_
  have := (abs_le.1 (show |‖z‖ - rc| ≤ η from hz)).2
  simp only [mem_closedBall, dist_zero_right]; linarith

lemma mem_annulus_of_dist_lt {p z : E3} (hp : ‖p‖ = rc) {ε : ℝ} (hz : dist z p < ε) :
    z ∈ annulus rc ε := by
  have := abs_norm_sub_norm_le z p
  rw [dist_eq_norm] at hz
  simp only [annulus, mem_ofPred_eq, ← hp]
  linarith

/-- A unit `u` with `c < ‖u⁻¹‖⁻¹`: an approximation of `u` is injective with open images. -/
lemma approx_unit_tools {f : E3 → E3} {s : Set E3} (u : (E3 →L[ℝ] E3)ˣ) {c : NNReal}
    (hf : ApproximatesLinearOn f (u : E3 →L[ℝ] E3) s c)
    (hc : c < ‖(↑u⁻¹ : E3 →L[ℝ] E3)‖₊⁻¹) :
    InjOn f s ∧ ∀ U ⊆ s, IsOpen U → IsOpen (f '' U) := by
  set e := ContinuousLinearEquiv.ofUnit u
  have he : (e : E3 →L[ℝ] E3) = u := rfl
  have hes : (e.symm : E3 →L[ℝ] E3) = ↑u⁻¹ := rfl
  have hf' : ApproximatesLinearOn f (e : E3 →L[ℝ] E3) s c := by rwa [he]
  refine ⟨hf'.injOn (Or.inr (by rwa [hes])), fun U hU hUo => ?_⟩
  exact (hf'.mono_set hU).open_image e.toNonlinearRightInverse hUo (Or.inr (by
    change c < ‖(e.symm : E3 →L[ℝ] E3)‖₊⁻¹
    rwa [hes]))

/-- **Thin-tube inverse.** On a thinner good tube, `E_g` is an open partial homeomorphism, smooth
both ways, and its target contains an annulus around `Σ`. -/
theorem exists_normalExp_inverse (h : NormalExpSetting g rc ρ V) :
    ∃ η, IsNormalTube g rc ρ V η ∧ ∃ e : OpenPartialHomeomorph E3 E3,
      e.source = annulus rc η ∧ EqOn e (normalExp g rc ρ V) e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∃ ε, 0 < ε ∧ annulus rc ε ⊆ e.target := by
  classical
  have : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ _
  have : HasSummableGeomSeries (E3 →L[ℝ] E3) := inferInstance
  obtain ⟨η₀, ht₀⟩ := exists_isNormalTube h
  have hrc := h.rc_pos
  let E := normalExp g rc ρ V
  let K := closedAnnulus rc (η₀ / 2)
  have hη₀ := ht₀.pos
  have hKA : K ⊆ annulus rc η₀ := fun z hz =>
    lt_of_le_of_lt (show |‖z‖ - rc| ≤ η₀ / 2 from hz) (by linarith)
  have hSK : sphere (0 : E3) rc ⊆ K := fun p hp => by
    have : ‖p‖ = rc := by simpa using hp
    change |‖p‖ - rc| ≤ η₀ / 2
    rw [this, sub_self, abs_zero]; linarith
  have hDc : ContinuousOn (fderiv ℝ E) (annulus rc η₀) :=
    ht₀.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_annulus rc η₀) (by simp)
  have hDE : ∀ z ∈ annulus rc η₀, HasFDerivAt E (fderiv ℝ E z) z := fun z hz =>
    ((ht₀.contDiffOn.contDiffAt ((isOpen_annulus rc η₀).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hunit : ∀ p ∈ sphere (0 : E3) rc, IsUnit (fderiv ℝ E p) := fun p hp => by
    rw [(hasFDerivAt_normalExp_sphere h ht₀ hp).fderiv]; exact isUnit_sphereDeriv h hp
  -- uniform bound on the inverse derivative over `Σ`
  have hinvc : ContinuousOn (fun p => Ring.inverse (fderiv ℝ E p)) (sphere (0 : E3) rc) := by
    intro p hp
    have h1 : ContinuousAt (Ring.inverse : (E3 →L[ℝ] E3) → (E3 →L[ℝ] E3)) (fderiv ℝ E p) := by
      have := NormedRing.inverse_continuousAt (hunit p hp).unit
      rwa [IsUnit.unit_spec] at this
    exact (h1.comp (hDc.continuousAt ((isOpen_annulus rc η₀).mem_nhds
      (hKA (hSK hp))))).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E3) rc).exists_bound_of_continuousOn hinvc
  have hM0 : 0 ≤ M := by
    obtain ⟨p, hp⟩ : (sphere (0 : E3) rc).Nonempty := NormedSpace.sphere_nonempty.2 hrc.le
    exact (norm_nonneg _).trans (hM p hp)
  -- uniform bound on the derivative over `K`
  have hSne : (sphere (0 : E3) rc).Nonempty := NormedSpace.sphere_nonempty.2 hrc.le
  have hDcK : ContinuousOn (fderiv ℝ E) K := hDc.mono hKA
  obtain ⟨L, hL⟩ : ∃ L, ∀ z ∈ K, ‖fderiv ℝ E z‖ ≤ L :=
    (isCompact_closedAnnulus rc (η₀ / 2)).exists_bound_of_continuousOn hDcK
  have hL0 : 0 ≤ L := by
    obtain ⟨p, hp⟩ := hSne
    exact (norm_nonneg _).trans (hL p (hSK hp))
  -- uniform continuity of the derivative on `K`
  set c₀ : ℝ := 1 / (2 * (M + 1)) with hc₀_def
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedAnnulus rc (η₀ / 2)).uniformContinuousOn_of_continuous hDcK) c₀ hc₀
  set δ' := min δ (η₀ / 2)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hball : ∀ p ∈ sphere (0 : E3) rc, ball p δ' ⊆ K := fun p hp z hz => by
    have hpn : ‖p‖ = rc := by simpa using hp
    exact (show |‖z‖ - rc| < η₀ / 2 from
      mem_annulus_of_dist_lt hpn (lt_of_lt_of_le hz (min_le_right _ _))).le
  have hnear : ∀ p ∈ sphere (0 : E3) rc, ∀ z ∈ ball p δ', ‖fderiv ℝ E z - fderiv ℝ E p‖ < c₀ :=
    fun p hp z hz => by
      have := hUC z (hball p hp hz) p (hSK hp) (lt_of_lt_of_le hz (min_le_left _ _))
      rwa [dist_eq_norm] at this
  have hc_lt : ∀ p (hp : p ∈ sphere (0 : E3) rc),
      c₀ < ‖(↑(hunit p hp).unit⁻¹ : E3 →L[ℝ] E3)‖⁻¹ := fun p hp => by
    have hinv : (↑(hunit p hp).unit⁻¹ : E3 →L[ℝ] E3) = Ring.inverse (fderiv ℝ E p) := by
      rw [← Ring.inverse_unit, IsUnit.unit_spec]
    have hpos := Units.norm_pos (hunit p hp).unit⁻¹
    have hle : ‖(↑(hunit p hp).unit⁻¹ : E3 →L[ℝ] E3)‖ ≤ M := by rw [hinv]; exact hM p hp
    rw [lt_inv_comm₀ hc₀ hpos, hc₀_def, one_div, inv_inv]
    linarith
  let c₀N : NNReal := ⟨c₀, hc₀.le⟩
  have happrox : ∀ p ∈ sphere (0 : E3) rc,
      ApproximatesLinearOn E (fderiv ℝ E p) (ball p δ') c₀N := by
    intro p hp x hx y hy
    change ‖E x - E y - (fderiv ℝ E p) (x - y)‖ ≤ c₀ * ‖x - y‖
    have := (convex_ball p δ').norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := E)
      (φ := fderiv ℝ E p) (fun z hz => (hDE z (hKA (hball p hp hz))).hasFDerivWithinAt)
      (fun z hz => (hnear p hp z hz).le) hy hx
    simpa using this
  have htools : ∀ p ∈ sphere (0 : E3) rc,
      InjOn E (ball p δ') ∧ ∀ U ⊆ ball p δ', IsOpen U → IsOpen (E '' U) := fun p hp =>
    approx_unit_tools (c := c₀N) (hunit p hp).unit
      (by rw [IsUnit.unit_spec]; exact happrox p hp)
      (by
        have := hc_lt p hp
        rw [← NNReal.coe_lt_coe, NNReal.coe_inv, coe_nnNorm]
        exact this)
  -- the thin tube
  set τ := δ' / (2 * L + 4)
  have hτ : 0 < τ := by positivity
  have hτδ : (2 * L + 3) * τ < δ' := by
    simp only [τ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  have hτη : τ ≤ η₀ := by
    have : τ ≤ δ' := by simp only [τ]; exact div_le_self hδ'.le (by linarith)
    linarith [min_le_right δ (η₀ / 2)]
  have htτ := ht₀.mono hτ hτη
  have hproj : ∀ z ∈ annulus rc τ, sphereProj3D rc z ∈ sphere (0 : E3) rc ∧
      ‖z - sphereProj3D rc z‖ < τ := by
    intro z hz
    have hz0 := ne_zero_of_mem_annulus (hτη.trans (ht₀.le.trans h.ρ_lt.le)) hz
    refine ⟨sphereProj3D_mem_sphere hrc hz0, ?_⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : z - sphereProj3D rc z = (1 - rc * ‖z‖⁻¹) • z := by
      simp only [sphereProj3D, smul_smul, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    have he : (1 - rc * ‖z‖⁻¹) * ‖z‖ = ‖z‖ - rc := by field_simp
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, he]
    exact hz
  have hclose : ∀ z ∈ annulus rc τ, ‖E z - z‖ ≤ (L + 1) * τ := by
    intro z hz
    obtain ⟨hp, hzp⟩ := hproj z hz
    set p := sphereProj3D rc z
    have hzb : z ∈ ball p δ' := by
      rw [mem_ball, dist_eq_norm]; linarith [hτδ, mul_nonneg hL0 hτ.le]
    have hmv := (convex_ball p δ').norm_image_sub_le_of_norm_hasFDerivWithin_le (f := E)
      (fun w hw => (hDE w (hKA (hball p hp hw))).hasFDerivWithinAt)
      (fun w hw => hL w (hball p hp hw)) (mem_ball_self hδ') hzb
    have hEp : E p = p := normalExp_of_mem_sphere h hp
    rw [hEp] at hmv
    calc ‖E z - z‖ = ‖(E z - p) - (z - p)‖ := by congr 1; abel
      _ ≤ ‖E z - p‖ + ‖z - p‖ := norm_sub_le _ _
      _ ≤ L * ‖z - p‖ + ‖z - p‖ := by linarith
      _ ≤ (L + 1) * τ := by nlinarith
  have hinj : InjOn E (annulus rc τ) := by
    intro z hz z' hz' hzz
    obtain ⟨hp, hzp⟩ := hproj z hz
    set p := sphereProj3D rc z
    have h1 := hclose z hz
    have h2 := hclose z' hz'
    have hzb : z ∈ ball p δ' := by
      rw [mem_ball, dist_eq_norm]; linarith [hτδ, mul_nonneg hL0 hτ.le]
    have hz'b : z' ∈ ball p δ' := by
      rw [mem_ball, dist_eq_norm]
      have : z' - p = (z' - E z') + (E z - z) + (z - p) := by rw [hzz]; abel
      rw [this]
      calc ‖(z' - E z') + (E z - z) + (z - p)‖ ≤ ‖z' - E z'‖ + ‖E z - z‖ + ‖z - p‖ :=
            norm_add₃_le
        _ < δ' := by rw [norm_sub_rev] at h2; linarith
    exact (htools p hp).1 hzb hz'b hzz
  have hopenE : ∀ U ⊆ annulus rc τ, IsOpen U → IsOpen (E '' U) := by
    intro U hU hUo
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hzU, rfl⟩
    obtain ⟨hp, hzp⟩ := hproj z (hU hzU)
    refine ⟨E '' (U ∩ ball (sphereProj3D rc z) δ'), image_mono inter_subset_left,
      (htools _ hp).2 _ inter_subset_right (hUo.inter isOpen_ball), z, ⟨hzU, ?_⟩, rfl⟩
    rw [mem_ball, dist_eq_norm]; linarith [hτδ, mul_nonneg hL0 hτ.le]
  set pe := hinj.toPartialEquiv E (annulus rc τ)
  have hpes : pe.source = annulus rc τ := rfl
  have hpe : (pe : E3 → E3) = E := rfl
  have hcont : ContinuousOn pe pe.source := htτ.contDiffOn.continuousOn
  have hopen : IsOpenMap (pe.source.domRestrict pe) := by
    intro U hU
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    have : pe.source.domRestrict pe '' (Subtype.val ⁻¹' U') = E '' (annulus rc τ ∩ U') := by
      ext y; constructor
      · rintro ⟨⟨z, hz⟩, hzU, rfl⟩; exact ⟨z, ⟨hz, hzU⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩; exact ⟨⟨z, hz⟩, hzU, rfl⟩
    rw [this]
    exact hopenE _ inter_subset_left ((isOpen_annulus rc τ).inter hU')
  set e := OpenPartialHomeomorph.ofContinuousOpenRestrict pe hcont hopen (isOpen_annulus rc τ)
  have he : (e : E3 → E3) = E := rfl
  have hes : e.source = annulus rc τ := rfl
  refine ⟨τ, htτ, e, hes, fun z _ => rfl, htτ.contDiffOn, ?_, ?_⟩
  · -- smooth inverse
    intro y hy
    have hz := e.map_target hy
    rw [hes] at hz
    obtain ⟨hp, hzp⟩ := hproj _ hz
    set z := e.symm y
    set p := sphereProj3D rc z
    have hzb : z ∈ ball p δ' := by
      rw [mem_ball, dist_eq_norm]; linarith [hτδ, mul_nonneg hL0 hτ.le]
    set u := (hunit p hp).unit
    have hnu : ‖fderiv ℝ E z - (u : E3 →L[ℝ] E3)‖ < ‖(↑u⁻¹ : E3 →L[ℝ] E3)‖⁻¹ := by
      rw [IsUnit.unit_spec]; exact (hnear p hp z hzb).trans (hc_lt p hp)
    set v := u.ofNearby (fderiv ℝ E z) hnu
    have hv : (v : E3 →L[ℝ] E3) = fderiv ℝ E z := rfl
    have hd : HasFDerivAt e ((ContinuousLinearEquiv.ofUnit v : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) z := by
      change HasFDerivAt E (v : E3 →L[ℝ] E3) z
      rw [hv]; exact hDE z (hKA (hball p hp hzb))
    have hcd : ContDiffAt ℝ ∞ e z :=
      htτ.contDiffOn.contDiffAt ((isOpen_annulus rc τ).mem_nhds hz)
    exact (e.contDiffAt_symm hy hd hcd).contDiffWithinAt
  · -- the target contains an annulus
    have hSt : sphere (0 : E3) rc ⊆ e.target := fun p hp => by
      have hpA : p ∈ e.source := by
        rw [hes]; have : ‖p‖ = rc := by simpa using hp
        simp [annulus, this, hτ]
      have := e.map_source hpA
      have hEp : E p = p := normalExp_of_mem_sphere h hp
      rwa [he, hEp] at this
    obtain ⟨ε, hε, hεs⟩ := (isCompact_sphere (0 : E3) rc).exists_cthickening_subset_open
      e.open_target hSt
    refine ⟨min ε (rc / 2), lt_min hε (by linarith), fun y hy => hεs ?_⟩
    have hy0 := ne_zero_of_mem_annulus (min_le_right _ _ |>.trans (by linarith)) hy
    refine mem_cthickening_of_dist_le y (sphereProj3D rc y) ε _
      (sphereProj3D_mem_sphere hrc hy0) ?_
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have : y - sphereProj3D rc y = (1 - rc * ‖y‖⁻¹) • y := by
      simp only [sphereProj3D, smul_smul, sub_smul, one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
    have he' : (1 - rc * ‖y‖⁻¹) * ‖y‖ = ‖y‖ - rc := by field_simp
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, he']
    exact (lt_of_lt_of_le hy (min_le_left _ _)).le

/-! ## Part 6: the Gauss lemma -/

/-- The Christoffel identity for `Dg = metricDeriv g` at a coercive point. -/
lemma christoffel_metricDeriv_spec' {x : E3} (hx : IsCoercive (g x)) (v w : E3) :
    g x (christoffel g (metricDeriv g) x v) w + koszulForm (metricDeriv g) x v w = 0 := by
  rw [christoffel, solveLM_spec hx, neg_apply, koszulCLM_metricDeriv, koszulLin_apply]
  ring

set_option maxSynthPendingDepth 3 in
/-- Product rule for `s ↦ g (X s) (A s) (B s)`. -/
lemma hasDerivAt_metric3 (hg : Differentiable ℝ g) {X A B : ℝ → E3} {X' A' B' : E3} {s : ℝ}
    (hX : HasDerivAt X X' s) (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun s => g (X s) (A s) (B s))
      (fderiv ℝ g (X s) X' (A s) (B s) + g (X s) A' (B s) + g (X s) (A s) B') s := by
  have h1 : HasDerivAt (fun s => g (X s)) (fderiv ℝ g (X s) X') s :=
    (hg (X s)).hasFDerivAt.comp_hasDerivAt s hX
  have h3 := (h1.clm_apply hA).clm_apply hB
  convert h3 using 1

/-- The flow map `(y, t) ↦ cutFlow (launch y) t` is smooth at `y ≠ 0`, `|t| < 1`. -/
theorem contDiffAt_flowMap (h : NormalExpSetting g rc ρ V) {y : E3} (hy : y ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun q : E3 × ℝ => cutFlow g rc ρ V (launch g rc q.1) q.2) (y, t) := by
  obtain ⟨W, -, hAW, hWc⟩ := h.nhd
  have hrc := h.rc_pos
  have hp := sphereProj3D_mem_sphere hrc hy
  have hpW := h.sphere_subset hAW hp
  have hp0 : sphereProj3D rc y ≠ 0 := by
    intro h0; rw [h0] at hp; simp at hp; linarith
  have hν := contDiffAt_inwardUnitMetricNormal3D h.smooth hp0 (hWc _ hpW).1 (hWc _ hpW).2
  have hL : ContDiffAt ℝ ∞ (launch g rc) y :=
    (contDiffAt_sphereProj3D rc hy).prodMk (hν.comp y (contDiffAt_sphereProj3D rc hy))
  have hF : ContDiffAt ℝ ∞ (fun w : (E3 × E3) × ℝ => cutFlow g rc ρ V w.1 w.2)
      (launch g rc y, t) :=
    (contDiffOn_cutFlow h).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)
  exact hF.comp (y, t) ((hL.comp (y, t) contDiffAt_fst).prodMk contDiffAt_snd)

/-- Along the ray through `p ∈ Σ`, `E_g` is the launch curve: `E_g(((r_c - t)/r_c) p) = γ_p(t)`. -/
theorem normalExp_ray (h : NormalExpSetting g rc ρ V) {p : E3} (hp : p ∈ sphere (0 : E3) rc)
    {t : ℝ} (ht : t < rc) :
    ‖((rc - t) / rc) • p‖ = rc - t ∧
      normalExp g rc ρ V (((rc - t) / rc) • p) = (cutFlow g rc ρ V (launch g rc p) t).1 := by
  have hrc := h.rc_pos
  have hpn : ‖p‖ = rc := by simpa using hp
  have hpos : 0 < (rc - t) / rc := div_pos (by linarith) hrc
  have hn : ‖((rc - t) / rc) • p‖ = rc - t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hpn]; field_simp
  refine ⟨hn, ?_⟩
  have hproj : sphereProj3D rc (((rc - t) / rc) • p) = p := by
    rw [sphereProj3D, hn, smul_smul, smul_smul]
    have : rc * (rc - t)⁻¹ * ((rc - t) / rc) = 1 := by
      have : rc - t ≠ 0 := by linarith
      field_simp
    rw [this, one_smul]
  have hl : launch g rc (((rc - t) / rc) • p) = launch g rc p := by
    simp only [launch, hproj, sphereProj3D_of_sphere hrc hp]
  simp only [normalExp, hl, hn, sub_sub_cancel]

/-- On a good tube the launch curves stay in the annulus of width `ρ`. -/
theorem cutFlow_launch_mem (h : NormalExpSetting g rc ρ V) (ht : IsNormalTube g rc ρ V η)
    {p : E3} (hp : p ∈ sphere (0 : E3) rc) {t : ℝ} (htI : t ∈ Ioo (-η) η) :
    (cutFlow g rc ρ V (launch g rc p) t).1 ∈ annulus rc ρ := by
  have htrc : t < rc := by linarith [htI.2, ht.le, h.ρ_lt]
  obtain ⟨hn, hE⟩ := normalExp_ray h hp htrc
  rw [← hE]
  refine ht.mapsTo ?_
  change |‖((rc - t) / rc) • p‖ - rc| < η
  rw [hn, show rc - t - rc = -t by ring, abs_neg, abs_lt]
  exact ⟨htI.1, htI.2⟩

lemma annulus_subset_W (h : NormalExpSetting g rc ρ V) {W : Set E3}
    (hAW : closedAnnulus rc (3 * ρ) ⊆ W) : annulus rc ρ ⊆ W := fun x hx =>
  hAW (by
    have := (show |‖x‖ - rc| < ρ from hx)
    change |‖x‖ - rc| ≤ 3 * ρ
    linarith [h.ρ_pos])

/-- **Unit speed.** On a good tube the launch curves have `g`-speed `1`. -/
theorem speed_launch (h : NormalExpSetting g rc ρ V) (ht : IsNormalTube g rc ρ V η)
    {p : E3} (hp : p ∈ sphere (0 : E3) rc) {t : ℝ} (htI : t ∈ Ioo (-η) η) :
    g (cutFlow g rc ρ V (launch g rc p) t).1 (cutFlow g rc ρ V (launch g rc p) t).2
      (cutFlow g rc ρ V (launch g rc p) t).2 = 1 := by
  obtain ⟨W, -, hAW, hWc⟩ := h.nhd
  have hrc := h.rc_pos
  set c := cutFlow g rc ρ V (launch g rc p)
  have hg : Differentiable ℝ g := h.smooth.differentiable (by simp)
  have hder : ∀ s ∈ Ioo (-η) η,
      HasDerivAt (fun s => g (c s).1 (c s).2 (c s).2) 0 s := by
    intro s hs
    have hc := ht.geodesic p hp s hs
    have hx : HasDerivAt (fun s => (c s).1) (c s).2 s := by
      have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt s hc
      have h4 : HasDerivAt (fun s => (c s).1)
          ((ContinuousLinearMap.fst ℝ E3 E3) (geodesicField g (metricDeriv g) (c s))) s := h3
      simpa [geodesicField] using h4
    have hv : HasDerivAt (fun s => (c s).2) (christoffel g (metricDeriv g) (c s).1 (c s).2) s := by
      have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt s hc
      have h4 : HasDerivAt (fun s => (c s).2)
          ((ContinuousLinearMap.snd ℝ E3 E3) (geodesicField g (metricDeriv g) (c s))) s := h3
      simpa [geodesicField] using h4
    have hd := hasDerivAt_metric3 hg hx hv hv
    have hW := annulus_subset_W h hAW (cutFlow_launch_mem h ht hp hs)
    have hk := christoffel_metricDeriv_spec' (hWc _ hW).1 (c s).2 (c s).2
    have hsym := (hWc _ hW).2 (c s).2 (christoffel g (metricDeriv g) (c s).1 (c s).2)
    convert hd using 1
    simp only [koszulForm, metricDeriv_apply] at hk
    linarith
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv) htI ⟨by linarith [ht.pos], ht.pos⟩
  rw [hconst]
  have hpW := h.sphere_subset hAW hp
  obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive (hWc p hpW).1
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp; linarith
  have hl : launch g rc p = (p, inwardUnitMetricNormal3D g p) := by
    simp [launch, sphereProj3D_of_sphere hrc hp]
  simp only [c, cutFlow_zero h, hl]
  exact inwardUnitMetricNormal3D_unit hc₀ (hWc p hpW).2 hlo hp0

/-- **Gauss lemma.** `E_g^* g` is in semigeodesic form on a good tube: with `n = ‖z‖⁻¹ • z`,
`g(E z)(D n, D n) = 1` and `g(E z)(D n, D w) = 0` for `w ⊥ z`, where `D = D E_g z`. -/
theorem normalExp_gauss (h : NormalExpSetting g rc ρ V) (ht : IsNormalTube g rc ρ V η) {z : E3}
    (hz : z ∈ annulus rc η) :
    g (normalExp g rc ρ V z) (fderiv ℝ (normalExp g rc ρ V) z (‖z‖⁻¹ • z))
        (fderiv ℝ (normalExp g rc ρ V) z (‖z‖⁻¹ • z)) = 1 ∧
      ∀ w : E3, inner ℝ z w = 0 →
        g (normalExp g rc ρ V z) (fderiv ℝ (normalExp g rc ρ V) z (‖z‖⁻¹ • z))
          (fderiv ℝ (normalExp g rc ρ V) z w) = 0 := by
  obtain ⟨W, -, hAW, hWc⟩ := h.nhd
  have hrc := h.rc_pos
  have hηrc : η ≤ rc := ht.le.trans h.ρ_lt.le
  have hη := ht.pos
  have hz0 := ne_zero_of_mem_annulus hηrc hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨p, hpd⟩ : ∃ p, sphereProj3D rc z = p := ⟨_, rfl⟩
  have hp : p ∈ sphere (0 : E3) rc := hpd ▸ sphereProj3D_mem_sphere hrc hz0
  have ht₀ : rc - ‖z‖ ∈ Ioo (-η) η := by
    have := abs_lt.1 (show |‖z‖ - rc| < η from hz); constructor <;> linarith
  have h0I : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hg : Differentiable ℝ g := h.smooth.differentiable (by simp)
  let H : E3 × ℝ → E3 × E3 := fun q => cutFlow g rc ρ V (launch g rc q.1) q.2
  have hI1 : ∀ {t : ℝ}, t ∈ Ioo (-η) η → t ∈ Ioo (-1 : ℝ) 1 := fun ht' =>
    ⟨by linarith [ht'.1, ht.le_one], by linarith [ht'.2, ht.le_one]⟩
  have hHt : ∀ y : E3, y ≠ 0 → ∀ t ∈ Ioo (-η) η,
      HasDerivAt (fun t => H (y, t)) (geodesicField g (metricDeriv g) (H (y, t))) t := by
    intro y hy t htI
    have := ht.geodesic _ (sphereProj3D_mem_sphere hrc hy) t htI
    rw [launch_sphereProj3D h hy] at this
    exact this
  have hHd : ∀ y : E3, y ≠ 0 → ∀ t ∈ Ioo (-η) η, HasFDerivAt H (fderiv ℝ H (y, t)) (y, t) :=
    fun y hy t htI => ((contDiffAt_flowMap h hy (hI1 htI)).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ (y : E3) (t : ℝ),
      HasDerivAt (fun t' : ℝ => ((y, t') : E3 × ℝ)) ((0 : E3), (1 : ℝ)) t :=
    fun y t => (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have hfd1 : ∀ y : E3, y ≠ 0 → ∀ t ∈ Ioo (-η) η,
      (fderiv ℝ H (y, t) ((0 : E3), (1 : ℝ))).1 = (H (y, t)).2 := by
    intro y hy t htI
    have h1 := (hHd y hy t htI).comp_hasDerivAt t (hline y t)
    have h2 := h1.unique (hHt y hy t htI)
    rw [h2]; rfl
  have hHz : ∀ t, H (z, t) = cutFlow g rc ρ V (launch g rc p) t := fun t => by
    change cutFlow g rc ρ V (launch g rc z) t = _
    rw [← hpd, launch_sphereProj3D h hz0]
  have hpos1 : ∀ t ∈ Ioo (-η) η, ∀ x, x = (H (z, t)).1 → x ∈ W := fun t htI x hx => by
    rw [hx, hHz]; exact annulus_subset_W h hAW (cutFlow_launch_mem h ht hp htI)
  have hEz : normalExp g rc ρ V z = (H (z, rc - ‖z‖)).1 := rfl
  set D := fderiv ℝ (normalExp g rc ρ V) z with hD_def
  have hD : HasFDerivAt (normalExp g rc ρ V) D z :=
    ((ht.contDiffOn.contDiffAt ((isOpen_annulus rc η).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  -- the radial direction
  have hDn : D (‖z‖⁻¹ • z) = -(H (z, rc - ‖z‖)).2 := by
    have hr : HasDerivAt (fun s : ℝ => z + s • (‖z‖⁻¹ • z)) (‖z‖⁻¹ • z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (‖z‖⁻¹ • z)).const_add z
    have hcomp := hD.comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp)
    have hflow := hHt z hz0 (rc - ‖z‖) ht₀
    have hneg : HasDerivAt (fun s : ℝ => (H (z, rc - ‖z‖ - s)).1) (-(H (z, rc - ‖z‖)).2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => rc - ‖z‖ - s) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (rc - ‖z‖)
      have h2 := hflow.scomp_of_eq (0 : ℝ) h1 (by ring)
      have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) h2
      have h4 : HasDerivAt (fun s : ℝ => (H (z, rc - ‖z‖ - s)).1)
          ((ContinuousLinearMap.fst ℝ E3 E3)
            ((-1 : ℝ) • geodesicField g (metricDeriv g) (H (z, rc - ‖z‖)))) 0 := h3
      simpa [geodesicField] using h4
    have hev : (fun s : ℝ => normalExp g rc ρ V (z + s • (‖z‖⁻¹ • z))) =ᶠ[𝓝 0]
        (fun s : ℝ => (H (z, rc - ‖z‖ - s)).1) := by
      filter_upwards [Ioo_mem_nhds (show -‖z‖ < (0 : ℝ) by linarith) hzn] with s hs
      have hpos : 0 < 1 + ‖z‖⁻¹ * s := by
        have : -1 < ‖z‖⁻¹ * s := by
          rw [← div_eq_inv_mul, lt_div_iff₀ hzn]; linarith [hs.1]
        linarith
      have hvec : z + s • (‖z‖⁻¹ • z) = (1 + ‖z‖⁻¹ * s) • z := by
        rw [smul_smul, add_smul, one_smul, mul_comm]
      have hnorm : ‖z + s • (‖z‖⁻¹ • z)‖ = ‖z‖ + s := by
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        field_simp
      have hproj : sphereProj3D rc (z + s • (‖z‖⁻¹ • z)) = sphereProj3D rc z := by
        have hc : rc * (‖z‖ + s)⁻¹ * (1 + ‖z‖⁻¹ * s) = rc * ‖z‖⁻¹ := by
          have : ‖z‖ + s ≠ 0 := by linarith [hs.1]
          field_simp
        simp only [sphereProj3D]
        rw [hnorm, hvec, smul_smul, smul_smul, smul_smul, hc]
      have hl : launch g rc (z + s • (‖z‖⁻¹ • z)) = launch g rc z := by
        simp only [launch, hproj]
      change (cutFlow g rc ρ V (launch g rc _) (rc - ‖_‖)).1 =
        (cutFlow g rc ρ V (launch g rc z) (rc - ‖z‖ - s)).1
      rw [hl, hnorm]; congr 2; ring
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hneg
  refine ⟨?_, fun w hw => ?_⟩
  · rw [hEz, hDn]
    simp only [map_neg, neg_apply, neg_neg]
    rw [hHz]
    exact speed_launch h ht hp ht₀
  -- the variation through launch points
  let J : ℝ → E3 × E3 := fun t => fderiv ℝ H (z, t) ((w, 0) : E3 × ℝ)
  have hr : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hJs : ∀ t ∈ Ioo (-η) η, HasDerivAt (fun s : ℝ => H (z + s • w, t)) (J t) 0 := by
    intro t htI
    have hs : HasDerivAt (fun s : ℝ => ((z + s • w, t) : E3 × ℝ)) ((w, (0 : ℝ))) 0 :=
      hr.prodMk (hasDerivAt_const (0 : ℝ) t)
    exact (hHd z hz0 t htI).comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)
  -- Schwarz: `∂_t (J t).1 = (J t).2`
  have hJt : ∀ t ∈ Ioo (-η) η, HasDerivAt (fun t => (J t).1) (J t).2 t := by
    intro t htI
    have hC := contDiffAt_flowMap h hz0 (hI1 htI)
    have hD2 : DifferentiableAt ℝ (fderiv ℝ H) (z, t) :=
      (hC.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hsymm := hC.isSymmSndFDerivAt (by simp)
    have h1 : HasDerivAt (fun t => fderiv ℝ H (z, t))
        (fderiv ℝ (fderiv ℝ H) (z, t) ((0 : E3), (1 : ℝ))) t :=
      hD2.hasFDerivAt.comp_hasDerivAt t (hline z t)
    have h2 : HasDerivAt J (fderiv ℝ (fderiv ℝ H) (z, t) ((0 : E3), (1 : ℝ)) (w, 0)) t := by
      have := h1.clm_apply (hasDerivAt_const t ((w, 0) : E3 × ℝ))
      simpa using this
    have hL : HasFDerivAt (fun q => (fderiv ℝ H q ((0 : E3), (1 : ℝ))).1)
        ((ContinuousLinearMap.fst ℝ E3 E3).comp
          ((fderiv ℝ (fderiv ℝ H) (z, t)).flip ((0 : E3), (1 : ℝ)))) (z, t) := by
      have := hD2.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : E3), (1 : ℝ)) (z, t))
      have h' := (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp (z, t) this
      refine h'.congr_fderiv ?_
      rw [ContinuousLinearMap.comp_zero, zero_add]
    have hev : (fun q => (fderiv ℝ H q ((0 : E3), (1 : ℝ))).1) =ᶠ[𝓝 (z, t)]
        (fun q => (H q).2) := by
      have hO : IsOpen {q : E3 × ℝ | q.1 ≠ 0 ∧ q.2 ∈ Ioo (-η) η} :=
        (isOpen_ne.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
      filter_upwards [hO.mem_nhds ⟨hz0, htI⟩] with q hq
      exact hfd1 q.1 hq.1 q.2 hq.2
    have hR : HasFDerivAt (fun q => (H q).2)
        ((ContinuousLinearMap.snd ℝ E3 E3).comp (fderiv ℝ H (z, t))) (z, t) :=
      (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp (z, t) (hHd z hz0 t htI)
    have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    have hval := congrArg (fun L => L ((w, 0) : E3 × ℝ)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hval
    have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt t h2
    have h4 : HasDerivAt (fun t => (J t).1)
        ((ContinuousLinearMap.fst ℝ E3 E3)
          (fderiv ℝ (fderiv ℝ H) (z, t) ((0 : E3), (1 : ℝ)) (w, 0))) t := h3
    refine h4.congr_deriv ?_
    rw [ContinuousLinearMap.coe_fst', hsymm ((0 : E3), (1 : ℝ)) (w, 0)]
    exact hval
  -- the `s`-derivative of the unit speed
  have henergy : ∀ t ∈ Ioo (-η) η,
      fderiv ℝ g (H (z, t)).1 (J t).1 (H (z, t)).2 (H (z, t)).2 +
        g (H (z, t)).1 (J t).2 (H (z, t)).2 + g (H (z, t)).1 (H (z, t)).2 (J t).2 = 0 := by
    intro t htI
    have h1 := hJs t htI
    have hx : HasDerivAt (fun s : ℝ => (H (z + s • w, t)).1) (J t).1 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) h1
    have hv : HasDerivAt (fun s : ℝ => (H (z + s • w, t)).2) (J t).2 0 :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) h1
    have hd := hasDerivAt_metric3 hg hx hv hv
    have hconst : HasDerivAt
        (fun s : ℝ => g (H (z + s • w, t)).1 (H (z + s • w, t)).2 (H (z + s • w, t)).2) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      have hcont : ContinuousAt (fun s : ℝ => z + s • w) 0 := by fun_prop
      filter_upwards [hcont.eventually_ne (by simpa using hz0)] with s hs
      have := speed_launch h ht (sphereProj3D_mem_sphere hrc hs) htI
      rw [launch_sphereProj3D h hs] at this
      exact this
    have := hd.unique hconst
    simpa using this
  -- `F t = g(γ t)(γ' t, J₁ t)` is constant
  have hF : ∀ t ∈ Ioo (-η) η,
      HasDerivAt (fun t => g (H (z, t)).1 (H (z, t)).2 (J t).1) 0 t := by
    intro t htI
    have hc := hHt z hz0 t htI
    have hx : HasDerivAt (fun t => (H (z, t)).1) (H (z, t)).2 t := by
      have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt t hc
      have h4 : HasDerivAt (fun t => (H (z, t)).1)
          ((ContinuousLinearMap.fst ℝ E3 E3) (geodesicField g (metricDeriv g) (H (z, t)))) t := h3
      simpa [geodesicField] using h4
    have hv : HasDerivAt (fun t => (H (z, t)).2)
        (christoffel g (metricDeriv g) (H (z, t)).1 (H (z, t)).2) t := by
      have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt t hc
      have h4 : HasDerivAt (fun t => (H (z, t)).2)
          ((ContinuousLinearMap.snd ℝ E3 E3) (geodesicField g (metricDeriv g) (H (z, t)))) t := h3
      simpa [geodesicField] using h4
    have hd := hasDerivAt_metric3 hg hx hv (hJt t htI)
    have hW := hpos1 t htI _ rfl
    have hk := christoffel_metricDeriv_spec' (hWc _ hW).1 (H (z, t)).2 (J t).1
    have hsym := (hWc _ hW).2 (J t).2 (H (z, t)).2
    have he := henergy t htI
    convert hd using 1
    simp only [koszulForm, metricDeriv_apply] at hk
    linarith
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hF s hs).deriv) ht₀ h0I
  -- the initial value
  have hJ0 : (J 0).1 = sphereProj3DDeriv rc z w := by
    have h1 := hJs 0 h0I
    have h2 : HasDerivAt (fun s : ℝ => (H (z + s • w, 0)).1) (J 0).1 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (fun s : ℝ => (H (z + s • w, 0)).1) (sphereProj3DDeriv rc z w) 0 := by
      have hproj := (sphereProj3D_hasFDerivAt (R := rc) hz0).comp_hasDerivAt_of_eq (0 : ℝ) hr
        (by simp)
      refine hproj.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      change (cutFlow g rc ρ V (launch g rc (z + s • w)) 0).1 = sphereProj3D rc (z + s • w)
      rw [cutFlow_zero h]; rfl
    exact h2.unique h3
  have hF0 : g (H (z, 0)).1 (H (z, 0)).2 (J 0).1 = 0 := by
    have hH0 : H (z, 0) = (sphereProj3D rc z, inwardUnitMetricNormal3D g (sphereProj3D rc z)) :=
      cutFlow_zero h _
    have hpW := hpos1 0 h0I _ rfl
    rw [hH0] at hpW ⊢
    obtain ⟨c₀, hc₀, hlo⟩ := exists_lower_of_isCoercive (hWc _ hpW).1
    rw [hJ0, sphereProj3DDeriv_apply_orth (by rw [real_inner_comm]; exact hw)]
    refine inwardUnitMetricNormal3D_orth hc₀ (hWc _ hpW).2 hlo ?_
    simp [sphereProj3D, inner_smul_left, inner_smul_right, real_inner_comm, hw]
  -- the tangential direction
  have hDw : D w = (J (rc - ‖z‖)).1 := by
    have h1 := hD.comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp)
    have hnsq : HasDerivAt (fun s : ℝ => ‖z + s • w‖ ^ 2) 0 0 := by
      have := hr.norm_sq
      simpa [real_inner_comm, hw] using this
    have hn : HasDerivAt (fun s : ℝ => ‖z + s • w‖) 0 0 := by
      have := hnsq.sqrt (by simpa using hzn.ne')
      simpa [Real.sqrt_sq (norm_nonneg _)] using this
    have hT : HasDerivAt (fun s : ℝ => ((z + s • w, rc - ‖z + s • w‖) : E3 × ℝ))
        ((w, (0 : ℝ))) 0 := by
      simpa using hr.prodMk (hn.const_sub rc)
    have h2 := (hHd z hz0 _ ht₀).comp_hasDerivAt_of_eq (0 : ℝ) hT (by simp)
    have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) h2
    have h4 : HasDerivAt (fun s : ℝ => normalExp g rc ρ V (z + s • w)) (J (rc - ‖z‖)).1 0 := h3
    exact h1.unique h4
  rw [hEz, hDn, hDw, map_neg, neg_apply, hconst, hF0, neg_zero]

end MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
