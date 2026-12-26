/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D

/-!
# Rigid (`SE(3)`) sensor-frame misalignment in known-boundary 3D Helmholtz recovery

`KnownBoundaryHelmholtzStability3D` bounds the interior contrast error by a data term plus the
surface term `J · |Ω₁ △ Ω₂|`, where `Ω₂` is the surface prior. In a hybrid rig the prior is
measured in the depth-camera frame and carried into the RF-array frame by an estimated rigid
transform. A registration error is a rigid motion `e x = Q x + t` (the estimated transform
composed with the inverse of the true one, written in the RF frame), so the prior actually used
is `e(Ω₂)`. This file adds that 6-DOF error next to the intrinsic surface error.

## Model

* Translation error `‖t‖ ≤ εt`.
* Rotation error `‖Q x - x‖ ≤ εr ‖x‖` for every `x` (that is, `‖Q - 1‖ ≤ εr`; for a rotation by
  angle `θ` this is `2 sin (θ / 2) ≤ θ`, so a bound on the angle in radians is a valid `εr`).
  Only `Q` being a linear isometry is used.
* The lever arm `R`: every point of the prior lies within `R` of the RF-frame origin (the
  rotation centre of `e`).
* A boundary-layer bound for the prior: the set of points within `d` of `Ω₂` on either side of
  its boundary has volume at most `P d` for `d ≤ d₀` (`HasBoundaryLayerBound`). For a ball of
  radius `r` this holds with `P = 32 π r² / 3`, `d₀ = r` (`hasBoundaryLayerBound_closedBall`).

## Main results

* `symmDiff_rigidImage_subset_boundaryLayer`: `Ω △ e(Ω)` lies in the boundary layer of width
  `‖t‖ + εr R`.
* `toReal_volume_symmDiff_rigidImage_le`:
  `|Ω₁ △ e(Ω₂)| ≤ |Ω₁ △ Ω₂| + P (εt + εr R)`, the `ε_SE(3)` term next to `ε_∂Ω`.
* `misaligned_helmholtz_log_stability`, `misaligned_helmholtz_increasing_stability_KU`: the
  `#1428` log and Krupchyk–Uhlmann estimates with the surface term replaced by
  `J (|Ω₁ △ Ω₂| + P (εt + εr R))`.
* `se3_term_le_of_tolerances`: a budget `B` for the misalignment term is met by
  `εt ≤ B / (2 P)` and `εr ≤ B / (2 P R)`.
* `ball_se3_term_le_fraction`: for a ball prior of radius `r`, a budget of a fraction `β` of the
  ball's volume is met by `εt ≤ β r / 16` and `εr ≤ β r / (16 R)`.
* `misalignment_hyps_consistent`: the new hypotheses hold together with `t ≠ 0` and `Q ≠ 1`.

The layer bound charges the whole two-sided layer: for a ball translated by a small `‖t‖` the
bound `P ‖t‖ = 32 π r² ‖t‖ / 3` is about `16 / 3` times the true `|Ω △ (Ω + t)| ≈ 2 π r² ‖t‖`,
so the tolerances it gives are safe, not tight.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D

open MeasureTheory FourierTransform Metric Set
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D
open MathlibExt.Analysis.Scattering.HelmholtzPointwiseFourier3D
open MathlibExt.Analysis.Scattering.HelmholtzLogStability3D
open MathlibExt.Analysis.Scattering.KnownBoundaryHelmholtzStability3D

/-! ### Section 1: rigid motions and boundary layers -/

/-- The rigid motion `x ↦ Q x + t`. -/
def rigidMap (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) (x : R3) : R3 := Q x + t

/-- The image of a support set under the rigid motion `x ↦ Q x + t`. -/
def rigidImage (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) (Ω : Set R3) : Set R3 := rigidMap Q t '' Ω

theorem rigidImage_eq_preimage (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) (Ω : Set R3) :
    rigidImage Q t Ω = (fun x => Q.symm (x - t)) ⁻¹' Ω := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [rigidMap] using hy
  · intro hx
    exact ⟨Q.symm (x - t), hx, by simp [rigidMap]⟩

theorem measurableSet_rigidImage (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {Ω : Set R3}
    (hΩ : MeasurableSet Ω) : MeasurableSet (rigidImage Q t Ω) := by
  rw [rigidImage_eq_preimage]
  exact hΩ.preimage (Q.symm.continuous.comp (continuous_id.sub continuous_const)).measurable

theorem rigidImage_subset_closedBall (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {Ω : Set R3} {R : ℝ}
    (hΩ : Ω ⊆ closedBall (0 : R3) R) : rigidImage Q t Ω ⊆ closedBall (0 : R3) (R + ‖t‖) := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' := hΩ hy
  rw [mem_closedBall_zero_iff] at hy' ⊢
  calc ‖rigidMap Q t y‖ = ‖Q y + t‖ := rfl
    _ ≤ ‖Q y‖ + ‖t‖ := norm_add_le _ _
    _ = ‖y‖ + ‖t‖ := by rw [Q.norm_map]
    _ ≤ R + ‖t‖ := by linarith

/-- The two-sided boundary layer of width `d` of `Ω`. -/
def boundaryLayer (Ω : Set R3) (d : ℝ) : Set R3 :=
  (cthickening d Ω \ Ω) ∪ (Ω ∩ cthickening d Ωᶜ)

theorem measurableSet_boundaryLayer {Ω : Set R3} (hΩ : MeasurableSet Ω) (d : ℝ) :
    MeasurableSet (boundaryLayer Ω d) :=
  (isClosed_cthickening.measurableSet.diff hΩ).union
    (hΩ.inter isClosed_cthickening.measurableSet)

/-- Pointwise displacement of `x ↦ Q x + t` on `closedBall 0 R`. -/
theorem norm_rigid_displacement_le (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {εr R : ℝ} (hεr : 0 ≤ εr)
    (hQ : ∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖Q x + t - x‖ ≤ ‖t‖ + εr * R := by
  calc ‖Q x + t - x‖ = ‖(Q x - x) + t‖ := by congr 1; abel
    _ ≤ ‖Q x - x‖ + ‖t‖ := norm_add_le _ _
    _ ≤ εr * ‖x‖ + ‖t‖ := by linarith [hQ x]
    _ ≤ εr * R + ‖t‖ := by nlinarith
    _ = ‖t‖ + εr * R := add_comm _ _

/-- **Geometric core.** Moving `Ω ⊆ closedBall 0 R` by a rigid motion with translation `t` and
rotation error `‖Q x - x‖ ≤ εr ‖x‖` changes it only inside its boundary layer of width
`‖t‖ + εr * R`. -/
theorem symmDiff_rigidImage_subset_boundaryLayer (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {εr R : ℝ}
    (hεr : 0 ≤ εr) (hQ : ∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) {Ω : Set R3}
    (hΩ : Ω ⊆ closedBall (0 : R3) R) :
    symmDiff Ω (rigidImage Q t Ω) ⊆ boundaryLayer Ω (‖t‖ + εr * R) := by
  intro x hx
  rcases Set.mem_symmDiff.mp hx with ⟨hxΩ, hxI⟩ | ⟨hxI, hxΩ⟩
  · -- `x ∈ Ω`, `x ∉ e(Ω)`: the preimage point `z = e⁻¹ x` lies outside `Ω`.
    set z : R3 := Q.symm (x - t)
    have hz : z ∉ Ω := by
      intro hz
      exact hxI ((rigidImage_eq_preimage Q t Ω).symm ▸ hz)
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hΩ hxΩ)
    have hdist : dist x z ≤ ‖t‖ + εr * R := by
      rw [dist_eq_norm, ← Q.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
        show Q x - (x - t) = Q x + t - x by abel]
      exact norm_rigid_displacement_le Q t hεr hQ hxR
    exact Or.inr ⟨hxΩ, mem_cthickening_of_dist_le x z _ _ hz hdist⟩
  · -- `x ∈ e(Ω)`, `x ∉ Ω`: `x = e y` with `y ∈ Ω` close to `x`.
    obtain ⟨y, hy, rfl⟩ := hxI
    have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hΩ hy)
    have hdist : dist (rigidMap Q t y) y ≤ ‖t‖ + εr * R := by
      rw [dist_eq_norm]
      exact norm_rigid_displacement_le Q t hεr hQ hyR
    exact Or.inl ⟨mem_cthickening_of_dist_le _ y _ _ hy hdist, hxΩ⟩

/-- Volume form: the misregistered shell is at most the intrinsic shell plus the layer. -/
theorem volume_symmDiff_rigidImage_le (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {εr R : ℝ}
    (hεr : 0 ≤ εr) (hQ : ∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) {Ω₁ Ω₂ : Set R3}
    (hΩ₂ : Ω₂ ⊆ closedBall (0 : R3) R) :
    volume (symmDiff Ω₁ (rigidImage Q t Ω₂)) ≤
      volume (symmDiff Ω₁ Ω₂) + volume (boundaryLayer Ω₂ (‖t‖ + εr * R)) := by
  calc volume (symmDiff Ω₁ (rigidImage Q t Ω₂))
      ≤ volume (symmDiff Ω₁ Ω₂ ∪ symmDiff Ω₂ (rigidImage Q t Ω₂)) :=
        measure_mono (symmDiff_triangle Ω₁ Ω₂ _)
    _ ≤ volume (symmDiff Ω₁ Ω₂) + volume (symmDiff Ω₂ (rigidImage Q t Ω₂)) :=
        measure_union_le _ _
    _ ≤ _ := by
        gcongr
        exact symmDiff_rigidImage_subset_boundaryLayer Q t hεr hQ hΩ₂

/-- Boundary-layer (Minkowski-content type) bound: the layer of width `d ≤ d₀` has volume at
most `P * d`. This is the one geometric property of the body the error budget uses. -/
def HasBoundaryLayerBound (Ω : Set R3) (P d₀ : ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → d ≤ d₀ → volume (boundaryLayer Ω d) ≤ ENNReal.ofReal (P * d)

/-- Real-valued shell bound with the explicit SE(3) term `P * (εt + εr * R)`. -/
theorem toReal_volume_symmDiff_rigidImage_le (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {εt εr R P d₀ : ℝ}
    (hεr : 0 ≤ εr) (hQ : ∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) (ht : ‖t‖ ≤ εt) (hR : 0 ≤ R)
    {Ω₁ Ω₂ : Set R3} (hΩ₁ : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂ : Ω₂ ⊆ closedBall (0 : R3) R)
    (hlayer : HasBoundaryLayerBound Ω₂ P d₀) (hd₀ : εt + εr * R ≤ d₀) (hP : 0 ≤ P) :
    (volume (symmDiff Ω₁ (rigidImage Q t Ω₂))).toReal ≤
      (volume (symmDiff Ω₁ Ω₂)).toReal + P * (εt + εr * R) := by
  have hd0 : 0 ≤ ‖t‖ + εr * R := by positivity
  have hSfin : volume (symmDiff Ω₁ Ω₂) ≠ ⊤ := by
    refine ((measure_mono ?_).trans_lt (measure_closedBall_lt_top (x := (0 : R3)) (r := R))).ne
    intro x hx
    exact hx.elim (fun h => hΩ₁ h.1) (fun h => hΩ₂ h.1)
  have hlay : volume (boundaryLayer Ω₂ (‖t‖ + εr * R)) ≤ ENNReal.ofReal (P * (εt + εr * R)) :=
    (hlayer _ hd0 (by linarith)).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hbound : volume (symmDiff Ω₁ (rigidImage Q t Ω₂)) ≤
      volume (symmDiff Ω₁ Ω₂) + ENNReal.ofReal (P * (εt + εr * R)) :=
    (volume_symmDiff_rigidImage_le Q t hεr hQ (Ω₁ := Ω₁) hΩ₂).trans (by gcongr)
  have hnn : 0 ≤ P * (εt + εr * R) := mul_nonneg hP (by nlinarith [norm_nonneg t])
  calc (volume (symmDiff Ω₁ (rigidImage Q t Ω₂))).toReal
      ≤ (volume (symmDiff Ω₁ Ω₂) + ENNReal.ofReal (P * (εt + εr * R))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSfin, ENNReal.ofReal_ne_top⟩) hbound
    _ = (volume (symmDiff Ω₁ Ω₂)).toReal + P * (εt + εr * R) := by
        rw [ENNReal.toReal_add hSfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn]

/-! ### Section 2: ball witness, the layer constant of a ball -/

theorem boundaryLayer_closedBall_subset {r d : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    boundaryLayer (closedBall (0 : R3) r) d ⊆
      closedBall (0 : R3) (r + d) \ ball (0 : R3) (r - d) := by
  rintro x (⟨hx, hxn⟩ | ⟨hx, hxc⟩)
  · rw [cthickening_closedBall hd hr] at hx
    refine ⟨by rw [mem_closedBall] at hx ⊢; linarith, ?_⟩
    intro hb
    exact hxn (ball_subset_closedBall
      (ball_subset_ball (by linarith : r - d ≤ r) hb))
  · refine ⟨closedBall_subset_closedBall (by linarith) hx, ?_⟩
    intro hb
    rw [mem_ball_zero_iff] at hb
    rw [mem_cthickening_iff] at hxc
    have hlow : ENNReal.ofReal (r - ‖x‖) ≤ infEDist x (closedBall (0 : R3) r)ᶜ := by
      rw [le_infEDist]
      intro y hy
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
    have := hlow.trans hxc
    rw [ENNReal.ofReal_le_ofReal_iff hd] at this
    linarith

/-- **Ball witness.** A ball of radius `r` has layer constant `P = 32 π r² / 3` for `d ≤ r`. -/
theorem hasBoundaryLayerBound_closedBall {r : ℝ} (hr : 0 ≤ r) :
    HasBoundaryLayerBound (closedBall (0 : R3) r) (32 * Real.pi * r ^ 2 / 3) r := by
  intro d hd hdr
  have hsub := boundaryLayer_closedBall_subset hd hr
  have hrd : 0 ≤ r - d := by linarith
  refine (measure_mono hsub).trans ?_
  rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
  rw [EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hrd,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hπ := Real.pi_pos
  have hdd : d ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hd hdr 2
  have key : (r + d) ^ 3 - (r - d) ^ 3 ≤ 8 * r ^ 2 * d := by
    nlinarith [mul_le_mul_of_nonneg_right hdd hd]
  nlinarith

/-! ### Section 3: tolerances from a shell-volume budget -/

/-- **Equal-split calibration tolerance.** If the misalignment budget is `B` (extra shell volume)
and the translation and rotation errors satisfy `εt ≤ B / (2 P)`, `εr ≤ B / (2 P R)`, then the
SE(3) term `P (εt + εr R)` is at most `B`. -/
theorem se3_term_le_of_tolerances {P R B εt εr : ℝ} (hP : 0 < P) (hR : 0 < R)
    (ht : εt ≤ B / (2 * P)) (hr : εr ≤ B / (2 * P * R)) :
    P * (εt + εr * R) ≤ B := by
  have h1 : P * εt ≤ B / 2 := by
    calc P * εt ≤ P * (B / (2 * P)) := by gcongr
      _ = B / 2 := by field_simp
  have h2 : P * (εr * R) ≤ B / 2 := by
    calc P * (εr * R) ≤ P * ((B / (2 * P * R)) * R) := by gcongr
      _ = B / 2 := by field_simp
  linarith

/-- **Ball tolerances in relative form.** For a ball of radius `r` with layer constant
`32 π r² / 3`, a budget of a fraction `β` of the ball's volume `4 π r³ / 3` is met when
`εt ≤ β r / 16` and `εr ≤ β r / (16 R)` (no `π` survives). -/
theorem ball_se3_term_le_fraction {r R β εt εr : ℝ} (hr : 0 < r) (hR : 0 < R)
    (ht : εt ≤ β * r / 16) (hεr : εr ≤ β * r / (16 * R)) :
    32 * Real.pi * r ^ 2 / 3 * (εt + εr * R) ≤ β * (4 * Real.pi * r ^ 3 / 3) := by
  have hP : 0 < 32 * Real.pi * r ^ 2 / 3 := by positivity
  refine se3_term_le_of_tolerances hP hR ?_ ?_
  · convert ht using 1; field_simp; ring
  · convert hεr using 1; field_simp; ring

/-! ### Section 4: interior stability with the `SE(3)` term -/

/-- **Joint log stability under data error, surface error and `SE(3)` misregistration.**
The prior used is `e(Ω₂)` with `e x = Q x + t`; the surface term of
`knownBoundary_helmholtz_log_stability` becomes `J (|Ω₁ △ Ω₂| + P (εt + εr R))`. -/
theorem misaligned_helmholtz_log_stability {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {εt εr P d₀ : ℝ} (hεr : 0 ≤ εr)
    (hQ : ∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) (ht : ‖t‖ ≤ εt)
    (hlayer : HasBoundaryLayerBound Ω₂ P d₀) (hd₀ : εt + εr * R ≤ d₀) (hP : 0 ≤ P)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ rigidImage Q t Ω₂)) {L M δ α S_H J : ℝ}
    (hRL : 2 * (R + εt) < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ rigidImage Q t Ω₂) η₁)
        (cgoPotential k (Ω₁ ∪ rigidImage Q t Ω₂) η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ (rigidImage Q t Ω₂)),
      ‖contrastExt (Ω₁ ∪ rigidImage Q t Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ rigidImage Q t Ω₂)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ rigidImage Q t Ω₂)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt (hΩ₁.inter (measurableSet_rigidImage Q t hΩ₂)) hR
        (Set.inter_subset_left.trans hΩ₁sub)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))).toLp
        (contrastExt (Ω₁ ∩ rigidImage Q t Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂))))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (Real.sqrt δ * (helmP0 L k M + helmP1 L * (Real.log (1 / δ) / (8 * L))) ^ 2 +
            J * ((volume (symmDiff Ω₁ Ω₂)).toReal + P * (εt + εr * R))) *
          bandRadius α (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hRt : 0 < R + ‖t‖ := by positivity
  have h := knownBoundary_helmholtz_log_stability hΩ₁ (measurableSet_rigidImage Q t hΩ₂) hRt
    (hΩ₁sub.trans (closedBall_subset_closedBall (by linarith [norm_nonneg t])))
    (rigidImage_subset_closedBall Q t hΩ₂sub) k η₁ η₂ (by linarith) hM₁ hM₂ hδ0 hdata hα hSH
    hJ hfJ hsob_int hsob_le hℓ1 hℓ2 hℓ3
  have hV := toReal_volume_symmDiff_rigidImage_le Q t hεr hQ ht hR.le hΩ₁sub hΩ₂sub hlayer hd₀ hP
  have hℓ0 : 0 < Real.log (1 / δ) := by linarith
  have hB : 0 ≤ bandRadius α (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (bandRadius_pos hℓ0).le _
  refine h.trans ?_
  gcongr

/-- **Joint Krupchyk–Uhlmann `k`-increasing stability with the `SE(3)` term.** -/
theorem misaligned_helmholtz_increasing_stability_KU {Ω₁ Ω₂ : Set R3}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {R : ℝ} (hR : 0 < R)
    (hΩ₁sub : Ω₁ ⊆ closedBall (0 : R3) R) (hΩ₂sub : Ω₂ ⊆ closedBall (0 : R3) R)
    (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) {εt εr P d₀ : ℝ} (hεr : 0 ≤ εr)
    (hQ : ∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) (ht : ‖t‖ ≤ εt)
    (hlayer : HasBoundaryLayerBound Ω₂ P d₀) (hd₀ : εt + εr * R ≤ d₀) (hP : 0 ≤ P)
    (k : ℝ) (η₁ η₂ : LInfR3 (Ω₁ ∪ rigidImage Q t Ω₂)) {L M δ α S_H J : ℝ}
    (hRL : 2 * (R + εt) < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (hdata : ∀ ξ : R3,
      HasBoxDataDistLe (cgoFrame ξ) L k
        (cgoPotential k (Ω₁ ∪ rigidImage Q t Ω₂) η₁)
        (cgoPotential k (Ω₁ ∪ rigidImage Q t Ω₂) η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hJ : 0 ≤ J)
    (hfJ : ∀ᵐ x ∂volume.restrict (symmDiff Ω₁ (rigidImage Q t Ω₂)),
      ‖contrastExt (Ω₁ ∪ rigidImage Q t Ω₂) (((k : ℂ) ^ 2) • (η₁ - η₂)) x‖ ≤ J)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ rigidImage Q t Ω₂)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt (Ω₁ ∩ rigidImage Q t Ω₂)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    ‖(memLp_two_contrastExt (hΩ₁.inter (measurableSet_rigidImage Q t hΩ₂)) hR
        (Set.inter_subset_left.trans hΩ₁sub)
        (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂)))).toLp
        (contrastExt (Ω₁ ∩ rigidImage Q t Ω₂) (interiorRestrict (((k : ℂ) ^ 2) • (η₁ - η₂))))‖ ≤
      Real.sqrt (4 * Real.pi / 3) *
          (Real.exp (4 * L * |k|) * Real.sqrt δ *
            (helmP0 L k M + helmP1 L * ((Real.log (1 / δ) + 8 * L * |k|) / (8 * L))) ^ 2 +
            J * ((volume (symmDiff Ω₁ Ω₂)).toReal + P * (εt + εr * R))) *
          bandRadius α (Real.log (1 / δ) + 8 * L * |k|) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ) + 8 * L * |k|)⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hRt : 0 < R + ‖t‖ := by positivity
  have h := knownBoundary_helmholtz_increasing_stability_KU hΩ₁ (measurableSet_rigidImage Q t hΩ₂)
    hRt (hΩ₁sub.trans (closedBall_subset_closedBall (by linarith [norm_nonneg t])))
    (rigidImage_subset_closedBall Q t hΩ₂sub) k η₁ η₂ (by linarith) hM₁ hM₂ hδ0 hdata hα hSH
    hJ hfJ hsob_int hsob_le hℓ1 hℓ2 hℓ3
  have hV := toReal_volume_symmDiff_rigidImage_le Q t hεr hQ ht hR.le hΩ₁sub hΩ₂sub hlayer hd₀ hP
  have hL : 0 < L := by linarith [norm_nonneg t]
  have hT0 : 0 < Real.log (1 / δ) + 8 * L * |k| := by
    have : 0 ≤ 8 * L * |k| := by positivity
    linarith
  have hB : 0 ≤ bandRadius α (Real.log (1 / δ) + 8 * L * |k|) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (bandRadius_pos hT0).le _
  refine h.trans ?_
  gcongr

/-! ### Section 5: non-vacuity of the new hypotheses -/

/-- **Consistency witness.** For a ball prior of radius `r` and a nonzero translation
`0 < τ ≤ r`, every new hypothesis of `misaligned_helmholtz_log_stability` holds and the
misregistered prior differs from the true one. (The rotation hypothesis is shown here with
`Q = 1`; the theorems take any linear isometry `Q`.) -/
theorem misalignment_hyps_consistent {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hτr : τ ≤ r) :
    ∃ (Q : R3 ≃ₗᵢ[ℝ] R3) (t : R3) (εt εr P d₀ : ℝ), t ≠ 0 ∧ 0 ≤ εr ∧
      (∀ x : R3, ‖Q x - x‖ ≤ εr * ‖x‖) ∧ ‖t‖ ≤ εt ∧
      HasBoundaryLayerBound (closedBall (0 : R3) r) P d₀ ∧ εt + εr * r ≤ d₀ ∧ 0 ≤ P ∧
      rigidImage Q t (closedBall (0 : R3) r) ≠ closedBall (0 : R3) r := by
  set t : R3 := EuclideanSpace.single 0 τ with htdef
  have htn : ‖t‖ = τ := by simp [t, abs_of_pos hτ]
  refine ⟨LinearIsometryEquiv.refl ℝ R3, t, τ, 0, 32 * Real.pi * r ^ 2 / 3, r, ?_, le_rfl,
    fun x => by simp, htn.le, hasBoundaryLayerBound_closedBall hr.le, by linarith,
    by positivity, ?_⟩
  · intro h0
    have : ‖t‖ = 0 := by rw [h0, norm_zero]
    linarith
  · intro heq
    set p : R3 := EuclideanSpace.single 0 (-r) with hpdef
    have hp : p ∈ closedBall (0 : R3) r := by
      simp [p, abs_of_pos hr]
    rw [← heq, rigidImage_eq_preimage, mem_preimage, mem_closedBall_zero_iff] at hp
    have hsub : p - t = EuclideanSpace.single 0 (-r - τ) := by
      simp only [p, t, ← PiLp.single_sub]
    have hnorm : ‖p - t‖ = r + τ := by
      rw [hsub]; simp [abs_of_neg (by linarith : -r - τ < 0)]; ring
    change ‖p - t‖ ≤ r at hp
    linarith

end MathlibExt.Analysis.Scattering.RigidMisalignmentHelmholtzStability3D
