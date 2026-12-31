/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The glued metric `G₀` carries full ball lens data (`BR-NL` piece `A1c-2`)

After the first gauge `ψ₀` (a `SphereGauge`), the glued metric `G₀` equals `ψ₀^* g₂` in the
closed ball and `g₁` outside it. This file proves that `G₀` is symmetric, has a true derivative
field `DG₀`, and has the FULL (Euclidean-velocity) ball lens data `SameBallLensData g₁ G₀`, from
the covector lens relation `SameLensCovector g₁ g₂` and one named input: `ψ₀` carries unit
`g₂`-geodesics of the closed ball to unit `G₀`-geodesics of the closed ball
(`GaugeTransportsGeodesics`, the content of the invariance lemma for a `SphereGauge`).

Route at an end point `p ∈ S_R` (Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021), and the
library's `general_metric_boundary_normal_equal_initial_velocity_3D`):
* `Dψ₀ p = id` on `T_p S_R` (`ψ₀` fixes `S_R` pointwise): `fderiv_eq_self_of_fix_sphere`.
* `G₀ p = g₁ p` and `DG₀ p = Dg₁ p` (`G₀ = g₁` on `‖z‖ ≥ R`, a set whose directions at `p` span):
  `fderiv_eq_of_eqOn_exterior`.
* Hence the `g₁ p`-covectors of `γ'` and of the `G₀`-velocity agree on `T_p S_R`, both are
  `g₁ p`-unit, and both point strictly into the ball at the start (strictly out at the end): a
  closed-ball geodesic cannot leave, and tangency is excluded by strict convexity of `S_R` for
  `g₁`, which `G₀` inherits at `p` (`inner_velocity_lt_zero_start`, `..._end`).
* The library lemma then gives equal velocities.

Convexity is needed for `g₁` (not for `g₂`): the `G₀`-velocity is excluded from tangency by the
convexity of `G₀` at `p`, which equals that of `g₁` there.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugedLensAdmissible3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

@[expose] public section

/-- **Named input (geodesic transport).** Every unit `(g₂, Dg₂)`-geodesic `η` of the closed ball
`‖z‖ ≤ R` is the `ψ`-image of a unit `(G, DG)`-geodesic `θ` of the closed ball, with
`Dψ (θ t) (θ' t) = η' t`. For `G = ψ^* g₂` on the ball this is the invariance of geodesics
under the change of coordinates `ψ` (`θ = ψ⁻¹ ∘ η`). OWNER: rung A1a-3 together with the
invariance lemma L1 (thread "Prove travel data survives coordinate changes", stated there for
layer maps; here for a `SphereGauge`). -/
def GaugeTransportsGeodesics (ψ : 𝔼 → 𝔼) (g₂ G : Form3D) (Dg₂ DG : DForm3D) (R : ℝ) : Prop :=
  ∀ (η η' η'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T →
    ∃ θ θ' θ'' : ℝ → 𝔼, IsUnitShellGeodesic3D G DG θ θ' θ'' 0 R T ∧
      ∀ t ∈ Icc (-T) T, ψ (θ t) = η t ∧ fderiv ℝ ψ (θ t) (θ' t) = η' t

/-- The derivative field of a form: `DG x a b` is the derivative at `x` of `y ↦ G y a b`. -/
def derivField (G : Form3D) : DForm3D := fun x a b => fderiv ℝ (fun y => G y a b) x

end

public section

/-! ### A map fixing the sphere has derivative `id` on its tangent space -/

theorem fderiv_eq_self_of_fix_sphere {ψ : 𝔼 → 𝔼} {R : ℝ} (hR : 0 < R)
    (hfix : ∀ z : 𝔼, ‖z‖ = R → ψ z = z) {p : 𝔼} (hp : ‖p‖ = R)
    (hψ : DifferentiableAt ℝ ψ p) {w : 𝔼} (hw : inner ℝ w p = 0) :
    fderiv ℝ ψ p w = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set k : ℝ := R / ‖w‖ with hk
  have hk0 : k ≠ 0 := div_ne_zero hR.ne' hwn.ne'
  set u : 𝔼 := k • w with hu
  have hun : ‖u‖ = R := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hwn), div_mul_cancel₀ _
      hwn.ne']
  have hpu : inner ℝ p u = 0 := by
    rw [hu, inner_smul_right, real_inner_comm, hw, mul_zero]
  let c : ℝ → 𝔼 := fun t => Real.cos t • p + Real.sin t • u
  have hc0 : c 0 = p := by simp [c]
  have hcs : ∀ t, ‖c t‖ = R := by
    intro t
    have h2 : ‖c t‖ ^ 2 = R ^ 2 := by
      simp only [c]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hpu, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, hp, hun]
      simp only [conj_trivial, mul_zero, mul_pow, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (c t), sq_nonneg (‖c t‖ - R), sq_nonneg (‖c t‖ + R)]
  have hcd : HasDerivAt c u 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const p
    have h2 := (Real.hasDerivAt_sin 0).smul_const u
    have h3 := h1.add h2
    simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at h3
    exact h3
  have hcomp : HasDerivAt (ψ ∘ c) (fderiv ℝ ψ p u) 0 := by
    have := (hc0 ▸ hψ.hasFDerivAt).comp_hasDerivAt (x := 0) hcd
    simpa [hc0] using this
  have heq : ψ ∘ c = c := funext fun t => hfix _ (hcs t)
  rw [heq] at hcomp
  have hpu' : fderiv ℝ ψ p u = u := hcomp.unique hcd
  rw [hu, map_smul] at hpu'
  exact smul_right_injective 𝔼 hk0 hpu'

/-! ### Derivatives of maps that agree outside the open ball -/

theorem fderiv_eq_of_eqOn_exterior {f h : 𝔼 → ℝ} {f' h' : 𝔼 →L[ℝ] ℝ} {R : ℝ} (hR : 0 < R)
    {p : 𝔼} (hp : ‖p‖ = R) (hf : HasFDerivAt f f' p) (hh : HasFDerivAt h h' p)
    (heq : ∀ z : 𝔼, R ≤ ‖z‖ → f z = h z) : f' = h' := by
  -- along `t ↦ p + t • v`, `t ≥ 0`, with `⟪p, v⟫ ≥ 0` the line stays outside the open ball
  have hhalf : ∀ v : 𝔼, 0 ≤ inner ℝ p v → f' v = h' v := by
    intro v hv
    have hline : ∀ t ∈ Ici (0 : ℝ), f (p + t • v) = h (p + t • v) := by
      intro t ht
      refine heq _ ?_
      have hsq : R ^ 2 ≤ ‖p + t • v‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hp]
        have ht' : (0 : ℝ) ≤ t := ht
        nlinarith [mul_nonneg ht' hv, sq_nonneg (|t| * ‖v‖)]
      nlinarith [norm_nonneg (p + t • v)]
    have hL : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hfL := (by simpa using hf : HasFDerivAt f f' (p + (0 : ℝ) • v)).comp_hasDerivAt
      (x := (0 : ℝ)) hL
    have hhL := (by simpa using hh : HasFDerivAt h h' (p + (0 : ℝ) • v)).comp_hasDerivAt
      (x := (0 : ℝ)) hL
    have hfW := hfL.hasDerivWithinAt (s := Ici 0)
    have hhW : HasDerivWithinAt (f ∘ fun t : ℝ => p + t • v) (h' v) (Ici 0) 0 :=
      (hhL.hasDerivWithinAt (s := Ici 0)).congr (fun t ht => hline t ht) (hline 0 self_mem_Ici)
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hfW hhW
  ext v
  -- write `v` as a difference of two vectors of the closed half space `⟪p, ·⟫ ≥ 0`
  set K : ℝ := |inner ℝ p v| / R ^ 2 with hK
  have hpp : inner ℝ p p = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hp]
  have h1 : 0 ≤ inner ℝ p (v + K • p) := by
    rw [inner_add_right, inner_smul_right, hpp, hK, div_mul_cancel₀ _ (by positivity)]
    linarith [neg_abs_le (inner ℝ p v)]
  have h2 : 0 ≤ inner ℝ p (K • p) := by
    rw [inner_smul_right, hpp]; positivity
  have := congrArg₂ (· - ·) (hhalf _ h1) (hhalf _ h2)
  simpa using this

/-! ### Strictly convex boundary: closed-ball geodesics leave `S_R` transversally -/

/-- Positive right derivative at the left end: `φ` exceeds `φ a` just to the right of `a`. -/
theorem exists_gt_of_hasDerivWithinAt_left {φ : ℝ → ℝ} {a b D : ℝ} (hab : a < b) (hD : 0 < D)
    (hφ : HasDerivWithinAt φ D (Icc a b) a) :
    ∃ t ∈ Ioc a b, ∀ ξ ∈ Ioc a t, φ a < φ ξ := by
  have hsl := (hasDerivWithinAt_iff_tendsto_slope.1 hφ).eventually (lt_mem_nhds hD)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsl
  refine ⟨a + min (ε / 2) (b - a), ⟨by have := lt_min (half_pos hε) (sub_pos.2 hab); linarith,
    by linarith [min_le_right (ε / 2) (b - a)]⟩, fun ξ hξ => ?_⟩
  have hξa : a < ξ := hξ.1
  have hξt : ξ ≤ a + min (ε / 2) (b - a) := hξ.2
  have hpos : 0 < slope φ a ξ := by
    refine hball ⟨Metric.mem_ball.2 ?_, ⟨hξa.le, by linarith [min_le_right (ε / 2) (b - a)]⟩,
      hξa.ne'⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hξa)]
    linarith [min_le_left (ε / 2) (b - a)]
  rw [slope_def_field] at hpos
  have := (div_pos_iff_of_pos_right (sub_pos.2 hξa)).1 hpos
  linarith

/-- Positive left derivative at the right end: `φ` is below `φ b` just to the left of `b`. -/
theorem exists_lt_of_hasDerivWithinAt_right {φ : ℝ → ℝ} {a b D : ℝ} (hab : a < b) (hD : 0 < D)
    (hφ : HasDerivWithinAt φ D (Icc a b) b) :
    ∃ t ∈ Ico a b, ∀ ξ ∈ Ico t b, φ ξ < φ b := by
  have hsl := (hasDerivWithinAt_iff_tendsto_slope.1 hφ).eventually (lt_mem_nhds hD)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hsl
  refine ⟨b - min (ε / 2) (b - a), ⟨by linarith [min_le_right (ε / 2) (b - a)],
    by have := lt_min (half_pos hε) (sub_pos.2 hab); linarith⟩, fun ξ hξ => ?_⟩
  have hξb : ξ < b := hξ.2
  have hξt : b - min (ε / 2) (b - a) ≤ ξ := hξ.1
  have hpos : 0 < slope φ b ξ := by
    refine hball ⟨Metric.mem_ball.2 ?_, ⟨by linarith [min_le_right (ε / 2) (b - a)], hξb.le⟩,
      hξb.ne⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hξb)]
    linarith [min_le_left (ε / 2) (b - a)]
  rw [slope_def_field] at hpos
  rcases div_pos_iff.1 hpos with h | h
  · linarith [h.2]
  · linarith [h.1]

/-- Strict convexity of `S_R` at one point `p` for `(g, Dg)`. -/
def ConvexAt (g : Form3D) (Dg : DForm3D) (p : 𝔼) : Prop :=
  ∀ v a : 𝔼, inner ℝ p v = 0 → g p v v = 1 →
    (∀ w, g p a w + koszulForm Dg p v w = 0) → 0 < ‖v‖ ^ 2 + inner ℝ p a

section Transversal

variable {g : Form3D} {Dg : DForm3D} {θ θ' θ'' : ℝ → 𝔼} {r₀ R T : ℝ}

private theorem sq_norm_le (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T) :
    ∀ t ∈ Icc (-T) T, ‖θ t‖ ^ 2 ≤ R ^ 2 := fun t ht => by
  have h := (hθ.in_shell t ht).2
  have h0 := norm_nonneg (θ t)
  nlinarith

private theorem hasDeriv_sq (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T) {t : ℝ}
    (ht : t ∈ Icc (-T) T) :
    HasDerivWithinAt (fun s => ‖θ s‖ ^ 2) (2 * inner ℝ (θ t) (θ' t)) (Icc (-T) T) t :=
  (hθ.hasDeriv_γ t ht).norm_sq

private theorem hasDeriv_sq' (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T) {t : ℝ}
    (ht : t ∈ Icc (-T) T) :
    HasDerivWithinAt (fun s => 2 * inner ℝ (θ s) (θ' s))
      (2 * (inner ℝ (θ t) (θ'' t) + inner ℝ (θ' t) (θ' t))) (Icc (-T) T) t :=
  (HasDerivWithinAt.inner ℝ (hθ.hasDeriv_γ t ht) (hθ.hasDeriv_γ' t ht)).const_mul 2

/-- The second-derivative quantity at an end with tangent velocity is positive. -/
private theorem second_pos (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T) {t : ℝ}
    (ht : t ∈ Icc (-T) T) (hconv : ConvexAt g Dg (θ t)) (h0 : inner ℝ (θ' t) (θ t) = 0) :
    0 < 2 * (inner ℝ (θ t) (θ'' t) + inner ℝ (θ' t) (θ' t)) := by
  have := hconv (θ' t) (θ'' t) (by rw [real_inner_comm]; exact h0) (hθ.unit t ht)
    (hθ.ode t ht)
  rw [real_inner_self_eq_norm_sq]
  linarith

/-- Mean value step: if `2⟪θ, θ'⟫ > 0` on `(a, b)` then `‖θ‖²` increases strictly on `[a, b]`. -/
private theorem sq_increase (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T) {a b : ℝ}
    (hab : a < b) (ha : -T ≤ a) (hb : b ≤ T)
    (hpos : ∀ ξ ∈ Ioo a b, 0 < 2 * inner ℝ (θ ξ) (θ' ξ)) : ‖θ a‖ ^ 2 < ‖θ b‖ ^ 2 := by
  have hsub : Icc a b ⊆ Icc (-T) T := Icc_subset_Icc ha hb
  have hcont : ContinuousOn (fun s => ‖θ s‖ ^ 2) (Icc a b) := fun s hs =>
    ((hasDeriv_sq hθ (hsub hs)).continuousWithinAt).mono hsub
  have hder : ∀ ξ ∈ Ioo a b, HasDerivAt (fun s => ‖θ s‖ ^ 2) (2 * inner ℝ (θ ξ) (θ' ξ)) ξ :=
    fun ξ hξ => (hasDeriv_sq hθ (hsub (Ioo_subset_Icc_self hξ))).hasDerivAt
      (Icc_mem_nhds (by linarith [hξ.1]) (by linarith [hξ.2]))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hder
  have h := hpos ξ hξ
  rw [hslope] at h
  have := (div_pos_iff_of_pos_right (sub_pos.2 hab)).1 h
  linarith

/-- **Strictly inward at the start.** A unit geodesic of the closed ball starting on `S_R`, where
`S_R` is strictly convex, has `⟪θ'(-T), θ(-T)⟫ < 0`. -/
theorem inner_velocity_lt_zero_start (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T)
    (hp : ‖θ (-T)‖ = R) (hconv : ConvexAt g Dg (θ (-T))) :
    inner ℝ (θ' (-T)) (θ (-T)) < 0 := by
  have hT := hθ.hτ
  have hmem : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hle := sq_norm_le hθ
  -- first order: `-T` is a max of `‖θ‖²` on `[-T, T]`
  have hnonpos : inner ℝ (θ' (-T)) (θ (-T)) ≤ 0 := by
    have hmax : IsLocalMaxOn (fun s => ‖θ s‖ ^ 2) (Icc (-T) T) (-T) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
        simpa [hp] using hle t ht
    have hcone : (T - -T) ∈ posTangentConeAt (Icc (-T) T) (-T) :=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset hmem
        ⟨by linarith, le_rfl⟩)
    have := hmax.hasFDerivWithinAt_nonpos (hasDeriv_sq hθ hmem).hasFDerivWithinAt hcone
    simp at this
    rw [real_inner_comm]
    nlinarith
  rcases hnonpos.lt_or_eq with hlt | h0
  · exact hlt
  exfalso
  -- second order: `2⟪θ, θ'⟫` vanishes at `-T` and has positive right derivative
  have hD := second_pos hθ hmem hconv h0
  obtain ⟨t, ht, hgt⟩ := exists_gt_of_hasDerivWithinAt_left (by linarith) hD
    (hasDeriv_sq' hθ hmem)
  have hval : 2 * inner ℝ (θ (-T)) (θ' (-T)) = 0 := by rw [real_inner_comm, h0, mul_zero]
  have hinc := sq_increase hθ ht.1 le_rfl ht.2 fun ξ hξ => by
    have := hgt ξ ⟨hξ.1, hξ.2.le⟩
    beta_reduce at this
    linarith
  have := hle t ⟨by linarith [ht.1], ht.2⟩
  rw [hp] at hinc
  linarith

/-- **Strictly outward at the end.** -/
theorem inner_velocity_pos_end (hθ : IsUnitShellGeodesic3D g Dg θ θ' θ'' r₀ R T)
    (hp : ‖θ T‖ = R) (hconv : ConvexAt g Dg (θ T)) :
    0 < inner ℝ (θ' T) (θ T) := by
  have hT := hθ.hτ
  have hmem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hle := sq_norm_le hθ
  have hnonneg : 0 ≤ inner ℝ (θ' T) (θ T) := by
    have hmax : IsLocalMaxOn (fun s => ‖θ s‖ ^ 2) (Icc (-T) T) T :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
        simpa [hp] using hle t ht
    have hcone : (-T - T) ∈ posTangentConeAt (Icc (-T) T) T :=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset hmem
        ⟨le_rfl, by linarith⟩)
    have := hmax.hasFDerivWithinAt_nonpos (hasDeriv_sq hθ hmem).hasFDerivWithinAt hcone
    simp at this
    rw [real_inner_comm]
    nlinarith
  rcases hnonneg.lt_or_eq with hlt | h0
  · exact hlt
  exfalso
  have hD := second_pos hθ hmem hconv h0.symm
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_hasDerivWithinAt_right (by linarith) hD
    (hasDeriv_sq' hθ hmem)
  have hval : 2 * inner ℝ (θ T) (θ' T) = 0 := by rw [real_inner_comm, ← h0, mul_zero]
  -- `‖θ‖²` decreases on `[t, T]`, so `‖θ t‖² > R²`
  have hdec : ‖θ T‖ ^ 2 < ‖θ t‖ ^ 2 := by
    have hsub : Icc t T ⊆ Icc (-T) T := Icc_subset_Icc ht.1 le_rfl
    have hcont : ContinuousOn (fun s => ‖θ s‖ ^ 2) (Icc t T) := fun s hs =>
      ((hasDeriv_sq hθ (hsub hs)).continuousWithinAt).mono hsub
    have hder : ∀ ξ ∈ Ioo t T, HasDerivAt (fun s => ‖θ s‖ ^ 2)
        (2 * inner ℝ (θ ξ) (θ' ξ)) ξ :=
      fun ξ hξ => (hasDeriv_sq hθ (hsub (Ioo_subset_Icc_self hξ))).hasDerivAt
        (Icc_mem_nhds (by linarith [hξ.1, ht.1]) (by linarith [hξ.2]))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ ht.2 hcont hder
    have h := hlt ξ ⟨hξ.1.le, hξ.2⟩
    beta_reduce at h hslope
    rw [hval, hslope, div_lt_iff₀ (sub_pos.2 ht.2), zero_mul] at h
    linarith
  have := hle t ⟨ht.1, ht.2.le⟩
  rw [hp] at hdec
  linarith

end Transversal

/-! ### The glued metric -/

section Glued

variable {g₁ g₂ G₀ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R c₀ : ℝ}

theorem isDerivField_derivField (hG : ContDiff ℝ ∞ G₀) : IsDerivField G₀ (derivField G₀) := by
  intro x a b
  have hd : DifferentiableAt ℝ G₀ x := (hG.differentiable (by simp)).differentiableAt
  exact ((hd.clm_apply (differentiableAt_const a)).clm_apply
    (differentiableAt_const b)).hasFDerivAt

theorem isSymmForm_glued {ψ : 𝔼 → 𝔼} (hg₁s : IsSymmForm g₁) (hg₂s : IsSymmForm g₂)
    (hG_in : ∀ z : 𝔼, ‖z‖ ≤ R → G₀ z = pull ψ g₂ z)
    (hG_out : ∀ z : 𝔼, R ≤ ‖z‖ → G₀ z = g₁ z) : IsSymmForm G₀ := by
  intro x a b
  rcases le_total ‖x‖ R with h | h
  · rw [hG_in x h, pull_apply, pull_apply, hg₂s]
  · rw [hG_out x h, hg₁s]

/-- At a point of `S_R` the glued metric and its derivative field are those of `g₁`, so `G₀`
inherits the strict convexity of `S_R` for `g₁`. -/
theorem convexAt_glued (hR : 0 < R) (hG : ContDiff ℝ ∞ G₀)
    (hG_out : ∀ z : 𝔼, R ≤ ‖z‖ → G₀ z = g₁ z) (hg₁d : IsDerivField g₁ Dg₁)
    (hconv : BoundaryStrictlyConvex g₁ Dg₁ R) {p : 𝔼} (hp : ‖p‖ = R) :
    ConvexAt G₀ (derivField G₀) p := by
  have hDp : derivField G₀ p = Dg₁ p := by
    funext a b
    exact fderiv_eq_of_eqOn_exterior hR hp (isDerivField_derivField hG p a b) (hg₁d p a b)
      fun z hz => by rw [hG_out z hz]
  have hGp : G₀ p = g₁ p := hG_out p hp.ge
  intro v a hv hunit hode
  have hk : ∀ w, koszulForm (derivField G₀) p v w = koszulForm Dg₁ p v w := fun w => by
    simp only [koszulForm, hDp]
  refine hconv p v a hp hv (by rwa [hGp] at hunit) fun w => ?_
  have := hode w
  rw [hGp, hk] at this
  exact this

/-- **A1c-2.** The glued metric `G₀` (`= ψ₀^* g₂` on the closed ball, `= g₁` outside) is
symmetric, has a true derivative field, and carries the full ball lens data of `g₁`, given the
covector lens relation of `g₁, g₂` and the transport of geodesics by `ψ₀`. -/
theorem glued_symm_deriv_sameBallLensData (hR : 0 < R) (ψ₀ : SphereGauge 𝔼 ∞ R)
    (hG_in : ∀ z : 𝔼, ‖z‖ ≤ R → G₀ z = pull ψ₀.toFun g₂ z)
    (hG_out : ∀ z : 𝔼, R ≤ ‖z‖ → G₀ z = g₁ z) (hG : ContDiff ℝ ∞ G₀)
    (hg₁s : IsSymmForm g₁) (hg₂s : IsSymmForm g₂) (hg₁c : CoerciveOnBall g₁ c₀ R)
    (hg₁d : IsDerivField g₁ Dg₁) (hconv₁ : BoundaryStrictlyConvex g₁ Dg₁ R)
    (hlens : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R)
    (htr : GaugeTransportsGeodesics ψ₀.toFun g₂ G₀ Dg₂ (derivField G₀) R) :
    IsSymmForm G₀ ∧ ∃ DG₀ : DForm3D, IsDerivField G₀ DG₀ ∧
      SameBallLensData g₁ G₀ Dg₁ DG₀ r₀ R := by
  refine ⟨isSymmForm_glued hg₁s hg₂s hG_in hG_out, derivField G₀, isDerivField_derivField hG,
    ?_⟩
  intro γ γ' γ'' T hγ hs hf
  obtain ⟨η, η', η'', hη, hs₂, hf₂, hcs, hcf⟩ := hlens γ γ' γ'' T hγ hs hf
  obtain ⟨θ, θ', θ'', hθ, hψθ⟩ := htr η η' η'' T hη
  have hT := hγ.hτ
  have hmS : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hmE : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  -- the `G₀`-geodesic has the same end points
  have hend : ∀ t ∈ Icc (-T) T, ‖η t‖ = R → θ t = η t := by
    intro t ht hηt
    have hθb : θ t ∈ Metric.closedBall (0 : 𝔼) R := shell_subset_ball (hθ.in_shell t ht)
    have hηb : η t ∈ Metric.closedBall (0 : 𝔼) R := by
      simp [Metric.mem_closedBall, hηt]
    refine ψ₀.injOn (ψ₀.closedBall_subset hθb) (ψ₀.closedBall_subset hηb) ?_
    rw [(hψθ t ht).1, ψ₀.fix_sphere _ hηt]
  have hθS : θ (-T) = γ (-T) := by rw [hend _ hmS (hs₂ ▸ hs), hs₂]
  have hθE : θ T = γ T := by rw [hend _ hmE (hf₂ ▸ hf), hf₂]
  have hdiff : ∀ p : 𝔼, ‖p‖ = R → DifferentiableAt ℝ ψ₀.toFun p := fun p hp =>
    (ψ₀.contDiffOn.differentiableOn (by simp) p (ψ₀.closedBall_subset (by
      simp [Metric.mem_closedBall, hp]))).differentiableAt
      (ψ₀.isOpen_source.mem_nhds (ψ₀.closedBall_subset (by simp [Metric.mem_closedBall, hp])))
  -- the covector of the `G₀`-velocity at an end point, against tangent vectors
  have hcov : ∀ t ∈ Icc (-T) T, ‖γ t‖ = R → θ t = γ t → η t = γ t → ∀ u : 𝔼,
      inner ℝ u (γ t) = 0 → g₁ (γ t) (θ' t) u = g₂ (η t) (η' t) u := by
    intro t ht hR' hθt hηt u hu
    rw [← hG_out _ hR'.ge, hG_in _ hR'.le, pull_apply, ψ₀.fix_sphere _ hR',
      fderiv_eq_self_of_fix_sphere hR ψ₀.fix_sphere hR' (hdiff _ hR') hu, ← hθt,
      (hψθ t ht).2, hθt, ← hηt]
  have hc₀ := hg₁c.1
  have hlo : ∀ p : 𝔼, ‖p‖ = R → ∀ v : 𝔼, c₀ * ‖v‖ ^ 2 ≤ g₁ p v v := fun p hp =>
    hg₁c.2 p hp.le
  have hunitθ : ∀ t ∈ Icc (-T) T, ‖γ t‖ = R → θ t = γ t → g₁ (γ t) (θ' t) (θ' t) = 1 := by
    intro t ht hR' hθt
    have h := hθ.unit t ht
    rwa [hθt, hG_out _ hR'.ge] at h
  have hconvγ : ∀ t, ‖γ t‖ = R → ConvexAt g₁ Dg₁ (γ t) := fun t hR' v a hv hu ho =>
    hconv₁ (γ t) v a hR' hv hu ho
  have hconvθ : ∀ t, ‖γ t‖ = R → θ t = γ t → ConvexAt G₀ (derivField G₀) (θ t) :=
    fun t hR' hθt => hθt ▸ convexAt_glued hR hG hG_out hg₁d hconv₁ hR'
  -- start point
  have hvS : γ' (-T) = θ' (-T) := by
    have hin₁ := inner_velocity_lt_zero_start hγ hs (hconvγ _ hs)
    have hin₂ := inner_velocity_lt_zero_start hθ (hθS ▸ hs) (hconvθ _ hs hθS)
    rw [hθS] at hin₂
    refine general_metric_boundary_normal_equal_initial_velocity_3D hc₀ (hg₁s (γ (-T)))
      (hlo _ hs) hin₁ hin₂ ?_ fun u hu => ?_
    · rw [hγ.unit _ hmS, hunitθ _ hmS hs hθS]
    · exact (hcs u hu).trans (hcov _ hmS hs hθS hs₂.symm u hu).symm
  -- end point: apply the same lemma to the reversed velocities
  have hvE : γ' T = θ' T := by
    have hout₁ := inner_velocity_pos_end hγ hf (hconvγ _ hf)
    have hout₂ := inner_velocity_pos_end hθ (hθE ▸ hf) (hconvθ _ hf hθE)
    rw [hθE] at hout₂
    have key : -γ' T = -θ' T := by
      refine general_metric_boundary_normal_equal_initial_velocity_3D hc₀ (hg₁s (γ T))
        (hlo _ hf) (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith) ?_
        fun u hu => ?_
      · simp only [map_neg, neg_apply, neg_neg]
        rw [hγ.unit _ hmE, hunitθ _ hmE hf hθE]
      · simp only [map_neg, neg_apply, neg_inj]
        exact (hcf u hu).trans (hcov _ hmE hf hθE hf₂.symm u hu).symm
    exact neg_inj.1 key
  exact ⟨θ, θ', θ'', hθ, hθS.symm, hvS, hθE.symm, hvE⟩

/-- Non-vacuity of the transport input: the identity gauge transports every geodesic. -/
theorem gaugeTransportsGeodesics_id {g : Form3D} {Dg : DForm3D} {R : ℝ} :
    GaugeTransportsGeodesics id g g Dg Dg R := fun η η' η'' _ hη =>
  ⟨η, η', η'', hη, fun _ _ => ⟨rfl, by simp⟩⟩

end Glued

end

end MathlibExt.Analysis.Scattering.GaugedLensAdmissible3D
