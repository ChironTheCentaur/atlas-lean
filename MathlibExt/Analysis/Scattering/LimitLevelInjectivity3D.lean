/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ShortBoundaryChords3D

/-!
# The rigidity loop at the limit level (`BR-NL`, rungs `L-B3a`, `L-B3b`)

Variant B of nonlinear boundary rigidity peels layer by layer: on every level `τ > τ*` there is a
map `Ψ` with `Ψ^* g₂ = g₁` on the open shell `τ* < ‖z‖ < ρ`, with first and second derivatives
bounded uniformly (rung `L-B1`). This file closes the loop at the limit level `S_{τ*}`:

* `L-B3a` (extension). A map whose derivative is bounded on the open shell is Lipschitz across it
  (`norm_sub_le_shell`), although the shell is not convex, so it has limits at the inner sphere
  (`exists_tendsto_openShell`) and extends continuously to the band `τ ≤ ‖z‖ < ρ`
  (`shellExt`, `continuousOn_shellExt`). With a second-derivative bound the extension is
  differentiable on the band, one-sided at the inner sphere, with derivative the extension of
  the derivative (`taylor_shell`, `hasFDerivWithinAt_shellExt`); for `Ψ`: `hasFDerivWithinAt_ext`,
  so `Ψ̄` is `C¹` on the band. The isometry survives at the limit level (`iso_shellExt`) and
  `D̄ = shellExt DΨ` is injective there (`injective_shellExt`).
* `L-B3b` (injectivity, `injOn_shellExt`). If `S_τ` is strictly convex for `g₁`
  (`BoundaryStrictlyConvex g₁ Dg₁ τ`) and `Ψ` is injective on the open shell, then `Ψ̄` is
  injective on the band, the inner sphere included.

## Route for `L-B3b`

If `Ψ̄ p = Ψ̄ q` with `p ∈ S_τ`, pick `g₁`-geodesics from `p` and from `q` whose images under
`D̄` start with the same velocity: when both points are on `S_τ`, the two planes `D̄ p (p⊥)` and
`D̄ q (q⊥)` of `ℝ³` share a line (`exists_common_image`); when `q` is inside, `D̄ q = DΨ q` is
onto. Tangent geodesics leave the strictly convex sphere at once (`exists_leaves`), so both
geodesics lie in the open shell for small `t > 0`, where their `Ψ`-images are `g₂`-geodesics
(`hasDerivAt_imgCurve`); the images extend to `t = 0` with equal initial data, so they agree
(ODE uniqueness), so the geodesics agree for small `t > 0` (injectivity on the open shell), so
`p = q` (`eq_of_shared_image`).

## Hypotheses

`ShellJets` bundles `L-B1`'s bounds `‖DΨ‖ ≤ A`, `‖D²Ψ‖ ≤ B` on the open shell; `ShellIsometry`
bundles the isometry and `L-B1`'s acceleration identity in a convention-free form. Both metrics
are `C²` and coercive at every point (`PointwiseCoercive`), as in
`ConformalChordFlowOfMetric3D`'s geodesic flow.

## Not claimed

Not that `Ψ̄` is smooth across the inner sphere (rung `L-B3c`, exp intertwining), nor the
`closed_limit` field of the skeleton itself (that also needs `L-B1`'s bounds from the level maps
and the embedding packaging), and nothing about the metrics being coercive only on a ball.
Standard analysis; no novelty.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff NNReal

@[expose] public section

noncomputable section

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D

open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (geoField)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


/-- The open shell `τ < ‖z‖ < ρ`. -/
def openShell (τ ρ : ℝ) : Set V := {z | τ < ‖z‖ ∧ ‖z‖ < ρ}

lemma norm_sq_comb {a' b' : ℝ} (hab : a' + b' = 1) (a b : V) :
    ‖a' • a + b' • b‖ ^ 2 = a' * ‖a‖ ^ 2 + b' * ‖b‖ ^ 2 - a' * b' * ‖a - b‖ ^ 2 := by
  obtain rfl : b' = 1 - a' := by linarith
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

lemma norm_sub_le_of_mem_segment {a b z : V} (hz : z ∈ segment ℝ a b) (c : V) :
    ‖z - c‖ ≤ max ‖a - c‖ ‖b - c‖ := by
  obtain ⟨a', b', ha, hb, hab, rfl⟩ := hz
  obtain rfl : b' = 1 - a' := by linarith
  have : a' • a + (1 - a') • b - c = a' • (a - c) + (1 - a') • (b - c) := by module
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb]
  nlinarith [le_max_left ‖a - c‖ ‖b - c‖, le_max_right ‖a - c‖ ‖b - c‖]

lemma sq_le_norm_sq_of_mem_segment {a b z : V} {r : ℝ} (hz : z ∈ segment ℝ a b)
    (hr : 0 ≤ r) (ha : r ≤ ‖a‖) (hb : r ≤ ‖b‖) : r ^ 2 - ‖a - b‖ ^ 2 / 4 ≤ ‖z‖ ^ 2 := by
  obtain ⟨a', b', ha', hb', hab, rfl⟩ := hz
  rw [norm_sq_comb hab]
  have h1 : r ^ 2 ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ hr ha 2
  have h2 : r ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ hr hb 2
  have h3 : a' * b' ≤ 1 / 4 := by nlinarith [sq_nonneg (a' - b')]
  have h4 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 ha', mul_le_mul_of_nonneg_left h2 hb',
    mul_le_mul_of_nonneg_right h3 h4]

/-- Mean value inequality along a segment inside the region where the bound holds. -/
lemma norm_sub_le_of_segment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : V → G} {F' : V → V →L[ℝ] G} {W : Set V} {A : ℝ}
    (hF : ∀ z ∈ W, HasFDerivAt F (F' z) z) (hA : ∀ z ∈ W, ‖F' z‖ ≤ A) {a b : V}
    (hseg : segment ℝ a b ⊆ W) : ‖F b - F a‖ ≤ A * ‖b - a‖ :=
  (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hF z (hseg hz)).hasFDerivWithinAt) (fun z hz => hA z (hseg hz))
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

/-- The radial segment from `x` to `x + (h / ‖x‖) • x`. -/
lemma radial_segment {x z : V} {h : ℝ} (hx : 0 < ‖x‖) (hh : 0 ≤ h)
    (hz : z ∈ segment ℝ x (x + (h / ‖x‖) • x)) :
    ‖x‖ ≤ ‖z‖ ∧ ‖z‖ ≤ ‖x‖ + h ∧ ‖z - x‖ ≤ h := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  dsimp only
  have e : x + θ • (x + (h / ‖x‖) • x - x) = (1 + θ * (h / ‖x‖)) • x := by module
  have e2 : x + θ • (x + (h / ‖x‖) • x - x) - x = (θ * (h / ‖x‖)) • x := by module
  have hq : 0 ≤ θ * (h / ‖x‖) := mul_nonneg h0 (div_nonneg hh hx.le)
  have hn : (1 + θ * (h / ‖x‖)) * ‖x‖ = ‖x‖ + θ * h := by field_simp
  have hn2 : θ * (h / ‖x‖) * ‖x‖ = θ * h := by field_simp
  rw [e2, e, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg hq, hn, hn2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Lipschitz bound across the shell.** A map whose derivative is bounded by `A` on the open
shell is `5A`-Lipschitz between nearby points of the shell, though the shell is not convex:
push both points out radially by `h = ‖x - y‖`, then the chord between them clears the inner
sphere (`‖z‖² ≥ (τ + h)² - (3h)² / 4 > τ²` for `h ≤ τ`). -/
theorem norm_sub_le_shell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : V → G} {F' : V → V →L[ℝ] G} {τ ρ A : ℝ} (hτ : 0 < τ)
    (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z) {x y : V}
    (hx : x ∈ openShell τ ρ) (hy : y ∈ openShell τ ρ) (hxy : ‖x - y‖ ≤ τ)
    (hxρ : ‖x‖ + ‖x - y‖ < ρ) (hyρ : ‖y‖ + ‖x - y‖ < ρ)
    (hA : ∀ z ∈ openShell τ ρ, ‖z - x‖ ≤ 2 * ‖x - y‖ → ‖F' z‖ ≤ A) :
    ‖F x - F y‖ ≤ 5 * A * ‖x - y‖ := by
  set h := ‖x - y‖ with hh
  have h0 : 0 ≤ h := norm_nonneg _
  have hxn : 0 < ‖x‖ := hτ.trans hx.1
  have hyn : 0 < ‖y‖ := hτ.trans hy.1
  set x' := x + (h / ‖x‖) • x
  set y' := y + (h / ‖y‖) • y
  have hxx' : ‖x' - x‖ = h := by
    have : x' - x = (h / ‖x‖) • x := by simp [x']
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hxn.le)]
    field_simp
  have hyy' : ‖y' - y‖ = h := by
    have : y' - y = (h / ‖y‖) • y := by simp [y']
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hyn.le)]
    field_simp
  have hnx' : ‖x'‖ = ‖x‖ + h := by
    have := radial_segment hxn h0 (right_mem_segment ℝ x x')
    have h2 : ‖x'‖ ≥ ‖x‖ + h := by
      have : x' = (1 + h / ‖x‖) • x := by simp only [x']; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp; linarith
    linarith [this.2.1]
  have hny' : ‖y'‖ = ‖y‖ + h := by
    have := radial_segment hyn h0 (right_mem_segment ℝ y y')
    have h2 : ‖y'‖ ≥ ‖y‖ + h := by
      have : y' = (1 + h / ‖y‖) • y := by simp only [y']; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp; linarith
    linarith [this.2.1]
  have hyx : ‖y - x‖ = h := by rw [norm_sub_rev]
  have hy'x : ‖y' - x‖ ≤ 2 * h := by
    calc ‖y' - x‖ = ‖(y' - y) + (y - x)‖ := by congr 1; abel
      _ ≤ ‖y' - y‖ + ‖y - x‖ := norm_add_le _ _
      _ = 2 * h := by rw [hyy', hyx]; ring
  have hx'y' : ‖x' - y'‖ ≤ 3 * h := by
    calc ‖x' - y'‖ = ‖(x' - x) + (x - y) + (y - y')‖ := by congr 1; abel
      _ ≤ ‖x' - x‖ + ‖x - y‖ + ‖y - y'‖ := norm_add₃_le
      _ = 3 * h := by rw [hxx', norm_sub_rev y y', hyy']; ring
  -- the three segments lie where the bound holds
  have s1 : segment ℝ x x' ⊆ {z | z ∈ openShell τ ρ ∧ ‖z - x‖ ≤ 2 * h} := by
    intro z hz
    obtain ⟨a1, a2, a3⟩ := radial_segment hxn h0 hz
    exact ⟨⟨by linarith [hx.1], by linarith⟩, by linarith⟩
  have s3 : segment ℝ y' y ⊆ {z | z ∈ openShell τ ρ ∧ ‖z - x‖ ≤ 2 * h} := by
    intro z hz
    rw [segment_symm] at hz
    obtain ⟨a1, a2, a3⟩ := radial_segment hyn h0 hz
    refine ⟨⟨by linarith [hy.1], by linarith⟩, ?_⟩
    have := norm_sub_le_of_mem_segment (segment_symm ℝ y y' ▸ hz) x
    rw [hyx] at this
    exact this.trans (max_le hy'x (by linarith))
  have s2 : segment ℝ x' y' ⊆ {z | z ∈ openShell τ ρ ∧ ‖z - x‖ ≤ 2 * h} := by
    intro z hz
    have hlow := sq_le_norm_sq_of_mem_segment hz (by linarith : 0 ≤ τ + h)
      (by rw [hnx']; linarith [hx.1]) (by rw [hny']; linarith [hy.1])
    have hup := norm_sub_le_of_mem_segment hz 0
    simp only [sub_zero] at hup
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le h0 with h00 | hpos
      · -- `h = 0`: `x = y = x' = y'`
        have : x' = x := by
          have : ‖x' - x‖ = 0 := by rw [hxx', ← h00]
          exact sub_eq_zero.1 (norm_eq_zero.1 this)
        have hy'0 : y' = y := by
          have : ‖y' - y‖ = 0 := by rw [hyy', ← h00]
          exact sub_eq_zero.1 (norm_eq_zero.1 this)
        have hxy0 : x = y := sub_eq_zero.1 (norm_eq_zero.1 h00.symm)
        rw [this, hy'0, ← hxy0, segment_same] at hz
        rw [hz]; exact hx.1
      · have h9 : ‖x' - y'‖ ^ 2 ≤ 9 * h ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hx'y' 2; nlinarith
        have : τ ^ 2 < ‖z‖ ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
    · exact hup.trans_lt (max_lt (by rw [hnx']; exact hxρ) (by rw [hny']; exact hyρ))
    · exact (norm_sub_le_of_mem_segment hz x).trans (max_le (by rw [hxx']; linarith) hy'x)
  have hW1 : ∀ z ∈ {z | z ∈ openShell τ ρ ∧ ‖z - x‖ ≤ 2 * h}, HasFDerivAt F (F' z) z :=
    fun z hz => hF z hz.1
  have hW2 : ∀ z ∈ {z | z ∈ openShell τ ρ ∧ ‖z - x‖ ≤ 2 * h}, ‖F' z‖ ≤ A :=
    fun z hz => hA z hz.1 hz.2
  have e1 := norm_sub_le_of_segment hW1 hW2 s1
  have e2 := norm_sub_le_of_segment hW1 hW2 s2
  have e3 := norm_sub_le_of_segment hW1 hW2 s3
  rw [hxx'] at e1
  rw [norm_sub_rev y y', hyy'] at e3
  have e2' : ‖F y' - F x'‖ ≤ A * (3 * h) := by
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hW2 x ⟨hx, by simp [h0]⟩)
    rw [norm_sub_rev] at hx'y'
    exact e2.trans (mul_le_mul_of_nonneg_left hx'y' hA0)
  calc ‖F x - F y‖ = ‖(F x' - F x) + (F y' - F x') + (F y - F y')‖ := by
        rw [norm_sub_rev]; congr 1; abel
    _ ≤ ‖F x' - F x‖ + ‖F y' - F x'‖ + ‖F y - F y'‖ := norm_add₃_le
    _ ≤ A * h + A * (3 * h) + A * h := by gcongr
    _ = 5 * A * h := by ring


/-- The inner sphere lies in the closure of the open shell. -/
lemma mem_closure_openShell {τ ρ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ) {z : V} (hz : ‖z‖ = τ) :
    z ∈ closure (openShell τ ρ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min (ε / (2 * τ)) ((ρ - τ) / (2 * τ))
  have hs : 0 < s := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hs1 : s ≤ ε / (2 * τ) := min_le_left _ _
  have hs2 : s ≤ (ρ - τ) / (2 * τ) := min_le_right _ _
  have hsτ : s * τ ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right hs1 hτ.le
    rwa [div_mul_eq_mul_div, mul_comm 2 τ, ← div_div, mul_div_assoc, div_self hτ.ne',
      mul_one] at this
  have hsτ2 : s * τ ≤ (ρ - τ) / 2 := by
    have := mul_le_mul_of_nonneg_right hs2 hτ.le
    rwa [div_mul_eq_mul_div, mul_comm 2 τ, ← div_div, mul_div_assoc, div_self hτ.ne',
      mul_one] at this
  refine ⟨(1 + s) • z, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hz]; nlinarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hz]; nlinarith
  · rw [dist_eq_norm, show z - (1 + s) • z = (-s) • z by module, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hs, hz]
    linarith

/-- **Boundary limits.** A map with derivative bounded by `A` on the open shell has a limit at
every point of the inner sphere, from inside the shell (complete target). -/
theorem exists_tendsto_openShell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : V → G} {F' : V → V →L[ℝ] G} {τ ρ A : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z)
    (hA : ∀ z ∈ openShell τ ρ, ‖F' z‖ ≤ A) {z : V} (hz : ‖z‖ = τ) :
    ∃ y, Tendsto F (𝓝[openShell τ ρ] z) (𝓝 y) := by
  have hcl := mem_closure_openShell hτ hτρ hz
  have hnb : (𝓝[openShell τ ρ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hC : Cauchy (map F (𝓝[openShell τ ρ] z)) := by
    refine Metric.cauchy_iff.2 ⟨hnb.map F, fun ε hε => ?_⟩
    set A' := |A| + 1
    have hA' : 0 < A' := by positivity
    set δ := min (τ / 2) (min ((ρ - τ) / 4) (ε / (20 * A')))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
    have d1 : δ ≤ τ / 2 := min_le_left _ _
    have d2 : δ ≤ (ρ - τ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : δ ≤ ε / (20 * A') := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨F '' (openShell τ ρ ∩ Metric.ball z δ),
      image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z hδ)), ?_⟩
    rintro _ ⟨x, ⟨hxO, hxb⟩, rfl⟩ _ ⟨y, ⟨hyO, hyb⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxb hyb
    have hxy : ‖x - y‖ < 2 * δ := by
      calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
        _ < 2 * δ := by linarith
    have hxn : ‖x‖ < τ + δ := by
      have := norm_le_norm_add_norm_sub' x z; rw [hz] at this
      calc ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
            have := norm_add_le z (x - z); simpa using this
        _ < τ + δ := by rw [hz]; linarith
    have hyn : ‖y‖ < τ + δ := by
      calc ‖y‖ ≤ ‖z‖ + ‖y - z‖ := by
            have := norm_add_le z (y - z); simpa using this
        _ < τ + δ := by rw [hz]; linarith
    have key := norm_sub_le_shell (A := A) hτ hF hxO hyO (by linarith) (by linarith)
      (by linarith) (fun w hw _ => hA w hw)
    rw [dist_eq_norm]
    have hAA : A ≤ A' := by have := le_abs_self A; linarith
    have h5 : 5 * A * ‖x - y‖ ≤ 5 * A' * (2 * δ) := by
      have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x hxO)
      have := mul_le_mul hAA hxy.le (norm_nonneg _) hA'.le
      nlinarith
    have h6 : 5 * A' * (2 * δ) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left d3 (by positivity : (0 : ℝ) ≤ 10 * A')
      have e : 10 * A' * (ε / (20 * A')) = ε / 2 := by field_simp; ring
      nlinarith
    linarith
  obtain ⟨y, hy⟩ := CompleteSpace.complete hC
  exact ⟨y, hy⟩


/-- The closed-inside band `τ ≤ ‖z‖ < ρ`. -/
def band (τ ρ : ℝ) : Set V := {z | τ ≤ ‖z‖ ∧ ‖z‖ < ρ}

omit [InnerProductSpace ℝ V] in
lemma isOpen_openShell (τ ρ : ℝ) : IsOpen (openShell τ ρ : Set V) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [InnerProductSpace ℝ V] in
lemma openShell_subset_band (τ ρ : ℝ) : (openShell τ ρ : Set V) ⊆ band τ ρ :=
  fun _ hz => ⟨hz.1.le, hz.2⟩

lemma band_subset_closure {τ ρ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ) :
    (band τ ρ : Set V) ⊆ closure (openShell τ ρ) := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h | h
  · exact mem_closure_openShell hτ hτρ h.symm
  · exact subset_closure ⟨h, hz.2⟩

section Extension

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {F : V → G} {F' : V → V →L[ℝ] G} {τ ρ A B : ℝ}

/-- The extension of `F` from the open shell to the band, by limits from inside. -/
def shellExt (τ ρ : ℝ) (F : V → G) : V → G := extendFrom (openShell τ ρ) F

theorem tendsto_shellExt (hτ : 0 < τ) (hτρ : τ < ρ)
    (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z)
    (hA : ∀ z ∈ openShell τ ρ, ‖F' z‖ ≤ A) {z : V} (hz : z ∈ band τ ρ) :
    Tendsto F (𝓝[openShell τ ρ] z) (𝓝 (shellExt τ ρ F z)) := by
  refine tendsto_extendFrom ?_
  rcases eq_or_lt_of_le hz.1 with h | h
  · exact exists_tendsto_openShell hτ hτρ hF hA h.symm
  · exact ⟨F z, (hF z ⟨h, hz.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

omit [CompleteSpace G] in
theorem shellExt_eq (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z) {z : V}
    (hz : z ∈ openShell τ ρ) : shellExt τ ρ F z = F z :=
  extendFrom_eq (subset_closure hz) ((hF z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem continuousOn_shellExt (hτ : 0 < τ) (hτρ : τ < ρ)
    (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z)
    (hA : ∀ z ∈ openShell τ ρ, ‖F' z‖ ≤ A) : ContinuousOn (shellExt τ ρ F) (band τ ρ) :=
  continuousOn_extendFrom (band_subset_closure hτ hτρ)
    (fun _ hz => ⟨_, tendsto_shellExt hτ hτρ hF hA hz⟩)

omit [CompleteSpace G] in
/-- **Quadratic Taylor bound across the shell**, from a second-derivative bound `B`. -/
theorem taylor_shell {F' : V → V →L[ℝ] G} {F'' : V → V →L[ℝ] V →L[ℝ] G} (hτ : 0 < τ)
    (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z)
    (hF' : ∀ z ∈ openShell τ ρ, HasFDerivAt F' (F'' z) z)
    (hB : ∀ z ∈ openShell τ ρ, ‖F'' z‖ ≤ B) {x y : V} (hx : x ∈ openShell τ ρ)
    (hy : y ∈ openShell τ ρ) (h4 : 4 * ‖x - y‖ ≤ τ) (hxρ : ‖x‖ + 4 * ‖x - y‖ < ρ)
    (hyρ : ‖y‖ + ‖x - y‖ < ρ) :
    ‖F y - F x - F' x (y - x)‖ ≤ 50 * B * ‖x - y‖ ^ 2 := by
  set h := ‖x - y‖
  have h0 : 0 ≤ h := norm_nonneg _
  have hG : ∀ z ∈ openShell τ ρ, HasFDerivAt (fun p => F p - F' x p) (F' z - F' x) z :=
    fun z hz => (hF z hz).sub (F' x).hasFDerivAt
  have hbd : ∀ z ∈ openShell τ ρ, ‖z - x‖ ≤ 2 * h → ‖F' z - F' x‖ ≤ 10 * B * h := by
    intro z hz hzx
    have hzn : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
      have := norm_add_le x (z - x); simp at this; linarith
    have := norm_sub_le_shell (A := B) hτ hF' hz hx (by linarith) (by linarith) (by linarith)
      (fun w hw _ => hB w hw)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
    nlinarith
  have := norm_sub_le_shell (A := 10 * B * h) hτ hG hx hy (by linarith) (by linarith) hyρ hbd
  have e : (F x - F' x x) - (F y - F' x y) = -(F y - F x - F' x (y - x)) := by
    rw [map_sub]; abel
  rw [e, norm_neg] at this
  nlinarith

/-- **`L-B3a`: the extension is differentiable at the band**, the inner sphere included (one-sided
there), with derivative the extension of `F'`. -/
theorem hasFDerivWithinAt_shellExt [CompleteSpace (V →L[ℝ] G)] {F' : V → V →L[ℝ] G}
    {F'' : V → V →L[ℝ] V →L[ℝ] G} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hF : ∀ z ∈ openShell τ ρ, HasFDerivAt F (F' z) z)
    (hF' : ∀ z ∈ openShell τ ρ, HasFDerivAt F' (F'' z) z)
    (hA : ∀ z ∈ openShell τ ρ, ‖F' z‖ ≤ A) (hB : ∀ z ∈ openShell τ ρ, ‖F'' z‖ ≤ B) {z : V}
    (hz : z ∈ band τ ρ) :
    HasFDerivWithinAt (shellExt τ ρ F) (shellExt τ ρ F' z) (band τ ρ) z := by
  rcases eq_or_lt_of_le hz.1 with hb | hi
  swap
  · have hO : z ∈ openShell τ ρ := ⟨hi, hz.2⟩
    have ev : shellExt τ ρ F =ᶠ[𝓝 z] F :=
      Filter.mem_of_superset ((isOpen_openShell τ ρ).mem_nhds hO) fun w hw => shellExt_eq hF hw
    rw [shellExt_eq hF' hO]
    exact ((hF z hO).congr_of_eventuallyEq ev).hasFDerivWithinAt
  have hB0 : 0 ≤ B := by
    obtain ⟨w, hw⟩ : (openShell τ ρ : Set V).Nonempty :=
      (mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure hτ hτρ hz)).nonempty_of_mem
        self_mem_nhdsWithin
    exact (norm_nonneg _).trans (hB w hw)
  set r := min (τ / 8) ((ρ - τ) / 16)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have r1 : r ≤ τ / 8 := min_le_left _ _
  have r2 : r ≤ (ρ - τ) / 16 := min_le_right _ _
  have nb : ∀ w : V, ‖w - z‖ < r → ‖w‖ < τ + r := fun w hw => by
    have := norm_add_le z (w - z); rw [add_sub_cancel, ← hb] at this; linarith
  set E : V → V → ℝ := fun x y => ‖F y - F x - F' x (y - x)‖
  -- step 1: both points inside
  have s1 : ∀ x ∈ openShell τ ρ, ∀ y ∈ openShell τ ρ, ‖x - z‖ < r → ‖y - z‖ < r →
      E x y ≤ 50 * B * ‖x - y‖ ^ 2 := by
    intro x hx y hy hxz hyz
    have hxy : ‖x - y‖ < 2 * r := by
      calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
        _ < 2 * r := by linarith
    exact taylor_shell hτ hF hF' hB hx hy (by linarith) (by linarith [nb x hxz])
      (by linarith [nb y hyz])
  have tF := tendsto_shellExt hτ hτρ hF hA hz
  have tF' : Tendsto F' (𝓝[openShell τ ρ] z) (𝓝 (shellExt τ ρ F' z)) :=
    tendsto_shellExt hτ hτρ hF' hB hz
  have hnb : (𝓝[openShell τ ρ] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure hτ hτρ hz)
  have hball : Metric.ball z r ∈ 𝓝[openShell τ ρ] z :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr)
  -- step 2: the base point goes to `z`
  have s2 : ∀ y ∈ openShell τ ρ, ‖y - z‖ < r →
      ‖F y - shellExt τ ρ F z - shellExt τ ρ F' z (y - z)‖ ≤ 50 * B * ‖z - y‖ ^ 2 := by
    intro y hy hyz
    have c1 : Tendsto (fun x => E x y) (𝓝[openShell τ ρ] z)
        (𝓝 ‖F y - shellExt τ ρ F z - shellExt τ ρ F' z (y - z)‖) :=
      ((tendsto_const_nhds.sub tF).sub
        (((continuous_fst.clm_apply continuous_snd).tendsto (shellExt τ ρ F' z, y - z)).comp
          (tF'.prodMk_nhds (tendsto_const_nhds.sub
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))))).norm
    have c2 : Tendsto (fun x => 50 * B * ‖x - y‖ ^ 2) (𝓝[openShell τ ρ] z)
        (𝓝 (50 * B * ‖z - y‖ ^ 2)) :=
      tendsto_const_nhds.mul (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub
        tendsto_const_nhds).norm.pow 2)
    refine le_of_tendsto_of_tendsto c1 c2 ?_
    filter_upwards [self_mem_nhdsWithin, hball] with x hx hxb
    rw [Metric.mem_ball, dist_eq_norm] at hxb
    exact s1 x hx y hy hxb hyz
  -- step 3: the moving point goes to the band
  have s3 : ∀ y ∈ band τ ρ, ‖y - z‖ < r →
      ‖shellExt τ ρ F y - shellExt τ ρ F z - shellExt τ ρ F' z (y - z)‖ ≤
        50 * B * ‖y - z‖ ^ 2 := by
    intro y hy hyz
    have : (𝓝[openShell τ ρ] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure hτ hτρ hy)
    have tFy := tendsto_shellExt hτ hτρ hF hA hy
    have hid : Tendsto (fun w : V => w) (𝓝[openShell τ ρ] y) (𝓝 y) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have c1 : Tendsto (fun w => ‖F w - shellExt τ ρ F z - shellExt τ ρ F' z (w - z)‖)
        (𝓝[openShell τ ρ] y)
        (𝓝 ‖shellExt τ ρ F y - shellExt τ ρ F z - shellExt τ ρ F' z (y - z)‖) :=
      ((tFy.sub tendsto_const_nhds).sub ((shellExt τ ρ F' z).continuous.tendsto _ |>.comp
        (hid.sub tendsto_const_nhds))).norm
    have c2 : Tendsto (fun w => 50 * B * ‖z - w‖ ^ 2) (𝓝[openShell τ ρ] y)
        (𝓝 (50 * B * ‖y - z‖ ^ 2)) := by
      rw [norm_sub_rev y z]
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub hid).norm.pow 2)
    refine le_of_tendsto_of_tendsto c1 c2 ?_
    have hb' : Metric.ball z r ∈ 𝓝[openShell τ ρ] y :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_eq_norm]; exact hyz))
    filter_upwards [self_mem_nhdsWithin, hb'] with w hw hwb
    rw [Metric.mem_ball, dist_eq_norm] at hwb
    exact s2 w hw hwb
  -- step 4: quadratic error is little-o
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hball' : Metric.ball z (min r (c / (50 * B + 1))) ∈ 𝓝[band τ ρ] z :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z (lt_min hr (by positivity)))
  filter_upwards [self_mem_nhdsWithin, hball'] with y hy hyb
  rw [Metric.mem_ball, dist_eq_norm] at hyb
  have hyr : ‖y - z‖ < r := hyb.trans_le (min_le_left _ _)
  have hyc : ‖y - z‖ ≤ c / (50 * B + 1) := hyb.le.trans (min_le_right _ _)
  have key := s3 y hy hyr
  have h1 : 50 * B * ‖y - z‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hyc (by positivity : (0 : ℝ) ≤ 50 * B + 1)
    rw [mul_div_cancel₀ _ (by positivity : (50 * B + 1 : ℝ) ≠ 0)] at this
    nlinarith [norm_nonneg (y - z)]
  calc _ ≤ 50 * B * ‖y - z‖ ^ 2 := key
    _ = (50 * B * ‖y - z‖) * ‖y - z‖ := by ring
    _ ≤ c * ‖y - z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end Extension




variable {g : Form3D} {Dg : DForm3D}

/-- A `gamma g`-geodesic state curve on `[0, ε]` from `(q, u)` (one-sided). -/
structure IsGeodFrom (g : Form3D) (γ γ' : ℝ → 𝔼) (q u : 𝔼) (ε : ℝ) : Prop where
  pos : 0 < ε
  zero : γ 0 = q
  zero' : γ' 0 = u
  deriv : ∀ t ∈ Icc 0 ε, HasDerivWithinAt γ (γ' t) (Icc 0 ε) t
  deriv' : ∀ t ∈ Icc 0 ε, HasDerivWithinAt γ' (gamma g (γ t) (γ' t)) (Icc 0 ε) t

lemma IsGeodFrom.mono {γ γ' : ℝ → 𝔼} {q u : 𝔼} {ε ε' : ℝ} (h : IsGeodFrom g γ γ' q u ε)
    (h0 : 0 < ε') (h1 : ε' ≤ ε) : IsGeodFrom g γ γ' q u ε' where
  pos := h0
  zero := h.zero
  zero' := h.zero'
  deriv t ht := (h.deriv t ⟨ht.1, ht.2.trans h1⟩).mono (Icc_subset_Icc le_rfl h1)
  deriv' t ht := (h.deriv' t ⟨ht.1, ht.2.trans h1⟩).mono (Icc_subset_Icc le_rfl h1)

lemma IsGeodFrom.continuousOn {γ γ' : ℝ → 𝔼} {q u : 𝔼} {ε : ℝ} (h : IsGeodFrom g γ γ' q u ε) :
    ContinuousOn γ (Icc 0 ε) ∧ ContinuousOn γ' (Icc 0 ε) :=
  ⟨fun t ht => (h.deriv t ht).continuousWithinAt, fun t ht => (h.deriv' t ht).continuousWithinAt⟩

/-- **Local geodesics** from every point and velocity (forward flow of the cut-off spray). -/
theorem exists_geodFrom (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g) (q u : 𝔼) :
    ∃ γ γ' : ℝ → 𝔼, ∃ ε, IsGeodFrom g γ γ' q u ε := by
  set q₀ : 𝔼 × 𝔼 := (q, u)
  obtain ⟨K, hX⟩ := exists_lipschitz_geoField_cutAccel (R := ‖q‖ + 1) (V := ‖u‖ + 1) hg hco
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_fwdFlow hX q₀ 1 0 ⟨le_rfl, zero_le_one⟩) 1 one_pos
  set ε := min (δ / 2) 1
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  set F := fwdFlow hX q₀
  have hN : ∀ t ∈ Icc 0 ε, dist (F t) q₀ < 1 := by
    intro t ht
    have := hFδ (x := t) ⟨ht.1, ht.2.trans hε1⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hεδ)
    have e : F 0 = q₀ := fwdFlow_zero hX q₀
    rwa [e] at this
  have e0 : F 0 = q₀ := fwdFlow_zero hX q₀
  refine ⟨fun t => (F t).1, fun t => (F t).2, ε, hε, by simp [e0, q₀], by
    simp [e0, q₀], fun t ht => ?_, fun t ht => ?_⟩
  · exact (hasDerivWithinAt_parts (hasDerivWithinAt_fwdFlow hX q₀ ε t ht)).1
  · have h := (hasDerivWithinAt_parts (hasDerivWithinAt_fwdFlow hX q₀ ε t ht)).2
    have hq := hN t ht
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
    have hx1 : ‖(F t).1‖ ≤ ‖q‖ + 1 := by
      have := norm_add_le q ((F t).1 - q); simp at this; linarith [hq.1]
    have hv1 : ‖(F t).2‖ ≤ ‖u‖ + 1 := by
      have := norm_add_le u ((F t).2 - u); simp at this; linarith [hq.2]
    have hc : cutAccel (‖q‖ + 1) (‖u‖ + 1) g (F t).1 (F t).2 = gamma g (F t).1 (F t).2 := by
      rw [cutAccel, cutBump_eq_one hx1 hv1, one_smul]
    change HasDerivWithinAt (fun t => (F t).2) (cutAccel _ _ g (F t).1 (F t).2) _ _ at h
    rw [hc] at h
    exact h

/-- **Tangent geodesics leave a strictly convex sphere** at once: `τ < ‖γ t‖` for small `t > 0`. -/
theorem exists_leaves {τ : ℝ} (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g)
    (hD : IsDerivField g Dg) (hconv : BoundaryStrictlyConvex g Dg τ) {γ γ' : ℝ → 𝔼} {q u : 𝔼}
    {ε : ℝ} (h : IsGeodFrom g γ γ' q u ε) (hq : ‖q‖ = τ) (hqu : inner ℝ q u = 0)
    (hu : g q u u = 1) : ∃ ε' ∈ Ioc 0 ε, ∀ t ∈ Ioc 0 ε', τ < ‖γ t‖ := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  set Φ₀ := convexityFn g (q, u)
  have hΦ₀ : 0 < Φ₀ := hconv q u (gamma g q u) hq hqu hu (gamma_ode hco hgd hD q u)
  have hc : ContinuousWithinAt (fun t => convexityFn g (γ t, γ' t)) (Icc 0 ε) 0 :=
    (continuous_convexityFn hg hco).continuousAt.comp_continuousWithinAt
      ((h.continuousOn.1 0 ⟨le_rfl, h.pos.le⟩).prodMk (h.continuousOn.2 0 ⟨le_rfl, h.pos.le⟩))
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.1 hc (Φ₀ / 2) (by positivity)
  set ε' := min (δ / 2) ε
  have hε' : 0 < ε' := lt_min (by positivity) h.pos
  have hε'ε : ε' ≤ ε := min_le_right _ _
  have hε'δ : ε' < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ε', ⟨hε', hε'ε⟩, fun t ht => ?_⟩
  have h' := h.mono hε' hε'ε
  set f : ℝ → ℝ := fun t => ‖γ t‖ ^ 2
  set f' : ℝ → ℝ := fun t => 2 * inner ℝ (γ t) (γ' t)
  set f'' : ℝ → ℝ := fun t => 2 * convexityFn g (γ t, γ' t)
  have hdf : ∀ t ∈ Icc 0 ε', HasDerivWithinAt f (f' t) (Icc 0 ε') t :=
    fun t ht => (h'.deriv t ht).norm_sq
  have hdf' : ∀ t ∈ Icc 0 ε', HasDerivWithinAt f' (f'' t) (Icc 0 ε') t := by
    intro t ht
    refine (((h'.deriv t ht).inner ℝ (h'.deriv' t ht)).const_mul 2).congr_deriv ?_
    simp only [f'', convexityFn, real_inner_self_eq_norm_sq]
    ring
  have hlo : ∀ t ∈ Icc 0 ε', Φ₀ ≤ f'' t := by
    intro t ht
    have := hcδ (x := t) ⟨ht.1, ht.2.trans hε'ε⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hε'δ)
    rw [h.zero, h.zero', Real.dist_eq, abs_lt] at this
    simp only [f'']
    linarith [this.1]
  have hq2 := quad_lower_of_deriv2 hdf hdf' hlo t ⟨ht.1.le, ht.2⟩
  simp only [f, f', h.zero, h.zero', hqu, hq, mul_zero, zero_mul, add_zero] at hq2
  have : τ ^ 2 < ‖γ t‖ ^ 2 := by
    have := mul_pos (by positivity : 0 < Φ₀ / 2) (pow_pos ht.1 2); linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this



/-- Bounded first and second jets of `Ψ` on the open shell `τ < ‖z‖ < ρ` (L-B1's (b), (c)). -/
structure ShellJets (Ψ : 𝔼 → 𝔼) (Ψ' : 𝔼 → 𝔼 →L[ℝ] 𝔼) (Ψ'' : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼)
    (τ ρ A B : ℝ) : Prop where
  hτ : 0 < τ
  hτρ : τ < ρ
  d1 : ∀ z ∈ openShell τ ρ, HasFDerivAt Ψ (Ψ' z) z
  d2 : ∀ z ∈ openShell τ ρ, HasFDerivAt Ψ' (Ψ'' z) z
  b1 : ∀ z ∈ openShell τ ρ, ‖Ψ' z‖ ≤ A
  b2 : ∀ z ∈ openShell τ ρ, ‖Ψ'' z‖ ≤ B

/-- `Ψ` is an isometry `g₁ → g₂` on the open shell and carries geodesic accelerations
(L-B1's (a), stated convention-free: `Ψ'' (u, u) + Ψ' a` is the `g₂`-acceleration of `Ψ' u`
whenever `a` is the `g₁`-acceleration of `u`). -/
structure ShellIsometry (g₁ g₂ : Form3D) (Dg₁ Dg₂ : DForm3D) (Ψ : 𝔼 → 𝔼)
    (Ψ' : 𝔼 → 𝔼 →L[ℝ] 𝔼) (Ψ'' : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼) (τ ρ : ℝ) : Prop where
  iso : ∀ z ∈ openShell τ ρ, ∀ a b, g₂ (Ψ z) (Ψ' z a) (Ψ' z b) = g₁ z a b
  geod : ∀ z ∈ openShell τ ρ, ∀ u a : 𝔼, (∀ w, g₁ z a w + koszulForm Dg₁ z u w = 0) →
    ∀ w, g₂ (Ψ z) (Ψ'' z u u + Ψ' z a) w + koszulForm Dg₂ (Ψ z) (Ψ' z u) w = 0

variable {Ψ : 𝔼 → 𝔼} {Ψ' : 𝔼 → 𝔼 →L[ℝ] 𝔼} {Ψ'' : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼} {τ ρ A B : ℝ}
  {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D}

/-- A coercive form determines a vector by its pairings. -/
lemma eq_of_forms (hco : PointwiseCoercive g) {x a b : 𝔼} {k : 𝔼 → ℝ}
    (ha : ∀ w, g x a w + k w = 0) (hb : ∀ w, g x b w + k w = 0) : a = b := by
  obtain ⟨c, hc, hcw⟩ := hco x
  have h0 : g x (a - b) (a - b) = 0 := by
    have e : g x (a - b) = g x a - g x b := map_sub _ _ _
    rw [e, sub_apply]
    linarith [ha (a - b), hb (a - b)]
  have := hcw (a - b)
  rw [h0] at this
  have : ‖a - b‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖a - b‖]) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

lemma tendsto_ext_d1 (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) {p : 𝔼} (hp : p ∈ band τ ρ) :
    Tendsto Ψ (𝓝[openShell τ ρ] p) (𝓝 (shellExt τ ρ Ψ p)) :=
  tendsto_shellExt J.hτ J.hτρ J.d1 J.b1 hp

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

lemma tendsto_ext_d2 (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) {p : 𝔼} (hp : p ∈ band τ ρ) :
    Tendsto Ψ' (𝓝[openShell τ ρ] p) (𝓝 (shellExt τ ρ Ψ' p)) :=
  tendsto_shellExt J.hτ J.hτρ J.d2 J.b2 hp

/-- **`L-B3a` for `Ψ`**: `Ψ̄` is differentiable on the band, one-sided at the inner sphere, with
derivative `D̄`; so `Ψ̄` is `C¹` on the band (`D̄` is continuous there). -/
theorem hasFDerivWithinAt_ext (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) {p : 𝔼} (hp : p ∈ band τ ρ) :
    HasFDerivWithinAt (shellExt τ ρ Ψ) (shellExt τ ρ Ψ' p) (band τ ρ) p :=
  hasFDerivWithinAt_shellExt J.hτ J.hτρ J.d1 J.d2 J.b1 J.b2 hp

theorem continuousOn_ext_d1 (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) :
    ContinuousOn (shellExt τ ρ Ψ') (band τ ρ) :=
  continuousOn_shellExt J.hτ J.hτρ J.d2 J.b2

/-- **The isometry holds at the limit level** (by continuity), for the extensions
`Ψ̄ = shellExt Ψ`, `D̄ = shellExt Ψ'`. -/
theorem iso_shellExt (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {p : 𝔼} (hp : p ∈ band τ ρ) (a b : 𝔼) :
    g₂ (shellExt τ ρ Ψ p) (shellExt τ ρ Ψ' p a) (shellExt τ ρ Ψ' p b) = g₁ p a b := by
  have hnb : (𝓝[openShell τ ρ] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure J.hτ J.hτρ hp)
  have hc : Continuous fun x : 𝔼 × (𝔼 →L[ℝ] 𝔼) => g₂ x.1 (x.2 a) (x.2 b) :=
    ((hg₂.comp continuous_fst).clm_apply (continuous_snd.clm_apply continuous_const)).clm_apply
      (continuous_snd.clm_apply continuous_const)
  have L1 := (hc.tendsto _).comp ((tendsto_ext_d1 J hp).prodMk_nhds (tendsto_ext_d2 J hp))
  have L2 : Tendsto (fun z => g₁ z a b) (𝓝[openShell τ ρ] p) (𝓝 (g₁ p a b)) :=
    ((((hg₁.clm_apply continuous_const).clm_apply continuous_const).tendsto p)).mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique (L1.congr' ?_) L2
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact I.iso z hz a b

/-- `D̄ p` is injective at the limit level. -/
theorem injective_shellExt (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hco₁ : PointwiseCoercive g₁) {p : 𝔼} (hp : p ∈ band τ ρ) :
    Function.Injective ⇑(shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼) := by
  refine (injective_iff_map_eq_zero (shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼)).2 fun a ha => ?_
  have h := iso_shellExt J I hg₁ hg₂ hp a a
  simp only [ha, map_zero] at h
  obtain ⟨c, hc, hcw⟩ := hco₁ p
  have := hcw a
  rw [← h] at this
  have : ‖a‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖a‖]) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)


/-- The image state curve `t ↦ (Ψ̄ (γ t), D̄ (γ t) (γ' t))`. -/
def imgCurve (τ ρ : ℝ) (Ψ : 𝔼 → 𝔼) (Ψ' : 𝔼 → 𝔼 →L[ℝ] 𝔼) (γ γ' : ℝ → 𝔼) (t : ℝ) : 𝔼 × 𝔼 :=
  (shellExt τ ρ Ψ (γ t), (shellExt τ ρ Ψ' (γ t) : 𝔼 →L[ℝ] 𝔼) (γ' t))

variable {γ γ' : ℝ → 𝔼} {q u : 𝔼} {ε : ℝ}

lemma mapsTo_band (h : IsGeodFrom g γ γ' q u ε) (hq : q ∈ band τ ρ)
    (hin : ∀ t ∈ Ioc 0 ε, γ t ∈ openShell τ ρ) : MapsTo γ (Icc 0 ε) (band τ ρ) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, h.zero]; exact hq
  · exact openShell_subset_band _ _ (hin t ⟨h0, ht.2⟩)

theorem continuousOn_imgCurve (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) (h : IsGeodFrom g γ γ' q u ε)
    (hq : q ∈ band τ ρ) (hin : ∀ t ∈ Ioc 0 ε, γ t ∈ openShell τ ρ) :
    ContinuousOn (imgCurve τ ρ Ψ Ψ' γ γ') (Icc 0 ε) := by
  have hmap := mapsTo_band h hq hin
  have c1 := (continuousOn_shellExt J.hτ J.hτρ J.d1 J.b1).comp h.continuousOn.1 hmap
  have c2 := (continuousOn_shellExt J.hτ J.hτρ J.d2 J.b2).comp h.continuousOn.1 hmap
  exact c1.prodMk (c2.clm_apply h.continuousOn.2)

theorem hasDerivAt_imgCurve (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hco₁ : PointwiseCoercive g₁)
    (hco₂ : PointwiseCoercive g₂) (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂) (h : IsGeodFrom g₁ γ γ' q u ε)
    (hin : ∀ t ∈ Ioc 0 ε, γ t ∈ openShell τ ρ) {t : ℝ} (ht : t ∈ Ioo 0 ε) :
    HasDerivAt (imgCurve τ ρ Ψ Ψ' γ γ') (geoField (gamma g₂) (imgCurve τ ρ Ψ Ψ' γ γ' t)) t := by
  have hO := hin t ⟨ht.1, ht.2.le⟩
  have hn : Icc 0 ε ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hγ := (h.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt hn
  have hγ' := (h.deriv' t (Ioo_subset_Icc_self ht)).hasDerivAt hn
  have hev : ∀ᶠ z in 𝓝 (γ t), z ∈ openShell τ ρ := (isOpen_openShell τ ρ).mem_nhds hO
  have e1 : shellExt τ ρ Ψ =ᶠ[𝓝 (γ t)] Ψ := hev.mono fun z hz => shellExt_eq J.d1 hz
  have e2 : shellExt τ ρ Ψ' =ᶠ[𝓝 (γ t)] Ψ' := hev.mono fun z hz => shellExt_eq J.d2 hz
  have f1 : HasFDerivAt (shellExt τ ρ Ψ) (Ψ' (γ t)) (γ t) :=
    (J.d1 _ hO).congr_of_eventuallyEq e1
  have f2 : HasFDerivAt (shellExt τ ρ Ψ') (Ψ'' (γ t)) (γ t) :=
    (J.d2 _ hO).congr_of_eventuallyEq e2
  have k1 := f1.comp_hasDerivAt t hγ
  have k2 := (f2.comp_hasDerivAt t hγ).clm_apply hγ'
  have hacc : Ψ'' (γ t) (γ' t) (γ' t) + Ψ' (γ t) (gamma g₁ (γ t) (γ' t)) =
      gamma g₂ (Ψ (γ t)) (Ψ' (γ t) (γ' t)) :=
    eq_of_forms hco₂ (I.geod _ hO _ _ (gamma_ode hco₁ hg₁ hD₁ _ _)) (gamma_ode hco₂ hg₂ hD₂ _ _)
  have := k1.prodMk k2
  convert this using 1
  · rfl
  · simp only [imgCurve, geoField, Function.comp_def, shellExt_eq J.d1 hO, shellExt_eq J.d2 hO,
      hacc]

lemma continuous_geoField_gamma (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g) :
    ContDiff ℝ 1 (geoField (gamma g)) :=
  contDiff_snd.prodMk (contDiff_gamma hg hco)

theorem hasDerivWithinAt_imgCurve (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hco₁ : PointwiseCoercive g₁)
    (hco₂ : PointwiseCoercive g₂) (hg₁ : Differentiable ℝ g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂) (h : IsGeodFrom g₁ γ γ' q u ε)
    (hq : q ∈ band τ ρ) (hin : ∀ t ∈ Ioc 0 ε, γ t ∈ openShell τ ρ) :
    ∀ t ∈ Ico 0 ε, HasDerivWithinAt (imgCurve τ ρ Ψ Ψ' γ γ')
      (geoField (gamma g₂) (imgCurve τ ρ Ψ Ψ' γ γ' t)) (Ici t) t := by
  have hg₂d : Differentiable ℝ g₂ := hg₂.differentiable (by norm_num)
  have hD := fun {t : ℝ} (ht : t ∈ Ioo 0 ε) =>
    hasDerivAt_imgCurve J I hco₁ hco₂ hg₁ hg₂d hD₁ hD₂ h hin ht
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    have hcw : ContinuousWithinAt (imgCurve τ ρ Ψ Ψ' γ γ') (Ioo 0 ε) 0 :=
      (continuousOn_imgCurve J h hq hin 0 ⟨le_rfl, h.pos.le⟩).mono Ioo_subset_Icc_self
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 ε)
      (fun x hx => (hD hx).differentiableAt.differentiableWithinAt) hcw (Ioo_mem_nhdsGT h.pos) ?_
    have t1 : Tendsto (fun x => geoField (gamma g₂) (imgCurve τ ρ Ψ Ψ' γ γ' x)) (𝓝[>] 0)
        (𝓝 (geoField (gamma g₂) (imgCurve τ ρ Ψ Ψ' γ γ' 0))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT h.pos]
      exact ((continuous_geoField_gamma hg₂ hco₂).continuous.tendsto _).comp hcw
    refine t1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.pos] with x hx
    exact (hD hx).deriv.symm
  · exact (hD ⟨h0, ht.2⟩).hasDerivWithinAt


/-- **Shared image data force equal base points.** Two `g₁`-geodesics from `p` and `q` of the
band that enter the open shell at once, with `Ψ̄ p = Ψ̄ q` and `D̄ p u = D̄ q u'`, have the same
`g₂`-image near `0` (ODE uniqueness), hence coincide on the open shell (injectivity there), hence
`p = q` (limits at `0`). -/
theorem eq_of_shared_image (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hco₁ : PointwiseCoercive g₁)
    (hco₂ : PointwiseCoercive g₂) (hg₁ : Differentiable ℝ g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂) (hinj : InjOn Ψ (openShell τ ρ))
    {p q up uq : 𝔼} {γ₁ γ₁' γ₂ γ₂' : ℝ → 𝔼} {ε₁ ε₂ : ℝ}
    (h₁ : IsGeodFrom g₁ γ₁ γ₁' p up ε₁) (h₂ : IsGeodFrom g₁ γ₂ γ₂' q uq ε₂)
    (hp : p ∈ band τ ρ) (hq : q ∈ band τ ρ) (hin₁ : ∀ t ∈ Ioc 0 ε₁, γ₁ t ∈ openShell τ ρ)
    (hin₂ : ∀ t ∈ Ioc 0 ε₂, γ₂ t ∈ openShell τ ρ)
    (hΨ : shellExt τ ρ Ψ p = shellExt τ ρ Ψ q)
    (hD : (shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼) up = (shellExt τ ρ Ψ' q : 𝔼 →L[ℝ] 𝔼) uq) :
    p = q := by
  set S₁ := imgCurve τ ρ Ψ Ψ' γ₁ γ₁'
  set S₂ := imgCurve τ ρ Ψ Ψ' γ₂ γ₂'
  have h0 : S₁ 0 = S₂ 0 := by
    simp only [S₁, S₂, imgCurve, h₁.zero, h₁.zero', h₂.zero, h₂.zero', hΨ, hD]
  have c₁ := continuousOn_imgCurve J h₁ hp hin₁
  have c₂ := continuousOn_imgCurve J h₂ hq hin₂
  have d₁ := hasDerivWithinAt_imgCurve J I hco₁ hco₂ hg₁ hg₂ hD₁ hD₂ h₁ hp hin₁
  have d₂ := hasDerivWithinAt_imgCurve J I hco₁ hco₂ hg₁ hg₂ hD₁ hD₂ h₂ hq hin₂
  obtain ⟨K, s, hs, hL⟩ :=
    ((continuous_geoField_gamma hg₂ hco₂).contDiffAt (x := S₁ 0)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨δ₁, hδ₁, k₁⟩ := Metric.continuousWithinAt_iff.1 (c₁ 0 ⟨le_rfl, h₁.pos.le⟩) r hr
  obtain ⟨δ₂, hδ₂, k₂⟩ := Metric.continuousWithinAt_iff.1 (c₂ 0 ⟨le_rfl, h₂.pos.le⟩) r hr
  set ε₀ := min (min (δ₁ / 2) (δ₂ / 2)) (min ε₁ ε₂)
  have hε₀ : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity)) (lt_min h₁.pos h₂.pos)
  have a1 : ε₀ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have a2 : ε₀ ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have b1 : ε₀ < δ₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have b2 : ε₀ < δ₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have mem₁ : ∀ t ∈ Ico 0 ε₀, S₁ t ∈ s := fun t ht => hrs (k₁ (x := t)
    ⟨ht.1, ht.2.le.trans a1⟩ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]))
  have mem₂ : ∀ t ∈ Ico 0 ε₀, S₂ t ∈ s := fun t ht => hrs (by
    have := k₂ (x := t) ⟨ht.1, ht.2.le.trans a2⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    rw [Metric.mem_ball, h0]; exact this)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => geoField (gamma g₂))
    (s := fun _ => s) (K := K) (fun _ _ => hL) (c₁.mono (Icc_subset_Icc le_rfl a1))
    (fun t ht => d₁ t ⟨ht.1, ht.2.trans_le a1⟩) mem₁ (c₂.mono (Icc_subset_Icc le_rfl a2))
    (fun t ht => d₂ t ⟨ht.1, ht.2.trans_le a2⟩) mem₂ h0
  have hγ : ∀ t ∈ Ioc 0 ε₀, γ₁ t = γ₂ t := by
    intro t ht
    have e := congrArg Prod.fst (heq ⟨ht.1.le, ht.2⟩)
    simp only [imgCurve] at e
    have o₁ := hin₁ t ⟨ht.1, ht.2.trans a1⟩
    have o₂ := hin₂ t ⟨ht.1, ht.2.trans a2⟩
    rw [shellExt_eq J.d1 o₁, shellExt_eq J.d1 o₂] at e
    exact hinj o₁ o₂ e
  have l₁ : Tendsto γ₁ (𝓝[>] 0) (𝓝 p) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hε₀]
    have := (h₁.continuousOn.1 0 ⟨le_rfl, h₁.pos.le⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl a1))
    simpa [ContinuousWithinAt, h₁.zero] using this
  have l₂ : Tendsto γ₂ (𝓝[>] 0) (𝓝 q) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hε₀]
    have := (h₂.continuousOn.1 0 ⟨le_rfl, h₂.pos.le⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl a2))
    simpa [ContinuousWithinAt, h₂.zero] using this
  refine tendsto_nhds_unique l₁ (l₂.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with t ht
  exact (hγ t ⟨ht.1, ht.2.le⟩).symm

local instance : Fact (Module.finrank ℝ 𝔼 = 2 + 1) := ⟨by simp⟩

/-- **Two planes in `ℝ³` meet.** The images of the tangent planes `p⊥`, `q⊥` under injective
linear maps share a nonzero vector. -/
theorem exists_common_image {L₁ L₂ : 𝔼 →L[ℝ] 𝔼} (h₁ : Function.Injective L₁)
    (h₂ : Function.Injective L₂) {p q : 𝔼} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ u u' : 𝔼, inner ℝ p u = 0 ∧ inner ℝ q u' = 0 ∧ u ≠ 0 ∧ L₁ u = L₂ u' := by
  set W₁ := ((ℝ ∙ p)ᗮ).map (L₁ : 𝔼 →ₗ[ℝ] 𝔼)
  set W₂ := ((ℝ ∙ q)ᗮ).map (L₂ : 𝔼 →ₗ[ℝ] 𝔼)
  have f₁ : Module.finrank ℝ W₁ = 2 :=
    (Submodule.equivMapOfInjective _ h₁ _).finrank_eq.symm.trans
      (Submodule.finrank_orthogonal_span_singleton hp)
  have f₂ : Module.finrank ℝ W₂ = 2 :=
    (Submodule.equivMapOfInjective _ h₂ _).finrank_eq.symm.trans
      (Submodule.finrank_orthogonal_span_singleton hq)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hle : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ 3 :=
    (Submodule.finrank_le _).trans (by simp)
  have hne : W₁ ⊓ W₂ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨u, hu, hue⟩ := Submodule.mem_map.1 (Submodule.mem_inf.1 hw).1
  obtain ⟨u', hu', hu'e⟩ := Submodule.mem_map.1 (Submodule.mem_inf.1 hw).2
  refine ⟨u, u', Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu', ?_, ?_⟩
  · rintro rfl
    exact hw0 (by rw [← hue]; simp)
  · change L₁ u = w at hue
    change L₂ u' = w at hu'e
    rw [hue, hu'e]


/-- A geodesic from a band point that enters the open shell at once: any velocity at an inner
point, a `g₁`-unit tangent velocity at a point of the strictly convex inner sphere. -/
theorem exists_geod_into (hτρ : τ < ρ) (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g)
    (hD : IsDerivField g Dg) (hconv : BoundaryStrictlyConvex g Dg τ) {x v : 𝔼}
    (hx : x ∈ band τ ρ) (hv : ‖x‖ = τ → inner ℝ x v = 0 ∧ g x v v = 1) :
    ∃ γ γ' : ℝ → 𝔼, ∃ ε, IsGeodFrom g γ γ' x v ε ∧ ∀ t ∈ Ioc 0 ε, γ t ∈ openShell τ ρ := by
  obtain ⟨γ, γ', ε, h⟩ := exists_geodFrom hg hco x v
  have hnorm : ∀ y : 𝔼, ‖x‖ - ‖y - x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ ‖x‖ + ‖y - x‖ := fun y => by
    constructor
    · have := norm_sub_norm_le x y; rw [norm_sub_rev] at this; linarith
    · have := norm_add_le x (y - x); simp at this; linarith
  rcases eq_or_lt_of_le hx.1 with hb | hi
  · obtain ⟨hxv, hu⟩ := hv hb.symm
    obtain ⟨ε', ⟨hε'0, hε'⟩, hleave⟩ := exists_leaves hg hco hD hconv h hb.symm hxv hu
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.1
      (h.continuousOn.1 0 ⟨le_rfl, h.pos.le⟩) (ρ - ‖x‖) (by linarith [hx.2])
    set e := min ε' (δ / 2)
    have he : 0 < e := lt_min hε'0 (by positivity)
    have he1 : e ≤ ε' := min_le_left _ _
    have he2 : e < δ := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨γ, γ', e, h.mono he (he1.trans hε'), fun t ht => ⟨hleave t ⟨ht.1, ht.2.trans he1⟩, ?_⟩⟩
    have := hc (x := t) ⟨ht.1.le, ht.2.trans (he1.trans hε')⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])
    rw [h.zero, dist_eq_norm] at this
    linarith [(hnorm (γ t)).2]
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.1
      (h.continuousOn.1 0 ⟨le_rfl, h.pos.le⟩) (min (ρ - ‖x‖) (‖x‖ - τ))
      (lt_min (by linarith [hx.2]) (by linarith))
    set e := min ε (δ / 2)
    have he : 0 < e := lt_min h.pos (by positivity)
    have he1 : e ≤ ε := min_le_left _ _
    have he2 : e < δ := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨γ, γ', e, h.mono he he1, fun t ht => ?_⟩
    have := hc (x := t) ⟨ht.1.le, ht.2.trans he1⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])
    rw [h.zero, dist_eq_norm] at this
    have m1 := min_le_left (ρ - ‖x‖) (‖x‖ - τ)
    have m2 := min_le_right (ρ - ‖x‖) (‖x‖ - τ)
    exact ⟨by linarith [(hnorm (γ t)).1], by linarith [(hnorm (γ t)).2]⟩

/-- Normalisation of a nonzero vector for a coercive form. -/
lemma exists_unit_scale (hco : PointwiseCoercive g) (x : 𝔼) {u : 𝔼} (hu : u ≠ 0) :
    0 < g x u u ∧ g x ((Real.sqrt (g x u u))⁻¹ • u) ((Real.sqrt (g x u u))⁻¹ • u) = 1 := by
  obtain ⟨c, hc, hcw⟩ := hco x
  have hpos : 0 < g x u u := lt_of_lt_of_le (by positivity) (hcw u)
  refine ⟨hpos, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  have := Real.mul_self_sqrt hpos.le
  have hs : 0 < Real.sqrt (g x u u) := Real.sqrt_pos.2 hpos
  field_simp
  linarith

/-- **L-B3b: injectivity at the limit level.** If `Ψ` is injective on the open shell, an isometry
there with bounded jets carrying geodesics, and the inner sphere `S_τ` is strictly convex for
`g₁`, the extension `Ψ̄` is injective on the band `τ ≤ ‖z‖ < ρ`, the inner sphere included. -/
theorem injOn_shellExt (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B)
    (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ) (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (hco₁ : PointwiseCoercive g₁) (hco₂ : PointwiseCoercive g₂)
    (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ) (hinj : InjOn Ψ (openShell τ ρ)) :
    InjOn (shellExt τ ρ Ψ) (band τ ρ) := by
  have hg₁d : Differentiable ℝ g₁ := hg₁.differentiable (by norm_num)
  have hg₁c : Continuous g₁ := hg₁.continuous
  have hg₂c : Continuous g₂ := hg₂.continuous
  have key : ∀ {p q up uq : 𝔼}, p ∈ band τ ρ → q ∈ band τ ρ →
      (‖p‖ = τ → inner ℝ p up = 0 ∧ g₁ p up up = 1) →
      (‖q‖ = τ → inner ℝ q uq = 0 ∧ g₁ q uq uq = 1) →
      shellExt τ ρ Ψ p = shellExt τ ρ Ψ q →
      (shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼) up = (shellExt τ ρ Ψ' q : 𝔼 →L[ℝ] 𝔼) uq → p = q := by
    intro p q up uq hp hq hup huq hΨ hD
    obtain ⟨γ₁, γ₁', ε₁, h₁, hin₁⟩ := exists_geod_into J.hτρ hg₁ hco₁ hD₁ hconv hp hup
    obtain ⟨γ₂, γ₂', ε₂, h₂, hin₂⟩ := exists_geod_into J.hτρ hg₁ hco₁ hD₁ hconv hq huq
    exact eq_of_shared_image J I hco₁ hco₂ hg₁d hg₂ hD₁ hD₂ hinj h₁ h₂ hp hq hin₁ hin₂ hΨ hD
  -- a point of the inner sphere and any band point with the same image
  have bdry : ∀ {p q : 𝔼}, ‖p‖ = τ → q ∈ band τ ρ →
      shellExt τ ρ Ψ p = shellExt τ ρ Ψ q → p = q := by
    intro p q hpτ hq hpq
    have hp : p ∈ band τ ρ := ⟨hpτ.ge, hpτ ▸ J.hτρ⟩
    have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hpτ; linarith [J.hτ]
    have iP := injective_shellExt J I hg₁c hg₂c hco₁ hp
    have iQ := injective_shellExt J I hg₁c hg₂c hco₁ hq
    by_cases hqτ : ‖q‖ = τ
    · have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hqτ; linarith [J.hτ]
      obtain ⟨u₀, u₀', hpu, hqu, hu0, hLu⟩ := exists_common_image iP iQ hp0 hq0
      obtain ⟨hpos, hunit⟩ := exists_unit_scale hco₁ p hu0
      set c := (Real.sqrt (g₁ p u₀ u₀))⁻¹
      have hgq : g₁ q u₀' u₀' = g₁ p u₀ u₀ := by
        rw [← iso_shellExt J I hg₁c hg₂c hq, ← iso_shellExt J I hg₁c hg₂c hp, hLu, hpq]
      refine key hp hq (up := c • u₀) (uq := c • u₀') (fun _ => ⟨?_, hunit⟩)
        (fun _ => ⟨?_, ?_⟩) hpq ?_
      · rw [inner_smul_right, hpu, mul_zero]
      · rw [inner_smul_right, hqu, mul_zero]
      · simp only [map_smul, smul_apply, smul_eq_mul] at hunit ⊢
        rw [hgq]; exact hunit
      · rw [map_smul, map_smul, hLu]
    · have hqO : q ∈ openShell τ ρ := ⟨lt_of_le_of_ne hq.1 (Ne.symm hqτ), hq.2⟩
      obtain ⟨u₀, -, hpu, -, hu0, -⟩ := exists_common_image iP iP hp0 hp0
      obtain ⟨hpos, hunit⟩ := exists_unit_scale hco₁ p hu0
      set u := (Real.sqrt (g₁ p u₀ u₀))⁻¹ • u₀
      have hsurj : Function.Surjective ⇑(shellExt τ ρ Ψ' q : 𝔼 →L[ℝ] 𝔼) :=
        LinearMap.injective_iff_surjective (f := (shellExt τ ρ Ψ' q : 𝔼 →L[ℝ] 𝔼).toLinearMap)
          |>.1 iQ
      obtain ⟨u', hu'⟩ := hsurj ((shellExt τ ρ Ψ' p : 𝔼 →L[ℝ] 𝔼) u)
      exact key hp hq (up := u) (uq := u')
        (fun _ => ⟨by rw [inner_smul_right, hpu, mul_zero], hunit⟩) (fun h => absurd h hqτ) hpq
        hu'.symm
  intro p hp q hq hpq
  by_cases hpτ : ‖p‖ = τ
  · exact bdry hpτ hq hpq
  by_cases hqτ : ‖q‖ = τ
  · exact (bdry hqτ hp hpq.symm).symm
  have hpO : p ∈ openShell τ ρ := ⟨lt_of_le_of_ne hp.1 (Ne.symm hpτ), hp.2⟩
  have hqO : q ∈ openShell τ ρ := ⟨lt_of_le_of_ne hq.1 (Ne.symm hqτ), hq.2⟩
  rw [shellExt_eq J.d1 hpO, shellExt_eq J.d1 hqO] at hpq
  exact hinj hpO hqO hpq

/-! ## Metrics positive only on the closed ball (review of `f005447b7`, as A1a-2's J1) -/

/-- **A uniform coercivity constant on the image**: if `Ψ` maps the shell into `closedBall R` and
`g₂` is a metric on that ball, one `c > 0` bounds `g₂` from below at every image point. -/
theorem exists_uniform_coercive_image {R : ℝ} (hR : 0 ≤ R) (hg₂ : Continuous g₂)
    (hm₂ : IsMetricOnBall g₂ R) (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R) :
    ∃ c > 0, ∀ z ∈ openShell τ ρ, ∀ v : 𝔼, c * ‖v‖ ^ 2 ≤ g₂ (Ψ z) v v := by
  obtain ⟨δ, hδ, c, hc, h⟩ := exists_coercive_collar hR hg₂ hm₂.2
  exact ⟨c, hc, fun z hz v => h _ (by linarith [himg z hz]) v⟩

/-- **The blend**: a `C²` metric on the closed ball agrees, with its derivative field, on a
neighbourhood of the ball with a `C²` metric coercive at every point. -/
theorem exists_coercive_blend {R : ℝ} (hR : 0 < R) (hg : ContDiff ℝ 2 g)
    (hmet : IsMetricOnBall g R) (hD : IsDerivField g Dg) :
    ∃ (G : Form3D) (DG : DForm3D), ContDiff ℝ 2 G ∧ PointwiseCoercive G ∧ IsDerivField G DG ∧
      ∀ z : 𝔼, ‖z‖ ≤ R → G z = g z ∧ DG z = Dg z := by
  obtain ⟨hsym, hpos⟩ := hmet
  obtain ⟨δ, hδ, c, hc, hcoer⟩ := exists_coercive_collar hR.le hg.continuous hpos
  let χ : ContDiffBump (0 : 𝔼) :=
    ⟨R + δ / 4, R + δ / 2, by positivity, by linarith⟩
  set G := blendBall χ g with hGdef
  have hGeq : ∀ z : 𝔼, ‖z‖ ≤ R + δ / 4 → G z = g z := fun z hz => blendBall_eq hz
  have hGc : ContDiff ℝ 2 G := by
    have : ContDiff ℝ 2 fun z => χ z • g z + (1 - χ z) • euclid3D 0 :=
      (χ.contDiff.smul hg).add ((contDiff_const.sub χ.contDiff).smul contDiff_const)
    exact this
  have hGco : PointwiseCoercive G := by
    refine fun z => ⟨min c 1, lt_min hc one_pos, fun v => ?_⟩
    rw [hGdef, blendBall_apply, real_inner_self_eq_norm_sq]
    have h0 : 0 ≤ χ z := χ.nonneg
    have h1 : χ z ≤ 1 := χ.le_one
    have hm1 : min c 1 ≤ 1 := min_le_right _ _
    have hmc : min c 1 ≤ c := min_le_left _ _
    have hv := sq_nonneg ‖v‖
    rcases lt_or_ge ‖z‖ (R + δ) with hz | hz
    · have := hcoer z hz v
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmc hv) h0,
        mul_le_mul_of_nonneg_left this h0,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 hv) (sub_nonneg.2 h1)]
    · have hχ : χ z = 0 := χ.zero_of_le_dist (by
        change R + δ / 2 ≤ dist z 0; rw [dist_zero_right]; linarith)
      rw [hχ]; nlinarith
  have hGd : Differentiable ℝ G := hGc.differentiable (by norm_num)
  let DG : DForm3D := fun x => if ‖x‖ < R + δ / 4 then Dg x else metricD G x
  have hDGeq : ∀ x : 𝔼, ‖x‖ < R + δ / 4 → DG x = Dg x := fun x hx => by
    simp only [DG, hx, ite_true]
  have hGD : IsDerivField G DG := by
    intro x a b
    by_cases hx : ‖x‖ < R + δ / 4
    · rw [hDGeq x hx]
      refine (hD x a b).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : 𝔼 | ‖y‖ < R + δ / 4} :=
        isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [hGeq y (le_of_lt hy)]
    · have e : DG x = metricD G x := by simp only [DG, hx, ite_false]
      rw [e]; exact hasFDerivAt_metricD hGd x a b
  exact ⟨G, DG, hGc, hGco, hGD, fun z hz =>
    ⟨hGeq z (by linarith), hDGeq z (by linarith)⟩⟩

/-- **`L-B3b` with metrics positive only on the closed ball** (`IsMetricOnBall`, the skeleton's
interface): the band lies in the ball (`ρ ≤ R`) and `Ψ` maps the open shell into it. -/
theorem injOn_shellExt_ball {R : ℝ} (hR : 0 < R) (hρR : ρ ≤ R)
    (J : ShellJets Ψ Ψ' Ψ'' τ ρ A B) (I : ShellIsometry g₁ g₂ Dg₁ Dg₂ Ψ Ψ' Ψ'' τ ρ)
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (hm₁ : IsMetricOnBall g₁ R)
    (hm₂ : IsMetricOnBall g₂ R) (hD₁ : IsDerivField g₁ Dg₁) (hD₂ : IsDerivField g₂ Dg₂)
    (himg : ∀ z ∈ openShell τ ρ, ‖Ψ z‖ ≤ R)
    (hconv : BoundaryStrictlyConvex g₁ Dg₁ τ) (hinj : InjOn Ψ (openShell τ ρ)) :
    InjOn (shellExt τ ρ Ψ) (band τ ρ) := by
  obtain ⟨G₁, DG₁, hG₁, hco₁, hGD₁, he₁⟩ := exists_coercive_blend hR hg₁ hm₁ hD₁
  obtain ⟨G₂, DG₂, hG₂, hco₂, hGD₂, he₂⟩ := exists_coercive_blend hR hg₂ hm₂ hD₂
  have hzR : ∀ z ∈ (openShell τ ρ : Set 𝔼), ‖z‖ ≤ R := fun z hz => (hz.2.trans_le hρR).le
  have I' : ShellIsometry G₁ G₂ DG₁ DG₂ Ψ Ψ' Ψ'' τ ρ := by
    refine ⟨fun z hz a b => ?_, fun z hz u a ha w => ?_⟩
    · rw [(he₁ z (hzR z hz)).1, (he₂ _ (himg z hz)).1]; exact I.iso z hz a b
    · have ha' : ∀ w, g₁ z a w + koszulForm Dg₁ z u w = 0 := fun w => by
        have := ha w
        rwa [(he₁ z (hzR z hz)).1, koszulForm, (he₁ z (hzR z hz)).2] at this
      have := I.geod z hz u a ha' w
      rwa [← (he₂ _ (himg z hz)).1, koszulForm, ← (he₂ _ (himg z hz)).2] at this
  have hconv' : BoundaryStrictlyConvex G₁ DG₁ τ := by
    intro z v a hz hzv hv ha
    have hzτ : ‖z‖ ≤ R := by rw [hz]; linarith [J.hτρ]
    rw [(he₁ z hzτ).1] at hv ha
    simp only [koszulForm, (he₁ z hzτ).2] at ha
    exact hconv z v a hz hzv hv (fun w => by simpa only [koszulForm] using ha w)
  exact injOn_shellExt J I' hG₁ hG₂ hco₁ hco₂ hGD₁ hGD₂ hconv' hinj

end MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
