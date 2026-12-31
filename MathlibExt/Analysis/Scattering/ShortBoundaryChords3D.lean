/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
public import MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
public import MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D

/-!
# Short chords near every boundary tangent direction (`BR-NL`, rung `A1a-2`)

For a `C²` symmetric metric `g` on `ℝ³`, positive definite on the closed ball (or at every point),
whose sphere `S_R` is strictly convex (`BoundaryStrictlyConvex`), every `g`-unit tangent vector `u`
at a point `p` of `S_R` is the limit of SHORT unit `g`-geodesic chords of the shell `r₀ ≤ ‖z‖ ≤ R`:
for every `ε > 0` there is a chord `γ` on `[-T, T]`, `T < ε`, entering at `γ (-T) = p`, leaving
through `S_R`, with `‖γ t - p‖ < ε` and `‖γ' t - u‖ < ε` along the whole chord.

## Main results

* `exists_short_chord_near_tangent` (headline, `C²`).
* `exists_short_chord_near_tangent_smooth`: the same for `ContDiff ℝ ∞ g`.
* `exists_short_chord_near_tangent_ball`: `g` positive definite only on the closed ball
  (`IsMetricOnBall`), via `exists_coercive_collar` and the blend `blendBall` with `⟪·,·⟫`.
* `shortChords_of_convex`: the body of `ShortChords` (#1735) from `IsMetricOnBall`.
* `quad_lower_of_deriv2`: a second-derivative lower bound gives a quadratic lower bound.

## Route

Forward flow `fwdFlow` of the cut-off spray `cutAccel` (`ConformalChordFlowOfMetric3D`) from
`(p, v_θ)`, `v_θ = (u - θ p) / √(g p (u - θ p) (u - θ p))` tilted inward. The function
`Φ(z, v) = ‖v‖² + ⟪z, Γ(z, v)⟫` (`½ (‖γ‖²)''` along a geodesic) is positive at `(p, u)` by
strict convexity, hence `κ < Φ < B` on a neighbourhood, and the flow stays in that neighbourhood
for `t ≤ t*` when `θ` is small (Lipschitz dependence on the initial point). So `f = ‖γ‖²` has
`f 0 = R²`, `f' 0 < 0` and `2κ ≤ f'' ≤ 2B`: it dips below `R²` and comes back to `R²` at some
`t₁ ≤ t*` (intermediate value theorem), and `f ≤ R²` on `[0, t₁]` by convexity. Speed is
conserved (`speed_const_of_flow`). Shifting `[0, 2T]` to `[-T, T]` gives the chord.

## Not claimed

Standard (strictly convex boundaries have short chords in every tangent direction); no novelty.
Only `S_R` itself is assumed strictly convex, not the spheres inside (contrast `NC-5`'s global
condition `(3 / (2 c₀)) M R < 1` in `CurvedGrazingGeodesicExistencePicard3D`).
-/

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff NNReal

@[expose] public section

noncomputable section

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ShortBoundaryChords3D

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (geoField)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Quadratic lower bound from a second-derivative lower bound** on `[0, b]`. -/
theorem quad_lower_of_deriv2 {h h' h'' : ℝ → ℝ} {b m : ℝ}
    (hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt h (h' t) (Icc 0 b) t)
    (hd' : ∀ t ∈ Icc 0 b, HasDerivWithinAt h' (h'' t) (Icc 0 b) t)
    (hm : ∀ t ∈ Icc 0 b, m ≤ h'' t) :
    ∀ t ∈ Icc 0 b, h 0 + h' 0 * t + m / 2 * t ^ 2 ≤ h t := by
  have right : ∀ {f f' : ℝ → ℝ}, (∀ t ∈ Icc 0 b, HasDerivWithinAt f (f' t) (Icc 0 b) t) →
      ∀ x ∈ Ico 0 b, HasDerivWithinAt f (f' x) (Ici x) x := fun hd x hx =>
    hasDerivWithinAt_Ici_of_Icc hx (hd x (Ico_subset_Icc_self hx))
  have h1 : ∀ t ∈ Icc 0 b, h' 0 + m * t ≤ h' t := by
    have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := b)
      (f := fun t => h' 0 + m * t) (f' := fun _ => m)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun x _ => (((hasDerivAt_id x).const_mul m).const_add (h' 0)).hasDerivWithinAt.congr_deriv
        (by ring))
      (B := h') (by simp) (fun s hs => (hd' s hs).continuousWithinAt) (right hd')
      (fun x hx => hm x (Ico_subset_Icc_self hx))
    exact fun t ht => this ht
  have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := b)
    (f := fun t => h 0 + h' 0 * t + m / 2 * t ^ 2) (f' := fun t => h' 0 + m * t)
    (by fun_prop)
    (fun x _ => ((((hasDerivAt_id x).const_mul (h' 0)).const_add (h 0)).add
      ((hasDerivAt_pow 2 x).const_mul (m / 2))).hasDerivWithinAt.congr_deriv (by simp; ring))
    (B := h) (by simp) (fun s hs => (hd s hs).continuousWithinAt) (right hd)
    (fun x hx => h1 x (Ico_subset_Icc_self hx))
  exact fun t ht => this ht

variable {g : Form3D} {Dg : DForm3D}

/-- With `IsDerivField`, the given derivative field is the Fréchet derivative everywhere. -/
lemma dg_eq_metricD (hgd : Differentiable ℝ g) (hD : IsDerivField g Dg) (x a b : 𝔼) :
    Dg x a b = metricD g x a b := by
  have hg' : HasFDerivAt g (fderiv ℝ g x) x := (hgd x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => g y a)
      ((ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ) a).comp (fderiv ℝ g x)) x :=
    (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ) a).hasFDerivAt.comp x hg'
  have h1 : HasFDerivAt (fun y => g y a b) (metricD g x a b) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2
  exact (hD x a b).unique h1

/-- `gamma g` solves the geodesic equation of `IsUnitShellGeodesic3D` at every point. -/
lemma gamma_ode (hco : PointwiseCoercive g) (hgd : Differentiable ℝ g) (hD : IsDerivField g Dg)
    (x v w : 𝔼) : g x (gamma g x v) w + koszulForm Dg x v w = 0 := by
  rw [gamma_spec hco, kz_apply]
  simp only [koszulForm, dg_eq_metricD hgd hD]
  ring

/-- `Φ(z, v) = ‖v‖² + ⟪z, Γ(z, v)⟫`, half the second derivative of `‖γ‖²` along a geodesic. -/
def convexityFn (g : Form3D) (q : 𝔼 × 𝔼) : ℝ := ‖q.2‖ ^ 2 + inner ℝ q.1 (gamma g q.1 q.2)

lemma continuous_convexityFn (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g) :
    Continuous (convexityFn g) :=
  (continuous_snd.norm.pow 2).add (continuous_fst.inner (contDiff_gamma hg hco).continuous)

/-- Components of a product-valued derivative. -/
lemma hasDerivWithinAt_parts {α : ℝ → 𝔼 × 𝔼} {a b : 𝔼} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt α (a, b) s t) :
    HasDerivWithinAt (fun r => (α r).1) a s t ∧ HasDerivWithinAt (fun r => (α r).2) b s t :=
  ⟨(hasFDerivAt_fst (p := α t) (𝕜 := ℝ)).comp_hasDerivWithinAt t h,
   (hasFDerivAt_snd (p := α t) (𝕜 := ℝ)).comp_hasDerivWithinAt t h⟩

/-- **Short chords near every boundary tangent direction (A1a-2).** For a `C²` symmetric metric
`g`, coercive at every point, with true derivative field `Dg` and `S_R` strictly convex, every
`g`-unit tangent `u` at `p ∈ S_R` is approached by short unit `g`-geodesic chords of the shell
`r₀ ≤ ‖z‖ ≤ R` that enter at `p` and leave through `S_R`, uniformly `ε`-close to `(p, u)`. -/
theorem exists_short_chord_near_tangent {r₀ R : ℝ} (hrR : r₀ < R) (hR : 0 < R)
    (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g) (hsym : IsSymmForm g)
    (hD : IsDerivField g Dg) (hconv : BoundaryStrictlyConvex g Dg R)
    {p u : 𝔼} (hp : ‖p‖ = R) (hpu : inner ℝ p u = 0) (hu : g p u u = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T ∧
      γ (-T) = p ∧ ‖γ T‖ = R ∧ T < ε ∧
      ∀ t ∈ Icc (-T) T, ‖γ t - p‖ < ε ∧ ‖γ' t - u‖ < ε := by
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  set q₀ : 𝔼 × 𝔼 := (p, u) with hq₀
  set Φ₀ := convexityFn g q₀ with hΦ₀def
  have hΦ₀ : 0 < Φ₀ := hconv p u (gamma g p u) hp hpu hu (gamma_ode hco hgd hD p u)
  set κ := Φ₀ / 2 with hκ
  set B := Φ₀ + Φ₀ / 2 with hB
  have hκ0 : 0 < κ := by positivity
  have hκB : κ < B := by rw [hκ, hB]; linarith
  -- the neighbourhood of `(p, u)`
  obtain ⟨ρ₁, hρ₁, hΦnear⟩ :=
    Metric.continuousAt_iff.1 (continuous_convexityFn hg hco).continuousAt (Φ₀ / 2)
      (by positivity)
  set ρ := min (min ρ₁ ε) (min 1 (R - r₀)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hε) (lt_min one_pos (sub_pos.2 hrR))
  set V := ‖u‖ + 1 with hV
  obtain ⟨K, hX⟩ := exists_lipschitz_geoField_cutAccel (R := R + 1) (V := V) hg hco
  have hnear : ∀ q : 𝔼 × 𝔼, dist q q₀ < ρ →
      (κ < convexityFn g q ∧ convexityFn g q < B) ∧
        cutAccel (R + 1) V g q.1 q.2 = gamma g q.1 q.2 ∧ r₀ ≤ ‖q.1‖ ∧
          ‖q.1 - p‖ < ε ∧ ‖q.2 - u‖ < ε := by
    intro q hq
    have hq' := hq
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq'
    have h1 : ‖q.1 - p‖ < ρ := hq'.1
    have h2 : ‖q.2 - u‖ < ρ := hq'.2
    have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
    have hρo : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hρr : ρ ≤ R - r₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hΦ := hΦnear (lt_of_lt_of_le hq hρ1)
    rw [Real.dist_eq, abs_lt] at hΦ
    have hx1 : ‖q.1‖ ≤ ‖p‖ + ‖q.1 - p‖ := by
      have := norm_add_le p (q.1 - p); simpa using this
    have hx2 : ‖p‖ ≤ ‖q.1‖ + ‖q.1 - p‖ := by
      have := norm_sub_norm_le p q.1; rw [norm_sub_rev] at this; linarith
    have hv1 : ‖q.2‖ ≤ ‖u‖ + ‖q.2 - u‖ := by
      have := norm_add_le u (q.2 - u); simpa using this
    refine ⟨⟨by linarith [hΦ.1], by linarith [hΦ.2]⟩, ?_, by linarith, by linarith,
      by linarith⟩
    rw [cutAccel, cutBump_eq_one (by linarith) (by rw [hV]; linarith), one_smul]
  -- continuity of the flow from `q₀` at time `0`
  set F := fwdFlow hX with hFdef
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_fwdFlow hX q₀ 1 0 ⟨le_rfl, zero_le_one⟩) (ρ / 2) (by positivity)
  set ts := min (min (δ / 2) (ε / 2)) 1 with htsdef
  have hts : 0 < ts := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hts1 : ts ≤ 1 := min_le_right _ _
  have htsε : ts ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  set ρ' := ρ / (2 * Real.exp K) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hflow : ∀ q : 𝔼 × 𝔼, dist q q₀ < ρ' → ∀ t ∈ Icc 0 ts, dist (F q t) q₀ < ρ := by
    intro q hq t ht
    have hd1 := dist_fwdFlow_le hX q q₀ ht.1
    have he : Real.exp (K * t) ≤ Real.exp K := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_left (ht.2.trans hts1) K.coe_nonneg; simpa using this)
    have hd2 : dist (F q t) (F q₀ t) < ρ / 2 := by
      calc dist (F q t) (F q₀ t) ≤ dist q q₀ * Real.exp (K * t) := hd1
        _ ≤ dist q q₀ * Real.exp K := mul_le_mul_of_nonneg_left he dist_nonneg
        _ < ρ' * Real.exp K := mul_lt_mul_of_pos_right hq (Real.exp_pos _)
        _ = ρ / 2 := by rw [hρ']; field_simp
    have hd3 : dist (F q₀ t) q₀ < ρ / 2 := by
      have := hFδ (x := t) ⟨ht.1, ht.2.trans hts1⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt (ht.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
          (by linarith))
      rwa [fwdFlow_zero hX q₀] at this
    calc dist (F q t) q₀ ≤ dist (F q t) (F q₀ t) + dist (F q₀ t) q₀ := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add hd2 hd3
      _ = ρ := by ring
  -- the inward tilt
  set s : ℝ → ℝ := fun θ => g p (u - θ • p) (u - θ • p) with hsdef
  set vθ : ℝ → 𝔼 := fun θ => (Real.sqrt (s θ))⁻¹ • (u - θ • p) with hvdef
  have hlin : Continuous fun θ : ℝ => u - θ • p := by fun_prop
  have hs : Continuous s := (g p).continuous₂.comp (hlin.prodMk hlin)
  have hs0 : s 0 = 1 := by simp [hsdef, hu]
  have hv : ContinuousAt vθ 0 :=
    ((Real.continuous_sqrt.comp hs).continuousAt.inv₀ (by simp [hs0])).smul hlin.continuousAt
  have hv0 : vθ 0 = u := by simp [hvdef, hs0]
  have hinner : ∀ θ, inner ℝ p (vθ θ) = -((Real.sqrt (s θ))⁻¹ * (θ * R ^ 2)) := by
    intro θ
    simp only [hvdef, inner_smul_right, inner_sub_right, hpu, real_inner_self_eq_norm_sq, hp]
    ring
  have hev1 : ∀ᶠ θ in 𝓝 (0 : ℝ), ‖vθ θ - u‖ < ρ' := by
    have := hv.tendsto; rw [hv0] at this
    have h := (Metric.tendsto_nhds.1 this) ρ' hρ'0
    exact h.mono fun θ hθ => by rwa [dist_eq_norm] at hθ
  have hev2 : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < s θ :=
    hs.continuousAt.eventually (lt_mem_nhds (by rw [hs0]; exact one_pos))
  have hev3 : ∀ᶠ θ in 𝓝 (0 : ℝ), -(2 * inner ℝ p (vθ θ)) < κ * ts := by
    have hc : ContinuousAt (fun θ => -(2 * inner ℝ p (vθ θ))) 0 :=
      (continuousAt_const.mul (continuousAt_const.inner hv)).neg
    refine hc.eventually (gt_mem_nhds ?_)
    simp only [hv0, hpu, mul_zero, neg_zero]; positivity
  obtain ⟨θ, ⟨⟨hθ1, hθ2⟩, hθ3⟩, hθpos⟩ :=
    ((((hev1.and hev2).and hev3).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  have hθpos : (0 : ℝ) < θ := hθpos
  set v := vθ θ with hvθ
  set β := -inner ℝ p v with hβ
  have hsq : 0 < Real.sqrt (s θ) := Real.sqrt_pos.2 hθ2
  have hβ0 : 0 < β := by
    rw [hβ, hvθ, hinner θ, neg_neg]; positivity
  have hvunit : g p v v = 1 := by
    simp only [hvθ, hvdef, map_smul, smul_apply, smul_eq_mul]
    have := Real.mul_self_sqrt hθ2.le
    change (Real.sqrt (s θ))⁻¹ * ((Real.sqrt (s θ))⁻¹ * s θ) = 1
    field_simp
    linarith
  set q : 𝔼 × 𝔼 := (p, v) with hqdef
  have hq : dist q q₀ < ρ' := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]; simpa using hθ1
  -- the curve on `[0, ts]`
  set γ : ℝ → 𝔼 := fun t => (F q t).1 with hγdef
  set γ' : ℝ → 𝔼 := fun t => (F q t).2 with hγ'def
  have hγ0 : γ 0 = p := by simp [hγdef, hFdef, fwdFlow_zero, hqdef]
  have hγ'0 : γ' 0 = v := by simp [hγ'def, hFdef, fwdFlow_zero, hqdef]
  have hN : ∀ t ∈ Icc 0 ts, dist (F q t) q₀ < ρ := hflow q hq
  have hdγ : ∀ t ∈ Icc 0 ts, HasDerivWithinAt γ (γ' t) (Icc 0 ts) t ∧
      HasDerivWithinAt γ' (gamma g (γ t) (γ' t)) (Icc 0 ts) t := by
    intro t ht
    have h := hasDerivWithinAt_parts (hasDerivWithinAt_fwdFlow hX q ts t ht)
    have hc := (hnear _ (hN t ht)).2.1
    exact ⟨h.1, by have := h.2; rw [hc] at this; exact this⟩
  set f : ℝ → ℝ := fun t => ‖γ t‖ ^ 2 with hfdef
  set f' : ℝ → ℝ := fun t => 2 * inner ℝ (γ t) (γ' t) with hf'def
  set f'' : ℝ → ℝ := fun t => 2 * convexityFn g (F q t) with hf''def
  have hdf : ∀ t ∈ Icc 0 ts, HasDerivWithinAt f (f' t) (Icc 0 ts) t :=
    fun t ht => (hdγ t ht).1.norm_sq
  have hdf' : ∀ t ∈ Icc 0 ts, HasDerivWithinAt f' (f'' t) (Icc 0 ts) t := by
    intro t ht
    refine (((hdγ t ht).1.inner ℝ (hdγ t ht).2).const_mul 2).congr_deriv ?_
    simp only [hf''def, convexityFn, real_inner_self_eq_norm_sq]
    ring
  have hf''lo : ∀ t ∈ Icc 0 ts, 2 * κ ≤ f'' t := fun t ht => by
    have := (hnear _ (hN t ht)).1.1; simp only [hf''def]; linarith
  have hf''hi : ∀ t ∈ Icc 0 ts, f'' t ≤ 2 * B := fun t ht => by
    have := (hnear _ (hN t ht)).1.2; simp only [hf''def]; linarith
  have hf0 : f 0 = R ^ 2 := by simp [hfdef, hγ0, hp]
  have hf'0 : f' 0 = -2 * β := by simp only [hf'def, hγ0, hγ'0, hβ]; ring
  have hlow := quad_lower_of_deriv2 hdf hdf' hf''lo
  have hupp := quad_lower_of_deriv2 (h := fun t => -f t) (h' := fun t => -f' t)
    (h'' := fun t => -f'' t) (m := -(2 * B)) (fun t ht => (hdf t ht).neg)
    (fun t ht => (hdf' t ht).neg) (fun t ht => by linarith [hf''hi t ht])
  -- a dip below `R²`, then a return to `R²`
  have hθ3' : 2 * β < κ * ts := by
    have := hθ3; simp only [hβ] at this ⊢; linarith
  have hB0 : 0 < B := hκ0.trans hκB
  set tdip := β / B with htdip
  have htdip0 : 0 < tdip := by positivity
  have htdipts : tdip ≤ ts := by
    rw [htdip, div_le_iff₀ hB0]
    have := mul_lt_mul_of_pos_right hκB hts
    linarith
  have hfdip : f tdip < R ^ 2 := by
    have := hupp tdip ⟨htdip0.le, htdipts⟩
    simp only [hf0, hf'0] at this
    have e : -(2 * B) / 2 * tdip ^ 2 = -(β * tdip) := by rw [htdip]; field_simp
    have hpos := mul_pos hβ0 htdip0
    linarith
  have hfend : R ^ 2 < f ts := by
    have := hlow ts ⟨hts.le, le_rfl⟩
    simp only [hf0, hf'0] at this
    have e : 2 * κ / 2 * ts ^ 2 = ts * (κ * ts) := by ring
    have hpos : 0 < ts * (κ * ts - 2 * β) := mul_pos hts (by linarith)
    linarith
  have hfc : ContinuousOn f (Icc tdip ts) := fun t ht =>
    ((hdf t ⟨htdip0.le.trans ht.1, ht.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc htdip0.le le_rfl)
  obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc htdipts hfc ⟨hfdip.le, hfend.le⟩
  have ht₁0 : 0 < t₁ := htdip0.trans_le ht₁.1
  have ht₁ts : t₁ ≤ ts := ht₁.2
  have hsub : Icc 0 t₁ ⊆ Icc 0 ts := Icc_subset_Icc le_rfl ht₁ts
  -- convexity keeps the chord in the ball
  have hconvf : ConvexOn ℝ (Icc 0 t₁) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 t₁)
      (fun t ht => (hdf t (hsub ht)).continuousWithinAt.mono hsub) (f' := f') (f'' := f'')
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hdf t (hsub (Ioo_subset_Icc_self ht))).mono (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc] at ht ⊢
      exact (hdf' t (hsub (Ioo_subset_Icc_self ht))).mono (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc] at ht
      linarith [hf''lo t (hsub (Ioo_subset_Icc_self ht))]
  have hball : ∀ t ∈ Icc 0 t₁, ‖γ t‖ ≤ R := by
    intro t ht
    have hle := hconvf.le_on_segment (left_mem_Icc.2 ht₁0.le) (right_mem_Icc.2 ht₁0.le)
      (by rw [segment_eq_Icc ht₁0.le]; exact ht)
    rw [hf0, hft₁, max_self] at hle
    by_contra hlt
    push Not at hlt
    have : R ^ 2 < ‖γ t‖ ^ 2 := pow_lt_pow_left₀ hlt hR.le two_ne_zero
    exact absurd hle (not_le.2 this)
  -- speed conservation
  have hspeed :=
    MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D.speed_const_of_flow
    (R := R) (r₀ := r₀) (b := t₁) (Γ := gamma g) (Dg := Dg) (g := g) (γ := γ) (γ' := γ')
    (fun x _ a b => hsym x a b) hg.continuous.continuousOn
    (fun x _ a b => (hD x a b).hasFDerivWithinAt) (fun x _ v w => gamma_ode hco hgd hD x v w)
    (fun t ht => ⟨(hnear _ (hN t (hsub ht))).2.2.1, hball t ht⟩)
    (fun t ht => (hdγ t (hsub ht)).1.mono hsub) (fun t ht => (hdγ t (hsub ht)).2.mono hsub)
  -- the shifted chord on `[-T, T]`
  set T := t₁ / 2 with hT
  have hT0 : 0 < T := by positivity
  have hmaps : MapsTo (fun w => T + w) (Icc (-T) T) (Icc 0 t₁) := fun w hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  refine ⟨fun s => γ (T + s), fun s => γ' (T + s),
    fun s => gamma g (γ (T + s)) (γ' (T + s)), T, ⟨hT0, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht w => gamma_ode hco hgd hD _ _ w, fun t ht => ?_⟩, ?_, ?_, ?_,
      fun t ht => ?_⟩
  · exact ⟨(hnear _ (hN _ (hsub (hmaps ht)))).2.2.1, hball _ (hmaps ht)⟩
  · exact hasDerivWithinAt_comp_const_add ((hdγ _ (hsub (hmaps ht))).1.mono hsub) hmaps
  · exact hasDerivWithinAt_comp_const_add ((hdγ _ (hsub (hmaps ht))).2.mono hsub) hmaps
  · rw [hspeed _ (hmaps ht), hγ0, hγ'0, hvunit]
  · simp only [add_neg_cancel, hγ0]
  · change ‖γ (T + T)‖ = R
    rw [show T + T = t₁ by rw [hT]; ring]
    have h2 : ‖γ t₁‖ ^ 2 = R ^ 2 := hft₁
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 h2
  · linarith
  · exact ⟨(hnear _ (hN _ (hsub (hmaps ht)))).2.2.2.1, (hnear _ (hN _ (hsub (hmaps ht)))).2.2.2.2⟩

/-- **A1a-2, smooth form** (`ContDiff ℝ ∞ g`, the smoothness of the `BR-NL` end theorem). -/
theorem exists_short_chord_near_tangent_smooth {r₀ R : ℝ} (hrR : r₀ < R) (hR : 0 < R)
    (hg : ContDiff ℝ ∞ g) (hco : PointwiseCoercive g) (hsym : IsSymmForm g)
    (hD : IsDerivField g Dg) (hconv : BoundaryStrictlyConvex g Dg R)
    {p u : 𝔼} (hp : ‖p‖ = R) (hpu : inner ℝ p u = 0) (hu : g p u u = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T ∧
      γ (-T) = p ∧ ‖γ T‖ = R ∧ T < ε ∧
      ∀ t ∈ Icc (-T) T, ‖γ t - p‖ < ε ∧ ‖γ' t - u‖ < ε :=
  exists_short_chord_near_tangent hrR hR (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hco hsym hD hconv
    hp hpu hu hε


/-! ## Coercivity on the closed ball only (review J1)

The consumers know `g` positive definite only on the closed ball (`IsMetricOnBall`). Then `g` is
uniformly coercive on a slightly larger open ball; blending it with the Euclidean metric outside
gives a metric `g̃`, pointwise coercive on `ℝ³`, equal to `g` near the closed ball. Chords of `g̃`
stay in the ball, where they are chords of `g`. -/

/-- The true derivative field of a differentiable form. -/
lemma hasFDerivAt_metricD {G : Form3D} (hgd : Differentiable ℝ G) (x a b : 𝔼) :
    HasFDerivAt (fun y => G y a b) (metricD G x a b) x := by
  have hg' : HasFDerivAt G (fderiv ℝ G x) x := (hgd x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => G y a)
      ((ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ) a).comp (fderiv ℝ G x)) x :=
    (ContinuousLinearMap.apply ℝ (𝔼 →L[ℝ] ℝ) a).hasFDerivAt.comp x hg'
  exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2

/-- A continuous form positive definite on the closed ball `‖z‖ ≤ R` is uniformly coercive on a
larger open ball `‖z‖ < R + δ`. -/
theorem exists_coercive_collar {R : ℝ} (hR : 0 ≤ R) (hg : Continuous g)
    (hpos : ∀ z : 𝔼, ‖z‖ ≤ R → ∀ v : 𝔼, v ≠ 0 → 0 < g z v v) :
    ∃ δ > 0, ∃ c > 0, ∀ z : 𝔼, ‖z‖ < R + δ → ∀ v : 𝔼, c * ‖v‖ ^ 2 ≤ g z v v := by
  set S : Set (𝔼 × 𝔼) := Metric.closedBall (0 : 𝔼) R ×ˢ Metric.sphere (0 : 𝔼) 1 with hSdef
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hF : Continuous fun q : 𝔼 × 𝔼 => g q.1 q.2 q.2 :=
    ((hg.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨e₀, he₀⟩ : ∃ e : 𝔼, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : S.Nonempty := ⟨(0, e₀), by simp [hSdef, hR, he₀]⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne hF.continuousOn
  have hq₀1 : ‖q₀.2‖ = 1 := by simpa using hq₀.2
  have hF0 : 0 < g q₀.1 q₀.2 q₀.2 :=
    hpos _ (by simpa using hq₀.1) _ (by rw [← norm_ne_zero_iff, hq₀1]; exact one_ne_zero)
  set c := g q₀.1 q₀.2 q₀.2 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hU : IsOpen {q : 𝔼 × 𝔼 | c < g q.1 q.2 q.2} := isOpen_lt continuous_const hF
  have hSU : S ⊆ {q : 𝔼 × 𝔼 | c < g q.1 q.2 q.2} := fun q hq => by
    have := hmin hq; simp only [mem_ofPred_eq] at this ⊢; linarith
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_thickening_subset_open hU hSU
  refine ⟨δ, hδ, c, hc0, fun z hz v => ?_⟩
  have hunit : ∀ w : 𝔼, ‖w‖ = 1 → c < g z w w := by
    intro w hw
    have hzb : z ∈ Metric.thickening δ (Metric.closedBall (0 : 𝔼) R) := by
      rw [thickening_closedBall hδ hR]; simpa [add_comm] using hz
    obtain ⟨z', hz', hd⟩ := Metric.mem_thickening_iff.1 hzb
    have hmem : (z, w) ∈ Metric.thickening δ S := Metric.mem_thickening_iff.2
      ⟨(z', w), ⟨hz', by simpa using hw⟩, by rw [Prod.dist_eq, dist_self]; simpa using hd⟩
    exact hsub hmem
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := hunit (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  have e : g z v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * g z v v)) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h1.le (by positivity) |>.trans_eq' (by ring)

/-- The blend `χ g + (1 - χ) ⟪·,·⟫` with a bump `χ` equal to `1` near the closed ball. -/
def blendBall (χ : ContDiffBump (0 : 𝔼)) (g : Form3D) : Form3D :=
  fun z => χ z • g z + (1 - χ z) • euclid3D 0

lemma blendBall_apply (χ : ContDiffBump (0 : 𝔼)) (z a b : 𝔼) :
    blendBall χ g z a b = χ z * g z a b + (1 - χ z) * inner ℝ a b := by
  simp only [blendBall, euclid3D, add_apply, smul_apply, smul_eq_mul]
  rfl

lemma blendBall_eq {χ : ContDiffBump (0 : 𝔼)} {z : 𝔼} (hz : ‖z‖ ≤ χ.rIn) :
    blendBall χ g z = g z := by
  rw [blendBall, χ.one_of_mem_closedBall (by simpa using hz)]; simp

/-- **Short chords from coercivity on the closed ball only** (`IsMetricOnBall`). -/
theorem exists_short_chord_near_tangent_ball {r₀ R : ℝ} (hrR : r₀ < R) (hR : 0 < R)
    (hg : ContDiff ℝ 2 g) (hmet : IsMetricOnBall g R)
    (hD : IsDerivField g Dg) (hconv : BoundaryStrictlyConvex g Dg R)
    {p u : 𝔼} (hp : ‖p‖ = R) (hpu : inner ℝ p u = 0) (hu : g p u u = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T ∧
      γ (-T) = p ∧ ‖γ T‖ = R ∧ T < ε ∧
      ∀ t ∈ Icc (-T) T, ‖γ t - p‖ < ε ∧ ‖γ' t - u‖ < ε := by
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
  have hGs : IsSymmForm G := fun z a b => by
    rw [hGdef, blendBall_apply, blendBall_apply, hsym z a b, real_inner_comm]
  have hGd : Differentiable ℝ G := hGc.differentiable (by norm_num)
  let DG : DForm3D := fun x => if ‖x‖ < R + δ / 4 then Dg x else metricD G x
  have hDGeq : ∀ x : 𝔼, ‖x‖ < R + δ / 4 → DG x = Dg x := fun x hx => by simp only [DG, hx, ite_true]
  have hGD : IsDerivField G DG := by
    intro x a b
    by_cases hx : ‖x‖ < R + δ / 4
    · rw [hDGeq x hx]
      refine (hD x a b).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : 𝔼 | ‖y‖ < R + δ / 4} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [hGeq y (le_of_lt hy)]
    · have e : DG x = metricD G x := by simp only [DG, hx, ite_false]
      rw [e]; exact hasFDerivAt_metricD hGd x a b
  have hin : ∀ z : 𝔼, ‖z‖ ≤ R → ‖z‖ < R + δ / 4 := fun z hz => by linarith
  have hGconv : BoundaryStrictlyConvex G DG R := by
    intro z v a hz hzv hv ha
    rw [hGeq z (by linarith)] at hv ha
    simp only [koszulForm, hDGeq z (hin z hz.le)] at ha
    exact hconv z v a hz hzv hv (fun w => by simpa only [koszulForm] using ha w)
  obtain ⟨γ, γ', γ'', T, hγ, h1, h2, h3, h4⟩ := exists_short_chord_near_tangent hrR hR hGc
    hGco hGs hGD hGconv hp hpu (by rw [hGeq p (by linarith)]; exact hu) hε
  have hb : ∀ t ∈ Icc (-T) T, ‖γ t‖ ≤ R := fun t ht => (hγ.in_shell t ht).2
  refine ⟨γ, γ', γ'', T, ⟨hγ.hτ, hγ.in_shell, hγ.hasDeriv_γ, hγ.hasDeriv_γ', fun t ht w => ?_,
    fun t ht => ?_⟩, h1, h2, h3, h4⟩
  · have := hγ.ode t ht w
    rwa [hGeq _ (by linarith [hb t ht]), koszulForm, hDGeq _ (hin _ (hb t ht))] at this
  · have := hγ.unit t ht
    rwa [hGeq _ (by linarith [hb t ht])] at this

/-- **The `ShortChords` corollary**, stated VERBATIM as the body of `ShortChords g₁ Dg₁ r₀ R` of
`LensBoundaryDetermination3D` (atlas-lean draft #1735), so that `ShortChords g Dg r₀ R` is
discharged by `shortChords_of_convex …` (definitional unfolding). -/
theorem shortChords_of_convex {r₀ R : ℝ} (hrR : r₀ < R) (hR : 0 < R)
    (hg : ContDiff ℝ ∞ g) (hmet : IsMetricOnBall g R)
    (hD : IsDerivField g Dg) (hconv : BoundaryStrictlyConvex g Dg R) :
    ∀ z u : 𝔼, ‖z‖ = R → inner ℝ u z = 0 → g z u u = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T ∧
        ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧ ‖γ (-T) - z‖ < ε ∧ ‖γ' (-T) - u‖ < ε ∧ T < ε := by
  intro z u hz huz hu ε hε
  obtain ⟨γ, γ', γ'', T, hγ, h0, h1, hT, hclose⟩ := exists_short_chord_near_tangent_ball
    hrR hR (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hmet hD hconv hz
    (by rw [real_inner_comm]; exact huz) hu hε
  have hmem : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith [hγ.hτ]⟩
  exact ⟨γ, γ', γ'', T, hγ, by rw [h0, hz], h1, by rw [h0, sub_self, norm_zero]; exact hε,
    (hclose _ hmem).2, hT⟩

end MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
