/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# The `h`-rescaled Carleman phase along a curved geodesic (BR-11h, phase piece)

The Carleman weight of a lens cap is `e^{D/h}` with the depth
`D(y) = (‖y + c‖² - ρ²) / 2` (`depth`; for the cap `lensCap x₀ d r η` take `c = d • x₀` and
`ρ = (1 + d) r - η`, which is `capDepth`). Along a ray `y(t)` launched at `z` the conjugated normal
operator sees `e^{-(D(y(t)) - D(z))/h}`. This file computes that phase at the scale `t = √h τ` used
by the frozen model `launchOp` (`BasePointCutoffFrozenEllipticity3D`).

`D` is a quadratic polynomial, so for any curve `y(t) = z + t v + t² G(t)` (the Taylor form of a
geodesic, `GeodesicExpMapKernelSplit3D.geodesic_taylor`) the change of depth is a polynomial in
`t` with coefficients in `G(t)` (`depth_taylor`). With the launch slope `l = ⟪z + c, v⟫ / √h` and
the bend `α = ⟪z + c, G(0)⟫ + ‖v‖² / 2` (half the second derivative of `t ↦ D(y(t))` at `0`):

`(D(y(√h τ)) - D(z)) / h = l τ + α τ² + √h R`, exactly (`depth_scaled`).

## Main results

* `depth_taylor`, `depth_scaled`: the exact expansion, and the remainder `phaseRem`.
* `abs_phaseRem_le`: `|R| ≤ (‖z + c‖ L + ‖v‖ B + t₁ B² / 2) |τ|³` when `‖G(t) - G(0)‖ ≤ L |t|`,
  `‖G(t)‖ ≤ B` and `√h |τ| ≤ t₁`.
* The leading term `l τ + α τ²` is the depth coordinate of the frozen curve `bentCurve` of
  `BasePointCutoffFrozenEllipticity3D` and the exponent of `launchOp`; that identity (`simp`) is
  left to the follow-up, which imports both. `sq_launchSlope_le_iff`: the launch constraint
  `⟪z + c, v⟫² ≤ S² h` of the cap form is `l² ≤ S²`, the variable of the frozen cut-off.
* `IsGeodesicFamily.exists_scaled_phase_bound` (**headline**): for a `C³` metric and a compact set
  of launches `Q ⊆ P` and `t₁ < T`, one constant `K` gives, for every `h > 0` and `√h |τ| ≤ t₁`,
  `|(D(γ_q(√h τ)) - D(q.1)) / h - (l τ + α(q) τ²)| ≤ K √h |τ|³`.
* `IsGeodesicFamily.exists_bend_lipschitz`, `exists_bend_box_le`: the bend `α(q)` is Lipschitz near
  each launch, so across a box of radius `M √h` in the base point it moves by at most `L M √h`.

## Not in this file (released, see `herglotz-d1/br11h/OPEN_CHECK.md`)

* The whole curve in scaled coordinates (tangential part over `√h`), the tangent frame `A(z)`, and
  the parametrisation of unit launches `w ∈ S²` by angle and slope. Two links to the `α` of
  `BasePointCutoffFrozenEllipticity3D` belong here too: (1) that `α = α(θ)` sees the direction
  only, while `bend` sees all of `v`, including the slope part `⟪z + c, v⟫ = l √h`, so its
  `O(S √h)` variation in the slope must be stated (`exists_bend_lipschitz` gives it, but
  `exists_bend_box_le` fixes `v`); (2) `BendBounds` needs `α ≥ α₀ > 0`, which for a curved metric is
  the convexity of the cap (`capDepth_ge` of #1538 under its convexity hypothesis), not wired here.
* The `τ`-tail `√h |τ| > t₁`: `launchOp` integrates over all of `ℝ`, the bounds here stop at `t₁`.
* An `rfl` lemma `capDepth x₀ d r η = depth (d • x₀) ((1 + d) r - η)` once
  `UVLensCapArtificialBoundary3D` can be imported here.
* The operator statement `K_curved = launchOp + O(M √h)` (with the tail above), which needs the
  curved ray form as a kernel (the change of variables released by
  `GeodesicKernelDiagonalSplit3D`).
* Derivative bounds on the remainder `R`; only `|R|` is bounded here.

## References

No mathematical novelty is claimed.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120 (arXiv:1210.2084), Section 3.
* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307, Section 3: slopes at scale `√h`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D

open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The exact expansion, for any curve in Taylor form -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The depth `(‖y + c‖² - ρ²) / 2` above the sphere of radius `ρ` about `-c`. For a lens cap this
is `capDepth x₀ d r η` with `c = d • x₀`, `ρ = (1 + d) r - η`. -/
def depth (c : V) (ρ : ℝ) (y : V) : ℝ := (‖y + c‖ ^ 2 - ρ ^ 2) / 2

/-- The launch slope at scale `√h`: `l = ⟪z + c, v⟫ / √h`. -/
def launchSlope (h : ℝ) (c z v : V) : ℝ := ⟪z + c, v⟫ / √h

/-- The bend `α = ⟪z + c, G₀⟫ + ‖v‖² / 2`, with `G₀ = G(0)` the Taylor coefficient at time `0`. -/
def bend (c z v G₀ : V) : ℝ := ⟪z + c, G₀⟫ + ‖v‖ ^ 2 / 2

/-- The phase remainder `R = τ² ⟪z + c, G - G₀⟫ / √h + τ³ ⟪v, G⟫ + √h τ⁴ ‖G‖² / 2`. -/
def phaseRem (h : ℝ) (c z v G G₀ : V) (τ : ℝ) : ℝ :=
  τ ^ 2 * ⟪z + c, G - G₀⟫ / √h + τ ^ 3 * ⟪v, G⟫ + √h * τ ^ 4 * ‖G‖ ^ 2 / 2

/-- **The change of depth along a curve in Taylor form is a polynomial in `t`.** -/
theorem depth_taylor (c : V) (ρ : ℝ) (z v G : V) (t : ℝ) :
    depth c ρ (z + t • v + t ^ 2 • G) - depth c ρ z =
      t * ⟪z + c, v⟫ + t ^ 2 * (⟪z + c, G⟫ + ‖v‖ ^ 2 / 2) + t ^ 3 * ⟪v, G⟫ +
        t ^ 4 * ‖G‖ ^ 2 / 2 := by
  have e : z + t • v + t ^ 2 • G + c = (z + c) + (t • v + t ^ 2 • G) := by abel
  have hw : ‖t • v + t ^ 2 • G‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 + 2 * t ^ 3 * ⟪v, G⟫ + t ^ 4 * ‖G‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_pow, sq_abs]
    simp only [RCLike.conj_to_real]
    ring
  unfold depth
  rw [e, norm_add_sq_real, hw, inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- **The phase at scale `√h`.** With `t = √h τ`, the change of depth over `h` is
`l τ + α τ² + √h R`, exactly; here `G` is the Taylor coefficient at time `√h τ` and `G₀` the one at
time `0`. -/
theorem depth_scaled {h : ℝ} (hh : 0 < h) (c : V) (ρ : ℝ) (z v G G₀ : V) (τ : ℝ) :
    (depth c ρ (z + (√h * τ) • v + (√h * τ) ^ 2 • G) - depth c ρ z) / h =
      launchSlope h c z v * τ + bend c z v G₀ * τ ^ 2 + √h * phaseRem h c z v G G₀ τ := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h2 : √h ^ 2 = h := Real.sq_sqrt hh.le
  rw [depth_taylor]
  unfold launchSlope bend phaseRem
  rw [inner_sub_right]
  set s := √h with hs_def
  clear_value s
  subst h2
  field_simp
  ring

/-- **The remainder is `O(|τ|³)`** while `√h |τ| ≤ t₁`, given a Lipschitz bound on `G` in time
and a bound on `G`. -/
theorem abs_phaseRem_le {h : ℝ} (hh : 0 < h) {c z v G G₀ : V} {τ L B t₁ : ℝ}
    (hL : ‖G - G₀‖ ≤ L * (√h * |τ|)) (hG : ‖G‖ ≤ B) (ht : √h * |τ| ≤ t₁) :
    |phaseRem h c z v G G₀ τ| ≤ (‖z + c‖ * L + ‖v‖ * B + t₁ * B ^ 2 / 2) * |τ| ^ 3 := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hτ : 0 ≤ |τ| := abs_nonneg τ
  have h1 : |τ ^ 2 * ⟪z + c, G - G₀⟫ / √h| ≤ ‖z + c‖ * L * |τ| ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_pow, div_le_iff₀ hs]
    calc |τ| ^ 2 * |⟪z + c, G - G₀⟫| ≤ |τ| ^ 2 * (‖z + c‖ * (L * (√h * |τ|))) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
      _ = ‖z + c‖ * L * |τ| ^ 3 * √h := by ring
  have h2 : |τ ^ 3 * ⟪v, G⟫| ≤ ‖v‖ * B * |τ| ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |τ| ^ 3 * |⟪v, G⟫| ≤ |τ| ^ 3 * (‖v‖ * B) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
      _ = ‖v‖ * B * |τ| ^ 3 := by ring
  have h3 : |√h * τ ^ 4 * ‖G‖ ^ 2 / 2| ≤ t₁ * B ^ 2 / 2 * |τ| ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hs, abs_pow, abs_pow, abs_norm, abs_two]
    have hG2 : ‖G‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
    have ht₁ : 0 ≤ t₁ := (mul_nonneg hs.le hτ).trans ht
    calc √h * |τ| ^ 4 * ‖G‖ ^ 2 / 2 = (√h * |τ|) * |τ| ^ 3 * ‖G‖ ^ 2 / 2 := by ring
      _ ≤ t₁ * |τ| ^ 3 * B ^ 2 / 2 := by gcongr
      _ = t₁ * B ^ 2 / 2 * |τ| ^ 3 := by ring
  unfold phaseRem
  calc _ ≤ |τ ^ 2 * ⟪z + c, G - G₀⟫ / √h| + |τ ^ 3 * ⟪v, G⟫| + |√h * τ ^ 4 * ‖G‖ ^ 2 / 2| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- The launch constraint of the cap form, `⟪z + c, v⟫² ≤ S² h`, is `l² ≤ S²`. -/
theorem sq_launchSlope_le_iff {h : ℝ} (hh : 0 < h) (c z v : V) (S : ℝ) :
    launchSlope h c z v ^ 2 ≤ S ^ 2 ↔ ⟪z + c, v⟫ ^ 2 ≤ S ^ 2 * h := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  rw [launchSlope, div_pow, Real.sq_sqrt hh.le, div_le_iff₀ hh]

end Algebra

/-! ## Geodesic families -/

section Geodesic

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

namespace IsGeodesicFamily

variable (hF : IsGeodesicFamily g W C S δ T φ P)
include hF

/-- The Taylor coefficient `G` is `C²` in `(launch, time)`. -/
theorem contDiffOn_G :
    ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => geodesicG g φ z.1 z.2) (P ×ˢ Ioo (-T) T) :=
  contDiffOn_geodesicG hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C hF.C_subset hF.δ_pos
    hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem

/-- On a compact launch set and a closed time interval inside `(-T, T)`, `G` is bounded and
Lipschitz in time. -/
theorem exists_G_bounds {Q : Set (E3 × E3)} (hQ : IsCompact Q) (hQP : Q ⊆ P) {t₁ : ℝ}
    (ht₁ : t₁ < T) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ ∀ q ∈ Q, ∀ t ∈ Icc (-t₁) t₁,
      ‖geodesicG g φ q t - geodesicG g φ q 0‖ ≤ L * |t| ∧ ‖geodesicG g φ q t‖ ≤ B := by
  set F : (E3 × E3) × ℝ → E3 := fun z => geodesicG g φ z.1 z.2
  have hU : IsOpen (P ×ˢ Ioo (-T) T) := hF.isOpen_P.prod isOpen_Ioo
  have hF2 := (IsGeodesicFamily.contDiffOn_G hF)
  have hK : IsCompact (Q ×ˢ Icc (-t₁) t₁) := hQ.prod isCompact_Icc
  have hKU : Q ×ˢ Icc (-t₁) t₁ ⊆ P ×ˢ Ioo (-T) T := by
    intro z hz
    exact ⟨hQP hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hF2.continuousOn.mono hKU)
  have hdc : ContinuousOn (fun z => fderiv ℝ F z) (P ×ˢ Ioo (-T) T) :=
    hF2.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn (hdc.mono hKU)
  refine ⟨max L₀ 0, max B₀ 0, le_max_right _ _, le_max_right _ _, fun q hq t ht => ⟨?_, ?_⟩⟩
  · have hderiv : ∀ s ∈ Icc (-t₁) t₁, HasDerivWithinAt (fun s => F (q, s))
        (fderiv ℝ F (q, s) (0, 1)) (Icc (-t₁) t₁) s := by
      intro s hs
      have hd : DifferentiableAt ℝ F (q, s) :=
        (hF2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hKU ⟨hq, hs⟩))
      have hl : HasDerivAt (fun s : ℝ => ((q, s) : (E3 × E3) × ℝ)) (0, 1) s :=
        (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
      exact (hd.hasFDerivAt.comp_hasDerivAt s hl).hasDerivWithinAt
    have hbound : ∀ s ∈ Icc (-t₁) t₁, ‖fderiv ℝ F (q, s) (0, 1)‖ ≤ max L₀ 0 := by
      intro s hs
      calc ‖fderiv ℝ F (q, s) (0, 1)‖ ≤ ‖fderiv ℝ F (q, s)‖ * ‖((0, 1) : (E3 × E3) × ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ max L₀ 0 * 1 := by
            gcongr
            · exact (hL₀ _ ⟨hq, hs⟩).trans (le_max_left _ _)
            · simp
        _ = max L₀ 0 := mul_one _
    have h0 : (0 : ℝ) ∈ Icc (-t₁) t₁ := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have := (convex_Icc (-t₁) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound h0 ht
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this
  · have hb := hB₀ (q, t) ⟨hq, ht⟩
    simp only at hb
    exact hb.trans (le_max_left _ _)

/-- **Headline: the `h`-rescaled phase along the geodesics of a `C³` metric.** For a compact set
`Q ⊆ P` of launches and `t₁ < T` there is one constant `K` such that for every `h > 0`, every launch
`q = (z, v) ∈ Q` and every `τ` with `√h |τ| ≤ t₁`,
`|(D(γ_q(√h τ)) - D(z)) / h - (l τ + α(q) τ²)| ≤ K √h |τ|³`,
with `l = ⟪z + c, v⟫ / √h` and `α(q) = ⟪z + c, G(q, 0)⟫ + ‖v‖² / 2`. -/
theorem exists_scaled_phase_bound (c : E3) (ρ : ℝ) {Q : Set (E3 × E3)} (hQ : IsCompact Q)
    (hQP : Q ⊆ P) {t₁ : ℝ} (ht₁ : t₁ < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ Q, ∀ h : ℝ, 0 < h → ∀ τ : ℝ, √h * |τ| ≤ t₁ →
      |(depth c ρ (φ q (√h * τ)).1 - depth c ρ q.1) / h -
          (launchSlope h c q.1 q.2 * τ + bend c q.1 q.2 (geodesicG g φ q 0) * τ ^ 2)| ≤
        K * √h * |τ| ^ 3 := by
  obtain ⟨L, B, hL, hB, hG⟩ := (IsGeodesicFamily.exists_G_bounds hF) hQ hQP ht₁
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  set R' := max R 0
  have ht₁0 : ∀ h τ : ℝ, 0 < h → √h * |τ| ≤ t₁ → 0 ≤ t₁ := fun h τ hh ht =>
    (mul_nonneg (Real.sqrt_nonneg h) (abs_nonneg τ)).trans ht
  refine ⟨(R' + ‖c‖) * L + R' * B + max t₁ 0 * B ^ 2 / 2, by positivity, ?_⟩
  intro q hq h hh τ ht
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have htI : √h * τ ∈ Icc (-t₁) t₁ := by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hs]; exact ht
  have htT : √h * τ ∈ Ioo (-T) T := ⟨by linarith [htI.1], by linarith [htI.2]⟩
  obtain ⟨hGL, hGB⟩ := hG q hq _ htI
  have htay := geodesic_taylor hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C hF.C_subset
    hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem (hQP hq) htT
  rw [htay, depth_scaled hh c ρ q.1 q.2 _ (geodesicG g φ q 0) τ, add_sub_cancel_left, abs_mul,
    abs_of_pos hs]
  have hq1 : ‖q.1‖ ≤ R' := (norm_fst_le q).trans ((hR q hq).trans (le_max_left _ _))
  have hq2 : ‖q.2‖ ≤ R' := (norm_snd_le q).trans ((hR q hq).trans (le_max_left _ _))
  have hL' : ‖geodesicG g φ q (√h * τ) - geodesicG g φ q 0‖ ≤ L * (√h * |τ|) := by
    have e : |√h * τ| = √h * |τ| := by rw [abs_mul, abs_of_pos hs]
    rw [e] at hGL; exact hGL
  have hrem := abs_phaseRem_le (c := c) (z := q.1) (v := q.2) hh hL' hGB ht
  have hzc : ‖q.1 + c‖ ≤ R' + ‖c‖ := (norm_add_le _ _).trans (by linarith)
  have hτ3 : 0 ≤ |τ| ^ 3 := by positivity
  have hcoef : ‖q.1 + c‖ * L + ‖q.2‖ * B + t₁ * B ^ 2 / 2 ≤
      (R' + ‖c‖) * L + R' * B + max t₁ 0 * B ^ 2 / 2 := by
    gcongr
    exact le_max_left _ _
  calc √h * |phaseRem h c q.1 q.2 (geodesicG g φ q (√h * τ)) (geodesicG g φ q 0) τ|
      ≤ √h * ((‖q.1 + c‖ * L + ‖q.2‖ * B + t₁ * B ^ 2 / 2) * |τ| ^ 3) := by gcongr
    _ ≤ √h * (((R' + ‖c‖) * L + R' * B + max t₁ 0 * B ^ 2 / 2) * |τ| ^ 3) := by gcongr
    _ = _ := by ring

/-- The bend `α(q) = ⟪q.1 + c, G(q, 0)⟫ + ‖q.2‖² / 2` is `C¹` on the launch set `P`. -/
theorem contDiffOn_bend (c : E3) :
    ContDiffOn ℝ 1 (fun q : E3 × E3 => bend c q.1 q.2 (geodesicG g φ q 0)) P := by
  have h0 : ContDiffOn ℝ 2 (fun q : E3 × E3 => geodesicG g φ q 0) P := by
    have hl : ContDiffOn ℝ 2 (fun q : E3 × E3 => ((q, (0 : ℝ)) : (E3 × E3) × ℝ)) P :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have hm : MapsTo (fun q : E3 × E3 => ((q, (0 : ℝ)) : (E3 × E3) × ℝ)) P (P ×ˢ Ioo (-T) T) :=
      fun q hq => ⟨hq, by constructor <;> linarith [hF.one_lt]⟩
    have hc := (IsGeodesicFamily.contDiffOn_G hF).comp hl hm
    simp only [Function.comp_def] at hc
    exact hc
  have ha : ContDiffOn ℝ 1 (fun q : E3 × E3 => q.1 + c) P :=
    (contDiff_fst.add contDiff_const).contDiffOn
  have hb : ContDiffOn ℝ 1 (fun q : E3 × E3 => ‖q.2‖ ^ 2 / 2) P :=
    ((contDiff_snd.norm_sq ℝ).div_const _).contDiffOn
  exact (ha.inner ℝ (h0.of_le (by norm_num))).add hb

/-- **The bend is Lipschitz near each launch.** -/
theorem exists_bend_lipschitz (c : E3) {q₀ : E3 × E3} (hq₀ : q₀ ∈ P) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ q ∈ closedBall q₀ r, ∀ q' ∈ closedBall q₀ r,
      |bend c q.1 q.2 (geodesicG g φ q 0) - bend c q'.1 q'.2 (geodesicG g φ q' 0)| ≤
        L * ‖q - q'‖ := by
  set α : E3 × E3 → ℝ := fun q => bend c q.1 q.2 (geodesicG g φ q 0)
  obtain ⟨r, hr, hrP⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hF.isOpen_P.mem_nhds hq₀)
  have hα := (IsGeodesicFamily.contDiffOn_bend hF) c
  have hdc : ContinuousOn (fun q => fderiv ℝ α q) P :=
    hα.continuousOn_fderiv_of_isOpen hF.isOpen_P le_rfl
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall q₀ r).exists_bound_of_continuousOn (hdc.mono hrP)
  refine ⟨r, max L₀ 0, hr, le_max_right _ _, fun q hq q' hq' => ?_⟩
  have hd : ∀ x ∈ closedBall q₀ r, HasFDerivWithinAt α (fderiv ℝ α x) (closedBall q₀ r) x :=
    fun x hx => ((hα.differentiableOn (by norm_num)).differentiableAt
      (hF.isOpen_P.mem_nhds (hrP hx))).hasFDerivAt.hasFDerivWithinAt
  have hb : ∀ x ∈ closedBall q₀ r, ‖fderiv ℝ α x‖ ≤ max L₀ 0 :=
    fun x hx => (hL₀ x hx).trans (le_max_left _ _)
  have := (convex_closedBall q₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hq' hq
  simpa [α, Real.norm_eq_abs] using this

/-- **The bend across a box of radius `M √h`.** Moving the base point by at most `M √h`, with the
velocity fixed, moves the bend by at most `L M √h`. -/
theorem exists_bend_box_le (c : E3) {q₀ : E3 × E3} (hq₀ : q₀ ∈ P) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ (M h : ℝ) (z : E3), (z, q₀.2) ∈ closedBall q₀ r →
      ‖z - q₀.1‖ ≤ M * √h →
        |bend c z q₀.2 (geodesicG g φ (z, q₀.2) 0) - bend c q₀.1 q₀.2 (geodesicG g φ q₀ 0)| ≤
          L * M * √h := by
  obtain ⟨r, L, hr, hL, hlip⟩ := (IsGeodesicFamily.exists_bend_lipschitz hF) c hq₀
  refine ⟨r, L, hr, hL, fun M h z hz hM => ?_⟩
  have := hlip _ hz q₀ (mem_closedBall_self hr.le)
  have hn : ‖(z, q₀.2) - q₀‖ = ‖z - q₀.1‖ := by
    rw [Prod.norm_def]; simp
  rw [hn] at this
  calc _ ≤ L * ‖z - q₀.1‖ := this
    _ ≤ L * (M * √h) := by gcongr
    _ = L * M * √h := by ring

end IsGeodesicFamily

end Geodesic

end MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D
