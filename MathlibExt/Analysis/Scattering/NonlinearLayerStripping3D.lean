/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Order.Compact

/-!
# The nonlinear layer-by-layer loop for boundary rigidity (board job `BR-NL-3`)

The global step of nonlinear boundary rigidity on an outer shell `r₀ ≤ ‖z‖ ≤ R`: a LOCAL theorem
near each sphere `S_r` produces a diffeomorphism `ψ` fixing `‖z‖ ≥ r` that makes the
carried-forward metric agree with `g₁` a little further in. This file composes finitely many such
diffeomorphisms into one diffeomorphism `Ψ`, fixing `‖z‖ ≥ R`, with `Ψ^* g₂ = g₁` on the whole
shell. It is the nonlinear partner of the linear layer stripping of `TensorLayerStripping3D` and
`OuterShellLocalToGlobalLayerPeeling3D`, and is written for any real normed space.

## The statement, and why it is stated this way

* The local step is applied to the CARRIED-FORWARD metric `G = Ψ_j^* g₂`, not to `g₂`: after the
  first diffeomorphism the next layer's problem is about `ψ₁^* g₂`. So the step is a hypothesis
  on every metric `G` of a class `𝒢` that already agrees with `g₁` on `[r, R]`, and it must return
  `ψ^* G ∈ 𝒢`. The class carries everything the local theorem needs (same boundary data, the
  bounds it uses); closing it under the step is part of the hypothesis. In the application the
  class is diffeomorphism-invariant data (lens data, intrinsic bounds), so this closure is where
  the work goes, and a bound on the `C^k` norm of `Ψ_j` is never needed.
* The step depth `δ > 0` is uniform over all radii `r ∈ (r₀, R]` and all `G ∈ 𝒢`.
  `layer_stripping_loop_of_continuous_depth` reduces a depth `δ(r)` that is continuous and positive
  on `[r₀, R]` to this case; the test file shows that a depth that is positive on `(r₀, R]` but
  tends to `0` at `r₀` does not suffice.
* The step only has to produce agreement on the new layer `[max r₀ (r - δ), r]`; agreement on
  `[r, R]` is kept automatically, because `ψ = id` on `‖z‖ ≥ r` forces `Dψ = id` there, sphere
  `S_r` included (`fderiv_eq_id_of_fix`).

## Main results

* `pull`: the pullback `(ψ^* g)(x)(u, w) = g (ψ x) (Dψ x u) (Dψ x w)`, with `Dψ = fderiv ℝ ψ`.
* `pull_comp`: `(Ψ ∘ ψ)^* g = ψ^* (Ψ^* g)`.
* `LayerDiffeo E n r`: a `C^n` diffeomorphism of `E` (homeomorphism, `C^n` both ways) that fixes
  `‖z‖ ≥ r` pointwise; `LayerDiffeo.comp` composes them.
* `layer_stripping_loop`: the loop.
* `layer_stripping_loop_of_continuous_depth`: the same with a continuous positive depth.

## References

No mathematical novelty is claimed: this is the globalisation step of Stefanov, Uhlmann and Vasy,
*Local and global boundary rigidity and the geodesic X-ray transform in the normal gauge*, Ann. of
Math. 194 (2021) 1–95, and of Stefanov–Uhlmann–Vasy, J. Amer. Math. Soc. 29 (2016) 299–332.
-/

set_option autoImplicit false

open Set Filter Topology

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A metric field on `E`: a continuous bilinear form at each point. -/
abbrev MetricField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] ℝ

/-- The closed shell `r₀ ≤ ‖z‖ ≤ R`. -/
def shell (r₀ R : ℝ) : Set E := {z | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- The pullback `(ψ^* g)(x)(u, w) = g (ψ x) (Dψ x u) (Dψ x w)`. -/
def pull (ψ : E → E) (g : MetricField E) : MetricField E :=
  fun x => (g (ψ x)).bilinearComp (fderiv ℝ ψ x) (fderiv ℝ ψ x)

@[simp] theorem pull_apply (ψ : E → E) (g : MetricField E) (x u w : E) :
    pull ψ g x u w = g (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x w) := rfl

theorem pull_id (g : MetricField E) : pull id g = g := by
  funext x; ext u w; simp [fderiv_id]

/-- Pullback along a composition: `(Ψ ∘ ψ)^* g = ψ^* (Ψ^* g)`. -/
theorem pull_comp {Ψ ψ : E → E} (g : MetricField E) (hΨ : Differentiable ℝ Ψ)
    (hψ : Differentiable ℝ ψ) : pull (Ψ ∘ ψ) g = pull ψ (pull Ψ g) := by
  funext x; ext u w
  simp [fderiv_comp x (hΨ (ψ x)) (hψ x)]

/-- A `C¹` map that fixes `‖z‖ ≥ r` (with `r > 0`) has derivative `id` there, on the sphere
`‖z‖ = r` too. -/
theorem fderiv_eq_id_of_fix {ψ : E → E} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hψ : ContDiff ℝ n ψ)
    {r : ℝ} (hr : 0 < r) (hfix : ∀ z, r ≤ ‖z‖ → ψ z = z) {z : E} (hz : r ≤ ‖z‖) :
    fderiv ℝ ψ z = ContinuousLinearMap.id ℝ E := by
  have hopen : ∀ y : E, r < ‖y‖ → fderiv ℝ ψ y = ContinuousLinearMap.id ℝ E := by
    intro y hy
    have h : ψ =ᶠ[𝓝 y] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w hw
      exact hfix w hw.le
    rw [h.fderiv_eq, fderiv_id]
  rcases hz.lt_or_eq with hz | hz
  · exact hopen z hz
  · have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
    have hcont : Continuous (fun x => fderiv ℝ ψ x) := hψ.continuous_fderiv hn0
    have ht : Tendsto (fun t : ℝ => t • z) (𝓝[>] 1) (𝓝 z) := by
      have h1 : Tendsto (fun t : ℝ => t • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ),
        ContinuousLinearMap.id ℝ E = fderiv ℝ ψ (t • z) := by
      filter_upwards [self_mem_nhdsWithin] with t ht1
      have ht1' : (1 : ℝ) < t := ht1
      refine (hopen _ ?_).symm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← hz]
      nlinarith
    exact tendsto_nhds_unique ((hcont.tendsto z).comp ht) (tendsto_const_nhds.congr' hev)

/-- A `C^n` diffeomorphism of `E` (a homeomorphism that is `C^n` both ways) fixing every point
with `‖z‖ ≥ r`. -/
structure LayerDiffeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)
    (r : ℝ) where
  /-- The underlying homeomorphism. -/
  toHomeomorph : E ≃ₜ E
  contDiff : ContDiff ℝ n toHomeomorph
  contDiff_symm : ContDiff ℝ n toHomeomorph.symm
  fix : ∀ z, r ≤ ‖z‖ → toHomeomorph z = z

namespace LayerDiffeo

variable {n : WithTop ℕ∞}

/-- The identity. -/
def refl (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞) (r : ℝ) :
    LayerDiffeo E n r :=
  ⟨Homeomorph.refl E, contDiff_id, contDiff_id, fun _ _ => rfl⟩

@[simp] theorem refl_apply (r : ℝ) (z : E) : (refl E n r).toHomeomorph z = z := rfl

/-- The composition `Ψ ∘ ψ` of a diffeomorphism fixing `‖z‖ ≥ R` with one fixing `‖z‖ ≥ r`,
`r ≤ R`, fixes `‖z‖ ≥ R`. -/
def comp {r R : ℝ} (Ψ : LayerDiffeo E n R) (ψ : LayerDiffeo E n r) (hr : r ≤ R) :
    LayerDiffeo E n R where
  toHomeomorph := ψ.toHomeomorph.trans Ψ.toHomeomorph
  contDiff := by
    have h : ⇑(ψ.toHomeomorph.trans Ψ.toHomeomorph) = Ψ.toHomeomorph ∘ ψ.toHomeomorph :=
      funext fun x => Homeomorph.trans_apply _ _ _
    rw [h]; exact Ψ.contDiff.comp ψ.contDiff
  contDiff_symm := by
    have h : ⇑(ψ.toHomeomorph.trans Ψ.toHomeomorph).symm =
        ψ.toHomeomorph.symm ∘ Ψ.toHomeomorph.symm :=
      funext fun x => Homeomorph.symm_trans_apply _ _ _
    rw [h]; exact ψ.contDiff_symm.comp Ψ.contDiff_symm
  fix z hz := by
    rw [Homeomorph.trans_apply, ψ.fix z (hr.trans hz), Ψ.fix z hz]

theorem comp_apply {r R : ℝ} (Ψ : LayerDiffeo E n R) (ψ : LayerDiffeo E n r) (hr : r ≤ R)
    (z : E) : (Ψ.comp ψ hr).toHomeomorph z = Ψ.toHomeomorph (ψ.toHomeomorph z) :=
  Homeomorph.trans_apply _ _ _

theorem differentiable {r : ℝ} (ψ : LayerDiffeo E n r) (hn : 1 ≤ n) :
    Differentiable ℝ ψ.toHomeomorph :=
  ψ.contDiff.differentiable (by
    intro h; rw [h] at hn; exact absurd hn (by decide))

theorem pull_comp {r R : ℝ} (hn : 1 ≤ n) (Ψ : LayerDiffeo E n R) (ψ : LayerDiffeo E n r)
    (hr : r ≤ R) (g : MetricField E) :
    pull (Ψ.comp ψ hr).toHomeomorph g = pull ψ.toHomeomorph (pull Ψ.toHomeomorph g) := by
  have h : ((Ψ.comp ψ hr).toHomeomorph : E → E) = Ψ.toHomeomorph ∘ ψ.toHomeomorph :=
    funext (comp_apply Ψ ψ hr)
  rw [h, NonlinearLayerStripping3D.pull_comp g (Ψ.differentiable hn) (ψ.differentiable hn)]

/-- Outside `S_r` a `LayerDiffeo` does not change a metric. -/
theorem pull_eq {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) (ψ : LayerDiffeo E n r) (g : MetricField E)
    {z : E} (hz : r ≤ ‖z‖) : pull ψ.toHomeomorph g z = g z := by
  have hd := fderiv_eq_id_of_fix hn ψ.contDiff hr ψ.fix hz
  ext u w
  simp [hd, ψ.fix z hz]

/-- A `LayerDiffeo` fixing `‖z‖ ≥ r` keeps the closed ball `‖z‖ ≤ r`. -/
theorem norm_le_iff {r : ℝ} (ψ : LayerDiffeo E n r) (z : E) :
    ‖ψ.toHomeomorph z‖ ≤ r ↔ ‖z‖ ≤ r := by
  constructor
  · intro h
    by_contra hz
    push Not at hz
    rw [ψ.fix z hz.le] at h
    linarith
  · intro hz
    rcases hz.lt_or_eq with hz | hz
    · by_contra h
      push Not at h
      have h2 := ψ.fix _ h.le
      have h3 : ψ.toHomeomorph z = z := ψ.toHomeomorph.injective h2
      rw [h3] at h
      linarith
    · rw [ψ.fix z hz.ge, hz]

theorem image_closedBall {r : ℝ} (ψ : LayerDiffeo E n r) :
    ψ.toHomeomorph '' Metric.closedBall (0 : E) r = Metric.closedBall 0 r := by
  ext y
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (ψ.norm_le_iff z).2 hz
  · intro hy
    refine ⟨ψ.toHomeomorph.symm y, ?_, ψ.toHomeomorph.apply_symm_apply y⟩
    rw [← ψ.norm_le_iff, ψ.toHomeomorph.apply_symm_apply]
    exact hy

end LayerDiffeo

/-- The FIRST gauge of nonlinear rigidity: a `C^n` map, injective on an open set containing the
closed ball `‖z‖ ≤ R`, fixing the sphere `S_R` POINTWISE and mapping the closed ball onto itself
(Stefanov–Uhlmann–Vasy: "a diffeomorphism fixing `∂M` pointwise"). It is NOT required to be the
identity outside the ball, nor to have derivative `id` on `S_R`: equal boundary data only fix
the sphere pointwise (boundary normal coordinates of the two metrics differ off `S_R`). -/
structure SphereGauge (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : WithTop ℕ∞)
    (R : ℝ) where
  /-- The map. -/
  toFun : E → E
  /-- An open set containing the closed ball, where the map is defined as a diffeomorphism. -/
  source : Set E
  isOpen_source : IsOpen source
  closedBall_subset : Metric.closedBall (0 : E) R ⊆ source
  contDiffOn : ContDiffOn ℝ n toFun source
  injOn : InjOn toFun source
  fix_sphere : ∀ z, ‖z‖ = R → toFun z = z
  image_closedBall : toFun '' Metric.closedBall (0 : E) R = Metric.closedBall 0 R

namespace SphereGauge

variable {n : WithTop ℕ∞} {R : ℝ}

/-- First the layer map `Ψ` (inside the ball), then the first gauge `ψ₀`. -/
def compLayer (ψ₀ : SphereGauge E n R) (Ψ : LayerDiffeo E n R) : SphereGauge E n R where
  toFun := ψ₀.toFun ∘ Ψ.toHomeomorph
  source := Ψ.toHomeomorph ⁻¹' ψ₀.source
  isOpen_source := ψ₀.isOpen_source.preimage Ψ.toHomeomorph.continuous
  closedBall_subset := fun z hz => ψ₀.closedBall_subset (by
    simp only [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    exact (Ψ.norm_le_iff z).2 hz)
  contDiffOn := ψ₀.contDiffOn.comp Ψ.contDiff.contDiffOn fun _ hz => hz
  injOn := fun _ hx _ hy h => Ψ.toHomeomorph.injective (ψ₀.injOn hx hy h)
  fix_sphere := fun z hz => by
    simp only [Function.comp_apply, Ψ.fix z hz.ge, ψ₀.fix_sphere z hz]
  image_closedBall := by
    rw [Set.image_comp, Ψ.image_closedBall, ψ₀.image_closedBall]

theorem compLayer_toFun (ψ₀ : SphereGauge E n R) (Ψ : LayerDiffeo E n R) :
    (ψ₀.compLayer Ψ).toFun = ψ₀.toFun ∘ Ψ.toHomeomorph := rfl

/-- Inside the ball the pullback by `ψ₀ ∘ Ψ` is the pullback by `Ψ` of the pullback by `ψ₀`. -/
theorem pull_compLayer (hn : 1 ≤ n) (ψ₀ : SphereGauge E n R) (Ψ : LayerDiffeo E n R)
    (g : MetricField E) {z : E} (hz : ‖z‖ ≤ R) :
    pull (ψ₀.compLayer Ψ).toFun g z = pull Ψ.toHomeomorph (pull ψ₀.toFun g) z := by
  have hΨz : Ψ.toHomeomorph z ∈ ψ₀.source := ψ₀.closedBall_subset (by
    simp only [Metric.mem_closedBall, dist_zero_right]; exact (Ψ.norm_le_iff z).2 hz)
  have h0 : DifferentiableAt ℝ ψ₀.toFun (Ψ.toHomeomorph z) :=
    (ψ₀.contDiffOn.contDiffAt (ψ₀.isOpen_source.mem_nhds hΨz)).differentiableAt (by
      intro h; rw [h] at hn; exact absurd hn (by decide))
  have h1 : DifferentiableAt ℝ Ψ.toHomeomorph z := Ψ.differentiable hn z
  ext u w
  simp [compLayer_toFun, fderiv_comp z h0 h1]

end SphereGauge

/-- **The nonlinear layer-stripping loop.** Suppose that for every radius `r ∈ (r₀, R]` and every
metric `G` of the class `𝒢` agreeing with `g₁` on `r ≤ ‖z‖ ≤ R` there is a `C^n` diffeomorphism
`ψ` fixing `‖z‖ ≥ r` with `ψ^* G ∈ 𝒢` and `ψ^* G = g₁` on the layer `max r₀ (r - δ) ≤ ‖z‖ ≤ r`,
with one depth `δ > 0` for all `r` and `G`. If `g₂ ∈ 𝒢` agrees with `g₁` on the sphere `S_R`, then
there is ONE `C^n` diffeomorphism `Ψ` fixing `‖z‖ ≥ R` with `Ψ^* g₂ = g₁` on the whole shell (and
`Ψ^* g₂ ∈ 𝒢`). `Ψ` is a composition of at most `⌈(R - r₀) / δ⌉` step diffeomorphisms. -/
theorem layer_stripping_loop {n : WithTop ℕ∞} (hn : 1 ≤ n) {g₁ g₂ : MetricField E}
    {𝒢 : Set (MetricField E)} {r₀ R δ : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R) (hδ : 0 < δ)
    (hg₂ : g₂ ∈ 𝒢) (hbdry : ∀ z : E, ‖z‖ = R → g₂ z = g₁ z)
    (hstep : ∀ r ∈ Ioc r₀ R, ∀ G ∈ 𝒢, (∀ z ∈ shell r R, G z = g₁ z) →
      ∃ ψ : LayerDiffeo E n r, pull ψ.toHomeomorph G ∈ 𝒢 ∧
        ∀ z ∈ shell (max r₀ (r - δ)) r, pull ψ.toHomeomorph G z = g₁ z) :
    ∃ Ψ : LayerDiffeo E n R, pull Ψ.toHomeomorph g₂ ∈ 𝒢 ∧
      ∀ z ∈ shell r₀ R, pull Ψ.toHomeomorph g₂ z = g₁ z := by
  have key : ∀ m : ℕ, ∃ Ψ : LayerDiffeo E n R, pull Ψ.toHomeomorph g₂ ∈ 𝒢 ∧
      ∀ z ∈ shell (max r₀ (R - m * δ)) R, pull Ψ.toHomeomorph g₂ z = g₁ z := by
    intro m
    induction m with
    | zero =>
      have hrefl : pull (LayerDiffeo.refl E n R).toHomeomorph g₂ = g₂ := pull_id g₂
      refine ⟨LayerDiffeo.refl E n R, by rw [hrefl]; exact hg₂, fun z hz => ?_⟩
      rw [hrefl]
      simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hrR] at hz
      exact hbdry z (le_antisymm hz.2 hz.1)
    | succ m ih =>
      obtain ⟨Ψ, hΨ𝒢, hΨ⟩ := ih
      by_cases hr : r₀ < R - m * δ
      · set r := max r₀ (R - m * δ) with hr_def
        have hrr : r = R - m * δ := max_eq_right hr.le
        have hrmem : r ∈ Ioc r₀ R :=
          ⟨hrr ▸ hr, hrr ▸ by have : (0 : ℝ) ≤ m * δ := by positivity
                              linarith⟩
        obtain ⟨ψ, hψ𝒢, hψ⟩ := hstep r hrmem _ hΨ𝒢 hΨ
        refine ⟨Ψ.comp ψ hrmem.2, ?_, ?_⟩
        · rw [LayerDiffeo.pull_comp hn]; exact hψ𝒢
        · intro z hz
          rw [LayerDiffeo.pull_comp hn]
          have hr0 : 0 < r := hr₀.trans_lt hrmem.1
          rcases le_or_gt ‖z‖ r with hzr | hzr
          · refine hψ z ⟨?_, hzr⟩
            have : max r₀ (r - δ) = max r₀ (R - ((m + 1 : ℕ) : ℝ) * δ) := by
              rw [hrr]; push_cast; ring_nf
            rw [this]; exact hz.1
          · rw [LayerDiffeo.pull_eq hn hr0 ψ _ hzr.le]
            exact hΨ z ⟨hzr.le, hz.2⟩
      · refine ⟨Ψ, hΨ𝒢, fun z hz => hΨ z ⟨?_, hz.2⟩⟩
        have h1 : max r₀ (R - m * δ) = r₀ := max_eq_left (not_lt.1 hr)
        have h2 : max r₀ (R - ((m + 1 : ℕ) : ℝ) * δ) = r₀ := by
          apply max_eq_left; push_cast
          have := not_lt.1 hr; nlinarith
        rw [h1]; rw [h2] at hz; exact hz.1
  obtain ⟨m, hm⟩ := exists_nat_ge ((R - r₀) / δ)
  obtain ⟨Ψ, hΨ𝒢, hΨ⟩ := key m
  refine ⟨Ψ, hΨ𝒢, fun z hz => hΨ z ⟨?_, hz.2⟩⟩
  have : R - m * δ ≤ r₀ := by
    rw [div_le_iff₀ hδ] at hm; linarith
  rw [max_eq_left this]; exact hz.1

/-- **The loop with a continuous depth.** A depth `δ(r)` that is continuous and positive on the
closed interval `[r₀, R]` can be replaced by its minimum, so `layer_stripping_loop` applies. -/
theorem layer_stripping_loop_of_continuous_depth {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {g₁ g₂ : MetricField E} {𝒢 : Set (MetricField E)} {r₀ R : ℝ} {δ : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hrR : r₀ ≤ R) (hδc : ContinuousOn δ (Icc r₀ R)) (hδ : ∀ r ∈ Icc r₀ R, 0 < δ r)
    (hg₂ : g₂ ∈ 𝒢) (hbdry : ∀ z : E, ‖z‖ = R → g₂ z = g₁ z)
    (hstep : ∀ r ∈ Ioc r₀ R, ∀ G ∈ 𝒢, (∀ z ∈ shell r R, G z = g₁ z) →
      ∃ ψ : LayerDiffeo E n r, pull ψ.toHomeomorph G ∈ 𝒢 ∧
        ∀ z ∈ shell (max r₀ (r - δ r)) r, pull ψ.toHomeomorph G z = g₁ z) :
    ∃ Ψ : LayerDiffeo E n R, pull Ψ.toHomeomorph g₂ ∈ 𝒢 ∧
      ∀ z ∈ shell r₀ R, pull Ψ.toHomeomorph g₂ z = g₁ z := by
  obtain ⟨r₁, hr₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hrR) hδc
  refine layer_stripping_loop hn hr₀ hrR (hδ r₁ hr₁) hg₂ hbdry fun r hr G hG hGr => ?_
  obtain ⟨ψ, hψ𝒢, hψ⟩ := hstep r hr G hG hGr
  refine ⟨ψ, hψ𝒢, fun z hz => hψ z ⟨le_trans ?_ hz.1, hz.2⟩⟩
  have : δ r₁ ≤ δ r := hmin ⟨hr.1.le, hr.2⟩
  exact max_le_max le_rfl (by linarith)

/-- **Continuation in the level (`L-B4`, variant B of the loop).** Let `T` be a set of levels
containing `R`, OPEN BELOW (every `τ ∈ T` with `r₀ < τ` has a `δ > 0` with every level of
`[τ - δ, τ] ∩ [r₀, R]` in `T`) and CLOSED FROM ABOVE (if every level of `(τ, R]` is in `T` then so
is `τ`). Then `r₀ ∈ T`, indeed `[r₀, R] ⊆ T`. In the application `T` is the set of levels `τ` with
a gauge `Ψ` such that `Ψ^* g₂ = g₁` on `[τ, R]`; the kind of map `Ψ` does not enter here. -/
theorem continuation_of_open_below {T : Set ℝ} {r₀ R : ℝ} (hrR : r₀ ≤ R) (hR : R ∈ T)
    (hopen : ∀ τ ∈ T, r₀ < τ → ∃ δ > 0, ∀ σ ∈ Icc (τ - δ) τ, r₀ ≤ σ → σ ∈ T)
    (hclosed : ∀ τ ∈ Icc r₀ R, (∀ σ ∈ Ioc τ R, σ ∈ T) → τ ∈ T) :
    Icc r₀ R ⊆ T := by
  set S : Set ℝ := {τ | τ ∈ Icc r₀ R ∧ Icc τ R ⊆ T} with hS
  have hRS : R ∈ S := ⟨⟨hrR, le_rfl⟩, fun σ hσ => by rw [le_antisymm hσ.2 hσ.1]; exact hR⟩
  have hbdd : BddBelow S := ⟨r₀, fun τ hτ => hτ.1.1⟩
  set τs := sInf S with hτs
  have hτs_le : τs ≤ R := csInf_le hbdd hRS
  have hr₀τs : r₀ ≤ τs := le_csInf ⟨R, hRS⟩ fun τ hτ => hτ.1.1
  -- every level above `τs` is in `T`
  have habove : ∀ σ ∈ Ioc τs R, σ ∈ T := fun σ hσ => by
    obtain ⟨s, hs, hsσ⟩ := exists_lt_of_csInf_lt ⟨R, hRS⟩ hσ.1
    exact hs.2 ⟨hsσ.le, hσ.2⟩
  have hτsT : τs ∈ T := hclosed τs ⟨hr₀τs, hτs_le⟩ habove
  have hτsS : Icc τs R ⊆ T := fun σ hσ => by
    rcases hσ.1.lt_or_eq with h | h
    · exact habove σ ⟨h, hσ.2⟩
    · rw [← h]; exact hτsT
  -- `τs = r₀`, else the level can be pushed below `τs`
  have heq : τs = r₀ := by
    by_contra hne
    have hlt : r₀ < τs := lt_of_le_of_ne hr₀τs (Ne.symm hne)
    obtain ⟨δ, hδ, hδT⟩ := hopen τs hτsT hlt
    have hmS : max r₀ (τs - δ) ∈ S := by
      refine ⟨⟨le_max_left _ _, (max_le hrR (by linarith)).trans le_rfl⟩, fun σ hσ => ?_⟩
      rcases le_or_gt σ τs with h | h
      · exact hδT σ ⟨(le_max_right _ _).trans hσ.1, h⟩ ((le_max_left _ _).trans hσ.1)
      · exact habove σ ⟨h, hσ.2⟩
    have := csInf_le hbdd hmS
    have : τs - δ < τs := by linarith
    rcases max_cases r₀ (τs - δ) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  intro σ hσ
  exact hτsS ⟨heq ▸ hσ.1, hσ.2⟩

end MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
