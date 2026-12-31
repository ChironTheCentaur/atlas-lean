/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
import Mathlib

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D

/-! Axiom audits for `NonlinearLayerStripping3D` and the skeleton are run by the gate script
(`herglotz-d1/br-nl/nl3/gate/gate_nl3.sh`), which greps the printed axiom lists. -/

namespace MathlibExtTest.NonlinearLayerStripping3D

/-! ## Control: a depth that is positive on `(r₀, R]` but not uniform does not suffice

On `ℝ` with `r₀ = 1`, `R = 2`: `g₂` equals `g₁` except on the inner sphere `‖z‖ = 1`, and the
class `𝒢` consists of the metrics that equal `g₁` on `1 < ‖z‖` but not on all of the shell. The
step holds with `ψ = id` at every `r ∈ (1, 2]` with depth `(r - 1) / 2 > 0`, and it is closed in
`𝒢`, yet the conclusion of the loop is FALSE. So the uniform `δ` of `layer_stripping_loop` cannot
be weakened to a depth positive on `(r₀, R]`; `layer_stripping_loop_of_continuous_depth` needs
positivity at `r₀` too. -/

/-- The known metric on `ℝ`: `(u, w) ↦ u w`. -/
noncomputable def g₁ : MetricField ℝ := fun _ => ContinuousLinearMap.mul ℝ ℝ

/-- Equal to `g₁` except on the inner sphere. -/
noncomputable def g₂ : MetricField ℝ := fun z => if ‖z‖ = 1 then 0 else g₁ z

/-- Metrics equal to `g₁` on `1 < ‖z‖` but not on all of the shell `[1, 2]`. -/
def 𝒢 : Set (MetricField ℝ) :=
  {G | (∀ z : ℝ, 1 < ‖z‖ → G z = g₁ z) ∧ ∃ z ∈ shell (1 : ℝ) 2, G z ≠ g₁ z}

lemma g₁_ne_zero (z : ℝ) : g₁ z ≠ 0 := by
  intro h
  have := congrArg (fun T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => T 1 1) h
  simp [g₁] at this

theorem nonuniform_depth_fails :
    g₂ ∈ 𝒢 ∧ (∀ z : ℝ, ‖z‖ = 2 → g₂ z = g₁ z) ∧
    (∀ r ∈ Ioc (1 : ℝ) 2, ∀ G ∈ 𝒢, (∀ z ∈ shell r 2, G z = g₁ z) →
      ∃ ψ : LayerDiffeo ℝ ⊤ r, pull ψ.toHomeomorph G ∈ 𝒢 ∧
        ∀ z ∈ shell (max 1 (r - (r - 1) / 2)) r, pull ψ.toHomeomorph G z = g₁ z) ∧
    (∀ r ∈ Ioc (1 : ℝ) 2, 0 < (r - 1) / 2) ∧
    ¬ ∃ Ψ : LayerDiffeo ℝ ⊤ 2, pull Ψ.toHomeomorph g₂ ∈ 𝒢 ∧
      ∀ z ∈ shell (1 : ℝ) 2, pull Ψ.toHomeomorph g₂ z = g₁ z := by
  refine ⟨⟨fun z hz => ?_, 1, ⟨by simp, by norm_num⟩, ?_⟩, fun z hz => ?_, ?_, ?_, ?_⟩
  · have h1 : |z| ≠ 1 := by simpa using hz.ne'
    simp [g₂, h1]
  · simpa [g₂] using (g₁_ne_zero 1).symm
  · simp [g₂, hz]
  · intro r hr G hG _
    have hrefl : pull (LayerDiffeo.refl ℝ ⊤ r).toHomeomorph G = G := pull_id G
    refine ⟨LayerDiffeo.refl ℝ ⊤ r, by rw [hrefl]; exact hG, fun z hz => ?_⟩
    rw [hrefl]
    apply hG.1
    have h1 : 1 < r - (r - 1) / 2 := by linarith [hr.1]
    exact lt_of_lt_of_le h1 ((le_max_right _ _).trans hz.1)
  · intro r hr; linarith [hr.1]
  · rintro ⟨Ψ, ⟨-, z, hz, hne⟩, hall⟩
    exact hne (hall z hz)

/-! ## Controls: the end theorem may NOT require `Ψ = id` outside the ball (REVIEW_1722.md S1)

`old_form_forces_sphere`: a map fixing `‖z‖ ≥ R` with `Ψ^* g₂ = g₁` on the shell forces
`g₂ = g₁` on `S_R`. Equal boundary data do not give that, so the old conclusion is false.
Two radial maps `φ` on `ℝ` (the 1-D slice of the reviewer's `ρ(‖z‖) z/‖z‖`), `R = 1`, with
`g₁ := φ^* e` and `g₂ := e`, `e` Euclidean, so `g₁, g₂` are isometric by a map fixing `S_R`:
* `φ₁ x = (x + x³)/2` (`ρ'(1) = 2`): the new conclusion holds (`Ψ = φ₁`), the old one fails
  already at the sphere.
* `φ₂ x = (5x − 2x³ + x⁵)/4` (`ρ'(1) = 1`, `ρ''(1) = 2`, so `g₁ = g₂` on `S_R`): the new conclusion
  holds (`Ψ = φ₂`), the old one fails one derivative deeper (a smooth map fixing `‖z‖ ≥ 1` has
  `(Ψ')²` flat at `1`, while `(φ₂')²` has slope `4` there). -/

theorem old_form_forces_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {r₀ R : ℝ} (hR : 0 < R) (hr : r₀ ≤ R) {g₁ g₂ : MetricField E}
    (Ψ : LayerDiffeo E n R) (h : ∀ z ∈ shell r₀ R, pull Ψ.toHomeomorph g₂ z = g₁ z) {z : E}
    (hz : ‖z‖ = R) : g₂ z = g₁ z := by
  rw [← h z ⟨by rw [hz]; exact hr, hz.le⟩, LayerDiffeo.pull_eq hn hR Ψ g₂ hz.ge]

/-- The Euclidean metric on `ℝ`. -/
noncomputable def e : MetricField ℝ := fun _ => ContinuousLinearMap.mul ℝ ℝ

/-- A smooth strictly increasing `f` fixing `±1` is a first gauge for `R = 1`. -/
noncomputable def gaugeOfStrictMono (f : ℝ → ℝ) (hc : ContDiff ℝ ∞ f) (hm : StrictMono f)
    (h1 : f 1 = 1) (hm1 : f (-1) = -1) : SphereGauge ℝ ∞ 1 where
  toFun := f
  source := univ
  isOpen_source := isOpen_univ
  closedBall_subset := subset_univ _
  contDiffOn := hc.contDiffOn
  injOn := hm.injective.injOn
  fix_sphere := fun z hz => by
    rw [Real.norm_eq_abs] at hz
    rcases abs_eq zero_le_one |>.1 hz with h | h <;> rw [h] <;> assumption
  image_closedBall := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add,
      hc.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num) (hm.monotone.monotoneOn _),
      h1, hm1]

lemma pull_e_apply (f : ℝ → ℝ) {f' x : ℝ} (hf : HasDerivAt f f' x) :
    pull f e x 1 1 = f' ^ 2 := by
  simp [e, hf.hasFDerivAt.fderiv, sq]

/-! ### Counterexample 1: `ρ'(1) = 2` -/

noncomputable def φ₁ (x : ℝ) : ℝ := (x + x ^ 3) / 2

lemma hasDerivAt_φ₁ (x : ℝ) : HasDerivAt φ₁ ((1 + 3 * x ^ 2) / 2) x := by
  have := ((hasDerivAt_id x).add (hasDerivAt_pow 3 x)).div_const 2
  convert this using 1
  funext y; simp [φ₁]

lemma strictMono_φ₁ : StrictMono φ₁ := by
  intro a b hab
  have h : 0 < 1 + a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  unfold φ₁; nlinarith [mul_pos (sub_pos.2 hab) h]

noncomputable def gauge₁ : SphereGauge ℝ ∞ 1 :=
  gaugeOfStrictMono φ₁ (by unfold φ₁; fun_prop) strictMono_φ₁ (by norm_num [φ₁])
    (by norm_num [φ₁])

theorem counterexample₁ :
    (∃ Ψ : SphereGauge ℝ ∞ 1, ∀ z ∈ shell (0 : ℝ) 1, pull Ψ.toFun e z = pull φ₁ e z) ∧
    ¬ ∃ Ψ : LayerDiffeo ℝ ∞ 1, ∀ z ∈ shell (0 : ℝ) 1, pull Ψ.toHomeomorph e z = pull φ₁ e z := by
  refine ⟨⟨gauge₁, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨Ψ, h⟩
  have h1 := old_form_forces_sphere (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) one_pos
    zero_le_one Ψ h (z := 1) (by simp)
  have h2 := congrArg (fun B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => B 1 1) h1
  have h3 : pull φ₁ e 1 1 1 = 4 := by rw [pull_e_apply φ₁ (hasDerivAt_φ₁ 1)]; norm_num
  simp only [h3] at h2
  norm_num [e] at h2

/-! ### Counterexample 2: `ρ'(1) = 1`, `ρ''(1) = 2` -/

noncomputable def φ₂ (x : ℝ) : ℝ := (5 * x - 2 * x ^ 3 + x ^ 5) / 4

noncomputable def φ₂' (x : ℝ) : ℝ := (5 - 6 * x ^ 2 + 5 * x ^ 4) / 4

lemma hasDerivAt_φ₂ (x : ℝ) : HasDerivAt φ₂ (φ₂' x) x := by
  have := ((((hasDerivAt_id x).const_mul 5).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
    (hasDerivAt_pow 5 x)).div_const 4
  convert this using 1
  · funext y; simp [φ₂]
  · simp [φ₂']; ring

lemma hasDerivAt_φ₂' (x : ℝ) : HasDerivAt φ₂' ((-12 * x + 20 * x ^ 3) / 4) x := by
  have := ((((hasDerivAt_pow 2 x).const_mul 6).const_sub 5).add
    ((hasDerivAt_pow 4 x).const_mul 5)).div_const 4
  convert this using 1
  funext y; simp [φ₂']; ring

lemma strictMono_φ₂ : StrictMono φ₂ :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_φ₂ x).deriv]; unfold φ₂'; nlinarith [sq_nonneg (x ^ 2 - 3 / 5)]

noncomputable def gauge₂ : SphereGauge ℝ ∞ 1 :=
  gaugeOfStrictMono φ₂ (by unfold φ₂; fun_prop) strictMono_φ₂ (by norm_num [φ₂])
    (by norm_num [φ₂])

/-- A smooth map fixing `‖z‖ ≥ 1` has `(Ψ')²` with slope `0` at `1`. -/
lemma flat_of_fix (Ψ : LayerDiffeo ℝ ∞ 1) :
    HasDerivAt (fun x => deriv Ψ.toHomeomorph x ^ 2) 0 1 := by
  set d := deriv Ψ.toHomeomorph
  have hd : ContDiff ℝ ∞ d := (contDiff_infty_iff_deriv.1 Ψ.contDiff).2
  have hd' : Continuous (deriv d) := hd.continuous_deriv (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hev : ∀ y : ℝ, 1 < y → d =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
    filter_upwards [lt_mem_nhds hy] with w hw
    have h : (Ψ.toHomeomorph : ℝ → ℝ) =ᶠ[𝓝 w] id := by
      filter_upwards [lt_mem_nhds hw] with v hv
      exact Ψ.fix v (by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hv.le)
    simp [d, h.deriv_eq]
  have hzero : deriv d 1 = 0 := by
    have hlim : Tendsto (deriv d) (𝓝[>] 1) (𝓝 (deriv d 1)) :=
      (hd'.tendsto 1).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [(hev y hy).deriv_eq, deriv_const]
  have hd1 : d 1 = 1 := by
    have : ContinuousAt d 1 := hd.continuous.continuousAt
    refine tendsto_nhds_unique (this.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto d (𝓝[>] 1) _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((hev y hy).eq_of_nhds).symm
  have := ((hd.differentiable (by simp) 1).hasDerivAt.pow 2)
  convert this using 1
  simp [hzero]

theorem counterexample₂ :
    (∃ Ψ : SphereGauge ℝ ∞ 1, ∀ z ∈ shell (1 / 2 : ℝ) 1, pull Ψ.toFun e z = pull φ₂ e z) ∧
    (∀ z : ℝ, ‖z‖ = 1 → e z = pull φ₂ e z) ∧
    ¬ ∃ Ψ : LayerDiffeo ℝ ∞ 1,
      ∀ z ∈ shell (1 / 2 : ℝ) 1, pull Ψ.toHomeomorph e z = pull φ₂ e z := by
  refine ⟨⟨gauge₂, fun _ _ => rfl⟩, fun z hz => ?_, ?_⟩
  · rw [Real.norm_eq_abs] at hz
    ext
    have hφ : fderiv ℝ φ₂ z = ContinuousLinearMap.id ℝ ℝ := by
      rw [(hasDerivAt_φ₂ z).hasFDerivAt.fderiv]
      rcases abs_eq zero_le_one |>.1 hz with h | h <;> ext <;> simp [h, φ₂'] <;> norm_num
    simp [e, hφ]
  · rintro ⟨Ψ, h⟩
    -- slopes at `1` within `[1/2, 1]` of `(Ψ')²` and of `(φ₂')²`
    have hA := (flat_of_fix Ψ).hasDerivWithinAt (s := Icc (1 / 2 : ℝ) 1)
    have hB : HasDerivWithinAt (fun x => φ₂' x ^ 2) 4 (Icc (1 / 2 : ℝ) 1) 1 := by
      have := ((hasDerivAt_φ₂' 1).pow 2).hasDerivWithinAt (s := Icc (1 / 2 : ℝ) 1)
      convert this using 1; norm_num [φ₂']
    have heq : ∀ x ∈ Icc (1 / 2 : ℝ) 1, deriv Ψ.toHomeomorph x ^ 2 = φ₂' x ^ 2 := by
      intro x hx
      have hx' : x ∈ shell (1 / 2 : ℝ) 1 := by
        simp only [shell, mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1] : 0 < x)]
        exact hx
      have h1 := congrArg (fun B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => B 1 1) (h x hx')
      have hΨ := ((Ψ.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) x).hasDerivAt
      rw [pull_e_apply _ hΨ, pull_e_apply φ₂ (hasDerivAt_φ₂ x)] at h1
      exact h1
    have hA' := hA.congr_of_mem (fun x hx => (heq x hx).symm) ⟨by norm_num, le_rfl⟩
    have := (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩).eq_deriv _
      hA' hB
    norm_num at this

/-! ## Control: the convexity hypothesis is satisfiable (not `False`)

The Euclidean metric with zero derivative satisfies `BoundaryStrictlyConvex` for every `R`: the
geodesic acceleration is `0` and `‖v‖² = 1 > 0`. With the reviewer's opposite sign this fails. -/

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
  MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
  MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D in
theorem euclid_convex (R : ℝ) : BoundaryStrictlyConvex euclid3D (fun _ _ _ => 0) R := by
  intro z v a _ _ hv ha
  have ha0 : a = 0 := by
    have h := ha a
    simp only [euclid3D, koszulForm, zero_apply, mul_zero, sub_zero, add_zero] at h
    exact inner_self_eq_zero.mp h
  have hv' : inner ℝ v v = (1 : ℝ) := hv
  rw [ha0, inner_zero_right, add_zero, ← real_inner_self_eq_norm_sq, hv']
  exact one_pos

/-! ## Control: foliation convexity is satisfiable (planner RULING 15)

The Euclidean metric with zero derivative satisfies `FoliationConvex` on every shell with margin
`κ = 1`: on every sphere the geodesic acceleration is `0` and `‖v‖² = 1`. -/

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
  MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
  MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D in
theorem euclid_foliationConvex (r₀ R : ℝ) :
    FoliationConvex euclid3D (fun _ _ _ => 0) r₀ R := by
  refine ⟨1, one_pos, fun τ _ _ z v a _ _ hv ha => ?_⟩
  have ha0 : a = 0 := by
    have h := ha a
    simp only [euclid3D, koszulForm, zero_apply, mul_zero, sub_zero, add_zero] at h
    exact inner_self_eq_zero.mp h
  have hv' : inner ℝ v v = (1 : ℝ) := hv
  rw [ha0, inner_zero_right, add_zero, ← real_inner_self_eq_norm_sq, hv']

/-! ## Control: the shear example (thread A1, PLAN_A1.md §1a)

`φ` fixes `S_R` pointwise with `Dφ(p) = L`, `L v = v - ⟪p, v⟫ W` (`W ⊥ p`, `W ≠ 0`), and
`g₂ = (φ⁻¹)^* g₁` has `g₂(p) = ⟪L⁻¹ ·, L⁻¹ ·⟫` with `L⁻¹ v = v + ⟪p, v⟫ W`. At the entry point the
`g₂` velocity is `L p`. Its Euclidean tangential part differs from that of `p` (so the old data
fail for this gauge-equivalent pair), and its tangential covector is that of `p` (so the new data
hold). -/

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
  MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D in
theorem shear_control (p W : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ = 1) (hWp : inner ℝ p W = 0)
    (hW : W ≠ 0) :
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearMap.id ℝ _ - (innerSL ℝ p).smulRight W
    let Li : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearMap.id ℝ _ + (innerSL ℝ p).smulRight W
    tang p (L p) ≠ tang p p ∧
      SameTangentialCovector euclid3D (fun _ => (innerSL ℝ).bilinearComp Li Li) p p p (L p) := by
  intro L Li
  have hpp : inner ℝ p p = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hLp : L p = p - W := by simp [L, hp]
  refine ⟨?_, ?_⟩
  · have h1 : tang p (L p) = -W := by
      rw [hLp, tang, hp, inner_sub_left, hpp, real_inner_comm, hWp]; simp
    have h2 : tang p p = 0 := by rw [tang, hp, hpp]; simp
    rw [h1, h2]; exact neg_ne_zero.mpr hW
  · intro w hw
    have hpw : inner ℝ p w = (0 : ℝ) := by rw [real_inner_comm]; exact hw
    have hLiLp : Li (L p) = p := by
      rw [hLp]; simp [Li, inner_sub_right, hWp, hp]
    have hLiw : Li w = w := by simp [Li, hpw]
    simp only [euclid3D, ContinuousLinearMap.bilinearComp_apply, hLiLp, hLiw]

/-- The shear control is not vacuous: such `p, W` exist. -/
theorem shear_witness :
    ∃ p W : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧ inner ℝ p W = 0 ∧ W ≠ 0 := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, by simp,
    by simp [EuclideanSpace.inner_single_left], ?_⟩
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at this

section Ruling36

open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
  MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

/-! ## Control (RULING 36): no shell of width zero

At `r₀ = R` the first gauge cannot exist for `g₂ = 2 g₁`: a map fixing `S_R` pointwise is the
identity on tangent vectors of `S_R`, so it cannot pull `2 g₁` back to `g₁` there. `PairHyp`
therefore asks `r₀ < R`, and `pairHyp_not_eq` breaks if that is weakened back to `≤`. -/

/-- A map fixing the unit sphere pointwise has `Dψ p u = u` for a unit `u ⊥ p`. -/
theorem fderiv_tangent_of_fix {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hfix : ∀ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 → ψ z = z)
    {p u : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0)
    (hd : DifferentiableAt ℝ ψ p) : fderiv ℝ ψ p u = u := by
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Real.cos t • p + Real.sin t • u with hc
  have hcn : ∀ t, ‖c t‖ = 1 := by
    intro t
    have h2 : ‖c t‖ ^ 2 = 1 := by
      rw [hc, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpu]
      simp only [Real.norm_eq_abs, hp, hu, mul_one, sq_abs, mul_zero, conj_trivial]
      nlinarith [Real.cos_sq_add_sin_sq t]
    have h0 : 0 ≤ ‖c t‖ := norm_nonneg _
    nlinarith
  have hc' : HasDerivAt c ((-Real.sin 0) • p + Real.cos 0 • u) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const p).add ((Real.hasDerivAt_sin 0).smul_const u)
  simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at hc'
  have hc0 : c 0 = p := by simp [hc]
  have hcomp : HasDerivAt (ψ ∘ c) (fderiv ℝ ψ p u) 0 := by
    have := (hc0 ▸ hd).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc'
    simpa [hc0] using this
  have heq : ψ ∘ c = c := funext fun t => hfix _ (hcn t)
  rw [heq] at hcomp
  exact hcomp.unique hc'

/-- **The `g₂ = 2 g₁` witness**: at `R = 1` no first gauge pulls `2 · euclid` back to `euclid`. -/
theorem no_goodFirstGauge_double :
    ¬ ∃ ψ₀ : ShellEmbedding 1 1, GoodFirstGauge euclid3D ((2 : ℝ) • euclid3D) ψ₀ := by
  rintro ⟨ψ₀, hfix, -, hpull⟩
  set p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hp : ‖p‖ = 1 := by simp [p]
  have hu : ‖u‖ = 1 := by simp [u]
  have hpu : inner ℝ p u = 0 := by simp [p, u, EuclideanSpace.inner_single_left]
  have hs : p ∈ ψ₀.source := ψ₀.shell_subset ⟨hp.ge, hp.le⟩
  have hD := fderiv_tangent_of_fix hfix hp hu hpu (ψ₀.differentiableAt hs)
  have := congrArg (fun F : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
    F u u) (hpull p hp)
  have h1 : (innerSL ℝ u) u = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [pull_apply, hD, hfix p hp, Pi.smul_apply, euclid3D, smul_apply,
    smul_eq_mul, h1] at this
  norm_num at this

/-- `PairHyp` excludes `r₀ = R` (RULING 36). Breaks if `lt` is weakened to `le`. -/
theorem pairHyp_not_eq {g₁ g₂ Dg₁ Dg₂ : _} {R : ℝ} :
    ¬ PairHyp g₁ Dg₁ g₂ Dg₂ R R := fun H => lt_irrefl R H.lt

end Ruling36

end MathlibExtTest.NonlinearLayerStripping3D
