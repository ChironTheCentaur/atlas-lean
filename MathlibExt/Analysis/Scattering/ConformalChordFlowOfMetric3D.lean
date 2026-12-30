/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
public import MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D

/-!
# The conformal chord-flow package from a global `C²` extension (BR-12c-2, L3b)

`ConformalOuterShellLinearPeeling3D` proves conformal outer-shell rigidity from two named inputs.
This file discharges the first one, `ConformalChordFlow`, the standard ODE facts about the
geodesic flow. It is built from the following **extension hypotheses**, stated as such:

* `g₁` is `C²` on all of `E3` (`ContDiff ℝ 2 g₁`),
* `g₁` has a global lower bound `c₀ ‖w‖² ≤ g₁ x w w` on all of `E3`,
* the conformal factor `f` is `C²` on all of `E3`,

together with the shell bounds `CollarMetricBounds` already used by the peeling theorem. No
global upper or derivative bounds are assumed: the spray is cut off by a smooth bump in `(x, v)`
which is `1` on `closedBall 0 R × closedBall 0 V`, so the cut-off part has compact support and
is globally Lipschitz.

## Main results

* `exists_forward_solution`, `fwdFlow`: the forward flow of a globally Lipschitz field, glued
  from Picard steps of uniform length `1 / (2 (K + 1))`.
* `fwdFlow_add` (semigroup), `dist_fwdFlow_le` (Lipschitz in the initial point),
  `continuousOn_fwdFlow_joint`, `hasFDerivAt_fwdFlow` (space derivative = variational solution),
  `continuousOn_fderiv_fwdFlow` (the derivative is jointly continuous),
  `hasFDerivAt_fwdFlow_joint`, `transport_of_flow`.
* `gamma`, `gamma_spec`, `contDiff_gamma`: the Christoffel acceleration from the inverse metric,
  `C¹` for a `C²` metric with a pointwise positive lower bound.
* `conformalChordFlowOfMetric`: the package, from the extension hypotheses.
* `conformal_outer_shell_rigidity_linear_of_extension_3D`: the peeling theorem with the flow
  package discharged; it is conditional on `CollarGradInjectivity` alone.
* `exists_norm_DΦ₂_le`: `DΦ₂` is bounded on compact sets of launch points and bounded times.
* `chord_flow_mem_and_speed_le`, `varEq_DΦ₂`: along a chord the flow stays in the shell with speed
  at most `chordV`, and `DΦ₂` solves the variational equation of the cut-off spray.
* Conformally flat case (`g₁ = ⟨·,·⟩`, `g₂ = e^{2f} ⟨·,·⟩`): `gamma_conformal_euclid`,
  `hasFDerivAt_geoField_confAccel`, `fderiv_geoField_cutAccel_conformal`, and
  `chord_varEq_conformalGen` (the variational equation with generator `conformalGen`, copied from
  #1608); `conformalGen_eq_flat_of_eventuallyEq_zero`.

## Assumed

Only the extension hypotheses above. `CollarGradInjectivity` remains a named input of the
rigidity corollary; nothing here proves it.

## References

Standard ODE theory (Picard–Lindelöf, `C¹` dependence on initial data via the variational
equation); see e.g. P. Hartman, *Ordinary Differential Equations*, Ch. V. No novelty is claimed.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D shell_subset_ball uniqueDiff_ball)
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.NonRadialConformalFlowExitRegularity3D
  (exists_linear_variational_ode_solution ode_flow_hasFDerivAt_of_variational_ode
    ode_flow_hasFDerivAt_joint)

noncomputable section

-- `E3 →L E3 →L E3 →L ℝ` (the derivative of a metric) needs one more level of pending synthesis.
set_option maxSynthPendingDepth 3

namespace MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D

/-! ## Part 1: the global forward flow of a globally Lipschitz field -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {K : ℝ≥0}

/-- The uniform Picard step length `1 / (2 (K + 1))`. -/
def stepLen (K : ℝ≥0) : ℝ := 1 / (2 * ((K : ℝ) + 1))

lemma stepLen_pos (K : ℝ≥0) : 0 < stepLen K := by unfold stepLen; positivity

lemma stepLen_mul_le (K : ℝ≥0) : (K : ℝ) * stepLen K ≤ 1 / 2 := by
  unfold stepLen
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [K.coe_nonneg]

omit [CompleteSpace E] in
/-- A derivative within `Icc a b` is a right derivative at interior-or-left points. -/
lemma hasDerivWithinAt_Ici_of_Icc {α : ℝ → E} {v : E} {a b u : ℝ} (hu : u ∈ Ico a b)
    (h : HasDerivWithinAt α v (Icc a b) u) : HasDerivWithinAt α v (Ici u) u :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hu.2,
    fun _ hw => ⟨hu.1.trans hw.2, hw.1.le⟩⟩)

omit [CompleteSpace E] in
/-- Precomposition with a translation `w ↦ c + w`. -/
lemma hasDerivWithinAt_comp_const_add {α : ℝ → E} {v : E} {s s' : Set ℝ} {c u : ℝ}
    (h : HasDerivWithinAt α v s' (c + u)) (hs : MapsTo (fun w => c + w) s s') :
    HasDerivWithinAt (fun w => α (c + w)) v s u := by
  have hh : HasDerivWithinAt (fun w : ℝ => c + w) (1 : ℝ) s u :=
    ((hasDerivAt_id' u).const_add c).hasDerivWithinAt
  have := h.hasFDerivWithinAt.comp_hasDerivWithinAt u hh hs
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at this
  exact this

/-- One Picard step of uniform length from any point and time. -/
theorem exists_step (hX : LipschitzWith K X) (x : E) (c : ℝ) :
    ∃ α : ℝ → E, α c = x ∧ ∀ t ∈ Icc c (c + stepLen K),
      HasDerivWithinAt α (X (α t)) (Icc c (c + stepLen K)) t := by
  set h := stepLen K with hhdef
  have hh := stepLen_pos K
  have hKh := stepLen_mul_le K
  have hn := norm_nonneg (X x)
  let a : ℝ≥0 := ⟨2 * h * ‖X x‖, by positivity⟩
  let L : ℝ≥0 := ⟨‖X x‖ + K * (2 * h * ‖X x‖), by positivity⟩
  have hf : IsPicardLindelof (fun _ => X) (tmin := c) (tmax := c + h)
      ⟨c, by constructor <;> linarith⟩ x a 0 L K :=
    { lipschitzOnWith := fun _ _ => hX.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ y hy => by
        have h1 : ‖X y - X x‖ ≤ K * ‖y - x‖ := by
          simpa [dist_eq_norm] using hX.dist_le_mul y x
        have h2 : ‖y - x‖ ≤ 2 * h * ‖X x‖ := by
          have := hy
          rw [Metric.mem_closedBall, dist_eq_norm] at this
          exact this
        have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        have h4 := norm_sub_norm_le (X y) (X x)
        change ‖X y‖ ≤ ‖X x‖ + K * (2 * h * ‖X x‖)
        linarith
      mul_max_le := by
        change (‖X x‖ + K * (2 * h * ‖X x‖)) * max (c + h - c) (c - c) ≤ 2 * h * ‖X x‖ - 0
        rw [max_eq_left (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 hKh) (mul_nonneg hh.le hn)] }
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [CompleteSpace E] in
/-- Gluing two solutions at a common point. -/
theorem ode_glue {α β : ℝ → E} {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hα : ∀ t ∈ Icc a c, HasDerivWithinAt α (X (α t)) (Icc a c) t)
    (hβ : ∀ t ∈ Icc c d, HasDerivWithinAt β (X (β t)) (Icc c d) t) (hc : β c = α c) :
    ∀ t ∈ Icc a d, HasDerivWithinAt (fun t => if t ≤ c then α t else β t)
      (X (if t ≤ c then α t else β t)) (Icc a d) t := by
  set γ : ℝ → E := fun t => if t ≤ c then α t else β t with hγ
  have hL : ∀ u ∈ Icc a c, γ u = α u := fun u hu => ite_eq_left hu.2
  have hR : ∀ u ∈ Icc c d, γ u = β u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with h | hlt
    · rw [← h, hc]; exact ite_eq_left le_rfl
    · exact ite_eq_right (not_le.2 hlt)
  have hleft : ∀ s ∈ Icc a c, HasDerivWithinAt γ (X (γ s)) (Icc a c) s := fun s hs => by
    rw [hL s hs]; exact (hα s hs).congr hL (hL s hs)
  have hright : ∀ s ∈ Icc c d, HasDerivWithinAt γ (X (γ s)) (Icc c d) s := fun s hs => by
    rw [hR s hs]; exact (hβ s hs).congr hR (hR s hs)
  intro t ht
  rcases lt_trichotomy t c with hlt | heq | hgt
  · exact (hleft t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio c, isOpen_Iio, hlt, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩)
  · subst heq
    rw [← Icc_union_Icc_eq_Icc hac hcd]
    exact (hleft t ⟨hac, le_rfl⟩).union (hright t ⟨le_rfl, hcd⟩)
  · exact (hright t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi c, isOpen_Ioi, hgt, fun u hu => ⟨hu.1.le, hu.2.2⟩⟩)

/-- **Global forward existence** for a globally Lipschitz autonomous field. -/
theorem exists_forward_solution (hX : LipschitzWith K X) (x : E) (T : ℝ) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt α (X (α t)) (Icc 0 T) t := by
  set h := stepLen K
  have hh := stepLen_pos K
  have key : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc 0 ((n + 1 : ℕ) * h),
      HasDerivWithinAt α (X (α t)) (Icc 0 ((n + 1 : ℕ) * h)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨α, hα0, hα⟩ := exists_step hX x 0
      refine ⟨α, hα0, ?_⟩
      have : ((0 + 1 : ℕ) : ℝ) * h = 0 + stepLen K := by simp [h]
      rw [this]; exact hα
    | succ k ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set c : ℝ := ((k + 1 : ℕ) : ℝ) * h
      obtain ⟨β, hβc, hβ⟩ := exists_step hX (α c) c
      have hc0 : 0 ≤ c := by positivity
      have hd : ((k + 1 + 1 : ℕ) : ℝ) * h = c + stepLen K := by
        simp only [c, h]; push_cast; ring
      refine ⟨fun t => if t ≤ c then α t else β t, by simp [hc0, hα0], ?_⟩
      rw [hd]
      exact ode_glue hc0 (by linarith) hα hβ hβc
  obtain ⟨N, hN⟩ := exists_nat_gt (T / h)
  obtain ⟨α, hα0, hα⟩ := key N
  have hTN : T ≤ ((N + 1 : ℕ) : ℝ) * h := by
    have := (div_lt_iff₀ hh).1 hN
    push_cast; nlinarith
  exact ⟨α, hα0, fun t ht => (hα t ⟨ht.1, ht.2.trans hTN⟩).mono
    (Icc_subset_Icc le_rfl hTN)⟩

omit [CompleteSpace E] in
/-- Uniqueness of solutions on `[0, T]`. -/
theorem eqOn_of_solutions (hX : LipschitzWith K X) {α β : ℝ → E} {T : ℝ}
    (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (X (α t)) (Icc 0 T) t)
    (hβ : ∀ t ∈ Icc 0 T, HasDerivWithinAt β (X (β t)) (Icc 0 T) t) (h0 : α 0 = β 0) :
    EqOn α β (Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => X) (s := fun _ => univ)
    (fun _ _ => hX.lipschitzOnWith) (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hα t (Ico_subset_Icc_self ht)))
    (fun _ _ => trivial) (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hβ t (Ico_subset_Icc_self ht)))
    (fun _ _ => trivial) h0

/-- The forward flow (its values at negative times are not used). -/
def fwdFlow (hX : LipschitzWith K X) (x : E) (t : ℝ) : E :=
  (exists_forward_solution hX x t).choose t

variable (hX : LipschitzWith K X)

lemma fwdFlow_eq_of_solution {x : E} {T : ℝ} {α : ℝ → E} (hα0 : α 0 = x)
    (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (X (α t)) (Icc 0 T) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    fwdFlow hX x t = α t := by
  obtain ⟨h0, hd⟩ := (exists_forward_solution hX x t).choose_spec
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  exact eqOn_of_solutions hX hd (fun u hu => (hα u (hsub hu)).mono hsub) (h0.trans hα0.symm)
    ⟨ht.1, le_rfl⟩

lemma fwdFlow_zero (x : E) : fwdFlow hX x 0 = x := by
  obtain ⟨α, hα0, hα⟩ := exists_forward_solution hX x 0
  rw [fwdFlow_eq_of_solution hX hα0 hα ⟨le_rfl, le_rfl⟩, hα0]

theorem hasDerivWithinAt_fwdFlow (x : E) (T : ℝ) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fwdFlow hX x) (X (fwdFlow hX x t)) (Icc 0 T) t := by
  obtain ⟨α, hα0, hα⟩ := exists_forward_solution hX x T
  have he : EqOn (fwdFlow hX x) α (Icc 0 T) := fun t ht => fwdFlow_eq_of_solution hX hα0 hα ht
  intro t ht
  rw [he ht]
  exact (hα t ht).congr he (he ht)

lemma continuousOn_fwdFlow (x : E) (T : ℝ) : ContinuousOn (fwdFlow hX x) (Icc 0 T) :=
  fun t ht => (hasDerivWithinAt_fwdFlow hX x T t ht).continuousWithinAt

/-- **Semigroup law** for nonnegative times. -/
theorem fwdFlow_add (x : E) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    fwdFlow hX (fwdFlow hX x s) τ = fwdFlow hX x (s + τ) := by
  have hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u => fwdFlow hX x (s + u))
      (X (fwdFlow hX x (s + u))) (Icc 0 τ) u := fun u hu =>
    hasDerivWithinAt_comp_const_add
      (hasDerivWithinAt_fwdFlow hX x (s + τ) (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have := fwdFlow_eq_of_solution hX (x := fwdFlow hX x s) (α := fun u => fwdFlow hX x (s + u))
    (by simp) hd
    ⟨hτ, le_rfl⟩
  exact this

/-- **Lipschitz dependence on the initial point.** -/
theorem dist_fwdFlow_le (q q₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (fwdFlow hX q t) (fwdFlow hX q₀ t) ≤ dist q q₀ * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => X) (K := K) (fun _ => hX)
    (continuousOn_fwdFlow hX q t)
    (fun u hu => hasDerivWithinAt_Ici_of_Icc hu
      (hasDerivWithinAt_fwdFlow hX q t u (Ico_subset_Icc_self hu)))
    (continuousOn_fwdFlow hX q₀ t)
    (fun u hu => hasDerivWithinAt_Ici_of_Icc hu
      (hasDerivWithinAt_fwdFlow hX q₀ t u (Ico_subset_Icc_self hu)))
    (by rw [fwdFlow_zero, fwdFlow_zero]) t ⟨ht, le_rfl⟩
  simpa using this

/-- **Joint continuity** of the flow on `E × [0, ∞)`. -/
theorem continuousOn_fwdFlow_joint :
    ContinuousOn (fun z : E × ℝ => fwdFlow hX z.1 z.2) (univ ×ˢ Ici 0) := by
  intro z hz
  have hT : 0 ≤ z.2 + 1 := by linarith [show (0 : ℝ) ≤ z.2 from hz.2]
  have hL : ∀ b ∈ Icc (0 : ℝ) (z.2 + 1),
      LipschitzOnWith (⟨Real.exp (K * (z.2 + 1)), (Real.exp_pos _).le⟩ : ℝ≥0)
        (fun q => fwdFlow hX (q, b).1 (q, b).2) univ := by
    intro b hb
    refine LipschitzOnWith.of_dist_le_mul fun q _ q' _ => ?_
    have h1 := dist_fwdFlow_le hX q q' hb.1
    have h2 : Real.exp (K * b) ≤ Real.exp (K * (z.2 + 1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hb.2 K.coe_nonneg)
    change dist _ _ ≤ Real.exp (K * (z.2 + 1)) * dist q q'
    have h3 := mul_le_mul_of_nonneg_left h2 (dist_nonneg (x := q) (y := q'))
    linarith
  have hc := continuousOn_prod_of_continuousOn_lipschitzOnWith
    (fun z : E × ℝ => fwdFlow hX z.1 z.2) _ (fun q _ => continuousOn_fwdFlow hX q (z.2 + 1)) hL
  have hmem : z ∈ univ ×ˢ Icc (0 : ℝ) (z.2 + 1) := ⟨trivial, hz.2, by linarith⟩
  refine (hc z hmem).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨univ ×ˢ Iio (z.2 + 1), isOpen_univ.prod isOpen_Iio,
    ⟨trivial, by simp⟩, fun w hw => ⟨trivial, hw.2.2, hw.1.2.le⟩⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A continuous map is uniformly close to its values on a compact set. -/
lemma exists_uniform_near [ProperSpace E] {F : Type*} [NormedAddCommGroup F] {G : E → F}
    (hG : Continuous G) {S : Set E} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ S, ∀ z ∈ Metric.closedBall y δ, ‖G z - G y‖ ≤ ε := by
  have hK : IsCompact (Metric.cthickening 1 S) := hS.cthickening
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hG.continuousOn) ε hε
  refine ⟨min (δ / 2) 1, by positivity, fun y hy z hz => ?_⟩
  have hz' := Metric.mem_closedBall.1 hz
  have hyK : y ∈ Metric.cthickening 1 S := Metric.self_subset_cthickening S hy
  have hzK : z ∈ Metric.cthickening 1 S :=
    Metric.mem_cthickening_of_dist_le z y 1 S hy (hz'.trans (min_le_right _ _))
  have := hu z hzK y hyK (by linarith [min_le_left (δ / 2) 1])
  rw [dist_eq_norm] at this
  exact this.le

variable [ProperSpace E] (hX1 : ContDiff ℝ 1 X)
include hX1

/-- **`C¹` dependence on the initial point**: the space derivative of the flow is any solution of
the variational equation. -/
theorem hasFDerivAt_fwdFlow {q₀ : E} {T : ℝ} (hT : 0 ≤ T) {J : ℝ → E →L[ℝ] E}
    (hJ0 : J 0 = ContinuousLinearMap.id ℝ E)
    (hJ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt J ((fderiv ℝ X (fwdFlow hX q₀ t)).comp (J t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasFDerivAt (fun q => fwdFlow hX q t) (J t) q₀ := by
  have hDXc : Continuous (fderiv ℝ X) := hX1.continuous_fderiv one_ne_zero
  have hS : IsCompact (fwdFlow hX q₀ '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_fwdFlow hX q₀ T)
  refine ode_flow_hasFDerivAt_of_variational_ode (X := X) (DX := fderiv ℝ X)
    (r := 1) (C_lip := Real.exp (K * T)) (M_DX := K) one_pos hT (Real.exp_pos _).le
    K.coe_nonneg (fun q _ => fwdFlow_zero hX q)
    (fun q _ t ht => hasDerivWithinAt_fwdFlow hX q T t ht) ?_ hJ0 hJ
    (fun t _ => norm_fderiv_le_of_lipschitz ℝ hX) ?_ ?_
  · intro q _ t ht
    have h1 := dist_fwdFlow_le hX q q₀ ht.1
    have h2 : Real.exp (K * t) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    rw [dist_eq_norm, dist_eq_norm] at h1
    nlinarith [norm_nonneg (q - q₀)]
  · exact ⟨1, one_pos, fun t _ z _ =>
      ((hX1.differentiable one_ne_zero) z).hasFDerivAt⟩
  · intro ε hε
    obtain ⟨δ, hδ, hu⟩ := exists_uniform_near hDXc hS hε
    exact ⟨δ, hδ, fun t ht z hz => hu _ (mem_image_of_mem _ ht) z hz⟩

omit [ProperSpace E] in
/-- The variational equation along any base trajectory has a solution on `[0, T]`. -/
theorem exists_variational (q : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt J ((fderiv ℝ X (fwdFlow hX q t)).comp (J t)) (Icc 0 T) t :=
  exists_linear_variational_ode_solution hT
    ((hX1.continuous_fderiv one_ne_zero).comp_continuousOn (continuousOn_fwdFlow hX q T))

theorem differentiableAt_fwdFlow (q : E) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableAt ℝ (fun q => fwdFlow hX q t) q := by
  obtain ⟨J, hJ0, hJ⟩ := exists_variational hX hX1 q ht
  exact (hasFDerivAt_fwdFlow hX hX1 ht hJ0 hJ t ⟨ht, le_rfl⟩).differentiableAt

/-- **Joint continuity of the flow derivative** on `E × [0, ∞)`. -/
theorem continuousOn_fderiv_fwdFlow :
    ContinuousOn (fun z : E × ℝ => fderiv ℝ (fun q => fwdFlow hX q z.2) z.1) (univ ×ˢ Ici 0) := by
  rintro ⟨q₀, t₀⟩ ⟨-, ht₀⟩
  have ht₀' : (0 : ℝ) ≤ t₀ := ht₀
  set T : ℝ := t₀ + 1 with hTdef
  have hT : 0 ≤ T := by linarith
  have hDXc : Continuous (fderiv ℝ X) := hX1.continuous_fderiv one_ne_zero
  choose J hJ0 hJ using fun q => exists_variational hX hX1 q hT
  have hD : ∀ q, ∀ t ∈ Icc (0 : ℝ) T, fderiv ℝ (fun q => fwdFlow hX q t) q = J q t :=
    fun q t ht => (hasFDerivAt_fwdFlow hX hX1 hT (hJ0 q) (hJ q) t ht).fderiv
  have hJc : ContinuousOn (J q₀) (Icc 0 T) := fun t ht => (hJ q₀ t ht).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hJc
  set B' : ℝ := max B 0
  have hB' : ∀ t ∈ Icc (0 : ℝ) T, ‖J q₀ t‖ ≤ B' := fun t ht => (hB t ht).trans (le_max_left _ _)
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set Kp : ℝ := K + 1
  have hKp : 0 < Kp := by positivity
  set C1 : ℝ := (Real.exp (Kp * T) - 1) / Kp
  have hC1 : 0 ≤ C1 := div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hKp.le
  have hS : IsCompact (fwdFlow hX q₀ '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_fwdFlow hX q₀ T)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set η : ℝ := ε / (2 * (B' * C1 + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hunif⟩ := exists_uniform_near hDXc hS hη
  obtain ⟨δ₂, hδ₂, hcJ⟩ := Metric.continuousWithinAt_iff.1
    (hJc t₀ ⟨ht₀', by linarith⟩) (ε / 2) (half_pos hε)
  refine ⟨min (min 1 δ₂) (δ₁ / Real.exp (K * T)), by positivity, ?_⟩
  rintro ⟨q, t⟩ ⟨-, ht⟩ hdist
  have ht' : (0 : ℝ) ≤ t := ht
  rw [Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hq, htt⟩ := hdist
  simp only at hq htt
  have htT : t ∈ Icc (0 : ℝ) T := by
    refine ⟨ht', ?_⟩
    have := (Real.dist_eq t t₀ ▸ htt).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.1 this).2]
  simp only
  rw [hD q t htT, hD q₀ t₀ ⟨ht₀', by linarith⟩]
  -- Gronwall for `rem = J q - J q₀`
  set rem : ℝ → E →L[ℝ] E := fun u => J q u - J q₀ u
  have hrem0 : ‖rem 0‖ ≤ 0 := by simp [rem, hJ0]
  have hremd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt rem
      ((fderiv ℝ X (fwdFlow hX q u)).comp (J q u) -
        (fderiv ℝ X (fwdFlow hX q₀ u)).comp (J q₀ u)) (Icc 0 T) u :=
    fun u hu => (hJ q u hu).sub (hJ q₀ u hu)
  have hqδ : dist q q₀ * Real.exp (K * T) ≤ δ₁ := by
    have := hq.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ (Real.exp_pos _)] at this
  have hbd : ∀ u ∈ Ico (0 : ℝ) T,
      ‖(fderiv ℝ X (fwdFlow hX q u)).comp (J q u) -
        (fderiv ℝ X (fwdFlow hX q₀ u)).comp (J q₀ u)‖ ≤ Kp * ‖rem u‖ + η * B' := by
    intro u hu
    have hu' := Ico_subset_Icc_self hu
    have hsplit : (fderiv ℝ X (fwdFlow hX q u)).comp (J q u) -
        (fderiv ℝ X (fwdFlow hX q₀ u)).comp (J q₀ u) =
        (fderiv ℝ X (fwdFlow hX q u)).comp (rem u) +
          (fderiv ℝ X (fwdFlow hX q u) - fderiv ℝ X (fwdFlow hX q₀ u)).comp (J q₀ u) := by
      simp only [rem, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    have hnear : ‖fderiv ℝ X (fwdFlow hX q u) - fderiv ℝ X (fwdFlow hX q₀ u)‖ ≤ η := by
      refine hunif _ (mem_image_of_mem _ hu') _ ?_
      rw [Metric.mem_closedBall]
      have h1 := dist_fwdFlow_le hX q q₀ hu'.1
      have h2 : Real.exp (K * u) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu'.2 K.coe_nonneg)
      nlinarith [dist_nonneg (x := q) (y := q₀)]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_fderiv_le_of_lipschitz ℝ hX).trans (by simp [Kp])
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hnear (hB' u hu') (norm_nonneg _) hη.le)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu => (hremd u hu).continuousWithinAt)
    (fun u hu => hasDerivWithinAt_Ici_of_Icc hu (hremd u (Ico_subset_Icc_self hu)))
    hrem0 hbd t htT
  rw [sub_zero, gronwallBound_of_K_ne_0 hKp.ne'] at hgron
  simp only [zero_mul, zero_add] at hgron
  have hexp : Real.exp (Kp * t) - 1 ≤ Real.exp (Kp * T) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT.2 hKp.le)) 1
  have hrem : ‖rem t‖ < ε / 2 := by
    calc ‖rem t‖ ≤ η * B' / Kp * (Real.exp (Kp * t) - 1) := hgron
      _ ≤ η * B' / Kp * (Real.exp (Kp * T) - 1) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = η * (B' * C1) := by simp only [C1]; ring
      _ < ε / 2 := by
          simp only [η]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [mul_nonneg hB'0 hC1]
  have hJt : dist (J q₀ t) (J q₀ t₀) < ε / 2 :=
    hcJ htT (htt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm] at hJt ⊢
  calc ‖J q t - J q₀ t₀‖ = ‖rem t + (J q₀ t - J q₀ t₀)‖ := by simp only [rem]; congr 1; abel
    _ ≤ ‖rem t‖ + ‖J q₀ t - J q₀ t₀‖ := norm_add_le _ _
    _ < ε := by linarith

/-- **Joint differentiability** at positive times, in the shape the package asks for. -/
theorem hasFDerivAt_fwdFlow_joint {q₀ : E} {τ : ℝ} (hτ : 0 < τ) :
    HasFDerivAt (fun z : E × ℝ => fwdFlow hX z.1 z.2)
      ((fderiv ℝ (fun q => fwdFlow hX q τ) q₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (X (fwdFlow hX q₀ τ))) (q₀, τ) := by
  have hnhds : univ ×ˢ Ici (0 : ℝ) ∈ 𝓝 (q₀, τ) := prod_mem_nhds univ_mem (Ici_mem_nhds hτ)
  have hXc : ContinuousAt (fun z : E × ℝ => X (fwdFlow hX z.1 z.2)) (q₀, τ) :=
    hX.continuous.continuousAt.comp
      ((continuousOn_fwdFlow_joint hX).continuousAt hnhds)
  have := ode_flow_hasFDerivAt_joint (X := X) (r := 1) (T := τ + 1) one_pos
    ⟨hτ, by linarith⟩ (fun q _ t ht => hasDerivWithinAt_fwdFlow hX q (τ + 1) t ht)
    (differentiableAt_fwdFlow hX hX1 q₀ hτ.le).hasFDerivAt hXc
  exact this

omit hX1 [ProperSpace E] in
/-- **Generator transport** `DΦ(p, τ) X(p) = X(Φ(p, τ))`, from the semigroup law. -/
theorem transport_of_flow {D : E →L[ℝ] E} {p : E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hD : HasFDerivAt (fun q => fwdFlow hX q τ) D p) : D (X p) = X (fwdFlow hX p τ) := by
  have hp0 := fwdFlow_zero hX p
  have h1 : HasDerivWithinAt (fun s => fwdFlow hX (fwdFlow hX p s) τ) (D (X p)) (Icc 0 1) 0 := by
    have hD' : HasFDerivAt (fun q => fwdFlow hX q τ) D (fwdFlow hX p 0) := by rw [hp0]; exact hD
    have := hD'.comp_hasDerivWithinAt (0 : ℝ)
      (hasDerivWithinAt_fwdFlow hX p 1 0 ⟨le_rfl, zero_le_one⟩)
    rwa [hp0] at this
  have h2 : HasDerivWithinAt (fun s => fwdFlow hX p (τ + s)) (X (fwdFlow hX p τ)) (Icc 0 1) 0 :=
    hasDerivWithinAt_comp_const_add (s' := Icc 0 (τ + 1))
      (by simpa using hasDerivWithinAt_fwdFlow hX p (τ + 1) τ ⟨hτ, by linarith⟩)
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have heq : EqOn (fun s => fwdFlow hX (fwdFlow hX p s) τ) (fun s => fwdFlow hX p (τ + s))
      (Icc 0 1) := fun s hs => by
    simp only; rw [fwdFlow_add hX p hs.1 hτ, add_comm]
  have h1' := h1.congr_of_mem (fun s hs => (heq hs).symm) ⟨le_rfl, zero_le_one⟩
  exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1' h2

end Flow

/-! ## Part 2: the Christoffel acceleration from the inverse metric -/

section Metric

/-- `metricD g x a b d = (∂_d g)(x)(a, b)`, from the Fréchet derivative of `g`. -/
def metricD (g : Form3D) (x a b : E3) : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ b).comp
    ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ g x))

lemma metricD_apply (g : Form3D) (x a b d : E3) : metricD g x a b d = fderiv ℝ g x d a b := rfl

/-- The Koszul functional `w ↦ K_g(x, v)(w)` as a continuous linear map. -/
def kz (g : Form3D) (x v : E3) : E3 →L[ℝ] ℝ :=
  fderiv ℝ g x v v - (1 / 2 : ℝ) • metricD g x v v

lemma kz_apply (g : Form3D) (x v w : E3) : kz g x v w = koszulForm (metricD g) x v w := by
  simp [kz, koszulForm, metricD]

theorem contDiff_kz {g : Form3D} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun p : E3 × E3 => kz g p.1 p.2) := by
  have hD : ContDiff ℝ 1 (fun p : E3 × E3 => fderiv ℝ g p.1) :=
    (hg.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst
  have h1 : ContDiff ℝ 1 (fun p : E3 × E3 => fderiv ℝ g p.1 p.2 p.2) :=
    (hD.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hA1 : ContDiff ℝ 1 (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ ℝ p.2) :=
    (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hA2 : ContDiff ℝ 1
      (fun p : E3 × E3 => ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) p.2) :=
    (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) :
      E3 →L[ℝ] (E3 →L[ℝ] E3 →L[ℝ] ℝ) →L[ℝ] E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ 1 (fun p : E3 × E3 => metricD g p.1 p.2 p.2) :=
    hA1.clm_comp (hA2.clm_comp hD)
  exact h1.sub (h2.const_smul _)

/-- A positive lower bound makes a form an isomorphism onto the dual. -/
lemma exists_equiv_of_coercive {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ w, c * ‖w‖ ^ 2 ≤ B w w) :
    ∃ e : E3 ≃L[ℝ] (E3 →L[ℝ] ℝ), (e : E3 →L[ℝ] E3 →L[ℝ] ℝ) = B := by
  have hinj : Function.Injective (B : E3 →ₗ[ℝ] E3 →L[ℝ] ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hB : B u = 0 := hu
    have h0 := h u
    rw [hB, zero_apply] at h0
    have : ‖u‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ (E3 →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E3)).symm.trans
      (LinearMap.toContinuousLinearMap : (E3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E3 →L[ℝ] ℝ)).finrank_eq
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext u w
  rfl

/-- `g x` is coercive at every point, with a point-dependent constant. -/
def PointwiseCoercive (g : Form3D) : Prop := ∀ x, ∃ c > 0, ∀ w, c * ‖w‖ ^ 2 ≤ g x w w

/-- The Christoffel acceleration `Γ(x, v) = -(g x)⁻¹ K_g(x, v)`. -/
def gamma (g : Form3D) (x v : E3) : E3 := ContinuousLinearMap.inverse (g x) (-kz g x v)

lemma gamma_spec {g : Form3D} (hco : PointwiseCoercive g) (x v w : E3) :
    g x (gamma g x v) w = -kz g x v w := by
  obtain ⟨c, hc, h⟩ := hco x
  obtain ⟨e, he⟩ := exists_equiv_of_coercive hc h
  rw [gamma, ← he, ContinuousLinearMap.inverse_equiv]
  simp

theorem contDiff_gamma {g : Form3D} (hg : ContDiff ℝ 2 g) (hco : PointwiseCoercive g) :
    ContDiff ℝ 1 (fun p : E3 × E3 => gamma g p.1 p.2) := by
  have hinv : ContDiff ℝ 1 (fun x => ContinuousLinearMap.inverse (g x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨c, hc, h⟩ := hco x
    obtain ⟨e, he⟩ := exists_equiv_of_coercive hc h
    have h1 : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g x) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact h1.comp x (hg.of_le (by norm_num)).contDiffAt
  exact (hinv.comp contDiff_fst).clm_apply (contDiff_kz hg).neg

/-- On the closed ball the given `Dg` is the Fréchet derivative. -/
lemma metricD_eq {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : Differentiable ℝ g) {x : E3}
    (hx : x ∈ Metric.closedBall (0 : E3) R) (a b : E3) : Dg x a b = metricD g x a b := by
  have hg' : HasFDerivAt g (fderiv ℝ g x) x := (hd x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => g y a)
      ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).comp (fderiv ℝ g x)) x :=
    (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) a).hasFDerivAt.comp x hg'
  have h1 : HasFDerivAt (fun y => g y a b) (metricD g x a b) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x h2
  exact (uniqueDiff_ball hR hx).eq (hg.deriv x hx a b) h1.hasFDerivWithinAt

lemma koszulForm_eq_kz {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : Differentiable ℝ g) {x : E3}
    (hx : x ∈ Metric.closedBall (0 : E3) R) (v w : E3) :
    koszulForm Dg x v w = kz g x v w := by
  rw [kz_apply]
  simp only [koszulForm, metricD_eq hR hg hd hx]

/-- `c ‖v‖² ≤ 1` bounds `‖v‖` by `1 + 1 / c`. -/
lemma norm_le_of_sq_le {c : ℝ} (hc : 0 < c) {v : E3} (h : c * ‖v‖ ^ 2 ≤ 1) :
    ‖v‖ ≤ 1 + 1 / c := by
  by_contra hlt
  push Not at hlt
  have hc1 : 0 < 1 / c := by positivity
  have h1 : 1 < ‖v‖ := by linarith
  have h2 : 1 < ‖v‖ * c := by
    have : 1 / c < ‖v‖ := by linarith
    rwa [div_lt_iff₀ hc] at this
  nlinarith

/-- The smooth cut-off, `1` on `closedBall 0 |R| × closedBall 0 |V|`. -/
def cutBump (R V : ℝ) : ContDiffBump (0 : E3 × E3) where
  rIn := max |R| |V| + 1
  rOut := max |R| |V| + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

lemma cutBump_eq_one {R V : ℝ} {x v : E3} (hx : ‖x‖ ≤ R) (hv : ‖v‖ ≤ V) :
    cutBump R V (x, v) = 1 := by
  refine (cutBump R V).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  change max ‖x‖ ‖v‖ ≤ max |R| |V| + 1
  have := max_le_max (hx.trans (le_abs_self R)) (hv.trans (le_abs_self V))
  linarith

/-- The cut-off Christoffel acceleration. -/
def cutAccel (R V : ℝ) (g : Form3D) (x v : E3) : E3 := cutBump R V (x, v) • gamma g x v

theorem contDiff_cutAccel {R V : ℝ} {g : Form3D} (hg : ContDiff ℝ 2 g)
    (hco : PointwiseCoercive g) :
    ContDiff ℝ 1 (fun p : E3 × E3 => cutAccel R V g p.1 p.2) :=
  (cutBump R V).contDiff.smul (contDiff_gamma hg hco)

theorem hasCompactSupport_cutAccel (R V : ℝ) (g : Form3D) :
    HasCompactSupport (fun p : E3 × E3 => cutAccel R V g p.1 p.2) :=
  (cutBump R V).hasCompactSupport.smul_right (f' := fun p : E3 × E3 => gamma g p.1 p.2)

/-- The cut-off spray is `C¹` and globally Lipschitz. -/
theorem exists_lipschitz_geoField_cutAccel {R V : ℝ} {g : Form3D} (hg : ContDiff ℝ 2 g)
    (hco : PointwiseCoercive g) : ∃ K, LipschitzWith K (geoField (cutAccel R V g)) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_cutAccel R V g) (contDiff_cutAccel hg hco) one_ne_zero
  exact ⟨max 1 C, LipschitzWith.prod_snd.prodMk hC⟩

theorem contDiff_geoField_cutAccel {R V : ℝ} {g : Form3D} (hg : ContDiff ℝ 2 g)
    (hco : PointwiseCoercive g) : ContDiff ℝ 1 (geoField (cutAccel R V g)) :=
  contDiff_snd.prodMk (contDiff_cutAccel hg hco)

/-- On the shell and below the speed bound the cut-off acceleration solves the geodesic
equation. -/
theorem cutAccel_spec {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M V : ℝ}
    (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hg2 : ContDiff ℝ 2 g)
    (hco : PointwiseCoercive g) {x : E3} (hx : x ∈ outerShell3D r₀ R) {v : E3} (hv : ‖v‖ ≤ V)
    (w : E3) : g x (cutAccel R V g x v) w + koszulForm Dg x v w = 0 := by
  have hb := shell_subset_ball hx
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
  rw [cutAccel, cutBump_eq_one hxR hv, one_smul, gamma_spec hco,
    koszulForm_eq_kz hR hg (hg2.differentiable (by norm_num)) hb]
  ring

end Metric

/-! ## Part 3: the flow package -/

section Package

/-- **Extension hypotheses.** `g₁` and the conformal factor `f` are `C²` on all of `E3`, and
`g₁` has the global lower bound `c₀ ‖w‖² ≤ g₁ x w w`. These are hypotheses on an extension past
the closed ball, not consequences of `CollarMetricBounds`. -/
structure ConformalC2Extension (f : E3 → ℝ) (g₁ : Form3D) (c₀ : ℝ) : Prop where
  metric : ContDiff ℝ 2 g₁
  lower : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w
  factor : ContDiff ℝ 2 f

variable {f : E3 → ℝ} {g₁ : Form3D} {c₀ : ℝ}

lemma ConformalC2Extension.coercive₁ (hE : ConformalC2Extension f g₁ c₀) (hc₀ : 0 < c₀) :
    PointwiseCoercive g₁ := fun x => ⟨c₀, hc₀, hE.lower x⟩

lemma ConformalC2Extension.coercive₂ (hE : ConformalC2Extension f g₁ c₀) (hc₀ : 0 < c₀) :
    PointwiseCoercive (conformalChange f g₁) := fun x =>
  ⟨Real.exp (2 * f x) * c₀, mul_pos (Real.exp_pos _) hc₀, fun w => by
    rw [conformalChange_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE.lower x w) (Real.exp_pos _).le⟩

lemma ConformalC2Extension.contDiff₂ (hE : ConformalC2Extension f g₁ c₀) :
    ContDiff ℝ 2 (conformalChange f g₁) :=
  ((contDiff_const.mul hE.factor).exp).smul hE.metric

/-- The speed bound used by the cut-off: it covers unit vectors of both metrics. -/
def chordV (c₀ c₀' : ℝ) : ℝ := 1 + 1 / c₀ + 1 / c₀'

variable {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R C M c₀' C' M' : ℝ}

/-- The flow package of the conformal pair, from the extension hypotheses. The fields of `g₂` are
cut off at speed `chordV c₀ c₀'` and outside a ball, and `Φ₂` is the forward flow of the cut-off
spray of `g₂ = e^{2f} g₁`. -/
def conformalChordFlowOfMetric (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) :
    ConformalChordFlow g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R where
  a₁ := cutAccel R (chordV c₀ c₀') g₁
  a₂ := cutAccel R (chordV c₀ c₀') (conformalChange f g₁)
  Φ₂ := fwdFlow (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
    hE.contDiff₂ (hE.coercive₂ hc₀)).choose_spec
  DΦ₂ := fun p τ => fderiv ℝ (fun q => fwdFlow (exists_lipschitz_geoField_cutAccel (R := R)
    (V := chordV c₀ c₀') hE.contDiff₂ (hE.coercive₂ hc₀)).choose_spec q τ) p
  V := chordV c₀ c₀'
  speed := fun x hx v hv => by
    have h := hg₁.lower x hx v
    rw [hv] at h
    have := norm_le_of_sq_le hc₀ h
    have : 0 < 1 / c₀' := by positivity
    unfold chordV; linarith
  accel₁ := fun x hx v hv w =>
    cutAccel_spec (hR) hg₁ hE.metric (hE.coercive₁ hc₀) hx hv w
  accel₂ := fun x hx v hv w =>
    cutAccel_spec (hR) hg₂ hE.contDiff₂ (hE.coercive₂ hc₀) hx hv w
  cont_a₁ := (contDiff_cutAccel hE.metric (hE.coercive₁ hc₀)).continuous
  cont_a₂ := (contDiff_cutAccel hE.contDiff₂ (hE.coercive₂ hc₀)).continuous
  semigroup := fun p s hs τ hτ => fwdFlow_add _ p hs hτ
  cont_Φ := continuousOn_fwdFlow_joint _
  cont_D := continuousOn_fderiv_fwdFlow _ (contDiff_geoField_cutAccel hE.contDiff₂
    (hE.coercive₂ hc₀))
  hasFDeriv := fun p τ hτ => hasFDerivAt_fwdFlow_joint _ (contDiff_geoField_cutAccel
    hE.contDiff₂ (hE.coercive₂ hc₀)) hτ
  transport := fun p τ hτ => transport_of_flow _ hτ.le (differentiableAt_fwdFlow _
    (contDiff_geoField_cutAccel hE.contDiff₂ (hE.coercive₂ hc₀)) p hτ.le).hasFDerivAt
  init := fun p => fwdFlow_zero _ p
  D_zero := fun p => by
    simp only [fwdFlow_zero]
    exact fderiv_fun_id
  traj := fun η η' η'' T hη s hs => by
    have hacc : ∀ t ∈ Icc (-T) T,
        η'' t = cutAccel R (chordV c₀ c₀') (conformalChange f g₁) (η t) (η' t) := by
      intro t ht
      have hx := hη.in_shell t ht
      have hv : ‖η' t‖ ≤ chordV c₀ c₀' := by
        have h := hg₂.lower _ hx (η' t)
        rw [hη.unit t ht] at h
        have := norm_le_of_sq_le hc₀' h
        have : 0 < 1 / c₀ := by positivity
        unfold chordV; linarith
      rw [← sub_eq_zero]
      refine metric_eq_zero_of_forall hg₂ hc₀' hx fun u => ?_
      rw [map_sub, sub_apply]
      linear_combination hη.ode t ht u -
        cutAccel_spec hR hg₂ hE.contDiff₂ (hE.coercive₂ hc₀) hx hv u
    have hd : ∀ s ∈ Icc (0 : ℝ) (2 * T),
        HasDerivWithinAt (fun s => (η (s - T), η' (s - T)))
          (geoField (cutAccel R (chordV c₀ c₀') (conformalChange f g₁)) (η (s - T), η' (s - T)))
          (Icc 0 (2 * T)) s := by
      intro s hs
      have := (hasDerivWithinAt_shift hη.hasDeriv_γ s hs).prodMk
        (hasDerivWithinAt_shift hη.hasDeriv_γ' s hs)
      rw [hacc _ (shift_mapsTo hs)] at this
      exact this
    exact fwdFlow_eq_of_solution _ (α := fun s => (η (s - T), η' (s - T))) (by simp) hd hs

/-- **Conformal outer-shell rigidity with the flow package discharged.** From the extension
hypotheses and `CollarGradInjectivity` for the weight of `conformalChordFlowOfMetric`. -/
theorem conformal_outer_shell_rigidity_linear_of_extension_3D (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hc₀ : 0 < c₀) (hc₀' : 0 < c₀') (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hlens : SameShellLensData g₁ (conformalChange f g₁) Dg₁ Dg₂ r₀ R)
    (hinj : CollarGradInjectivity g₁ Dg₁
      (conformalChordFlowOfMetric (hr₀.trans hrR) hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  conditional_conformal_outer_shell_rigidity_linear_3D hr₀ hrR hc₀ hg₁ hg₂ rfl
    (hE.factor.of_le (by norm_num)) hout _ hlens hinj

/-- Any flow package has a uniformly bounded derivative on a compact set of starting points and a
bounded time window: this is the bound a chord weight needs, given a bound `τmax` on chord times. -/
theorem exists_norm_DΦ₂_le
    {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {K : Set (E3 × E3)} (hK : IsCompact K)
    (τmax : ℝ) : ∃ M, ∀ p ∈ K, ∀ τ ∈ Icc (0 : ℝ) τmax, ‖F.DΦ₂ p τ‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (F.cont_D.mono (prod_mono (subset_univ K) Icc_subset_Ici_self))
  exact ⟨M, fun p hp τ hτ => hM (p, τ) ⟨hp, hτ⟩⟩


/-! ### Chord facts for the package: speed and the variational equation -/

/-- Along a `g₂`-unit shell chord, the flow of the package stays in the shell with speed at most
`chordV c₀ c₀'`. -/
theorem chord_flow_mem_and_speed_le (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) {η η' η'' : ℝ → E3} {T : ℝ}
    (hη : IsUnitShellGeodesic3D (conformalChange f g₁) Dg₂ η η' η'' r₀ R T) :
    ∀ s ∈ Icc (0 : ℝ) (2 * T),
      ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ (η (-T), η' (-T)) s).1 ∈
        outerShell3D r₀ R ∧
      ‖((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ (η (-T), η' (-T)) s).2‖ ≤
        chordV c₀ c₀' := by
  intro s hs
  rw [(conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).traj η η' η'' T hη s hs]
  have ht := shift_mapsTo hs
  have hx := hη.in_shell _ ht
  refine ⟨hx, ?_⟩
  have h := hg₂.lower _ hx (η' (s - T))
  rw [hη.unit _ ht] at h
  have := norm_le_of_sq_le hc₀' h
  have : 0 < 1 / c₀ := by positivity
  change ‖η' (s - T)‖ ≤ chordV c₀ c₀'
  unfold chordV; linarith

/-- **Variational equation of the package.** `τ ↦ DΦ₂ p τ` is continuous on `[0, T]` and solves
`Y' = (fderiv X (Φ₂ p τ)) ∘ Y` from the right on `[0, T)`, where `X` is the cut-off spray. -/
theorem varEq_DΦ₂ (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f g₁) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f g₁ c₀) (p : E3 × E3) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p) (Icc 0 T) ∧
    ∀ τ ∈ Ico 0 T, HasDerivWithinAt ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p)
      ((fderiv ℝ (geoField (cutAccel R (chordV c₀ c₀') (conformalChange f g₁)))
        ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ p τ)).comp
        ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p τ)) (Ici τ) τ := by
  set hX := (exists_lipschitz_geoField_cutAccel (R := R) (V := chordV c₀ c₀')
    hE.contDiff₂ (hE.coercive₂ hc₀)).choose_spec
  have hX1 := contDiff_geoField_cutAccel (R := R) (V := chordV c₀ c₀') hE.contDiff₂
    (hE.coercive₂ hc₀)
  obtain ⟨J, hJ0, hJ⟩ := exists_variational hX hX1 p hT
  have hEq : ∀ t ∈ Icc (0 : ℝ) T,
      (conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ p t = J t := fun t ht =>
    (hasFDerivAt_fwdFlow hX hX1 hT hJ0 hJ t ht).fderiv
  refine ⟨fun t ht => ((hJ t ht).continuousWithinAt).congr (fun u hu => hEq u hu) (hEq t ht),
    fun τ hτ => ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.le⟩
  have h := (hJ τ hτ').congr (fun u hu => hEq u hu) (hEq τ hτ')
  rw [← hEq τ hτ'] at h
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ)


/-! ### The conformally flat case `g₂ = e^{2f} ⟨·,·⟩`

The generator below is copied verbatim from `ConformalJacobiWeightPerturbation3D` (#1608), so the
two agree by `rfl` once both are on one branch. -/

section ConformalFlat

open scoped InnerProductSpace

/-- `∂ₓ a₂ δx = ‖v‖² H δx − 2 ⟪v, H δx⟫ v`, with `H = ∇²f (x)`. -/
def confAx (H : E3 →L[ℝ] E3) (v : E3) : E3 →L[ℝ] E3 :=
  (‖v‖ ^ 2) • H - (2 : ℝ) • (((innerSL ℝ v).comp H).smulRight v)

/-- `∂ᵥ a₂ δv = 2 ⟪v, δv⟫ ∇f − 2 ⟪∇f, δv⟫ v − 2 ⟪∇f, v⟫ δv`, with `G = ∇f (x)`. -/
def confAv (G v : E3) : E3 →L[ℝ] E3 :=
  (2 : ℝ) • (innerSL ℝ v).smulRight G - (2 : ℝ) • (innerSL ℝ G).smulRight v -
    (2 * ⟪G, v⟫_ℝ) • ContinuousLinearMap.id ℝ E3

/-- The generator `(δx, δv) ↦ (δv, ∂ₓa₂ δx + ∂ᵥa₂ δv)`. -/
def conformalGen (G : E3) (H : E3 →L[ℝ] E3) (v : E3) : (E3 × E3) →L[ℝ] (E3 × E3) :=
  (ContinuousLinearMap.snd ℝ E3 E3).prod
    ((confAx H v).comp (ContinuousLinearMap.fst ℝ E3 E3) +
      (confAv G v).comp (ContinuousLinearMap.snd ℝ E3 E3))

/-- The conformally flat acceleration `a₂ (x, v) = ‖v‖² ∇f − 2 ⟪∇f, v⟫ v`. -/
def confAccel (f : E3 → ℝ) (x v : E3) : E3 :=
  ‖v‖ ^ 2 • gradient f x - (2 * ⟪gradient f x, v⟫_ℝ) • v

lemma hasFDerivAt_conformalChange_euclid {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (conformalChange f euclid3D)
      ((Real.exp (2 * f x) • ((2 : ℝ) • fderiv ℝ f x)).smulRight (innerSL ℝ)) x :=
  ((hf.hasFDerivAt.const_mul 2).exp).smul_const (innerSL ℝ)

/-- The Christoffel acceleration of `e^{2f} ⟨·,·⟩` is `confAccel f`. -/
theorem gamma_conformal_euclid {f : E3 → ℝ} (hf : Differentiable ℝ f)
    (hco : PointwiseCoercive (conformalChange f euclid3D)) (x v : E3) :
    gamma (conformalChange f euclid3D) x v = confAccel f x v := by
  have hd := (hasFDerivAt_conformalChange_euclid (hf x)).fderiv
  refine ext_inner_right ℝ fun w => ?_
  have h := gamma_spec hco x v w
  rw [kz_apply] at h
  simp only [koszulForm, metricD_apply, hd] at h
  have hg : ∀ u, fderiv ℝ f x u = ⟪gradient f x, u⟫_ℝ := fun u => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hi : ∀ a b : E3, innerSL ℝ a b = ⟪a, b⟫_ℝ := fun _ _ => rfl
  simp only [conformalChange, euclid3D, smul_apply,
    ContinuousLinearMap.smulRight_apply, hi, smul_eq_mul, hg] at h
  have hv : ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
  simp only [confAccel, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hv]
  have he := Real.exp_pos (2 * f x)
  have key : Real.exp (2 * f x) * (⟪gamma (conformalChange f euclid3D) x v, w⟫_ℝ -
      (⟪v, v⟫_ℝ * ⟪gradient f x, w⟫_ℝ - 2 * ⟪gradient f x, v⟫_ℝ * ⟪v, w⟫_ℝ)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 key with h1 | h1
  · exact absurd h1 he.ne'
  · linarith


lemma hasFDerivAt_gradient {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have : DifferentiableAt ℝ (fun y => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f y)) x :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt.comp x hd
  exact this.hasFDerivAt

/-- The derivative of the conformally flat spray is `conformalGen`. -/
theorem hasFDerivAt_geoField_confAccel {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x v : E3) :
    HasFDerivAt (geoField (confAccel f))
      (conformalGen (gradient f x) (fderiv ℝ (gradient f) x) v) (x, v) := by
  have hG : HasFDerivAt (fun p : E3 × E3 => gradient f p.1)
      ((fderiv ℝ (gradient f) x).comp (ContinuousLinearMap.fst ℝ E3 E3)) (x, v) :=
    by
    have h0 := hasFDerivAt_gradient hf x
    have := h0.comp (x, v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v)))
    exact this
  have hS : HasFDerivAt (fun p : E3 × E3 => p.2) (ContinuousLinearMap.snd ℝ E3 E3) (x, v) :=
    hasFDerivAt_snd
  have h1 := hS.norm_sq.smul hG
  have h2 := ((hG.inner ℝ hS).const_mul 2).smul hS
  have h := hS.prodMk (h1.sub h2)
  convert h using 1
  · funext p; simp [geoField, confAccel]
  refine ContinuousLinearMap.ext fun q => ?_
  refine Prod.ext rfl ?_
  simp only [conformalGen, confAx, confAv, inner_gradient_left, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    nsmul_eq_mul, Nat.cast_ofNat, fderivInnerCLM_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply]
  rw [real_inner_comm v ((fderiv ℝ (gradient f) x) q.1)]
  module

/-- On `‖x‖ ≤ R`, `‖v‖ ≤ V` the cut-off spray of `e^{2f} ⟨·,·⟩` has derivative `conformalGen`. -/
theorem fderiv_geoField_cutAccel_conformal {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hco : PointwiseCoercive (conformalChange f euclid3D)) {R V : ℝ} {q : E3 × E3}
    (hx : ‖q.1‖ ≤ R) (hv : ‖q.2‖ ≤ V) :
    fderiv ℝ (geoField (cutAccel R V (conformalChange f euclid3D))) q =
      conformalGen (gradient f q.1) (fderiv ℝ (gradient f) q.1) q.2 := by
  have hball : Metric.ball (0 : E3 × E3) (cutBump R V).rIn ∈ 𝓝 q := by
    refine Metric.isOpen_ball.mem_nhds ?_
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    change max ‖q.1‖ ‖q.2‖ < max |R| |V| + 1
    have := max_le_max (hx.trans (le_abs_self R)) (hv.trans (le_abs_self V))
    linarith
  have hev : geoField (cutAccel R V (conformalChange f euclid3D)) =ᶠ[𝓝 q]
      geoField (confAccel f) := by
    filter_upwards [hball] with p hp
    have h1 : cutBump R V (p.1, p.2) = 1 :=
      (cutBump R V).one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
    simp only [geoField, cutAccel, h1, one_smul,
      gamma_conformal_euclid (hf.differentiable (by norm_num)) hco]
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_geoField_confAccel hf q.1 q.2).fderiv

/-- **Variational equation along a chord, conformally flat case.** For `g₁ = ⟨·,·⟩` and
`g₂ = e^{2f} ⟨·,·⟩`, along a `g₂`-unit shell chord launched at `p = (η (-T), η' (-T))`, the flow
derivative of the package is continuous on `[0, 2T]` and solves
`Y' = conformalGen (∇f xτ) (∇²f xτ) vτ ∘ Y` on `[0, 2T)`, `(xτ, vτ) = Φ₂ p τ`. -/
theorem chord_varEq_conformalGen (hR : 0 < R) (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds euclid3D Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds (conformalChange f euclid3D) Dg₂ r₀ R c₀' C' M')
    (hE : ConformalC2Extension f euclid3D c₀) {η η' η'' : ℝ → E3} {T : ℝ}
    (hη : IsUnitShellGeodesic3D (conformalChange f euclid3D) Dg₂ η η' η'' r₀ R T) :
    ContinuousOn ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ (η (-T), η' (-T)))
      (Icc 0 (2 * T)) ∧
    ∀ τ ∈ Ico 0 (2 * T), HasDerivWithinAt
      ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ (η (-T), η' (-T)))
      ((conformalGen
        (gradient f ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ (η (-T), η' (-T)) τ).1)
        (fderiv ℝ (gradient f)
          ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ (η (-T), η' (-T)) τ).1)
        ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂ (η (-T), η' (-T)) τ).2).comp
        ((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).DΦ₂ (η (-T), η' (-T)) τ))
      (Ici τ) τ := by
  obtain ⟨hc, hd⟩ := varEq_DΦ₂ hR hc₀ hc₀' hg₁ hg₂ hE (η (-T), η' (-T))
    (T := 2 * T) (by linarith [hη.hτ])
  refine ⟨hc, fun τ hτ => ?_⟩
  obtain ⟨hxs, hvs⟩ := chord_flow_mem_and_speed_le hR hc₀ hc₀' hg₁ hg₂ hE hη τ ⟨hτ.1, hτ.2.le⟩
  have hxR : ‖((conformalChordFlowOfMetric hR hc₀ hc₀' hg₁ hg₂ hE).Φ₂
      (η (-T), η' (-T)) τ).1‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using shell_subset_ball hxs
  have h := hd τ hτ
  rwa [fderiv_geoField_cutAccel_conformal hE.factor (hE.coercive₂ hc₀) hxR hvs] at h

/-- With no gradient and Hessian the generator is the flat one, `(δx, δv) ↦ (δv, 0)`. -/
lemma conformalGen_zero (v : E3) :
    conformalGen 0 0 v = (ContinuousLinearMap.snd ℝ E3 E3).prod 0 := by
  refine ContinuousLinearMap.ext fun q => Prod.ext rfl ?_
  simp [conformalGen, confAx, confAv]

/-- Where `f` vanishes near `x`, the generator at `x` is the flat one. -/
lemma conformalGen_eq_flat_of_eventuallyEq_zero {f : E3 → ℝ} {x : E3} (hf : f =ᶠ[𝓝 x] 0)
    (v : E3) : conformalGen (gradient f x) (fderiv ℝ (gradient f) x) v =
      (ContinuousLinearMap.snd ℝ E3 E3).prod 0 := by
  have hg : gradient f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf.eventually_nhds] with y hy
    rw [gradient, (show f =ᶠ[𝓝 y] 0 from hy).fderiv_eq]
    simp
  rw [hg.eq_of_nhds, hg.fderiv_eq]
  simpa using conformalGen_zero v
end ConformalFlat
end Package

end MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
