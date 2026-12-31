/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
public import MathlibExt.Analysis.Scattering.IsometryJets3D

/-!
# Uniqueness of the gauge on the shell (nonlinear boundary rigidity, rung L-B2, part (i))

Two smooth maps `Ψ, Ψ'` of the closed ball (`SphereGauge`s) that both pull a metric `g₂` back to a
metric `g₁` on the shell `τ ≤ ‖z‖ ≤ R` (`0 < τ < R`), and have the same 1-jet on the sphere `S_R`,
agree on the whole shell together with their derivatives.

There is no exponential map in the proof. An isometry satisfies the jet equation
`D²Ψ(u, w) = Γ₂(Ψ)(DΨ u, DΨ w) - DΨ Γ₁(u, w)` (`IsometryJets3D.isometry_fderiv2_bil`), so along a
segment the 1-jet `(Ψ, DΨ)` solves a locally Lipschitz ODE and is determined by its value at one
end (`jet_eq_near`). The set where the 1-jets agree is then open and closed in the connected half
shell `τ < ‖z‖ ≤ R` (`jet_eq_halfShell`); it contains `S_R`, and the inner sphere follows by
continuity.

## Main results

* `jet_eq_near`, `jet_eq_halfShell`: uniqueness of solutions of the jet equation.
* `isCoercive_of_pos`, `isOpen_setOf_isCoercive`: a positive definite form is coercive (finite
  dimension), and coercivity is an open condition along a `C¹` field.
* `gauge_unique`: the theorem above, for `SphereGauge 𝔼 ∞ R`.
* `shell_isometry_unique`: the same for any two maps `C²` near the shell (`0 ≤ τ < R`).
* `gauge_unique_compLayer`: for `ψ₀.compLayer L` and `ψ₀.compLayer L'` the `S_R` jets agree
  automatically, so only the two isometry hypotheses remain.
* `compLayer_jet_shell`, `gauge_unique_compLayer_shell`: the same for a collar first gauge
  `ψ₀ : ShellEmbedding R R` (RULINGS 34, 36), through `ShellEmbedding.comp`.
* `uniqueness_field`: the skeleton field `NonlinearRigidityInputs.uniqueness`, verbatim.

## References

The jet ODE argument is the standard proof that an isometry of a connected manifold is fixed by its
1-jet at one point (do Carmo, *Riemannian Geometry*, Ch. 8, Lemma 3.2 uses the exponential map
instead). Its use for the gauge is P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194 (2021) 1–95,
arXiv:1702.03638. No mathematical novelty is claimed.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearGaugeUniqueness3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.IsometryJets3D

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right side of the 1-jet ODE along the direction `u` at the point `z`. -/
def jetRHS (Γ₁ Γ₂ : E → E →L[ℝ] E →L[ℝ] E) (z u : E) (Y : E × (E →L[ℝ] E)) :
    E × (E →L[ℝ] E) :=
  (Y.2 u, (Γ₂ Y.1 (Y.2 u)).comp Y.2 - Y.2.comp (Γ₁ z u))

/-- The `Γ₂` part of `jetRHS`, as a bilinear map: `u ↦ (Γ₂ X (A u)) ∘ A`. -/
def jetB (Γ₂ : E → E →L[ℝ] E →L[ℝ] E) (Y : E × (E →L[ℝ] E)) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E).flip Y.2).comp ((Γ₂ Y.1).comp Y.2)

theorem jetB_apply (Γ₂ : E → E →L[ℝ] E →L[ℝ] E) (Y : E × (E →L[ℝ] E)) (u : E) :
    jetB Γ₂ Y u = (Γ₂ Y.1 (Y.2 u)).comp Y.2 := by
  ext w; simp [jetB]

theorem contDiffAt_jetB {Γ₂ : E → E →L[ℝ] E →L[ℝ] E} {Y : E × (E →L[ℝ] E)}
    (h : ContDiffAt ℝ 1 Γ₂ Y.1) : ContDiffAt ℝ 1 (jetB Γ₂) Y := by
  unfold jetB
  have h2 : ContDiffAt ℝ 1 (fun Y : E × (E →L[ℝ] E) => Y.2) Y := contDiffAt_snd
  have h1 : ContDiffAt ℝ 1 (fun Y : E × (E →L[ℝ] E) => Γ₂ Y.1) Y := h.comp Y contDiffAt_fst
  exact ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.contDiffAt.comp Y h2).clm_comp
    (h1.clm_comp h2)

/-- **Local uniqueness of the 1-jet.** Two `C²` maps solving the same jet equation on `S`, with the
same 1-jet at `p`, have the same 1-jet at every `q` near `p` whose segment to `p` lies in `S`. -/
theorem jet_eq_near {Ψ Ψ' : E → E} {Γ₁ Γ₂ : E → E →L[ℝ] E →L[ℝ] E} {S : Set E} {p : E}
    (hΨ : ∀ z ∈ S, ContDiffAt ℝ 2 Ψ z) (hΨ' : ∀ z ∈ S, ContDiffAt ℝ 2 Ψ' z)
    (hJ : ∀ z ∈ S, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w))
    (hJ' : ∀ z ∈ S, ∀ u w, fderiv ℝ (fderiv ℝ Ψ') z u w =
      Γ₂ (Ψ' z) (fderiv ℝ Ψ' z u) (fderiv ℝ Ψ' z w) - fderiv ℝ Ψ' z (Γ₁ z u w))
    (hΓ₂ : ContDiffAt ℝ 1 Γ₂ (Ψ p)) (hΓ₁ : ContDiffAt ℝ 1 Γ₁ p)
    (hc : ContinuousWithinAt (fun z => (Ψ z, fderiv ℝ Ψ z)) S p)
    (hc' : ContinuousWithinAt (fun z => (Ψ' z, fderiv ℝ Ψ' z)) S p)
    (h0 : Ψ p = Ψ' p) (h1 : fderiv ℝ Ψ p = fderiv ℝ Ψ' p) :
    ∃ ε > 0, ∀ q, dist q p < ε → segment ℝ p q ⊆ S →
      Ψ q = Ψ' q ∧ fderiv ℝ Ψ q = fderiv ℝ Ψ' q := by
  set Y₀ : E × (E →L[ℝ] E) := (Ψ p, fderiv ℝ Ψ p)
  obtain ⟨K, t, ht, hK⟩ := (contDiffAt_jetB (Y := Y₀) hΓ₂).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ht
  have hcY : ContinuousWithinAt (fun z => (Ψ z, fderiv ℝ Ψ z)) S p := hc
  have hY' : (Ψ' p, fderiv ℝ Ψ' p) = Y₀ := by simp [Y₀, h0, h1]
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.1 hc ρ hρ
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.1 hc' ρ hρ
  obtain ⟨K₁, t₁, ht₁, hK₁⟩ := hΓ₁.exists_lipschitzOnWith
  obtain ⟨δ₀, hδ₀, hδt⟩ := Metric.mem_nhds_iff.1 ht₁
  set δ₃ := min δ₀ 1
  have hδ₃ : 0 < δ₃ := lt_min hδ₀ one_pos
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun q hq hseg => ?_⟩
  set u := q - p
  set c : ℝ → E := fun s => p + s • u
  have hcI : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ S := fun s hs => hseg (by
    rw [segment_eq_image']; exact ⟨s, hs, rfl⟩)
  have hcd : ∀ s ∈ Icc (0 : ℝ) 1, dist (c s) p < min δ₁ (min δ₂ δ₃) := fun s hs => by
    have : dist (c s) p = s * dist q p := by
      simp only [c, u, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
    rw [this]
    calc s * dist q p ≤ 1 * dist q p := by gcongr; exact hs.2
      _ < _ := by rw [one_mul]; exact hq
  have hcder : ∀ s, HasDerivAt c u s := fun s => by
    simpa only [id, one_smul] using ((hasDerivAt_id s).smul_const u).const_add p
  -- the vector field and its Lipschitz constant on `ball Y₀ ρ`
  set M := ‖Γ₁ p‖ + K₁
  set V : ℝ → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun s => jetRHS Γ₁ Γ₂ (c s) u
  have hV : ∀ s ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith (Real.toNNReal ((1 + K + M) * ‖u‖)) (V s) (ball Y₀ ρ) := by
    intro s hs
    have hΓb : ‖Γ₁ (c s)‖ ≤ M := by
      have hd := (hcd s (Ico_subset_Icc_self hs)).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
      have hd0 : dist (c s) p < δ₀ := hd.trans_le (min_le_left _ _)
      have hd1 : dist (c s) p ≤ 1 := hd.le.trans (min_le_right _ _)
      have h := hK₁.dist_le_mul (c s) (hδt (mem_ball.2 hd0)) p (hδt (mem_ball_self hδ₀))
      rw [dist_eq_norm] at h
      have h' : ‖Γ₁ (c s)‖ ≤ ‖Γ₁ p‖ + ‖Γ₁ (c s) - Γ₁ p‖ := by
        have := norm_sub_norm_le (Γ₁ (c s)) (Γ₁ p); linarith
      have hK : (K₁ : ℝ) * dist (c s) p ≤ K₁ := by
        have := K₁.2; nlinarith [dist_nonneg (x := c s) (y := p)]
      simp only [M]; linarith
    refine LipschitzOnWith.of_dist_le_mul fun X hX X' hX' => ?_
    have hB := hK.dist_le_mul X (hρt hX) X' (hρt hX')
    have h2 : dist X.2 X'.2 ≤ dist X X' := by simp [Prod.dist_eq]
    rw [Real.coe_toNNReal _ (by positivity)]
    simp only [V, jetRHS, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_eq_norm, ← _root_.sub_apply]
      calc ‖(X.2 - X'.2) u‖ ≤ ‖X.2 - X'.2‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ dist X X' * ‖u‖ := by rw [← dist_eq_norm]; gcongr
        _ ≤ (1 + K + M) * ‖u‖ * dist X X' := by
          have : 0 ≤ (K : ℝ) + M := by positivity
          nlinarith [mul_nonneg (mul_nonneg this (norm_nonneg u)) (dist_nonneg (x := X) (y := X'))]
    · rw [← jetB_apply, ← jetB_apply, dist_eq_norm]
      have e : jetB Γ₂ X u - X.2.comp (Γ₁ (c s) u) - (jetB Γ₂ X' u - X'.2.comp (Γ₁ (c s) u)) =
          (jetB Γ₂ X - jetB Γ₂ X') u - (X.2 - X'.2).comp (Γ₁ (c s) u) := by
        simp [ContinuousLinearMap.sub_comp]; abel
      rw [e]
      have t1 : ‖(jetB Γ₂ X - jetB Γ₂ X') u‖ ≤ K * dist X X' * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by rw [← dist_eq_norm]; gcongr)
      have t2 : ‖(X.2 - X'.2).comp (Γ₁ (c s) u)‖ ≤ dist X X' * (M * ‖u‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [← dist_eq_norm]
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      calc _ ≤ ‖(jetB Γ₂ X - jetB Γ₂ X') u‖ + ‖(X.2 - X'.2).comp (Γ₁ (c s) u)‖ := norm_sub_le _ _
        _ ≤ K * dist X X' * ‖u‖ + dist X X' * (M * ‖u‖) := add_le_add t1 t2
        _ ≤ (1 + K + M) * ‖u‖ * dist X X' := by
          nlinarith [mul_nonneg (norm_nonneg u) (dist_nonneg (x := X) (y := X'))]
  -- the two trajectories
  have traj : ∀ (Φ : E → E), (∀ z ∈ S, ContDiffAt ℝ 2 Φ z) →
      (∀ z ∈ S, ∀ u w, fderiv ℝ (fderiv ℝ Φ) z u w =
        Γ₂ (Φ z) (fderiv ℝ Φ z u) (fderiv ℝ Φ z w) - fderiv ℝ Φ z (Γ₁ z u w)) →
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (Φ (c s), fderiv ℝ Φ (c s)))
        (V s (Φ (c s), fderiv ℝ Φ (c s))) s := by
    intro Φ hΦ hJΦ s hs
    have hd := hΦ _ (hcI s hs)
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (c s)) (c s) :=
      (hd.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (c s)) (c s) :=
      ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    refine ((h1.comp_hasDerivAt s (hcder s)).prodMk
      (h2.comp_hasDerivAt s (hcder s))).congr_deriv (Prod.ext rfl ?_)
    ext w
    simp [V, jetRHS, hJΦ _ (hcI s hs)]
  have hf := traj Ψ hΨ hJ
  have hg := traj Ψ' hΨ' hJ'
  have hd1 : ∀ s ∈ Icc (0 : ℝ) 1, dist (c s) p < δ₁ := fun s hs =>
    (hcd s hs).trans_le (min_le_left _ _)
  have hd2 : ∀ s ∈ Icc (0 : ℝ) 1, dist (c s) p < δ₂ := fun s hs =>
    (hcd s hs).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heq := ODE_solution_unique_of_mem_Icc_right (v := V) (s := fun _ => ball Y₀ ρ) hV
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => mem_ball.2 (hb₁ (hcI s (Ico_subset_Icc_self hs)) (hd1 s (Ico_subset_Icc_self hs))))
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => mem_ball.2 (hY' ▸ hb₂ (hcI s (Ico_subset_Icc_self hs))
      (hd2 s (Ico_subset_Icc_self hs))))
    (by simp [c, h0, h1])
  have h := heq ⟨zero_le_one, le_rfl⟩
  have hc1 : c 1 = q := by simp [c, u]
  simp only [hc1, Prod.mk.injEq] at h
  exact h

/-- **The jet equation passes to the closure.** -/
theorem jetEq_of_subset_closure {Ψ : E → E} {Γ₁ Γ₂ : E → E →L[ℝ] E →L[ℝ] E} {s t : Set E}
    (hst : s ⊆ t) (hts : t ⊆ closure s) (hΨ : ∀ z ∈ t, ContDiffAt ℝ 2 Ψ z)
    (hΓ₂ : ∀ z ∈ t, ContinuousAt Γ₂ (Ψ z)) (hΓ₁ : ∀ z ∈ t, ContinuousAt Γ₁ z)
    (hJ : ∀ z ∈ s, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w)) :
    ∀ z ∈ t, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w) := by
  intro z hz u w
  have hD : ∀ y ∈ t, ContinuousAt (fderiv ℝ Ψ) y := fun y hy =>
    ((hΨ y hy).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hD2 : ∀ y ∈ t, ContinuousAt (fderiv ℝ (fderiv ℝ Ψ)) y := fun y hy =>
    (((hΨ y hy).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  refine EqOn.of_subset_closure (fun y hy => hJ y hy u w) (fun y hy => ?_) (fun y hy => ?_)
    hst hts hz
  · exact (((hD2 y hy).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  · have hΓ := (hΓ₂ y hy).comp (hΨ y hy).continuousAt
    exact (((hΓ.clm_apply ((hD y hy).clm_apply continuousAt_const)).clm_apply
      ((hD y hy).clm_apply continuousAt_const)).sub ((hD y hy).clm_apply
      (((hΓ₁ y hy).clm_apply continuousAt_const).clm_apply continuousAt_const))).continuousWithinAt

end General

section Coercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive definite form on a finite-dimensional space is coercive. -/
theorem isCoercive_of_pos [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    IsCoercive B := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun u => by simp [Subsingleton.elim u 0]⟩
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    ((B.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn)
  have hv₀' : v₀ ≠ 0 := by
    intro h; simp [h] at hv₀
  refine ⟨B v₀ v₀, hB v₀ hv₀', fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hs : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn.ne']
  have : B v₀ v₀ ≤ B (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin hs
  simp only [map_smul, smul_apply, smul_eq_mul] at this
  have h2 : B u u = ‖u‖ ^ 2 * (‖u‖⁻¹ * (‖u‖⁻¹ * B u u)) := by field_simp
  rw [h2]; nlinarith [sq_nonneg ‖u‖]

/-- A form within `C/2` of a `C`-coercive one is `C/2`-coercive. -/
theorem isCoercive_of_norm_sub_lt {B B' : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C)
    (hB : ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u) (hB' : ‖B' - B‖ < C / 2) : IsCoercive B' := by
  refine ⟨C / 2, by positivity, fun u => ?_⟩
  have h1 : |(B' - B) u u| ≤ ‖B' - B‖ * ‖u‖ * ‖u‖ := by
    rw [← Real.norm_eq_abs]; exact (B' - B).le_opNorm₂ u u
  have h2 : (B' - B) u u = B' u u - B u u := rfl
  have h3 := hB u
  have h4 : ‖B' - B‖ * ‖u‖ * ‖u‖ ≤ C / 2 * ‖u‖ * ‖u‖ := by gcongr
  have := neg_abs_le ((B' - B) u u)
  linarith

/-- Coercivity is an open condition along a `C¹` field of forms. -/
theorem isOpen_setOf_isCoercive {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) :
    IsOpen {x | IsCoercive (g x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨C, hC, hB⟩
  have h := (Metric.tendsto_nhds.1 (hg.continuous.tendsto x)) (C / 2) (by positivity)
  filter_upwards [h] with y hy
  rw [dist_eq_norm] at hy
  exact isCoercive_of_norm_sub_lt hC hB hy

end Coercive

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point is in the closure of `s` if `t • z ∈ s` for `t` near `1` on one side. -/
theorem mem_closure_of_smul {s : Set E} {z : E} {I : Set ℝ} [(𝓝[I] (1 : ℝ)).NeBot]
    (h : ∀ᶠ t in 𝓝[I] (1 : ℝ), t • z ∈ s) : z ∈ closure s := by
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[I] 1) (𝓝 z) := by
    have : Tendsto (fun t : ℝ => t • z) (𝓝 1) (𝓝 z) :=
      (continuous_id.smul continuous_const).tendsto' 1 z (by simp)
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht h

end Closure

section Shell

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The half-open shell `τ < ‖z‖ ≤ R`. -/
def halfShell (τ R : ℝ) : Set 𝔼 := {z | τ < ‖z‖ ∧ ‖z‖ ≤ R}

/-- The half shell is connected: it is the image of `S² × (τ, R]`. -/
theorem isPreconnected_halfShell {τ R : ℝ} (hτ : 0 ≤ τ) : IsPreconnected (halfShell τ R) := by
  have hrank : 1 < Module.rank ℝ 𝔼 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hS := isConnected_sphere hrank (0 : 𝔼) zero_le_one
  have hI : IsPreconnected (Ioc τ R) := isPreconnected_Ioc
  have hP := hS.isPreconnected.prod hI
  have himg : (fun x : 𝔼 × ℝ => x.2 • x.1) '' (sphere (0 : 𝔼) 1 ×ˢ Ioc τ R) = halfShell τ R := by
    ext z
    simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Ioc, halfShell, mem_ofPred_eq,
      Prod.exists]
    constructor
    · rintro ⟨x, s, ⟨hx, hs⟩, rfl⟩
      have : ‖s • x‖ = s := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith)]
      rw [this]; exact hs
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
      refine ⟨‖z‖⁻¹ • z, ‖z‖, ⟨?_, h1, h2⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [← himg]
  exact hP.image _ (by fun_prop)

/-- **1-jets propagate across the half shell.** -/
theorem jet_eq_halfShell {Ψ Ψ' : 𝔼 → 𝔼} {Γ₁ Γ₂ : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼} {U : Set 𝔼} {τ R : ℝ}
    (hτ : 0 ≤ τ) (hU : IsOpen U) (hBU : halfShell τ R ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) (hΨ' : ContDiffOn ℝ 2 Ψ' U)
    (hJ : ∀ z ∈ halfShell τ R, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      Γ₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) - fderiv ℝ Ψ z (Γ₁ z u w))
    (hJ' : ∀ z ∈ halfShell τ R, ∀ u w, fderiv ℝ (fderiv ℝ Ψ') z u w =
      Γ₂ (Ψ' z) (fderiv ℝ Ψ' z u) (fderiv ℝ Ψ' z w) - fderiv ℝ Ψ' z (Γ₁ z u w))
    (hΓ₂ : ∀ z ∈ halfShell τ R, ContDiffAt ℝ 1 Γ₂ (Ψ z))
    (hΓ₁ : ∀ z ∈ halfShell τ R, ContDiffAt ℝ 1 Γ₁ z)
    {p : 𝔼} (hp : p ∈ halfShell τ R) (h0 : Ψ p = Ψ' p) (h1 : fderiv ℝ Ψ p = fderiv ℝ Ψ' p) :
    ∀ z ∈ halfShell τ R, Ψ z = Ψ' z ∧ fderiv ℝ Ψ z = fderiv ℝ Ψ' z := by
  set A := halfShell τ R
  have hc2 : ∀ z ∈ A, ContDiffAt ℝ 2 Ψ z := fun z hz => hΨ.contDiffAt (hU.mem_nhds (hBU hz))
  have hc2' : ∀ z ∈ A, ContDiffAt ℝ 2 Ψ' z := fun z hz => hΨ'.contDiffAt (hU.mem_nhds (hBU hz))
  have hjc : ∀ (Φ : 𝔼 → 𝔼), ContDiffOn ℝ 2 Φ U →
      ContinuousOn (fun z => (Φ z, fderiv ℝ Φ z)) A := fun Φ hΦ =>
    (hΦ.continuousOn.mono hBU).prodMk ((hΦ.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hBU)
  have : PreconnectedSpace A := Subtype.preconnectedSpace (isPreconnected_halfShell hτ)
  set C : Set A := {x | Ψ x = Ψ' x ∧ fderiv ℝ Ψ x = fderiv ℝ Ψ' x}
  have hclosed : IsClosed C := by
    have e : C = {x : A | (Ψ x, fderiv ℝ Ψ x) = (Ψ' x, fderiv ℝ Ψ' x)} := by
      ext x; simp [C, Prod.ext_iff]
    rw [e]
    exact isClosed_eq ((hjc Ψ hΨ).domRestrict) ((hjc Ψ' hΨ').domRestrict)
  have hopen : IsOpen C := by
    rw [Metric.isOpen_iff]
    rintro ⟨x, hx⟩ ⟨hx0, hx1⟩
    obtain ⟨ε, hε, hloc⟩ := jet_eq_near hc2 hc2' hJ hJ' (hΓ₂ x hx) (hΓ₁ x hx)
      ((hjc Ψ hΨ) x hx) ((hjc Ψ' hΨ') x hx) hx0 hx1
    refine ⟨min ε (‖x‖ - τ), lt_min hε (by linarith [hx.1]), fun ⟨y, hy⟩ hyx => ?_⟩
    have hyx' : dist y x < min ε (‖x‖ - τ) := hyx
    refine hloc y (hyx'.trans_le (min_le_left _ _)) fun w hw => ⟨?_, ?_⟩
    · have hd : dist w x ≤ dist y x := by
        have := segment_subset_closedBall_left x y hw
        rw [mem_closedBall, dist_comm x y] at this; exact this
      have h3 : ‖x‖ - ‖w‖ ≤ dist w x := by
        rw [dist_eq_norm]; linarith [norm_sub_norm_le x w, norm_sub_rev x w]
      linarith [min_le_right ε (‖x‖ - τ)]
    · have hconv := convex_closedBall (0 : 𝔼) R
      have := hconv.segment_subset (by simpa using hx.2) (by simpa using hy.2) hw
      simpa using this
  have hne : C.Nonempty := ⟨⟨p, hp⟩, h0, h1⟩
  have huniv := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  intro z hz
  have : (⟨z, hz⟩ : A) ∈ C := huniv ▸ mem_univ _
  exact this

/-- The open shell `τ < ‖z‖ < R`. -/
def openShell (τ R : ℝ) : Set 𝔼 := {z | τ < ‖z‖ ∧ ‖z‖ < R}

theorem isOpen_openShell (τ R : ℝ) : IsOpen (openShell τ R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem openShell_subset_halfShell (τ R : ℝ) : openShell τ R ⊆ halfShell τ R :=
  fun _ hz => ⟨hz.1, hz.2.le⟩

theorem halfShell_subset_outerShell (τ R : ℝ) : halfShell τ R ⊆ outerShell3D τ R :=
  fun _ hz => ⟨hz.1.le, hz.2⟩

theorem outerShell_subset_closedBall (τ R : ℝ) : outerShell3D τ R ⊆ closedBall (0 : 𝔼) R :=
  fun _ hz => by simpa using hz.2

/-- `S_R` is in the closure of the open shell. -/
theorem halfShell_subset_closure {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R) :
    halfShell τ R ⊆ closure (openShell τ R) := by
  intro z hz
  rcases hz.2.lt_or_eq with h | h
  · exact subset_closure ⟨hz.1, h⟩
  have hR : 0 < R := hτ.trans_lt hτR
  refine mem_closure_of_smul (I := Iio 1) ?_
  have h1 : τ / R < 1 := (div_lt_one hR).2 hτR
  filter_upwards [Ioo_mem_nhdsLT h1] with t ht
  have ht0 : 0 ≤ t := (div_nonneg hτ hR.le).trans ht.1.le
  have hn : ‖t • z‖ = t * R := by rw [norm_smul, Real.norm_of_nonneg ht0, h]
  refine ⟨?_, ?_⟩ <;> rw [hn]
  · exact (div_lt_iff₀ hR).1 ht.1
  · nlinarith [ht.2]

/-- The centre is in the closure of the punctured ball. -/
theorem zero_mem_closure_halfShell {R : ℝ} (hR : 0 < R) : (0 : 𝔼) ∈ closure (halfShell 0 R) := by
  set e : 𝔼 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have ht : Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • e) (𝓝 0) (𝓝 ((0 : ℝ) • e)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht'
  have hn : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht'.1.le]
  refine ⟨?_, ?_⟩ <;> rw [hn]
  · exact ht'.1
  · exact ht'.2.le

/-- `S_τ` is in the closure of the half shell. -/
theorem outerShell_subset_closure {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R) :
    outerShell3D τ R ⊆ closure (halfShell τ R) := by
  intro z hz
  rcases hz.1.lt_or_eq with h | h
  · exact subset_closure ⟨h, hz.2⟩
  rcases hτ.lt_or_eq with hτ | hτ
  · refine mem_closure_of_smul (I := Ioi 1) ?_
    have h1 : 1 < R / τ := (one_lt_div hτ).2 hτR
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    have hn : ‖t • z‖ = t * τ := by rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), ← h]
    refine ⟨?_, ?_⟩ <;> rw [hn]
    · nlinarith [ht.1]
    · exact ((lt_div_iff₀ hτ).1 ht.2).le
  · subst hτ
    have hz0 : z = 0 := norm_eq_zero.1 h.symm
    rw [hz0]
    exact zero_mem_closure_halfShell hτR

/-- The image of the closed ball under a `SphereGauge` lies in the closed ball. -/
theorem gauge_norm_le {R : ℝ} (Ψ : SphereGauge 𝔼 ∞ R) {z : 𝔼} (hz : ‖z‖ ≤ R) :
    ‖Ψ.toFun z‖ ≤ R := by
  have : Ψ.toFun z ∈ Ψ.toFun '' closedBall (0 : 𝔼) R := mem_image_of_mem _ (by simpa using hz)
  rw [Ψ.image_closedBall] at this
  simpa using this

/-- A metric on the closed ball is coercive on an open neighbourhood of it. -/
theorem exists_open_coercive {g : Form3D} {R : ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : IsMetricOnBall g R) :
    ∃ W : Set 𝔼, IsOpen W ∧ closedBall (0 : 𝔼) R ⊆ W ∧ ∀ x ∈ W, IsCoercive (g x) :=
  ⟨{x | IsCoercive (g x)}, isOpen_setOf_isCoercive (hg.of_le (WithTop.coe_le_coe.2 le_top)),
    fun x hx => isCoercive_of_pos (hm.2 x (by simpa using hx)), fun _ hx => hx⟩

/-- **The jet equation of an isometry on the half shell.** `Ψ` is `C²` on an open `U` containing
the shell, keeps the shell in the closed ball and pulls `g₂` back to `g₁` there. -/
theorem shell_jetEq {g₁ g₂ : Form3D} {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hm₁ : IsMetricOnBall g₁ R)
    (hg₂ : ContDiff ℝ ∞ g₂) (hm₂ : IsMetricOnBall g₂ R) {Ψ : 𝔼 → 𝔼} {U : Set 𝔼}
    (hU : IsOpen U) (hsU : outerShell3D τ R ⊆ U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (hball : ∀ z ∈ outerShell3D τ R, ‖Ψ z‖ ≤ R)
    (hiso : ∀ z ∈ outerShell3D τ R, ∀ u w : 𝔼,
      g₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) = g₁ z u w) :
    ∀ z ∈ halfShell τ R, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      christoffelBil g₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) -
        fderiv ℝ Ψ z (christoffelBil g₁ z u w) := by
  obtain ⟨W₁, hW₁, hBW₁, hco₁⟩ := exists_open_coercive hg₁ hm₁
  obtain ⟨W₂, hW₂, hBW₂, hco₂⟩ := exists_open_coercive hg₂ hm₂
  have h2 : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hΓ₁ := contDiffOn_christoffelBil hW₁ (n := 1) (hg₁.of_le h2).contDiffOn hco₁
  have hΓ₂ := contDiffOn_christoffelBil hW₂ (n := 1) (hg₂.of_le h2).contDiffOn hco₂
  have hhs : halfShell τ R ⊆ outerShell3D τ R := halfShell_subset_outerShell τ R
  have hos : openShell τ R ⊆ outerShell3D τ R := (openShell_subset_halfShell τ R).trans hhs
  have hΨ2 : ∀ z ∈ outerShell3D τ R, ContDiffAt ℝ 2 Ψ z := fun z hz =>
    hΨ.contDiffAt (hU.mem_nhds (hsU hz))
  have hO : ∀ z ∈ openShell τ R, ∀ u w, fderiv ℝ (fderiv ℝ Ψ) z u w =
      christoffelBil g₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) -
        fderiv ℝ Ψ z (christoffelBil g₁ z u w) := by
    intro z hz u w
    obtain ⟨c₁, hc₁, h₁⟩ := hco₁ z (hBW₁ (by simpa using hz.2.le))
    obtain ⟨c₂, hc₂, h₂⟩ := hco₂ _ (hBW₂ (by simpa using hball z (hos hz)))
    exact isometry_fderiv2_bil (isOpen_openShell τ R) (hΨ.mono (hos.trans hsU))
      (fun y hy a b => hiso y (hos hy) a b) hz
      ((hg₁.differentiable (by simp)) z) ((hg₂.differentiable (by simp)) _)
      hc₁ (fun v => by nlinarith [h₁ v]) hc₂ (fun v => by nlinarith [h₂ v])
      (fun a b => hm₂.1 _ a b) u w
  refine jetEq_of_subset_closure (openShell_subset_halfShell τ R)
    (halfShell_subset_closure hτ hτR) (fun z hz => hΨ2 z (hhs hz))
    (fun z hz => ?_) (fun z hz => ?_) hO
  · have hb : Ψ z ∈ W₂ := hBW₂ (by simpa using hball z (hhs hz))
    exact (hΓ₂.contDiffAt (hW₂.mem_nhds hb)).continuousAt
  · have hb : z ∈ W₁ := hBW₁ (by simpa using hz.2)
    exact (hΓ₁.contDiffAt (hW₁.mem_nhds hb)).continuousAt

/-- **Uniqueness of a shell isometry from its 1-jet on `S_R` (L-B2, part (i)).** Two maps that are
`C²` on an open set containing the shell `τ ≤ ‖z‖ ≤ R` (`0 ≤ τ < R`), keep it in the closed ball,
pull `g₂` back to `g₁` on it and have the same value and derivative at every point of `S_R` agree on
the shell, with their derivatives. -/
theorem shell_isometry_unique {g₁ g₂ : Form3D} {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hm₁ : IsMetricOnBall g₁ R)
    (hg₂ : ContDiff ℝ ∞ g₂) (hm₂ : IsMetricOnBall g₂ R) {Ψ Ψ' : 𝔼 → 𝔼} {U : Set 𝔼}
    (hU : IsOpen U) (hsU : outerShell3D τ R ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) (hΨ' : ContDiffOn ℝ 2 Ψ' U)
    (hball : ∀ z ∈ outerShell3D τ R, ‖Ψ z‖ ≤ R) (hball' : ∀ z ∈ outerShell3D τ R, ‖Ψ' z‖ ≤ R)
    (hiso : ∀ z ∈ outerShell3D τ R, ∀ u w : 𝔼,
      g₂ (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) = g₁ z u w)
    (hiso' : ∀ z ∈ outerShell3D τ R, ∀ u w : 𝔼,
      g₂ (Ψ' z) (fderiv ℝ Ψ' z u) (fderiv ℝ Ψ' z w) = g₁ z u w)
    (hval : ∀ z : 𝔼, ‖z‖ = R → Ψ z = Ψ' z)
    (hjet : ∀ z : 𝔼, ‖z‖ = R → fderiv ℝ Ψ z = fderiv ℝ Ψ' z) :
    ∀ z ∈ outerShell3D τ R, Ψ z = Ψ' z ∧ fderiv ℝ Ψ z = fderiv ℝ Ψ' z := by
  obtain ⟨W₁, hW₁, hBW₁, hco₁⟩ := exists_open_coercive hg₁ hm₁
  obtain ⟨W₂, hW₂, hBW₂, hco₂⟩ := exists_open_coercive hg₂ hm₂
  have h2 : ((1 : WithTop ℕ∞) + 1) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hΓ₁ := contDiffOn_christoffelBil hW₁ (n := 1) (hg₁.of_le h2).contDiffOn hco₁
  have hΓ₂ := contDiffOn_christoffelBil hW₂ (n := 1) (hg₂.of_le h2).contDiffOn hco₂
  have hhs : halfShell τ R ⊆ outerShell3D τ R := halfShell_subset_outerShell τ R
  set p : 𝔼 := R • EuclideanSpace.single 0 1
  have hpn : ‖p‖ = R := by
    simp [p, norm_smul, Real.norm_of_nonneg (hτ.trans_lt hτR).le]
  have hp : p ∈ halfShell τ R := ⟨hpn ▸ hτR, hpn.le⟩
  have hH := jet_eq_halfShell hτ hU (hhs.trans hsU) hΨ hΨ'
    (shell_jetEq hτ hτR hg₁ hm₁ hg₂ hm₂ hU hsU hΨ hball hiso)
    (shell_jetEq hτ hτR hg₁ hm₁ hg₂ hm₂ hU hsU hΨ' hball' hiso')
    (fun z hz => hΓ₂.contDiffAt (hW₂.mem_nhds (hBW₂ (by simpa using hball z (hhs hz)))))
    (fun z hz => hΓ₁.contDiffAt (hW₁.mem_nhds (hBW₁ (by simpa using hz.2)))) hp
    (hval p hpn) (hjet p hpn)
  have hj : ∀ Φ : 𝔼 → 𝔼, ContDiffOn ℝ 2 Φ U →
      ContinuousOn (fun z => (Φ z, fderiv ℝ Φ z)) (outerShell3D τ R) := fun Φ hΦ =>
    (hΦ.continuousOn.mono hsU).prodMk
      ((hΦ.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hsU)
  intro z hz
  have := EqOn.of_subset_closure (f := fun z => (Ψ z, fderiv ℝ Ψ z))
    (g := fun z => (Ψ' z, fderiv ℝ Ψ' z))
    (fun y hy => Prod.ext (hH y hy).1 (hH y hy).2) (hj _ hΨ) (hj _ hΨ')
    hhs (outerShell_subset_closure hτ hτR) hz
  exact Prod.ext_iff.1 this

/-- **Uniqueness of the gauge on the shell, `SphereGauge` form.** Values on `S_R` agree because
both maps fix it. -/
theorem gauge_unique {g₁ g₂ : Form3D} {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hm₁ : IsMetricOnBall g₁ R)
    (hg₂ : ContDiff ℝ ∞ g₂) (hm₂ : IsMetricOnBall g₂ R) (Ψ Ψ' : SphereGauge 𝔼 ∞ R)
    (hiso : ∀ z ∈ outerShell3D τ R, ∀ u w : 𝔼,
      g₂ (Ψ.toFun z) (fderiv ℝ Ψ.toFun z u) (fderiv ℝ Ψ.toFun z w) = g₁ z u w)
    (hiso' : ∀ z ∈ outerShell3D τ R, ∀ u w : 𝔼,
      g₂ (Ψ'.toFun z) (fderiv ℝ Ψ'.toFun z u) (fderiv ℝ Ψ'.toFun z w) = g₁ z u w)
    (hjet : ∀ z : 𝔼, ‖z‖ = R → fderiv ℝ Ψ.toFun z = fderiv ℝ Ψ'.toFun z) :
    ∀ z ∈ outerShell3D τ R, Ψ.toFun z = Ψ'.toFun z ∧
      fderiv ℝ Ψ.toFun z = fderiv ℝ Ψ'.toFun z := by
  have hc2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hsh : outerShell3D τ R ⊆ Ψ.source ∩ Ψ'.source := fun z hz =>
    ⟨Ψ.closedBall_subset (outerShell_subset_closedBall τ R hz),
      Ψ'.closedBall_subset (outerShell_subset_closedBall τ R hz)⟩
  exact shell_isometry_unique hτ hτR hg₁ hm₁ hg₂ hm₂
    (Ψ.isOpen_source.inter Ψ'.isOpen_source) hsh
    ((Ψ.contDiffOn.mono inter_subset_left).of_le hc2)
    ((Ψ'.contDiffOn.mono inter_subset_right).of_le hc2)
    (fun z hz => gauge_norm_le Ψ hz.2) (fun z hz => gauge_norm_le Ψ' hz.2) hiso hiso'
    (fun z hz => by rw [Ψ.fix_sphere z hz, Ψ'.fix_sphere z hz]) hjet

/-- On `S_R` a `ψ₀.compLayer L` has the value and the derivative of `ψ₀`. -/
theorem compLayer_jet {R : ℝ} (hR : 0 < R) (ψ₀ : SphereGauge 𝔼 ∞ R) (L : LayerDiffeo 𝔼 ∞ R)
    {z : 𝔼} (hz : ‖z‖ = R) :
    (ψ₀.compLayer L).toFun z = ψ₀.toFun z ∧
      fderiv ℝ (ψ₀.compLayer L).toFun z = fderiv ℝ ψ₀.toFun z := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hLz : L.toHomeomorph z = z := L.fix z hz.ge
  have hsrc : z ∈ ψ₀.source := ψ₀.closedBall_subset (by simpa using hz.le)
  have h0 : DifferentiableAt ℝ ψ₀.toFun (L.toHomeomorph z) := by
    rw [hLz]
    exact (ψ₀.contDiffOn.contDiffAt (ψ₀.isOpen_source.mem_nhds hsrc)).differentiableAt
      (by simp)
  have hdL : fderiv ℝ L.toHomeomorph z = ContinuousLinearMap.id ℝ 𝔼 :=
    fderiv_eq_id_of_fix hn L.contDiff hR L.fix hz.ge
  refine ⟨by simp [SphereGauge.compLayer_toFun, hLz], ?_⟩
  rw [SphereGauge.compLayer_toFun, fderiv_comp z h0 (L.differentiable hn z), hdL, hLz]
  rfl

/-- **Uniqueness of the gauge, layer-map form** (the corollary for `ψ₀.compLayer L` and
`ψ₀.compLayer L'`): the `S_R` jets agree automatically, so only the isometry hypotheses remain. -/
theorem gauge_unique_compLayer {g₁ g₂ : Form3D} {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hm₁ : IsMetricOnBall g₁ R)
    (hg₂ : ContDiff ℝ ∞ g₂) (hm₂ : IsMetricOnBall g₂ R) (ψ₀ : SphereGauge 𝔼 ∞ R)
    (L L' : LayerDiffeo 𝔼 ∞ R)
    (hiso : ∀ z ∈ outerShell3D τ R, pull (ψ₀.compLayer L).toFun g₂ z = g₁ z)
    (hiso' : ∀ z ∈ outerShell3D τ R, pull (ψ₀.compLayer L').toFun g₂ z = g₁ z) :
    ∀ z ∈ outerShell3D τ R, (ψ₀.compLayer L).toFun z = (ψ₀.compLayer L').toFun z ∧
      fderiv ℝ (ψ₀.compLayer L).toFun z = fderiv ℝ (ψ₀.compLayer L').toFun z := by
  have hR : 0 < R := hτ.trans_lt hτR
  refine gauge_unique hτ hτR hg₁ hm₁ hg₂ hm₂ _ _
    (fun z hz u w => by simpa only [pull_apply] using congrArg (fun F => F u w) (hiso z hz))
    (fun z hz u w => by simpa only [pull_apply] using congrArg (fun F => F u w) (hiso' z hz))
    (fun z hz => ?_)
  rw [(compLayer_jet hR ψ₀ L hz).2, (compLayer_jet hR ψ₀ L' hz).2]

/-- **RULING 34/36 form of `compLayer_jet`**: for a COLLAR first gauge `ψ₀ : ShellEmbedding R R`
and a layer map `L` fixing `‖z‖ ≥ R`, the composite has the value and derivative of `ψ₀` on
`S_R`. -/
theorem compLayer_jet_shell {R : ℝ} (hR : 0 < R) (ψ₀ : ShellEmbedding R R) (L : LayerDiffeo 𝔼 ∞ R)
    {σ' : ℝ} (h : ∀ z ∈ outerShell3D σ' R, L.toHomeomorph z ∈ ψ₀.source) {z : 𝔼} (hz : ‖z‖ = R) :
    (ψ₀.comp L le_rfl h).toFun z = ψ₀.toFun z ∧
      fderiv ℝ (ψ₀.comp L le_rfl h).toFun z = fderiv ℝ ψ₀.toFun z :=
  ShellEmbedding.comp_eq hR ψ₀ L le_rfl h hz.ge hz.le

/-- **RULING 34/36 form of `gauge_unique_compLayer`**: two composites `ψ₀ ∘ L`, `ψ₀ ∘ L'` of a
collar first gauge with layer maps, both isometries `g₁ → g₂` on the shell `τ ≤ ‖z‖ ≤ R`, agree
there with their derivatives. Only the `S_R` jets of `ψ₀` are used (they are shared), not that
`ψ₀` fixes `S_R`. -/
theorem gauge_unique_compLayer_shell {g₁ g₂ : Form3D} {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hm₁ : IsMetricOnBall g₁ R)
    (hg₂ : ContDiff ℝ ∞ g₂) (hm₂ : IsMetricOnBall g₂ R) (ψ₀ : ShellEmbedding R R)
    (L L' : LayerDiffeo 𝔼 ∞ R)
    (h : ∀ z ∈ outerShell3D τ R, L.toHomeomorph z ∈ ψ₀.source)
    (h' : ∀ z ∈ outerShell3D τ R, L'.toHomeomorph z ∈ ψ₀.source)
    (hiso : ∀ z ∈ outerShell3D τ R, pull (ψ₀.comp L le_rfl h).toFun g₂ z = g₁ z)
    (hiso' : ∀ z ∈ outerShell3D τ R, pull (ψ₀.comp L' le_rfl h').toFun g₂ z = g₁ z) :
    ∀ z ∈ outerShell3D τ R, (ψ₀.comp L le_rfl h).toFun z = (ψ₀.comp L' le_rfl h').toFun z ∧
      fderiv ℝ (ψ₀.comp L le_rfl h).toFun z = fderiv ℝ (ψ₀.comp L' le_rfl h').toFun z := by
  have hR : 0 < R := hτ.trans_lt hτR
  set Ψ := ψ₀.comp L le_rfl h
  set Ψ' := ψ₀.comp L' le_rfl h'
  have hc2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hsh : outerShell3D τ R ⊆ Ψ.source ∩ Ψ'.source := fun z hz =>
    ⟨Ψ.shell_subset hz, Ψ'.shell_subset hz⟩
  exact shell_isometry_unique hτ hτR hg₁ hm₁ hg₂ hm₂
    (Ψ.isOpen_source.inter Ψ'.isOpen_source) hsh
    ((Ψ.contDiffOn.mono inter_subset_left).of_le hc2)
    ((Ψ'.contDiffOn.mono inter_subset_right).of_le hc2)
    (fun z hz => Ψ.mapsTo_ball z (Ψ.shell_subset hz) hz.2)
    (fun z hz => Ψ'.mapsTo_ball z (Ψ'.shell_subset hz) hz.2)
    (fun z hz u w => by simpa only [pull_apply] using congrArg (fun F => F u w) (hiso z hz))
    (fun z hz u w => by simpa only [pull_apply] using congrArg (fun F => F u w) (hiso' z hz))
    (fun z hz => (compLayer_jet_shell hR ψ₀ L h hz).1.trans
      (compLayer_jet_shell hR ψ₀ L' h' hz).1.symm)
    (fun z hz => (compLayer_jet_shell hR ψ₀ L h hz).2.trans
      (compLayer_jet_shell hR ψ₀ L' h' hz).2.symm)

/-- **The skeleton field `uniqueness`** (`NonlinearRigidityInputs.uniqueness`, L-B2), verbatim.
`PairHyp` is used only for the smoothness and positivity of `g₁, g₂` and `0 ≤ r₀`;
`GoodFirstGauge` is not used. -/
theorem uniqueness_field {g₁ : Form3D} {Dg₁ : DForm3D} {g₂ : Form3D} {Dg₂ : DForm3D} {r₀ R : ℝ} :
    PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ ∈ Icc r₀ R, ∀ Ψ Ψ' : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    IsLevelMap g₁ g₂ ψ₀ τ Ψ' → ∀ z ∈ outerShell3D τ R,
      Ψ.toFun z = Ψ'.toFun z ∧ fderiv ℝ Ψ.toFun z = fderiv ℝ Ψ'.toFun z := by
  intro H ψ₀ _ τ hτ Ψ Ψ' hL hL'
  have hval : ∀ z : 𝔼, ‖z‖ = R → Ψ.toFun z = Ψ'.toFun z ∧
      fderiv ℝ Ψ.toFun z = fderiv ℝ Ψ'.toFun z := fun z hz =>
    ⟨(hL.1 z hz).1.trans (hL'.1 z hz).1.symm, (hL.1 z hz).2.trans (hL'.1 z hz).2.symm⟩
  rcases hτ.2.lt_or_eq with hτR | hτR
  · have hc2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    have hsh : outerShell3D τ R ⊆ Ψ.source ∩ Ψ'.source := fun z hz =>
      ⟨Ψ.shell_subset hz, Ψ'.shell_subset hz⟩
    refine shell_isometry_unique (H.nonneg.trans hτ.1) hτR H.smooth₁ H.metric₁ H.smooth₂
      H.metric₂ (Ψ.isOpen_source.inter Ψ'.isOpen_source) hsh
      ((Ψ.contDiffOn.mono inter_subset_left).of_le hc2)
      ((Ψ'.contDiffOn.mono inter_subset_right).of_le hc2)
      (fun z hz => Ψ.mapsTo_ball z (Ψ.shell_subset hz) hz.2)
      (fun z hz => Ψ'.mapsTo_ball z (Ψ'.shell_subset hz) hz.2)
      (fun z hz u w => by simpa only [pull_apply] using congrArg (fun F => F u w) (hL.2.1 z hz))
      (fun z hz u w => by simpa only [pull_apply] using congrArg (fun F => F u w) (hL'.2.1 z hz))
      (fun z hz => (hval z hz).1) (fun z hz => (hval z hz).2)
  · intro z hz
    subst hτR
    exact hval z (le_antisymm hz.2 hz.1)

end Shell

end MathlibExt.Analysis.Scattering.NonlinearGaugeUniqueness3D
