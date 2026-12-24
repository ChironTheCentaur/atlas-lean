/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PatchRungeApprox3D
public import MathlibExt.Analysis.Scattering.IsakovJumpUniquenessOuter3D

/-!
# Isakov's exposed-point step from data on one boundary patch

`IsakovJumpUniqueness3D.isakov_not_exposed` excludes exposed boundary points of an inclusion from
FULL Dirichlet-to-Neumann data. Here the data are given only for boundary values supported on an
open patch `U` of `∂Q_L`, and the inclusions may touch `∂Q_L` away from the patch.

Two changes are needed.

1. **Zero trace.** The singular solution `G₂(·, y)` of the old proof has the trace of the Newtonian
   kernel on all of `∂Q_L`. Lifts of patch data vanish on the hidden part of `∂Q_L`, so they cannot
   approximate it near a point where an inclusion touches `∂Q_L`. `exists_singular_solution_zero`
   subtracts the `γ₂`-harmonic lift of `(1 - ψ) Φ(· - y)`, `ψ` a bump at the exposed point: the
   result is in `H¹₀(Q_L)`, and the energy of the correction is still bounded uniformly in `y`.
2. **Interior exposed points.** The bump `ψ` must fit in the open cube, so the exposed point must
   not lie on `∂Q_L`. `exists_exposed_point_mem` gives an exposed point inside the open set `Ω`.

## Attribution

Isakov 1988 (singular solutions for inclusions). The patch version and the Lean proofs are ours.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D

open MeasureTheory Filter Topology Metric Set Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.IsakovSingularSolution3D
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D
  (fundSol singKernel IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D
  (gradFund norm_gradFund_sq singKernel_le_of_le hasFDerivAt_fundSol_sub IsakovNearFarData
    isakov_monotone_exclusion)
open MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D (div_gradFund_eq_zero)
open MathlibExt.Analysis.Scattering.IsakovTopology3D
  (outerComp isOpen_outerComp outerComp_comm)
open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D (openBox3 isOpen_openBox3)
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
open MathlibExt.Analysis.Scattering.PatchRungeApprox3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D

/-! ### Section 1: exposed points inside `Ω` -/

/-- **Exposed boundary point inside `Ω`** (as `exists_exposed_point`, keeping `x₀ ∈ Ω`). If
`D₁ ⊄ D̄₂` (with `D₁ ⊆ Ω`) and `Ω \ D̄₂` is preconnected, then some `x₀ ∈ ∂D₁ ∩ Ω` lies in the
closure of the outer component and outside `D̄₂`. -/
theorem exists_exposed_point_mem {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hD₁Ω : D₁ ⊆ Ω)
    (hconn : IsPreconnected (Ω \ closure D₂)) (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hnot : ¬ D₁ ⊆ closure D₂) :
    ∃ x₀ ∈ frontier D₁, x₀ ∈ Ω ∧ x₀ ∈ closure (outerComp Ω D₁ D₂ p) ∧ x₀ ∉ closure D₂ := by
  set W := Ω \ closure D₂
  set G := outerComp Ω D₁ D₂ p
  have hGo : IsOpen G := isOpen_outerComp hΩ p
  have hGsub : G ⊆ Ω \ (closure D₁ ∪ closure D₂) := connectedComponentIn_subset _ _
  have hGW : G ⊆ W := fun x hx => ⟨(hGsub hx).1, fun h => (hGsub hx).2 (Or.inr h)⟩
  have hGD : ∀ x ∈ G, x ∉ closure D₁ := fun x hx h => (hGsub hx).2 (Or.inl h)
  obtain ⟨z, hzD, hzc⟩ := not_subset.mp hnot
  -- `G` is not all of `W`: it misses `z ∈ D₁`
  have hWG : ¬ W ⊆ G := fun h => hGD z (h ⟨hD₁Ω hzD, hzc⟩) (subset_closure hzD)
  have hpG : p ∈ G := mem_connectedComponentIn hp
  -- so `closure G ∩ W ⊄ G`
  have hnc : ¬ closure G ∩ W ⊆ G := fun h =>
    hWG (hconn.subset_of_closure_inter_subset hGo ⟨p, hGW hpG, hpG⟩ h)
  obtain ⟨x₀, ⟨hx₀G, hx₀W⟩, hx₀n⟩ := not_subset.mp hnc
  refine ⟨x₀, ?_, hx₀W.1, hx₀G, hx₀W.2⟩
  -- `x₀ ∈ D̄₁`: otherwise a ball around it lies in `Ω \ (D̄₁ ∪ D̄₂)`, meets `G`, so lies in `G`
  have hx₀D : x₀ ∈ closure D₁ := by
    by_contra hc
    have hopen : IsOpen (Ω \ (closure D₁ ∪ closure D₂)) :=
      hΩ.sdiff (isClosed_closure.union isClosed_closure)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀W.1, fun h => h.elim hc hx₀W.2⟩
    obtain ⟨q, hqG, hqb⟩ := Metric.mem_closure_iff.mp hx₀G ε hε
    have hqb' : q ∈ ball x₀ ε := by rw [mem_ball, dist_comm]; exact hqb
    have hsub : ball x₀ ε ⊆ G := by
      have hq : connectedComponentIn (Ω \ (closure D₁ ∪ closure D₂)) q = G :=
        connectedComponentIn_eq hqG |>.symm
      rw [← hq]
      exact (convex_ball x₀ ε).isPreconnected.subset_connectedComponentIn hqb' hball
    exact hx₀n (hsub (mem_ball_self hε))
  -- `x₀ ∉ interior D₁`: every neighbourhood meets `G`, which avoids `D̄₁`
  refine ⟨hx₀D, fun hint => ?_⟩
  obtain ⟨q, hqi, hqG⟩ := mem_closure_iff.mp hx₀G _ isOpen_interior hint
  exact hGD q hqG (subset_closure (interior_subset hqi))

/-- **Isakov's topology step** (only exposed points inside `Ω` matter). With
`Ω \ D̄₁` and `Ω \ D̄₂` preconnected, if no boundary point of
either inclusion inside `Ω` is exposed (in the closure of the outer component and outside the other
closure), the closures coincide. -/
theorem isakov_closure_eq_mem {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hD₁Ω : D₁ ⊆ Ω)
    (hD₂Ω : D₂ ⊆ Ω) (hc₁ : IsPreconnected (Ω \ closure D₁))
    (hc₂ : IsPreconnected (Ω \ closure D₂)) (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hex₁ : ∀ x₀ ∈ frontier D₁, x₀ ∈ Ω → x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₂)
    (hex₂ : ∀ x₀ ∈ frontier D₂, x₀ ∈ Ω → x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₁) :
    closure D₁ = closure D₂ := by
  have h₁ : D₁ ⊆ closure D₂ := by
    by_contra hn
    obtain ⟨x₀, hf, hO, hG, hn2⟩ := exists_exposed_point_mem hΩ hD₁Ω hc₂ hp hn
    exact hn2 (hex₁ x₀ hf hO hG)
  have h₂ : D₂ ⊆ closure D₁ := by
    by_contra hn
    have hp' : p ∈ Ω \ (closure D₂ ∪ closure D₁) := by rwa [union_comm]
    obtain ⟨x₀, hf, hO, hG, hn2⟩ := exists_exposed_point_mem hΩ hD₂Ω hc₁ hp' hn
    rw [← outerComp_comm] at hG
    exact hn2 (hex₂ x₀ hf hO hG)
  exact (closure_minimal h₁ isClosed_closure).antisymm (closure_minimal h₂ isClosed_closure)

/-- For regular open inclusions (`interior (closure D) = D`, e.g. Lipschitz domains), equal
closures give equal inclusions. -/
theorem isakov_eq_of_regular_mem {Ω D₁ D₂ : Set R3} {p : R3} (hΩ : IsOpen Ω) (hD₁Ω : D₁ ⊆ Ω)
    (hD₂Ω : D₂ ⊆ Ω) (hr₁ : interior (closure D₁) = D₁) (hr₂ : interior (closure D₂) = D₂)
    (hc₁ : IsPreconnected (Ω \ closure D₁))
    (hc₂ : IsPreconnected (Ω \ closure D₂)) (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hex₁ : ∀ x₀ ∈ frontier D₁, x₀ ∈ Ω → x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₂)
    (hex₂ : ∀ x₀ ∈ frontier D₂, x₀ ∈ Ω → x₀ ∈ closure (outerComp Ω D₁ D₂ p) → x₀ ∈ closure D₁) :
    D₁ = D₂ := by
  rw [← hr₁, ← hr₂, isakov_closure_eq_mem hΩ hD₁Ω hD₂Ω hc₁ hc₂ hp hex₁ hex₂]

/-! ### Section 2: a singular solution with zero trace -/

/-- **The bridge** (`exists_singular_solution`, with the trace of `G` named). Under `SingularSetup`
(with `γ` the background, `= 1` off `D₂`, pole at distance `≥ d` from `D₂`) and `0 < ρ ≤ d`, the
singular solution `G = Φ̃ + V_y`:
* has the trace of `Φ̃` (`G - Φ̃ = V_y ∈ H¹₀`);
* satisfies `∫ γ ∇G · ∇e = 0` for every `e ∈ H¹₀(Q_L)` vanishing a.e. on `B(y, ρ)`;
* has gradient `∇Φ(· - y) + ∇V_y` a.e. off `B̄(y, ρ/2)`;
* and `‖∇V_y‖² ≤ corrConst L λ Λ d`, uniformly in `y`. -/
theorem exists_singular_solution_trace {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) {ρ : ℝ} (hρ : 0 < ρ) (hρd : ρ ≤ d) :
    ∃ G Vc : H1Box3 L, Vc ∈ H10Box3 L h.hL ∧
      G - embH1 L h.hL (fundCut y hρ) ((contDiff_fundCut y hρ).of_le (by norm_num)) ∈
        H10Box3 L h.hL ∧
      (∀ e ∈ H10Box3 L h.hL, (∀ᵐ x ∂(μBox3 L), x ∈ ball y ρ → e.1 x = 0) →
        h1AnisoBilin L (isoMat3 γ) G e = 0) ∧
      (∀ᵐ x ∂(μBox3 L), ρ / 2 < dist x y →
        gradProjCLM (G.1 x) = gradFund y x + h1GradLp L Vc x) ∧
      h1GradNormSq L Vc ≤ corrConst L lam Lam d := by
  obtain ⟨Vc, hV, hweak, hbound⟩ := exists_singular_correction h
  have hL := h.hL
  have hc2 := contDiff_fundCut y hρ
  set U := embH1 L hL (fundCut y hρ) (hc2.of_le (by norm_num)) with hU
  refine ⟨U + Vc, Vc, hV, by rw [add_sub_cancel_left]; exact hV, ?_, ?_, hbound⟩
  · intro e he he0
    have hE := isMeasurableAnisoElliptic_isoMat h.hm h.hb
    have hiso : isoMat γ = isoMat3 γ := rfl
    rw [← hiso, h1AnisoBilin_add_left_meas hL h.hlam hE, hweak e he, hiso]
    -- `B_γ(U, e) = B_1(U, e) + ∫ (γ - 1) ∇Φ · ∇e`, and `B_1(U, e) = -∫ ΔΦ̃ e = 0`
    have hK : ∀ᵐ x ∂(μBox3 L), |γ x - 1| ≤ |Lam| + 1 := by
      filter_upwards [h.hb] with x hx
      rw [abs_le]; constructor <;> nlinarith [le_abs_self Lam, h.hlam, hx.1, hx.2]
    have hsplit : h1AnisoBilin L (isoMat3 γ) U e =
        h1AnisoBilin L (isoMat3 fun _ => 1) U e + ∫ x, (γ x - 1) * gradDot U e x ∂(μBox3 L) := by
      have hint1 : Integrable (fun x => 1 * gradDot U e x) (μBox3 L) := by
        simpa using integrable_gradDot hL U e
      have hint2 : Integrable (fun x => (γ x - 1) * gradDot U e x) (μBox3 L) :=
        integrable_weight_gradDot hL (w := fun x => γ x - 1)
          (h.hm.sub aestronglyMeasurable_const) hK U e
      rw [h1AnisoBilin_isoMat3, h1AnisoBilin_isoMat3, ← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    have hdiv : h1AnisoBilin L (isoMat3 fun _ => 1) U e = 0 := by
      rw [hU, h1AnisoBilin_embH1_eq_neg_div hL one_pos (contDiff_isoMat3 contDiff_const)
        (isAnisoElliptic_one le_rfl le_rfl) hc2 he, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [he0] with x hx
      by_cases hxy : ρ / 2 < dist x y
      · simp [divAnisoOpR_fundCut hρ hxy]
      · have hb : x ∈ ball y ρ := mem_ball.mpr (by linarith)
        simp [hx hb]
    have hcross : ∫ x, (γ x - 1) * gradDot U e x ∂(μBox3 L) =
        ∫ x, (γ x - 1) * ⟪gradFund y x, h1GradLp L e x⟫ ∂(μBox3 L) := by
      refine integral_congr_ae ?_
      filter_upwards [embH1_ae hL (hc2.of_le (by norm_num)), h1GradLp_ae e] with x hx he'
      by_cases hxD : x ∈ D₂
      · have hxy : ρ / 2 < dist x y := by
          have := h.hfar x hxD; linarith
        congr 1
        rw [gradDot_eq_inner, he']
        congr 1
        rw [hU, hx]
        ext i
        exact gradVec_fundCut hρ hxy i
      · simp [h.hone x hxD]
    rw [hsplit, hdiv, hcross]
    ring
  · filter_upwards [embH1_ae hL (hc2.of_le (by norm_num)), h1GradLp_ae Vc,
      Lp.coeFn_add U.1 Vc.1] with x hx hv hadd hxy
    change gradProjCLM ((U.1 + Vc.1 : H1Ambient L) x) = _
    rw [hadd, Pi.add_apply, map_add, hv]
    congr 1
    rw [hU, hx]
    ext i
    exact gradVec_fundCut hρ hxy i

/-- **Uniform gradient bound for `(1 - ψ) Φ(· - y)`.** Let `ψ` be a bump at `x₀`, `= 1` on
`B(x₀, d)`. For `y ∈ B(x₀, d/2)` and `ρ ≤ d`, every partial derivative of `(1 - ψ) Φ̃` is bounded
by a constant that does not depend on `y` or `ρ`. -/
theorem exists_gradVec_cut_bound {x₀ : R3} {d : ℝ} (hd : 0 < d) (ψ : ContDiffBump x₀)
    (hψ : ψ.rIn = d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, dist y x₀ < d / 2 → ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ d →
      ∀ (x : R3) (i : Fin 3), |gradVec (fun z => (1 - ψ z) * fundCut y hρ z) x i| ≤ M := by
  obtain ⟨C, hC⟩ := ((ψ.contDiff (n := 1)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support (ψ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x₀)
  refine ⟨(4 * π)⁻¹ * ((d / 2) ^ 2)⁻¹ + C * ((4 * π)⁻¹ * (d / 2)⁻¹), by positivity,
    fun y hy ρ hρ hρd x i => ?_⟩
  by_cases hx : dist x x₀ < d
  · have h : (fun z => (1 - ψ z) * fundCut y hρ z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with z hz
      have h1 : ψ z = 1 := ψ.one_of_mem_closedBall (by rw [hψ]; exact ball_subset_closedBall hz)
      simp [h1]
    have h0 : gradVec (fun z => (1 - ψ z) * fundCut y hρ z) x i = 0 := by
      simp [gradVec, h.fderiv_eq]
    rw [h0, abs_zero]; positivity
  · push Not at hx
    have hxy : d / 2 < dist x y := by linarith [dist_triangle x y x₀]
    have hxρ : ρ / 2 < dist x y := by linarith
    have hψd : HasFDerivAt (fun z => 1 - ψ z) (-(fderiv ℝ ψ x)) x := by
      simpa using ((ψ.contDiff (n := 1)).differentiable (by norm_num) x).hasFDerivAt.const_sub 1
    have hfd : HasFDerivAt (fundCut y hρ) (fderiv ℝ (fundCut y hρ) x) x :=
      ((contDiff_fundCut y hρ).differentiable (by norm_num) x).hasFDerivAt
    have hval : gradVec (fun z => (1 - ψ z) * fundCut y hρ z) x i =
        (1 - ψ x) * gradFund y x i - fundCut y hρ x * gradVec ψ x i := by
      rw [← gradVec_fundCut hρ hxρ i]
      unfold gradVec
      rw [show (fun z => (1 - ψ z) * fundCut y hρ z) = (fun z => 1 - ψ z) * fundCut y hρ from rfl,
        (hψd.mul hfd).fderiv]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
      ring
    have hd2 : d / 2 ≤ ‖x - y‖ := by rw [← dist_eq_norm]; exact hxy.le
    have hΦ : |fundCut y hρ x| ≤ (4 * π)⁻¹ * (d / 2)⁻¹ := by
      rw [(fundCut_eventuallyEq hρ hxρ).eq_of_nhds, fundSol, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (4 * π)⁻¹), abs_of_nonneg (by positivity)]
      gcongr
    have hG : |gradFund y x i| ≤ (4 * π)⁻¹ * ((d / 2) ^ 2)⁻¹ := by
      refine (PiLp.norm_apply_le (gradFund y x) i).trans ?_
      rw [IsakovSingularSolution3D.norm_gradFund]
      gcongr
    have hψg : |gradVec ψ x i| ≤ C := by
      have h1 := (fderiv ℝ ψ x).le_opNorm (EuclideanSpace.single i 1)
      rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i, mul_one] at h1
      exact h1.trans (hC x)
    have h1ψ : |1 - ψ x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ψ.nonneg (x := x), ψ.le_one (x := x)]
    rw [hval]
    calc |(1 - ψ x) * gradFund y x i - fundCut y hρ x * gradVec ψ x i|
        ≤ |1 - ψ x| * |gradFund y x i| + |fundCut y hρ x| * |gradVec ψ x i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ 1 * ((4 * π)⁻¹ * ((d / 2) ^ 2)⁻¹) + (4 * π)⁻¹ * (d / 2)⁻¹ * C := by
          gcongr
      _ = _ := by ring

/-- **The singular solution with zero trace.** Let `B(x₀, 2d)` lie in the open cube. There is a
constant `K` such that for every pole `y ∈ B(x₀, d/2)` with `SingularSetup` and every `ρ ≤ d` there
is `G ∈ H¹₀(Q_L)`, `γ`-harmonic against tests vanishing on `B(y, ρ)`, with
`∇G = ∇Φ(· - y) + ∇V` off `B̄(y, ρ/2)` and `‖∇V‖² ≤ K`. -/
theorem exists_singular_solution_zero {L lam Lam d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {γ : R3 → ℝ} {D₂ : Set R3} {x₀ : R3} (hx₀ : ball x₀ (2 * d) ⊆ openBox3 L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, dist y x₀ < d / 2 → SingularSetup L lam Lam d γ D₂ y →
      ∀ ρ, 0 < ρ → ρ ≤ d → ∃ G Vc : H1Box3 L, G ∈ H10Box3 L hL ∧
        (∀ e ∈ H10Box3 L hL, (∀ᵐ x ∂(μBox3 L), x ∈ ball y ρ → e.1 x = 0) →
          h1AnisoBilin L (isoMat3 γ) G e = 0) ∧
        (∀ᵐ x ∂(μBox3 L), ρ / 2 < dist x y →
          gradProjCLM (G.1 x) = gradFund y x + h1GradLp L Vc x) ∧
        h1GradNormSq L Vc ≤ K := by
  let ψ : ContDiffBump x₀ := ⟨d, 3 / 2 * d, hd, by linarith⟩
  obtain ⟨M, hM0, hM⟩ := exists_gradVec_cut_bound hd ψ rfl
  set K₁ : ℝ := |Lam / lam| * (L ^ 3 * (3 * M ^ 2)) with hK₁
  have hcc : 0 ≤ corrConst L lam Lam d := corrConst_nonneg hL
  refine ⟨2 * (corrConst L lam Lam d + K₁), by positivity, fun y hy h ρ hρ hρd => ?_⟩
  obtain ⟨G, Vc, -, htr, hharm, hgrad, hbound⟩ := exists_singular_solution_trace h hρ hρd
  have hE : IsMeasurableAnisoElliptic L lam Lam (isoMat3 γ) :=
    isMeasurableAnisoElliptic_isoMat h.hm h.hb
  set p : R3 → ℝ := fun z => (1 - ψ z) * fundCut y hρ z with hp
  have hp2 : ContDiff ℝ 2 p := (contDiff_const.sub ψ.contDiff).mul (contDiff_fundCut y hρ)
  set P := embH1 L hL p (hp2.of_le (by norm_num)) with hP
  set u := weakAnisoDirichletLiftMeas hL h.hlam hE P with hu
  -- the energy of `u`
  have hPE : h1GradNormSq L P ≤ L ^ 3 * (3 * M ^ 2) := by
    rw [hP, h1GradNormSq_embH1 hL (hp2.of_le (by norm_num))]
    calc ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec p x i) ^ 2
        ≤ ∫ _x in boxSetND b3 L, 3 * M ^ 2 := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
            (integrable_const (μ := μBox3 L) _) (Eventually.of_forall fun x => ?_)
          have hi : ∀ i : Fin 3, (gradVec p x i) ^ 2 ≤ M ^ 2 := fun i => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y hy ρ hρ hρd x i) 2
          simp only [Fin.sum_univ_three]
          linarith [hi 0, hi 1, hi 2]
      _ = L ^ 3 * (3 * M ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_boxSetND_b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
  have huE : h1GradNormSq L u ≤ K₁ := by
    refine (weakAnisoDirichletLiftMeas_grad_le hL h.hlam hE P).1.trans ?_
    exact mul_le_mul (le_abs_self _) hPE (sq_nonneg _) (abs_nonneg _)
  -- the trace of `G - u`
  have htr' : G - u ∈ H10Box3 L hL := by
    have hψ0 : VanishesBoxBdryR L fun z => ψ z * fundCut y hρ z := by
      have hz : ∀ z ∈ bdryCube3 L, ψ z * fundCut y hρ z = 0 := fun z hz => by
        have h1 : 2 * d ≤ dist z x₀ := by
          by_contra hn
          exact not_mem_openBox3_of_bdry hz (hx₀ (mem_ball.mpr (not_le.mp hn)))
        rw [ψ.zero_of_le_dist (show 3 / 2 * d ≤ dist z x₀ by linarith), zero_mul]
      exact fun j z hzb =>
        ⟨hz _ (boxPoint_mem_bdryCube3 j (abs_of_pos (by linarith)) hzb),
          hz _ (boxPoint_mem_bdryCube3 j (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) hzb)⟩
    have h1 := embH1_mem_H10Box3 hL (ψ.contDiff.mul (contDiff_fundCut y hρ)) hψ0
    have h2 := weakAnisoDirichletLiftMeas_sub_mem hL h.hlam hE P
    have hsum : embH1 L hL (fundCut y hρ) ((contDiff_fundCut y hρ).of_le (by norm_num)) =
        embH1 L hL (fun z => ψ z * fundCut y hρ z)
          ((ψ.contDiff.mul (contDiff_fundCut y hρ)).of_le (by norm_num)) + P := by
      rw [hP, ← embH1_add]
      congr 1
      funext z; simp only [hp, Pi.add_apply]; ring
    have h3 := (H10Box3 L hL).sub_mem ((H10Box3 L hL).add_mem htr h1) h2
    rw [hsum] at h3
    convert h3 using 1
    abel
  refine ⟨G - u, Vc - u, htr', fun e he he0 => ?_, ?_, ?_⟩
  · rw [h1AnisoBilin_sub_left_meas hL h.hlam hE, hharm e he he0,
      weakAnisoDirichletLiftMeas_harmonic hL h.hlam hE P e he, sub_zero]
  · filter_upwards [hgrad, h1GradLp_ae u, Lp.coeFn_sub G.1 u.1,
      Lp.coeFn_sub (h1GradLp L Vc) (h1GradLp L u)] with x hx hux hs hs' hxy
    change gradProjCLM ((G.1 - u.1 : H1Ambient L) x) = _
    rw [map_sub, hs, hs', Pi.sub_apply, Pi.sub_apply, map_sub, hx hxy, hux]
    abel
  · unfold h1GradNormSq at hbound huE ⊢
    rw [map_sub]
    have hn := norm_sub_le (h1GradLp L Vc) (h1GradLp L u)
    have h0 := norm_nonneg (h1GradLp L Vc - h1GradLp L u)
    nlinarith [sq_nonneg (‖h1GradLp L Vc‖ - ‖h1GradLp L u‖), norm_nonneg (h1GradLp L Vc),
      norm_nonneg (h1GradLp L u)]

/-! ### Section 3: no exposed point -/

/-- **No interior exposed point, patch data.** As `isakov_not_exposed`, with equal pairings only
for boundary values vanishing on `∂Q_L \ U` and the patch Runge step. A point `x₀ ∈ ∂D₁` of the
open cube, in the closure of the outer component and outside `D̄₂`, is impossible: the zero-trace
`G₂(·, y)` for poles `y` of the outer component near `x₀` satisfies both monotonicity
inequalities (equal DtN + Runge + the limit step), and `isakov_monotone_exclusion` applies. -/
theorem isakov_not_exposed_patch {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ U V : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hone₁ : ∀ x, x ∉ D₁ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → γ₂ x = 1)
    (hGV : outerComp Ω D₁ D₂ p ⊆ V) (hVD : Disjoint V (D₁ ∪ D₂))
    (hrunge : PatchRungeApprox hL hc_min hE₂ U V)
    (hdtn : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier D₁) (hx₀b : x₀ ∈ openBox3 L)
    (hx₀G : x₀ ∈ closure (outerComp Ω D₁ D₂ p))
    (hx₀D : x₀ ∉ closure D₂) {κ r₀ : ℝ} (hκ : κ ≤ 1) (hcork : IsCorkscrewAt D₁ x₀ κ r₀)
    {r₁ δ σ : ℝ} (hr₁ : 0 < r₁) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hjump : ∀ x ∈ D₁ ∩ ball x₀ r₁, δ ≤ σ * (γ₁ x - 1)) : False := by
  set G := outerComp Ω D₁ D₂ p with hGdef
  set S := D₁ ∪ D₂ with hSdef
  have hSm : MeasurableSet S := hD₁m.union hD₂m
  have hSbox : S ⊆ boxSetND b3 L := union_subset (hD₁Ω.trans hΩbox) (hD₂Ω.trans hΩbox)
  have hμS : volume.restrict S ≤ μBox3 L := Measure.restrict_mono hSbox le_rfl
  have hGsub : G ⊆ Ω \ (closure D₁ ∪ closure D₂) := connectedComponentIn_subset _ _
  have hGo : IsOpen G := isOpen_outerComp hΩ p
  have hCpos : 0 < C_max := hc_min.trans_le ((hb₁ 0).1.trans (hb₁ 0).2)
  -- distance to `D₂`
  obtain ⟨ε, hε, hεD'⟩ := Metric.isOpen_iff.mp
    (isClosed_closure.isOpen_compl.inter (isOpen_openBox3 L)) x₀ ⟨hx₀D, hx₀b⟩
  have hεD : ball x₀ ε ⊆ (closure D₂)ᶜ := hεD'.trans inter_subset_left
  set d := ε / 2 with hd_def
  have hd : 0 < d := by positivity
  have hfarD₂ : ∀ y, dist y x₀ < d → ∀ x ∈ D₂, d ≤ dist x y := by
    intro y hy x hx
    have : ε ≤ dist x x₀ := by
      by_contra h; push Not at h; exact hεD (mem_ball.mpr h) (subset_closure hx)
    linarith [dist_triangle x y x₀]
  obtain ⟨K, hK0, hsing⟩ := exists_singular_solution_zero (lam := c_min) (Lam := C_max) hL hd
    (γ := γ₂) (D₂ := D₂) (x₀ := x₀)
    (by rw [hd_def, mul_div_cancel₀ _ two_ne_zero]; exact hεD'.trans inter_subset_right)
  set r := min r₁ d with hr_def
  have hr : 0 < r := lt_min hr₁ hd
  have hrd : r ≤ d := min_le_right _ _
  set P := G ∩ ball x₀ (r / 2) with hP_def
  set Kfar : ℝ := 1 / (16 * π ^ 2 * (r / 2) ^ 4) with hKfar
  set M : ℝ := K +
    C_max * (2 * Kfar * L ^ 3 + 2 * K) with hM_def
  have hM : 0 ≤ M := by
    rw [hM_def]; positivity
  -- weights and their bounds
  have hdiffb : ∀ x, |γ₁ x - γ₂ x| ≤ C_max := fun x => by
    rw [abs_le]; constructor <;> linarith [hb₁ x, hb₂ x]
  have hratiob : ∀ x, |-(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))| ≤ C_max / c_min * C_max := fun x => by
    have hg1 : 0 < γ₁ x := hc_min.trans_le (hb₁ x).1
    rw [abs_neg, abs_mul, abs_of_pos (div_pos (hc_min.trans_le (hb₂ x).1) hg1)]
    refine mul_le_mul ?_ (hdiffb x) (abs_nonneg _) (by positivity)
    rw [div_le_div_iff₀ hg1 hc_min]
    nlinarith [hb₁ x, hb₂ x]
  -- the per-pole package
  have hpole : ∀ y ∈ P, ∃ Vc : H1Box3 L, h1GradNormSq L Vc ≤ K ∧
      IntegrableOn (fun x => ‖gradFund y x + h1GradLp L Vc x‖ ^ 2) S ∧
      (∀ x ∈ S \ (D₁ ∩ ball x₀ r), r / 2 ≤ dist x y) ∧
      0 ≤ ∫ x in S, (γ₁ x - γ₂ x) * ‖gradFund y x + h1GradLp L Vc x‖ ^ 2 ∧
      ∫ x in S, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradFund y x + h1GradLp L Vc x‖ ^ 2 ≤ 0 := by
    intro y hy
    have hyx : dist y x₀ < r / 2 := mem_ball.mp hy.2
    have hsetup : SingularSetup L c_min C_max d γ₂ D₂ y :=
      ⟨hL, hc_min, hd, hm₂.aestronglyMeasurable, Eventually.of_forall hb₂, hone₂,
        hfarD₂ y (by linarith)⟩
    obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hGo y hy.1
    set ρ := min ρ' d
    have hρ : 0 < ρ := lt_min hρ' hd
    have hballV : ball y ρ ⊆ V := (ball_subset_ball (min_le_left _ _)).trans (hball.trans hGV)
    obtain ⟨G₂, Vc, htr, hharm, hgrad, hbound⟩ :=
      hsing y (by linarith) hsetup ρ hρ (min_le_right _ _)
    -- points of `S` are far from the pole
    have hSfar : ∀ x ∈ S, ρ' ≤ dist x y := by
      intro x hx
      by_contra h; push Not at h
      exact Set.disjoint_left.mp hVD (hball.trans hGV (mem_ball.mpr h)) hx
    have hSAr : ∀ x ∈ S \ (D₁ ∩ ball x₀ r), r / 2 ≤ dist x y := by
      rintro x ⟨hx | hx, hxA⟩
      · have : r ≤ dist x x₀ := by
          by_contra h; push Not at h; exact hxA ⟨hx, mem_ball.mpr h⟩
        linarith [dist_triangle x y x₀]
      · linarith [hfarD₂ y (by linarith) x hx]
    -- the gradient of `G₂` on `S`
    have hgS : ∀ᵐ x ∂(volume.restrict S),
        gradProjCLM (G₂.1 x) = gradFund y x + h1GradLp L Vc x := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hSbox hgrad
      filter_upwards [h1, ae_restrict_mem hSm] with x hx hxS
      refine hx ?_
      have h2 := hSfar x hxS
      have h3 : ρ ≤ ρ' := min_le_left _ _
      linarith
    -- Runge applies to `G₂`
    have hharm' : IsHarmonicOffSet hL (isoMat3 γ₂) V G₂ := fun e he he0 =>
      hharm e he (he0.mono fun x hx hxb => hx (hballV hxb))
    have happ := hrunge G₂ htr hharm'
    have hT : boxSetND b3 L \ V ⊆ boxSetND b3 L := sdiff_subset
    have hST : S ⊆ boxSetND b3 L \ V := fun x hx =>
      ⟨hSbox hx, fun hv => Set.disjoint_left.mp hVD hv hx⟩
    have hvan : ∀ w : R3 → ℝ, (∀ x, x ∉ S → w x = 0) → ∀ F : R3 → EuclideanSpace ℝ (Fin 4),
        ∫ x, w x * ‖gradProjCLM (F x)‖ ^ 2 ∂(μBox3 L) =
          ∫ x in S, w x * ‖gradProjCLM (F x)‖ ^ 2 := fun w hw F =>
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_boxSetND b3 L) hSbox
        fun x hx => by simp [hw x hx.2]
    have hγeq : ∀ x, x ∉ S → γ₁ x = γ₂ x := fun x hx => by
      rw [hone₁ x fun h => hx (Or.inl h), hone₂ x fun h => hx (Or.inr h)]
    have hposG : 0 ≤ ∫ x in S, (γ₁ x - γ₂ x) * ‖gradProjCLM (G₂.1 x)‖ ^ 2 := by
      refine nonneg_of_approx (w := fun x => γ₁ x - γ₂ x) hT hST
        (hm₁.sub hm₂).aestronglyMeasurable hdiffb G₂.1 fun ε hε => ?_
      obtain ⟨g, hg, hgU, hgε⟩ := happ ε hε
      refine ⟨_, hgε, ?_⟩
      beta_reduce
      rw [← hvan (fun x => γ₁ x - γ₂ x) (fun x hx => by simp [hγeq x hx])]
      exact lift_mono_pos hL hc_min hE₁ hE₂ _ (hdtn g g hg hg hgU hgU)
    have hnegG : ∫ x in S, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (G₂.1 x)‖ ^ 2 ≤ 0 := by
      have h : 0 ≤ ∫ x in S, -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) * ‖gradProjCLM (G₂.1 x)‖ ^ 2 := by
        refine nonneg_of_approx (w := fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))) hT hST
          ((hm₂.div hm₁).mul (hm₁.sub hm₂)).neg.aestronglyMeasurable hratiob G₂.1
          fun ε hε => ?_
        obtain ⟨g, hg, hgU, hgε⟩ := happ ε hε
        refine ⟨_, hgε, ?_⟩
        beta_reduce
        rw [← hvan (fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)))
          (fun x hx => by simp [hγeq x hx])]
        have := lift_mono_neg hL hc_min hE₁ hE₂ hm₁.aestronglyMeasurable
          hm₂.aestronglyMeasurable hb₁ hb₂ _ (hdtn g g hg hg hgU hgU)
        simp only [neg_mul, integral_neg]
        linarith
      simp only [neg_mul, integral_neg] at h
      linarith
    have hEq : ∀ w : R3 → ℝ, ∫ x in S, w x * ‖gradProjCLM (G₂.1 x)‖ ^ 2 =
        ∫ x in S, w x * ‖gradFund y x + h1GradLp L Vc x‖ ^ 2 := fun w =>
      integral_congr_ae (hgS.mono fun x hx => by simp only [hx])
    have hintE : IntegrableOn (fun x => ‖gradFund y x + h1GradLp L Vc x‖ ^ 2) S :=
      ((integrable_norm_gradProj_sq G₂.1).mono_measure hμS).congr
        (hgS.mono fun x hx => by simp only [hx])
    refine ⟨Vc, hbound, hintE, hSAr, ?_, ?_⟩
    · have := hEq fun x => γ₁ x - γ₂ x
      rw [← this]; exact hposG
    · have := hEq fun x => γ₂ x / γ₁ x * (γ₁ x - γ₂ x)
      rw [← this]; exact hnegG
  classical
  choose! Vf hVb hVint hVfar hVpos hVneg using hpole
  have hcM : K ≤ M := by
    have : 0 ≤ C_max * (2 * Kfar * L ^ 3 + 2 * K) := by positivity
    rw [hM_def]; linarith
  refine isakov_monotone_exclusion hD₁m hcork hκ
    { P := P
      E := fun y x => gradFund y x + h1GradLp L (Vf y) x
      V := fun y x => h1GradLp L (Vf y) x
      r := r
      δ := δ
      lam := c_min
      Lam := C_max
      M := M
      σ := σ
      hr := hr
      hδ := hδ
      hlam := hc_min
      hM := hM
      hσ := hσ
      hS := hSm
      hsub := fun x hx => Or.inl hx.1
      hγ₁ := fun x _ => hb₁ x
      hγ₂ := fun x _ => hb₂ x
      hm₁ := hm₁.aestronglyMeasurable
      hm₂ := hm₂.aestronglyMeasurable
      hjump := fun x hx => by
        have hxr1 : x ∈ ball x₀ r₁ := ball_subset_ball (min_le_left _ _) hx.2
        have hxD2 : x ∉ D₂ := fun h =>
          hεD (ball_subset_ball (show r ≤ ε by linarith) hx.2) (subset_closure h)
        rw [hone₂ x hxD2]
        exact hjump x ⟨hx.1, hxr1⟩
      hacc := fun ε' hε' => by
        obtain ⟨y, hyG, hy⟩ := Metric.mem_closure_iff.mp hx₀G (min ε' (r / 2))
          (lt_min hε' (by positivity))
        have hne : y ≠ x₀ := fun h =>
          (hGsub hyG).2 (Or.inl (h ▸ frontier_subset_closure hx₀))
        refine ⟨y, ⟨hyG, mem_ball.mpr ?_⟩, dist_pos.mpr hne, ?_⟩
        · rw [dist_comm]; exact hy.trans_le (min_le_right _ _)
        · rw [dist_comm]; exact hy.trans_le (min_le_left _ _)
      hEV := fun _ _ _ _ => rfl
      hint := hVint
      hcorr := fun y hy _ =>
        (lintegral_grad_sq_le (Vf y) fun x (hx : x ∈ D₁ ∩ ball x₀ r) => hΩbox (hD₁Ω hx.1)).trans
          (ENNReal.ofReal_le_ofReal ((hVb y hy).trans hcM))
      hfar := fun y hy _ => by
        set Vy := Vf y
        have hpt : ∀ x ∈ S \ (D₁ ∩ ball x₀ r),
            |γ₁ x - γ₂ x| * ‖gradFund y x + h1GradLp L Vy x‖ ^ 2 ≤
              C_max * (2 * Kfar + 2 * ‖h1GradLp L Vy x‖ ^ 2) := by
          intro x hx
          have hK : ‖gradFund y x‖ ^ 2 ≤ Kfar := by
            rw [norm_gradFund_sq]
            exact singKernel_le_of_le (by positivity)
              (by rw [← dist_eq_norm]; exact hVfar y hy x hx)
          have := norm_add_sq_le (gradFund y x) (h1GradLp L Vy x)
          calc |γ₁ x - γ₂ x| * ‖gradFund y x + h1GradLp L Vy x‖ ^ 2
              ≤ C_max * ‖gradFund y x + h1GradLp L Vy x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hdiffb x) (by positivity)
            _ ≤ C_max * (2 * Kfar + 2 * ‖h1GradLp L Vy x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) hCpos.le
        have hgint : Integrable (fun x => ‖h1GradLp L Vy x‖ ^ 2) (μBox3 L) := by
          simpa using (Lp.memLp (h1GradLp L Vy)).integrable_norm_pow (p := 2) two_ne_zero
        have hRint : Integrable (fun x => C_max * (2 * Kfar + 2 * ‖h1GradLp L Vy x‖ ^ 2))
            (μBox3 L) := ((integrable_const _).add (hgint.const_mul 2)).const_mul _
        have hSA : MeasurableSet (S \ (D₁ ∩ ball x₀ r)) :=
          hSm.diff (hD₁m.inter measurableSet_ball)
        have hSAbox : S \ (D₁ ∩ ball x₀ r) ⊆ boxSetND b3 L := sdiff_subset.trans hSbox
        have habsm : AEStronglyMeasurable (fun x => |γ₁ x - γ₂ x|)
            (volume.restrict (S \ (D₁ ∩ ball x₀ r))) :=
          (continuous_abs.measurable.comp (hm₁.sub hm₂)).aestronglyMeasurable
        calc ∫ x in S \ (D₁ ∩ ball x₀ r), |γ₁ x - γ₂ x| * ‖gradFund y x + h1GradLp L Vy x‖ ^ 2
            ≤ ∫ x in S \ (D₁ ∩ ball x₀ r), C_max * (2 * Kfar + 2 * ‖h1GradLp L Vy x‖ ^ 2) := by
              refine setIntegral_mono_on ?_
                (hRint.mono_measure (Measure.restrict_mono hSAbox le_rfl)) hSA hpt
              refine ((hVint y hy).mono_set sdiff_subset).bdd_mul (c := C_max) habsm ?_
              exact Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_abs]; exact hdiffb x
          _ ≤ ∫ x in boxSetND b3 L, C_max * (2 * Kfar + 2 * ‖h1GradLp L Vy x‖ ^ 2) :=
              setIntegral_mono_set hRint (Eventually.of_forall fun x => by positivity)
                (Eventually.of_forall hSAbox)
          _ = C_max * (2 * Kfar * L ^ 3 + 2 * h1GradNormSq L Vy) := by
              rw [integral_const_mul, integral_add (integrable_const _) (hgint.const_mul 2),
                integral_const, integral_const_mul, ← h1GradNormSq_eq_integral, smul_eq_mul,
                measureReal_def, Measure.restrict_apply_univ, volume_boxSetND_b3 hL,
                ENNReal.toReal_ofReal (by positivity)]
              ring
          _ ≤ M := by
              have h1 : C_max * (2 * Kfar * L ^ 3 + 2 * h1GradNormSq L Vy) ≤
                  C_max * (2 * Kfar * L ^ 3 + 2 * K) :=
                mul_le_mul_of_nonneg_left (by linarith [hVb y hy]) hCpos.le
              rw [hM_def]; linarith }
    (fun y hy => hVpos y hy) (fun y hy => hVneg y hy)

end MathlibExt.Analysis.Scattering.IsakovPatchExclusion3D
