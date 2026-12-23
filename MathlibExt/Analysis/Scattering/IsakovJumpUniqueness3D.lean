/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovSingularSolution3D
public import MathlibExt.Analysis.Scattering.IsakovNewtonHarmonic3D
public import MathlibExt.Analysis.Scattering.IsakovTopology3D
public import MathlibExt.Analysis.Scattering.LocalizedPotentials3D

/-!
# Uniqueness of inclusions with a jump from the DtN map, in 3D (AH86, assembly)

Isakov (CPAM 41, 1988) proved that an inclusion `D` across whose boundary the conductivity jumps
is determined by the Dirichlet-to-Neumann map. This file assembles the AH86 rungs into that
statement for weak `H¹` DtN maps of bounded measurable conductivities on the cube `Q_L`, with the
**Runge approximation step as a named hypothesis** (`RungeOuterApprox`).

1. **Cut-off Newtonian kernel.** `fundCut y hρ = (1 - χ) Φ(· - y)`, `χ` a smooth bump at `y` of
   radius `ρ/2`, is `C²` on all of `ℝ³`, equals `Φ(· - y)` off `B(y, ρ/2)` and is harmonic there.
2. **The bridge** (`exists_singular_solution`): `G = fundCut + V_y` (`V_y` from
   `IsakovSingularSolution3D`) has a `C²` trace, and `∫ γ ∇G · ∇e = 0` for every `e ∈ H¹₀(Q_L)`
   vanishing on `B(y, ρ)`. Its gradient is `∇Φ(· - y) + ∇V_y` off `B(y, ρ/2)`.
3. **Limit step** (`nonneg_of_approx`): a weighted energy inequality passes to `L²` limits of
   gradients on a set `S`.
4. **Monotonicity for lifts** (`lift_mono_pos`, `lift_mono_neg`): equal DtN maps give, for every
   `γ₂`-harmonic lift `u` of `C²` data, `0 ≤ ∫_S (γ₁ - γ₂)|∇u|²` and
   `∫_S (γ₂/γ₁)(γ₁ - γ₂)|∇u|² ≤ 0`, from the two-sided inequality of `LocalizedPotentials3D`.
5. **Assembly** (`isakov_jump_uniqueness_3D_H1`): with Runge (the hypothesis), the two
   inequalities pass to `G₂(·, y)` for every pole `y` of the outer component near an exposed point
   `x₀ ∈ ∂D₁ \ D̄₂`; `isakov_monotone_exclusion` turns that into a contradiction and
   `isakov_eq_of_regular` gives `D₁ = D₂`.

## The named hypothesis

`RungeOuterApprox hL hc hE V`: every `v ∈ H¹(Q_L)` with a `C²` trace that is `A`-harmonic against
all tests vanishing on `V` is an `L²(Q_L \ V)` limit of jets of `A`-harmonic lifts of `C²` data.
This is the statement agreed with thread "Prove localized potentials for inclusion detection",
whose `runge_density` (file `RungeOuterSupport3D`, PR #1004) proves it for open preconnected `V`
reaching outside the closed cube with `A = 1` on `V`. The two clauses are spelled with that file's
`HasC2Trace` and `IsHarmonicOffOuter` bodies verbatim.

## Hypotheses of the main theorem (our own; Isakov's paper was not available to us)

Conductivities measurable, pointwise in `[c, C]`, equal to `1` off `D_j`; a fixed-sign jump
`σ (γ_j - 1) ≥ δ` on `D_j` near every boundary point; `D_j` corkscrew (aperture `≤ 1`) at every
boundary point, regular open (`interior (closure D_j) = D_j`), `Ω \ D̄_j` preconnected; `V`
contains the component of `Ω \ (D̄₁ ∪ D̄₂)` through a reference point and avoids `D₁ ∪ D₂`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D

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
  (outerComp isOpen_outerComp outerComp_comm isakov_eq_of_regular)

/-! ### The named Runge hypothesis -/

/-- `v` has a `C²` trace: `v - φ ∈ H¹₀(Q_L)` for a `C²` function `φ` (body of `HasC2Trace` in
`RungeOuterSupport3D`). -/
def HasC2TraceH1 {L : ℝ} (hL : 0 < L) (v : H1Box3 L) : Prop :=
  ∃ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), v - embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL

/-- `v` is `A`-harmonic against every test vanishing on `V` (body of `IsHarmonicOffOuter` in
`RungeOuterSupport3D`). -/
def IsHarmonicOffSet {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (V : Set R3) (v : H1Box3 L) :
    Prop :=
  ∀ e ∈ H10Box3 L hL, (∀ᵐ x ∂(μBox3 L), x ∈ V → e.1 x = 0) → h1AnisoBilin L A v e = 0

/-- **The Runge step (named hypothesis).** Every `v ∈ H¹(Q_L)` with a `C²` trace that is
`A`-harmonic off `V` is approximated in `L²(Q_L \ V; ℝ⁴)` (value and gradient) by `A`-harmonic
Dirichlet lifts of `C²` boundary data. -/
def RungeOuterApprox {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (V : Set R3) : Prop :=
  ∀ v : H1Box3 L, HasC2TraceH1 hL v → IsHarmonicOffSet hL A V v →
    ∀ ε > 0, ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ∫ x in boxSetND b3 L \ V,
        ‖(weakAnisoDirichletLiftMeas hL hc_min hE (embH1 L hL g (hg.of_le (by norm_num)))).1 x -
          v.1 x‖ ^ 2 < ε

/-! ### Section 1: the cut-off Newtonian kernel -/

/-- The smooth bump at `y`, equal to `1` on `B̄(y, ρ/4)`, supported in `B(y, ρ/2)`. -/
def cutBump (y : R3) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump y :=
  ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩

/-- `Φ̃(x) = (1 - χ(x)) Φ(x - y)`: smooth on all of `ℝ³`, equal to `Φ(· - y)` off `B(y, ρ/2)`. -/
def fundCut (y : R3) {ρ : ℝ} (hρ : 0 < ρ) (x : R3) : ℝ :=
  (1 - cutBump y hρ x) * fundSol (x - y)

theorem contDiffAt_fundSol_sub {y x : R3} (hx : x ≠ y) :
    ContDiffAt ℝ 2 (fun z : R3 => fundSol (z - y)) x := by
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hx
  unfold fundSol
  refine contDiffAt_const.mul ?_
  exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ hxy).inv (norm_ne_zero_iff.mpr hxy)

theorem contDiff_fundCut (y : R3) {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 2 (fundCut y hρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : dist x y < ρ / 4
  · have h : fundCut y hρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with z hz
      have h1 : cutBump y hρ z = 1 :=
        (cutBump y hρ).one_of_mem_closedBall (ball_subset_closedBall hz)
      simp [fundCut, h1]
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have hxy : x ≠ y := by
      intro h; apply hx; rw [h, dist_self]; positivity
    exact (contDiffAt_const.sub (cutBump y hρ).contDiff.contDiffAt).mul
      (contDiffAt_fundSol_sub hxy)

/-- Off `B̄(y, ρ/2)` the cut-off kernel is `Φ(· - y)` on a neighbourhood. -/
theorem fundCut_eventuallyEq {y x : R3} {ρ : ℝ} (hρ : 0 < ρ) (hx : ρ / 2 < dist x y) :
    fundCut y hρ =ᶠ[𝓝 x] fun z => fundSol (z - y) := by
  have hopen : IsOpen {z : R3 | ρ / 2 < dist z y} := isOpen_lt continuous_const
    (continuous_id.dist continuous_const)
  filter_upwards [hopen.mem_nhds hx] with z hz
  have h0 : cutBump y hρ z = 0 := (cutBump y hρ).zero_of_le_dist (le_of_lt hz)
  simp [fundCut, h0]

/-- Off `B̄(y, ρ/2)` the gradient of the cut-off kernel is `∇Φ(· - y)`. -/
theorem gradVec_fundCut {y x : R3} {ρ : ℝ} (hρ : 0 < ρ) (hx : ρ / 2 < dist x y) (i : Fin 3) :
    gradVec (fundCut y hρ) x i = gradFund y x i := by
  have hxy : x ≠ y := by
    intro h; rw [h, dist_self] at hx; linarith
  unfold gradVec
  rw [(fundCut_eventuallyEq hρ hx).fderiv_eq, (hasFDerivAt_fundSol_sub hxy).fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- **`Δ Φ̃ = 0` off `B̄(y, ρ/2)`.** -/
theorem divAnisoOpR_fundCut {y x : R3} {ρ : ℝ} (hρ : 0 < ρ) (hx : ρ / 2 < dist x y) :
    divAnisoOpR (isoMat3 fun _ => 1) (fundCut y hρ) x = 0 := by
  have hxy : x ≠ y := by
    intro h; rw [h, dist_self] at hx; linarith
  rw [divAnisoOpR_one]
  have hopen : IsOpen {z : R3 | ρ / 2 < dist z y} := isOpen_lt continuous_const
    (continuous_id.dist continuous_const)
  have hev : ∀ i : Fin 3, (fun z => gradVec (fundCut y hρ) z i) =ᶠ[𝓝 x]
      fun z => gradFund y z i := fun i => by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact gradVec_fundCut hρ hz i
  rw [Finset.sum_congr rfl fun i _ => by rw [(hev i).fderiv_eq]]
  exact div_gradFund_eq_zero y x hxy

/-! ### Section 2: pointwise jets -/

/-- The gradient slots of a jet have norm at most the jet's. -/
theorem norm_gradProjCLM_le (a : EuclideanSpace ℝ (Fin 4)) : ‖gradProjCLM a‖ ≤ ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succ (n := 3)]
  have : ∀ i : Fin 3, ‖(gradProjCLM a) i‖ = ‖a i.succ‖ := fun _ => rfl
  simp only [this]
  linarith [sq_nonneg ‖a 0‖]

/-- `∇u · ∇u = |gradient slots of the jet|²`. -/
theorem gradDot_self_eq {L : ℝ} (u : H1Box3 L) (x : R3) :
    gradDot u u x = ‖gradProjCLM (u.1 x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold gradDot h1Grad
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  rfl

/-- `∇u · ∇v` in terms of the gradient slots. -/
theorem gradDot_eq_inner {L : ℝ} (u v : H1Box3 L) (x : R3) :
    gradDot u v x = ⟪gradProjCLM (u.1 x), gradProjCLM (v.1 x)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold gradDot h1Grad dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_trivial]
  rw [mul_comm]
  rfl

theorem h1GradLp_ae {L : ℝ} (u : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), h1GradLp L u x = gradProjCLM (u.1 x) :=
  gradProjCLM.coeFn_compLp u.1

/-- The jet of an embedded `C¹` function is its classical jet a.e. -/
theorem embH1_ae {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂(μBox3 L), (embH1 L hL u hu).1 x = jet4 u x :=
  (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp

theorem gradProjCLM_jet4 (u : R3 → ℝ) (x : R3) (i : Fin 3) :
    gradProjCLM (jet4 u x) i = gradVec u x i := rfl

theorem integrable_norm_gradProj_sq {L : ℝ} (F : H1Ambient L) :
    Integrable (fun x => ‖gradProjCLM (F x)‖ ^ 2) (μBox3 L) := by
  refine ((Lp.memLp F).integrable_norm_pow two_ne_zero).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((gradProjCLM.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable F)).norm.pow 2)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjCLM_le _) 2

theorem integrable_norm_sub_sq {L : ℝ} (F G : H1Ambient L) :
    Integrable (fun x => ‖F x - G x‖ ^ 2) (μBox3 L) :=
  ((Lp.memLp F).sub (Lp.memLp G)).integrable_norm_pow two_ne_zero

/-! ### Section 3: the singular solution as a weak solution away from its pole -/

/-- **The bridge.** Under `SingularSetup` (with `γ` the background, `= 1` off `D₂`, pole at
distance `≥ d` from `D₂`) and `0 < ρ ≤ d`, the singular solution `G = Φ̃ + V_y`:
* has a `C²` trace (`G - Φ̃ = V_y ∈ H¹₀`);
* satisfies `∫ γ ∇G · ∇e = 0` for every `e ∈ H¹₀(Q_L)` vanishing a.e. on `B(y, ρ)`;
* has gradient `∇Φ(· - y) + ∇V_y` a.e. off `B̄(y, ρ/2)`;
* and `‖∇V_y‖² ≤ corrConst L λ Λ d`, uniformly in `y`. -/
theorem exists_singular_solution {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) {ρ : ℝ} (hρ : 0 < ρ) (hρd : ρ ≤ d) :
    ∃ G Vc : H1Box3 L, Vc ∈ H10Box3 L h.hL ∧ HasC2TraceH1 h.hL G ∧
      (∀ e ∈ H10Box3 L h.hL, (∀ᵐ x ∂(μBox3 L), x ∈ ball y ρ → e.1 x = 0) →
        h1AnisoBilin L (isoMat3 γ) G e = 0) ∧
      (∀ᵐ x ∂(μBox3 L), ρ / 2 < dist x y →
        gradProjCLM (G.1 x) = gradFund y x + h1GradLp L Vc x) ∧
      h1GradNormSq L Vc ≤ corrConst L lam Lam d := by
  obtain ⟨Vc, hV, hweak, hbound⟩ := exists_singular_correction h
  have hL := h.hL
  have hc2 := contDiff_fundCut y hρ
  set U := embH1 L hL (fundCut y hρ) (hc2.of_le (by norm_num)) with hU
  refine ⟨U + Vc, Vc, hV, ⟨fundCut y hρ, hc2, by rw [add_sub_cancel_left]; exact hV⟩, ?_, ?_,
    hbound⟩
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

/-! ### Section 4: the limit step -/

/-- `|‖a‖² - ‖b‖²| ≤ (1 + 1/η) ‖a - b‖² + η ‖b‖²`, in the signed form used below. -/
theorem weight_sq_lower {E : Type*} [NormedAddCommGroup E] (a b : E) {w K η : ℝ}
    (hw : |w| ≤ K) (hη : 0 < η) :
    w * ‖a‖ ^ 2 - K * ((1 + 1 / η) * ‖a - b‖ ^ 2 + η * ‖b‖ ^ 2) ≤ w * ‖b‖ ^ 2 := by
  set A := ‖a‖; set B := ‖b‖; set T := ‖a - b‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hT0 : 0 ≤ T := norm_nonneg _
  have hAB : A ≤ B + T := by
    have := norm_add_le (a - b) b; rw [sub_add_cancel] at this; linarith
  have hBA : B ≤ A + T := by
    have := norm_sub_le a (a - b); rw [sub_sub_cancel] at this; linarith
  have hdiff : |A ^ 2 - B ^ 2| ≤ (1 + 1 / η) * T ^ 2 + η * B ^ 2 := by
    have h1 : |A - B| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |A ^ 2 - B ^ 2| = |A - B| * (A + B) := by
      rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ A + B by positivity)]
    have h3 : |A ^ 2 - B ^ 2| ≤ T * (2 * B + T) := by
      rw [h2]; exact mul_le_mul h1 (by linarith) (by positivity) hT0
    have h4 : 2 * B * T ≤ η * B ^ 2 + T ^ 2 / η := by
      rw [div_eq_mul_inv]
      have hηi : 0 < η⁻¹ := inv_pos.mpr hη
      have : 0 ≤ η⁻¹ * (η * B - T) ^ 2 := by positivity
      have hηη : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
      nlinarith [this, hηη]
    have h5 : (1 + 1 / η) * T ^ 2 = T ^ 2 + T ^ 2 / η := by ring
    rw [h5]; nlinarith
  have hK0 : 0 ≤ K := (abs_nonneg w).trans hw
  have hprod : w * (A ^ 2 - B ^ 2) ≤ K * ((1 + 1 / η) * T ^ 2 + η * B ^ 2) := by
    calc w * (A ^ 2 - B ^ 2) ≤ |w * (A ^ 2 - B ^ 2)| := le_abs_self _
      _ = |w| * |A ^ 2 - B ^ 2| := abs_mul _ _
      _ ≤ K * ((1 + 1 / η) * T ^ 2 + η * B ^ 2) :=
          mul_le_mul hw hdiff (abs_nonneg _) hK0
  linarith

/-- **The limit step.** If `0 ≤ ∫_S w |∇u|²` holds for jets `u` approximating `v` in
`L²(T; ℝ⁴)`, `S ⊆ T ⊆ Q_L`, and `w` is bounded, then `0 ≤ ∫_S w |∇v|²`. -/
theorem nonneg_of_approx {L K : ℝ} {S T : Set R3} (hT : T ⊆ boxSetND b3 L) (hST : S ⊆ T)
    {w : R3 → ℝ} (hw : AEStronglyMeasurable w (volume.restrict S)) (hK : ∀ x, |w x| ≤ K)
    (v : H1Ambient L)
    (happ : ∀ ε > 0, ∃ u : H1Ambient L, ∫ x in T, ‖u x - v x‖ ^ 2 < ε ∧
      0 ≤ ∫ x in S, w x * ‖gradProjCLM (u x)‖ ^ 2) :
    0 ≤ ∫ x in S, w x * ‖gradProjCLM (v x)‖ ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg (w 0)).trans (hK 0)
  have hSbox : S ⊆ boxSetND b3 L := hST.trans hT
  have hμS : volume.restrict S ≤ μBox3 L := Measure.restrict_mono hSbox le_rfl
  have hμT : volume.restrict T ≤ μBox3 L := Measure.restrict_mono hT le_rfl
  have hintS : ∀ F : H1Ambient L, Integrable (fun x => ‖gradProjCLM (F x)‖ ^ 2)
      (volume.restrict S) := fun F => (integrable_norm_gradProj_sq F).mono_measure hμS
  have hwint : ∀ F : H1Ambient L, Integrable (fun x => w x * ‖gradProjCLM (F x)‖ ^ 2)
      (volume.restrict S) := fun F =>
    (hintS F).bdd_mul hw (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  set I := ∫ x in S, w x * ‖gradProjCLM (v x)‖ ^ 2
  set B := ∫ x in S, ‖gradProjCLM (v x)‖ ^ 2
  have hB0 : 0 ≤ B := integral_nonneg fun x => by positivity
  -- for every `η > 0`, `-K η (1 + B) ≤ I`
  have key : ∀ η > 0, -(K * η * (1 + B)) ≤ I := by
    intro η hη
    obtain ⟨u, hu, hpos⟩ := happ (η ^ 2 / (η + 1)) (by positivity)
    have hdint : Integrable (fun x => ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2)
        (volume.restrict S) := by
      refine (((integrable_norm_sub_sq u v).mono_measure hμS)).mono' ?_
        (Eventually.of_forall fun x => ?_)
      · exact ((gradProjCLM.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u)).sub (gradProjCLM.continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v))).norm.pow 2 |>.mono_measure hμS
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← map_sub]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjCLM_le _) 2
    have hT2 : ∫ x in S, ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2 ≤ η ^ 2 / (η + 1) := by
      refine le_trans ?_ hu.le
      calc ∫ x in S, ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2
          ≤ ∫ x in S, ‖u x - v x‖ ^ 2 := by
            refine integral_mono hdint ((integrable_norm_sub_sq u v).mono_measure hμS)
              fun x => ?_
            rw [← map_sub]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjCLM_le _) 2
        _ ≤ ∫ x in T, ‖u x - v x‖ ^ 2 :=
            setIntegral_mono_set ((integrable_norm_sub_sq u v).mono_measure hμT)
              (Eventually.of_forall fun x => by positivity) (Eventually.of_forall hST)
    have hR : Integrable (fun x => K * ((1 + 1 / η) *
        ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2 + η * ‖gradProjCLM (v x)‖ ^ 2))
        (volume.restrict S) :=
      ((hdint.const_mul (1 + 1 / η)).add ((hintS v).const_mul η)).const_mul K
    have hpt : ∫ x in S, (w x * ‖gradProjCLM (u x)‖ ^ 2 - K * ((1 + 1 / η) *
        ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2 + η * ‖gradProjCLM (v x)‖ ^ 2)) ≤ I :=
      integral_mono ((hwint u).sub hR) (hwint v) fun x =>
        weight_sq_lower (gradProjCLM (u x)) (gradProjCLM (v x)) (hK x) hη
    rw [integral_sub (hwint u) hR, integral_const_mul,
      integral_add (hdint.const_mul _) ((hintS v).const_mul _), integral_const_mul,
      integral_const_mul] at hpt
    have hη1 : (1 + 1 / η) * (η ^ 2 / (η + 1)) = η := by field_simp
    have h1 : (1 + 1 / η) * ∫ x in S, ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2 ≤ η :=
      (mul_le_mul_of_nonneg_left hT2 (by positivity)).trans_eq hη1
    have h2 : K * ((1 + 1 / η) * (∫ x in S, ‖gradProjCLM (u x) - gradProjCLM (v x)‖ ^ 2) +
        η * B) ≤ K * (η + η * B) := mul_le_mul_of_nonneg_left (by linarith) hK0
    nlinarith
  by_contra hneg
  push Not at hneg
  set η := -I / (2 * (K * (1 + B) + 1)) with hηdef
  have hden : 0 < 2 * (K * (1 + B) + 1) := by positivity
  have hη : 0 < η := div_pos (by linarith) hden
  have := key η hη
  have hlt : K * η * (1 + B) < -I := by
    have h1 : K * η * (1 + B) ≤ (K * (1 + B) + 1) * η := by nlinarith
    have h2 : (K * (1 + B) + 1) * η = -I / 2 := by
      rw [hηdef]; field_simp
    linarith
  linarith

/-! ### Section 5: monotonicity inequalities for lifts from equal DtN maps -/

section Lifts

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
  (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
  (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))

theorem isoMat3_sub (γ₁ γ₂ : R3 → ℝ) :
    (fun x => isoMat3 γ₁ x - isoMat3 γ₂ x) = isoMat3 fun x => γ₁ x - γ₂ x := by
  funext x; simp [isoMat3, sub_smul]

include hE₁ in
/-- **First inequality for lifts.** If the pairings of `γ₁` and `γ₂` agree at `g`, the
`γ₂`-lift `u` of `g` has `0 ≤ ∫_{Q_L} (γ₁ - γ₂) |∇u|²`. -/
theorem lift_mono_pos (g : H1Box3 L)
    (heq : weakAnisoDtNPairingMeas hL hc_min hE₁ g g = weakAnisoDtNPairingMeas hL hc_min hE₂ g g) :
    0 ≤ ∫ x, (γ₁ x - γ₂ x) *
      ‖gradProjCLM ((weakAnisoDirichletLiftMeas hL hc_min hE₂ g).1 x)‖ ^ 2 ∂(μBox3 L) := by
  have h := weakAnisoDtNPairingMeas_sub_le_bilin hL hc_min hE₂ hE₁ g
  rw [heq, sub_self, isoMat3_sub, h1AnisoBilin_isoMat3] at h
  simpa only [gradDot_self_eq] using h

/-- **Second inequality for lifts.** Under the same hypothesis, with pointwise bounds,
`∫_{Q_L} (γ₂/γ₁)(γ₁ - γ₂) |∇u|² ≤ 0`. -/
theorem lift_mono_neg (hm₁ : AEStronglyMeasurable γ₁ (μBox3 L))
    (hm₂ : AEStronglyMeasurable γ₂ (μBox3 L)) (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) (g : H1Box3 L)
    (heq : weakAnisoDtNPairingMeas hL hc_min hE₁ g g = weakAnisoDtNPairingMeas hL hc_min hE₂ g g) :
    ∫ x, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) *
      ‖gradProjCLM ((weakAnisoDirichletLiftMeas hL hc_min hE₂ g).1 x)‖ ^ 2 ∂(μBox3 L) ≤ 0 := by
  have h := weakAnisoDtNPairingMeas_iso_sub_ge hL hc_min hm₂ hm₁
    (Eventually.of_forall hb₂) (Eventually.of_forall hb₁) hE₂ hE₁ g
  rw [heq, sub_self] at h
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  have hg : γ₁ x ≠ 0 := (hc_min.trans_le (hb₁ x).1).ne'
  simp only [gradDot_self_eq]
  field_simp

end Lifts

/-! ### Section 6: assembly -/

/-- `‖∇u‖²_{L²(Q_L)}` as an integral. -/
theorem h1GradNormSq_eq_integral {L : ℝ} (u : H1Box3 L) :
    h1GradNormSq L u = ∫ x, ‖h1GradLp L u x‖ ^ 2 ∂(μBox3 L) := by
  unfold h1GradNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg a, norm_nonneg b, norm_nonneg (a + b),
    sq_nonneg (‖a‖ - ‖b‖)]

theorem corrConst_nonneg {L lam Lam d : ℝ} (hL : 0 < L) : 0 ≤ corrConst L lam Lam d := by
  unfold corrConst srcBound; positivity

/-- **No exposed point (one direction).** Under the hypotheses of the main theorem, a point
`x₀ ∈ ∂D₁` in the closure of the outer component and outside `D̄₂` contradicts equal DtN maps:
`G₂(·, y)` for poles `y` of the outer component near `x₀` satisfies both monotonicity
inequalities (equal DtN + Runge + the limit step), and `isakov_monotone_exclusion` applies. -/
theorem isakov_not_exposed {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ V : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hone₁ : ∀ x, x ∉ D₁ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → γ₂ x = 1)
    (hGV : outerComp Ω D₁ D₂ p ⊆ V) (hVD : Disjoint V (D₁ ∪ D₂))
    (hrunge : RungeOuterApprox hL hc_min hE₂ V)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier D₁) (hx₀G : x₀ ∈ closure (outerComp Ω D₁ D₂ p))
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
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀D
  set d := ε / 2 with hd_def
  have hd : 0 < d := by positivity
  have hfarD₂ : ∀ y, dist y x₀ < d → ∀ x ∈ D₂, d ≤ dist x y := by
    intro y hy x hx
    have : ε ≤ dist x x₀ := by
      by_contra h; push Not at h; exact hεD (mem_ball.mpr h) (subset_closure hx)
    linarith [dist_triangle x y x₀]
  set r := min r₁ d with hr_def
  have hr : 0 < r := lt_min hr₁ hd
  have hrd : r ≤ d := min_le_right _ _
  set P := G ∩ ball x₀ (r / 2) with hP_def
  set Kfar : ℝ := 1 / (16 * π ^ 2 * (r / 2) ^ 4) with hKfar
  set M : ℝ := corrConst L c_min C_max d +
    C_max * (2 * Kfar * L ^ 3 + 2 * corrConst L c_min C_max d) with hM_def
  have hM : 0 ≤ M := by
    have := corrConst_nonneg (lam := c_min) (Lam := C_max) (d := d) hL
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
  have hpole : ∀ y ∈ P, ∃ Vc : H1Box3 L, h1GradNormSq L Vc ≤ corrConst L c_min C_max d ∧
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
    obtain ⟨G₂, Vc, -, htr, hharm, hgrad, hbound⟩ :=
      exists_singular_solution hsetup hρ (min_le_right _ _)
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
      obtain ⟨g, hg, hgε⟩ := happ ε hε
      refine ⟨_, hgε, ?_⟩
      beta_reduce
      rw [← hvan (fun x => γ₁ x - γ₂ x) (fun x hx => by simp [hγeq x hx])]
      exact lift_mono_pos hL hc_min hE₁ hE₂ _ (hdtn g g hg hg)
    have hnegG : ∫ x in S, γ₂ x / γ₁ x * (γ₁ x - γ₂ x) * ‖gradProjCLM (G₂.1 x)‖ ^ 2 ≤ 0 := by
      have h : 0 ≤ ∫ x in S, -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)) * ‖gradProjCLM (G₂.1 x)‖ ^ 2 := by
        refine nonneg_of_approx (w := fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x))) hT hST
          ((hm₂.div hm₁).mul (hm₁.sub hm₂)).neg.aestronglyMeasurable hratiob G₂.1
          fun ε hε => ?_
        obtain ⟨g, hg, hgε⟩ := happ ε hε
        refine ⟨_, hgε, ?_⟩
        beta_reduce
        rw [← hvan (fun x => -(γ₂ x / γ₁ x * (γ₁ x - γ₂ x)))
          (fun x hx => by simp [hγeq x hx])]
        have := lift_mono_neg hL hc_min hE₁ hE₂ hm₁.aestronglyMeasurable
          hm₂.aestronglyMeasurable hb₁ hb₂ _ (hdtn g g hg hg)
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
  have hcM : corrConst L c_min C_max d ≤ M := by
    have := corrConst_nonneg (lam := c_min) (Lam := C_max) (d := d) hL
    have : 0 ≤ C_max * (2 * Kfar * L ^ 3 + 2 * corrConst L c_min C_max d) := by positivity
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
                  C_max * (2 * Kfar * L ^ 3 + 2 * corrConst L c_min C_max d) :=
                mul_le_mul_of_nonneg_left (by linarith [hVb y hy]) hCpos.le
              have := corrConst_nonneg (lam := c_min) (Lam := C_max) (d := d) hL
              rw [hM_def]; linarith }
    (fun y hy => hVpos y hy) (fun y hy => hVneg y hy)

/-- **Isakov's uniqueness theorem for inclusions with a jump (3D, weak `H¹` DtN), with the Runge
step as a named hypothesis.** Let `γ₁, γ₂` be measurable conductivities on `Q_L` with values in
`[c, C]`, `γ_j = 1` off `D_j`, and a fixed-sign jump `σ (γ_j - 1) ≥ δ` on `D_j` near every
boundary point of `D_j`. Let the inclusions `D_j ⊆ Ω ⊆ Q_L` be measurable, regular open,
corkscrew at every boundary point, with `Ω \ D̄_j` preconnected. Let `V ⊇` the component of
`Ω \ (D̄₁ ∪ D̄₂)` through `p` avoid `D₁ ∪ D₂`, and assume the Runge step `RungeOuterApprox` for
both conductivities on `V`. Then equal weak DtN maps force `D₁ = D₂`. -/
theorem isakov_jump_uniqueness_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ V : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hconn₁ : IsPreconnected (Ω \ closure D₁)) (hconn₂ : IsPreconnected (Ω \ closure D₂))
    (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hone₁ : ∀ x, x ∉ D₁ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → γ₂ x = 1)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hGV : outerComp Ω D₁ D₂ p ⊆ V) (hVD : Disjoint V (D₁ ∪ D₂))
    (hrunge₁ : RungeOuterApprox hL hc_min hE₁ V) (hrunge₂ : RungeOuterApprox hL hc_min hE₂ V)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) : D₁ = D₂ := by
  refine isakov_eq_of_regular hΩ hD₁Ω hD₂Ω hreg₁ hreg₂ hconn₁ hconn₂ hp ?_ ?_
  · intro x₀ hx₀ hG
    by_contra hn
    obtain ⟨r, hr, δ, hδ, σ, hσ, hj⟩ := hjump₁ x₀ hx₀
    obtain ⟨κ, r₀, hκ, hc⟩ := hcork₁ x₀ hx₀
    exact isakov_not_exposed hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hΩ hΩbox hD₁Ω hD₂Ω hD₁m hD₂m
      hone₁ hone₂ hGV hVD hrunge₂ hdtn hx₀ hG hn hκ hc hr hδ hσ hj
  · intro x₀ hx₀ hG
    by_contra hn
    obtain ⟨r, hr, δ, hδ, σ, hσ, hj⟩ := hjump₂ x₀ hx₀
    obtain ⟨κ, r₀, hκ, hc⟩ := hcork₂ x₀ hx₀
    rw [outerComp_comm] at hG hGV
    exact isakov_not_exposed hL hc_min hm₂ hm₁ hb₂ hb₁ hE₂ hE₁ hΩ hΩbox hD₂Ω hD₁Ω hD₂m hD₁m
      hone₂ hone₁ hGV (by rwa [union_comm]) hrunge₁
      (hasEqualWeakH1MeasurableAnisoDtN_symm hL hc_min hdtn) hx₀ hG hn hκ hc hr hδ hσ hj

end MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
