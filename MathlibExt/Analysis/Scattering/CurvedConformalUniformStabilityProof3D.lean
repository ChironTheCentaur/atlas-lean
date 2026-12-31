/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D
public import MathlibExt.Analysis.Scattering.CurvedConformalC5Compact3D

/-!
# Uniform stability of curved conformal rigidity, with no rate: the proof (#1667, step 3)

**This gives no rate.** `conformalUniformStability` proves
`CurvedConformalUniformStability3D.ConformalUniformStabilityStatement`: for a background `g₁` under
the hypotheses of `CurvedConformalWitness3D.rigidity_C4`, a bound `M_f` and `ε > 0`, there is
`δ > 0` such that every factor `f` with **the `C⁵` bound `C5Bounded f M_f` (a hypothesis)**,
vanishing for `‖z‖ ≥ R`, whose conformal change has lens data `δ`-close to those of `g₁`, is
smaller than `ε` on the shell. Nothing is said about how `δ` depends on `ε`.

The proof is by contradiction and compactness:
* a bad sequence `f_n` with `δ_n = 1 / (n + 1)` and points `z_n` with `ε ≤ |f_n z_n|`;
* `CurvedConformalC5Compact3D.exists_c4_limit`: a subsequence converges in `C⁴` to some `F`;
* `CurvedConformalChordLimit3D.sameShellLensData_of_tendsto`: `e^{2F} g₁` has the lens data of `g₁`;
* `CurvedConformalWitness3D.rigidity_C4`: `F = 0` on the shell, against `|F z| ≥ ε` at a limit
  point `z` of the `z_n`.

No novelty is claimed; Stefanov–Uhlmann–Vasy (JAMS 2016) prove stability with a rate.
-/

@[expose] public section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.CurvedConformalWitness3D (rigidity_C4)
open MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D
open MathlibExt.Analysis.Scattering.CurvedConformalC5Compact3D
open MathlibExt.Analysis.Scattering.CurvedConformalChordLimit3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedConformalUniformStabilityProof3D

/-- The value of a function is the evaluation of its `0`-th derivative. -/
lemma eq_curryFin0_iteratedFDeriv_zero (f : E3 → ℝ) :
    f = fun x => continuousMultilinearCurryFin0 ℝ E3 ℝ (iteratedFDeriv ℝ 0 f x) := by
  funext x
  simp [iteratedFDeriv_zero_eq_comp]

/-- The derivative is the first derivative, uncurried. -/
lemma fderiv_eq_curryFin1_iteratedFDeriv_one (f : E3 → ℝ) :
    fderiv ℝ f = fun x => continuousMultilinearCurryFin1 ℝ E3 ℝ (iteratedFDeriv ℝ 1 f x) := by
  funext x
  ext v
  simp [continuousMultilinearCurryFin1_apply]

lemma isCompact_outerShell3D (r₀ R : ℝ) : IsCompact (outerShell3D r₀ R) :=
  (isCompact_closedBall (0 : E3) R).of_isClosed_subset (isClosed_outerShell3D r₀ R)
    fun _ hz => mem_closedBall_zero_iff.2 hz.2

/-- **Uniform stability of curved conformal outer-shell rigidity, with no rate.** The `C⁵` bound
on the factor is a hypothesis of the statement. -/
theorem conformalUniformStability : ConformalUniformStabilityStatement := by
  intro g₁ r₀ R R' c₀ C M hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv M_f ε hε
  by_contra hneg
  push Not at hneg
  have hδn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose f hf5 hf0 hfclose z hz hfz using fun n : ℕ => hneg (1 / ((n : ℝ) + 1)) (hδn n)
  obtain ⟨φ, hφ, F, hF4, hF0, hconvF⟩ := exists_c4_limit (M := M_f) (R := R) f hf5 hf0
  -- the two uniform limits used by step 2
  have hu0 : TendstoUniformly (fun k => f (φ k)) F atTop := by
    have h := (continuousMultilinearCurryFin0 ℝ E3 ℝ).lipschitzWith.uniformContinuous
      |>.comp_tendstoUniformly (hconvF 0 (by norm_num))
    rw [eq_curryFin0_iteratedFDeriv_zero F]
    convert h using 1
    all_goals rfl
  have hu1 : TendstoUniformly (fun k => fderiv ℝ (f (φ k))) (fderiv ℝ F) atTop := by
    have h := (continuousMultilinearCurryFin1 ℝ E3 ℝ).lipschitzWith.uniformContinuous
      |>.comp_tendstoUniformly (hconvF 1 (by norm_num))
    rw [fderiv_eq_curryFin1_iteratedFDeriv_one F]
    convert h using 1
    all_goals first
      | rfl
      | (funext k; exact fderiv_eq_curryFin1_iteratedFDeriv_one (f (φ k)))
  have hfB : ∀ k x, |f (φ k) x| ≤ M_f := fun k x => by
    have := (hf5 (φ k)).2 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hDfB : ∀ k x, ‖fderiv ℝ (f (φ k)) x‖ ≤ M_f := fun k x => by
    have := (hf5 (φ k)).2 1 (by norm_num) x
    rwa [norm_iteratedFDeriv_one] at this
  have hδ : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  -- step 2: the limit has exactly the lens data of `g₁`
  have hdata := sameShellLensData_of_tendsto hc₀ hM (h4g.of_le (by norm_num)) hlow
    (collarBounds_mono hb1 hRR'.le) (fun k => (hf5 (φ k)).1.of_le (by norm_num))
    (hF4.of_le (by norm_num)) hfB hDfB hu0 hu1 hF0 hδ (fun k => hfclose (φ k))
  -- rigidity: the limit vanishes on the shell
  have hzero := rigidity_C4 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hF4 hF0 hdata
  -- a limit point of the bad points
  obtain ⟨z₀, hz₀, ψ, hψ, hzlim⟩ :=
    (isCompact_outerShell3D r₀ R).tendsto_subseq (fun k => hz (φ k))
  have hlim : Tendsto (fun k => f (φ (ψ k)) (z (φ (ψ k)))) atTop (𝓝 (F z₀)) :=
    (tendstoUniformly_subseq hu0 hψ).tendsto_comp
      (hF4.continuous.continuousAt) hzlim
  have hge : ε ≤ |F z₀| :=
    ge_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k => hfz (φ (ψ k)))
  rw [hzero z₀ hz₀, abs_zero] at hge
  linarith

end MathlibExt.Analysis.Scattering.CurvedConformalUniformStabilityProof3D
