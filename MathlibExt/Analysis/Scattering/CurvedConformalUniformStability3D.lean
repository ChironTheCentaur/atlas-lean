/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedConformalWitness3D

/-!
# Uniform stability of curved conformal outer-shell rigidity, with no rate

**This gives no rate.** `ConformalUniformStabilityStatement` is the `∀ ε, ∃ δ` form of the
curved conformal rigidity `CurvedConformalWitness3D.rigidity_C4` (#1655, from #1654). Fix the
background `g₁` under the hypotheses of `rigidity_C4` and a bound `M_f`. Take any conformal factor
`f` with `‖D^j f‖ ≤ M_f` for `j ≤ 5` (**the `C⁵` bound is a hypothesis**) that vanishes for
`‖z‖ ≥ R`. If the lens data of `e^{2f} g₁` are `δ`-close to those of `g₁` on `S_R`, then
`|f| < ε` on the shell.

`δ` depends on `ε`, on `M_f` and on `g₁`, but not on `f`. Nothing is said about how `δ` depends on
`ε`. A rate needs the cap constants of #1654 to be uniform over the class of `f`, which is not
proved anywhere (`herglotz-d1/CONFORMAL_STAB_CHECK.md`).

* `ShellLensDataClose g₁ g₂ … δ`: every unit `g₁`-chord of the shell with both ends on `S_R` has a
  unit `g₂`-geodesic with the same initial point and velocity that stays in the shell up to its own
  exit time `b₂` on `S_R`, with exit time, point and velocity within `δ` (in total) of the
  `g₁`-chord's. At `δ = 0` it is `SameShellLensData` (`shellLensDataClose_zero_iff`). Like
  `SameShellLensData`, it asks that the `g₂`-geodesic stay in the shell, which boundary data do not
  show.

**Scope.** For a small multiple `τ · bump` of a fixed factor one expects closeness with `δ = O(τ)`
(the exit data move Lipschitz in the metric under the convexity condition); this is not proved
here, so the only witness of the hypotheses is the zero factor.
* `C5Bounded f M_f`: `f` is `C⁵` with every derivative of order at most `5` bounded by `M_f`.

The planned proof is by contradiction and compactness:
* the `C⁵`-bounded class is compact in `C⁴` (Arzelà–Ascoli for each derivative);
* the `g₂`-geodesics of a sequence with data error `δ_n → 0` converge to a geodesic of the limit
  metric with exactly the same data;
* `rigidity_C4` then forces the limit factor to vanish.

## References

No mathematical novelty is claimed. Stefanov–Uhlmann–Vasy prove local stability estimates with a
rate for this problem. This statement is weaker.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc. 29
  (2016), 299–332.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83–120.
-/

@[expose] public section

open Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D

/-- **Lens data `δ`-close on `S_R`.** Every unit-speed `g₁`-geodesic on `[-T, T]` in the shell with
both ends on `S_R` has a unit-speed `g₂`-geodesic with the same initial point and velocity at `-T`,
in the shell up to its own exit time `b₂` on `S_R`. Its exit time, exit point and exit velocity
differ from the `g₁`-geodesic's by at most `δ` in total. -/
def ShellLensDataClose (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R δ : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ (η η' η'' : ℝ → E3) (b₂ : ℝ), -T < b₂ ∧ ShellGeodesicOn g₂ Dg₂ η η' η'' r₀ R (-T) b₂ ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ ‖η b₂‖ = R ∧
      |b₂ - T| + ‖η b₂ - γ T‖ + ‖η' b₂ - γ' T‖ ≤ δ

/-- At `δ = 0`, closeness is equality of the lens data. -/
theorem shellLensDataClose_zero_iff (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) :
    ShellLensDataClose g₁ g₂ Dg₁ Dg₂ r₀ R 0 ↔ SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R := by
  constructor
  · intro h γ γ' γ'' T hγ ha hb
    obtain ⟨η, η', η'', b₂, -, hη, h1, h2, -, h3⟩ := h γ γ' γ'' T hγ ha hb
    have n1 := abs_nonneg (b₂ - T)
    have n2 := norm_nonneg (η b₂ - γ T)
    have n3 := norm_nonneg (η' b₂ - γ' T)
    have e1 : |b₂ - T| = 0 := by linarith
    have e2 : ‖η b₂ - γ T‖ = 0 := by linarith
    have e3 : ‖η' b₂ - γ' T‖ = 0 := by linarith
    have hb₂ : b₂ = T := sub_eq_zero.1 (abs_eq_zero.1 e1)
    subst hb₂
    exact ⟨η, η', η'', hη.toUnit hγ.hτ, h1, h2, (sub_eq_zero.1 (norm_eq_zero.1 e2)).symm,
      (sub_eq_zero.1 (norm_eq_zero.1 e3)).symm⟩
  · intro h γ γ' γ'' T hγ ha hb
    obtain ⟨η, η', η'', hη, h1, h2, h3, h4⟩ := h γ γ' γ'' T hγ ha hb
    exact ⟨η, η', η'', T, by linarith [hγ.hτ], ofUnit hη, h1, h2, by rw [← h3, hb],
      by simp [h3, h4]⟩

/-- Closeness gets weaker as `δ` grows. -/
theorem ShellLensDataClose.mono {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R δ δ' : ℝ} (h : ShellLensDataClose g₁ g₂ Dg₁ Dg₂ r₀ R δ) (hδ : δ ≤ δ') :
    ShellLensDataClose g₁ g₂ Dg₁ Dg₂ r₀ R δ' := by
  intro γ γ' γ'' T hγ ha hb
  obtain ⟨η, η', η'', b₂, hb₂, hη, h1, h2, h3, h4⟩ := h γ γ' γ'' T hγ ha hb
  exact ⟨η, η', η'', b₂, hb₂, hη, h1, h2, h3, h4.trans hδ⟩

/-- A metric's lens data are `δ`-close to its own for every `δ ≥ 0`. -/
theorem shellLensDataClose_self (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) : ShellLensDataClose g g Dg Dg r₀ R δ := by
  intro γ γ' γ'' T hγ _ hb
  exact ⟨γ, γ', γ'', T, by linarith [hγ.hτ], ofUnit hγ, rfl, rfl, hb, by simpa using hδ⟩

/-- **The `C⁵` bound** (a hypothesis of the stability): `f` is `C⁵`, and every derivative of order
at most `5` is bounded by `M` everywhere. -/
def C5Bounded (f : E3 → ℝ) (M : ℝ) : Prop :=
  ContDiff ℝ 5 f ∧ ∀ j ≤ 5, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M

/-- **Uniform stability of curved conformal outer-shell rigidity, with no rate.** The hypotheses on
`g₁` are those of `CurvedConformalWitness3D.rigidity_C4`. For every bound `M_f` and every `ε > 0`
there is `δ > 0` (depending on `g₁`, `M_f` and `ε` only) such that every `C⁵`-bounded factor `f`
vanishing outside the ball of radius `R`, whose conformal change has lens data `δ`-close to those
of `g₁`, is smaller than `ε` on the shell. -/
def ConformalUniformStabilityStatement : Prop :=
  ∀ (g₁ : Form3D) (r₀ R R' c₀ C M : ℝ), SmoothMetric g₁ → ContDiff ℝ 4 g₁ →
    (∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w) → 0 < r₀ → r₀ < R → R < R' → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M → 3 / (2 * c₀) * M * R' < 1 →
    ∀ (M_f ε : ℝ), 0 < ε → ∃ δ > 0, ∀ f : E3 → ℝ, C5Bounded f M_f →
      (∀ z, R ≤ ‖z‖ → f z = 0) →
      ShellLensDataClose g₁ (conformalChange f g₁) (metricDeriv g₁)
        (metricDeriv (conformalChange f g₁)) r₀ R δ →
      ∀ z ∈ outerShell3D r₀ R, |f z| < ε

/-- The zero factor is `C⁵`-bounded by any `M ≥ 0`. -/
theorem c5Bounded_zero {M : ℝ} (hM : 0 ≤ M) : C5Bounded (fun _ : E3 => (0 : ℝ)) M := by
  refine ⟨contDiff_const, fun j _ x => ?_⟩
  have h : iteratedFDeriv ℝ j (fun _ : E3 => (0 : ℝ)) x = 0 := by
    simp
  rw [h, norm_zero]
  exact hM

end MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D
