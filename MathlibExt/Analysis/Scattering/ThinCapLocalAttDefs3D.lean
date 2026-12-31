/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D
public import MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-!
# Local injectivity of the weighted and attenuated X-ray transforms at a boundary point:
statements (`BR-13n`, local)

The local form of `ThinCapAttDefs3D`'s `WA7Statement` and `AttA7Statement`, in the shape of
`ThinCapLocalInjectivity3D.local_injective`: at a point `p` of the outer sphere `|x| = R`, the
weighted (or attenuated) integrals of `f` over the shell chords lying in `B̄(p, ε)` vanish, and
then `f = 0` on the shell near `p`. Statements only; the proofs wait for `WA7`'s pieces.

These are known theorems (Paternain, Salo, Uhlmann and Zhou, Amer. J. Math. 141 (2019), local
form by the Uhlmann–Vasy method), not new mathematics.

## Scope

* The hypotheses on the metric are those of `local_injective`: global collar bounds and the
  convexity condition `3/(2c₀) M R < 1` on the shell. The weight is a weight of the whole shell
  (`IsShellWeight`); the attenuation is `C³` on `ℝ³`. The known theorems need these only near `p`.
* `f` is continuous on the shell. No stability is claimed.

## Checks

* `LocalWShellXRayVanishes.of_shell`, `LocalAttShellXRayVanishes.of_shell`: the full data give the
  local data.
* `localAttShellXRayVanishes_zero_iff`: at zero attenuation the local data are those of
  `local_injective`, and `localAtt_zero` specializes `LocalAttStatement` to the hypotheses and
  conclusion of `local_injective`; `localW_id` does the same for `LocalWStatement` at `N = 1`,
  `W = id`.
-/

@[expose] public section

open MeasureTheory Set Metric Real
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D

/-- The weighted integrals of `f` vanish over the shell chords that lie in `B̄(p, ε)`. -/
def LocalWShellXRayVanishes {N : ℕ} (G : Form3D) (r₀ R : ℝ) (p : E3) (ε : ℝ) (W : MWeight N)
    (f : E3 → Vec N) : Prop :=
  ∀ (ξ ξ' ξ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a b →
    ‖ξ a‖ = R → ‖ξ b‖ = R → (∀ u ∈ Icc a b, ξ u ∈ closedBall p ε) →
    ∫ t in a..b, W (ξ t) (ξ' t) (f (ξ t)) = 0

/-- The attenuated integrals `∫ exp(-∫_t^b a) f` vanish over the shell chords in `B̄(p, ε)`. -/
def LocalAttShellXRayVanishes (G : Form3D) (r₀ R : ℝ) (p : E3) (ε : ℝ) (att f : E3 → ℝ) :
    Prop :=
  ∀ (ξ ξ' ξ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn G (metricDeriv G) ξ ξ' ξ'' r₀ R a b →
    ‖ξ a‖ = R → ‖ξ b‖ = R → (∀ u ∈ Icc a b, ξ u ∈ closedBall p ε) →
    ∫ t in a..b, rexp (-∫ s in t..b, att (ξ s)) * f (ξ t) = 0

/-- **Local injectivity with matrix weights at a point of the outer sphere.** -/
def LocalWStatement : Prop :=
  ∀ (N : ℕ) (G : Form3D) (r₀ R c₀ C M : ℝ) (W : MWeight N) (p : E3) (ε : ℝ), SmoothMetric G →
    0 < r₀ → r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 → IsShellWeight W r₀ R → ‖p‖ = R → 0 < ε →
    ∀ f : E3 → Vec N, ContinuousOn f (outerShell3D r₀ R) →
      LocalWShellXRayVanishes G r₀ R p ε W f →
      ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0

/-- **Local injectivity of the attenuated transform at a point of the outer sphere.** -/
def LocalAttStatement : Prop :=
  ∀ (G : Form3D) (r₀ R c₀ C M : ℝ) (att : E3 → ℝ) (p : E3) (ε : ℝ), SmoothMetric G → 0 < r₀ →
    r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 → ContDiff ℝ 3 att → ‖p‖ = R → 0 < ε →
    ∀ f : E3 → ℝ, ContinuousOn f (outerShell3D r₀ R) →
      LocalAttShellXRayVanishes G r₀ R p ε att f →
      ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0

/-- The full weighted data give the local data. -/
theorem LocalWShellXRayVanishes.of_shell {N : ℕ} {G : Form3D} {r₀ R ε : ℝ} {p : E3}
    {W : MWeight N} {f : E3 → Vec N} (h : WShellXRayVanishes G (metricDeriv G) r₀ R W f) :
    LocalWShellXRayVanishes G r₀ R p ε W f :=
  fun ξ ξ' ξ'' a b hab hξ ha hb _ => h ξ ξ' ξ'' a b hab hξ ha hb

/-- The full attenuated data give the local data. -/
theorem LocalAttShellXRayVanishes.of_shell {G : Form3D} {r₀ R ε : ℝ} {p : E3} {att f : E3 → ℝ}
    (h : AttShellXRayVanishes G (metricDeriv G) r₀ R att f) :
    LocalAttShellXRayVanishes G r₀ R p ε att f :=
  fun ξ ξ' ξ'' a b hab hξ ha hb _ => h ξ ξ' ξ'' a b hab hξ ha hb

/-- With no attenuation the local attenuated data are the local X-ray data. -/
theorem localAttShellXRayVanishes_zero_iff (G : Form3D) (r₀ R : ℝ) (p : E3) (ε : ℝ)
    (f : E3 → ℝ) :
    LocalAttShellXRayVanishes G r₀ R p ε (fun _ => 0) f ↔ LocalShellXRayVanishes G r₀ R p ε f := by
  simp [LocalAttShellXRayVanishes, LocalShellXRayVanishes]

/-- At `a = 0` the local attenuated statement is `local_injective`'s. -/
theorem localAtt_zero (h : LocalAttStatement) {G : Form3D} {r₀ R c₀ C M ε : ℝ} {p : E3}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hp : ‖p‖ = R) (hε : 0 < ε) {f : E3 → ℝ}
    (hfc : ContinuousOn f (outerShell3D r₀ R)) (hI : LocalShellXRayVanishes G r₀ R p ε f) :
    ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0 :=
  h G r₀ R c₀ C M (fun _ => 0) p ε hG hr₀ hr₀R hc₀ hC hM hg hconv contDiff_const hp hε f hfc
    ((localAttShellXRayVanishes_zero_iff _ _ _ _ _ _).2 hI)

/-- With `N = 1` and `W = id` the local weighted statement is `local_injective`'s: a scalar `f`
enters as `f · e₀`. -/
theorem localW_id (h : LocalWStatement) {G : Form3D} {r₀ R c₀ C M ε : ℝ} {p : E3}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hp : ‖p‖ = R) (hε : 0 < ε) {f : E3 → ℝ}
    (hfc : ContinuousOn f (outerShell3D r₀ R)) (hI : LocalShellXRayVanishes G r₀ R p ε f) :
    ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0 := by
  set v : Vec 1 := EuclideanSpace.single 0 1 with hv
  obtain ⟨δ, hδ, hz⟩ := h 1 G r₀ R c₀ C M (fun _ _ => ContinuousLinearMap.id ℝ (Vec 1)) p ε hG
    hr₀ hr₀R hc₀ hC hM hg hconv (isShellWeight_id 1 r₀ R) hp hε (fun z => f z • v)
    (hfc.smul continuousOn_const) fun ξ ξ' ξ'' a b hab hξ ha hb hB => by
      simp only [ContinuousLinearMap.id_apply]
      rw [intervalIntegral.integral_smul_const, hI ξ ξ' ξ'' a b hab hξ ha hb hB, zero_smul]
  refine ⟨δ, hδ, fun z hz' => ?_⟩
  have hv0 : v ≠ 0 := by
    rw [hv]
    intro h0
    have := congrArg (fun x : Vec 1 => x 0) h0
    simp at this
  exact (smul_eq_zero.1 (hz z hz')).resolve_right hv0

end MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D
