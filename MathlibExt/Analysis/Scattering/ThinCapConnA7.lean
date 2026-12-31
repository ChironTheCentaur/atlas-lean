/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapConnW3D
public import MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
public import MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D

/-!
# Injectivity of the X-ray transform with a connection on the shell (`BR-13n`, `ConnA7`)

For a connection `A : E3 → E3 →L (ℝᴺ →L ℝᴺ)`, linear in the direction, the transform of
`f : E3 → ℝᴺ` over a chord `γ : [a, b]` is `∫_a^b Φ(t) f(γ t) dt`, where `Φ` is the transport of
the chord: `Φ' = Φ A(γ, γ')` on `[a, b]` with `Φ(b) = 1`. `ConnShellXRayVanishes` says these
integrals vanish on every shell chord with both ends on `S_R`: for each chord, a transport `Φ` with
`∫ Φ f = 0` exists. The transport exists (`exists_transport`) and is unique (`transport_unique`),
so this is the vanishing of the transform, not a choice, and it is equivalent to the `∀ Φ` form
(`connShellXRayVanishes_iff_forall`).

`connW` (`ThinCapConnW3D`) gives a weight `W` of the shell with `W' = W A` along the chords. On a
chord, `W(t) = W(b) Φ(t)` by uniqueness for `Y' = Y A` (`eq_zero_of_right_linear`), so the weighted
integral of `f` is `W(b)` applied to the connection integral, which vanishes. `WA7` (whole shell)
and `localW` (one boundary point) then give the injectivity.

## Main results

* `connA7_of : ConnWStatement → WA7Statement → ConnA7Statement`, and `connA7 : ConnA7Statement`.
* `localConn_of : ConnWStatement → LocalWStatement → LocalConnStatement`, and
  `localConn : LocalConnStatement`.

## Scope

Same hypotheses as `WA7` and `localW`: a `C³` metric with the collar bounds and convex spheres on
the shell, and here a `C³` connection, `f` continuous on the shell. No stability, and the
connection is not assumed small, skew or abelian.

## References

No mathematical novelty is claimed: this is the reduction of the transform with a connection to
one with a matrix weight, as in

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707–1750.
-/

@[expose] public section

open MeasureTheory Set Metric Real
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttA7Shell
open MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapConnW3D

set_option maxSynthPendingDepth 3

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapConnA7

/-! ## The statements -/

/-- `Φ` is the transport of the connection `A` along the chord `γ : [a, b]`: `Φ' = Φ A(γ, γ')`
on `[a, b]`, `Φ(b) = 1`. -/
def IsTransport {N : ℕ} (A : E3 → E3 →L[ℝ] Mat N) (γ γ' : ℝ → E3) (a b : ℝ) (Φ : ℝ → Mat N) :
    Prop :=
  Φ b = 1 ∧ ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ t ∘L A (γ t) (γ' t)) (Icc a b) t

/-- The X-ray transform of `f` with the connection `A` vanishes on every shell chord with both
ends on `S_R`. -/
def ConnShellXRayVanishes {N : ℕ} (G : Form3D) (r₀ R : ℝ) (A : E3 → E3 →L[ℝ] Mat N)
    (f : E3 → Vec N) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R →
    ∃ Φ : ℝ → Mat N, IsTransport A γ γ' a b Φ ∧ ∫ t in a..b, Φ t (f (γ t)) = 0

/-- The same, on the shell chords that lie in `B̄(p, ε)`. -/
def LocalConnShellXRayVanishes {N : ℕ} (G : Form3D) (r₀ R : ℝ) (p : E3) (ε : ℝ)
    (A : E3 → E3 →L[ℝ] Mat N) (f : E3 → Vec N) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R → (∀ u ∈ Icc a b, γ u ∈ closedBall p ε) →
    ∃ Φ : ℝ → Mat N, IsTransport A γ γ' a b Φ ∧ ∫ t in a..b, Φ t (f (γ t)) = 0

/-- **`ConnA7`**: injectivity of the X-ray transform with a connection on the shell. -/
def ConnA7Statement : Prop :=
  ∀ (N : ℕ) (G : Form3D) (r₀ R c₀ C M : ℝ) (A : E3 → E3 →L[ℝ] Mat N),
    SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M → 3 / (2 * c₀) * M * R < 1 →
    ContDiff ℝ 3 A → ∀ f : E3 → Vec N, ContinuousOn f (outerShell3D r₀ R) →
      ConnShellXRayVanishes G r₀ R A f → ∀ z ∈ outerShell3D r₀ R, f z = 0

/-- **Local `ConnA7`** at a point `p` of the outer sphere. -/
def LocalConnStatement : Prop :=
  ∀ (N : ℕ) (G : Form3D) (r₀ R c₀ C M : ℝ) (A : E3 → E3 →L[ℝ] Mat N) (p : E3) (ε : ℝ),
    SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M → 3 / (2 * c₀) * M * R < 1 →
    ContDiff ℝ 3 A → ‖p‖ = R → 0 < ε → ∀ f : E3 → Vec N, ContinuousOn f (outerShell3D r₀ R) →
      LocalConnShellXRayVanishes G r₀ R p ε A f →
      ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0

/-! ## Uniqueness for `Y' = Y B` -/

section Right

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **Grönwall backwards**: a solution of `D' = D B` on `[a, b]` with `D b = 0` vanishes. -/
theorem eq_zero_of_right_linear {D B : ℝ → 𝔸} {K a b : ℝ} (hK : ∀ t ∈ Icc a b, ‖B t‖ ≤ K)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (D t * B t) (Icc a b) t) (hb : D b = 0) :
    ∀ t ∈ Icc a b, D t = 0 := by
  have hm : MapsTo (fun s : ℝ => -s) (Icc (-b) (-a)) (Icc a b) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hE : ∀ s ∈ Icc (-b) (-a), HasDerivWithinAt (fun s => D (-s)) (-(D (-s) * B (-s)))
      (Icc (-b) (-a)) s := by
    intro s hs
    have h1 := (hD (-s) (hm hs)).scomp s (hasDerivWithinAt_neg (s := Icc (-b) (-a)) (x := s)) hm
    simpa [Function.comp_def] using h1
  have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f := fun s => D (-s)) (fun s hs => (hE s hs).continuousWithinAt)
    (fun s hs => (hE s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    (by simpa using hb)
    (fun s hs => by
      rw [norm_neg, mul_comm K]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (hK _ (hm (Ico_subset_Icc_self hs))) (norm_nonneg _)))
  intro t ht
  simpa using h0 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

end Right

/-- A continuous map on a compact interval, here `t ↦ A(γ t, γ' t)`, is bounded. -/
lemma exists_bound_chord {N : ℕ} {A : E3 → E3 →L[ℝ] Mat N} (hA : Continuous A)
    {γ γ' : ℝ → E3} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) (hγ' : ContinuousOn γ' (Icc a b)) :
    ∃ K, ∀ t ∈ Icc a b, ‖A (γ t) (γ' t)‖ ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn ((hA.comp_continuousOn hγ).clm_apply hγ')

/-- **The transport of a chord is unique.** -/
theorem transport_unique {N : ℕ} {A : E3 → E3 →L[ℝ] Mat N} (hA : Continuous A)
    {γ γ' : ℝ → E3} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) (hγ' : ContinuousOn γ' (Icc a b))
    {Φ Ψ : ℝ → Mat N} (hΦ : IsTransport A γ γ' a b Φ) (hΨ : IsTransport A γ γ' a b Ψ) :
    ∀ t ∈ Icc a b, Φ t = Ψ t := by
  obtain ⟨K, hK⟩ := exists_bound_chord hA hγ hγ'
  have h := eq_zero_of_right_linear (D := fun t => Φ t - Ψ t) (B := fun t => A (γ t) (γ' t))
    hK (fun t ht => by
      have h1 := (hΦ.2 t ht).sub (hΨ.2 t ht)
      rw [sub_mul]
      exact h1) (by simp [hΦ.1, hΨ.1])
  intro t ht
  exact sub_eq_zero.1 (h t ht)

/-! ## From the connection to the weight -/

/-- **On a chord, the weighted integral of `f` vanishes** when the connection integral does, for a
weight with `W' = W A` along the chord. -/
theorem integral_weight_eq_zero {N : ℕ} {G : Form3D} {r₀ R : ℝ} {A : E3 → E3 →L[ℝ] Mat N}
    (hA : Continuous A) {W : MWeight N} {f : E3 → Vec N} (hfc : ContinuousOn f (outerShell3D r₀ R))
    {γ γ' γ'' : ℝ → E3} {a b : ℝ} (hab : a < b)
    (h : ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => W (γ s) (γ' s))
      (W (γ t) (γ' t) ∘L A (γ t) (γ' t)) (Icc a b) t)
    {Φ : ℝ → Mat N} (hΦ : IsTransport A γ γ' a b Φ) (hI : ∫ t in a..b, Φ t (f (γ t)) = 0) :
    ∫ t in a..b, W (γ t) (γ' t) (f (γ t)) = 0 := by
  have hγ : ContinuousOn γ (Icc a b) := fun t ht => (h.hasDeriv_γ t ht).continuousWithinAt
  have hγ' : ContinuousOn γ' (Icc a b) := fun t ht => (h.hasDeriv_γ' t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := exists_bound_chord hA hγ hγ'
  set Wb := W (γ b) (γ' b)
  have hD := eq_zero_of_right_linear (D := fun t => W (γ t) (γ' t) - Wb * Φ t)
    (B := fun t => A (γ t) (γ' t)) hK (fun t ht => by
      have h1 := (hW t ht).sub ((hΦ.2 t ht).const_mul Wb)
      rw [sub_mul, mul_assoc]
      exact h1) (by simp [hΦ.1, Wb])
  have hcongr : EqOn (fun t => W (γ t) (γ' t) (f (γ t))) (fun t => Wb (Φ t (f (γ t))))
      (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have := sub_eq_zero.1 (hD t ht)
    simp only
    rw [this]
    rfl
  have hΦc : ContinuousOn Φ (Icc a b) := fun t ht => (hΦ.2 t ht).continuousWithinAt
  have hfγ : ContinuousOn (fun t => f (γ t)) (Icc a b) :=
    hfc.comp hγ fun t ht => h.in_shell t ht
  have hint : IntervalIntegrable (fun t => Φ t (f (γ t))) volume a b :=
    (hΦc.clm_apply hfγ).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_congr hcongr, Wb.intervalIntegral_comp_comm hint, hI, map_zero]

/-! ## The data are not vacuous -/

/-- From a weight with `W' = W A` along the chord, `W(b)⁻¹ W` is the transport. -/
theorem isTransport_of_weight {N : ℕ} {A : E3 → E3 →L[ℝ] Mat N} {W : MWeight N}
    {γ γ' : ℝ → E3} {a b : ℝ} (hu : IsUnit (W (γ b) (γ' b)))
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => W (γ s) (γ' s))
      (W (γ t) (γ' t) ∘L A (γ t) (γ' t)) (Icc a b) t) :
    IsTransport A γ γ' a b (fun t => Ring.inverse (W (γ b) (γ' b)) * W (γ t) (γ' t)) := by
  refine ⟨Ring.inverse_mul_cancel _ hu, fun t ht => ?_⟩
  have h1 := (hW t ht).const_mul (Ring.inverse (W (γ b) (γ' b)))
  convert h1 using 1
  exact (mul_assoc _ _ _).symm

/-- **Every shell chord has a transport**, for a `C³` connection: `W(b)⁻¹ W` with `connW`'s
weight. So `ConnShellXRayVanishes` is not vacuous. -/
theorem exists_transport {N : ℕ} {G : Form3D} {r₀ R c₀ C M : ℝ} {A : E3 → E3 →L[ℝ] Mat N}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hA : ContDiff ℝ 3 A) {γ γ' γ'' : ℝ → E3} {a b : ℝ}
    (hab : a < b) (h : ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b) (ha : ‖γ a‖ = R)
    (hb : ‖γ b‖ = R) : ∃ Φ : ℝ → Mat N, IsTransport A γ γ' a b Φ := by
  obtain ⟨W, -, hWch⟩ := connW N G r₀ R c₀ C M A hG hr₀ hr₀R hc₀ hC hM hg hconv hA
  have hc := hWch γ γ' γ'' a b hab h ha hb
  exact ⟨_, isTransport_of_weight (hc b ⟨hab.le, le_rfl⟩).1 fun t ht => (hc t ht).2⟩

/-- **The data in the `∀ Φ` form.** `ConnShellXRayVanishes` holds iff the connection integral
vanishes for EVERY transport of every chord. -/
theorem connShellXRayVanishes_iff_forall {N : ℕ} {G : Form3D} {r₀ R c₀ C M : ℝ}
    {A : E3 → E3 →L[ℝ] Mat N} (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hA : ContDiff ℝ 3 A) (f : E3 → Vec N) :
    ConnShellXRayVanishes G r₀ R A f ↔
      ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b →
        ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b → ‖γ a‖ = R → ‖γ b‖ = R →
        ∀ Φ : ℝ → Mat N, IsTransport A γ γ' a b Φ → ∫ t in a..b, Φ t (f (γ t)) = 0 := by
  constructor
  · intro hI γ γ' γ'' a b hab h ha hb Ψ hΨ
    obtain ⟨Φ, hΦ, hΦI⟩ := hI γ γ' γ'' a b hab h ha hb
    have hγ : ContinuousOn γ (Icc a b) := fun t ht => (h.hasDeriv_γ t ht).continuousWithinAt
    have hγ' : ContinuousOn γ' (Icc a b) := fun t ht => (h.hasDeriv_γ' t ht).continuousWithinAt
    have he := transport_unique hA.continuous hγ hγ' hΦ hΨ
    rw [← hΦI]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab.le] at ht
    rw [he t ht]
  · intro hI γ γ' γ'' a b hab h ha hb
    obtain ⟨Φ, hΦ⟩ := exists_transport hG hr₀ hr₀R hc₀ hC hM hg hconv hA hab h ha hb
    exact ⟨Φ, hΦ, hI γ γ' γ'' a b hab h ha hb Φ hΦ⟩

/-! ## Injectivity -/

/-- **`ConnA7` from `ConnW` and `WA7`.** -/
theorem connA7_of (hW : ConnWStatement) (h7 : WA7Statement) : ConnA7Statement := by
  intro N G r₀ R c₀ C M A hG hr₀ hr₀R hc₀ hC hM hg hconv hA f hfc hI
  obtain ⟨W, hWs, hWch⟩ := hW N G r₀ R c₀ C M A hG hr₀ hr₀R hc₀ hC hM hg hconv hA
  refine h7 N G r₀ R c₀ C M W hG hr₀ hr₀R hc₀ hC hM hg hconv hWs f hfc ?_
  intro γ γ' γ'' a b hab hγ ha hb
  obtain ⟨Φ, hΦ, hΦI⟩ := hI γ γ' γ'' a b hab hγ ha hb
  exact integral_weight_eq_zero hA.continuous hfc hab hγ
    (fun t ht => (hWch γ γ' γ'' a b hab hγ ha hb t ht).2) hΦ hΦI

/-- **Local `ConnA7` from `ConnW` and `localW`.** -/
theorem localConn_of (hW : ConnWStatement) (hL : LocalWStatement) : LocalConnStatement := by
  intro N G r₀ R c₀ C M A p ε hG hr₀ hr₀R hc₀ hC hM hg hconv hA hp hε f hfc hI
  obtain ⟨W, hWs, hWch⟩ := hW N G r₀ R c₀ C M A hG hr₀ hr₀R hc₀ hC hM hg hconv hA
  refine hL N G r₀ R c₀ C M W p ε hG hr₀ hr₀R hc₀ hC hM hg hconv hWs hp hε f hfc ?_
  intro γ γ' γ'' a b hab hγ ha hb hB
  obtain ⟨Φ, hΦ, hΦI⟩ := hI γ γ' γ'' a b hab hγ ha hb hB
  exact integral_weight_eq_zero hA.continuous hfc hab hγ
    (fun t ht => (hWch γ γ' γ'' a b hab hγ ha hb t ht).2) hΦ hΦI

/-- **`ConnA7`**: the X-ray transform with a `C³` connection is injective on the shell, for a `C³`
metric with the collar bounds and convex spheres. -/
theorem connA7 : ConnA7Statement := connA7_of connW wa7

/-- **Local `ConnA7`**: at a point of the outer sphere, a function whose connection integrals
vanish over the shell chords in `B̄(p, ε)` vanishes on the shell near `p`. -/
theorem localConn : LocalConnStatement := localConn_of connW localW

end MathlibExt.Analysis.Scattering.ThinCapConnA7
