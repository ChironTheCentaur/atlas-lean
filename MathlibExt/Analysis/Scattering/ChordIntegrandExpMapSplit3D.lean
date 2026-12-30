/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
public import MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D

/-!
# Chord integrals of point-and-velocity integrands as local ray integrals (`BR-10l`, T1)

#1541's chord integral integrates a function `F(γ t)` along the chord of the shell launched at
`z` with velocity `v`; #1576 rewrites it as the local ray integral `∫_{-τ}^{τ} F(exp_z(t v)) dt`.
This file does the same for a general integrand that also sees the velocity of the chord and its
entry and exit times:

`∫_a^b Φ a b t (γ t) (γ' t) dt = ∫_{-τ}^{τ} Φ a b t (exp_z(t v)) (d/dt exp_z(t v)) dt`,

with values in any real Banach space `X` (Bochner integral). It covers

* the vector (1-form) transform with a weight, `Φ a b t x v = W(x, v) ⟪f x, v⟫`;
* the 2-tensor transform of #1585, `Φ a b t x v = F(x)(v, v)` (`tensorChordIntegral`);
* weights in the time left to the exit, `Φ a b t x v = Ψ(b - t, x, v)`, as in #1579's
  `chordTransform` (`chordIntegralOf_exit_eq_integral_expMap`);
* any polynomial in `v`.

## Main results

* `chord_unique`: two chords of the shell through the same launch `(z, v)` (both endpoints on
  `S_R`, `a < 0 < b`) have the same entry and exit times and agree in position AND velocity.
  This is what makes the integral well defined for integrands that see `γ'` or `a, b`.
* `IsChordIntegralOf`, `chordIntegralOf`, `chordIntegralOf_eq`: the integral over the chord, and
  its independence of the chord chosen.
* `hasDerivAt_expMap_line`: along the chord, `t ↦ exp_z(t v)` has derivative `γ' t` for
  `|t| < τ`, so the velocity in the ray form is the velocity of the chord.
* `chordIntegralOf_eq_integral_expMap`: the headline, the local ray form, given that the
  integrand vanishes on the chord for `|t| ≥ τ` (no return into the support).
* `chordIntegral_eq_chordIntegralOf`, `tensorChordIntegral_eq_chordIntegralOf`: #1541's and
  #1585's chord integrals are instances (by `rfl`), hence `tensorChordIntegral_eq` and
  `tensorChordIntegral_eq_integral_expMap`.

## Scope

* The identity is exact: no constant, no `h`. It says nothing about the gauge. The cap forms it
  feeds (#1585's `tensorCapForm`, paired with any class of fields as in #1595's
  `TensorLensCapCoercivityOn`) are defined for every field, so this holds whatever gauge is
  later imposed; it does not touch the refuted `GaugedTensorLensCapCoercivity`.
* #1586's catch carries over to the later pieces (kernel form, straight-line split, `Sym²`
  packaging; released), not to this one: their constants are for a fixed `h`, and after
  conjugation by `e^{D/h}` the off-diagonal constant of #1550 is `O(M²)`, not uniform in `h`.
* The no-return condition is a hypothesis, as in #1576. The collar hypotheses of #1541's
  `chordIntegral_eq` are carried as they are; `Dg = metricDeriv g` for the ray form.
* #1579's chords are `IsUnitShellGeodesic3D … τ` on `[-τ, τ]`; `ofUnit` (#1533) turns them into
  `ShellGeodesicOn … (-τ) τ`.
* No mathematical novelty is claimed: this is the change of variables to the exponential map
  along a geodesic.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.TensorLensCapCarlemanInjectivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D

/-! ## Uniqueness of the chord through a launch -/

section Unique

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' β β' β'' : ℝ → E3}
  {r₀ R c₀ C M K a b a' b' : ℝ}

/-- **The chord through a launch is unique**, with its velocity and its entry and exit times:
two chords of the shell with the same position and velocity at time `0`, `a < 0 < b`, and both
endpoints on `S_R`, have the same `a`, `b`, and agree in position and velocity on `[a, b]`. -/
theorem chord_unique (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (ha : a < 0) (hb : 0 < b)
    (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R)
    (hβ : ShellGeodesicOn g Dg β β' β'' r₀ R a' b') (ha' : a' < 0) (hb' : 0 < b')
    (hβa : ‖β a'‖ = R) (hβb : ‖β b'‖ = R) (h0 : β 0 = γ 0) (h1 : β' 0 = γ' 0) :
    a' = a ∧ b' = b ∧ ∀ t ∈ Icc a b, β t = γ t ∧ β' t = γ' t := by
  have key : ∀ t ∈ Icc (max a a') (min b b'), β t = γ t ∧ β' t = γ' t := fun t ht => by
    have hc : (0 : ℝ) ∈ Icc (max a a') (min b b') :=
      ⟨(max_lt ha ha').le, (lt_min hb hb').le⟩
    exact ShellGeodesicOn.unique hR hc₀ hM hK0 hg hK
      (hβ.mono (le_max_right _ _) (min_le_right _ _))
      (h.mono (le_max_left _ _) (min_le_left _ _)) hc h0 h1 ht
  have inβ := fun {s} (hs : s ∈ Ioo a' b') => norm_lt_of_mem_Ioo hc₀ hC hM hR.le hconv hg hβ hs
  have inγ := fun {s} (hs : s ∈ Ioo a b) => norm_lt_of_mem_Ioo hc₀ hC hM hR.le hconv hg h hs
  have hb2 : b = b' := by
    rcases lt_trichotomy b b' with h2 | h2 | h2
    · have h3 := (key b ⟨max_le (by linarith) (by linarith), by rw [min_eq_left h2.le]⟩).1
      have h4 := inβ (s := b) ⟨by linarith, h2⟩
      rw [h3, hγb] at h4; exact absurd h4 (lt_irrefl _)
    · exact h2
    · have h3 := (key b' ⟨max_le (by linarith) (by linarith), by rw [min_eq_right h2.le]⟩).1
      have h4 := inγ (s := b') ⟨by linarith, h2⟩
      rw [← h3, hβb] at h4; exact absurd h4 (lt_irrefl _)
  have ha2 : a = a' := by
    rcases lt_trichotomy a a' with h2 | h2 | h2
    · have h3 := (key a' ⟨by rw [max_eq_right h2.le], le_min (by linarith) (by linarith)⟩).1
      have h4 := inγ (s := a') ⟨h2, by linarith⟩
      rw [← h3, hβa] at h4; exact absurd h4 (lt_irrefl _)
    · exact h2
    · have h3 := (key a ⟨by rw [max_eq_left h2.le], le_min (by linarith) (by linarith)⟩).1
      have h4 := inβ (s := a) ⟨h2, by linarith⟩
      rw [h3, hγa] at h4; exact absurd h4 (lt_irrefl _)
  subst hb2 ha2
  exact ⟨rfl, rfl, fun t ht => key t (by simpa using ht)⟩

end Unique

/-! ## Chord integrals of a general integrand -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `I` is the integral of `Φ a b t (γ t) (γ' t)` over a chord `γ` of the shell on `[a, b]`
through `z` with velocity `v` at time `0`, with both endpoints on `S_R`. The integrand may
depend on the entry and exit times `a`, `b`, the time `t`, the position and the velocity. -/
def IsChordIntegralOf (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (Φ : ℝ → ℝ → ℝ → E3 → E3 → X) (z v : E3) (I : X) : Prop :=
  ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧ ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧
    γ 0 = z ∧ γ' 0 = v ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R ∧ I = ∫ t in a..b, Φ a b t (γ t) (γ' t)

open Classical in
/-- The integral of `Φ` over the chord launched at `z` with velocity `v`, and `0` if there is no
such chord. By `chordIntegralOf_eq` it does not depend on any choice. -/
def chordIntegralOf (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (Φ : ℝ → ℝ → ℝ → E3 → E3 → X) (z v : E3) : X :=
  if h : ∃ I, IsChordIntegralOf g Dg r₀ R Φ z v I then h.choose else 0

section Eq

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R c₀ C M K a b : ℝ}

/-- **The chord integral is well defined**: every chord through the launch gives the same value,
for an integrand that sees the velocity and the entry and exit times. -/
theorem chordIntegralOf_eq (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (ha : a < 0)
    (hb : 0 < b) (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R) (Φ : ℝ → ℝ → ℝ → E3 → E3 → X) :
    chordIntegralOf g Dg r₀ R Φ (γ 0) (γ' 0) = ∫ t in a..b, Φ a b t (γ t) (γ' t) := by
  have hex : ∃ I, IsChordIntegralOf g Dg r₀ R Φ (γ 0) (γ' 0) I :=
    ⟨_, γ, γ', γ'', a, b, ha, hb, h, rfl, rfl, hγa, hγb, rfl⟩
  rw [chordIntegralOf, dite_eq_left hex]
  obtain ⟨β, β', β'', a', b', ha', hb', hβ, h0, h1, hβa, hβb, hI⟩ := hex.choose_spec
  obtain ⟨rfl, rfl, key⟩ :=
    chord_unique hR hc₀ hC hM hK0 hconv hg hK h ha hb hγa hγb hβ ha' hb' hβa hβb h0 h1
  rw [hI]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith)] at ht
  simp only [(key t ht).1, (key t ht).2]

end Eq

/-! ## The local ray form -/

section Ray

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The velocity of the chord is the velocity of the ray** `t ↦ exp_z(t v)`, for `|t| < τ`,
under the hypotheses of #1576's `shellGeodesic_eq_expMap`. -/
theorem hasDerivAt_expMap_line (hF : IsGeodesicFamily g W C S δ T φ P) {γ γ' γ'' : ℝ → E3}
    {r₀ R a b : ℝ} (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a) (hτb : τ ≤ b)
    (hτv : τ * ‖v‖ ≤ ρ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    HasDerivAt (fun s => expMap g φ (z, s • v)) (γ' t) t := by
  have hab : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : HasDerivAt γ (γ' t) t :=
    (hγ.hasDeriv_γ t (Ioo_subset_Icc_self hab)).hasDerivAt (Icc_mem_nhds hab.1 hab.2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (shellGeodesic_eq_expMap hF hγ hshell h0 h0' hρ hP hτa hτb hτv hs).symm

/-- **The chord integral is a local ray integral** when the chord does not come back, for an
integrand of the point, the velocity, the time and the entry and exit times. Under the
hypotheses of `chordIntegralOf_eq` (with `Dg = metricDeriv g`) and of #1576's
`shellGeodesic_eq_expMap`, if the integrand vanishes on the chord for `|t| ≥ τ`, then
`chordIntegralOf Φ z v = ∫_{-τ}^{τ} Φ a b t (exp_z(t v)) (d/dt exp_z(t v)) dt`. -/
theorem chordIntegralOf_eq_integral_expMap (hF : IsGeodesicFamily g W C S δ T φ P)
    {γ γ' γ'' : ℝ → E3} {r₀ R a b c₀ C' M K : ℝ} (Φ : ℝ → ℝ → ℝ → E3 → E3 → X)
    (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b) (ha : a < 0) (hb : 0 < b)
    (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a) (hτb : τ ≤ b)
    (hτv : τ * ‖v‖ ≤ ρ) (hNR : ∀ t ∈ Icc a b, τ ≤ |t| → Φ a b t (γ t) (γ' t) = 0) :
    chordIntegralOf g (metricDeriv g) r₀ R Φ z v =
      ∫ t in Ioo (-τ) τ, Φ a b t (expMap g φ (z, t • v))
        (deriv (fun s => expMap g φ (z, s • v)) t) := by
  have hpos := fun {t : ℝ} (ht : t ∈ Ioo (-τ) τ) =>
    shellGeodesic_eq_expMap hF hγ hshell h0 h0' hρ hP hτa hτb hτv ht
  have hvel := fun {t : ℝ} (ht : t ∈ Ioo (-τ) τ) =>
    (hasDerivAt_expMap_line hF hγ hshell h0 h0' hρ hP hτa hτb hτv ht).deriv
  subst h0 h0'
  rw [chordIntegralOf_eq hR hc₀ hC hM hK0 hconv hg hK hγ ha hb hγa hγb,
    intervalIntegral.integral_of_le (by linarith)]
  have hcongr : ∫ t in Ioc a b, Φ a b t (γ t) (γ' t) =
      ∫ t in Ioc a b, (Ioo (-τ) τ).indicator (fun t => Φ a b t (expMap g φ (γ 0, t • γ' 0))
        (deriv (fun s => expMap g φ (γ 0, s • γ' 0)) t)) t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    by_cases htτ : t ∈ Ioo (-τ) τ
    · rw [indicator_of_mem htτ, ← hpos htτ, hvel htτ]
    · rw [indicator_of_notMem htτ]
      refine hNR t (Ioc_subset_Icc_self ht) ?_
      by_contra hlt
      exact htτ (abs_lt.1 (not_le.1 hlt))
  rw [hcongr, setIntegral_indicator measurableSet_Ioo]
  have hset : Ioc a b ∩ Ioo (-τ) τ = Ioo (-τ) τ := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  rw [hset]

/-- **The exit-time form** (#1579's `chordTransform` shape): for `Φ a b t x v = Ψ(b - t, x, v)`,
a weight in the time left to the exit, the ray form is
`∫_{-τ}^{τ} Ψ(b - t, exp_z(t v), d/dt exp_z(t v)) dt`, with `b` the exit time of the (unique)
chord. -/
theorem chordIntegralOf_exit_eq_integral_expMap (hF : IsGeodesicFamily g W C S δ T φ P)
    {γ γ' γ'' : ℝ → E3} {r₀ R a b c₀ C' M K : ℝ} (Ψ : ℝ → E3 → E3 → X)
    (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b) (ha : a < 0) (hb : 0 < b)
    (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a) (hτb : τ ≤ b)
    (hτv : τ * ‖v‖ ≤ ρ) (hNR : ∀ t ∈ Icc a b, τ ≤ |t| → Ψ (b - t) (γ t) (γ' t) = 0) :
    chordIntegralOf g (metricDeriv g) r₀ R (fun _ b t x w => Ψ (b - t) x w) z v =
      ∫ t in Ioo (-τ) τ, Ψ (b - t) (expMap g φ (z, t • v))
        (deriv (fun s => expMap g φ (z, s • v)) t) :=
  chordIntegralOf_eq_integral_expMap hF (fun _ b t x w => Ψ (b - t) x w) hR hc₀ hC hM hK0 hconv
    hg hK hγ ha hb hγa hγb hshell h0 h0' hρ hP hτa hτb hτv hNR

end Ray

/-! ## #1541's and #1585's chord integrals are instances -/

/-- #1541's chord integral of a function is the instance `Φ a b t x v = F x`. -/
theorem chordIntegral_eq_chordIntegralOf (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) (F : E3 → ℝ) (z v : E3) :
    chordIntegral g Dg r₀ R F z v = chordIntegralOf g Dg r₀ R (fun _ _ _ x _ => F x) z v :=
  rfl

/-- #1585's tensor chord integral is the instance `Φ a b t x v = F(x)(v, v)`. -/
theorem tensorChordIntegral_eq_chordIntegralOf (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) (F : TField) (z v : E3) :
    tensorChordIntegral g Dg r₀ R F z v =
      chordIntegralOf g Dg r₀ R (fun _ _ _ x w => quad (F x) w) z v :=
  rfl

section Tensor

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R c₀ C M K a b : ℝ}

/-- **#1585's tensor chord integral is well defined**: every chord through the launch gives the
same value of `∫ F(γ)(γ', γ')`. -/
theorem tensorChordIntegral_eq (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (ha : a < 0)
    (hb : 0 < b) (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R) (F : TField) :
    tensorChordIntegral g Dg r₀ R F (γ 0) (γ' 0) = ∫ t in a..b, quad (F (γ t)) (γ' t) := by
  rw [tensorChordIntegral_eq_chordIntegralOf]
  exact chordIntegralOf_eq hR hc₀ hC hM hK0 hconv hg hK h ha hb hγa hγb _

end Tensor

section TensorRay

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **The tensor chord integral is a local ray integral** when the chord does not come back:
`tensorChordIntegral F z v = ∫_{-τ}^{τ} F(exp_z(t v))(V t, V t) dt`, with
`V t = d/dt exp_z(t v)`. -/
theorem tensorChordIntegral_eq_integral_expMap (hF : IsGeodesicFamily g W C S δ T φ P)
    {γ γ' γ'' : ℝ → E3} {r₀ R a b c₀ C' M K : ℝ} (F : TField)
    (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C') (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C' M)
    (hK : DerivLipschitz (metricDeriv g) R K)
    (hγ : ShellGeodesicOn g (metricDeriv g) γ γ' γ'' r₀ R a b) (ha : a < 0) (hb : 0 < b)
    (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R)
    (hshell : outerShell3D r₀ R ⊆ W) {z v : E3} (h0 : γ 0 = z) (h0' : γ' 0 = v) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hP : ∀ w ∈ ball (0 : E3) ρ, (z, w) ∈ P) (hτa : τ ≤ -a) (hτb : τ ≤ b)
    (hτv : τ * ‖v‖ ≤ ρ) (hNR : ∀ t ∈ Icc a b, τ ≤ |t| → F (γ t) = 0) :
    tensorChordIntegral g (metricDeriv g) r₀ R F z v =
      ∫ t in Ioo (-τ) τ, quad (F (expMap g φ (z, t • v)))
        (deriv (fun s => expMap g φ (z, s • v)) t) := by
  rw [tensorChordIntegral_eq_chordIntegralOf]
  refine chordIntegralOf_eq_integral_expMap hF (fun _ _ _ x w => quad (F x) w) hR hc₀ hC hM hK0
    hconv hg hK hγ ha hb hγa hγb hshell h0 h0' hρ hP hτa hτb hτv fun t ht hτt => ?_
  simp only [hNR t ht hτt, quad, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end TensorRay

end MathlibExt.Analysis.Scattering.ChordIntegrandExpMapSplit3D
