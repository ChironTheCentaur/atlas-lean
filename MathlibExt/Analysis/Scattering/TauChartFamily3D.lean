/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UniformLayerStep3D
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Constructions

/-!
# The chart family over (level, base point), the cutoff step and a.e. layer stripping
(tensor rigidity, after rung 6a)

Rung 6a (`UniformLayerStep3D`) took one chart per level `τ`, pointwise equalities, and a local
step whose correction was handed over ready-made. This file restates it in the form the end
theorem uses (rulings R1–R4 of the plan, on REVIEW_1710):

* **R3, a.e.** `IsPotAE`, `LocalStepAE`, `layer_stripping_ae`: potentials of `L²`-type fields,
  `f = d^s v` **almost everywhere** on `Ω_τ`, and agreement a.e. The induction is #1687's, with
  every equality a.e.
* **R2, the cutoff step.** `localStepAE_of_cutoff`: given a potential `v` on `Ω_τ`, a cutoff
  `u = χ v` (`χ = 1` on `Ω_{τ+ε}`, so `u = v` and `d^s u = d^s v` a.e. there) with the boundary
  condition, apply local injectivity (5d's shape, `LocalInjAE`) to `f' = f − d^s u`, which
  vanishes a.e. on `Ω_{τ+ε}`. The new potential is `u + v₂`, and it agrees with `v` a.e. on
  `Ω_τ` by unique continuation from the collar `Col (τ + ε) ⊆ Ω_{τ+ε}`. The step gains `c − ε`.
* **R4, charts over (level, base point).** `uniform_localStepAE`: the chart parameters `q (τ, p)`
  are indexed by a COMPACT set `S ⊆ ℝ × B` (levels and base points of the level sets). Their
  margins are continuous and positive on `S`, so one class `K(m)` holds on all of `S`
  (`exists_uniform_class`), and the local step holds with one depth. With `ε = c/2` each step gains
  `c/2`. The finite cap cover and the gluing of the cap corrections are inside `LocalInjAE`; the
  gluing lemma itself is `GlueCapsWeak3D`.
* **R1, η-free margins.** `sphereMarg`: for #1624's shell, whose level sets are spheres (`r = τ`),
  the `η → 0` limits of the chart margins: `c_M = d(1 + d) r / 2`
  (the relative azimuthal margin's `η`-free part), the hc limit `((1 + d)² + d² − 1) r²`, the room
  `r − r₀` and `R − r` (the unit-dependent `(1 + d) r − 1` is dropped, VACUITY_AUDIT F6). They do
  not depend on the base point (rotation), and `sphere_uniform_class` gives one class on any
  compact range of levels inside `(max r₀ 0, R)`. The `η`-dependent margins at a given `η` are 5d's `η₀(K)` (R1).
* **Control.** `not_exists_class_of_flat`: if the level sets flatten at an endpoint (a margin is
  continuous on the compact set but vanishes at one point), no class with positive margins holds.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TauChartFamily3D

open Set MeasureTheory Filter
open MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.UniformLayerStep3D

/-! ## R3: potentials and layer stripping almost everywhere -/

section AE

variable {M V W : Type*} [MeasurableSpace M] (μ : Measure M)

/-- `f = d^s v` a.e. on `Ω_τ`, and `v` satisfies the boundary condition. -/
def IsPotAE (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop) (f : M → W) (τ : ℝ)
    (v : M → V) : Prop :=
  (∀ᵐ p ∂μ, p ∈ Omega xt τ → f p = ds v p) ∧ bdry v

variable {μ}

theorem IsPotAE.mono {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop} {f : M → W}
    {σ τ : ℝ} {v : M → V} (h : IsPotAE μ xt ds bdry f σ v) (hστ : σ ≤ τ) :
    IsPotAE μ xt ds bdry f τ v :=
  ⟨h.1.mono fun _ hp hpτ => hp (Omega_anti xt hστ hpτ), h.2⟩

variable (μ)

/-- **The local step a.e.**, with a uniform depth `c` and agreement a.e. on `Ω_τ`. -/
structure LocalStepAE (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop) (f : M → W)
    (null : ℝ → Prop) (c τ₀ τ₁ : ℝ) : Prop where
  c_pos : 0 < c
  step : ∀ τ, τ₀ < τ → τ ≤ τ₁ → ∀ v, IsPotAE μ xt ds bdry f τ v → null (τ - c) →
    ∃ w, IsPotAE μ xt ds bdry f (τ - c) w ∧ ∀ᵐ p ∂μ, p ∈ Omega xt τ → w p = v p

variable {μ}

/-- **Layer stripping a.e.** (#1687's induction with a.e. equalities). -/
theorem layer_stripping_ae {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop}
    {f : M → W} {null : ℝ → Prop} {c τ₀ τ₁ : ℝ} (h : LocalStepAE μ xt ds bdry f null c τ₀ τ₁)
    (hnull : ∀ σ, τ₀ - c < σ → σ ≤ τ₁ → null σ) {v₁ : M → V}
    (h₁ : IsPotAE μ xt ds bdry f τ₁ v₁) :
    ∃ v, IsPotAE μ xt ds bdry f τ₀ v ∧ ∀ᵐ p ∂μ, p ∈ Omega xt τ₁ → v p = v₁ p := by
  have hc := h.c_pos
  set N := ⌈(τ₁ - τ₀) / c⌉₊
  have key : ∀ n : ℕ, n ≤ N → ∃ w, IsPotAE μ xt ds bdry f (τ₁ - n * c) w ∧
      ∀ᵐ p ∂μ, p ∈ Omega xt τ₁ → w p = v₁ p := by
    intro n
    induction n with
    | zero => intro _; exact ⟨v₁, by simpa using h₁, Eventually.of_forall fun _ _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw, hwa⟩ := ih (Nat.le_of_succ_le hn)
      have hnN : (n : ℝ) < (τ₁ - τ₀) / c := (Nat.lt_ceil).1 (Nat.lt_of_succ_le hn)
      have hlt : (n : ℝ) * c < τ₁ - τ₀ := by rwa [lt_div_iff₀ hc] at hnN
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hσ : null (τ₁ - n * c - c) := hnull _ (by linarith) (by nlinarith)
      obtain ⟨w', hw', hwa'⟩ := h.step _ (by linarith) (by nlinarith) w hw hσ
      refine ⟨w', ?_, ?_⟩
      · have e : τ₁ - ((n + 1 : ℕ) : ℝ) * c = τ₁ - n * c - c := by push_cast; ring
        rw [e]; exact hw'
      · filter_upwards [hwa, hwa'] with p h1 h2 hp
        rw [h2 (Omega_anti xt (by nlinarith) hp), h1 hp]
  obtain ⟨w, hw, hwa⟩ := key N le_rfl
  refine ⟨w, hw.mono ?_, hwa⟩
  have : (τ₁ - τ₀) / c ≤ N := Nat.le_ceil _
  rw [div_le_iff₀ hc] at this
  linarith

end AE

/-! ## R2: the cutoff step -/

section Cutoff

variable {M V W : Type*} [MeasurableSpace M] {μ : Measure M} [AddCommGroup V] [AddCommGroup W]

variable (μ) in
/-- **5d's local injectivity, a.e., abstract.** A field `g` that vanishes a.e. on `Ω_σ`, with
`nullF g (σ − c)` (its X-ray data vanish on the curves of the layer), is `d^s v₂` a.e. on
`Ω_{σ−c}` for some `v₂` with the boundary condition and `v₂ = 0` a.e. on the collar `Col σ`. -/
def LocalInjAE (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop)
    (nullF : (M → W) → ℝ → Prop) (Col : ℝ → Set M) (σ c : ℝ) : Prop :=
  ∀ g : M → W, (∀ᵐ p ∂μ, p ∈ Omega xt σ → g p = 0) → nullF g (σ - c) →
    ∃ v₂, bdry v₂ ∧ (∀ᵐ p ∂μ, p ∈ Omega xt (σ - c) → g p = ds v₂ p) ∧
      ∀ᵐ p ∂μ, p ∈ Col σ → v₂ p = 0

variable (μ) in
/-- **Unique continuation a.e. on `Ω_τ` from a collar** (5e-reg; `GlueCapsWeak3D` for the weak
`dsF`): every admissible `u` (`adm`, e.g. `H¹` on the extended collar) with `d^s u = 0` a.e.
on `Ω_τ` and `u = 0` a.e. on `C` has `u = 0` a.e. on `Ω_τ`. Proved for the weak `dsF` in
`UCOnTau3D`. -/
def UCOnAE (xt : M → ℝ) (ds : (M → V) → M → W) (adm : (M → V) → Prop) (τ : ℝ) (C : Set M) :
    Prop :=
  ∀ u : M → V, adm u → (∀ᵐ p ∂μ, p ∈ Omega xt τ → ds u p = 0) → (∀ᵐ p ∂μ, p ∈ C → u p = 0) →
    ∀ᵐ p ∂μ, p ∈ Omega xt τ → u p = 0

variable (μ) in
/-- **The cutoff of a potential** (`u = χ v`, `χ = 1` on `Ω_{τ+ε}`, `supp χ ⊆ Ω_τ`): `u` has the
boundary condition, and `u = v`, `d^s u = d^s v` a.e. on `Ω_{τ+ε}` (weak product rule). -/
def CutoffAt (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop) (τ ε : ℝ)
    (v : M → V) : Prop :=
  ∃ u, bdry u ∧ (∀ᵐ p ∂μ, p ∈ Omega xt (τ + ε) → u p = v p) ∧
    ∀ᵐ p ∂μ, p ∈ Omega xt (τ + ε) → ds u p = ds v p

omit [AddCommGroup V] [AddCommGroup W] in
/-- **`CutoffAt` holds with `u := v`** (RULING_CUTOFF, 2027-01-01): `IsPotAE` already asks the
boundary condition of the potential (`IsPotAE.2`), so no cutoff function is needed. The real
cut-and-extend work sits where the correction `v₂` is built (cap split / glue). -/
theorem cutoffAt_self {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop} {f : M → W}
    {τ ε : ℝ} {v : M → V} (hv : IsPotAE μ xt ds bdry f τ v) : CutoffAt μ xt ds bdry τ ε v :=
  ⟨v, hv.2, Filter.Eventually.of_forall fun _ _ => rfl, Filter.Eventually.of_forall fun _ _ => rfl⟩

/-- `d^s` of a difference, from additivity a.e. -/
theorem ds_sub_ae {ds : (M → V) → M → W} (hds : ∀ u w, ds (u + w) =ᵐ[μ] ds u + ds w)
    (u w : M → V) : ds (u - w) =ᵐ[μ] ds u - ds w := by
  have h := hds (u - w) w
  rw [sub_add_cancel] at h
  filter_upwards [h] with p hp
  simp only [Pi.add_apply] at hp
  simp [hp]

/-- **R2: the local step from a cutoff, local injectivity and unique continuation.** For `τ`
in `(τ₀, τ₁]`, a potential `v` on `Ω_τ` is cut off to `u` (`CutoffAt`); local injectivity at
`σ = τ + ε` applied to `f − d^s u` gives `v₂` (the cutoff is `u := v`, `cutoffAt_self`; no
`hcut` hypothesis since RULING_CUTOFF), and `u + v₂` is a potential on `Ω_{τ+ε−c}` that
agrees with `v` a.e. on `Ω_τ` by unique continuation from `Col (τ + ε)`. So the local step holds
with depth `c − ε`. -/
theorem localStepAE_of_cutoff {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop}
    {f : M → W} {nullF : (M → W) → ℝ → Prop} {Col : ℝ → Set M} {c ε τ₀ τ₁ : ℝ}
    (hds : ∀ u w, ds (u + w) =ᵐ[μ] ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (hnullF : ∀ u σ, bdry u → nullF f σ → nullF (f - ds u) σ)
    (hε : 0 < ε) (hεc : ε < c)
    (hinj : ∀ τ, τ₀ < τ → τ ≤ τ₁ → LocalInjAE μ xt ds bdry nullF Col (τ + ε) c)
    (hcol : ∀ τ, τ₀ < τ → τ ≤ τ₁ → Col (τ + ε) ⊆ Omega xt (τ + ε))
    {adm : (M → V) → Prop} (hadm : ∀ u w, bdry u → bdry w → adm (u - w))
    (huc : ∀ τ, τ₀ < τ → τ ≤ τ₁ → UCOnAE μ xt ds adm τ (Col (τ + ε))) :
    LocalStepAE μ xt ds bdry (f) (nullF f) (c - ε) τ₀ τ₁ := by
  refine ⟨by linarith, fun τ h0 h1 v hv hn => ?_⟩
  obtain ⟨u, hbu, huv, hduv⟩ : CutoffAt μ xt ds bdry τ ε v := cutoffAt_self hv
  have hσ : τ + ε - c = τ - (c - ε) := by ring
  -- `f' = f − d^s u` vanishes a.e. on `Ω_{τ+ε}`
  have hsub : Omega xt (τ + ε) ⊆ Omega xt τ := Omega_anti xt (by linarith)
  have hg0 : ∀ᵐ p ∂μ, p ∈ Omega xt (τ + ε) → (f - ds u) p = 0 := by
    filter_upwards [hv.1, hduv] with p hf hd hp
    simp [hf (hsub hp), hd hp]
  obtain ⟨v₂, hb₂, hf₂, hc₂⟩ := hinj τ h0 h1 (f - ds u) hg0 (by rw [hσ]; exact hnullF u _ hbu hn)
  have hw := hds u v₂
  refine ⟨u + v₂, ⟨?_, hbdry _ _ hbu hb₂⟩, ?_⟩
  · rw [← hσ]
    filter_upwards [hf₂, hw] with p hp hwp hpΩ
    have := hp hpΩ
    simp only [Pi.sub_apply] at this
    rw [hwp, Pi.add_apply, ← this]; abel
  · -- `e = (u + v₂) − v`: `d^s e = 0` a.e. on `Ω_τ` and `e = 0` a.e. on `Col (τ + ε)`
    have hΩ : Omega xt τ ⊆ Omega xt (τ - (c - ε)) := Omega_anti xt (by linarith)
    have hde : ∀ᵐ p ∂μ, p ∈ Omega xt τ → ds (u + v₂ - v) p = 0 := by
      filter_upwards [ds_sub_ae hds (u + v₂) v, hw, hf₂, hv.1] with p he hwp hp hfp hpΩ
      have h2 := hp (by rw [hσ]; exact hΩ hpΩ)
      simp only [Pi.sub_apply] at h2
      rw [he, Pi.sub_apply, hwp, Pi.add_apply, ← hfp hpΩ]
      rw [← sub_eq_zero.2 h2.symm]; abel
    have hce : ∀ᵐ p ∂μ, p ∈ Col (τ + ε) → (u + v₂ - v) p = 0 := by
      filter_upwards [huv, hc₂] with p h1' h2' hp
      simp [h1' (hcol τ h0 h1 hp), h2' hp]
    filter_upwards [huc τ h0 h1 _ (hadm _ _ (hbdry _ _ hbu hb₂) hv.2) hde hce] with p hp hpΩ
    have := hp hpΩ
    simp only [Pi.sub_apply, Pi.add_apply] at this
    exact sub_eq_zero.1 this

end Cutoff

/-! ## R4: one class over (level, base point), and the uniform a.e. step -/

section Uniform

variable {M V W P ι B : Type*} [MeasurableSpace M] {μ : Measure M} [AddCommGroup V]
  [AddCommGroup W] [TopologicalSpace B]

/-- **5d's constants depend on the class only, with charts over (level, base point).** For every
class `m > 0` there is `η₀ > 0` such that every `η ∈ (0, η₀]` has one depth `c > 0` serving
every level `σ` all of whose charts `q (σ, p)`, `(σ, p) ∈ S`, lie in the class, and which lies
at or above some level of `S` (CAP_GLUE_SCOPE, 2027-01-01: below every level of `S` the class
condition is vacuous and no chart serves the layer, so without this premise the step is asked on
layers no chart reaches; the loop only uses levels `σ = τ + ε > τ₀`). -/
def QuantLocalInjIdx (marg : P → ι → ℝ) (q : ℝ × B → P) (S : Set (ℝ × B))
    (LI : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ m : ι → ℝ, (∀ i, 0 < m i) → ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
    ∃ c > 0, ∀ σ, (∃ x ∈ S, x.1 ≤ σ) →
      (∀ p, (σ, p) ∈ S → q (σ, p) ∈ ChartClass marg m) → LI η σ c

/-- **The uniform a.e. layer step over (level, base point).** `S` is the compact set of levels
and base points; every level `σ ∈ (τ₀, τ₁ + 1]` used by a step has all its charts in `S`. The
chart margins are continuous and positive on `S`, so one class holds; then 5d at `η₀/2`, a cutoff
of width `ε = min (c/2) 1`, and unique continuation give `LocalStepAE` with depth `≥ c/2`. -/
theorem uniform_localStepAE [Finite ι] {xt : M → ℝ} {ds : (M → V) → M → W}
    {bdry : (M → V) → Prop} {f : M → W} {nullF : (M → W) → ℝ → Prop} {Col : ℝ → Set M}
    {τ₀ τ₁ : ℝ} {marg : P → ι → ℝ} {q : ℝ × B → P} {S : Set (ℝ × B)} (hS : IsCompact S)
    (hds : ∀ u w, ds (u + w) =ᵐ[μ] ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (hnullF : ∀ u σ, bdry u → nullF f σ → nullF (f - ds u) σ)
    (hcont : ∀ i, ContinuousOn (fun x => marg (q x) i) S)
    (hpos : ∀ x ∈ S, ∀ i, 0 < marg (q x) i)
    (hquant : QuantLocalInjIdx marg q S fun _ σ c => LocalInjAE μ xt ds bdry nullF Col σ c)
    (hcol : ∀ σ, Col σ ⊆ Omega xt σ) {adm : (M → V) → Prop}
    (hadm : ∀ u w, bdry u → bdry w → adm (u - w))
    (huc : ∀ τ σ, τ < σ → UCOnAE μ xt ds adm τ (Col σ)) (hlow : ∃ x ∈ S, x.1 ≤ τ₀) :
    ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧ (∀ x ∈ S, q x ∈ ChartClass marg m) ∧
      ∃ c' > 0, LocalStepAE μ xt ds bdry f (nullF f) c' τ₀ τ₁ := by
  obtain ⟨m, hm, hK⟩ := exists_uniform_class hS hcont hpos
  obtain ⟨η₀, hη₀, hη⟩ := hquant m hm
  obtain ⟨c, hc, hLI⟩ := hη (η₀ / 2) (by linarith) (by linarith)
  set ε := min (c / 2) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hεc : ε < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨m, hm, hK, c - ε, by linarith, localStepAE_of_cutoff hds hbdry hnullF hε hεc
    (fun τ hτ _ => hLI _ (by
      obtain ⟨x, hx, hxτ⟩ := hlow
      exact ⟨x, hx, by linarith⟩) fun p hp => hK _ hp) (fun τ _ _ => hcol _)
    hadm (fun τ _ _ => huc τ _ (by linarith))⟩

/-- **Uniform a.e. layer stripping.** With `nullF f σ` for every `σ ≤ τ₁` and a potential
`v₁` on `Ω_{τ₁}`, there is a potential on `Ω_{τ₀}` agreeing with `v₁` a.e. on `Ω_{τ₁}`. -/
theorem uniform_layer_stripping_ae [Finite ι] {xt : M → ℝ} {ds : (M → V) → M → W}
    {bdry : (M → V) → Prop} {f : M → W} {nullF : (M → W) → ℝ → Prop} {Col : ℝ → Set M}
    {τ₀ τ₁ : ℝ} {marg : P → ι → ℝ} {q : ℝ × B → P} {S : Set (ℝ × B)} (hS : IsCompact S)
    (hds : ∀ u w, ds (u + w) =ᵐ[μ] ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (hnullF : ∀ u σ, bdry u → nullF f σ → nullF (f - ds u) σ)
    (hcont : ∀ i, ContinuousOn (fun x => marg (q x) i) S)
    (hpos : ∀ x ∈ S, ∀ i, 0 < marg (q x) i)
    (hquant : QuantLocalInjIdx marg q S fun _ σ c => LocalInjAE μ xt ds bdry nullF Col σ c)
    (hcol : ∀ σ, Col σ ⊆ Omega xt σ) {adm : (M → V) → Prop}
    (hadm : ∀ u w, bdry u → bdry w → adm (u - w))
    (huc : ∀ τ σ, τ < σ → UCOnAE μ xt ds adm τ (Col σ))
    (hnull : ∀ σ, σ ≤ τ₁ → nullF f σ) {v₁ : M → V} (h₁ : IsPotAE μ xt ds bdry f τ₁ v₁)
    (hlow : ∃ x ∈ S, x.1 ≤ τ₀) :
    ∃ v, IsPotAE μ xt ds bdry f τ₀ v ∧ ∀ᵐ p ∂μ, p ∈ Omega xt τ₁ → v p = v₁ p := by
  obtain ⟨-, -, -, c, -, hstep⟩ :=
    uniform_localStepAE hS hds hbdry hnullF hcont hpos hquant hcol hadm huc hlow
  exact layer_stripping_ae hstep (fun σ _ h => hnull σ h) h₁

end Uniform

/-! ## R1: the η-free margins of the sphere family (#1624's shell) -/

/-- The `η → 0` limits of the polar-cap chart margins at radius `r` with offset `d`, for the shell
`r₀ ≤ ‖z‖ ≤ R` (`LevelSetCollarInBox3D.xM`): 0: `c_M = d (1 + d) r / 2`; 1: hc,
`s₀² + d² r² − r² → ((1 + d)² + d² − 1) r²`; 2: `r − r₀`; 3: `R − r`.

VACUITY_AUDIT F6 (2027-01-01): the former component `(1 + d) r − 1` (the limit of `s₀ − 1`) is
dropped. It had no consumer, and it is not scale-invariant: it forbade every level
`r ≤ 1/(1 + d)`, so for `r₀ < 1/(1 + d)` the layers near `r₀` had no class charts. Every component
kept here is positive at every level of the open shell (`sphereMarg_pos`). -/
def sphereMarg (d r₀ R : ℝ) (r : ℝ) : Fin 4 → ℝ :=
  ![d * (1 + d) * r / 2, ((1 + d) ^ 2 + d ^ 2 - 1) * r ^ 2, r - r₀, R - r]

theorem continuous_sphereMarg (d r₀ R : ℝ) (i : Fin 4) :
    Continuous fun r => sphereMarg d r₀ R r i := by
  fin_cases i <;> simp [sphereMarg] <;> fun_prop

/-- Positivity of the sphere margins: `d > 0`, `0 < r`, `r₀ < r < R`. No lower bound on `r` in
units of length (F6). -/
theorem sphereMarg_pos {d r₀ R r : ℝ} (hd : 0 < d) (hr : 0 < r) (hr₀ : r₀ < r)
    (hR : r < R) (i : Fin 4) : 0 < sphereMarg d r₀ R r i := by
  fin_cases i <;> simp [sphereMarg]
  · positivity
  · have : 0 < (1 + d) ^ 2 + d ^ 2 - 1 := by nlinarith
    positivity
  · linarith
  · linarith

/-- **One class for the sphere family.** The chart at `(τ, p)` has radius `r = τ` whatever the base
point `p` (rotation), so for a compact set `S` of (level, base point) pairs whose levels lie in
`(max r₀ 0, R)`, one class with positive margins contains every chart. The cap parameter
is `d ∈ (0, 1]`: 5d's class needs `dhi ≤ 1` (REVIEW_1715 L2), and the family has `dlo = dhi = d`. -/
theorem sphere_uniform_class {B : Type*} [TopologicalSpace B] {d r₀ R : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) {S : Set (ℝ × B)} (hS : IsCompact S)
    (hlev : ∀ x ∈ S, 0 < x.1 ∧ r₀ < x.1 ∧ x.1 < R) :
    d ∈ Ioc 0 1 ∧ ∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧
      ∀ x ∈ S, x.1 ∈ ChartClass (sphereMarg d r₀ R) m :=
  ⟨⟨hd, hd1⟩, exists_uniform_class (q := fun x : ℝ × B => x.1) hS
    (fun i => ((continuous_sphereMarg d r₀ R i).comp continuous_fst).continuousOn)
    (fun x hx i => sphereMarg_pos hd (hlev x hx).1 (hlev x hx).2.1 (hlev x hx).2.2 i)⟩

/-! ## Control: a flattening level set -/

/-- **Control: if a margin vanishes at one point of the compact set (the level set flattens there,
so its convexity margin is `0`), no class with positive margins contains every chart.** -/
theorem not_exists_class_of_flat {P ι X : Type*} {marg : P → ι → ℝ} {q : X → P} {S : Set X}
    {x : X} (hx : x ∈ S) {i : ι} (h0 : marg (q x) i ≤ 0) :
    ¬ ∃ m : ι → ℝ, (∀ j, 0 < m j) ∧ ∀ y ∈ S, q y ∈ ChartClass marg m := by
  rintro ⟨m, hm, hK⟩
  have := hK x hx i
  linarith [hm i]

/-- The flattening family on `[0, 1]`: curvature margin `1 − τ` (the level set at `τ = 1` is
flat). It is continuous and positive on `[0, 1)`, yet no class holds on `[0, 1]`. -/
theorem flat_family_control :
    (Continuous fun τ : ℝ => 1 - τ) ∧ (∀ τ ∈ Ico (0 : ℝ) 1, 0 < 1 - τ) ∧
    ¬ ∃ m : Unit → ℝ, (∀ j, 0 < m j) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, τ ∈ ChartClass (fun τ (_ : Unit) => 1 - τ) m :=
  ⟨by fun_prop, fun τ hτ => by linarith [hτ.2],
    not_exists_class_of_flat (q := id) (x := (1 : ℝ)) (i := ()) ⟨zero_le_one, le_rfl⟩
      (by simp)⟩

end MathlibExt.Analysis.Scattering.TauChartFamily3D
