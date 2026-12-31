/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TensorLayerStripping3D
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The uniform layer step for tensor layer stripping (tensor rigidity rung 6a)

Rung 6b (`TensorLayerStripping3D.layer_stripping`) strips layers of a **uniform** width `c`.
This file derives that uniform `LocalStep` from an abstract, class-quantitative local injectivity
theorem (rung 5d's shape), by compactness of the `τ`-range.

* `ChartClass marg m`: a class of charts given by finitely many margins `marg p i ≥ m i`. Every
  bound of the class is written as a margin: lower bounds (`s₀ − 1 ≥ m₁`, the `H_az` slack, the
  angular margin, the `hc` margin) directly, two-sided or upper bounds (`r ∈ [r₋, r₊]`,
  `‖g‖_{C⁴} ≤ B`) as `r₊ − r`, `B − ‖g‖`, …. The cap depth `η` is **not** in the class: it is
  chosen after the class, below the threshold `η₀(K)` that 5d returns.
* `exists_uniform_class`: if the margins of the chart attached to `Ω_τ` depend continuously on `τ`
  and are positive on a compact `T`, then all these charts lie in **one** class `K(m)`, `m > 0`.
* `LocalInj` (5d's conclusion on `Ω_τ`, abstract): a potential `v` on `Ω_τ` and `null (τ − c)`
  give a correction `v₂` with the boundary condition, `f = d^s v + d^s v₂` on `Ω_{τ−c}`, and
  `v₂ = 0` on a collar `Col τ`.
* `UCOn` (abstract unique continuation on `Ω_τ`: rung 5e-reg after extension by `0` beyond `∂M`,
  with `Ω_τ` connected): `d^s u = 0` on `Ω_τ` and `u = 0` on `Col τ` force `u = 0` on `Ω_τ`.
* `localStep_of_localInj`: `LocalInj` + `UCOn` on `(τ₀, τ₁]` with one `c > 0` give 6b's
  `LocalStep`, with the agreement clause.
* `QuantLocalInj`: 5d's constants depend on the class only. For every class `m > 0` there is
  `η₀ > 0` such that for every `η ∈ (0, η₀]` there is one layer depth `c > 0` for all `τ` whose
  chart lies in the class.
* `uniform_localStep` (rung 6a) and `uniform_layer_stripping` (6a + 6b).
* Control `not_localStep_of_vanishing_margin`: on an explicit model on `ℝ` the margin of the chart
  at `τ` is `τ`, which tends to `0` as `τ → 0`. Every hypothesis of `uniform_localStep` holds on
  `(0, 1]` except positivity of the margin at the endpoint `τ = 0`, and there is no `c > 0` with
  `LocalStep … c 0 1`. So positivity on the whole compact set is needed.
* Control `not_localStep_of_pointwise_depth`: in the same model with a constant margin, local
  injectivity holds at every `τ` with a `τ`-dependent depth `c_τ = τ/2`, and again no uniform `c`
  exists. So 5d's layer depth must be a function of the class only.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.UniformLayerStep3D

open Set MathlibExt.Analysis.Scattering.TensorLayerStripping3D

/-! ## Chart classes and compactness -/

section Class

variable {P ι : Type*}

/-- **The chart class `K(m)`**: every margin of the chart parameters `p` is at least `m i`. -/
def ChartClass (marg : P → ι → ℝ) (m : ι → ℝ) : Set P := {p | ∀ i, m i ≤ marg p i}

theorem ChartClass.mono {marg : P → ι → ℝ} {m m' : ι → ℝ} (h : m ≤ m') :
    ChartClass marg m' ⊆ ChartClass marg m :=
  fun _ hp i => (h i).trans (hp i)

/-- A function continuous and positive on a compact set has a positive lower bound there. -/
theorem exists_pos_lower_bound {X : Type*} [TopologicalSpace X] {T : Set X} (hT : IsCompact T)
    {g : X → ℝ} (hg : ContinuousOn g T) (hpos : ∀ x ∈ T, 0 < g x) :
    ∃ μ > 0, ∀ x ∈ T, μ ≤ g x := by
  rcases T.eq_empty_or_nonempty with h | hne
  · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
  · obtain ⟨t, ht, hmin⟩ := hT.exists_isMinOn hne hg
    exact ⟨g t, hpos t ht, fun x hx => hmin hx⟩

/-- **One class for a compact family.** If the margins of the chart `q x` depend continuously on
`x` and are positive on a compact `T`, then every `q x`, `x ∈ T`, lies in one class `K(m)`,
`m > 0`. (`x` is typically the level `τ`; it may also carry a base point of the level set.) -/
theorem exists_uniform_class [Finite ι] {X : Type*} [TopologicalSpace X] {T : Set X}
    (hT : IsCompact T) {marg : P → ι → ℝ} {q : X → P}
    (hcont : ∀ i, ContinuousOn (fun x => marg (q x) i) T)
    (hpos : ∀ x ∈ T, ∀ i, 0 < marg (q x) i) :
    ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧ ∀ x ∈ T, q x ∈ ChartClass marg m := by
  have h : ∀ i, ∃ μ > 0, ∀ x ∈ T, μ ≤ marg (q x) i :=
    fun i => exists_pos_lower_bound hT (hcont i) (fun x hx => hpos x hx i)
  choose m hm hle using h
  exact ⟨m, hm, fun x hx i => hle i x hx⟩

/-- The same, with the chart parameters continuous in `x` and the margins continuous on the
parameter space. -/
theorem exists_uniform_class_of_continuous [Finite ι] [TopologicalSpace P] {X : Type*}
    [TopologicalSpace X] {T : Set X} (hT : IsCompact T) {marg : P → ι → ℝ} {q : X → P}
    (hq : ContinuousOn q T) (hmarg : ∀ i, Continuous fun p => marg p i)
    (hpos : ∀ x ∈ T, ∀ i, 0 < marg (q x) i) :
    ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧ ∀ x ∈ T, q x ∈ ChartClass marg m :=
  exists_uniform_class hT (fun i => (hmarg i).comp_continuousOn hq) hpos

end Class

/-! ## From local injectivity to the local step -/

section Step

variable {M V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- **5d's conclusion on `Ω_τ`, abstract.** A potential `v` on `Ω_τ` and `null (τ − c)` give a
correction `v₂` with the boundary condition, `f = d^s v + d^s v₂` on `Ω_{τ−c}`, and `v₂ = 0`
on the collar `Col τ`. -/
def LocalInj (xt : M → ℝ) (ds : (M → V) → M → W) (bdry : (M → V) → Prop) (f : M → W)
    (null : ℝ → Prop) (Col : ℝ → Set M) (τ c : ℝ) : Prop :=
  ∀ v, IsPot xt ds bdry f τ v → null (τ - c) →
    ∃ v₂, bdry v₂ ∧ (∀ p ∈ Omega xt (τ - c), f p = ds v p + ds v₂ p) ∧ ∀ p ∈ Col τ, v₂ p = 0

/-- **Unique continuation on `Ω_τ` from the collar, abstract** (rung 5e-reg, after extension by
`0` beyond `∂M`, with `Ω_τ` connected). -/
def UCOn (xt : M → ℝ) (ds : (M → V) → M → W) (Col : ℝ → Set M) (τ : ℝ) : Prop :=
  ∀ u : M → V, (∀ p ∈ Omega xt τ, ds u p = 0) → (∀ p ∈ Col τ, u p = 0) →
    ∀ p ∈ Omega xt τ, u p = 0

/-- **Local injectivity + unique continuation give the local step with agreement.** -/
theorem localStep_of_localInj {xt : M → ℝ} {ds : (M → V) → M → W} {bdry : (M → V) → Prop}
    {f : M → W} {null : ℝ → Prop} {Col : ℝ → Set M} {c τ₀ τ₁ : ℝ}
    (hds : ∀ u w, ds (u + w) = ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (hc : 0 < c) (hinj : ∀ τ, τ₀ < τ → τ ≤ τ₁ → LocalInj xt ds bdry f null Col τ c)
    (huc : ∀ τ, τ₀ < τ → τ ≤ τ₁ → UCOn xt ds Col τ) :
    LocalStep xt ds bdry f null c τ₀ τ₁ := by
  refine ⟨hc, fun τ h0 h1 v hv hn => ?_⟩
  obtain ⟨v₂, hb₂, hf₂, hcol⟩ := hinj τ h0 h1 v hv hn
  have hsub : Omega xt τ ⊆ Omega xt (τ - c) := Omega_anti xt (by linarith)
  -- `d^s v₂ = 0` on `Ω_τ`, since `f = d^s v` there
  have hz : ∀ p ∈ Omega xt τ, ds v₂ p = 0 := by
    intro p hp
    have h := hf₂ p (hsub hp)
    rw [hv.1 p hp] at h
    exact (add_eq_left.1 h.symm)
  have hv₂ := huc τ h0 h1 v₂ hz hcol
  refine ⟨v + v₂, ⟨fun p hp => ?_, hbdry _ _ hv.2 hb₂⟩, fun p hp => ?_⟩
  · rw [hds, Pi.add_apply]; exact hf₂ p hp
  · simp [hv₂ p hp]

end Step

/-! ## Rung 6a: the uniform layer step -/

section Uniform

variable {M V W P ι : Type*} [AddCommGroup V] [AddCommGroup W]

/-- **5d's constants depend on the class only.** For every class `m > 0` there is a threshold
`η₀ > 0` (5d's output, not a bound of the class) such that for every cap depth `η ∈ (0, η₀]`
there is one layer depth `c > 0` serving every `τ` whose chart lies in the class.
`LI η τ c` is the local injectivity statement on `Ω_τ` proved with a chart of depth `η`. -/
def QuantLocalInj (marg : P → ι → ℝ) (q : ℝ → P) (LI : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ m : ι → ℝ, (∀ i, 0 < m i) → ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
    ∃ c > 0, ∀ τ, q τ ∈ ChartClass marg m → LI η τ c

/-- **Rung 6a: the uniform layer step.** The chart margins of `Ω_τ` are continuous and positive on
the compact `[τ₀, τ₁]`; local injectivity holds with class-only constants (5d), and unique
continuation holds on each `Ω_τ` (5e-reg). Then 6b's `LocalStep` holds with one `c > 0`, and
`c` is 5d's layer depth for the class `K(m)` at `η = η₀(K)/2`. -/
theorem uniform_localStep [Finite ι] {xt : M → ℝ} {ds : (M → V) → M → W}
    {bdry : (M → V) → Prop} {f : M → W} {null : ℝ → Prop} {Col : ℝ → Set M} {τ₀ τ₁ : ℝ}
    {marg : P → ι → ℝ} {q : ℝ → P}
    (hds : ∀ u w, ds (u + w) = ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (hcont : ∀ i, ContinuousOn (fun τ => marg (q τ) i) (Icc τ₀ τ₁))
    (hpos : ∀ τ ∈ Icc τ₀ τ₁, ∀ i, 0 < marg (q τ) i)
    (hquant : QuantLocalInj marg q fun _ τ c => LocalInj xt ds bdry f null Col τ c)
    (huc : ∀ τ, τ₀ < τ → τ ≤ τ₁ → UCOn xt ds Col τ) :
    ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧ (∀ τ ∈ Icc τ₀ τ₁, q τ ∈ ChartClass marg m) ∧
      ∃ c > 0, LocalStep xt ds bdry f null c τ₀ τ₁ := by
  obtain ⟨m, hm, hK⟩ := exists_uniform_class isCompact_Icc hcont hpos
  obtain ⟨η₀, hη₀, hη⟩ := hquant m hm
  obtain ⟨c, hc, hLI⟩ := hη (η₀ / 2) (by linarith) (by linarith)
  exact ⟨m, hm, hK, c, hc, localStep_of_localInj hds hbdry hc
    (fun τ h0 h1 => hLI τ (hK τ ⟨h0.le, h1⟩)) huc⟩

/-- **6a + 6b.** Under 6a's hypotheses, `If = 0` on every curve in `M` below `τ₁` (`null σ` for
all `σ ≤ τ₁`; REVIEW_1687 N1: `Ω_σ = {x̃ > σ} ∩ M`) and a potential `v₁` on `Ω_{τ₁}` give a
potential on `Ω_{τ₀}` that agrees with `v₁` on `Ω_{τ₁}`. -/
theorem uniform_layer_stripping [Finite ι] {xt : M → ℝ} {ds : (M → V) → M → W}
    {bdry : (M → V) → Prop} {f : M → W} {null : ℝ → Prop} {Col : ℝ → Set M} {τ₀ τ₁ : ℝ}
    {marg : P → ι → ℝ} {q : ℝ → P}
    (hds : ∀ u w, ds (u + w) = ds u + ds w) (hbdry : ∀ u w, bdry u → bdry w → bdry (u + w))
    (hcont : ∀ i, ContinuousOn (fun τ => marg (q τ) i) (Icc τ₀ τ₁))
    (hpos : ∀ τ ∈ Icc τ₀ τ₁, ∀ i, 0 < marg (q τ) i)
    (hquant : QuantLocalInj marg q fun _ τ c => LocalInj xt ds bdry f null Col τ c)
    (huc : ∀ τ, τ₀ < τ → τ ≤ τ₁ → UCOn xt ds Col τ)
    (hnull : ∀ σ, σ ≤ τ₁ → null σ) {v₁ : M → V} (h₁ : IsPot xt ds bdry f τ₁ v₁) :
    ∃ v, IsPot xt ds bdry f τ₀ v ∧ ∀ p ∈ Omega xt τ₁, v p = v₁ p := by
  obtain ⟨-, -, -, c, -, hstep⟩ := uniform_localStep hds hbdry hcont hpos hquant huc
  exact layer_stripping hstep (fun σ _ h => hnull σ h) h₁

end Uniform

/-! ## Control: a margin that vanishes at an endpoint -/

/-- The boundary condition of the model: `v = 0` on `(-∞, ε)` for some `ε > 0`. -/
def bdryM (v : ℝ → ℝ) : Prop := ∃ ε > 0, ∀ p < ε, v p = 0

/-- In the model (`f = 1`, `d^s v = v`), a potential on `Ω_τ` forces `τ > 0`. -/
theorem pos_of_isPot {τ : ℝ} {v : ℝ → ℝ}
    (hv : IsPot id (fun v => v) bdryM (fun _ => (1 : ℝ)) τ v) : 0 < τ := by
  obtain ⟨hf, ε, hε, h0⟩ := hv
  by_contra hτ
  replace hτ := not_lt.1 hτ
  have h1 := hf (min (ε / 2) 1) (by
    simp only [Omega, id, mem_ofPred_eq]
    exact lt_of_le_of_lt hτ (lt_min (by linarith) one_pos))
  have h2 := h0 (min (ε / 2) 1) (by have := min_le_left (ε / 2) 1; linarith)
  simp only at h1
  rw [h2] at h1
  norm_num at h1

/-- In the model, local injectivity holds at every `τ ≥ a > 0` with layer depth `a / 2`. -/
theorem localInj_model {a τ : ℝ} (ha : 0 < a) (hτ : a ≤ τ) :
    LocalInj id (fun v => v) bdryM (fun _ => (1 : ℝ)) (fun _ => True) (Omega id) τ (a / 2) := by
  intro v hv _
  obtain ⟨hf, ε, hε, h0⟩ := hv
  refine ⟨fun p => (if τ - a / 2 < p then 1 else 0) - v p, ⟨min ε (τ - a / 2),
    lt_min hε (by linarith), fun p hp => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 : ¬ τ - a / 2 < p := not_lt.2 (le_of_lt (lt_of_lt_of_le hp (min_le_right _ _)))
    simp [h1, h0 p (lt_of_lt_of_le hp (min_le_left _ _))]
  · simp only [Omega, id, mem_ofPred_eq] at hp
    simp [hp]
  · simp only [Omega, id, mem_ofPred_eq] at hp
    have h1 : τ - a / 2 < p := by linarith
    have h2 := hf p (by simpa [Omega] using hp)
    simp only at h2
    simp [h1, ← h2]

/-- In the model, no uniform `c > 0` gives `LocalStep … c 0 1`: the step at `τ = min c 1` would
lead from a potential on `Ω_τ` to one on `Ω_{τ−c}`, and `τ − c ≤ 0`. -/
theorem not_localStep_model :
    ¬ ∃ c > 0, LocalStep id (fun v => v) bdryM (fun _ => (1 : ℝ)) (fun _ => True) c 0 1 := by
  rintro ⟨c, hc, hstep⟩
  set τ := min c 1
  have hτ0 : 0 < τ := lt_min hc one_pos
  have hpot : IsPot id (fun v => v) bdryM (fun _ => (1 : ℝ)) τ
      (fun p => if τ < p then 1 else 0) :=
    ⟨fun p hp => by simp only [Omega, id, mem_ofPred_eq] at hp; simp [hp],
      τ, hτ0, fun p hp => by simp [not_lt.2 hp.le]⟩
  obtain ⟨w, hw, -⟩ := hstep.step τ hτ0 (min_le_right _ _) _ hpot trivial
  have := pos_of_isPot hw
  have : τ ≤ c := min_le_left _ _
  linarith

theorem bdryM_add (u w : ℝ → ℝ) (hu : bdryM u) (hw : bdryM w) : bdryM (u + w) := by
  obtain ⟨ε, hε, hu⟩ := hu
  obtain ⟨δ, hδ, hw⟩ := hw
  exact ⟨min ε δ, lt_min hε hδ, fun p hp => by
    simp [hu p (lt_of_lt_of_le hp (min_le_left _ _)),
      hw p (lt_of_lt_of_le hp (min_le_right _ _))]⟩

/-- **Control: a vanishing margin breaks the uniform step.** Model on `ℝ`: `x̃ = id`, `f = 1`,
`d^s v = v`, boundary condition `bdryM`, `null = True`, collar `Col τ = Ω_τ`; one margin,
`marg p = p`, and the chart at `τ` has parameter `q τ = τ`, so the margin `τ` tends to `0` as
`τ → 0`. On `[0, 1]`: the margin is continuous, positive on `(0, 1]` (only the endpoint fails),
`d^s` is additive, `bdryM` is closed under sums, unique continuation holds, and `QuantLocalInj`
holds with `c = m/2` for the class `m`. Yet there is no uniform `c > 0` with `LocalStep … c 0 1`. -/
theorem not_localStep_of_vanishing_margin :
    let marg : ℝ → Unit → ℝ := fun p _ => p
    let q : ℝ → ℝ := id
    (∀ u w : ℝ → ℝ, (fun v => v) (u + w) = (fun v => v) u + (fun v => v) w) ∧
    (∀ u w : ℝ → ℝ, bdryM u → bdryM w → bdryM (u + w)) ∧
    (∀ i, ContinuousOn (fun τ => marg (q τ) i) (Icc 0 1)) ∧
    (∀ τ ∈ Ioc (0 : ℝ) 1, ∀ i, 0 < marg (q τ) i) ∧
    QuantLocalInj marg q (fun _ τ c => LocalInj id (fun v => v) bdryM (fun _ => (1 : ℝ))
      (fun _ => True) (Omega id) τ c) ∧
    (∀ τ, UCOn id (fun v : ℝ → ℝ => v) (Omega id) τ) ∧
    ¬ ∃ c > 0, LocalStep id (fun v => v) bdryM (fun _ => (1 : ℝ)) (fun _ => True) c 0 1 :=
  ⟨fun _ _ => rfl, bdryM_add, fun _ => continuousOn_id, fun τ hτ _ => hτ.1,
    fun m hm => ⟨1, one_pos, fun _ _ _ =>
      ⟨m () / 2, by linarith [hm ()], fun _ hτ => localInj_model (hm ()) (hτ ())⟩⟩,
    fun _ u hu _ p hp => hu p hp, not_localStep_model⟩

/-- **Control: 5d's layer depth must depend on the class only, not on `τ`.** The same model with
the constant margin `1` (positive on all of `[0, 1]`, endpoint included). Local injectivity holds
at every `τ` with a `τ`-dependent depth (`c_τ = τ/2` for `τ > 0`; for `τ ≤ 0` there is no
potential on `Ω_τ`, so any depth works). Yet there is no uniform `c > 0` with
`LocalStep … c 0 1`. -/
theorem not_localStep_of_pointwise_depth :
    let marg : ℝ → Unit → ℝ := fun _ _ => 1
    let q : ℝ → ℝ := id
    (∀ i, ContinuousOn (fun τ => marg (q τ) i) (Icc 0 1)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, 0 < marg (q τ) i) ∧
    (∀ τ, ∃ c > 0, LocalInj id (fun v => v) bdryM (fun _ => (1 : ℝ)) (fun _ => True)
      (Omega id) τ c) ∧
    ¬ ∃ c > 0, LocalStep id (fun v => v) bdryM (fun _ => (1 : ℝ)) (fun _ => True) c 0 1 := by
  refine ⟨fun _ => continuousOn_const, fun _ _ _ => one_pos, fun τ => ?_, not_localStep_model⟩
  rcases lt_or_ge 0 τ with hτ | hτ
  · exact ⟨τ / 2, by linarith, localInj_model hτ le_rfl⟩
  · exact ⟨1, one_pos, fun v hv _ => absurd (pos_of_isPot hv) (not_lt.2 hτ)⟩

end MathlibExt.Analysis.Scattering.UniformLayerStep3D
