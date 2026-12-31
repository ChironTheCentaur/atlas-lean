/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# Curve families with a flow: the substitution behind the true kernel (rung 4d0, step 1)

Rung 4d0 writes the normal form of `B_F` for a curved family (`ScatTensorDefs3D.CurveFamily`) as
an integral operator. Expanding `|B_F u|²` gives a triple integral `∫ dm ∫ dt ∫ dt'` over the
launch data `m = (z, λ, θ)` and two curve times. This module supplies the substitution that turns
it into `∫ dn ∫ dτ ∫ dt` with `n = Φ_t m` the point reached at time `t`, `τ = t' - t`:

* `lintegral_flow_pair`: for a flow `Φ` whose time-`t` maps all preserve `μ`,
  `∫ dm ∫ dt ∫ dt' Q(Φ_t m, t' - t, t) = ∫ dn ∫ dτ ∫ dt Q(n, τ, t)` (lower integrals, any
  measurable `Q ≥ 0`).
* `FlowCurveFamily`: a curve family together with a flow on `(z, λ, θ)` that moves the base point
  along the curves and carries the velocities, and whose time maps preserve Lebesgue measure.
  The flow property and the measure preservation (Liouville) are fields: Mathlib has no
  Liouville theorem, so for a general family they are named hypotheses (plan option A).
* `FlowCurveFamily.integral_pair`, `FlowCurveFamily.integral_weight_sq_norm` (step 1b): the
  Bochner form, and `∫ dm W(m) ‖∫ dt b m t‖² = ∫ dt ∫ dn ∫ dτ W b conj b` in flow coordinates;
  `bfIntegrand_Φ`, `bfIntegrand_Φ_self`: the `B_F` integrand seen from the point reached.
* `modelFlow`, `modelFlowFamily`: the fields hold for the model family of `ScatTensorDefs3D`
  (parabolic rays, normal speed `λ + 2κ(θ) t`), with `measurePreserving_modelFlow` proved from
  two skew translations (`measurePreserving_skewAdd`, `measurePreserving_skewAdd'`).

## Scope

Steps 1 and 1b of rung 4d0 (`herglotz-d1/t3-a2/PAPER_4d0.md`). Not here: the change of
variables at a fixed point (step 2) that turns `(n, τ)` into a pair of points, and the blow-up at
the diagonal (step 3).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

namespace MathlibExt.Analysis.Scattering.TrueKernelFlow3D

open ScatTensorDefs3D ScatteringTensorFrozenOp3D ScatteringTensorSymbol3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Flow

/-- `‖∫ f‖² = ∫ dt ∫ dt' f(t) conj f(t')` for integrable `f`. -/
theorem sq_norm_integral_eq {X : Type*} [MeasurableSpace X] {ν : Measure X} (f : X → ℂ) :
    ((‖∫ t, f t ∂ν‖ ^ 2 : ℝ) : ℂ) = ∫ t, ∫ t', f t * conj (f t') ∂ν ∂ν := by
  simp_rw [integral_const_mul, integral_conj, integral_mul_const]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} [SFinite μ]


/-- Flow substitution: if every time-`t` map of `Φ` preserves `μ`, then
`∫ dm ∫ dt ∫ dt' Q(Φ_t m, t' - t, t) = ∫ dn ∫ dτ ∫ dt Q(n, τ, t)`. -/
theorem lintegral_flow_pair (Φ : ℝ → M → M) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hm : Measurable (fun p : ℝ × M => Φ p.1 p.2)) {Q : M → ℝ → ℝ → ENNReal}
    (hQ : Measurable (fun p : M × ℝ × ℝ => Q p.1 p.2.1 p.2.2)) :
    ∫⁻ m, ∫⁻ t, ∫⁻ t', Q (Φ t m) (t' - t) t ∂volume ∂volume ∂μ =
      ∫⁻ n, ∫⁻ τ, ∫⁻ t, Q n τ t ∂volume ∂volume ∂μ := by
  have h1 : ∀ m t, ∫⁻ t', Q (Φ t m) (t' - t) t = ∫⁻ τ, Q (Φ t m) τ t := fun m t =>
    lintegral_sub_right_eq_self (fun τ => Q (Φ t m) τ t) t
  simp_rw [h1]
  have mA : Measurable (fun q : (M × ℝ) × ℝ => Q (Φ q.1.2 q.1.1) q.2 q.1.2) :=
    hQ.comp ((hm.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have mB : ∀ t, Measurable (fun p : M × ℝ => Q p.1 p.2 t) := fun t =>
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have mC : Measurable (fun q : (ℝ × M) × ℝ => Q q.1.2 q.2 q.1.1) :=
    hQ.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have mD : ∀ n, Measurable (fun p : ℝ × ℝ => Q n p.2 p.1) := fun n =>
    hQ.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  rw [lintegral_lintegral_swap (mA.lintegral_prod_right').aemeasurable]
  have h2 : ∀ t, ∫⁻ m, ∫⁻ τ, Q (Φ t m) τ t ∂volume ∂μ = ∫⁻ n, ∫⁻ τ, Q n τ t ∂volume ∂μ :=
    fun t => (hΦ t).lintegral_comp (f := fun n => ∫⁻ τ, Q n τ t) (mB t).lintegral_prod_right'
  simp_rw [h2]
  rw [lintegral_lintegral_swap (mC.lintegral_prod_right').aemeasurable]
  congr 1; ext n
  exact lintegral_lintegral_swap (mD n).aemeasurable

/-- The time-sorted pair map `(t, m, t') ↦ (t, Φ_t m, t' - t)` preserves `vol × μ × vol`. -/
theorem measurePreserving_flowPairT (Φ : ℝ → M → M) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hm : Measurable (fun p : ℝ × M => Φ p.1 p.2)) :
    MeasurePreserving (fun p : ℝ × M × ℝ => (p.1, Φ p.1 p.2.1, p.2.2 - p.1))
      ((volume : Measure ℝ).prod (μ.prod volume)) ((volume : Measure ℝ).prod (μ.prod volume)) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun (t : ℝ) (q : M × ℝ) => (Φ t q.1, q.2 - t))
    ((hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).sub measurable_fst))
    (ae_of_all _ fun t => ((hΦ t).prod (measurePreserving_sub_right volume t)).map_eq)

/-- **Flow substitution, Bochner form.** For `Q` integrable on `vol × μ × vol`,
`∫ dt ∫ dm ∫ dt' Q(t, Φ_t m, t' - t) = ∫ dt ∫ dn ∫ dτ Q(t, n, τ)`. -/
theorem integral_flow_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ → M → M) (hΦ : ∀ t, MeasurePreserving (Φ t) μ μ)
    (hm : Measurable (fun p : ℝ × M => Φ p.1 p.2)) {Q : ℝ × M × ℝ → E}
    (hQ : Integrable Q ((volume : Measure ℝ).prod (μ.prod volume))) :
    ∫ t, ∫ m, ∫ t', Q (t, Φ t m, t' - t) ∂volume ∂μ ∂volume =
      ∫ t, ∫ n, ∫ τ, Q (t, n, τ) ∂volume ∂μ ∂volume := by
  have hΨ := measurePreserving_flowPairT Φ hΦ hm
  have hQΨ : Integrable (fun p : ℝ × M × ℝ => Q (p.1, Φ p.1 p.2.1, p.2.2 - p.1))
      ((volume : Measure ℝ).prod (μ.prod volume)) :=
    (hΨ.integrable_comp hQ.aestronglyMeasurable).2 hQ
  have e1 := integral_map (μ := (volume : Measure ℝ).prod (μ.prod volume))
    hΨ.measurable.aemeasurable (f := Q) (by rw [hΨ.map_eq]; exact hQ.aestronglyMeasurable)
  rw [hΨ.map_eq] at e1
  rw [integral_prod _ hQ] at e1
  rw [integral_prod _ hQΨ] at e1
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), ∫ q, Q (t, q) ∂(μ.prod volume) =
      ∫ n, ∫ τ, Q (t, n, τ) ∂volume ∂μ := by
    filter_upwards [hQ.prod_right_ae] with t ht
    exact integral_prod _ ht
  have h2 : ∀ᵐ t ∂(volume : Measure ℝ),
      ∫ q, Q (t, Φ t q.1, q.2 - t) ∂(μ.prod volume) =
      ∫ m, ∫ t', Q (t, Φ t m, t' - t) ∂volume ∂μ := by
    filter_upwards [hQΨ.prod_right_ae] with t ht
    exact integral_prod _ ht
  rw [integral_congr_ae h1, integral_congr_ae h2] at e1
  exact e1.symm

/-- Moving the time integral outside: for `P` integrable on `vol × μ × vol`,
`∫ dm ∫ dt ∫ dt' P(t, m, t') = ∫ dt ∫ dm ∫ dt' P(t, m, t')`. -/
theorem integral_swap_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ × M × ℝ → E} (hP : Integrable P ((volume : Measure ℝ).prod (μ.prod volume))) :
    ∫ m, ∫ t, ∫ t', P (t, m, t') ∂volume ∂volume ∂μ =
      ∫ t, ∫ m, ∫ t', P (t, m, t') ∂volume ∂μ ∂volume := by
  rw [← Measure.prodAssoc_prod] at hP
  have h2 := ((integrable_map_equiv MeasurableEquiv.prodAssoc P).1 hP).integral_prod_left
  exact integral_integral_swap (f := fun m t => ∫ t', P (t, m, t')) (by
    have := h2.swap
    simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk] at this
    exact this)

end Flow

/-! ## Skew translations and the model flow -/


/-- A translation of the second factor by a measurable function of the first preserves the
product of an s-finite measure and an add-invariant one. -/
theorem measurePreserving_skewAdd {α G : Type*} [MeasurableSpace α] [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] {μ : Measure α} {ν : Measure G} [SFinite μ] [SFinite ν]
    [ν.IsAddRightInvariant] {w : α → G} (hw : Measurable w) :
    MeasurePreserving (fun p : α × G => (p.1, p.2 + w p.1)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).skew_product (g := fun a x => x + w a)
    (measurable_snd.add (hw.comp measurable_fst))
    (ae_of_all _ fun a => (measurePreserving_add_right ν (w a)).map_eq)

/-- The same with the factors swapped. -/
theorem measurePreserving_skewAdd' {α G : Type*} [MeasurableSpace α] [MeasurableSpace G]
    [AddGroup G] [MeasurableAdd₂ G] {μ : Measure α} {ν : Measure G} [SFinite μ] [SFinite ν]
    [ν.IsAddRightInvariant] {w : α → G} (hw : Measurable w) :
    MeasurePreserving (fun p : G × α => (p.1 + w p.2, p.2)) (ν.prod μ) (ν.prod μ) := by
  have := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).comp
    ((measurePreserving_skewAdd (μ := μ) (ν := ν) hw).comp
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
  exact this

/-- The model flow on `(z, λ, θ)`: move along the parabolic ray for time `t`; the normal speed
grows by `2κ(θ) t`, the direction stays. -/
noncomputable def modelFlow (a₁ a₂ b t : ℝ) (m : E3 × ℝ × ℝ) : E3 × ℝ × ℝ :=
  (parabolicRay a₁ a₂ b m.1 m.2.1 m.2.2 t,
    (m.2.1 + 2 * bendForm a₁ a₂ b (Real.cos m.2.2) (Real.sin m.2.2) * t, m.2.2))

theorem modelFlow_zero (a₁ a₂ b : ℝ) (m : E3 × ℝ × ℝ) : modelFlow a₁ a₂ b 0 m = m := by
  simp [modelFlow, parabolicRay, parabolicShift]

theorem modelFlow_add (a₁ a₂ b s t : ℝ) (m : E3 × ℝ × ℝ) :
    modelFlow a₁ a₂ b s (modelFlow a₁ a₂ b t m) = modelFlow a₁ a₂ b (t + s) m := by
  obtain ⟨z, lam, θ⟩ := m
  simp only [modelFlow, parabolicRay, parabolicShift, Prod.mk.injEq, and_true]
  refine ⟨?_, by ring⟩
  ext k; fin_cases k <;> simp <;> ring_nf

theorem continuous_parabolicShift (a₁ a₂ b t : ℝ) :
    Continuous (fun q : ℝ × ℝ => parabolicShift a₁ a₂ b q.1 q.2 t) := by
  unfold parabolicShift bendForm; fun_prop

theorem measurable_modelFlow (a₁ a₂ b : ℝ) :
    Measurable (fun p : ℝ × (E3 × ℝ × ℝ) => modelFlow a₁ a₂ b p.1 p.2) := by
  apply Continuous.measurable
  unfold modelFlow parabolicRay parabolicShift bendForm; fun_prop

/-- **Liouville for the model.** Each time-`t` map of the model flow preserves Lebesgue measure on
`(z, λ, θ)`. -/
theorem measurePreserving_modelFlow (a₁ a₂ b t : ℝ) :
    MeasurePreserving (modelFlow a₁ a₂ b t) volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ)]
  have S1 := measurePreserving_skewAdd' (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
    (ν := (volume : Measure E3)) (continuous_parabolicShift a₁ a₂ b t).measurable
  have hT := measurePreserving_skewAdd' (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (w := fun θ : ℝ => 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * t)
    (by apply Continuous.measurable; unfold bendForm; fun_prop)
  have S2 := (MeasurePreserving.id (volume : Measure E3)).prod hT
  have := S2.comp S1
  convert this using 1
  ext m <;> simp [modelFlow, parabolicRay]

/-! ## Curve families with a flow -/

/-- A curve family with a flow `Φ` on the launch data `(z, λ, θ)`: `Φ_t` moves the base point to
the curve's point at time `t`, the curve from `Φ_t m` is the same curve shifted in time (for the
points and the velocities), `Φ` is a measurable flow, and each `Φ_t` preserves the measure
`ρ dz dλ dθ` for a density field `ρ` (Liouville; a named hypothesis for a general family). The
density is needed because the scattering frame is not divergence free (review REVIEW_1699 note 1);
the model has `ρ = 1`. The flow property asks for a family given by an autonomous flow on
`(z, λ, θ)` (for scattering curves: tangential frame speed kept at `1`); affinely parametrized
geodesics do not satisfy it as stated. -/
structure FlowCurveFamily (ch : ScatChart) extends CurveFamily ch where
  /-- The flow on `(z, λ, θ)`. -/
  Φ : ℝ → E3 × ℝ × ℝ → E3 × ℝ × ℝ
  /-- `Φ_0` is the identity. -/
  Φ_zero : ∀ m, Φ 0 m = m
  /-- `Φ` is a flow. -/
  Φ_add : ∀ s t m, Φ s (Φ t m) = Φ (t + s) m
  /-- The base point moves along the curve. -/
  fst_Φ : ∀ t m, (Φ t m).1 = γ m.1 m.2.1 m.2.2 t
  /-- The curve from `Φ_t m` is the curve from `m`, shifted by `t`. -/
  γ_Φ : ∀ t s m, γ (Φ t m).1 (Φ t m).2.1 (Φ t m).2.2 s = γ m.1 m.2.1 m.2.2 (t + s)
  /-- The same for the velocities. -/
  vel_Φ : ∀ t s m, vel (Φ t m).1 (Φ t m).2.1 (Φ t m).2.2 s = vel m.1 m.2.1 m.2.2 (t + s)
  /-- `Φ` is jointly measurable. -/
  measurable_Φ : Measurable fun p : ℝ × (E3 × ℝ × ℝ) => Φ p.1 p.2
  /-- The invariant density on `(z, λ, θ)`. -/
  ρ : E3 × ℝ × ℝ → ENNReal
  /-- The density is measurable. -/
  measurable_ρ : Measurable ρ
  /-- The density is positive (so `ρ = 0`, which every map preserves, is excluded). -/
  ρ_pos : ∀ m, 0 < ρ m
  /-- The density is finite (the kernel assembly divides by it). -/
  ρ_lt_top : ∀ m, ρ m < ⊤
  /-- Liouville: every `Φ_t` preserves `ρ dz dλ dθ`. -/
  liouville : ∀ t, MeasurePreserving (Φ t) ((volume : Measure (E3 × ℝ × ℝ)).withDensity ρ)
    ((volume : Measure (E3 × ℝ × ℝ)).withDensity ρ)

/-- The invariant measure `ρ dz dλ dθ` of a flow family. -/
abbrev FlowCurveFamily.μ {ch : ScatChart} (fam : FlowCurveFamily ch) : Measure (E3 × ℝ × ℝ) :=
  (volume : Measure (E3 × ℝ × ℝ)).withDensity fam.ρ

/-- The pair substitution for a flow family, in the family's own terms. -/
theorem FlowCurveFamily.lintegral_pair {ch : ScatChart} (fam : FlowCurveFamily ch)
    {Q : E3 × ℝ × ℝ → ℝ → ℝ → ENNReal}
    (hQ : Measurable (fun p : (E3 × ℝ × ℝ) × ℝ × ℝ => Q p.1 p.2.1 p.2.2)) :
    ∫⁻ m, ∫⁻ t, ∫⁻ t', Q (fam.Φ t m) (t' - t) t ∂volume ∂volume ∂fam.μ =
      ∫⁻ n, ∫⁻ τ, ∫⁻ t, Q n τ t ∂volume ∂volume ∂fam.μ :=
  lintegral_flow_pair fam.Φ fam.liouville fam.measurable_Φ hQ

/-- Going back along the flow undoes it. -/
theorem FlowCurveFamily.Φ_neg_Φ {ch : ScatChart} (fam : FlowCurveFamily ch) (t : ℝ)
    (m : E3 × ℝ × ℝ) : fam.Φ (-t) (fam.Φ t m) = m := by
  rw [fam.Φ_add, add_neg_cancel, fam.Φ_zero]

/-- **The pair substitution for a flow family, Bochner form.** An integrand `P(t, m, t')` over
launch data `m` and two curve times is rewritten in the point `n = Φ_t m` reached at time `t`
and the time difference `τ = t' - t`:
`∫ dt ∫ dm ∫ dt' P(t, m, t') = ∫ dt ∫ dn ∫ dτ P(t, Φ_{-t} n, τ + t)`. -/
theorem FlowCurveFamily.integral_pair {ch : ScatChart} (fam : FlowCurveFamily ch)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ × (E3 × ℝ × ℝ) × ℝ → E}
    (hP : Integrable (fun p : ℝ × (E3 × ℝ × ℝ) × ℝ => P (p.1, fam.Φ (-p.1) p.2.1, p.2.2 + p.1))
      ((volume : Measure ℝ).prod (fam.μ.prod volume))) :
    ∫ t, ∫ m, ∫ t', P (t, m, t') ∂volume ∂fam.μ ∂volume =
      ∫ t, ∫ n, ∫ τ, P (t, fam.Φ (-t) n, τ + t) ∂volume ∂fam.μ ∂volume := by
  have := integral_flow_pair fam.Φ fam.liouville fam.measurable_Φ hP
  simpa only [fam.Φ_neg_Φ, sub_add_cancel] using this

/-- **The normal form along a flow family (rung 4d0, step 1b).** For a weight `W` on the launch
data and a curve integrand `b m t`, with `P(t, m, t') = W m · b m t · conj (b m t')` integrable
in the flow coordinates `(t, n, τ)`,
`∫ dm W(m) ‖∫ dt b m t‖² = ∫ dt ∫ dn ∫ dτ P(t, Φ_{-t} n, τ + t)`. -/
theorem FlowCurveFamily.integral_weight_sq_norm {ch : ScatChart} (fam : FlowCurveFamily ch)
    (W : E3 × ℝ × ℝ → ℝ) (b : E3 × ℝ × ℝ → ℝ → ℂ)
    (hP : Integrable (fun p : ℝ × (E3 × ℝ × ℝ) × ℝ =>
      (W (fam.Φ (-p.1) p.2.1) : ℂ) * b (fam.Φ (-p.1) p.2.1) p.1 *
        conj (b (fam.Φ (-p.1) p.2.1) (p.2.2 + p.1)))
      ((volume : Measure ℝ).prod (fam.μ.prod volume))) :
    ∫ m, (W m : ℂ) * ((‖∫ t, b m t‖ ^ 2 : ℝ) : ℂ) ∂fam.μ =
      ∫ t, ∫ n, ∫ τ, (W (fam.Φ (-t) n) : ℂ) * b (fam.Φ (-t) n) t *
        conj (b (fam.Φ (-t) n) (τ + t)) ∂volume ∂fam.μ ∂volume := by
  set P : ℝ × (E3 × ℝ × ℝ) × ℝ → ℂ := fun p => (W p.2.1 : ℂ) * b p.2.1 p.1 * conj (b p.2.1 p.2.2)
  have hΨ := measurePreserving_flowPairT fam.Φ fam.liouville fam.measurable_Φ
  have hP0 : Integrable P ((volume : Measure ℝ).prod (fam.μ.prod volume)) := by
    have := (hΨ.integrable_comp hP.aestronglyMeasurable).2 hP
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, fam.Φ_neg_Φ, sub_add_cancel, P]
  have e1 : ∀ m, (W m : ℂ) * ((‖∫ t, b m t‖ ^ 2 : ℝ) : ℂ) = ∫ t, ∫ t', P (t, m, t') := fun m => by
    rw [sq_norm_integral_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [P, ← integral_const_mul, mul_assoc]
  simp_rw [e1]
  rw [integral_swap_outer hP0]
  exact fam.integral_pair (P := P) hP

/-- The integrand of `BF` at launch data `m = (z, λ, θ)` and curve time `t`. -/
def FlowCurveFamily.bfIntegrand {ch : ScatChart} (fam : FlowCurveFamily ch) (F : ℝ)
    (u : E3 → Sym6) (m : E3 × ℝ × ℝ) (t : ℝ) : ℂ :=
  ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ m.1 m.2.1 m.2.2 t) *
    ((Real.exp (F / ch.x (fam.γ m.1 m.2.1 m.2.2 t) - F / ch.x m.1) : ℝ) : ℂ) *
    ⟪symPair (fam.vel m.1 m.2.1 m.2.2 t), u (fam.γ m.1 m.2.1 m.2.2 t)⟫_ℂ

theorem FlowCurveFamily.BF_eq_integral {ch : ScatChart} (fam : FlowCurveFamily ch) (F : ℝ)
    (u : E3 → Sym6) (m : E3 × ℝ × ℝ) :
    fam.BF F u m.1 m.2.1 m.2.2 = ∫ t, fam.bfIntegrand F u m t := rfl

/-- **The curve integrand seen from the point reached.** At launch data `Φ_{-t} n` and time
`τ + t` the curve is at `γ_n(τ)` with velocity `vel_n(τ)`: only the base-point weight still sees
`Φ_{-t} n`. -/
theorem FlowCurveFamily.bfIntegrand_Φ {ch : ScatChart} (fam : FlowCurveFamily ch) (F : ℝ)
    (u : E3 → Sym6) (t τ : ℝ) (n : E3 × ℝ × ℝ) :
    fam.bfIntegrand F u (fam.Φ (-t) n) (τ + t) =
      ch.region.indicator (fun _ => (1 : ℂ)) (fam.γ n.1 n.2.1 n.2.2 τ) *
        ((Real.exp (F / ch.x (fam.γ n.1 n.2.1 n.2.2 τ) - F / ch.x (fam.Φ (-t) n).1) : ℝ) : ℂ) *
        ⟪symPair (fam.vel n.1 n.2.1 n.2.2 τ), u (fam.γ n.1 n.2.1 n.2.2 τ)⟫_ℂ := by
  have hγ := fam.γ_Φ (-t) (τ + t) n
  have hv := fam.vel_Φ (-t) (τ + t) n
  rw [show -t + (τ + t) = τ by ring] at hγ hv
  simp only [FlowCurveFamily.bfIntegrand, hγ, hv]

/-- The `τ = 0` end: at time `t` from `Φ_{-t} n` the curve is at `n` itself. -/
theorem FlowCurveFamily.bfIntegrand_Φ_self {ch : ScatChart} (fam : FlowCurveFamily ch) (F : ℝ)
    (u : E3 → Sym6) (t : ℝ) (n : E3 × ℝ × ℝ) :
    fam.bfIntegrand F u (fam.Φ (-t) n) t =
      ch.region.indicator (fun _ => (1 : ℂ)) n.1 *
        ((Real.exp (F / ch.x n.1 - F / ch.x (fam.Φ (-t) n).1) : ℝ) : ℂ) *
        ⟪symPair (fam.vel n.1 n.2.1 n.2.2 0), u n.1⟫_ℂ := by
  have := fam.bfIntegrand_Φ F u t 0 n
  rw [zero_add, fam.start] at this
  exact this

/-- **The normal form as one lower integral** over `(z, λ, θ)` with Lebesgue measure: the weight
is `χ(λ)² · 1_{(0, 2π]}(θ) · dens_r(z)`. -/
theorem BFform_eq_lintegral {ch : ScatChart} (fam : CurveFamily ch) (F r : ℝ) (u : E3 → Sym6)
    (hχ : Measurable fam.χ)
    (hBF : Measurable (fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2)) :
    fam.BFform F r u = ∫⁻ m : E3 × ℝ × ℝ, ‖fam.χ m.2.1‖ₑ ^ 2 *
      (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator 1 m.2.2 * (ch.dens r m.1 : ENNReal) *
        ‖fam.BF F u m.1 m.2.1 m.2.2‖ₑ ^ 2 := by
  set S := Set.Ioc (0 : ℝ) (2 * Real.pi)
  set G : E3 × ℝ × ℝ → ENNReal := fun m => ‖fam.χ m.2.1‖ₑ ^ 2 *
      S.indicator 1 m.2.2 * (ch.dens r m.1 : ENNReal) *
        ‖fam.BF F u m.1 m.2.1 m.2.2‖ₑ ^ 2 with hG
  have hI : Measurable (fun θ : ℝ => S.indicator (1 : ℝ → ENNReal) θ) :=
    measurable_one.indicator measurableSet_Ioc
  have hm : Measurable G :=
    ((((hχ.comp (measurable_fst.comp measurable_snd)).eNorm.pow_const 2).mul
      (hI.comp (measurable_snd.comp measurable_snd))).mul
      ((ch.measurable_dens r).coe_nnreal_ennreal.comp measurable_fst)).mul
      (hBF.eNorm.pow_const 2)
  -- the right side as ∫ z ∫ λ ∫ θ
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ z : E3, ∫⁻ q : ℝ × ℝ, G (z, q) =
      ∫⁻ lam : ℝ, ∫⁻ θ : ℝ, G (z, lam, θ) := fun z => by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod (fun q => G (z, q)) (hm.comp measurable_prodMk_left).aemeasurable
  rw [lintegral_congr hin]
  have m1 : Measurable (fun p : E3 × ℝ => ∫⁻ θ : ℝ, G (p.1, p.2, θ)) :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun z lam => ∫⁻ θ : ℝ, G (z, lam, θ)) m1.aemeasurable]
  have m2 : ∀ lam : ℝ, Measurable (fun p : E3 × ℝ => G (p.1, lam, p.2)) := fun lam =>
    hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  unfold CurveFamily.BFform
  refine lintegral_congr fun lam => ?_
  rw [lintegral_lintegral_swap (μ := volume) (ν := volume)
    (f := fun z θ => G (z, lam, θ)) (m2 lam).aemeasurable]
  have mz : ∀ θ : ℝ, Measurable (fun z : E3 => ‖fam.BF F u z lam θ‖ₑ ^ 2) := fun θ =>
    (hBF.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).eNorm.pow_const 2
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_const_mul' _ _
    (ENNReal.pow_ne_top eNorm_ne_top)]
  refine lintegral_congr fun θ => ?_
  have hW := lintegral_withDensity_eq_lintegral_mul (volume : Measure E3)
    ((ch.measurable_dens r).coe_nnreal_ennreal) (mz θ)
  by_cases hθ : θ ∈ S
  · rw [Set.indicator_of_mem hθ]
    erw [hW]
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine lintegral_congr fun z => ?_
    simp only [hG, Set.indicator_of_mem hθ, Pi.one_apply, Pi.mul_apply, mul_one]
    ring
  · rw [Set.indicator_of_notMem hθ]
    simp [hG, Set.indicator_of_notMem hθ]

/-- Lebesgue measure in flow coordinates, rewritten against the invariant measure `μ = ρ · vol`:
divide by the density (positive and finite, so nothing is lost). -/
theorem FlowCurveFamily.lintegral_eq_μ_div {ch : ScatChart} (fam : FlowCurveFamily ch)
    {G : E3 × ℝ × ℝ → ENNReal} (hG : Measurable G) :
    ∫⁻ m, G m = ∫⁻ m, G m / fam.ρ m ∂fam.μ := by
  have hd : Measurable fun m => G m / fam.ρ m := hG.div fam.measurable_ρ
  rw [FlowCurveFamily.μ, lintegral_withDensity_eq_lintegral_mul _ fam.measurable_ρ hd]
  refine lintegral_congr fun m => ?_
  simp only [Pi.mul_apply]
  exact (ENNReal.mul_div_cancel (fam.ρ_pos m).ne' (fam.ρ_lt_top m).ne).symm

/-- **Step 1b′**: the normal form `BFform` is the `μ`-integral of `W · ‖B_F‖²` with the weight
`W = χ(λ)² · 1_{(0, 2π]}(θ) · dens_r(z) / ρ`. -/
theorem FlowCurveFamily.BFform_eq_μ {ch : ScatChart} (fam : FlowCurveFamily ch) (F r : ℝ)
    (u : E3 → Sym6) (hχ : Measurable fam.χ)
    (hBF : Measurable (fun m : E3 × ℝ × ℝ => fam.BF F u m.1 m.2.1 m.2.2)) :
    fam.BFform F r u = ∫⁻ m, ‖fam.χ m.2.1‖ₑ ^ 2 *
      (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator 1 m.2.2 * (ch.dens r m.1 : ENNReal) *
        ‖fam.BF F u m.1 m.2.1 m.2.2‖ₑ ^ 2 / fam.ρ m ∂fam.μ := by
  have hI : Measurable (fun θ : ℝ => (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator
      (1 : ℝ → ENNReal) θ) := measurable_one.indicator measurableSet_Ioc
  rw [BFform_eq_lintegral fam.toCurveFamily F r u hχ hBF]
  exact fam.lintegral_eq_μ_div (((((hχ.comp (measurable_fst.comp measurable_snd)).eNorm.pow_const
    2).mul (hI.comp (measurable_snd.comp measurable_snd))).mul
    ((ch.measurable_dens r).coe_nnreal_ennreal.comp measurable_fst)).mul (hBF.eNorm.pow_const 2))

/-- **The model family carries a flow**: all `FlowCurveFamily` fields hold for the parabolic rays,
with `modelFlow` (`ρ = 1`, Liouville from `measurePreserving_modelFlow`). -/
def modelFlowFamily (a₁ a₂ b : ℝ) (χ : ℝ → ℝ) : FlowCurveFamily (modelChart a₁ a₂ b) where
  toCurveFamily := modelFamily a₁ a₂ b χ
  Φ := modelFlow a₁ a₂ b
  Φ_zero := modelFlow_zero a₁ a₂ b
  Φ_add := modelFlow_add a₁ a₂ b
  fst_Φ _ _ := rfl
  γ_Φ t s m := by
    have := congrArg Prod.fst (modelFlow_add a₁ a₂ b s t m)
    simpa [modelFlow, modelFamily] using this
  vel_Φ t s m := by
    obtain ⟨z, lam, θ⟩ := m
    simp only [modelFamily, modelFlow, parabolicVel]
    congr 2; ring_nf
  measurable_Φ := measurable_modelFlow a₁ a₂ b
  ρ := 1
  measurable_ρ := measurable_one
  ρ_pos _ := by simp
  ρ_lt_top _ := by simp
  liouville t := by rw [withDensity_one]; exact measurePreserving_modelFlow a₁ a₂ b t

end MathlibExt.Analysis.Scattering.TrueKernelFlow3D
