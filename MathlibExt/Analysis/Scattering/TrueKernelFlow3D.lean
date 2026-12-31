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
* `modelFlow`, `modelFlowFamily`: the fields hold for the model family of `ScatTensorDefs3D`
  (parabolic rays, normal speed `λ + 2κ(θ) t`), with `measurePreserving_modelFlow` proved from
  two skew translations (`measurePreserving_skewAdd`, `measurePreserving_skewAdd'`).

## Scope

Step 1 of rung 4d0 (`herglotz-d1/t3-a2/PAPER_4d0.md`). Not here: `|B_F u|²` as a double integral
and the kernel assembly (step 1b), the change of variables at a fixed point (step 2), and the
blow-up at the diagonal (step 3).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathlibExt.Analysis.Scattering.TrueKernelFlow3D

open ScatTensorDefs3D ScatteringTensorFrozenOp3D ScatteringTensorSymbol3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Flow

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
points and the velocities), `Φ` is a measurable flow, and each `Φ_t` preserves Lebesgue measure
(Liouville; a named hypothesis for a general family). -/
structure FlowCurveFamily (ch : ScatChart) extends CurveFamily ch where
  /-- The flow on `(z, λ, θ)`. -/
  Φ : ℝ → E3 × ℝ × ℝ → E3 × ℝ × ℝ
  /-- The base point moves along the curve. -/
  fst_Φ : ∀ t m, (Φ t m).1 = γ m.1 m.2.1 m.2.2 t
  /-- The curve from `Φ_t m` is the curve from `m`, shifted by `t`. -/
  γ_Φ : ∀ t s m, γ (Φ t m).1 (Φ t m).2.1 (Φ t m).2.2 s = γ m.1 m.2.1 m.2.2 (t + s)
  /-- The same for the velocities. -/
  vel_Φ : ∀ t s m, vel (Φ t m).1 (Φ t m).2.1 (Φ t m).2.2 s = vel m.1 m.2.1 m.2.2 (t + s)
  /-- `Φ` is jointly measurable. -/
  measurable_Φ : Measurable fun p : ℝ × (E3 × ℝ × ℝ) => Φ p.1 p.2
  /-- Liouville: every `Φ_t` preserves Lebesgue measure on `(z, λ, θ)`. -/
  liouville : ∀ t, MeasurePreserving (Φ t) volume volume

/-- The pair substitution for a flow family, in the family's own terms. -/
theorem FlowCurveFamily.lintegral_pair {ch : ScatChart} (fam : FlowCurveFamily ch)
    {Q : E3 × ℝ × ℝ → ℝ → ℝ → ENNReal}
    (hQ : Measurable (fun p : (E3 × ℝ × ℝ) × ℝ × ℝ => Q p.1 p.2.1 p.2.2)) :
    ∫⁻ m, ∫⁻ t, ∫⁻ t', Q (fam.Φ t m) (t' - t) t ∂volume ∂volume ∂volume =
      ∫⁻ n, ∫⁻ τ, ∫⁻ t, Q n τ t ∂volume ∂volume ∂volume :=
  lintegral_flow_pair fam.Φ fam.liouville fam.measurable_Φ hQ

/-- **The model family carries a flow**: all `FlowCurveFamily` fields hold for the parabolic rays,
with `modelFlow` (Liouville from `measurePreserving_modelFlow`). -/
def modelFlowFamily (a₁ a₂ b : ℝ) (χ : ℝ → ℝ) : FlowCurveFamily (modelChart a₁ a₂ b) where
  toCurveFamily := modelFamily a₁ a₂ b χ
  Φ := modelFlow a₁ a₂ b
  fst_Φ _ _ := rfl
  γ_Φ t s m := by
    have := congrArg Prod.fst (modelFlow_add a₁ a₂ b s t m)
    simpa [modelFlow, modelFamily] using this
  vel_Φ t s m := by
    obtain ⟨z, lam, θ⟩ := m
    simp only [modelFamily, modelFlow, parabolicVel]
    congr 2; ring_nf
  measurable_Φ := measurable_modelFlow a₁ a₂ b
  liouville := measurePreserving_modelFlow a₁ a₂ b

end MathlibExt.Analysis.Scattering.TrueKernelFlow3D
