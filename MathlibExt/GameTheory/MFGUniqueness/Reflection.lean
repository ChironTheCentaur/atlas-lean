/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.HyperplaneFace
public import MathlibExt.GameTheory.MFGUniqueness.MaxPrinciple

/-!
# The hyperplane potential on the `-R` faces, by reflection

Rung V3d (a). `hypPot i R T z` lives on `{xᵢ < R}` and attains `z` from below on the face
`{xᵢ = R}`. For the opposite face `{xᵢ = -R}` reflect the `i`-th coordinate,
`ρᵢ x = (x with xᵢ ↦ -xᵢ)`, and set `H⁻(x, t) = hypPot i R T (z ∘ ρᵢ) (ρᵢ x) t`. The Laplacian
commutes with `ρᵢ` (`divergence_grad_comp_reflL`), so `H⁻` solves the heat equation on
`{xᵢ > -R}`; nonnegativity, continuity, the derivative facts and the boundary lower bound transfer
(`hypPotNeg_heat_eq`, `hypPotNeg_nonneg`, `hypPotNeg_continuousOn`, `hypPotNeg_face_lower`).

Also proved here for the `+R` face: the first partials of `hypPot` are differentiable off the face
(`hypPot_pderiv_differentiableAt`), the second regularity fact the cylinder minimum principle
(`CylinderMaxPrinciple.lean`) asks for.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### The reflection `ρᵢ` -/

/-- The reflection `ρᵢ` of the `i`-th coordinate, as a continuous linear map. -/
noncomputable def reflL (i : Fin d) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if j = i then -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j

lemma reflL_apply (i : Fin d) (x : Fin d → ℝ) (j : Fin d) :
    reflL i x j = if j = i then -x j else x j := by
  unfold reflL
  by_cases h : j = i <;> simp [h]

@[simp] lemma reflL_apply_self (i : Fin d) (x : Fin d → ℝ) : reflL i x i = -x i := by
  simp [reflL_apply]

@[simp] lemma reflL_reflL (i : Fin d) (x : Fin d → ℝ) : reflL i (reflL i x) = x := by
  funext j
  by_cases h : j = i <;> simp [reflL_apply, h]

/-- The sign of the `k`-th coordinate under `ρᵢ`. -/
noncomputable def reflSign (i k : Fin d) : ℝ := if k = i then -1 else 1

lemma reflSign_mul_self (i k : Fin d) : reflSign i k * reflSign i k = 1 := by
  unfold reflSign; split_ifs <;> norm_num

lemma reflL_single (i k : Fin d) :
    reflL i (Pi.single k 1) = reflSign i k • (Pi.single k 1 : Fin d → ℝ) := by
  funext j
  by_cases hj : j = k
  · subst hj
    by_cases h : j = i <;> simp [reflL_apply, reflSign, h]
  · have hj' : k ≠ j := Ne.symm hj
    by_cases h : j = i
    · subst h; simp [reflSign, hj, hj']
    · simp [reflL_apply, reflSign, h, hj]

lemma continuous_reflL (i : Fin d) : Continuous (reflL i) := (reflL i).continuous

/-- Chain rule for a partial derivative under the reflection. -/
theorem pderiv_comp_reflL {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i k : Fin d)
    (hf : DifferentiableAt ℝ f (reflL i x)) :
    pderiv k (fun y => f (reflL i y)) x = reflSign i k * pderiv k f (reflL i x) := by
  unfold pderiv
  have : (fun y => f (reflL i y)) = f ∘ reflL i := rfl
  rw [this, fderiv_comp x hf (reflL i).differentiableAt, ContinuousLinearMap.fderiv]
  simp [reflL_single]

/-- The Laplacian commutes with the reflection. -/
theorem divergence_grad_comp_reflL {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hf : ∀ᶠ y in 𝓝 (reflL i x), DifferentiableAt ℝ f y)
    (hf2 : ∀ k, DifferentiableAt ℝ (pderiv k f) (reflL i x)) :
    divergence (grad fun y => f (reflL i y)) x = divergence (grad f) (reflL i x) := by
  unfold divergence grad
  refine Finset.sum_congr rfl fun k _ => ?_
  have hev : (fun y => pderiv k (fun y => f (reflL i y)) y) =ᶠ[𝓝 x]
      fun y => reflSign i k * pderiv k f (reflL i y) := by
    have ht : Tendsto (reflL i) (𝓝 x) (𝓝 (reflL i x)) := (continuous_reflL i).tendsto x
    filter_upwards [ht.eventually hf] with y hy
    exact pderiv_comp_reflL i k hy
  have h2 : DifferentiableAt ℝ (fun y => pderiv k f (reflL i y)) x :=
    (hf2 k).comp x (reflL i).differentiableAt
  have hpe : pderiv k (fun y => pderiv k (fun y => f (reflL i y)) y) x =
      pderiv k (fun y => reflSign i k * pderiv k f (reflL i y)) x :=
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) hev.fderiv_eq
  rw [hpe, pderiv_const_mul' k _ h2, pderiv_comp_reflL i k (hf2 k), ← mul_assoc,
    reflSign_mul_self, one_mul]

/-! ### The `+R` face: differentiable first partials -/

variable {n : ℕ} {i : Fin (n + 1)} {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}

/-- Off the face, `∂ₖ H_i^R` is differentiable in `x`. -/
theorem hypPot_pderiv_differentiableAt (hz : FaceIntegrable i R T z) {x : Fin (n + 1) → ℝ}
    (hx : x i < R) (t : ℝ) (k : Fin (n + 1)) :
    DifferentiableAt ℝ (pderiv k fun x => hypPot i R T z x t) x := by
  classical
  have h := faceData_hyp hz
  set σ1 : Fin (n + 1) → Fin 3 := Function.update (fun _ => (0 : Fin 3)) k 1
  have h0 : ∀ j : Fin (n + 1), ((fun _ => (0 : Fin 3)) : Fin (n + 1) → Fin 3) j ≠ 2 :=
    fun _ => by simp
  have h1 : ∀ j, σ1 j ≠ 2 := by
    intro j
    by_cases hj : j = k
    · subst hj; simp [σ1]
    · simp [σ1, hj]
  have hopen : IsOpen {y : Fin (n + 1) → ℝ | y i < R} :=
    isOpen_lt (continuous_apply i) continuous_const
  have hev : (pderiv k fun x => hypPot i R T z x t) =ᶠ[𝓝 x]
      fun y => pot i σ1 (faceMeasure T) (faceY i R) Prod.snd
        (fun p => z (faceY i R p) p.2) y t := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    unfold hypPot
    exact h.pot_pderiv h0 hy t k
  exact (h.pot_differentiableAt h1 hx t).congr_of_eventuallyEq hev

/-! ### The `-R` face -/

/-- The reflected hyperplane potential, for the face `{xᵢ = -R}`. -/
noncomputable def hypPotNeg (i : Fin (n + 1)) (R T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ)
    (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  hypPot i R T (fun y s => z (reflL i y) s) (reflL i x) t

/-- The integrability hypothesis for the `-R` face. -/
def FaceIntegrableNeg (i : Fin (n + 1)) (R T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ) : Prop :=
  FaceIntegrable i R T (fun y s => z (reflL i y) s)

lemma reflL_faceY (i : Fin (n + 1)) (R : ℝ) (p : (Fin n → ℝ) × ℝ) :
    reflL i (faceY i R p) = faceY i (-R) p := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨m, rfl⟩
  · subst h; simp [faceY]
  · rw [reflL_apply]
    simp [Fin.succAbove_ne i m, faceY, Fin.insertNth_apply_succAbove]

lemma reflL_lt (i : Fin (n + 1)) (R : ℝ) {x : Fin (n + 1) → ℝ} (hx : -R < x i) :
    reflL i x i < R := by
  rw [reflL_apply_self]; linarith

/-- `H⁻` solves the heat equation on `{xᵢ > -R}`, at every time. -/
theorem hypPotNeg_heat_eq (hz : FaceIntegrableNeg i R T z) {x : Fin (n + 1) → ℝ}
    (hx : -R < x i) (t : ℝ) :
    deriv (fun t => hypPotNeg i R T z x t) t =
      divergence (grad fun x => hypPotNeg i R T z x t) x := by
  have hx' := reflL_lt i R hx
  have hopen : IsOpen {y : Fin (n + 1) → ℝ | y i < R} :=
    isOpen_lt (continuous_apply i) continuous_const
  unfold hypPotNeg
  rw [hypPot_heat_eq hz hx' t, divergence_grad_comp_reflL (f := fun y => hypPot i R T _ y t) i
    (by filter_upwards [hopen.mem_nhds hx'] with y hy using hypPot_differentiableAt hz hy t)
    (fun k => hypPot_pderiv_differentiableAt hz hx' t k)]

/-- `H⁻ ≥ 0` on `{xᵢ ≥ -R}` when `z ≥ 0` on the face `{yᵢ = -R}`. -/
theorem hypPotNeg_nonneg (hz : FaceIntegrableNeg i R T z) (hz0 : ∀ y s, y i = -R → 0 ≤ z y s)
    {x : Fin (n + 1) → ℝ} (hx : -R ≤ x i) (t : ℝ) : 0 ≤ hypPotNeg i R T z x t :=
  hypPot_nonneg hz (fun y s hy => hz0 _ _ (by rw [reflL_apply_self, hy]))
    (by rw [reflL_apply_self]; linarith) t

/-- `H⁻` is jointly continuous on `{xᵢ > -R}`. -/
theorem hypPotNeg_continuousOn (hz : FaceIntegrableNeg i R T z) :
    ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => hypPotNeg i R T z q.1 q.2)
      {q | -R < q.1 i} := by
  have hc := hypPot_continuousOn hz
  have hφ : Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => (reflL i q.1, q.2) := by
    fun_prop
  exact hc.comp hφ.continuousOn fun q hq => reflL_lt i R hq

theorem hypPotNeg_differentiableAt (hz : FaceIntegrableNeg i R T z) {x : Fin (n + 1) → ℝ}
    (hx : -R < x i) (t : ℝ) : DifferentiableAt ℝ (fun x => hypPotNeg i R T z x t) x :=
  (hypPot_differentiableAt hz (reflL_lt i R hx) t).comp x (reflL i).differentiableAt

theorem hypPotNeg_pderiv_differentiableAt (hz : FaceIntegrableNeg i R T z)
    {x : Fin (n + 1) → ℝ} (hx : -R < x i) (t : ℝ) (k : Fin (n + 1)) :
    DifferentiableAt ℝ (pderiv k fun x => hypPotNeg i R T z x t) x := by
  have hopen : IsOpen {y : Fin (n + 1) → ℝ | -R < y i} :=
    isOpen_lt continuous_const (continuous_apply i)
  have hev : (pderiv k fun x => hypPotNeg i R T z x t) =ᶠ[𝓝 x]
      fun y => reflSign i k *
        pderiv k (fun y => hypPot i R T (fun y s => z (reflL i y) s) y t) (reflL i y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact pderiv_comp_reflL (f := fun y => hypPot i R T _ y t) i k
      (hypPot_differentiableAt hz (reflL_lt i R hy) t)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact ((hypPot_pderiv_differentiableAt hz (reflL_lt i R hx) t k).comp x
    (reflL i).differentiableAt).const_mul _

theorem hypPotNeg_differentiableAt_time (hz : FaceIntegrableNeg i R T z)
    {x : Fin (n + 1) → ℝ} (hx : -R < x i) (t : ℝ) :
    DifferentiableAt ℝ (fun t => hypPotNeg i R T z x t) t :=
  hypPot_differentiableAt_time hz (reflL_lt i R hx) t

/-- **Boundary attainment from below on the `-R` face.** -/
theorem hypPotNeg_face_lower (hz : FaceIntegrableNeg i R T z)
    (hz0 : ∀ y s, y i = -R → 0 ≤ z y s) {p0 : (Fin n → ℝ) × ℝ} (ht0 : 0 < p0.2)
    (hcont : ContinuousWithinAt (fun p => z (faceY i (-R) p) p.2) (univ ×ˢ Icc 0 T) p0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (faceY i (-R) p0, p0.2), -R < q.1 i → q.2 ≤ T →
      z (faceY i (-R) p0) p0.2 - ε ≤ hypPotNeg i R T z q.1 q.2 := by
  have hcont' : ContinuousWithinAt (fun p => (fun y s => z (reflL i y) s) (faceY i R p) p.2)
      (univ ×ˢ Icc 0 T) p0 := by
    simpa only [reflL_faceY] using hcont
  have h := hypPot_face_lower (z := fun y s => z (reflL i y) s) hz
    (fun y s hy => hz0 _ _ (by rw [reflL_apply_self, hy])) ht0 hcont' hε
  have hφ : Continuous fun q : (Fin (n + 1) → ℝ) × ℝ => (reflL i q.1, q.2) := by fun_prop
  have ht : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => (reflL i q.1, q.2))
      (𝓝 (faceY i (-R) p0, p0.2)) (𝓝 (faceY i R p0, p0.2)) := by
    have := hφ.tendsto (faceY i (-R) p0, p0.2)
    have he : reflL i (faceY i (-R) p0) = faceY i R p0 := by
      rw [← reflL_faceY, reflL_reflL]
    simpa only [he] using this
  filter_upwards [ht.eventually h] with q hq hqi hqT
  have := hq (reflL_lt i R hqi) hqT
  simpa only [reflL_faceY, hypPotNeg] using this

end MathlibExt.GameTheory.MFGUniqueness
