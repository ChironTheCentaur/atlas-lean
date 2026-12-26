/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D

/-!
# The Step 0 `q`-pairing on the `A²` representation

`u2Pair (f + h₀) g u v = u2Pair (a2RepD0 f + h₀) (g + a2RepD f) u v` whenever `f` satisfies the
identity of `a2Rep`: the `A²` part of a `q`-datum can be traded for the representation data.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The identity of `a2Rep` for one `f`, as a hypothesis. -/
def A2RepId (f D0 : R3 → ℂ) (D : Fin 3 → R3 → ℂ) : Prop :=
  ∀ φ : R3 → ℂ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖φ x‖ ≤ B) → (∃ B, ∀ j x, ‖pd j φ x‖ ≤ B) →
    ∫ x, f x * φ x = (∫ x, D0 x * φ x) - ∑ j, ∫ x, D j x * pd j φ x

theorem a2RepId_of_a2Rep {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < 2 - 3 / r) {f : R3 → ℂ} (hfm : Measurable f)
    (hfr : MemLp f (ENNReal.ofReal r) volume)
    (hf0 : ∀ x, x ∉ Metric.closedBall (0 : R3) (1 / 2) → f x = 0) :
    A2RepId f (a2RepD0 f) (fun j => a2RepD j f) := by
  obtain ⟨_, _, h⟩ := a2Rep hr hr3 ht htr
  exact (h f hfm hfr hf0).1

/-- `u conj v` as a Schwartz function. -/
theorem u2Pair_a2Rep {f h0 D0 : R3 → ℂ} {g D : Fin 3 → R3 → ℂ} (hf : Integrable f)
    (hh0 : Integrable h0) (hD0 : Integrable D0) (hg : ∀ j, Integrable (g j))
    (hD : ∀ j, Integrable (D j)) (hid : A2RepId f D0 D) (u v : 𝓢(R3, ℂ)) :
    u2Pair (fun x => f x + h0 x) g u v =
      u2Pair (fun x => D0 x + h0 x) (fun j x => g j x + D j x) u v := by
  set w := schwartzMul u (schwartzConj v)
  have hw : ∀ y, u y * conj (v y) = w y := fun y => by
    rw [schwartzMul_apply, schwartzConj_apply]
  have hwf : (fun y => u y * conj (v y)) = ⇑w := funext hw
  have hpd : ∀ j x, pd j (fun y => u y * conj (v y)) x = (∂_{unitE j} w : 𝓢(R3, ℂ)) x :=
    fun j x => by rw [hwf, UnboundedMagneticCGO3D.pd_schwartz]
  have key := hid w (w.smooth 1) ⟨_, fun x => SchwartzMap.norm_le_seminorm ℝ w x⟩
    ⟨∑ i, SchwartzMap.seminorm ℝ 0 0 (∂_{unitE i} w), fun j x => by
      rw [UnboundedMagneticCGO3D.pd_schwartz]
      exact (SchwartzMap.norm_le_seminorm ℝ (∂_{unitE j} w) x).trans
        (Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 0 (∂_{unitE i} w))
          (fun i _ => apply_nonneg _ _) (Finset.mem_univ j))⟩
  unfold u2Pair
  simp only [mul_assoc, hw, UnboundedMagneticCGO3D.pd_schwartz]
  have i := fun (c : R3 → ℂ) (hc : Integrable c) => integrable_coeff_mul hc w
  have iD := fun (c : R3 → ℂ) (hc : Integrable c) (j : Fin 3) =>
    integrable_coeff_mul hc (∂_{unitE j} w)
  rw [show (fun x => (f x + h0 x) * w x) = fun x => f x * w x + h0 x * w x from
      funext fun x => by ring,
    show (fun x => (D0 x + h0 x) * w x) = fun x => D0 x * w x + h0 x * w x from
      funext fun x => by ring,
    integral_add (i f hf) (i h0 hh0), integral_add (i D0 hD0) (i h0 hh0)]
  have e2 : ∀ j, ∫ x, (g j x + D j x) * (∂_{unitE j} w : 𝓢(R3, ℂ)) x =
      (∫ x, g j x * (∂_{unitE j} w : 𝓢(R3, ℂ)) x) +
        ∫ x, D j x * (∂_{unitE j} w : 𝓢(R3, ℂ)) x := fun j => by
    rw [← integral_add (iD _ (hg j) j) (iD _ (hD j) j)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  simp only [e2, Finset.sum_add_distrib]
  have e3 : ∀ j, ∫ x, D j x * pd j (⇑w) x = ∫ x, D j x * (∂_{unitE j} w : 𝓢(R3, ℂ)) x :=
    fun j => integral_congr_ae (Eventually.of_forall fun x => by
      simp only [UnboundedMagneticCGO3D.pd_schwartz])
  simp only [e3] at key
  rw [key]
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2StepZero3D
