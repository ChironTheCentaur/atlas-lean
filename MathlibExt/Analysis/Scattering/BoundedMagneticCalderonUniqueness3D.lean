/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: the theorem (rung M6)

First Lean formalization of Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014))
Theorem 1.1 in dimension 3, in exterior form (the statement frozen in
`BoundedMagneticCalderonStatement3D`): complex `L^∞` magnetic and electric potentials supported
in a closed ball; if every `H¹` solution for `(A₁, q₁)` on a larger ball agrees near the outer
sphere with a solution for `(A₂, q₂)` (one-way inclusion), then `curl A₁ = curl A₂` as
distributions and `q₁ = q₂` a.e. Standard axioms only. The reduction from Cauchy data on an
arbitrary bounded open set to this exterior form is standard and not formalized.

Rungs M4b-M5c assume representatives that are strongly measurable, bounded at every point and
zero at every point off `closedBall 0 R`. Here every `IsBddMagPot` function is replaced by such a
representative (`exists_rep`), and the solution notion, the data relation and the curl condition
are shown to be unchanged under a.e. modification of the potentials.

## Main results

* `exists_rep`: an everywhere-bounded, strongly measurable representative, zero off the ball.
* `isMagSol_congr`, `exteriorMagDataSubset_congr`, `curlEqDistr_congr`: a.e. invariance.
* `krupchykUhlmannUniqueness3D : KrupchykUhlmannUniqueness3D` (headline).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D

open MeasureTheory Metric Filter Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

section Rep

/-- An `IsBddMagPot` function has a strongly measurable representative, bounded at every point
and zero at every point off `closedBall 0 R`. -/
theorem exists_rep {R : ℝ} {f : R3 → ℂ} (hf : IsBddMagPot R f) :
    ∃ (g : R3 → ℂ) (C : ℝ), 0 ≤ C ∧ StronglyMeasurable g ∧ (∀ x, ‖g x‖ ≤ C) ∧
      (∀ x, x ∉ closedBall (0 : R3) R → g x = 0) ∧ g =ᵐ[volume] f := by
  set h := hf.1.aestronglyMeasurable.mk f with hh
  have hm : StronglyMeasurable h := hf.1.aestronglyMeasurable.stronglyMeasurable_mk
  have he : f =ᵐ[volume] h := hf.1.aestronglyMeasurable.ae_eq_mk
  set C := (eLpNorm f ⊤ volume).toReal with hC
  have hfin : eLpNorm f ⊤ volume ≠ ⊤ := hf.1.eLpNorm_ne_top
  have hbd : ∀ᵐ x, ‖f x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := f)] with x hx
    rw [← eLpNorm_exponent_top hf.1.aestronglyMeasurable] at hx
    have := ENNReal.toReal_mono hfin hx
    rwa [toReal_eNorm] at this
  set S := closedBall (0 : R3) R ∩ {x | ‖h x‖ ≤ C} with hS
  have hSm : MeasurableSet S :=
    measurableSet_closedBall.inter (measurableSet_le hm.measurable.norm measurable_const)
  refine ⟨S.indicator h, C, ENNReal.toReal_nonneg, hm.indicator hSm, fun x ↦ ?_, fun x hx ↦ ?_,
    ?_⟩
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hx.2
    · rw [indicator_of_notMem hx, norm_zero]; exact ENNReal.toReal_nonneg
  · exact indicator_of_notMem (fun (h' : x ∈ S) ↦ hx h'.1) _
  · filter_upwards [he, hbd, hf.2] with x h1 h2 h3
    by_cases hx : x ∈ closedBall (0 : R3) R
    · have hxS : x ∈ S := ⟨hx, by simpa [← h1] using h2⟩
      rw [indicator_of_mem hxS, h1]
    · rw [indicator_of_notMem (fun (h' : x ∈ S) ↦ hx h'.1), h3 hx]

end Rep

section Congr

variable {R R' : ℝ}

/-- Solutions do not see a.e. modifications of the potentials. -/
theorem isMagSol_congr {A A' : Fin 3 → R3 → ℂ} {q q' u : R3 → ℂ}
    (hA : ∀ j, A j =ᵐ[volume] A' j) (hq : q =ᵐ[volume] q') (h : IsMagSol R' A q u) :
    IsMagSol R' A' q' u := by
  obtain ⟨G, hG, heq⟩ := h
  refine ⟨G, hG, fun φ hφ ↦ Eq.trans ?_ (heq φ hφ)⟩
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
    filter_upwards [hA j] with x hx
    rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [hq] with x hx
    rw [hx]

/-- The data relation does not see a.e. modifications of the potentials. -/
theorem exteriorMagDataSubset_congr {A₁ A₁' A₂ A₂' : Fin 3 → R3 → ℂ} {q₁ q₁' q₂ q₂' : R3 → ℂ}
    (hA₁ : ∀ j, A₁ j =ᵐ[volume] A₁' j) (hq₁ : q₁ =ᵐ[volume] q₁')
    (hA₂ : ∀ j, A₂ j =ᵐ[volume] A₂' j) (hq₂ : q₂ =ᵐ[volume] q₂')
    (h : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) : ExteriorMagDataSubset R R' A₁' q₁' A₂' q₂' := by
  intro u₁ hu₁
  obtain ⟨u₂, hu₂, hag⟩ := h u₁ (isMagSol_congr (fun j ↦ (hA₁ j).symm) hq₁.symm hu₁)
  exact ⟨u₂, isMagSol_congr hA₂ hq₂ hu₂, hag⟩

/-- The curl condition does not see a.e. modifications of the potentials. -/
theorem curlEqDistr_congr {A₁ A₁' A₂ A₂' : Fin 3 → R3 → ℂ}
    (hA₁ : ∀ j, A₁ j =ᵐ[volume] A₁' j) (hA₂ : ∀ j, A₂ j =ᵐ[volume] A₂' j)
    (h : CurlEqDistr A₁ A₂) : CurlEqDistr A₁' A₂' := by
  intro φ hφ j k
  have e : ∀ i (ψ : R3 → ℂ), ∫ x, (A₁' i x - A₂' i x) * ψ x = ∫ x, (A₁ i x - A₂ i x) * ψ x :=
    fun i ψ ↦ integral_congr_ae (by filter_upwards [hA₁ i, hA₂ i] with x h1 h2; rw [h1, h2])
  rw [e, e]
  exact h φ hφ j k

end Congr

section Headline

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D (curl_and_q_of_data)

theorem isBddMagPot_of_rep {R C : ℝ} {g : R3 → ℂ} (hm : StronglyMeasurable g)
    (hb : ∀ x, ‖g x‖ ≤ C) (h0 : ∀ x, x ∉ closedBall (0 : R3) R → g x = 0) :
    IsBddMagPot R g :=
  ⟨memLp_top_of_bound hm.aestronglyMeasurable C (Eventually.of_forall hb), ae_of_all _ h0⟩

/-- **Krupchyk–Uhlmann (2014), Theorem 1.1, `n = 3`, exterior form.** First formalization:
complex `L^∞` magnetic and electric potentials supported in `closedBall 0 R`; if every `H¹` solution
for `(A₁, q₁)` on `ball 0 R'` agrees on the shell `R < |x| < R'` with a solution for `(A₂, q₂)`
(one-way inclusion), then `curl A₁ = curl A₂` as distributions and `q₁ = q₂` a.e. The reduction
from Cauchy data on an arbitrary bounded open set to this exterior form is standard and not
formalized. -/
theorem krupchykUhlmannUniqueness3D : KrupchykUhlmannUniqueness3D := by
  intro R R' hR hRR' A₁ A₂ q₁ q₂ hA₁ hA₂ hq₁ hq₂ hdata
  choose g₁ C₁ hC₁ hm₁ hb₁ h0₁ he₁ using fun j ↦ exists_rep (hA₁ j)
  choose g₂ C₂ hC₂ hm₂ hb₂ h0₂ he₂ using fun j ↦ exists_rep (hA₂ j)
  obtain ⟨p₁, D₁, hD₁, hpm₁, hpb₁, hp0₁, hpe₁⟩ := exists_rep hq₁
  obtain ⟨p₂, D₂, hD₂, hpm₂, hpb₂, hp0₂, hpe₂⟩ := exists_rep hq₂
  set a := ∑ j, C₁ j + ∑ j, C₂ j with ha
  have hs₁ : ∀ j, C₁ j ≤ ∑ j, C₁ j := fun j ↦
    Finset.single_le_sum (fun i _ ↦ hC₁ i) (Finset.mem_univ j)
  have hs₂ : ∀ j, C₂ j ≤ ∑ j, C₂ j := fun j ↦
    Finset.single_le_sum (fun i _ ↦ hC₂ i) (Finset.mem_univ j)
  have hS₁ : 0 ≤ ∑ j, C₁ j := Finset.sum_nonneg fun i _ ↦ hC₁ i
  have hS₂ : 0 ≤ ∑ j, C₂ j := Finset.sum_nonneg fun i _ ↦ hC₂ i
  have ha0 : 0 ≤ a := by linarith
  have hb₁' : ∀ j x, ‖g₁ j x‖ ≤ a := fun j x ↦ by linarith [hb₁ j x, hs₁ j]
  have hb₂' : ∀ j x, ‖g₂ j x‖ ≤ a := fun j x ↦ by linarith [hb₂ j x, hs₂ j]
  have hpb₁' : ∀ x, ‖p₁ x‖ ≤ D₁ + D₂ := fun x ↦ by linarith [hpb₁ x]
  have hpb₂' : ∀ x, ‖p₂ x‖ ≤ D₁ + D₂ := fun x ↦ by linarith [hpb₂ x]
  have hdata' : ExteriorMagDataSubset R R' g₁ p₁ g₂ p₂ :=
    exteriorMagDataSubset_congr (fun j ↦ (he₁ j).symm) hpe₁.symm (fun j ↦ (he₂ j).symm)
      hpe₂.symm hdata
  obtain ⟨hc, hq⟩ := curl_and_q_of_data hR hRR' ha0 (by linarith)
    (fun j ↦ isBddMagPot_of_rep (hm₁ j) (hb₁ j) (h0₁ j))
    (fun j ↦ isBddMagPot_of_rep (hm₂ j) (hb₂ j) (h0₂ j))
    (isBddMagPot_of_rep hpm₁ hpb₁ hp0₁) (isBddMagPot_of_rep hpm₂ hpb₂ hp0₂)
    hm₁ hm₂ hb₁' hb₂' h0₁ h0₂ hpb₁' hpb₂' hdata'
  exact ⟨curlEqDistr_congr he₁ he₂ hc, (hpe₁.symm.trans hq).trans hpe₂⟩

end Headline

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonUniqueness3D
