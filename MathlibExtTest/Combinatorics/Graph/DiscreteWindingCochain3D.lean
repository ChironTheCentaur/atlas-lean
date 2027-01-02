/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Combinatorics.Graph.DiscreteWindingCochain3D
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Tests for `DiscreteWindingCochain3D`: non-vacuity, boundary witnesses, and axiom guard

Exercises the main exports of `MathlibExt.Combinatorics.Graph.DiscreteWindingCochain3D` on
concrete finite networks:
- Triangle cycle holonomy (`d₁ ∘ d₀ = 0`) and non-exact unit-curl 1-cochain obstruction.
- Parallel-arc cut-dominance exact recovery (`3` arcs, `1` corrupted) and exact boundary
  adversarial counterexample (`2` arcs, `1` corrupted, `wCut B S = wCut Bᶜ S`).
- Non-planar complete graph `K₇` spectral-expander recovery (`Δ_B = 1 < 6 * (1 - 1/6) / 4 = 5/4`)
  via `isSpectralExpander_top`.
- Fractional-potential `ℝ → ℤ` zero-rounding-gap LP integrality and `D_∞ = ℤ ⋊ ℤ₂` two-stage
  sheet-flip synchronization.
- Consolidated `all_exports_axiom_guard` verified strictly against
  `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Combinatorics.Graph.DiscreteWindingCochain3D

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.DiscreteWindingCochain3D
open MathlibExt.Combinatorics.SpectralExpander

/-! ### 1. Triangle Cycle Holonomy & Non-Exactness Obstruction -/

private def triTail (e : Fin 3) : Fin 3 := e

private def triHead : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

private lemma tri_unit_circulation :
    (incidenceMatrix triTail triHead).mulVec (fun _ : Fin 3 => (1 : ℝ)) = 0 := by
  funext v
  fin_cases v <;>
    norm_num [Matrix.mulVec, dotProduct, incidenceMatrix, Fin.sum_univ_three, triTail, triHead]

/-- Non-vacuity of `holonomy_d0_eq_zero`: the unit triangle circulation annihilates `d0 w`. -/
example (w : Fin 3 → ℝ) : holonomy (fun _ : Fin 3 => (1 : ℝ)) (d0 triTail triHead w) = 0 :=
  holonomy_d0_eq_zero triTail triHead (fun _ => (1 : ℝ)) w tri_unit_circulation

private def unitCurl : Fin 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Non-vacuity of `exists_int_potential_iff_closedWalk_holonomy_zero`: a unit-curl 1-cochain
on the triangle admits no integer potential. -/
example : ¬ ∃ w : Fin 3 → ℤ, ∀ e : Fin 3, d0Int triTail triHead w e = unitCurl e := by
  rw [exists_int_potential_iff_closedWalk_holonomy_zero]
  intro h
  let loop : SignedWalk triTail triHead (0 : Fin 3) 0 :=
    .fwd 0 (.fwd 1 (.fwd 2 (.nil 0)))
  have h0 := h 0 loop
  simp [loop, SignedWalk.evalInt, unitCurl] at h0

/-- Non-vacuity of `exists_int_minimizer_le_real` on a fractional triangle potential. -/
example : ∃ z : Fin 3 → ℤ,
    syncObj triTail triHead (fun _ => (1 : ℝ)) (fun e => (unitCurl e : ℝ)) (fun v => (z v : ℝ)) ≤
      syncObj triTail triHead (fun _ => (1 : ℝ)) (fun e => (unitCurl e : ℝ))
        ![(1 / 3 : ℝ), 5 / 4, -2 / 5] :=
  exists_int_minimizer_le_real triTail triHead (fun _ => (1 : ℝ)) unitCurl
    ![(1 / 3 : ℝ), 5 / 4, -2 / 5]

/-! ### 2. Cut Dominance, Sharp Boundary Counterexample, Hoffman Certificate & `D_∞` Sync -/

private lemma fin2_proper_eq (S : Finset (Fin 2)) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    S = {0} ∨ S = {1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exfalso
    apply hSnu
    ext x
    fin_cases x <;> simp [h0, h1]
  · left
    ext x
    fin_cases x <;> simp [h0, h1]
  · right
    ext x
    fin_cases x <;> simp [h0, h1]
  · exfalso
    obtain ⟨x, hx⟩ := hSne
    fin_cases x <;> simp_all

private def par3Tail (_ : Fin 3) : Fin 2 := 0
private def par3Head (_ : Fin 3) : Fin 2 := 1

private lemma par3_wCut_eq_card (F : Finset (Fin 3)) (S : Finset (Fin 2))
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    wCut par3Tail par3Head (fun _ => (1 : ℝ)) F S = (F.card : ℝ) := by
  rcases fin2_proper_eq S hSne hSnu with rfl | rfl
  · have hcond : ((0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ∧ (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) ∨
        ((0 : Fin 2) ∉ ({0} : Finset (Fin 2)) ∧ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))) := by decide
    simp only [wCut, par3Tail, par3Head, if_pos hcond, Finset.sum_const, nsmul_eq_mul, mul_one]
  · have hcond : ((0 : Fin 2) ∈ ({1} : Finset (Fin 2)) ∧ (1 : Fin 2) ∉ ({1} : Finset (Fin 2))) ∨
        ((0 : Fin 2) ∉ ({1} : Finset (Fin 2)) ∧ (1 : Fin 2) ∈ ({1} : Finset (Fin 2))) := by decide
    simp only [wCut, par3Tail, par3Head, if_pos hcond, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma par3_cutDominant (e0 : Fin 3) :
    IsCutDominant par3Tail par3Head (fun _ => (1 : ℝ)) {e0} := by
  intro S hSne hSnu
  rw [par3_wCut_eq_card {e0} S hSne hSnu, par3_wCut_eq_card ({e0}ᶜ) S hSne hSnu]
  have hcompl : ({e0} : Finset (Fin 3))ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [Finset.card_singleton, hcompl]
  norm_num

/-- Non-vacuity of `exists_strict_dual_circulation_of_cutMargin` on 3 parallel arcs with 1
corrupted arc (`wCut B = 1 < 2 = wCut Bᶜ`, cut margin `γ = 1 / 2`). -/
example :
    ∃ f : Fin 3 → ℝ,
      (incidenceMatrix par3Tail par3Head).mulVec f = 0 ∧
      (∀ e ∈ ({0} : Finset (Fin 3)), f e = -(1 : ℝ) * 1) ∧
      (∀ e ∉ ({0} : Finset (Fin 3)), |f e| ≤ (1 - (1 / 2 : ℝ)) * 1) := by
  have hmargin : HasCutMargin par3Tail par3Head (fun _ => (1 : ℝ)) {0} (1 / 2) := by
    intro S
    by_cases hSne : S.Nonempty
    · by_cases hSnu : S = Finset.univ
      · subst hSnu
        simp [wCut]
      · rw [par3_wCut_eq_card {0} S hSne hSnu, par3_wCut_eq_card ({0}ᶜ) S hSne hSnu]
        have hcompl : ({0} : Finset (Fin 3))ᶜ.card = 2 := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        rw [Finset.card_singleton, hcompl]
        norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp [wCut]
  exact exists_strict_dual_circulation_of_cutMargin par3Tail par3Head (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) {0} (by norm_num) hmargin (fun _ => 1) (fun _ _ => by norm_num)

/-- Exact sharp-boundary counterexample (`2` parallel arcs, `1` corrupted: `wCut B = wCut Bᶜ = 1`)
instantiating `adversarial_counterexample_of_not_cutDominant`. -/
example :
    ∃ (η : Fin 2 → ℤ) (w : Fin 2 → ℝ),
      (∀ e ∉ ({0} : Finset (Fin 2)), η e = 0) ∧
      syncObj (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) (fun _ => (1 : ℝ))
          (fun e => (η e : ℝ)) w ≤
        syncObj (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) (fun _ => (1 : ℝ))
          (fun e => (η e : ℝ)) 0 ∧
      ∃ u v : Fin 2, w u ≠ w v := by
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by
    ext e
    fin_cases e <;> decide
  have hviol : wCut (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) (fun _ => (1 : ℝ))
      ({0} : Finset (Fin 2))ᶜ {0} ≤
    wCut (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) (fun _ => (1 : ℝ))
      {0} {0} := by
    rw [hcompl]
    simp only [wCut, Finset.sum_singleton]
    exact le_rfl
  exact adversarial_counterexample_of_not_cutDominant
    (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => (1 : Fin 2)) (fun _ => (1 : ℝ)) {0}
    (Finset.singleton_nonempty 0) (by decide) hviol

/-- Non-vacuity of `dihedral_winding_two_stage_exact_recovery` on 3 parallel arcs with
disjoint orientation (`{0}`) and winding (`{1}`) corruptions. -/
example (wStar : Fin 2 → ℤ) (σStar : Fin 2 → ℤˣ) (τ : Fin 3 → ℤˣ) (ω η_w : Fin 3 → ℤ)
    (hτ : ∀ e ∉ ({0} : Finset (Fin 3)), τ e = σStar (par3Tail e) * σStar (par3Head e))
    (hω : ∀ e, ω e = (σStar (par3Tail e) : ℤ) * d0Int par3Tail par3Head wStar e + η_w e)
    (hη_w : ∀ e ∉ ({1} : Finset (Fin 3)), η_w e = 0)
    (σHat : Fin 2 → ℤˣ)
    (hmin_ori : ∀ σ : Fin 2 → ℤˣ, oriObj par3Tail par3Head (fun _ => (1 : ℝ)) τ σHat ≤
      oriObj par3Tail par3Head (fun _ => (1 : ℝ)) τ σ)
    (wHat : Fin 2 → ℝ)
    (hmin_w : ∀ w : Fin 2 → ℝ,
      syncObj par3Tail par3Head (fun _ => (1 : ℝ))
        (fun e => (gaugeTwist par3Tail σHat ω e : ℝ)) wHat ≤
      syncObj par3Tail par3Head (fun _ => (1 : ℝ))
        (fun e => (gaugeTwist par3Tail σHat ω e : ℝ)) w) :
    ∃ (s : ℤˣ) (k : ℝ),
      (∀ v : Fin 2, σHat v = s * σStar v) ∧
      (∀ v : Fin 2, wHat v = k + ((s : ℤ) : ℝ) * (wStar v : ℝ)) :=
  dihedral_winding_two_stage_exact_recovery par3Tail par3Head
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => zero_le_one)
    {0} {1} (par3_cutDominant 0) (par3_cutDominant 1)
    wStar σStar τ ω η_w hτ hω hη_w σHat hmin_ori wHat hmin_w

/-! ### 3. Non-Planar `K₇` Spectral-Expander Exact Recovery -/

private abbrev K7Edge := {p : Fin 7 × Fin 7 // p.1 < p.2}
private def k7Tail (e : K7Edge) : Fin 7 := e.1.1
private def k7Head (e : K7Edge) : Fin 7 := e.1.2

private lemma k7_orientation : IsGraphOrientation (⊤ : SimpleGraph (Fin 7)) k7Tail k7Head := by
  refine ⟨fun e => e.2.ne, fun u v huv => ?_⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · refine ⟨⟨(u, v), hlt⟩, Or.inl ⟨rfl, rfl⟩, fun e he => ?_⟩
    obtain ⟨⟨a, b⟩, hab⟩ := e
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [k7Tail, k7Head] at h1 h2
      subst h1 h2
      rfl
    · simp only [k7Tail, k7Head] at h1 h2
      subst h1 h2
      exact absurd hab (lt_asymm hlt)
  · refine ⟨⟨(v, u), hgt⟩, Or.inr ⟨rfl, rfl⟩, fun e he => ?_⟩
    obtain ⟨⟨a, b⟩, hab⟩ := e
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [k7Tail, k7Head] at h1 h2
      subst h1 h2
      exact absurd hab (lt_asymm hgt)
    · simp only [k7Tail, k7Head] at h1 h2
      subst h1 h2
      rfl

/-- Non-vacuity of `isCutDominant_of_spectralExpander` on the non-planar complete graph `K₇`
(`d = 6`, `λ = 1 / 6`, `Δ_B = 1 < 6 * (1 - 1/6) / 4 = 5 / 4`). -/
example :
    IsCutDominant k7Tail k7Head (fun _ => (1 : ℝ))
      ({⟨((0 : Fin 7), 1), by decide⟩} : Finset K7Edge) := by
  have hExp := isSpectralExpander_top (V := Fin 7) (by decide)
  have hdeg : ∀ v : Fin 7,
      (({⟨((0 : Fin 7), 1), by decide⟩} : Finset K7Edge).filter
        fun e => k7Tail e = v ∨ k7Head e = v).card ≤ 1 := fun _ =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_singleton _)
  have hΔ : ((1 : ℕ) : ℝ) <
      ((Fintype.card (Fin 7) - 1 : ℕ) : ℝ) *
        (1 - 1 / ((Fintype.card (Fin 7) : ℝ) - 1)) / 4 := by
    simp only [Fintype.card_fin]
    norm_num
  exact isCutDominant_of_spectralExpander k7_orientation hExp _ 1 hdeg hΔ

/-! ### 4. Consolidated Axiom Guard -/

private theorem touch {P : Prop} (_ : P) : True := trivial

/-- Combined axiom guard covering all main exports of `DiscreteWindingCochain3D` in one pass. -/
theorem all_exports_axiom_guard :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @holonomy_d0_eq_zero,
   touch @SignedWalk.evalInt_eq_holonomy_signedCount,
   touch @SignedWalk.incidenceMatrix_mulVec_signedCount,
   touch @SignedWalk.incidenceMatrix_mulVec_signedCount_closed,
   touch @exists_group_potential_iff_closedWalk_holonomy_one,
   touch @exists_int_potential_iff_closedWalk_holonomy_zero,
   touch @exists_int_potential_iff_circulation_holonomy_zero,
   touch @weightedL1_eq_sum_superlevel_cuts,
   touch @adversarial_counterexample_of_not_cutDominant,
   touch @exactRecovery_iff_cutDominance,
   touch @exists_cutMargin_of_isCutDominant,
   touch @exists_strict_dual_circulation_of_cutMargin,
   touch @dual_circulation_certificate,
   touch @exists_int_minimizer_le_real,
   touch @weightedL1_le_mul_of_hasCutMargin,
   touch @l1_grad_stability_of_cutMargin,
   touch @outlier_support_eq_nonzero_residual,
   touch @isCutDominant_of_sum_lt_half_minCut,
   touch @isCutDominant_of_spectralExpander,
   touch @exactRecovery_of_spectralExpander,
   touch @ori_exactRecovery_of_cutDominant,
   touch @dihedral_winding_two_stage_exact_recovery⟩

/--
info: 'MathlibExtTest.Combinatorics.Graph.DiscreteWindingCochain3D.all_exports_axiom_guard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Combinatorics.Graph.DiscreteWindingCochain3D
