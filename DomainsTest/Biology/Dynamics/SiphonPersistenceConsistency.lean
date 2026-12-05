/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SiphonPersistenceConsistency
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Analytic.Linear

/-! # Consistency checks for the conversion `A → B` and for a network with no reactions -/

open Set
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted

/-! ## The irreversible conversion `A → B` -/

/-- One reaction converting species `0` into species `1`. -/
private def conv : ReactionNetwork (Fin 2) Unit :=
  ⟨fun _ j => if j = 0 then 1 else 0, fun _ j => if j = 1 then 1 else 0⟩

/-- Mass-action rate of the conversion: the concentration of species `0`. -/
private def convRate (x : Fin 2 → ℝ) (_ : Unit) : ℝ := x 0

private theorem conv_admissible : IsAdmissibleRate conv convRate where
  analytic := ⟨univ, isOpen_univ, subset_univ _, fun _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticOnNhd univ⟩
  reactants := fun _ x y h => h 0 (by simp [conv])
  monotone := fun _ x _ j _ => by
    have hd : fderiv ℝ (fun z : Fin 2 → ℝ => convRate z ()) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).fderiv
    rw [hd, ContinuousLinearMap.proj_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Ne.symm hj]
  zero_of_reactant_zero := fun _ x _ ⟨j, hj, hxj⟩ => by
    have : j = 0 := by
      by_contra h
      simp [conv, h] at hj
    subst this
    exact hxj
  pos_of_reactants_pos := fun _ x _ h => h 0 (by simp [conv])

private theorem conv_conservative : IsConservative conv :=
  ⟨fun _ => 1, fun _ => one_pos, fun _ => by simp [stoich, conv]⟩

-- Independent check from the definition: `Γ v = 0` forces `v = 0`, so `A → B` is inconsistent.
private theorem conv_not_consistent : ¬ IsConsistent conv := by
  rintro ⟨v, hv, hΓ⟩
  have h := hΓ 0
  simp [stoich, conv] at h
  linarith [hv ()]

-- Public API client: the conversion is conservative but not consistent, hence not persistent.
example : ¬ IsPersistent conv convRate := fun hpers =>
  conv_not_consistent (isConsistent_of_isPersistent conv conv_admissible conv_conservative hpers)

/-! ## A one-species network with no reactions -/

private def network : ReactionNetwork Unit Empty := ⟨Empty.elim, Empty.elim⟩

private def rates (_ : Unit → ℝ) (r : Empty) : ℝ := r.elim

private theorem admissible : IsAdmissibleRate network rates where
  analytic := ⟨univ, isOpen_univ, subset_univ _, fun r => nomatch r⟩
  reactants := fun r => nomatch r
  monotone := fun r => nomatch r
  zero_of_reactant_zero := fun r => nomatch r
  pos_of_reactants_pos := fun r => nomatch r

private theorem conservative : IsConservative network :=
  ⟨fun _ => 1, fun _ => one_pos, fun r => nomatch r⟩

-- Independent check from the definition: with no reactions, consistency is immediate.
example : IsConsistent network :=
  (isConsistent_iff network).mpr ⟨Empty.elim, fun r => r.elim, fun _ => Finset.sum_empty⟩

-- Public API client: persistence (from the siphon criterion) gives consistency.
example (hpers : IsPersistent network rates) : IsConsistent network :=
  isConsistent_of_isPersistent network admissible conservative hpers

-- Dual (Stiemke) form, in the no-reaction case.
example : IsConsistent network := isConsistent_of_dual network fun _ _ r => nomatch r

#print axioms isConsistent_of_isPersistent
#print axioms isConsistent_of_dual
