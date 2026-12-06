/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy

/-!
# Strictness of the arithmetical hierarchy

This file proves `hierarchy_strict`: at every level `n : ℕ`, there is a `Σ_{n+1}` predicate on `ℕ`
that is not `Σ_n`, established via universal `Σ_{k+1}` / `Π_{k+1}` predicates, negation duality,
and diagonalization.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Ch. I, Theorem 4.6.
* H. Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  §13.5.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability

open Encodable Denumerable
open Nat.Partrec (Code)

/-- Negation duality between `IsSigma n` and `IsPi n`. -/
private theorem isSigma_pi_not_aux (n : ℕ) :
    (∀ P : ℕ → Prop, IsSigma n P → IsPi n (fun x ↦ ¬ P x)) ∧
    (∀ P : ℕ → Prop, IsPi n P → IsSigma n (fun x ↦ ¬ P x)) := by
  induction n with
  | zero =>
    exact ⟨fun _ hP ↦ ComputablePred.not hP, fun _ hP ↦ ComputablePred.not hP⟩
  | succ n ih =>
    constructor
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      refine ⟨fun z ↦ ¬ Q z, ih.2 Q hQ, fun x ↦ ?_⟩
      dsimp only
      rw [hiff x, not_exists]
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      refine ⟨fun z ↦ ¬ Q z, ih.1 Q hQ, fun x ↦ ?_⟩
      dsimp only
      rw [hiff x, Classical.not_forall]

mutual
  /-- Universal `Σ_{k+1}` predicate on `w = Nat.pair e x`. -/
  private def univSigma : ℕ → ℕ → Prop
    | 0, w => ((ofNat Code w.unpair.1).eval w.unpair.2).Dom
    | k + 1, w => ∃ y, univPi k (Nat.pair w.unpair.1 (Nat.pair w.unpair.2 y))

  /-- Universal `Π_{k+1}` predicate on `w = Nat.pair e x`. -/
  private def univPi : ℕ → ℕ → Prop
    | 0, w => ¬ ((ofNat Code w.unpair.1).eval w.unpair.2).Dom
    | k + 1, w => ∀ y, univSigma k (Nat.pair w.unpair.1 (Nat.pair w.unpair.2 y))
end

private theorem computable_repair :
    Computable (fun z : ℕ ↦ Nat.pair z.unpair.1.unpair.1
      (Nat.pair z.unpair.1.unpair.2 z.unpair.2)) :=
  Computable₂.comp computable_pair
    (computable_unpair_fst.comp computable_unpair_fst)
    (Computable₂.comp computable_pair
      (computable_unpair_snd.comp computable_unpair_fst)
      computable_unpair_snd)

private theorem univ_mem_hierarchy (k : ℕ) :
    IsSigma (k + 1) (univSigma k) ∧ IsPi (k + 1) (univPi k) := by
  induction k with
  | zero =>
    have hS : IsSigma 1 (univSigma 0) := by
      rw [sigma_one_eq_re]
      exact (Code.eval_part.comp ((Computable.ofNat Code).comp computable_unpair_fst)
        computable_unpair_snd).dom_re
    exact ⟨hS, (isSigma_pi_not_aux 1).1 (univSigma 0) hS⟩
  | succ k ih =>
    constructor
    · refine ⟨fun z ↦ univPi k (Nat.pair z.unpair.1.unpair.1
          (Nat.pair z.unpair.1.unpair.2 z.unpair.2)),
        (comp_closure (k + 1)).2 _ ih.2 _ computable_repair, fun w ↦ ?_⟩
      change (∃ y, univPi k (Nat.pair w.unpair.1 (Nat.pair w.unpair.2 y))) ↔ _
      simp only [Nat.unpair_pair]
    · refine ⟨fun z ↦ univSigma k (Nat.pair z.unpair.1.unpair.1
          (Nat.pair z.unpair.1.unpair.2 z.unpair.2)),
        (comp_closure (k + 1)).1 _ ih.1 _ computable_repair, fun w ↦ ?_⟩
      change (∀ y, univSigma k (Nat.pair w.unpair.1 (Nat.pair w.unpair.2 y))) ↔ _
      simp only [Nat.unpair_pair]

private theorem univ_universal (k : ℕ) :
    (∀ P : ℕ → Prop, IsSigma (k + 1) P → ∃ e : ℕ, ∀ x, P x ↔ univSigma k (Nat.pair e x)) ∧
    (∀ P : ℕ → Prop, IsPi (k + 1) P → ∃ e : ℕ, ∀ x, P x ↔ univPi k (Nat.pair e x)) := by
  induction k with
  | zero =>
    have hS0 : ∀ P : ℕ → Prop, IsSigma 1 P → ∃ e : ℕ, ∀ x, P x ↔ univSigma 0 (Nat.pair e x) := by
      intro P hP
      have hre : Partrec (fun a : ℕ ↦ Part.assert (P a) (fun _ ↦ Part.some ())) :=
        sigma_one_eq_re.mp hP
      have hf : Partrec (fun a : ℕ ↦
          (Part.assert (P a) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))) :=
        hre.map (Computable.const (0 : ℕ)).to₂
      obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
      refine ⟨encode c, fun x ↦ ?_⟩
      change P x ↔ ((ofNat Code (Nat.pair (encode c) x).unpair.1).eval
        (Nat.pair (encode c) x).unpair.2).Dom
      rw [Nat.unpair_pair, ofNat_encode, hc]
      change P x ↔ ((Part.assert (P x) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))).Dom
      rw [Part.map_Dom]
      constructor
      · intro hx
        exact Part.dom_iff_mem.mpr ⟨(), Part.mem_assert hx (Part.mem_some_iff.mpr rfl)⟩
      · intro hdom
        obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp hdom
        exact (Part.mem_assert_iff.mp hu).1
    refine ⟨hS0, fun P hP ↦ ?_⟩
    obtain ⟨e, he⟩ := hS0 (fun x ↦ ¬ P x) ((isSigma_pi_not_aux 1).2 P hP)
    refine ⟨e, fun x ↦ ?_⟩
    change P x ↔ ¬ univSigma 0 (Nat.pair e x)
    rw [← he x, Classical.not_not]
  | succ k ih =>
    constructor
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      obtain ⟨e, he⟩ := ih.2 Q hQ
      refine ⟨e, fun x ↦ ?_⟩
      change P x ↔ ∃ y, univPi k (Nat.pair (Nat.pair e x).unpair.1
        (Nat.pair (Nat.pair e x).unpair.2 y))
      simp only [Nat.unpair_pair]
      exact (hiff x).trans (exists_congr fun y ↦ he (Nat.pair x y))
    · intro P hP
      obtain ⟨Q, hQ, hiff⟩ := hP
      obtain ⟨e, he⟩ := ih.1 Q hQ
      refine ⟨e, fun x ↦ ?_⟩
      change P x ↔ ∀ y, univSigma k (Nat.pair (Nat.pair e x).unpair.1
        (Nat.pair (Nat.pair e x).unpair.2 y))
      simp only [Nat.unpair_pair]
      exact (hiff x).trans (forall_congr' fun y ↦ he (Nat.pair x y))

/-- **The arithmetical hierarchy is strict** (Soare Ch. I, Theorem 4.6; Rogers §13.5): at every
level `n`, there is a `Σ_{n+1}` predicate that is not `Σ_n`. -/
theorem hierarchy_strict :
    ∀ n : ℕ, ∃ P : ℕ → Prop, IsSigma (n + 1) P ∧ ¬ IsSigma n P := by
  intro n
  cases n with
  | zero =>
    refine ⟨haltingSet, ?_, not_computablePred_haltingSet⟩
    rw [sigma_one_eq_re]
    exact (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re
  | succ k =>
    let D : ℕ → Prop := fun x ↦ ¬ univSigma k (Nat.pair x x)
    have hdiag : Computable (fun x : ℕ ↦ Nat.pair x x) :=
      Computable₂.comp computable_pair Computable.id Computable.id
    have hD_pi : IsPi (k + 1) D :=
      (isSigma_pi_not_aux (k + 1)).1 _ ((comp_closure (k + 1)).1 _ (univ_mem_hierarchy k).1 _ hdiag)
    refine ⟨D, pi_subset_sigma_succ hD_pi, fun hD ↦ ?_⟩
    obtain ⟨e, he⟩ := (univ_universal k).1 D hD
    have h := he e
    by_cases hA : univSigma k (Nat.pair e e)
    · exact h.mpr hA hA
    · exact hA (h.mp hA)

end Cslib.Decidability
