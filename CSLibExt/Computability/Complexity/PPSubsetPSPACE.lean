/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingPP
public import CSLibExt.Computability.Complexity.NPSubsetPP

/-!
# PP, BPP and NP are contained in PSPACE

The enumerate-and-count machine of `CountingPP` decides every language in `PP` in polynomial
space: it reuses its counter, tally and simulation tapes in every one of its `2 ^ p(n)` rounds.
Every `BPP` condition implies the `PP` condition for the same polynomial and verifier, and
`NP ⊆ PP` is `np_subset_pp`.
-/

@[expose] public section

namespace Cslib.Complexity.Counting

open _root_.Turing
open Cslib.Turing (SingleTapeTM)
open Cslib.Complexity.OneHot

/-! ### Functions given by polynomials -/

/-- A function on `ℕ` that is the evaluation of a polynomial with natural coefficients. -/
def IsPolyEval (f : ℕ → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ n, f n = P.eval n

namespace IsPolyEval

theorem const (c : ℕ) : IsPolyEval fun _ => c := ⟨Polynomial.C c, fun _ => by simp⟩

theorem id : IsPolyEval fun n => n := ⟨Polynomial.X, fun _ => by simp⟩

theorem eval (P : Polynomial ℕ) : IsPolyEval fun n => P.eval n := ⟨P, fun _ => rfl⟩

theorem add {f g : ℕ → ℕ} (hf : IsPolyEval f) (hg : IsPolyEval g) :
    IsPolyEval fun n => f n + g n := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simp [hP, hQ]⟩

theorem mul {f g : ℕ → ℕ} (hf : IsPolyEval f) (hg : IsPolyEval g) :
    IsPolyEval fun n => f n * g n := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simp [hP, hQ]⟩

theorem comp (q : Polynomial ℕ) {f : ℕ → ℕ} (hf : IsPolyEval f) :
    IsPolyEval fun n => q.eval (f n) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨q.comp P, fun n => by simp [hP, Polynomial.eval_comp]⟩

end IsPolyEval

/-- Closing `IsPolyEval` goals built from sums, products, constants and polynomials. -/
macro "poly_eval" : tactic => `(tactic| repeat (first
  | exact IsPolyEval.const _
  | exact IsPolyEval.id
  | exact IsPolyEval.eval _
  | apply IsPolyEval.add
  | apply IsPolyEval.mul
  | apply IsPolyEval.comp))

theorem isPolyEval_hornerVal (cs : List ℕ) (V : Polynomial ℕ) :
    IsPolyEval fun n => hornerVal cs (V.eval n) n := by
  induction cs generalizing V with
  | nil => exact IsPolyEval.eval V
  | cons c cs ih =>
    obtain ⟨P, hP⟩ := ih (V * Polynomial.X + Polynomial.C c)
    exact ⟨P, fun n => by beta_reduce; rw [hornerVal, ← hP]; simp⟩

theorem isPolyEval_hornerSpace (K : ℕ) (cs : List ℕ) (V : Polynomial ℕ) :
    IsPolyEval fun n => hornerSpace K cs (V.eval n) n := by
  induction cs generalizing V with
  | nil => exact IsPolyEval.const K
  | cons c cs ih =>
    have h := ih (V * Polynomial.X + Polynomial.C c)
    have hma : IsPolyEval fun n => maTime c (V.eval n) n := by
      unfold maTime; poly_eval
    have : IsPolyEval fun n => 2 * (2 * maTime c (V.eval n) n + 1) + (K - 2) +
        hornerSpace K cs ((V * Polynomial.X + Polynomial.C c).eval n) n := by
      apply IsPolyEval.add _ h
      apply IsPolyEval.add _ (IsPolyEval.const _)
      apply IsPolyEval.mul (IsPolyEval.const _)
      exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hma) (IsPolyEval.const _)
    obtain ⟨P, hP⟩ := this
    exact ⟨P, fun n => by beta_reduce; rw [hornerSpace, ← hP]; simp⟩

theorem isPolyEval_ppSpace (cs : List ℕ) (NS : ℕ) (q : Polynomial ℕ) :
    IsPolyEval (ppSpace cs NS q) := by
  have hv : IsPolyEval fun n => hornerVal cs 0 n := by
    simpa using isPolyEval_hornerVal cs 0
  have hs : IsPolyEval fun n => hornerSpace (KT NS cs.length) cs 0 n := by
    simpa using isPolyEval_hornerSpace (KT NS cs.length) cs 0
  have hr : IsPolyEval fun n => roundTime q n (hornerVal cs 0 n) := by
    unfold roundTime buildTime
    refine IsPolyEval.add (IsPolyEval.add ?_ ?_) (IsPolyEval.const _)
    · refine IsPolyEval.add (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) IsPolyEval.id)
        (IsPolyEval.mul (IsPolyEval.const _) hv)) (IsPolyEval.const _)
    · refine IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.comp q ?_)
      exact IsPolyEval.add (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) IsPolyEval.id)
        (IsPolyEval.const _)) (IsPolyEval.mul (IsPolyEval.const _) hv)
  have hb : IsPolyEval fun n => bodySpace cs.length NS q n (hornerVal cs 0 n) := by
    unfold bodySpace
    have h2 : IsPolyEval fun n => 2 * (hornerVal cs 0 n + 1) + 3 :=
      IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.add hv
        (IsPolyEval.const _))) (IsPolyEval.const _)
    have h3 : IsPolyEval fun n => 2 * hornerVal cs 0 n + 2 :=
      IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hv) (IsPolyEval.const _)
    refine IsPolyEval.add (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
      (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hr) (IsPolyEval.const _)))
      (IsPolyEval.const _)) (IsPolyEval.add ?_ ?_)
    · exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
        (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h2) (IsPolyEval.const _)))
        (IsPolyEval.const _)
    · exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _)
        (IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h3) (IsPolyEval.const _)))
        (IsPolyEval.const _)
  have h4 : IsPolyEval fun n => 2 * (2 * hornerVal cs 0 n + 4) + 1 :=
    IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) (IsPolyEval.add
      (IsPolyEval.mul (IsPolyEval.const _) hv) (IsPolyEval.const _))) (IsPolyEval.const _)
  unfold ppSpace
  refine IsPolyEval.add hs (IsPolyEval.add ?_ (IsPolyEval.add ?_ ?_))
  · exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h4) (IsPolyEval.const _)
  · exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) hb) (IsPolyEval.const _)
  · exact IsPolyEval.add (IsPolyEval.mul (IsPolyEval.const _) h4) (IsPolyEval.const _)

/-! ### The machine decides `PP` languages in polynomial space -/

open Cslib.Turing.MultiTapeTM in
/-- **PP languages are in multi-tape PSPACE.** -/
theorem langOf_mem_PSPACE_of_mem_PP {L : Cslib.Complexity.DecisionProblem}
    (hL : L ∈ Cslib.Complexity.Classes.PP) :
    Cslib.Complexity.Classes.langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE := by
  obtain ⟨p, R, hR, hLR⟩ := hL
  obtain ⟨Symbol, _, _, ι, hι, tm, q, hdec⟩ := exists_singleTape_pair hR
  set cs := hcoeffs (p.natDegree + 1) p
  have hm : ∀ n, hornerVal cs 0 n = p.eval n :=
    fun n => hornerVal_hcoeffs _ p (Or.inl (by omega)) n
  obtain ⟨S, hS⟩ := isPolyEval_ppSpace cs (ntapes Symbol) q
  obtain ⟨d, C, hC⟩ := exists_eval_le S
  have key : ∀ w, (ppTM tm ι cs).ComputesInTimeAndSpace w
      [Turing.MultiTapeTM.indicator (Cslib.Complexity.Classes.langOf L) w]
      (ppTime cs q w.length) (ppSpace cs (ntapes Symbol) q w.length) := by
    intro w
    obtain ⟨ws', e, he, pth, hh, hl, ht, hs⟩ :=
      transformsTapes_pp (cs := cs) hι R q hdec w.length w (fun _ => []) [] ⟨rfl, rfl⟩
    rw [Turing.MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
    refine ⟨pth, by rw [hh]; exact (Turing.Cfg.init_eq_wordsCfg _ _).symm,
      by rw [hl]; rfl, ?_, ht, hs⟩
    rw [hl]
    change [] ++ e = _
    rw [he, List.nil_append, tally, card_filter_cnt _ (fun l => R (w, l)), hm]
    simp only [Turing.MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, Set.mem_ofPred_eq]
    by_cases hLw : L w = true
    · have := (hLR w).1 hLw
      simp only [hLw, ite_true, List.cons.injEq, and_true, decide_eq_true_eq]
      omega
    · have := (hLR w).2 (by simpa using hLw)
      simp only [hLw, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true, decide_eq_false_iff_not, not_lt]
      omega
  refine Set.mem_iUnion.mpr ⟨d, mem_DSPACE_iff.mpr ⟨C, C, _, _, inferInstance, ppTM tm ι cs,
    fun w => (key w).1, fun w => (key w).2.2.mono ?_, fun n => ppTime cs q n,
    fun w => (key w).2.1⟩⟩
  rw [hS]
  exact hC _

end Cslib.Complexity.Counting

namespace MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **PP is contained in PSPACE.** Every decision problem in PP, the class of decision problems
decided with unbounded error in probabilistic polynomial time, belongs to PSPACE.

Source: J. Gill, "Computational complexity of probabilistic
Turing machines" (1977); S. Arora and B. Barak, Computational Complexity: A Modern
Approach, 2009 (PP ⊆ PSPACE). -/
public theorem pp_subset_pspace :
    PP ⊆ PSPACE :=
  fun _ hL => Cslib.Complexity.Counting.langOf_mem_PSPACE_of_mem_PP hL

end MetaMathlibExt.Complexity.KeyTheorems.PPSubsetPSPACE

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- Every `BPP` condition gives the `PP` condition for the same polynomial and verifier. -/
theorem bpp_subset_pp : BPP ⊆ PP := by
  rintro L ⟨p, R, hR, hLR⟩
  refine ⟨p, R, hR, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (hLR x).1 h
    have h1 := Nat.one_le_two_pow (n := p.eval x.length)
    omega
  · have := (hLR x).2 h
    omega

/-- **BPP is contained in PSPACE.** Every decision problem in BPP lies in PSPACE.

Source: S. Arora and B. Barak, Computational Complexity: A
Modern Approach, 2009 (BPP ⊆ PSPACE). -/
public theorem bpp_subset_pspace :
    BPP ⊆ PSPACE :=
  fun _ hL => PPSubsetPSPACE.pp_subset_pspace (bpp_subset_pp hL)

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetPSPACE

namespace MetaMathlibExt.Complexity.KeyTheorems.NPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **NP is contained in PSPACE.** Every decision problem in NP also belongs to PSPACE, the class
of decision problems decidable in polynomial space.

Source: S. Arora and B. Barak, Computational Complexity: A
Modern Approach, Cambridge University Press, 2009, Theorem 4.14 (NP ⊆ PSPACE); C. H.
Papadimitriou, Computational Complexity, Addison-Wesley, 1994, Theorem 7.2. -/
public theorem np_subset_pspace :
    MetaMathlibExt.ComplexityTheory.NP ⊆ PSPACE :=
  fun _ hL => PPSubsetPSPACE.pp_subset_pspace (NPSubsetPP.np_subset_pp hL)

end MetaMathlibExt.Complexity.KeyTheorems.NPSubsetPSPACE
