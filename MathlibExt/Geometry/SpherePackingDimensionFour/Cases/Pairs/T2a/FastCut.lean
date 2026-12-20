/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernstein

/-!
# Subtree cutting for `PackedBernstein.check`

Splits large `PackedBernstein.Tree` verification proofs at intermediate `(x, y)` data pairs so each
subtree is verified in its own `decide +kernel` obligation, avoiding deep kernel reduction caches:
- `fillT HS t`: replaces each hole leaf `.M k 0` in `t` with `(HS.getD k (.P, 0, 0)).1`.
- `checkCut c HS t x y`: checks `t` down to each hole `.M k 0`, verifying `(hx, hy) = (x, y)`
  against `HS[k]?`.
- `check_fill`: lifts `checkCut` plus per-hole `check` proofs to `check c (fillT HS t) x y = true`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.FastCut

open PackedBernstein

/-- Replace each hole leaf `.M k 0` with the `k`-th subtree recorded in `HS`. -/
def fillT (HS : List (Tree × Nat × Nat)) : Tree → Tree
  | .M k 0 => (HS.getD k (.P, 0, 0)).1
  | .node a l r => .node a (fillT HS l) (fillT HS r)
  | t => t

/-- Verify a cut tree `t` against `HS`, matching every hole leaf `.M k 0` to `(hx, hy)` in `HS`. -/
def checkCut (c : Cfg) (HS : List (Tree × Nat × Nat)) : Tree → Nat → Nat → Bool
  | .M k 0, x, y =>
    match HS[k]? with
    | some (_, hx, hy) => (hx == x) && (hy == y)
    | none => false
  | .node a l r, x, y =>
    checkCut c HS l (halve c a 0 false x) (halve c a 0 true y) &&
      checkCut c HS r (halve c a 1 false x) (halve c a 1 true y)
  | t, x, y => check c t x y

/-- Soundness of subtree cutting: `checkCut` plus `check` on every entry of `HS` implies `check` on
the filled tree `fillT HS t`. -/
theorem check_fill {c : Cfg} {HS : List (Tree × Nat × Nat)}
    (hS : ∀ p ∈ HS, check c p.1 p.2.1 p.2.2 = true) :
    ∀ (t : Tree) (x y : Nat), checkCut c HS t x y = true → check c (fillT HS t) x y = true
  | .P, _, _, h => h
  | .G, _, _, h => h
  | .M _ (_ + 1), _, _, h => h
  | .M k 0, x, y, h => by
    simp only [checkCut] at h
    cases he : HS[k]? with
    | none => simp [he] at h
    | some p =>
      rcases p with ⟨tr, hx, hy⟩
      simp only [he, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.1 he
      have hp : (tr, hx, hy) ∈ HS := hval ▸ List.getElem_mem hk
      have hget : HS.getD k (.P, 0, 0) = (tr, hx, hy) := by
        rw [List.getD_eq_getElem?_getD, he]; rfl
      simpa only [fillT, hget] using hS (tr, hx, hy) hp
  | .node a l r, x, y, h => by
    simp only [checkCut, Bool.and_eq_true] at h
    simp only [fillT, check, Bool.and_eq_true]
    exact ⟨check_fill hS l _ _ h.1, check_fill hS r _ _ h.2⟩

end D4Packing.CasePairs.T2a.FastCut
