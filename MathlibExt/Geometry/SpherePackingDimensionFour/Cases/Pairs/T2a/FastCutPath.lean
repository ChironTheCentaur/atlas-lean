/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernstein

/-!
# Subtree cutting for `PackedBernstein.check` without stored coefficient nets

`FastCut` cuts a box tree at holes whose packed coefficient nets are written out in the source and
compared by the kernel. Here a hole stores nothing: its nets are the terms `halve c a s b x` given by
its path from the root, so each part recomputes them.
- `fillS HS t`: replaces each hole leaf `.M k 0` in `t` with the subtree `HS.getD k .P`.
- `checkSkip c t x y`: checks `t` down to its holes and accepts the holes.
- `Holes c HS t x y`: the conjunction, over the holes of `t`, of `check` on the subtree of the hole at
  the nets of its path.
- `check_fillS`: `checkSkip` and `Holes` give `check c (fillS HS t) x y = true`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.FastCutPath

open PackedBernstein

/-- Replace each hole leaf `.M k 0` with the `k`-th subtree of `HS`. -/
def fillS (HS : List Tree) : Tree → Tree
  | .M k 0 => HS.getD k .P
  | .node a l r => .node a (fillS HS l) (fillS HS r)
  | t => t

/-- Check a cut tree down to its holes; the holes themselves are accepted. -/
def checkSkip (c : Cfg) : Tree → Nat → Nat → Bool
  | .M _ 0, _, _ => true
  | .node a l r, x, y =>
    checkSkip c l (halve c a 0 false x) (halve c a 0 true y) &&
      checkSkip c r (halve c a 1 false x) (halve c a 1 true y)
  | t, x, y => check c t x y

/-- Every hole of the cut tree passes `check` with its subtree, at the nets of its path. -/
def Holes (c : Cfg) (HS : List Tree) : Tree → Nat → Nat → Prop
  | .M k 0, x, y => check c (HS.getD k .P) x y = true
  | .node a l r, x, y =>
    Holes c HS l (halve c a 0 false x) (halve c a 0 true y) ∧
      Holes c HS r (halve c a 1 false x) (halve c a 1 true y)
  | _, _, _ => True

/-- Soundness of cutting along paths. -/
theorem check_fillS {c : Cfg} {HS : List Tree} :
    ∀ (t : Tree) (x y : Nat), checkSkip c t x y = true → Holes c HS t x y →
      check c (fillS HS t) x y = true
  | .P, _, _, h, _ => h
  | .G, _, _, h, _ => h
  | .M _ (_ + 1), _, _, h, _ => h
  | .M _ 0, _, _, _, H => H
  | .node a l r, x, y, h, H => by
    simp only [checkSkip, Bool.and_eq_true] at h
    simp only [fillS, check, Bool.and_eq_true]
    exact ⟨check_fillS l _ _ h.1 H.1, check_fillS r _ _ h.2 H.2⟩

end D4Packing.CasePairs.T2a.FastCutPath
