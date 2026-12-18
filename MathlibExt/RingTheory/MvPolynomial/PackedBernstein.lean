/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# A packed-`Nat` round-down Bernstein sign engine for the kernel

This module is a computable checker meant to be run by `decide +kernel`. It decides sign tests of
the form "`P ≤ 0` on the unit box, where `G ≥ 0`" from rounded Bernstein data and a subdivision
tree.
Its soundness, `PackedBernstein.check_sound_of_good` in `PackedBernsteinSpec` (through
`PackedBernsteinSound`), is stated with `MvPolynomial.bernsteinExpansion`: for a layout meeting
`Cfg.Good` and root data meeting `Cfg.Ok`, an accepted tree gives the sign statement on the unit
cube for every pair of real nets that the decoded roots bound.

## Encoding

A tensor of shape `n₀ × n₁ × n₂` (last index fastest, `N = n₀ n₁ n₂` entries) is ONE natural
number: field `i`, the bits `[W i, W (i + 1))`, holds `c_i + O`, where `c_i` is a fixed-point
integer and `O` an offset that makes every field nonnegative. Every step is a few
GMP-accelerated kernel operations on the whole tensor (`+`, `*`, `>>>`, `<<<`, `&&&`, `==`), not
one operation per coefficient.

* `halve` is de Casteljau at the midpoint along one axis: `d` packed pairwise sums
  `Q ↦ Q + (Q >>> W · stride)` give every `∑ₘ (k choose m) c_{i+m}` at once; the child coefficients
  are those sums divided by `2 ^ k`, rounded down (`up = false`) or up (`up = true`) field by field
  and moved into place by masks. A row of the halving matrix has nonnegative entries summing to
  `2 ^ d`, so the offset `O` is kept exactly, and rounding down gives a lower bound (rounding up an
  upper bound) of the exact child coefficient, off by less than one unit per halving.
* the leaves test every field at once with one guard bit per field:
  `leafP`: all `p ≥ 0`; `leafG`: all `g < 0`; `leafM num den`: all `den p - num g ≥ 0`, `den > 0`.

`p` carries lower bounds of the Bernstein coefficients of `-P` and `g` upper bounds of those of
`G` raised to the degrees of `p`. For the sizes this is designed for, see the tests in
`MathlibExtTest.RingTheory.MvPolynomial.PackedBernsteinJaswal`.
-/

@[expose] public section

namespace PackedBernstein

/-- `∑_{i < n} 2 ^ (w i)`: a `1` at the bottom of each of `n` fields of width `w`. -/
def rep (n w : Nat) : Nat := (2 ^ (w * n) - 1) / (2 ^ w - 1)

/-- The layout of a packed tensor: field width, offset, root precision and the three sizes. -/
structure Cfg where
  /-- the width of a field, in bits -/
  W : Nat
  /-- the offset added to every coefficient -/
  O : Nat
  /-- the fixed-point bits kept at the root -/
  B : Nat
  /-- the size (degree + 1) along axis 0 -/
  n0 : Nat
  /-- the size (degree + 1) along axis 1 -/
  n1 : Nat
  /-- the size (degree + 1) along axis 2 -/
  n2 : Nat

namespace Cfg

variable (c : Cfg)

/-- The number of fields. -/
def N : Nat := c.n0 * c.n1 * c.n2

/-- A `1` at the bottom of every field. -/
def R : Nat := rep c.N c.W

/-- The top bit of every field. -/
def guard : Nat := c.R <<< (c.W - 1)

/-- The size along axis `a`. -/
def size (a : Nat) : Nat := if a = 0 then c.n0 else if a = 1 then c.n1 else c.n2

/-- The distance, in fields, between neighbours along axis `a`. -/
def stride (a : Nat) : Nat := if a = 0 then c.n1 * c.n2 else if a = 1 then c.n2 else 1

/-- The low `W - k` bits of the fields at position `j` along axis `a`. -/
def mask (a j k : Nat) : Nat :=
  rep (c.N / (c.size a * c.stride a)) (c.W * c.size a * c.stride a) *
    ((rep (c.stride a) c.W * (2 ^ (c.W - k) - 1)) <<< (c.W * c.stride a * j))

end Cfg

/-- `[Q₀, …, Q_d]` with `Q_{k+1} = Q_k + (Q_k >>> s)`: packed pairwise sums along one axis. -/
def sums (s : Nat) : Nat → Nat → List Nat
  | x, 0 => [x]
  | x, d + 1 => x :: sums s (x + (x >>> s)) d

/-- The fields at position `j` of `q / 2 ^ k`, rounded down, or up if `up`. -/
def part (c : Cfg) (a j k : Nat) (up : Bool) (q : Nat) : Nat :=
  ((if up then q + c.R * (2 ^ k - 1) else q) >>> k) &&& c.mask a j k

/-- The coefficients on the left (`side = 0`) or right half of the box along axis `a`. -/
def halve (c : Cfg) (a side : Nat) (up : Bool) (x : Nat) : Nat :=
  let st := c.stride a
  let d := c.size a - 1
  let qs := sums (c.W * st) x d
  if side = 0 then
    (List.range (d + 1)).foldl
      (fun acc j => acc + (part c a 0 j up (qs.getD j 0) <<< (c.W * st * j))) 0
  else
    (List.range (d + 1)).foldl (fun acc j => acc + part c a j (d - j) up (qs.getD (d - j) 0)) 0

/-- Every field of `x` is at least the offset: all coefficients are `≥ 0`. -/
def leafP (c : Cfg) (x : Nat) : Bool :=
  ((x + c.R * (2 ^ (c.W - 1) - c.O)) &&& c.guard) == c.guard

/-- Every field of `y` is below the offset: all coefficients are `< 0`. -/
def leafG (c : Cfg) (y : Nat) : Bool :=
  ((y + c.R * (2 ^ (c.W - 1) - c.O)) &&& c.guard) == 0

/-- `den p - num g ≥ 0` in every field, with `den > 0` and no field overflow. -/
def leafM (c : Cfg) (x y num den : Nat) : Bool :=
  let K := 2 ^ (c.B + 2)
  let T := den * c.O + num * (K - c.O)
  0 < den && T < 2 ^ (c.W - 1) &&
    (((den * x + num * (c.R * K - y) + c.R * (2 ^ (c.W - 1) - T)) &&& c.guard) == c.guard)

/-- A subdivision tree with the test that closes each leaf. -/
inductive Tree where
  /-- all coefficients of `-P` are `≥ 0` -/
  | P
  /-- all coefficients of `G` are `< 0` -/
  | G
  /-- `-P - (num / den) G` has all coefficients `≥ 0` -/
  | M (num den : Nat)
  /-- split at the midpoint of axis `axis` -/
  | node (axis : Nat) (l r : Tree)

/-- Run the tree on the root data `x` (lower bounds for `-P`) and `y` (upper bounds for `G`). -/
def check (c : Cfg) : Tree → Nat → Nat → Bool
  | .P, x, _ => leafP c x
  | .G, _, y => leafG c y
  | .M num den, x, y => leafM c x y num den
  | .node a l r, x, y =>
      check c l (halve c a 0 false x) (halve c a 0 true y) &&
      check c r (halve c a 1 false x) (halve c a 1 true y)

/-- The number of boxes (nodes) of a tree. -/
def Tree.boxes : Tree → Nat
  | .node _ l r => 1 + l.boxes + r.boxes
  | _ => 1

end PackedBernstein
