/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Cert

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the sets of the rows, and `MarkedData`

The sets `𝒟_τ` of the rows are those of Appendix F with the caps `β` replaced by upper bounds
`cap` (for `capGen`, its affine middle term): marks in `[0, ū]` of sum at most `1`, cosines in
`[−1, cap]`, and for triples the Gram determinant nonnegative. `markedData_of` assembles
`MarkedData` from the conditions of `rowIdentity_of`, the positive semidefinite matrices, and the
row bounds on these sets with `C + Σ L_τ < 0`.
-/

namespace D4Packing.MarkedBridge

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- The set of the pair rows of type `p`, for mark bounds `h` and caps `cap`. -/
def pairD (h : C → ℝ) (cap : C → C → ℝ → ℝ → ℝ) (p : C × C) : Set (ℝ × ℝ × ℝ) :=
  {d | (0 ≤ d.2.1 ∧ d.2.1 ≤ h p.1) ∧ (0 ≤ d.2.2 ∧ d.2.2 ≤ h p.2) ∧ d.2.1 + d.2.2 ≤ 1 ∧
    -1 ≤ d.1 ∧ d.1 ≤ cap p.1 p.2 d.2.1 d.2.2}

/-- The set of the triple rows of type `t`, for mark bounds `h` and caps `cap`. -/
def tripleD (h : C → ℝ) (cap : C → C → ℝ → ℝ → ℝ) (t : C × C × C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {d | (0 ≤ d.2.1 ∧ d.2.1 ≤ h t.1) ∧ (0 ≤ d.2.2.1 ∧ d.2.2.1 ≤ h t.2.1) ∧
      (0 ≤ d.2.2.2 ∧ d.2.2.2 ≤ h t.2.2) ∧
    d.2.1 + d.2.2.1 + d.2.2.2 ≤ 1 ∧
    (-1 ≤ d.1.1 ∧ d.1.1 ≤ cap t.1 t.2.1 d.2.1 d.2.2.1) ∧
        (-1 ≤ d.1.2.1 ∧ d.1.2.1 ≤ cap t.1 t.2.2 d.2.1 d.2.2.2) ∧
    (-1 ≤ d.1.2.2 ∧ d.1.2.2 ≤ cap t.2.1 t.2.2 d.2.2.1 d.2.2.2) ∧
    0 ≤ 1 + 2 * d.1.1 * d.1.2.1 * d.1.2.2 - d.1.1 ^ 2 - d.1.2.1 ^ 2 - d.1.2.2 ^ 2}

omit [Fintype C] in
/-- The sets `pairD`, `tripleD` contain `𝒟_τ(𝒮)` when `cap` bounds the caps of `S`. -/
theorem domainsContain_of [Finite C] (S : System C ι) (hS : S.MarksOK) (fd : FormData C)
    (M : MoveData C)
    (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b) :
    DomainsContain S (pairRows S fd M (pairD S.h cap) Lp)
      (tripleRows S fd M (tripleD S.h cap) Lt) := by
  have := Fintype.ofFinite C
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := pairDom_sub S hS p.1 p.2 hd
    exact ⟨h1, h2, h3, h4, h5.trans (hβ _ _ _ _ h1.1 h1.2 h2.1 h2.2)⟩
  · intro ρ hρ d hd
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨h1, h2, h3, h4, ⟨c1, c1'⟩, ⟨c2, c2'⟩, ⟨c3, c3'⟩, hg⟩ :=
      tripleDom_sub S hS t.1 t.2.1 t.2.2 hd
    exact ⟨h1, h2, h3, h4, ⟨c1, c1'.trans (hβ _ _ _ _ h1.1 h1.2 h2.1 h2.2)⟩,
      ⟨c2, c2'.trans (hβ _ _ _ _ h1.1 h1.2 h3.1 h3.2)⟩,
      ⟨c3, c3'.trans (hβ _ _ _ _ h2.1 h2.2 h3.1 h3.2)⟩, hg⟩

/-- **`MarkedData` for a certificate given by data.** -/
theorem markedData_of (S : System C ι) (hS : S.MarksOK) (fd : FormData C) (M : MoveData C)
    (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < S.h r)
    (hQ : ∀ k < fd.K, (fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < fd.nr α r → (fd.Fm α r k).PosSemidef)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE M.ts p q = 1)
    (hc : c + M.lam = ∑ q, ncl S.cls q * fd.G1 S q 0)
    (hS1 : ∀ q, ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / ncl S.cls q = fd.G1 S q 1 - fd.G1 S q 0 + M.lam)
    (hR : RowsBounded (pairRows S fd M (pairD S.h cap) Lp) (tripleRows S fd M (tripleD S.h cap) Lt))
    (hN : c + (M.ps.map Lp).sum + (M.ts.map Lt).sum < 0) :
    MarkedData S (fd.ups S) c (pairRows S fd M (pairD S.h cap) Lp)
      (tripleRows S fd M (tripleD S.h cap) Lt) := by
  refine ⟨fd.isCertificateF S hpos hQ hF,
    rowIdentity_of S fd M _ Lp _ Lt c hpos hP hT hWP hWT hside hW hc hS1,
    domainsContain_of S hS fd M cap Lp Lt hβ, hR, ?_⟩
  unfold BoundNegative pairRows tripleRows
  simpa only [List.map_map, Function.comp_def] using hN

end D4Packing.MarkedBridge
