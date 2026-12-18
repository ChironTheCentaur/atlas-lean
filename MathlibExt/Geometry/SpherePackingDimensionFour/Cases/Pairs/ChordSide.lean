/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates

/-!
# The scalar side of a certificate of Lemma 4.2 with affine caps

A deposit certificate for the system of Lemma 4.2 (`ChordCertF`) states its own mark bounds `ū_r`
and affine caps `b_rs + w_rs u + w_sr u'` (`affCap`). `ChordSide` collects the scalar conditions
that tie them to the statement: `min{1, A_r} ≤ ū_r ≤ 1`, `κ(a_r, a_s) ≤ b_rs` and `w_rs` at least
the slope of Lemma 4.2. Under them the caps of the statement (`capGen …`) are at most the file's
(`ChordSide.cap_le`), so the sets `𝒟_τ(𝒮)` of the statement's system lie in those of the system with
the file's caps (`ChordSide.domainsContain`), and `MarkedData` for the statement's system gives
`ChordCertF` (`ChordSide.certF`).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairsData

open D4Packing.PackingBounds D4Packing.Cases D4Packing.CasePairs D4Packing.Marked
  D4Packing.MarkedExplicit

variable {κ : Type} {n : ℕ}

/-- The affine caps `b_rs + w_rs u + w_sr u'` of a deposit file. -/
def affCap (b w : κ → κ → ℝ) (r s : κ) (u u' : ℝ) : ℝ := b r s + w r s * u + w s r * u'

/-- The caps of the system of Lemma 4.2 (`ChordSolvable`). -/
noncomputable def chordCap (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) : κ → κ → ℝ → ℝ → ℝ :=
  capGen v (kapA a) (slopeW a v (chordD a v (chordT cls a σ)))

/-- The scalar conditions tying a file's mark bounds `h` and affine caps `b`, `w` to the system of
Lemma 4.2 with classes `cls`, windows `[a_r, v_r]` and `σ`. -/
structure ChordSide (cls : Fin n → κ) (a v : κ → ℝ) (σ : ℝ) (h : κ → ℝ) (b w : κ → κ → ℝ) :
    Prop where
  /-- `min{1, A_r} ≤ ū_r`. -/
  hlo : ∀ r, hmin cls a v σ r ≤ h r
  /-- `ū_r ≤ 1`. -/
  hhi : ∀ r, h r ≤ 1
  /-- `κ(a_r, a_s) ≤ b_rs`. -/
  bk : ∀ r s, kapA a r s ≤ b r s
  /-- The slope of Lemma 4.2 is at most `w_rs`. -/
  ws : ∀ r s, slopeW a v (chordD a v (chordT cls a σ)) r s ≤ w r s

namespace ChordSide

variable {cls : Fin n → κ} {a v : κ → ℝ} {σ : ℝ} {h : κ → ℝ} {b w : κ → κ → ℝ}

/-- For nonnegative marks the statement's caps are at most the file's. -/
theorem cap_le (S : ChordSide cls a v σ h b w) (r s : κ) {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    chordCap cls a v σ r s u u' ≤ affCap b w r s u u' := by
  unfold chordCap capGen affCap
  refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
  have h1 := S.bk r s
  have h2 := mul_le_mul_of_nonneg_right (S.ws r s) hu
  have h3 := mul_le_mul_of_nonneg_right (S.ws s r) hu'
  linarith

/-- The pair sets `𝒟_τ(𝒮)` of the statement's system lie in those of the file's. -/
theorem pairDom_sub (S : ChordSide cls a v σ h b w) (r s : κ) :
    pairDom (sysOf cls h (chordCap cls a v σ)) r s ⊆ pairDom (sysOf cls h (affCap b w)) r s := by
  rintro ⟨x, p, q⟩ ⟨h1, h2, u, hu, i, j, hij, hr, hs, rfl, rfl⟩
  refine ⟨h1, le_trans h2 ?_, u, hu, i, j, hij, hr, hs, rfl, rfl⟩
  exact S.cap_le r s (hu.1 i).1 (hu.1 j).1

/-- The triple sets `𝒟_τ(𝒮)` of the statement's system lie in those of the file's. -/
theorem tripleDom_sub (S : ChordSide cls a v σ h b w) (r s t : κ) :
    tripleDom (sysOf cls h (chordCap cls a v σ)) r s t ⊆
      tripleDom (sysOf cls h (affCap b w)) r s t := by
  rintro ⟨⟨x, y, z⟩, p, q, o⟩
      ⟨⟨c1, c1'⟩, ⟨c2, c2'⟩, ⟨c3, c3'⟩, hg, u, hu, i, j, l, hij, hil, hjl, hr, hs, ht, rfl, rfl,
        rfl⟩
  exact ⟨⟨c1, le_trans c1' (S.cap_le _ _ (hu.1 i).1 (hu.1 j).1)⟩,
    ⟨c2, le_trans c2' (S.cap_le _ _ (hu.1 i).1 (hu.1 l).1)⟩,
    ⟨c3, le_trans c3' (S.cap_le _ _ (hu.1 j).1 (hu.1 l).1)⟩, hg, u, hu, i, j, l, hij, hil, hjl,
    hr, hs, ht, rfl, rfl, rfl⟩

/-- Rows whose sets contain those of the file's system contain those of the statement's. -/
theorem domainsContain (S : ChordSide cls a v σ h b w) {P : List (PairRow κ)}
    {T : List (TripleRow κ)} (hD : DomainsContain (sysOf cls h (affCap b w)) P T) :
    DomainsContain (sysOf cls h (chordCap cls a v σ)) P T :=
  ⟨fun ρ hρ => (S.pairDom_sub ρ.r ρ.s).trans (hD.1 ρ hρ),
    fun ρ hρ => (S.tripleDom_sub ρ.r ρ.s ρ.t).trans (hD.2 ρ hρ)⟩

/-- `MarkedData` for the statement's system with the file's mark bounds is a `ChordCertF`. -/
theorem certF [Fintype κ] (S : ChordSide cls a v σ h b w)
    {Υ : (Fin n → E4) → (Fin n → ℝ) → ℝ} {c : ℝ}
    {P : List (PairRow κ)} {T : List (TripleRow κ)}
    (hD : MarkedData (sysOf cls h (chordCap cls a v σ)) Υ c P T) : ChordCertF cls a v σ :=
  ⟨h, fun r => ⟨S.hlo r, S.hhi r⟩, Υ, c, P, T, hD⟩

/-- A `MarkedCertF` for the statement's system with the file's mark bounds is a `ChordCertF`. -/
theorem certF' [Fintype κ] (S : ChordSide cls a v σ h b w)
    (hM : MarkedCertF cls h (chordCap cls a v σ)) : ChordCertF cls a v σ := by
  obtain ⟨Υ, c, P, T, hD⟩ := hM
  exact S.certF hD

end ChordSide

end D4Packing.CasePairsData
