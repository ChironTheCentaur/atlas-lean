/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBlockGlueUncond
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBlockGlueUncond`

* The disjoint-crossing bound on a finite graph.
* Shell failure gives a disjoint crossing.
* The per-block factor and the block sizes on geometric shells.
* `InfVol4BlockGlue` holds unconditionally on #122's and #125's blocks at `m = 4`.
* The #125 headline at `m = 4` without the glue hypothesis.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBlockGlueUncond

open StatMech.Ising.Triviality StatMech.Ising.Criticality StatMech.Sharpness Filter
open StatMech.Ising StatMech.Lattice

open Classical in
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e) (x y u a b : V) (hab : a ≠ b) :
    wInt (pairW G β J (pairSrc x y) ∅) (fun p => if CurrentConnected G (pairSum G p) x u ∧
        (CurrentConnected G (pairSum G p) a b ∧ ¬ CurrentConnected G (pairSum G p) x a)
        then 1 else 0) ≤
      expectationJ G β J {a, b} ^ 2 *
        wInt (pairW G β J (pairSrc x y) ∅)
          (fun p => if CurrentConnected G (pairSum G p) x u then 1 else 0) :=
  wInt_pairW_disjointCrossing_le G β J hβ hJ x y u a b hab

example {n : ℕ} {x₁ x₃ u : {v // v ∈ boxFinset 4 n}} {b : ℕ → Finset ℕ} {j r₁ r₂ : ℕ}
    {q : FourCurrentConfig (graphS 4 (boxFinset 4 n))}
    (hEv : 0 < ivWideShellCount n u (b j) r₁ r₂ q)
    (hnot : ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) b j q) :
    ∃ a c : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧ supDist u.1 c.1 + 1 = r₂ ∧
      ((CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.1) a c ∧
          ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.1) x₁ a) ∨
        (CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.2) a c ∧
          ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum _ q.2) x₃ a)) :=
  wideShell_notHit_crossing hEv hnot

example (n : ℕ) (u : Site 4) (r : ℕ) :
    ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun a => supDist u a.1 = r).card ≤ 8 * (2 * r + 1) ^ 3 :=
  card_supDist_sphere_le n u r

example {C r s : ℝ} (hr : 4 ≤ r) (hs : r ^ 4 ≤ s) :
    2 * (8 * (2 * r + 1) ^ 3 * (8 * (2 * (s - 1) + 1) ^ 3)) * (C / (s - 1 - r) ^ 2) ^ 2 ≤
      glueConst * C ^ 2 / r :=
  glueFactor_le hr hs

example (j : ℕ) : ivGeoLo 4 j + 1 < ivGeoHi 4 j ∧ ivGeoLo 4 j ^ 4 ≤ ivGeoHi 4 j :=
  ivGeo_shell_gap le_rfl j

example : ∃ γ : ℕ → ℝ, (∀ R, 0 ≤ γ R) ∧ Tendsto γ atTop (nhds 0) ∧
    InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
        (fun _ j => ivGeoLo 4 j) fun _ j => ivGeoHi 4 j) γ :=
  infVol4BlockGlue_trimmedAnnuli le_rfl

example : ∃ γ : ℕ → ℝ, (∀ R, 0 ≤ γ R) ∧ Tendsto γ atTop (nhds 0) ∧
    InfVol4BlockGlue (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndex 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (ivWideShellEv (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
        (fun _ j => ivGeoLo 4 j) fun _ j => ivGeoHi 4 j) γ :=
  infVol4BlockGlue_wideAnnuli le_rfl

example {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε η'' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hηt : Tendsto η atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (fun _ j => ivGeoLo 4 j) (fun _ j => ivGeoHi 4 j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi 4 j) (fun _ j => ivGeoOut 4 j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut 4 j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue_four hc₀ hc₁ hη hη' hε hη''
    hηt hη't hεt hη''t hon hbad hsingle hbuf

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBlockGlueUncond
