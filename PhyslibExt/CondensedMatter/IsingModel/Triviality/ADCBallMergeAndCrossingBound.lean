/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCUnifiedTwoPropAndMarkov
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCThreeVertexAndBubbleUpper

/-!
# Good-exterior finite-ball merge, crossing merge and the sourceless annulus crossing (P35-C15d)

## A. Good-exterior reduction of the merge Prop (proved)

#142's `subAnnulusCondMergeD_zero_of_ball` asks the finite-ball merge bound
`c₀ Z_in^{B₁,B₂}[1] ≤ Z_in^{B₁,B₂}[E_i]` for **every** exterior pair `a` (every odd set of
boundary sources `∂a_l` on the sphere). `subAnnulusCondMergeD_of_goodBall` only asks it on a good
set of exterior pairs and up to an interior slack:

* good `a`: `c₀ Z_in[1] ≤ Z_in[E_i] + ε_in Z_in[1]`;
* bad `a`: `Σ_{a bad} w(a₁) w(a₂) Z_in[1] ≤ δ_ext Z^{xu,xu}[1]`,

and gives `InfVol4SubAnnulusCondMergeD` with `η R = Σ_{i < M R} (c₀ δ_ext + ε_in)`. Route: #142's
exact domain-Markov split, the pointwise bound `max 0 (c₀ S - S_E) ≤ c₀ S 1_{bad} + ε S`
(`tsum_deficit_le_goodBad`), and the exact total `Σ_a w(a₁) w(a₂) Z_in[1] = Z^{xu,xu}[1]`
(`tsum_extW_mul_inPair_eq`). `adc_4d_infinite_volume_block_wick_of_momentSplit_of_goodBall` is
#142's headline on it.

## B. Deterministic crossing merge (proved, any finite graph)

`not_twoDisjointBufferCrossings_of_merge`: let `c` be a vertex and `K` a vertex set each of whose
points is joined to `c` in the buffer part of `b₁` or of `b₂` (for instance `K` = the vertices of
a buffer crossing `p₁` of `b₁` and of a buffer crossing `p₂` of `b₂`, with `c ∈ p₁ ∩ p₂`). If every
buffer crossing cluster of `b₁ + b₂` meets `K`, then `b₁ + b₂` has no two disjoint buffer
crossings.

## C. 4D sourceless annulus crossing (proved, no hypothesis)

`box4_sourceless_annulus_crossing_le`: for `1 ≤ r₁ < r₂`, every `n` and `u`,

  `P_{B_n}^{∅,∅}[∃ a ∈ S(u, r₁), b ∈ S(u, r₂), a ↔ b] ≤ (216 r₁³)(216 r₂³)(C / (r₂ - r₁)²)²`

by the union bound (`dce_exists_le_sum`), `Z^{∅,∅}[a ↔ b] = Z(∅)² G(a,b)²` (`dce_empty_conn_ws`),
`‖a - b‖_∞ ≥ r₂ - r₁`, the box infrared bound of #25 and the sphere count `#S_r ≤ 216 r³` of #128.
At `r₂ = r₁⁴`, `r₁ ≥ 2`, this is `≤ 746496 C² / r₁` (`746496 = 216² · 16`), uniformly in `n`
(`box4_sourceless_annulus_crossing_le_pow4`); `box4_sourceless_annulus_crossing_bounds` takes the
`C` of #25, so the section rests on no named Prop.

## D. Empirical check of #142's uniform ball bound (not a proof)

Before any Lean, an exact enumeration (float64; self-tested against spin sums and a direct pair
loop, with planted defects caught) of `P^{{u} ∪ S₁, {u} ∪ S₂}[E]` on polar annulus graphs
(centre `u`, `L` angles, `R` rings, `β ∈ {0.3, 0.6, 0.9, 1.5}`), over all odd `S₁, S₂` of the
boundary ring where feasible: dense and all-boundary sources never lowered the merge probability
by more than `0.5%` below the single-source opposite-side value; the minimum over all odd pairs is
the single-source opposite case at small `β` and a near-single case at large `β` (ratio
`≥ 0.995`). What does fall is the single-source value itself with the ring size at small `β`
(`0.316, 0.112, 0.036` at `L = 4, 6, 8`, `R = 2`, `β = 0.3`). Small graphs say nothing about
`r³` boundary sources at `β_c(4)`, which is why part A allows a bad exterior set.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset Topology
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Good-exterior reduction -/

section Abstract

variable {α : Type*}

/-- **Good / bad split of a summed deficit.** If `c₀ S ≤ S_E + ε S` on the good set, then
`Σ_a X(a) max 0 (c₀ S(a) - S_E(a)) ≤ c₀ Σ_{a bad} X(a) S(a) + ε Σ_a X(a) S(a)`. -/
theorem tsum_deficit_le_goodBad {X S SE : α → ℝ} (Good : α → Prop) [DecidablePred Good]
    (hX : ∀ a, 0 ≤ X a) (hS : ∀ a, 0 ≤ S a) (hSE : ∀ a, 0 ≤ SE a)
    (hsum : Summable fun a => X a * S a) {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : 0 ≤ ε)
    (hgood : ∀ a, Good a → c₀ * S a ≤ SE a + ε * S a) :
    ∑' a, X a * max 0 (c₀ * S a - SE a) ≤
      c₀ * ∑' a, X a * (if Good a then 0 else 1) * S a + ε * ∑' a, X a * S a := by
  have hXS : ∀ a, 0 ≤ X a * S a := fun a => mul_nonneg (hX a) (hS a)
  have hind : ∀ a, X a * (if Good a then 0 else 1) * S a = if Good a then 0 else X a * S a :=
    fun a => by split_ifs <;> ring
  have hbad : Summable fun a => X a * (if Good a then 0 else 1) * S a :=
    Summable.of_nonneg_of_le
      (fun a => by rw [hind a]; split_ifs <;> first | exact le_rfl | exact hXS a)
      (fun a => by rw [hind a]; split_ifs <;> first | exact hXS a | exact le_rfl) hsum
  have hpt : ∀ a, X a * max 0 (c₀ * S a - SE a) ≤
      c₀ * (X a * (if Good a then 0 else 1) * S a) + ε * (X a * S a) := by
    intro a
    rw [hind a]
    by_cases hg : Good a
    · rw [ite_eq_left hg, mul_zero, zero_add]
      have hm : max 0 (c₀ * S a - SE a) ≤ ε * S a :=
        max_le (mul_nonneg hε (hS a)) (by linarith [hgood a hg])
      calc X a * max 0 (c₀ * S a - SE a) ≤ X a * (ε * S a) :=
            mul_le_mul_of_nonneg_left hm (hX a)
        _ = ε * (X a * S a) := by ring
    · rw [ite_eq_right hg]
      have hm : max 0 (c₀ * S a - SE a) ≤ c₀ * S a :=
        max_le (mul_nonneg hc₀ (hS a)) (by linarith [hSE a])
      have h2 : 0 ≤ ε * (X a * S a) := mul_nonneg hε (hXS a)
      calc X a * max 0 (c₀ * S a - SE a) ≤ X a * (c₀ * S a) :=
            mul_le_mul_of_nonneg_left hm (hX a)
        _ = c₀ * (X a * S a) := by ring
        _ ≤ c₀ * (X a * S a) + ε * (X a * S a) := le_add_of_nonneg_right h2
  have hR : Summable fun a =>
      c₀ * (X a * (if Good a then 0 else 1) * S a) + ε * (X a * S a) :=
    (hbad.mul_left c₀).add (hsum.mul_left ε)
  have hL : Summable fun a => X a * max 0 (c₀ * S a - SE a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (hX a) (le_max_left _ _)) hpt hR
  calc ∑' a, X a * max 0 (c₀ * S a - SE a)
      ≤ ∑' a, (c₀ * (X a * (if Good a then 0 else 1) * S a) + ε * (X a * S a)) :=
        hL.tsum_le_tsum hpt hR
    _ = _ := by
        rw [(hbad.mul_left c₀).tsum_add (hsum.mul_left ε), tsum_mul_left, tsum_mul_left]

end Abstract

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Exact exterior total.** `Σ_a w(a₁) w(a₂) Z_in^{B₁,B₂}[1] = Z^{A,A}[1]`, and the sum
converges. -/
theorem tsum_extW_mul_inPair_eq (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V) :
    (Summable fun a => extW G β J Q a * wInt (inPairW G β J Q A a) (fun _ => 1)) ∧
      ∑' a, extW G β J Q a * wInt (inPairW G β J Q A a) (fun _ => 1) =
        wInt (pairW G β J A A) (fun _ => 1) := by
  have hw := summable_pairW G β J A A
  have hW : Summable (pairW G β J A A ∘ (pairSplit G Q).symm) :=
    ((pairSplit G Q).symm.summable_iff (f := pairW G β J A A)).2 hw
  have hfib : ∀ a, (∑' b, (pairW G β J A A ∘ (pairSplit G Q).symm) (a, b)) =
      extW G β J Q a * wInt (inPairW G β J Q A a) (fun _ => 1) := by
    intro a
    simp_rw [Function.comp_apply, pairW_pairSplit_symm]
    unfold wInt
    simp_rw [mul_one]
    exact tsum_mul_left
  refine ⟨hW.prod.congr hfib, ?_⟩
  have h1 : wInt (pairW G β J A A) (fun _ => 1) = ∑' p, pairW G β J A A p := by
    unfold wInt
    simp_rw [mul_one]
  rw [h1, ← (pairSplit G Q).symm.tsum_eq (pairW G β J A A)]
  rw [show (∑' c, pairW G β J A A ((pairSplit G Q).symm c)) =
      ∑' c, (pairW G β J A A ∘ (pairSplit G Q).symm) c from rfl,
    hW.tsum_prod' fun a => hW.prod_factor a]
  exact tsum_congr fun a => (hfib a).symm

end Split

section InfiniteVolume

/-- The exterior pairs of the ball `B(u, ρ)`: pairs of currents on the edges leaving it. -/
abbrev IvExtPair (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) : Type :=
  CurOn (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u ρ e) ×
    CurOn (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u ρ e)

/-- The exterior weight `w(a₁) w(a₂)` of `B_n` at `β_c(4)`. -/
noncomputable abbrev ivExtW (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) :
    IvExtPair n u ρ → ℝ :=
  extW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    (fun e => ¬ ivInnerEdge n u ρ e)

/-- The interior pair weight of `B(u, ρ)` with the sources `∂a_l ∆ {x, u}` left by `a`. -/
noncomputable abbrev ivBallW (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ)
    (a : IvExtPair n u ρ) :=
  inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    (fun e => ¬ ivInnerEdge n u ρ e) (pairSrc x u) a

open Classical in
/-- **Good-exterior finite-ball reduction (P35-C15d, part b).** If for every sub-annulus `i` there
is a good set of exterior pairs on which the ball merge bound holds up to an interior slack
`ε R i`, and the bad exterior pairs carry weight at most `δ R i · Z^{xu,xu}[1]`, then
`InfVol4SubAnnulusCondMergeD` holds with `η R = Σ_{i < M R} (c₀ δ R i + ε R i)`. -/
theorem subAnnulusCondMergeD_of_goodBall {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hr : ∀ R j, Monotone (r R j))
    (δ ε : ℕ → ℕ → ℝ) (hε : ∀ R i, 0 ≤ ε R i)
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₀ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    InfVol4SubAnnulusCondMergeD T ρout M r c₀ fun R => ∑ i ∈ range (M R), (c₀ * δ R i + ε R i) := by
  filter_upwards [hgood] with R hR
  filter_upwards [hR] with n hn j hj u x hux
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨GoodExt, hG, hB⟩ := hn j hj u x hux i (Finset.mem_range.1 hi)
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set Q : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e
  obtain ⟨hsum, heq⟩ := tsum_extW_mul_inPair_eq G (Ising.betaC 4) (unitEdgeCoupling G) Q
    (pairSrc x u)
  have hZ : wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u) (pairSrc x u))
      (fun _ => 1) = wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := wInt_ivPairW_one n x u
  have hS : ∀ a, 0 ≤ wInt (inPairW G (Ising.betaC 4) (unitEdgeCoupling G) Q (pairSrc x u) a)
      (fun _ => 1) := fun a => by
    unfold wInt
    exact tsum_nonneg fun b => mul_nonneg (pairW_nonneg G hβ hJ _ _ _) zero_le_one
  have hSE : ∀ a, 0 ≤ wInt (inPairW G (Ising.betaC 4) (unitEdgeCoupling G) Q (pairSrc x u) a)
      (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) := fun a => by
    unfold wInt
    exact tsum_nonneg fun b => mul_nonneg (pairW_nonneg G hβ hJ _ _ _)
      (ite_nonneg zero_le_one le_rfl)
  refine (ivSubMergeD_condHitDeficit_le n x u (hr R j) _ hc₀ i).trans ?_
  refine (tsum_deficit_le_goodBad (X := extW G (Ising.betaC 4) (unitEdgeCoupling G) Q)
    (S := fun a => wInt (inPairW G (Ising.betaC 4) (unitEdgeCoupling G) Q (pairSrc x u) a)
      (fun _ => 1))
    (SE := fun a => wInt (inPairW G (Ising.betaC 4) (unitEdgeCoupling G) Q (pairSrc x u) a)
      (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0))
    GoodExt (extW_nonneg G hβ hJ Q) hS hSE hsum hc₀ (hε R i) hG).trans ?_
  rw [heq, hZ]
  calc c₀ * (∑' a, extW G (Ising.betaC 4) (unitEdgeCoupling G) Q a *
          (if GoodExt a then 0 else 1) *
          wInt (inPairW G (Ising.betaC 4) (unitEdgeCoupling G) Q (pairSrc x u) a) (fun _ => 1)) +
        ε R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2
      ≤ c₀ * (δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) +
        ε R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := by
        gcongr
    _ = (c₀ * δ R i + ε R i) * wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := by ring

open Classical in
/-- **Sanity: #142's ball corollary is the case `GoodExt = ⊤`, `δ = ε = 0`.** -/
theorem subAnnulusCondMergeD_zero_of_ball_of_goodBall {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hr : ∀ R j, Monotone (r R j))
    (hball : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R, ∀ a : IvExtPair n u (r R j (i + 1)),
        c₀ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
          wInt (ivBallW n x u (r R j (i + 1)) a)
            (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0)) :
    InfVol4SubAnnulusCondMergeD T ρout M r c₀ fun _ => 0 := by
  have h := subAnnulusCondMergeD_of_goodBall (T := T) (ρout := ρout) (M := M) hc₀ hr
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => le_rfl) (by
      filter_upwards [hball] with R hR
      filter_upwards [hR] with n hn j hj u x hux i hi
      refine ⟨fun _ => True, fun a _ => by simpa using hn j hj u x hux i hi a, ?_⟩
      simp)
  simpa using h

open Classical in
/-- **Headline on the good-exterior ball bound.** #142's unified headline with the merge Prop
replaced by the good-exterior ball bound at level `c₁ ∈ (0, 1]`, provided
`Σ_{i < M R} (c₁ δ R i + ε R i) → 0`. -/
theorem adc_4d_infinite_volume_block_wick_of_momentSplit_of_goodBall
    {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (ivSubM (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R),
      (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ j ∈ ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)),
      ∀ u x : {v // v ∈ boxFinset 4 n},
      ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j ≤ supDist u.1 x.1 →
      ∀ i < ivSubM (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R,
        ∃ GoodExt : IvExtPair n u
            (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u
                (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u
                  (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u
                    (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j) i (b.1.1, b.2.1)
                    then 1 else 0) +
                ε R i * wInt (ivBallW n x u
                  (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) a)
                  (fun _ => 1)) ∧
          ∑' a, ivExtW n u (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) a *
              (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u
                (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMergeD hβ hc hC hc₁ hc₁₁ hηL hηU hη'
    (fun R => Finset.sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg hc₁.le (hδ R i)) (hε R i))
    hηLt hηUt hη't hδεt hlow hup hbad
    (subAnnulusCondMergeD_of_goodBall hc₁.le (fun R j => ivSubR_mono _ R j) δ ε hε hgood)

end InfiniteVolume

/-! ## B. Deterministic crossing merge -/

section CrossingMerge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A buffer connection of `b₁` is one of `b₁ + b₂`. -/
lemma bufConn_pairSumE_left {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    (m₁ m₂ : ↥G.edgeFinset → ℕ) {x y : V} (h : bufConn G Pin Pext m₁ x y) :
    bufConn G Pin Pext (pairSumE G (m₁, m₂)) x y := by
  refine currentConnected_mono G (fun e => ?_) h
  unfold ofEdgeFun restrictCur pairSumE
  split_ifs <;> simp

/-- A buffer connection of `b₂` is one of `b₁ + b₂`. -/
lemma bufConn_pairSumE_right {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    (m₁ m₂ : ↥G.edgeFinset → ℕ) {x y : V} (h : bufConn G Pin Pext m₂ x y) :
    bufConn G Pin Pext (pairSumE G (m₁, m₂)) x y := by
  refine currentConnected_mono G (fun e => ?_) h
  unfold ofEdgeFun restrictCur pairSumE
  split_ifs <;> simp

/-- **Deterministic crossing merge (P35-C15d, part c).** Let every vertex of `K` be joined to `c`
in the buffer part of `b₁` or of `b₂` (e.g. `K` = the vertices of a buffer crossing of `b₁` and
of one of `b₂` meeting at `c`). If every buffer crossing cluster of `b₁ + b₂` meets `K`, then
`b₁ + b₂` has no two disjoint buffer crossings. -/
theorem not_twoDisjointBufferCrossings_of_merge {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] (m₁ m₂ : ↥G.edgeFinset → ℕ) (c : V) (K : Set V)
    (hK : ∀ v ∈ K, bufConn G Pin Pext m₁ v c ∨ bufConn G Pin Pext m₂ v c)
    (hcov : ∀ a b, OnEdges G Pin a → OnEdges G Pext b →
      bufConn G Pin Pext (pairSumE G (m₁, m₂)) a b →
        ∃ v ∈ K, bufConn G Pin Pext (pairSumE G (m₁, m₂)) a v) :
    ¬ TwoDisjointBufferCrossings G Pin Pext (pairSumE G (m₁, m₂)) := by
  rintro ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, h₁, h₂, h₁₂⟩
  have toC : ∀ a b, OnEdges G Pin a → OnEdges G Pext b →
      bufConn G Pin Pext (pairSumE G (m₁, m₂)) a b →
        bufConn G Pin Pext (pairSumE G (m₁, m₂)) a c := by
    intro a b ha hb hab
    obtain ⟨v, hv, hav⟩ := hcov a b ha hb hab
    have hvc : bufConn G Pin Pext (pairSumE G (m₁, m₂)) v c :=
      (hK v hv).elim (bufConn_pairSumE_left G m₁ m₂) (bufConn_pairSumE_right G m₁ m₂)
    exact SimpleGraph.Reachable.trans hav hvc
  exact h₁₂ (SimpleGraph.Reachable.trans (toC a₁ b₁ ha₁ hb₁ h₁)
    (SimpleGraph.Reachable.symm (toC a₂ b₂ ha₂ hb₂ h₂)))

/-! ## C. Union bound for double-current events -/

open Classical in
/-- **Union bound.** `Z^{A,B}[∃ i ∈ F, P_i] ≤ Σ_{i ∈ F} Z^{A,B}[P_i]` (ferromagnetic). -/
theorem dce_exists_le_sum {ι : Type*} {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (F : Finset ι)
    (P : ι → Current V → Prop) :
    doubleCurrentEventSum G β J A B (fun m => ∃ i ∈ F, P i m) ≤
      ∑ i ∈ F, doubleCurrentEventSum G β J A B (P i) := by
  have h := Summable.tsum_finsetSum (s := F) fun i _ =>
    summable_doubleCurrentEvent G β J A B (P i)
  unfold doubleCurrentEventSum
  rw [← h]
  refine (summable_doubleCurrentEvent G β J A B (fun m => ∃ i ∈ F, P i m)).tsum_le_tsum
    (fun pq => ?_) (summable_sum fun i _ => summable_doubleCurrentEvent G β J A B (P i))
  rw [← Finset.mul_sum]
  have hs0 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = A then
        weight G β J (ofEdgeFun G pq.1) else 0) *
      (if Sharpness.sources G (ofEdgeFun G pq.2) = B then
        weight G β J (ofEdgeFun G pq.2) else 0) := by
    refine mul_nonneg ?_ ?_ <;>
      (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ hs0
  by_cases hp : ∃ i ∈ F, P i (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  · obtain ⟨i, hi, hPi⟩ := hp
    rw [ite_eq_left ⟨i, hi, hPi⟩]
    have hle := Finset.single_le_sum
      (f := fun i => if P i (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) hi
    simp only [hPi, ite_true] at hle
    exact hle
  · rw [ite_eq_right hp]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

end CrossingMerge

/-! ## D. The 4D sourceless annulus crossing -/

section AnnulusCrossing

/-- The sphere `S(u, r) = {a ∈ B_n : ‖a - u‖_∞ = r}`. -/
noncomputable def box4Sphere (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter fun a => supDist u.1 a.1 = r

/-- `#S(u, r) ≤ 216 r³` for `r ≥ 1` (#128). -/
lemma card_box4Sphere_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) {r : ℕ} (hr : 1 ≤ r) :
    ((box4Sphere n u r).card : ℝ) ≤ 216 * (r : ℝ) ^ 3 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ((box4Sphere n u r).card : ℝ) ≤ 8 * (2 * (r : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_supDist_sphere_le n u.1 r
  have h3 : (2 * (r : ℝ) + 1) ^ 3 ≤ (3 * r) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  nlinarith

/-- Points of `S(u, r₁)` and `S(u, r₂)` are at sup-distance `≥ r₂ - r₁`. -/
lemma le_supDist_of_spheres {n : ℕ} {u a b : {v // v ∈ boxFinset 4 n}} {r₁ r₂ : ℕ}
    (ha : a ∈ box4Sphere n u r₁) (hb : b ∈ box4Sphere n u r₂) :
    r₂ ≤ r₁ + supDist a.1 b.1 := by
  have ha' := (Finset.mem_filter.1 ha).2
  have hb' := (Finset.mem_filter.1 hb).2
  have := supDist_le_add u.1 a.1 b.1
  omega

/-- `G_n(a, b)² ≤ (C / (r₂ - r₁)²)²` across the annulus. -/
lemma box4G_sq_le_of_spheres {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) {n : ℕ}
    {u a b : {v // v ∈ boxFinset 4 n}} {r₁ r₂ : ℕ} (h12 : r₁ < r₂)
    (ha : a ∈ box4Sphere n u r₁) (hb : b ∈ box4Sphere n u r₂) :
    box4G n a b ^ 2 ≤ (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2 := by
  have hd := le_supDist_of_spheres ha hb
  have hdR : (r₂ : ℝ) - r₁ ≤ supDist a.1 b.1 := by
    have : (r₂ : ℝ) ≤ r₁ + supDist a.1 b.1 := by exact_mod_cast hd
    linarith
  have hpos : (0 : ℝ) < (r₂ : ℝ) - r₁ := by
    have : (r₁ : ℝ) < r₂ := by exact_mod_cast h12
    linarith
  have hne : b ≠ a := by
    intro h
    rw [h, supDist_eq_zero_iff.2 rfl] at hd
    omega
  have hG := hIR n a b hne
  have hG' : box4G n a b ≤ C / ((r₂ : ℝ) - r₁) ^ 2 :=
    hG.trans (div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_left₀ hpos.le hdR 2))
  exact pow_le_pow_left₀ (box4G_nonneg n a b) hG' 2

open Classical in
/-- **4D sourceless annulus crossing (P35-C15d, part c).** For `1 ≤ r₁ < r₂`, any `C ≥ 0` with
the box infrared bound, every `n` and `u`:
`P_{B_n}^{∅,∅}[∃ a ∈ S(u, r₁), b ∈ S(u, r₂), a ↔ b] ≤ (216 r₁³)(216 r₂³)(C / (r₂ - r₁)²)²`. -/
theorem box4_sourceless_annulus_crossing_le {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) (n : ℕ)
    (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ < r₂) :
    doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ∅
        (fun m => ∃ a ∈ box4Sphere n u r₁, ∃ b ∈ box4Sphere n u r₂,
          CurrentConnected (graphS 4 (boxFinset 4 n)) m a b) /
      (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 ≤
    (216 * (r₁ : ℝ) ^ 3) * (216 * (r₂ : ℝ) ^ 3) * (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2 := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set Z0 := currentSum G (Ising.betaC 4) J ∅
  have hZ0 : 0 < Z0 := currentSum_empty_pos G (Ising.betaC 4) J
  set F1 := box4Sphere n u r₁
  set F2 := box4Sphere n u r₂
  set K := (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2
  have hK0 : 0 ≤ K := sq_nonneg _
  have hev : doubleCurrentEventSum G (Ising.betaC 4) J ∅ ∅
        (fun m => ∃ a ∈ F1, ∃ b ∈ F2, CurrentConnected G m a b) =
      doubleCurrentEventSum G (Ising.betaC 4) J ∅ ∅
        (fun m => ∃ p ∈ F1 ×ˢ F2, CurrentConnected G m p.1 p.2) :=
    dce_congr_ws G _ J ∅ ∅ fun m => by
      constructor
      · rintro ⟨a, ha, b, hb, h⟩
        exact ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, h⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, (Finset.mem_product.1 hp).2, h⟩
  have hsum : doubleCurrentEventSum G (Ising.betaC 4) J ∅ ∅
        (fun m => ∃ a ∈ F1, ∃ b ∈ F2, CurrentConnected G m a b) ≤
      ((F1.card : ℝ) * F2.card) * (Z0 ^ 2 * K) := by
    rw [hev]
    refine (dce_exists_le_sum G hβ hJ ∅ ∅ (F1 ×ˢ F2)
      (fun p m => CurrentConnected G m p.1 p.2)).trans ?_
    calc ∑ p ∈ F1 ×ˢ F2, doubleCurrentEventSum G (Ising.betaC 4) J ∅ ∅
          (fun m => CurrentConnected G m p.1 p.2)
        ≤ ∑ _p ∈ F1 ×ˢ F2, Z0 ^ 2 * K := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
          rw [dce_empty_conn_ws G (Ising.betaC 4) J p.1 p.2]
          exact mul_le_mul_of_nonneg_left (box4G_sq_le_of_spheres hC hIR h12 ha hb)
            (sq_nonneg _)
      _ = ((F1.card : ℝ) * F2.card) * (Z0 ^ 2 * K) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
          push_cast
          ring
  rw [div_le_iff₀ (by positivity)]
  have hc1 := card_box4Sphere_le n u h1
  have hc2 := card_box4Sphere_le n u (h1.trans h12.le)
  calc _ ≤ ((F1.card : ℝ) * F2.card) * (Z0 ^ 2 * K) := hsum
    _ ≤ ((216 * (r₁ : ℝ) ^ 3) * (216 * (r₂ : ℝ) ^ 3)) * (Z0 ^ 2 * K) := by
        gcongr
    _ = _ := by ring

open Classical in
/-- **At `r₂ = r₁⁴`: `O(1/r₁)`.** For `r₁ ≥ 2`, uniformly in `n` and `u`,
`P_{B_n}^{∅,∅}[S(u, r₁) ↔ S(u, r₁⁴)] ≤ 746496 C² / r₁` (`746496 = 216² · 16`). -/
theorem box4_sourceless_annulus_crossing_le_pow4 {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) (n : ℕ)
    (u : {v // v ∈ boxFinset 4 n}) {r₁ : ℕ} (h2 : 2 ≤ r₁) :
    doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ∅
        (fun m => ∃ a ∈ box4Sphere n u r₁, ∃ b ∈ box4Sphere n u (r₁ ^ 4),
          CurrentConnected (graphS 4 (boxFinset 4 n)) m a b) /
      (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 ≤
    746496 * C ^ 2 / r₁ := by
  have hlt : r₁ < r₁ ^ 4 := by
    calc r₁ = r₁ ^ 1 := (pow_one _).symm
      _ < r₁ ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  refine (box4_sourceless_annulus_crossing_le hC hIR n u (by omega) hlt).trans ?_
  set s : ℝ := (r₁ : ℝ) with hsdef
  have hs : (2 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast h2
  have hs0 : 0 < s := by linarith
  have hcast : ((r₁ ^ 4 : ℕ) : ℝ) = s ^ 4 := by push_cast; rfl
  rw [hcast]
  set D := s ^ 4 - s
  have h2D : s ^ 4 ≤ 2 * D := by
    have h8 : (8 : ℝ) ≤ s ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
    have : s ^ 4 - 2 * s = s * (s ^ 3 - 2) := by ring
    nlinarith
  have hDpos : 0 < D := by nlinarith
  have hD16 : s ^ 16 ≤ 16 * D ^ 4 := by
    calc s ^ 16 = (s ^ 4) ^ 4 := by ring
      _ ≤ (2 * D) ^ 4 := pow_le_pow_left₀ (by positivity) h2D 4
      _ = 16 * D ^ 4 := by ring
  have hratio : s ^ 16 / D ^ 4 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ hs0]
  calc _ = 46656 * C ^ 2 * (s ^ 16 / D ^ 4) := by
        field_simp
        ring
    _ ≤ 46656 * C ^ 2 * 16 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 746496 * C ^ 2 := by ring

open Classical in
/-- **0-Prop form with the constant of #25.** -/
theorem box4_sourceless_annulus_crossing_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ), 1 ≤ r₁ → r₁ < r₂ →
        doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ∅
            (fun m => ∃ a ∈ box4Sphere n u r₁, ∃ b ∈ box4Sphere n u r₂,
              CurrentConnected (graphS 4 (boxFinset 4 n)) m a b) /
          (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 ≤
        (216 * (r₁ : ℝ) ^ 3) * (216 * (r₂ : ℝ) ^ 3) * (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2) ∧
      (∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ : ℕ), 2 ≤ r₁ →
        doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ∅
            (fun m => ∃ a ∈ box4Sphere n u r₁, ∃ b ∈ box4Sphere n u (r₁ ^ 4),
              CurrentConnected (graphS 4 (boxFinset 4 n)) m a b) /
          (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 ≤
        746496 * C ^ 2 / r₁) := by
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  exact ⟨C, hC, fun n u _ _ h1 h12 => box4_sourceless_annulus_crossing_le hC.le hIR n u h1 h12,
    fun n u _ h2 => box4_sourceless_annulus_crossing_le_pow4 hC.le hIR n u h2⟩

end AnnulusCrossing

end Triviality
end Ising
end StatMech
