/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeMixing

/-!
# Ball merge pieces: Markov choice of the good exteriors and the global failure form (P35-C18c)

#152's named Prop `InfVol4BallMergePieces` asks, on every sub-annulus `[r_i, r_{i+1})` of a chosen
block, for a set `GoodExt` of exterior pairs `a` of the ball `B(u, r_{i+1})` such that, under the
interior pair weight `Z_a` left by `a`,

* the crossing clusters of the two interior currents meet: `c₁ Z_a ≤ Z_a[I] + ε₁ Z_a`;
* the three failure weights are small: `fail_a := Z_a[¬One₁] + Z_a[¬One₂] + Z_a[¬Cov] ≤ ε₂ Z_a`;
* the bad exteriors carry `≤ δ · Z^{xu,xu}[1]`.

This file splits it into one per-exterior statement and two **global** statements, and proves
the rest with no named Prop. The scales are generic (any `r : ℕ → ℕ → ℕ → ℕ`), so every result
applies to `adSubR` and to any `[t_i, t_i⁴)` family.

## A. The failure half is a global statement (0 Props)

`GoodExt a := MixGood a ∧ fail_a ≤ τ Z_a`. By Markov over the exterior pairs
(`tsum_markov_bad_le`) the second clause fails on weight `≤ (Σ_a w(a) fail_a) / τ`, so
`ballMergePieces_of_mixing_failureSum` gives `InfVol4BallMergePieces` with `ε₂ = τ` and
`δ = δ_mix + θ / τ` from

* `InfVol4BallInterMixing` (per exterior, intersection on a good set `MixGood`, bad weight
  `δ_mix`), and
* `InfVol4BallFailureSum` (`Σ_a w(a) fail_a ≤ θ Z^{xu,xu}[1]`).

Taking `τ = √θ` makes both `ε₂` and the failure part of `δ` equal to `√θ`.

## B. The global failure sum is a single-current and a pair statement (0 Props)

`tsum_extW_mul_inPair_fun_eq` (exact): `Σ_a w(a₁) w(a₂) Z_a[f(b)] = Z^{A,A}[g]` whenever
`g(a + b) = f(b)`. All three failure events read only the buffer, which lies inside the ball, so
(`ivBallFailSum_eq`)

`Σ_a w(a) fail_a = 2 Z^{xu}[TwoDisjointBufferCrossings] · Z^{xu}[1] + Z^{xu,xu}[¬Cov(n₁, n₂)]`.

`ballFailureSum_of_single_cover` turns the two named global Props `InfVol4SingleTwoCrossings`
(`P^{xu}[n has two disjoint crossings of the buffer of B(u, r_{i+1}) ∖ B(u, r_i)] ≤ θ₁`) and
`InfVol4PairCoverFailure` (`P^{xu,xu}[¬Cov] ≤ θ₂`) into `InfVol4BallFailureSum` with
`θ = 2θ₁ + θ₂`. Neither mentions an exterior pair.

## C. Headlines

* `ballMergePieces_of_mixing_single_cover`: `InfVol4BallMergePieces` from mixing + the two global
  Props, `ε₂ = τ`, `δ = δ_mix + (2θ₁ + θ₂) / τ`.
* `adc_4d_block_wick_two_branch_summed5_of_mixing`: #152's block-summed two-branch theorem with
  `InfVol4BallMergePieces` replaced by these three Props.
* Sanity: each Prop holds trivially at the constant `1` (`ballInterMixing_trivial`,
  `singleTwoCrossings_trivial`, `pairCoverFailure_trivial`); the content is decay.

## Brute force before Lean (P35-C18c handoff folder, `num/extweighted.py`)

Exact float64 enumeration on polar annuli (`L = 3, 4, 5`, `R = 2, 3`) with one exterior ring and
`x` on it, `β ∈ {0.3, 0.6, 0.9, 1.5}`: the split `Z^{xu} = Σ_S W(S) Z_in({u} ∪ S)` agrees with a
direct sum to `≤ 6e-13` relative; Markov's bound held on every `τ` tested; the decomposition of
#152 had 0 violations. The global failure `θ` falls from `0.13–0.98` at `R = 2` to `0.007–0.037`
at `R = 3`. The per-exterior intersection was bounded below uniformly in the exterior at `R = 3`
(`min_a P_a[I] ≥ 0.81`, so `δ_mix = 0` at `c₁ = 0.8`), but not at `L = 4, 5`, `R = 2`,
`β = 0.3` (`min ≈ 0.38`). Small graphs say nothing about `β_c(4)` asymptotics.

## What is not proved

`θ₁, θ₂ → 0` and the mixing bound at `β_c(4)`. `θ₁` splits as a sourceless crossing cluster
(`O(1/r_i)` by #145's `box4_sourceless_annulus_crossing_le_pow4`, after conditioning on the
`{x, u}` cluster) plus a double crossing of the `{x, u}` cluster itself; neither step is here.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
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

/-! ## A. Markov over exterior pairs (abstract) -/

section Markov

variable {ι Ω : Type*}

/-- **Markov over the exterior pairs.** For `X, S, F ≥ 0` with `X F` summable and `τ > 0`, the
`X S`-weight of `{F > τ S}` is at most `Σ X F / τ`. -/
theorem tsum_markov_bad_le {X S F : ι → ℝ} (hX : ∀ a, 0 ≤ X a) (hS : ∀ a, 0 ≤ S a)
    (hF : ∀ a, 0 ≤ F a) (hXF : Summable fun a => X a * F a) {τ : ℝ} (hτ : 0 < τ) :
    ∑' a, X a * (if F a ≤ τ * S a then 0 else 1) * S a ≤ (∑' a, X a * F a) / τ := by
  have hpt : ∀ a, X a * (if F a ≤ τ * S a then 0 else 1) * S a ≤ X a * F a / τ := by
    intro a
    split_ifs with h
    · rw [mul_zero, zero_mul]
      exact div_nonneg (mul_nonneg (hX a) (hF a)) hτ.le
    · rw [mul_one, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hX a)
      rw [le_div_iff₀ hτ]
      linarith [not_le.1 h]
  have hR : Summable fun a => X a * F a / τ := hXF.div_const τ
  have hL : Summable fun a => X a * (if F a ≤ τ * S a then 0 else 1) * S a :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (mul_nonneg (hX a) (by split_ifs <;> norm_num)) (hS a)) hpt hR
  calc _ ≤ ∑' a, X a * F a / τ := Summable.tsum_le_tsum hpt hL hR
    _ = _ := tsum_div_const

/-- The bad indicator of a conjunction is at most the sum of the bad indicators. -/
lemma ite_and_bad_le (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (0 : ℝ) else 1) ≤ (if p then 0 else 1) + (if q then 0 else 1) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- `0 ≤ Z[f] ≤ Z[1]` for `0 ≤ f ≤ 1`. -/
lemma wInt_le_one_of_unit {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    0 ≤ wInt w f ∧ wInt w f ≤ wInt w (fun _ => 1) := by
  have hs : Summable fun ω => w ω * f ω :=
    summable_mul_of_abs_le hw hw0 fun ω => by rw [abs_of_nonneg (hf0 ω)]; exact hf1 ω
  refine ⟨tsum_nonneg fun ω => mul_nonneg (hw0 ω) (hf0 ω), ?_⟩
  unfold wInt
  refine Summable.tsum_le_tsum (fun ω => mul_le_mul_of_nonneg_left (hf1 ω) (hw0 ω)) hs ?_
  simpa using hw

end Markov

/-! ## B. The exact exterior sum of an interior functional (any finite graph) -/

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Exact exterior sum of an interior functional.** If `g` is bounded, then
`Σ_a w(a₁) w(a₂) Z_a[b ↦ g(a + b)] = Z^{A,A}[g]`. -/
theorem tsum_extW_mul_inPair_fun_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A : Finset V)
    {g : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ} {C : ℝ} (hg : ∀ p, |g p| ≤ C) :
    ∑' a, extW G β J Q a * wInt (inPairW G β J Q A a)
        (fun b => g ((pairSplit G Q).symm (a, b))) = wInt (pairW G β J A A) g := by
  have hw := summable_pairW G β J A A
  have hw0 := pairW_nonneg G hβ hJ A A
  have hs : Summable fun p => pairW G β J A A p * g p := summable_mul_of_abs_le hw hw0 hg
  have hW : Summable ((fun p => pairW G β J A A p * g p) ∘ (pairSplit G Q).symm) :=
    ((pairSplit G Q).symm.summable_iff (f := fun p => pairW G β J A A p * g p)).2 hs
  have hfib : ∀ a, (∑' b, ((fun p => pairW G β J A A p * g p) ∘ (pairSplit G Q).symm) (a, b)) =
      extW G β J Q a * wInt (inPairW G β J Q A a)
        (fun b => g ((pairSplit G Q).symm (a, b))) := by
    intro a
    simp_rw [Function.comp_apply, pairW_pairSplit_symm]
    unfold wInt
    rw [← tsum_mul_left]
    exact tsum_congr fun b => by ring
  have h1 : wInt (pairW G β J A A) g = ∑' p, pairW G β J A A p * g p := rfl
  rw [h1, ← (pairSplit G Q).symm.tsum_eq (fun p => pairW G β J A A p * g p),
    show (∑' c, (fun p => pairW G β J A A p * g p) ((pairSplit G Q).symm c)) =
      ∑' c, ((fun p => pairW G β J A A p * g p) ∘ (pairSplit G Q).symm) c from rfl,
    hW.tsum_prod' fun a => hW.prod_factor a]
  exact tsum_congr fun a => (hfib a).symm

omit [DecidableEq V] in
/-- The first current of a split pair agrees with its interior part off `Q`. -/
lemma restrictCur_split_fst (Q : Sym2 V → Prop) [DecidablePred Q] (a : CurOn G Q × CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    restrictCur G (fun e => ¬ Q e) ((pairSplit G Q).symm (a, b)).1 =
      restrictCur G (fun e => ¬ Q e) b.1.1 := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  funext e
  rw [pairSplit_symm_apply]
  by_cases h : Q e.1
  · simp [restrictCur, h]
  · simp [restrictCur, h, a₁.2 e h]

omit [DecidableEq V] in
/-- The second current of a split pair agrees with its interior part off `Q`. -/
lemma restrictCur_split_snd (Q : Sym2 V → Prop) [DecidablePred Q] (a : CurOn G Q × CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    restrictCur G (fun e => ¬ Q e) ((pairSplit G Q).symm (a, b)).2 =
      restrictCur G (fun e => ¬ Q e) b.2.1 := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  funext e
  rw [pairSplit_symm_apply]
  by_cases h : Q e.1
  · simp [restrictCur, h]
  · simp [restrictCur, h, a₂.2 e h]

omit [DecidableEq V] in
/-- Agreement on `S` gives agreement on any `S' ⊆ S`. -/
lemma restrictCur_congr_of_sub {S S' : Sym2 V → Prop} {iS : DecidablePred S}
    {iS' : DecidablePred S'}
    (hS : ∀ e, S' e → S e) {m m' : ↥G.edgeFinset → ℕ}
    (h : restrictCur G S m = restrictCur G S m') : restrictCur G S' m = restrictCur G S' m' := by
  funext e
  have he := congrFun h e
  simp only [restrictCur] at he ⊢
  split_ifs with h1
  · rwa [ite_eq_left (hS _ h1), ite_eq_left (hS _ h1)] at he
  · rfl

/-- The cover event only reads the two currents and their sum on the buffer. -/
lemma bufCrossCover_congr {Pin Pext : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    {m₁ m₂ m₁' m₂' : ↥G.edgeFinset → ℕ}
    (h₁ : restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₁ =
      restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₁')
    (h₂ : restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₂ =
      restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m₂')
    (h₁₂ : restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) (pairSumE G (m₁, m₂)) =
      restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) (pairSumE G (m₁', m₂'))) :
    BufCrossCover G Pin Pext m₁ m₂ ↔ BufCrossCover G Pin Pext m₁' m₂' := by
  unfold BufCrossCover BufCrossVert
  simp only [bufConn, h₁, h₂, h₁₂]

end Split

/-! ## C. Named Props and the Markov choice of `GoodExt` -/

section Pieces

open Classical in
/-- The interior intersection weight `Z_a[BufCrossInter]` of the sub-annulus `[ρin, ρout)`. -/
noncomputable def ivBallInter (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) : ℝ :=
  wInt (ivBallW n x u ρout a) (fun b =>
    if BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 1 else 0)

open Classical in
/-- The interior failure weight `Z_a[¬One₁] + Z_a[¬One₂] + Z_a[¬Cov]` of `[ρin, ρout)`. -/
noncomputable def ivBallFail (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) : ℝ :=
  wInt (ivBallW n x u ρout a) (fun b =>
      if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
        (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 then 1 else 0) +
    wInt (ivBallW n x u ρout a) (fun b =>
      if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
        (fun e => ¬ ivInnerEdge n u ρout e) b.2.1 then 1 else 0) +
    wInt (ivBallW n x u ρout a) (fun b =>
      if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
        (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 0 else 1)

/-- The interior pair weight is summable with values in `[0, Z_a[1]]` for unit functionals. -/
lemma ivBallW_unit (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) (a : IvExtPair n u ρ)
    {f : _ → ℝ} (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    0 ≤ wInt (ivBallW n x u ρ a) f ∧
      wInt (ivBallW n x u ρ a) f ≤ wInt (ivBallW n x u ρ a) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  exact wInt_le_one_of_unit
    (summable_inPairW G (Ising.betaC 4) (unitEdgeCoupling G) (fun e => ¬ ivInnerEdge n u ρ e)
      (pairSrc x u) a)
    (inPairW_nonneg G betaC_four_pos.le hJ _ _ a) hf0 hf1

open Classical in
/-- `0 ≤ fail_a ≤ 3 Z_a[1]`. -/
lemma ivBallFail_bounds (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) :
    0 ≤ ivBallFail n x u ρin ρout a ∧
      ivBallFail n x u ρin ρout a ≤ 3 * wInt (ivBallW n x u ρout a) (fun _ => 1) := by
  have h1 := ivBallW_unit n x u ρout a (f := fun b =>
    if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have h2 := ivBallW_unit n x u ρout a (f := fun b =>
    if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.2.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have h3 := ivBallW_unit n x u ρout a (f := fun b =>
    if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 0 else 1)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  unfold ivBallFail
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- `Σ_a w(a) Z_a[1]` converges, and the exterior and interior weights are nonnegative. -/
lemma ivExtBall_basics (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) :
    (Summable fun a => ivExtW n u ρ a * wInt (ivBallW n x u ρ a) (fun _ => 1)) ∧
      (∀ a, 0 ≤ ivExtW n u ρ a) ∧ (∀ a, 0 ≤ wInt (ivBallW n x u ρ a) (fun _ => 1)) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine ⟨(tsum_extW_mul_inPair_eq G (Ising.betaC 4) (unitEdgeCoupling G)
      (fun e => ¬ ivInnerEdge n u ρ e) (pairSrc x u)).1,
    extW_nonneg G betaC_four_pos.le hJ _, fun a => ?_⟩
  exact (ivBallW_unit n x u ρ a (f := fun _ => 1) (fun _ => zero_le_one) fun _ => le_rfl).1

/-- `Σ_a w(a) fail_a` converges. -/
lemma summable_ivExt_fail (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    Summable fun a => ivExtW n u ρout a * ivBallFail n x u ρin ρout a := by
  obtain ⟨hs, hX, -⟩ := ivExtBall_basics n x u ρout
  refine Summable.of_nonneg_of_le
    (fun a => mul_nonneg (hX a) (ivBallFail_bounds n x u ρin ρout a).1) (fun a => ?_)
    (hs.mul_left 3)
  have := (ivBallFail_bounds n x u ρin ρout a).2
  calc ivExtW n u ρout a * ivBallFail n x u ρin ρout a
      ≤ ivExtW n u ρout a * (3 * wInt (ivBallW n x u ρout a) (fun _ => 1)) :=
        mul_le_mul_of_nonneg_left this (hX a)
    _ = _ := by ring

open Classical in
/-- **Named Prop (P35-C18c): per-exterior intersection (the mixing core).** On every chosen
block `j` and sub-annulus `i < M R` there is a set `MixGood` of exterior pairs of
`B(u, r_{i+1})` on which the crossing clusters of the two interior currents meet with weight
`≥ (c₁ - ε₁) Z_a`, and the other exterior pairs carry `≤ δ_mix · Z^{xu,xu}[1]`. -/
def InfVol4BallInterMixing (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₁ : ℝ) (ε₁ δm : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      ∃ MixGood : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, MixGood a →
          c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            ivBallInter n x u (r R j i) (r R j (i + 1)) a +
              ε₁ R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if MixGood a then 0 else 1) *
            wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
          δm R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

open Classical in
/-- **Named Prop (P35-C18c): the summed failure weight.**
`Σ_a w(a₁) w(a₂) fail_a ≤ θ · Z^{xu,xu}[1]` on every chosen block and sub-annulus. -/
def InfVol4BallFailureSum (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      ∑' a, ivExtW n u (r R j (i + 1)) a * ivBallFail n x u (r R j i) (r R j (i + 1)) a ≤
        θ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

open Classical in
/-- **The Markov choice of the good exteriors (P35-C18c, 0 Props).** With
`GoodExt a := MixGood a ∧ fail_a ≤ τ Z_a`, the mixing Prop and the summed failure bound give
#152's `InfVol4BallMergePieces` with `ε₂ = τ` and `δ = δ_mix + θ / τ`. -/
theorem ballMergePieces_of_mixing_failureSum {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm θ τ : ℕ → ℕ → ℝ}
    (hτ : ∀ R i, 0 < τ R i) (hmix : InfVol4BallInterMixing T ρout M r c₁ ε₁ δm)
    (hfail : InfVol4BallFailureSum T ρout M r θ) :
    InfVol4BallMergePieces T ρout M r c₁ (fun R i => δm R i + θ R i / τ R i) ε₁ τ := by
  filter_upwards [hmix, hfail] with R hmR hfR
  filter_upwards [hmR, hfR] with n hmn hfn j hj u x hux i hi
  set ρ := r R j (i + 1)
  set ρi := r R j i
  obtain ⟨MixGood, hMG, hMB⟩ := hmn j hj u x hux i hi
  have hF := hfn j hj u x hux i hi
  refine ⟨fun a => MixGood a ∧
    ivBallFail n x u ρi ρ a ≤ τ R i * wInt (ivBallW n x u ρ a) (fun _ => 1),
    fun a ha => ⟨hMG a ha.1, ha.2⟩, ?_⟩
  obtain ⟨hs, hX, hS⟩ := ivExtBall_basics n x u ρ
  set Z := wInt (ivSingleW n x u) (fun _ => 1)
  have hmk := tsum_markov_bad_le hX hS (fun a => (ivBallFail_bounds n x u ρi ρ a).1)
    (summable_ivExt_fail n x u ρi ρ) (hτ R i)
  have hbnd : ∀ (P : IvExtPair n u ρ → Prop) [DecidablePred P],
      Summable fun a => ivExtW n u ρ a * (if P a then 0 else 1) *
        wInt (ivBallW n x u ρ a) (fun _ => 1) := fun P _ =>
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (mul_nonneg (hX a) (by split_ifs <;> norm_num)) (hS a))
      (fun a => by
        have h01 : (if P a then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
        calc ivExtW n u ρ a * (if P a then 0 else 1) * wInt (ivBallW n x u ρ a) (fun _ => 1)
            ≤ ivExtW n u ρ a * 1 * wInt (ivBallW n x u ρ a) (fun _ => 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h01 (hX a)) (hS a)
          _ = _ := by ring) hs
  have hpt : ∀ a, ivExtW n u ρ a * (if MixGood a ∧
        ivBallFail n x u ρi ρ a ≤ τ R i * wInt (ivBallW n x u ρ a) (fun _ => 1) then 0 else 1) *
        wInt (ivBallW n x u ρ a) (fun _ => 1) ≤
      ivExtW n u ρ a * (if MixGood a then 0 else 1) * wInt (ivBallW n x u ρ a) (fun _ => 1) +
        ivExtW n u ρ a * (if ivBallFail n x u ρi ρ a ≤
          τ R i * wInt (ivBallW n x u ρ a) (fun _ => 1) then 0 else 1) *
          wInt (ivBallW n x u ρ a) (fun _ => 1) := by
    intro a
    have h := ite_and_bad_le (MixGood a)
      (ivBallFail n x u ρi ρ a ≤ τ R i * wInt (ivBallW n x u ρ a) (fun _ => 1))
    have hXS := mul_nonneg (hX a) (hS a)
    nlinarith
  have hsum := Summable.tsum_le_tsum hpt (hbnd _) ((hbnd _).add (hbnd _))
  rw [(hbnd _).tsum_add (hbnd _)] at hsum
  have hθ : (∑' a, ivExtW n u ρ a * ivBallFail n x u ρi ρ a) / τ R i ≤ θ R i / τ R i * Z ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hF (hτ R i).le
  have hfin := hsum.trans ((add_le_add hMB (hmk.trans hθ)).trans
    (le_of_eq (show δm R i * Z ^ 2 + θ R i / τ R i * Z ^ 2 =
      (δm R i + θ R i / τ R i) * Z ^ 2 by ring)))
  convert hfin using 1
  exact tsum_congr fun a => by congr

open Classical in
/-- **Sanity:** the mixing Prop holds with `δ_mix = 1` (`MixGood = ∅`). -/
theorem ballInterMixing_trivial (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₁ : ℝ) (ε₁ : ℕ → ℕ → ℝ) :
    InfVol4BallInterMixing T ρout M r c₁ ε₁ fun _ _ => 1 := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ i _ => ?_
  refine ⟨fun _ => False, fun a ha => ha.elim, ?_⟩
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  obtain ⟨-, heq⟩ := tsum_extW_mul_inPair_eq G (Ising.betaC 4) (unitEdgeCoupling G)
    (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) (pairSrc x u)
  have hZ := wInt_ivPairW_one n x u
  simp only [ite_false, mul_one, one_mul]
  exact le_of_eq (heq.trans hZ)

end Pieces

/-! ## D. The global form of the failure sum -/

section Global

open Classical in
/-- **Named Prop (P35-C18c): single-current two crossings.** Under `Z^{xu}`, the weight of
"two disjoint crossings of the buffer of `B(u, r_{i+1}) ∖ B(u, r_i)`" is `≤ θ₁ Z^{xu}[1]`. -/
def InfVol4SingleTwoCrossings (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ₁ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      wInt (ivSingleW n x u) (fun m =>
          if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) m then 1 else 0) ≤
        θ₁ R i * wInt (ivSingleW n x u) (fun _ => 1)

open Classical in
/-- **Named Prop (P35-C18c): pair cover failure.** Under `Z^{xu,xu}`, the weight of "some buffer
crossing cluster of `n₁ + n₂` misses every crossing cluster of `n₁` and of `n₂`" is
`≤ θ₂ Z^{xu,xu}[1]`. -/
def InfVol4PairCoverFailure (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ₂ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      wInt (ivPairW n x u) (fun p =>
          if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) p.1 p.2 then 0 else 1) ≤
        θ₂ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

open Classical in
/-- **Exact global form of the failure sum (0 Props).**
`Σ_a w(a) fail_a = 2 Z^{xu}[two crossings] Z^{xu}[1] + Z^{xu,xu}[¬Cov]`. -/
theorem ivBallFailSum_eq (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    ∑' a, ivExtW n u ρout a * ivBallFail n x u ρin ρout a =
      2 * (wInt (ivSingleW n x u) (fun m =>
          if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
            (fun e => ¬ ivInnerEdge n u ρout e) m then 1 else 0) *
          wInt (ivSingleW n x u) (fun _ => 1)) +
        wInt (ivPairW n x u) (fun p =>
          if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
            (fun e => ¬ ivInnerEdge n u ρout e) p.1 p.2 then 0 else 1) := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set Q : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u ρout e
  set Pin := ivInnerEdge n u ρin
  set A := pairSrc x u
  have hbuf : ∀ e, ¬ Pin e ∧ ¬ Q e → ¬ Q e := fun e h => h.2
  -- the three interior events, read on the full pair
  have hT1 : ∀ a b, TwoDisjointBufferCrossings G Pin Q ((pairSplit G Q).symm (a, b)).1 ↔
      TwoDisjointBufferCrossings G Pin Q b.1.1 :=
    fun a b => twoCross_congr G hbuf (restrictCur_split_fst G Q a b)
  have hT2 : ∀ a b, TwoDisjointBufferCrossings G Pin Q ((pairSplit G Q).symm (a, b)).2 ↔
      TwoDisjointBufferCrossings G Pin Q b.2.1 :=
    fun a b => twoCross_congr G hbuf (restrictCur_split_snd G Q a b)
  have hCv : ∀ a b, BufCrossCover G Pin Q ((pairSplit G Q).symm (a, b)).1
      ((pairSplit G Q).symm (a, b)).2 ↔ BufCrossCover G Pin Q b.1.1 b.2.1 := by
    intro a b
    refine bufCrossCover_congr G (restrictCur_congr_of_sub G hbuf (restrictCur_split_fst G Q a b))
      (restrictCur_congr_of_sub G hbuf (restrictCur_split_snd G Q a b)) ?_
    exact restrictCur_congr_of_sub G hbuf (restrictCur_pairSumE_split_in G Q a b)
  have hu : ∀ (P : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) [DecidablePred P],
      ∀ p, |(if P p then (1 : ℝ) else 0)| ≤ 1 := fun P _ p => by split_ifs <;> norm_num
  have hu' : ∀ (P : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) [DecidablePred P],
      ∀ p, |(if P p then (0 : ℝ) else 1)| ≤ 1 := fun P _ p => by split_ifs <;> norm_num
  have e1 := tsum_extW_mul_inPair_fun_eq G hβ hJ Q A
    (g := fun p => if TwoDisjointBufferCrossings G Pin Q p.1 then 1 else 0) (hu _)
  have e2 := tsum_extW_mul_inPair_fun_eq G hβ hJ Q A
    (g := fun p => if TwoDisjointBufferCrossings G Pin Q p.2 then 1 else 0) (hu _)
  have e3 := tsum_extW_mul_inPair_fun_eq G hβ hJ Q A
    (g := fun p => if BufCrossCover G Pin Q p.1 p.2 then 0 else 1) (hu' _)
  simp only [hT1, hT2, hCv] at e1 e2 e3
  -- single-current factorization
  have hs := summable_singleW G (Ising.betaC 4) J A
  have h0 := singleW_nonneg G hβ hJ A
  have f1 : wInt (pairW G (Ising.betaC 4) J A A)
      (fun p => if TwoDisjointBufferCrossings G Pin Q p.1 then 1 else 0) =
      wInt (ivSingleW n x u) (fun m => if TwoDisjointBufferCrossings G Pin Q m then 1 else 0) *
        wInt (ivSingleW n x u) (fun _ => 1) := by
    rw [pairW_eq_prodW]
    have := wInt_prodW_mul hs hs h0 h0
      (f := fun m => if TwoDisjointBufferCrossings G Pin Q m then (1 : ℝ) else 0)
      (g := fun _ => (1 : ℝ)) (C := 1) (D := 1) (fun m => by split_ifs <;> norm_num)
      (fun _ => by norm_num)
    simpa using this
  have f2 : wInt (pairW G (Ising.betaC 4) J A A)
      (fun p => if TwoDisjointBufferCrossings G Pin Q p.2 then 1 else 0) =
      wInt (ivSingleW n x u) (fun m => if TwoDisjointBufferCrossings G Pin Q m then 1 else 0) *
        wInt (ivSingleW n x u) (fun _ => 1) := by
    rw [pairW_eq_prodW]
    have := wInt_prodW_mul hs hs h0 h0 (f := fun _ => (1 : ℝ))
      (g := fun m => if TwoDisjointBufferCrossings G Pin Q m then (1 : ℝ) else 0)
      (C := 1) (D := 1) (fun _ => by norm_num) (fun m => by split_ifs <;> norm_num)
    rw [mul_comm]
    simpa using this
  -- the sum splits into the three exterior sums
  obtain ⟨hsb, hX, -⟩ := ivExtBall_basics n x u ρout
  have hsum : ∀ (f : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e) → ℝ),
      (∀ b, 0 ≤ f b) → (∀ b, f b ≤ 1) →
      Summable fun a => ivExtW n u ρout a * wInt (ivBallW n x u ρout a) f := by
    intro f hf0 hf1
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hX a) (ivBallW_unit n x u ρout a hf0 hf1).1) (fun a => ?_) hsb
    exact mul_le_mul_of_nonneg_left (ivBallW_unit n x u ρout a hf0 hf1).2 (hX a)
  have s1 := hsum (fun b => if TwoDisjointBufferCrossings G Pin Q b.1.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have s2 := hsum (fun b => if TwoDisjointBufferCrossings G Pin Q b.2.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have s3 := hsum (fun b => if BufCrossCover G Pin Q b.1.1 b.2.1 then 0 else 1)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have hsplit : ∑' a, ivExtW n u ρout a * ivBallFail n x u ρin ρout a =
      (∑' a, ivExtW n u ρout a * wInt (ivBallW n x u ρout a)
          (fun b => if TwoDisjointBufferCrossings G Pin Q b.1.1 then 1 else 0)) +
        (∑' a, ivExtW n u ρout a * wInt (ivBallW n x u ρout a)
          (fun b => if TwoDisjointBufferCrossings G Pin Q b.2.1 then 1 else 0)) +
        ∑' a, ivExtW n u ρout a * wInt (ivBallW n x u ρout a)
          (fun b => if BufCrossCover G Pin Q b.1.1 b.2.1 then 0 else 1) := by
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3]
    refine tsum_congr fun a => ?_
    unfold ivBallFail
    ring
  rw [hsplit]
  change (∑' a, extW G (Ising.betaC 4) J Q a * wInt (inPairW G (Ising.betaC 4) J Q A a)
      (fun b => if TwoDisjointBufferCrossings G Pin Q b.1.1 then 1 else 0)) +
    (∑' a, extW G (Ising.betaC 4) J Q a * wInt (inPairW G (Ising.betaC 4) J Q A a)
      (fun b => if TwoDisjointBufferCrossings G Pin Q b.2.1 then 1 else 0)) +
    (∑' a, extW G (Ising.betaC 4) J Q a * wInt (inPairW G (Ising.betaC 4) J Q A a)
      (fun b => if BufCrossCover G Pin Q b.1.1 b.2.1 then 0 else 1)) = _
  rw [e1, e2, e3, f1, f2]
  ring

open Classical in
/-- **The global Props give the summed failure bound (0 Props)**, with `θ = 2θ₁ + θ₂`. -/
theorem ballFailureSum_of_single_cover {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {θ₁ θ₂ : ℕ → ℕ → ℝ}
    (h₁ : InfVol4SingleTwoCrossings T ρout M r θ₁) (h₂ : InfVol4PairCoverFailure T ρout M r θ₂) :
    InfVol4BallFailureSum T ρout M r fun R i => 2 * θ₁ R i + θ₂ R i := by
  filter_upwards [h₁, h₂] with R h₁R h₂R
  filter_upwards [h₁R, h₂R] with n h₁n h₂n j hj u x hux i hi
  rw [ivBallFailSum_eq]
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ0 : 0 ≤ wInt (ivSingleW n x u) (fun _ => 1) :=
    tsum_nonneg fun m =>
      mul_nonneg (singleW_nonneg G betaC_four_pos.le hJ (pairSrc x u) m) zero_le_one
  have a1 := mul_le_mul_of_nonneg_right (h₁n j hj u x hux i hi) hZ0
  have a2 := h₂n j hj u x hux i hi
  nlinarith

open Classical in
/-- **Sanity:** the single-current Prop holds with `θ₁ = 1`. -/
theorem singleTwoCrossings_trivial (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) : InfVol4SingleTwoCrossings T ρout M r fun _ _ => 1 := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ i _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  exact (wInt_le_one_of_unit (summable_singleW G _ _ _)
    (singleW_nonneg G betaC_four_pos.le hJ (pairSrc x u)) (fun m => by split_ifs <;> norm_num)
    (fun m => by split_ifs <;> norm_num)).2

open Classical in
/-- **Sanity:** the pair cover Prop holds with `θ₂ = 1`. -/
theorem pairCoverFailure_trivial (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) : InfVol4PairCoverFailure T ρout M r fun _ _ => 1 := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ i _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul, ← wInt_ivPairW_one]
  exact (wInt_le_one_of_unit (summable_pairW G _ _ _ _)
    (pairW_nonneg G betaC_four_pos.le hJ _ _) (fun p => by split_ifs <;> norm_num)
    (fun p => by split_ifs <;> norm_num)).2

open Classical in
/-- **Ball merge pieces from mixing and the two global Props (P35-C18c headline, 0 Props
beyond the three named inputs).** `ε₂ = τ` and `δ = δ_mix + (2θ₁ + θ₂) / τ`. -/
theorem ballMergePieces_of_mixing_single_cover {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm θ₁ θ₂ τ : ℕ → ℕ → ℝ}
    (hτ : ∀ R i, 0 < τ R i) (hmix : InfVol4BallInterMixing T ρout M r c₁ ε₁ δm)
    (h₁ : InfVol4SingleTwoCrossings T ρout M r θ₁) (h₂ : InfVol4PairCoverFailure T ρout M r θ₂) :
    InfVol4BallMergePieces T ρout M r c₁
      (fun R i => δm R i + (2 * θ₁ R i + θ₂ R i) / τ R i) ε₁ τ :=
  ballMergePieces_of_mixing_failureSum hτ hmix (ballFailureSum_of_single_cover h₁ h₂)

end Global

/-! ## E. The block-summed two-branch theorem from the three inputs -/

section Headline

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Two-branch block-summed theorem from mixing and the global failure Props (P35-C18c).**
#152's `adc_4d_block_wick_two_branch_summed5_of_mergePieces` with `InfVol4BallMergePieces`
replaced by `InfVol4BallInterMixing`, `InfVol4SingleTwoCrossings` and `InfVol4PairCoverFailure`
on `T_adapt`'s nested sub-annuli, for any positive Markov level `τ`. -/
theorem adc_4d_block_wick_two_branch_summed5_of_mixing
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δm ε₁ θ₁ θ₂ τ : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hθ₁ : ∀ R i, 0 ≤ θ₁ R i) (hθ₂ : ∀ R i, 0 ≤ θ₂ R i) (hτ : ∀ R i, 0 < τ R i)
    (hsumt : Tendsto (fun R => ∑ i ∈ range (adSubM R),
      (c₁ * (δm R i + (2 * θ₁ R i + θ₂ R i) / τ R i) + (ε₁ R i + τ R i))) atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hmix : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ ε₁ δm)
    (h₁ : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleTwoCrossings adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) θ₁)
    (h₂ : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4PairCoverFailure adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) θ₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_two_branch_summed5_of_mergePieces hc hC hc₁ hc₁₁ hηL hηU hη' hηLt hηUt
    hη't (fun R i => δm R i + (2 * θ₁ R i + θ₂ R i) / τ R i) ε₁ τ
    (fun R i => add_nonneg (hδm R i)
      (div_nonneg (add_nonneg (mul_nonneg zero_le_two (hθ₁ R i)) (hθ₂ R i)) (hτ R i).le))
    hε₁ (fun R i => (hτ R i).le) hsumt hlow hup hbad
    fun hS => ballMergePieces_of_mixing_single_cover hτ (hmix hS) (h₁ hS) (h₂ hS)

end Headline

end Triviality
end Ising
end StatMech
