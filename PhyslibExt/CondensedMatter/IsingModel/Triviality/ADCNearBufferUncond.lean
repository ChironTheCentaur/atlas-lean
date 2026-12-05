/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCleanBlockBufferElim
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower

/-!
# Near-source two disjoint buffer crossings, unconditional (P35-C13a)

#137 (`ADCCleanBlockBufferElim`) removed #125's source buffer weight from #134's headline and left
one new Prop for a source `x ∈ B_{2R}` **near** the centre `u` (`‖x - u‖_∞ < rlo`):
`InfVol4NearBufferTwoDisjointCrossings`, the weight of two disjoint crossings of the buffer
`[ρin, ρout)` by the summed double current with sources `({x, u}, {x, u})`. This file proves it
with **no hypothesis** on #134's growing-exponent blocks.

## 1. Two switchings, no new cluster factorization (finite graphs, proved)

`(xu, xu)` sources switch to sourceless currents with `x ↔ u` (`wInt_pairW_srcSq_eq`, #125's
`wInt_pairW_switch` with `A = ∅`). So no `(B, B)`-source version of #128's gated switching is
needed:

* `wInt_pairW_srcSq_conn_le`: `Z^{xu,xu}[u ↔ b] = Z^{∅,∅}[u ↔ b, x ↔ u] ≤ Z^{∅,∅}[x ↔ b]
  = Z_{xb}²`.
* `wInt_pairW_srcSq_disjoint_le`: `Z^{xu,xu}[a ↔ b, a ↮ u] = Z^{∅,∅}[u ↔ x, a ↔ b, a ↮ u]
  ≤ ⟨σ_a σ_b⟩² Z_{xu}²`: #128's `wInt_pairW_disjointCrossing_le` with sources `pairSrc u u = ∅`.

## 2. A crossing passes through both spheres (proved)

A nearest-neighbour step changes `‖· - u‖_∞` by at most one (`supDist_le_of_adj_nb`), so a
connection from radius `≤ r` to radius `≥ r` meets the sphere of radius `r`
(`exists_supDist_eq_of_connected`). The first crossing `a₁ ↔ b₁` (`‖a₁ - u‖ < ρin`,
`‖b₁ - u‖ ≥ ρout`) then gives `a` on the sphere `ρin` and `b` on the sphere `ρout - 1` with
`a₁ ↔ a`, `a₁ ↔ b`. If `u ↔ a₁` then `u ↔ b`; otherwise `a ↔ b` and `a ↮ u`. So
(`wInt_nearCross_le`)

  `Z^{xu,xu}[two crossings] ≤ Σ_b Z_{xb}² + Σ_{a,b} ⟨σ_a σ_b⟩² Z_{xu}²`.

## 3. Bounds (proved)

* Upper: #25's `ising4d_critical_box_pointwise_ir`, `⟨σ_a σ_b⟩_{B_n} ≤ C / ‖a - b‖_∞²` uniformly
  in `n`, and spheres `#S_r ≤ 8 (2r + 1)³` (#128).
* Lower: #138's `freeCorr_box_ge_uniform` (`½ Φ ≤ ⟨·⟩_{B_n}` eventually in `n` on `B_{3R}`),
  #135's `freePhysTwoPoint4_axis_four_le` and #126's `critical_ising_axis_ge_pow` give
  `⟨σ_x σ_u⟩_{B_n} ≥ ½ c₄ / (4 rlo)³`.
* The two terms are `≤ 2²⁴ (C / c₄)² rlo⁶ / ρout ≤ 2²⁴ (C / c₄)² / rlo` (`ρout ≥ rlo¹⁶`, `m ≥ 4`)
  and `≤ glueConst · C² / ρin` (#128's `glueFactor_le`, `ρout ≥ ρin⁴`). The planner's estimates
  `rlo⁶ / ρout` and `ρin³ / ρout` are what the proof uses (checked).

## 4. Headlines (proved)

`infVol4NearBufferTwoDisjointCrossings_uncond`: the Prop holds on #134's blocks with
`ε' R = K · 2^{-⌊J/2⌋} → 0`. `adc_4d_infinite_volume_block_wick_of_growingExponent_nearUncond`
is #137's two-crossings headline without the near-source hypothesis.

## What stays open

#137's other Props: the wide moment ratio on good points, the bad-source weight, and #130's far
two disjoint buffer crossings (`InfVol4BufferTwoDisjointCrossings`).

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Finite graphs: `(xu, xu)` sources by switching -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `(xu, xu)` sources are sourceless currents conditioned on `x ↔ u`:
`Z^{xu,xu}[P] = Z^{∅,∅}[P, x ↔ u]`. -/
lemma wInt_pairW_srcSq_eq (β : ℝ) (J : Sym2 V → ℝ) (x u : V) (P : (Sym2 V → ℕ) → Prop) :
    wInt (pairW G β J (pairSrc x u) (pairSrc x u))
        (fun p => if P (pairSum G p) then 1 else 0) =
      wInt (pairW G β J ∅ ∅)
        (fun p => if P (pairSum G p) ∧ CurrentConnected G (pairSum G p) x u then 1 else 0) := by
  have h := wInt_pairW_switch G β J ∅ x u P
  have he : (∅ : Finset V) ∆ pairSrc x u = pairSrc x u := by
    ext z; simp [Finset.mem_symmDiff]
  rw [he] at h
  exact h.symm

/-- Pointwise equal integrands have equal integrals. -/
lemma wInt_congr_fun {Ω : Type*} (w : Ω → ℝ) {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) :
    wInt w f = wInt w g := by
  unfold wInt
  exact tsum_congr fun ω => by rw [h ω]

/-- Indicators of equivalent events agree, whatever the decidability instances. -/
lemma ite_one_zero_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} (h : P ↔ Q) :
    @ite ℝ P dP 1 0 = @ite ℝ Q dQ 1 0 := by
  by_cases hp : P
  · simp [hp, h.1 hp]
  · simp [hp, mt h.2 hp]

open Classical in
/-- **Centre reaches `b` (P35-C13a).** `Z^{xu,xu}[u ↔ b] ≤ Z_{xb}²`. -/
lemma wInt_pairW_srcSq_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u b : V) :
    wInt (pairW G β J (pairSrc x u) (pairSrc x u))
        (fun p => if CurrentConnected G (pairSum G p) u b then 1 else 0) ≤
      currentSum G β J (pairSrc x b) ^ 2 := by
  have h1 := wInt_pairW_srcSq_eq G β J x u (fun f => CurrentConnected G f u b)
  have h2 := wInt_pairW_srcSq_eq G β J x b (fun _ => True)
  beta_reduce at h1 h2
  have h2' : wInt (pairW G β J (pairSrc x b) (pairSrc x b)) (fun _ => 1) =
      wInt (pairW G β J ∅ ∅) (fun p => if CurrentConnected G (pairSum G p) x b then 1 else 0) :=
    (wInt_congr_fun _ fun _ => by simp).trans
      (h2.trans (wInt_congr_fun _ fun _ => by
        exact ite_one_zero_congr ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩))
  have hw0 := pairW_nonneg G hβ hJ (∅ : Finset V) ∅
  have hws := summable_pairW G β J (∅ : Finset V) ∅
  calc _ = wInt (pairW G β J ∅ ∅) (fun p => if CurrentConnected G (pairSum G p) u b ∧
        CurrentConnected G (pairSum G p) x u then 1 else 0) :=
        (wInt_congr_fun _ fun _ => by exact ite_one_zero_congr Iff.rfl).trans
          (h1.trans (wInt_congr_fun _ fun _ => by exact ite_one_zero_congr Iff.rfl))
    _ ≤ wInt (pairW G β J ∅ ∅)
        (fun p => if CurrentConnected G (pairSum G p) x b then 1 else 0) := by
        refine wInt_mono hw0 (summable_mul_of_abs_le hws hw0 fun _ => abs_ite_one_zero_le _)
          (summable_mul_of_abs_le hws hw0 fun _ => abs_ite_one_zero_le _) fun p => ?_
        by_cases h : CurrentConnected G (pairSum G p) u b ∧
            CurrentConnected G (pairSum G p) x u
        · simp [h.1, h.2, CurrentConnected.trans G h.2 h.1]
        · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
    _ = wInt (pairW G β J (pairSrc x b) (pairSrc x b)) (fun _ => 1) := h2'.symm
    _ = currentSum G β J (pairSrc x b) ^ 2 := by rw [wInt_pairW_one G hβ hJ, sq]

open Classical in
/-- **A crossing that misses the centre (P35-C13a).** For `a ≠ b`:
`Z^{xu,xu}[a ↔ b, a ↮ u] ≤ ⟨σ_a σ_b⟩² Z_{xu}²` (#128 with sources `pairSrc u u = ∅`). -/
lemma wInt_pairW_srcSq_disjoint_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (x u a b : V) (hab : a ≠ b) :
    wInt (pairW G β J (pairSrc x u) (pairSrc x u))
        (fun p => if CurrentConnected G (pairSum G p) a b ∧
          ¬ CurrentConnected G (pairSum G p) u a then 1 else 0) ≤
      expectationJ G β J {a, b} ^ 2 * currentSum G β J (pairSrc x u) ^ 2 := by
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  have huu : pairSrc u u = (∅ : Finset V) := by simp [pairSrc]
  have h1 := wInt_pairW_srcSq_eq G β J x u
    (fun f => CurrentConnected G f a b ∧ ¬ CurrentConnected G f u a)
  have h2 := wInt_pairW_srcSq_eq G β J x u (fun _ => True)
  beta_reduce at h1 h2
  have hcr := wInt_pairW_disjointCrossing_le G β J hβ hJ u u x a b hab
  rw [huu] at hcr
  have e2 : wInt (pairW G β J ∅ ∅)
      (fun p => if CurrentConnected G (pairSum G p) u x then 1 else 0) =
      currentSum G β J (pairSrc x u) ^ 2 := by
    have h2' : wInt (pairW G β J (pairSrc x u) (pairSrc x u)) (fun _ => 1) =
        wInt (pairW G β J ∅ ∅)
          (fun p => if CurrentConnected G (pairSum G p) x u then 1 else 0) :=
      (wInt_congr_fun _ fun _ => by simp).trans
        (h2.trans (wInt_congr_fun _ fun _ => by
        exact ite_one_zero_congr ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩))
    rw [sq, ← wInt_pairW_one G hβ hJ', h2']
    exact wInt_congr_fun _ fun _ => by
      exact ite_one_zero_congr ⟨CurrentConnected.symm G, CurrentConnected.symm G⟩
  calc _ = wInt (pairW G β J ∅ ∅) (fun p => if (CurrentConnected G (pairSum G p) a b ∧
        ¬ CurrentConnected G (pairSum G p) u a) ∧ CurrentConnected G (pairSum G p) x u
        then 1 else 0) := (wInt_congr_fun _ fun _ => by exact ite_one_zero_congr Iff.rfl).trans
          (h1.trans (wInt_congr_fun _ fun _ => by exact ite_one_zero_congr Iff.rfl))
    _ = wInt (pairW G β J ∅ ∅) (fun p => if CurrentConnected G (pairSum G p) u x ∧
        (CurrentConnected G (pairSum G p) a b ∧ ¬ CurrentConnected G (pairSum G p) u a)
        then 1 else 0) :=
        wInt_congr_fun _ fun p => ite_one_zero_congr
          ⟨fun h => ⟨CurrentConnected.symm G h.2, h.1⟩, fun h => ⟨h.2, CurrentConnected.symm G h.1⟩⟩
    _ ≤ expectationJ G β J {a, b} ^ 2 * wInt (pairW G β J ∅ ∅)
        (fun p => if CurrentConnected G (pairSum G p) u x then 1 else 0) :=
        (wInt_congr_fun _ fun _ => by exact ite_one_zero_congr Iff.rfl).trans_le
          (hcr.trans_eq (congrArg _ (wInt_congr_fun _ fun _ => by
            exact ite_one_zero_congr Iff.rfl)))
    _ = _ := by rw [e2]

end FiniteGraph

/-! ## B. A crossing passes through every intermediate sphere -/

section Geometry

/-- A nearest-neighbour step moves `‖· - u‖_∞` by at most one. -/
lemma supDist_le_of_adj_nb {n : ℕ} (u : Site 4) {a b : {v // v ∈ boxFinset 4 n}}
    (h : (graphS 4 (boxFinset 4 n)).Adj a b) : supDist u b.1 ≤ supDist u a.1 + 1 := by
  refine (supDist_le_add u a.1 b.1).trans (Nat.add_le_add_left ?_ _)
  have hs : (∑ i, (a.1 i - b.1 i).natAbs) = 1 := h
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  calc (b.1 i - a.1 i).natAbs = (a.1 i - b.1 i).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    _ ≤ ∑ i, (a.1 i - b.1 i).natAbs :=
        Finset.single_le_sum (f := fun i => (a.1 i - b.1 i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
    _ = 1 := hs

/-- **Discrete intermediate values.** If `c ↔ d` in a current of `B_n`,
`‖c - u‖_∞ ≤ r ≤ ‖d - u‖_∞`, then some `v` with `c ↔ v` has `‖v - u‖_∞ = r`. -/
theorem exists_supDist_eq_of_connected {n : ℕ} (m : Current {v // v ∈ boxFinset 4 n})
    (u : Site 4) {c d : {v // v ∈ boxFinset 4 n}}
    (hcd : CurrentConnected (graphS 4 (boxFinset 4 n)) m c d) {r : ℕ}
    (hc : supDist u c.1 ≤ r) (hd : r ≤ supDist u d.1) :
    ∃ v, CurrentConnected (graphS 4 (boxFinset 4 n)) m c v ∧ supDist u v.1 = r := by
  obtain ⟨p⟩ : (currentSubgraph (graphS 4 (boxFinset 4 n)) m).Reachable c d := hcd
  revert hc
  induction p with
  | nil => exact fun hc => ⟨_, CurrentConnected.refl _ m _, le_antisymm hc hd⟩
  | @cons c c' d h p ih =>
    intro hc
    by_cases hcr : supDist u c.1 = r
    · exact ⟨c, CurrentConnected.refl _ m c, hcr⟩
    · have hc' : supDist u c'.1 ≤ r := (supDist_le_of_adj_nb u h.1).trans (by omega)
      obtain ⟨v, hv, hvr⟩ := ih hd hc'
      exact ⟨v, (SimpleGraph.Adj.reachable h).trans hv, hvr⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Restricting a current to some edges lowers it. -/
lemma ofEdgeFun_restrictCur_le (P : Sym2 V → Prop) [DecidablePred P]
    (m : ↥G.edgeFinset → ℕ) (e : Sym2 V) :
    ofEdgeFun G (restrictCur G P m) e ≤ ofEdgeFun G m e := by
  unfold ofEdgeFun restrictCur
  split_ifs <;> simp

/-- A buffer connection of the summed current is a connection of the summed current. -/
lemma currentConnected_of_bufConn (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) {a b : V}
    (h : bufConn G Pin Pext (pairSumE G p) a b) : CurrentConnected G (pairSum G p) a b :=
  currentConnected_mono G (fun e => (ofEdgeFun_restrictCur_le G _ _ e).trans
    (congrFun (ofEdgeFun_pairSumE G p) e).le) h

end Geometry

/-! ## C. The union bound in `B_n` -/

section Box

open Classical in
/-- **Union bound (P35-C13a).** With `S₁` the sphere of radius `ρin` and `S₂` the sphere of
radius `ρout - 1` about `u`:
`Z^{xu,xu}[two crossings] ≤ Σ_{b ∈ S₂} Z_{xb}² + Σ_{(a,b) ∈ S₁ × S₂} ⟨σ_a σ_b⟩² Z_{xu}²`. -/
theorem wInt_nearCross_le (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) {ρin ρout : ℕ}
    (hρ : ρin + 1 < ρout) :
    wInt (pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc x u))
        (fun p => if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n))
            (ivInnerEdge n u ρin) (ivOuterEdge n u ρout)
            (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      ∑ b ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun c => supDist u.1 c.1 + 1 = ρout),
          currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x b) ^ 2 +
        ∑ ab ∈ ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
            (fun a => supDist u.1 a.1 = ρin)) ×ˢ
            ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
              (fun c => supDist u.1 c.1 + 1 = ρout)),
          expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) {ab.1, ab.2} ^ 2 *
            currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) ^ 2 := by
  set G := graphS 4 (boxFinset 4 n)
  set β := Ising.betaC 4
  set J := unitEdgeCoupling G
  have hβ : 0 ≤ β := betaC_four_pos.le
  have hJ : ∀ e, 0 ≤ J e := unitEdgeCoupling_nonneg G
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => hJ e
  set w := pairW G β J (pairSrc x u) (pairSrc x u)
  have hw0 : ∀ p, 0 ≤ w p := pairW_nonneg G hβ hJ' _ _
  have hws : Summable w := summable_pairW G β J _ _
  set S₁ := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    fun a => supDist u.1 a.1 = ρin
  set S₂ := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    fun c => supDist u.1 c.1 + 1 = ρout
  let A : {v // v ∈ boxFinset 4 n} → _ → ℝ := fun b p =>
    if CurrentConnected G (pairSum G p) u b then 1 else 0
  let B : {v // v ∈ boxFinset 4 n} × {v // v ∈ boxFinset 4 n} → _ → ℝ := fun ab p =>
    if CurrentConnected G (pairSum G p) ab.1 ab.2 ∧
      ¬ CurrentConnected G (pairSum G p) u ab.1 then 1 else 0
  have hA : ∀ b p, 0 ≤ A b p ∧ A b p ≤ 1 := fun b p => by
    simp only [A]; split_ifs <;> norm_num
  have hB : ∀ ab p, 0 ≤ B ab p ∧ B ab p ≤ 1 := fun ab p => by
    simp only [B]; split_ifs <;> norm_num
  have sA : ∀ b, Summable fun p => w p * A b p := fun b =>
    summable_mul_of_abs_le hws hw0 fun p => abs_le_of_nonneg_le (hA b p).1 (hA b p).2
  have sB : ∀ ab, Summable fun p => w p * B ab p := fun ab =>
    summable_mul_of_abs_le hws hw0 fun p => abs_le_of_nonneg_le (hB ab p).1 (hB ab p).2
  have sSA : Summable fun p => w p * ∑ b ∈ S₂, A b p := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun b _ => sA b
  have sSB : Summable fun p => w p * ∑ ab ∈ S₁ ×ˢ S₂, B ab p := by
    simp_rw [Finset.mul_sum]; exact summable_sum fun ab _ => sB ab
  have sL : Summable fun p => w p * (if TwoDisjointBufferCrossings G (ivInnerEdge n u ρin)
      (ivOuterEdge n u ρout) (pairSumE G p) then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hws hw0 fun _ => abs_ite_one_zero_le _
  have hcover : ∀ p, (if TwoDisjointBufferCrossings G (ivInnerEdge n u ρin)
      (ivOuterEdge n u ρout) (pairSumE G p) then (1 : ℝ) else 0) ≤
      ∑ b ∈ S₂, A b p + ∑ ab ∈ S₁ ×ˢ S₂, B ab p := by
    intro p
    have hnA : 0 ≤ ∑ b ∈ S₂, A b p := Finset.sum_nonneg fun b _ => (hA b p).1
    have hnB : 0 ≤ ∑ ab ∈ S₁ ×ˢ S₂, B ab p := Finset.sum_nonneg fun ab _ => (hB ab p).1
    split_ifs with hE
    · obtain ⟨a₁, -, b₁, -, ha₁, -, hb₁, -, hc₁, -, -⟩ := hE
      have hra : supDist u.1 a₁.1 < ρin := by
        obtain ⟨e, -, hP, hv⟩ := ha₁
        exact hP a₁ hv
      have hrb : ρout ≤ supDist u.1 b₁.1 := by
        obtain ⟨e, -, hP, hv⟩ := hb₁
        exact hP b₁ hv
      have hab₁ := currentConnected_of_bufConn G _ _ p hc₁
      obtain ⟨b, hb, hbr⟩ := exists_supDist_eq_of_connected (pairSum G p) u.1 hab₁
        (r := ρout - 1) (by omega) (by omega)
      obtain ⟨a, ha, har⟩ := exists_supDist_eq_of_connected (pairSum G p) u.1 hab₁
        (r := ρin) (by omega) (by omega)
      have hbS : b ∈ S₂ := by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      by_cases hu : CurrentConnected G (pairSum G p) u a₁
      · have h1 : A b p = 1 := by
          simp only [A]
          exact ite_eq_left_iff.2 fun h => absurd (CurrentConnected.trans G hu hb) h
        have : 1 ≤ ∑ b ∈ S₂, A b p := h1 ▸ Finset.single_le_sum (fun b _ => (hA b p).1) hbS
        linarith
      · have habS : (a, b) ∈ S₁ ×ˢ S₂ := by
          simp only [S₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨har, by simpa [S₂] using hbS⟩
        have h1 : B (a, b) p = 1 := by
          simp only [B]
          exact ite_eq_left_iff.2 fun h => absurd
            ⟨CurrentConnected.trans G (CurrentConnected.symm G ha) hb,
              fun h => hu (CurrentConnected.trans G h (CurrentConnected.symm G ha))⟩ h
        have : 1 ≤ ∑ ab ∈ S₁ ×ˢ S₂, B ab p :=
          h1 ▸ Finset.single_le_sum (fun ab _ => (hB ab p).1) habS
        linarith
    · linarith
  calc wInt w (fun p => if TwoDisjointBufferCrossings G (ivInnerEdge n u ρin)
        (ivOuterEdge n u ρout) (pairSumE G p) then 1 else 0)
      ≤ wInt w (fun p => ∑ b ∈ S₂, A b p + ∑ ab ∈ S₁ ×ˢ S₂, B ab p) :=
        wInt_mono hw0 sL (by simp_rw [mul_add]; exact sSA.add sSB) hcover
    _ = ∑ b ∈ S₂, wInt w (A b) + ∑ ab ∈ S₁ ×ˢ S₂, wInt w (B ab) := by
        rw [wInt_add_eq sSA sSB, wInt_finsetSum _ _ fun b _ => sA b,
          wInt_finsetSum _ _ fun ab _ => sB ab]
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum fun b _ => ?_) (Finset.sum_le_sum fun ab hab => ?_)
        · exact wInt_pairW_srcSq_conn_le G hβ hJ' x u b
        · simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and] at hab
          have hne : ab.1 ≠ ab.2 := fun h => by rw [h] at hab; omega
          exact wInt_pairW_srcSq_disjoint_le G hβ hJ x u ab.1 ab.2 hne

open Classical in
/-- **The near-crossing weight relative to `Z_{xu}²`.** If `⟨σ_x σ_u⟩ ≥ ℓ ≥ 0`, `⟨σ_x σ_b⟩ ≤ E_A` on
the outer sphere, `⟨σ_a σ_b⟩ ≤ E_B` on sphere pairs, `#S₂ E_A² ≤ K_A ℓ²` and
`#S₁ #S₂ E_B² ≤ K_B` (`K_A ≥ 0`), then `Z^{xu,xu}[two crossings] ≤ (K_A + K_B) Z_{xu}²`. -/
theorem wInt_nearCross_le_mul (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) {ρin ρout : ℕ}
    (hρ : ρin + 1 < ρout) {ℓ EA EB KA KB : ℝ} (hℓ : 0 ≤ ℓ) (hKA0 : 0 ≤ KA)
    (hlow : ℓ ≤ expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u))
    (hA : ∀ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = ρout →
      expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x b) ≤ EA)
    (hB : ∀ a b : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = ρin →
      supDist u.1 b.1 + 1 = ρout →
      expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) {a, b} ≤ EB)
    (hKA : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun c => supDist u.1 c.1 + 1 = ρout).card : ℝ) * EA ^ 2 ≤ KA * ℓ ^ 2)
    (hKB : ((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun a => supDist u.1 a.1 = ρin).card *
      ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun c => supDist u.1 c.1 + 1 = ρout).card : ℕ) : ℝ) * EB ^ 2 ≤ KB) :
    wInt (pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc x u))
        (fun p => if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n))
            (ivInnerEdge n u ρin) (ivOuterEdge n u ρout)
            (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      (KA + KB) * wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := by
  set G := graphS 4 (boxFinset 4 n)
  set β := Ising.betaC 4
  set J := unitEdgeCoupling G
  have hβ : 0 ≤ β := betaC_four_pos.le
  have hJ : ∀ e, 0 ≤ J e := unitEdgeCoupling_nonneg G
  refine (wInt_nearCross_le n x u hρ).trans ?_
  change _ ≤ (KA + KB) * wInt (singleW G β J (pairSrc x u)) (fun _ => 1) ^ 2
  rw [wInt_singleW_one]
  set S₁ := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    fun a => supDist u.1 a.1 = ρin
  set S₂ := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    fun c => supDist u.1 c.1 + 1 = ρout
  set Z0 := currentSum G β J ∅
  set Zxu := currentSum G β J (pairSrc x u)
  have hZ0 : 0 ≤ Z0 ^ 2 := sq_nonneg _
  have hZxu : Zxu = expectationJ G β J (pairSrc x u) * Z0 :=
    currentSum_eq_expectationJ_mul G β J _
  have hexu : ℓ ^ 2 ≤ expectationJ G β J (pairSrc x u) ^ 2 := pow_le_pow_left₀ hℓ hlow 2
  have hsumA : ∑ b ∈ S₂, currentSum G β J (pairSrc x b) ^ 2 ≤ KA * Zxu ^ 2 := by
    have hterm : ∀ b ∈ S₂, currentSum G β J (pairSrc x b) ^ 2 ≤ EA ^ 2 * Z0 ^ 2 := by
      intro b hb
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [currentSum_eq_expectationJ_mul G β J (pairSrc x b), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Ising.acr_expectationJ_nonneg G β J hβ hJ _) (hA b hb) 2) hZ0
    calc ∑ b ∈ S₂, currentSum G β J (pairSrc x b) ^ 2 ≤ ∑ _b ∈ S₂, EA ^ 2 * Z0 ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (S₂.card : ℝ) * EA ^ 2 * Z0 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ KA * ℓ ^ 2 * Z0 ^ 2 := mul_le_mul_of_nonneg_right hKA hZ0
      _ ≤ KA * Zxu ^ 2 := by
          rw [hZxu, mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexu hZ0) hKA0
  have hsumB : ∑ ab ∈ S₁ ×ˢ S₂, expectationJ G β J {ab.1, ab.2} ^ 2 * Zxu ^ 2 ≤
      KB * Zxu ^ 2 := by
    have hZ : 0 ≤ Zxu ^ 2 := sq_nonneg _
    calc ∑ ab ∈ S₁ ×ˢ S₂, expectationJ G β J {ab.1, ab.2} ^ 2 * Zxu ^ 2
        ≤ ∑ _ab ∈ S₁ ×ˢ S₂, EB ^ 2 * Zxu ^ 2 := by
          refine Finset.sum_le_sum fun ab hab => ?_
          simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and] at hab
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (Ising.acr_expectationJ_nonneg G β J hβ hJ _) (hB ab.1 ab.2 hab.1 hab.2) 2) hZ
      _ = (((S₁.card * S₂.card : ℕ)) : ℝ) * EB ^ 2 * Zxu ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product]; ring
      _ ≤ KB * Zxu ^ 2 := mul_le_mul_of_nonneg_right hKB hZ
  linarith

end Box

/-! ## D. Numerical factors and the block geometry -/

section Numerics

/-- The constant of the centre term, `2²⁴ C² / c²`. -/
noncomputable def nearConstA (C c : ℝ) : ℝ := 2 ^ 24 * C ^ 2 / c ^ 2

lemma nearConstA_nonneg (C c : ℝ) : 0 ≤ nearConstA C c := by
  unfold nearConstA; positivity

/-- **Centre-term factor (P35-C13a).** For `4 ≤ r`, `r⁷ ≤ s` and `c > 0`:
`8 (2(s - 1) + 1)³ (C / (s - 1 - r)²)² ≤ (2²⁴ C² / (c² r)) · (½ c / (4r)³)²`. Both sides are
compared with `1024 C² / s ≤ 1024 C² / r⁷`. -/
theorem nearFactor_le {C c r s : ℝ} (hc : 0 < c) (hr : 4 ≤ r) (hs : r ^ 7 ≤ s) :
    8 * (2 * (s - 1) + 1) ^ 3 * (C / (s - 1 - r) ^ 2) ^ 2 ≤
      nearConstA C c / r * (1 / 2 * (c / (4 * r) ^ 3)) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have h6 : (4 : ℝ) ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) hr 6
  have hr7 : 4 ^ 6 * r ≤ r ^ 7 := by
    calc 4 ^ 6 * r ≤ r ^ 6 * r := mul_le_mul_of_nonneg_right h6 hr0.le
      _ = r ^ 7 := by ring
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hd : s / 2 ≤ s - 1 - r := by linarith
  have hd0 : 0 < s / 2 := by positivity
  have h1 : 0 ≤ 2 * (s - 1) + 1 := by linarith
  have hA : (2 * (s - 1) + 1) ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ h1 (by linarith) 3
  have hB : (C / (s - 1 - r) ^ 2) ^ 2 ≤ (C / (s / 2) ^ 2) ^ 2 := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) (pow_le_pow_left₀ hd0.le hd _)
  have hmid : 8 * (2 * s) ^ 3 * (C / (s / 2) ^ 2) ^ 2 = 1024 * C ^ 2 / s := by
    field_simp; ring
  have hR : nearConstA C c / r * (1 / 2 * (c / (4 * r) ^ 3)) ^ 2 = 1024 * C ^ 2 / r ^ 7 := by
    unfold nearConstA; field_simp; ring
  have hfin : 1024 * C ^ 2 / s ≤ 1024 * C ^ 2 / r ^ 7 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hs
  calc _ ≤ 8 * (2 * s) ^ 3 * (C / (s / 2) ^ 2) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB (sq_nonneg _) (by positivity)
    _ = _ := hmid
    _ ≤ _ := hfin
    _ = _ := hR.symm

/-- On geometric block `j` with `m ≥ 4`: `4 ≤ rlo ≤ ρin`, `4 ≤ ρin`, `ρin + 1 < ρout`,
`ρin⁴ ≤ ρout` and `rlo⁷ ≤ ρout`. -/
lemma ivGeo_near_gaps {m : ℕ} (hm : 4 ≤ m) (j : ℕ) :
    4 ≤ ivGeoLo m j ∧ ivGeoLo m j ≤ ivGeoHi m j ∧ 4 ≤ ivGeoHi m j ∧
      ivGeoHi m j + 1 < ivGeoOut m j ∧ ivGeoHi m j ^ 4 ≤ ivGeoOut m j ∧
      ivGeoLo m j ^ 7 ≤ ivGeoOut m j := by
  obtain ⟨hgap, hpow⟩ := ivGeo_shell_gap hm j
  have h4 := four_le_ivGeoLo (by omega : 1 ≤ m) j
  have hHO : ivGeoHi m j ^ 4 ≤ ivGeoOut m j := by
    rw [← ivGeoHi_pow m j]; exact Nat.pow_le_pow_right (by omega) hm
  have hH4 : 4 ≤ ivGeoHi m j := by omega
  refine ⟨h4, by omega, hH4, ?_, hHO, ?_⟩
  · have : ivGeoHi m j * 4 ≤ ivGeoHi m j ^ 4 := by
      calc ivGeoHi m j * 4 ≤ ivGeoHi m j * ivGeoHi m j ^ 3 :=
            Nat.mul_le_mul_left _ (hH4.trans (Nat.le_self_pow (by norm_num) _))
        _ = ivGeoHi m j ^ 4 := by ring
    omega
  · calc ivGeoLo m j ^ 7 ≤ ivGeoLo m j ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = (ivGeoLo m j ^ 4) ^ 4 := by ring
      _ ≤ ivGeoHi m j ^ 4 := Nat.pow_le_pow_left hpow 4
      _ ≤ _ := hHO

end Numerics

/-! ## E. Two-point bounds in `B_n` -/

section TwoPoint

/-- **Interior lower bound (P35-C13a, step 1).** If `½ Φ ≤ ⟨·⟩_{B_n}` on `B_M` (#138's
`freeCorr_box_ge_uniform`), `x, u ∈ B_M` and `‖x - u‖_∞ ≤ k` with `k ≥ 1`, then
`⟨σ_x σ_u⟩_{B_n} ≥ ½ c₄ / (4k)³` (#135's `freePhysTwoPoint4_axis_four_le`, #126's
`critical_ising_axis_ge_pow`). -/
theorem expectationJ_pair_ge_axis {n M k : ℕ} (hk : 1 ≤ k)
    (hbox : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ boxFinset 4 M → b.1 ∈ boxFinset 4 M →
      1 / 2 * freePhysTwoPoint 4 (Ising.betaC 4) (b.1 - a.1) ≤
        freeCorr 4 (Ising.betaC 4) (boxFinset 4 n) a b)
    (x u : {v // v ∈ boxFinset 4 n}) (hx : x.1 ∈ boxFinset 4 M) (hu : u.1 ∈ boxFinset 4 M)
    (hux : supDist u.1 x.1 ≤ k) :
    1 / 2 * (criticalAxisConst 4 / (4 * (k : ℝ)) ^ 3) ≤
      expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) := by
  have h1 := hbox x u hx hu
  have hz : ∀ i, |(u.1 - x.1) i| ≤ (k : ℤ) := by
    intro i
    have hi : (x.1 i - u.1 i).natAbs ≤ supDist u.1 x.1 :=
      Finset.le_sup (f := fun i => (x.1 i - u.1 i).natAbs) (Finset.mem_univ i)
    rw [Pi.sub_apply, abs_sub_comm, Int.abs_eq_natAbs]
    exact_mod_cast hi.trans hux
  have h2 := freePhysTwoPoint4_axis_four_le betaC_four_pos.le (u.1 - x.1) hz
  have h3 := critical_ising_axis_ge_pow (d := 4) (by norm_num) (n := 4 * k) (by omega) 0
  have he : expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) =
      freeCorr 4 (Ising.betaC 4) (boxFinset 4 n) x u :=
    twoPt_graphS_unitEdge_eq_freeCorr 4 (boxFinset 4 n) _ x u
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h1
  refine le_trans ?_ h2
  have hax : axisPoint (0 : Fin 4) (4 * k) = Pi.single 0 (((4 * k : ℕ)) : ℤ) := rfl
  rw [hax]
  refine le_trans (le_of_eq ?_) h3
  push_cast
  norm_num

/-- **Infrared upper bound off the sphere centre (#25).** `⟨σ_x σ_b⟩_{B_n} ≤ C / k²` for
`0 < k ≤ ‖x - b‖_∞`. -/
theorem expectationJ_le_of_supDist {C : ℝ} (hC : 0 ≤ C)
    (hIR : ∀ (S : Finset (Site 4)) (x u : {v // v ∈ S}), u ≠ x →
      twoPt (graphS 4 S) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 S)) x u ≤
        C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2)
    (n : ℕ) (x b : {v // v ∈ boxFinset 4 n}) (hbx : b ≠ x) {k : ℕ} (hk : 0 < k)
    (hkd : k ≤ supDist x.1 b.1) :
    expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x b) ≤ C / (k : ℝ) ^ 2 := by
  have h := hIR (boxFinset 4 n) x b hbx
  unfold twoPt at h
  refine h.trans ?_
  change C / ((supDist x.1 b.1 : ℕ) : ℝ) ^ 2 ≤ _
  have hpos : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left hC (pow_pos hpos 2)
    (pow_le_pow_left₀ hpos.le (by exact_mod_cast hkd) 2)

end TwoPoint

/-! ## F. The near-source Prop on #134's blocks, and the headline -/

section InfiniteVolume

/-- **P35-C13a: near-source two disjoint buffer crossings, no hypothesis.** On #134's
growing-exponent trimmed blocks (`L R = ⌊R^{1/4}⌋`, `m(R) = max 4 ⌊log₂ ⌊log₄ L⌋⌋`), #137's
`InfVol4NearBufferTwoDisjointCrossings` holds with `ε' R = K · 2^{-⌊J(R)/2⌋} → 0`, where
`K = 2²⁴ (C / c₄)² + glueConst · C²`. -/
theorem infVol4NearBufferTwoDisjointCrossings_uncond :
    ∃ ε : ℕ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (nhds 0) ∧
      InfVol4NearBufferTwoDisjointCrossings
        (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
        (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
        (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
        (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε := by
  classical
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  have hca : 0 < criticalAxisConst 4 := criticalAxisConst_pos (by norm_num)
  have hglue0 : 0 ≤ glueConst * C ^ 2 := by unfold glueConst; positivity
  set K := nearConstA C (criticalAxisConst 4) + glueConst * C ^ 2 with hKdef
  have hK0 : 0 ≤ K := add_nonneg (nearConstA_nonneg _ _) hglue0
  refine ⟨fun R => K * (1 / 2) ^ (ivGeoJ (ivGrowM (Nat.sqrt (Nat.sqrt R)))
      (Nat.sqrt (Nat.sqrt R)) / 2), fun R => mul_nonneg hK0 (by positivity),
    tendsto_glue_error (tendsto_ivGeoJ_half_grow hL), ?_⟩
  filter_upwards [hL.eventually_ge_atTop 4] with R hR4
  filter_upwards [freeCorr_box_ge_uniform (d := 4) betaC_four_pos.le (c := 1 / 2)
    (by norm_num) (3 * R)] with n hn j hj u x hxR hux
  set L := Nat.sqrt (Nat.sqrt R) with hLdef
  set m := ivGrowM L with hmdef
  have hm : 4 ≤ m := four_le_ivGrowM L
  obtain ⟨h4, hLH, hH4, hHO1, hHO, hLO⟩ := ivGeo_near_gaps hm j
  set r := ivGeoLo m j with hrdef
  set ρ := ivGeoHi m j with hρdef
  set s := ivGeoOut m j with hsdef
  -- the block lies inside `B_R`
  have hsL : s ≤ L :=
    (Nat.le_self_pow (by positivity) s).trans (ivGeoOut_pow_le_grow hR4 hj)
  have hLR : L ≤ R := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have hrR : r ≤ R := by omega
  have hxM : x.1 ∈ boxFinset 4 (3 * R) := boxFinset_mono (by omega) hxR
  have huM : u.1 ∈ boxFinset 4 (3 * R) := by
    simp only [mem_boxFinset, mem_box] at hxR ⊢
    intro i
    have hi : (x.1 i - u.1 i).natAbs ≤ supDist u.1 x.1 :=
      Finset.le_sup (f := fun i => (x.1 i - u.1 i).natAbs) (Finset.mem_univ i)
    have hsub := Int.natAbs_sub_le (x.1 i) (x.1 i - u.1 i)
    rw [sub_sub_cancel] at hsub
    have := hxR i
    omega
  -- the lower bound `⟨σ_x σ_u⟩ ≥ ½ c₄ / (4 rlo)³`
  have hlow := expectationJ_pair_ge_axis (k := r) (by omega) hn x u hxM huM hux.le
  -- the two upper bounds
  have hA : ∀ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = s →
      expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x b) ≤
        C / ((s - 1 - r : ℕ) : ℝ) ^ 2 := by
    intro b hb
    have htri := supDist_le_add u.1 x.1 b.1
    have hbx : b ≠ x := fun h => by rw [h] at hb; omega
    exact expectationJ_le_of_supDist hC.le hIR n x b hbx (by omega) (by omega)
  have hB := fun a b (ha : supDist u.1 a.1 = ρ) (hb : supDist u.1 b.1 + 1 = s) =>
    expectationJ_sphere_pair_le hC.le hIR n u a b hHO1 ha hb
  -- the counting factors
  have hS₁ := card_supDist_sphere_le n u.1 ρ
  have hS₂ : ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = s).card ≤ 8 * (2 * (s - 1) + 1) ^ 3 := by
    rw [Finset.filter_congr (q := fun c => supDist u.1 c.1 = s - 1) fun c _ => by omega]
    exact card_supDist_sphere_le n u.1 (s - 1)
  have hcastA : ((s - 1 - r : ℕ) : ℝ) = (s : ℝ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hcastB : ((s - 1 - ρ : ℕ) : ℝ) = (s : ℝ) - 1 - ρ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hcast₂ : (((s - 1 : ℕ) : ℝ)) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast h4
  have hρ4 : (4 : ℝ) ≤ ρ := by exact_mod_cast hH4
  have hr7 : (r : ℝ) ^ 7 ≤ s := by exact_mod_cast hLO
  have hρs : (ρ : ℝ) ^ 4 ≤ s := by exact_mod_cast hHO
  have hS₂R : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = s).card : ℝ) ≤ 8 * (2 * ((s : ℝ) - 1) + 1) ^ 3 := by
    rw [← hcast₂]; exact_mod_cast hS₂
  have hKA : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = s).card : ℝ) * (C / ((s - 1 - r : ℕ) : ℝ) ^ 2) ^ 2 ≤
      nearConstA C (criticalAxisConst 4) / r *
        (1 / 2 * (criticalAxisConst 4 / (4 * (r : ℝ)) ^ 3)) ^ 2 := by
    rw [hcastA]
    exact (mul_le_mul_of_nonneg_right hS₂R (sq_nonneg _)).trans (nearFactor_le hca hr4 hr7)
  have hKB : ((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun a => supDist u.1 a.1 = ρ).card *
      ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun c => supDist u.1 c.1 + 1 = s).card : ℕ) : ℝ) *
      (C / ((s - 1 - ρ : ℕ) : ℝ) ^ 2) ^ 2 ≤ glueConst * C ^ 2 / ρ := by
    have hcard : (((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun a => supDist u.1 a.1 = ρ).card *
        ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          fun c => supDist u.1 c.1 + 1 = s).card : ℕ) : ℝ)) ≤
        8 * (2 * (ρ : ℝ) + 1) ^ 3 * (8 * (2 * ((s : ℝ) - 1) + 1) ^ 3) := by
      rw [← hcast₂]
      exact_mod_cast Nat.mul_le_mul hS₁ hS₂
    have hfac := glueFactor_le (C := C) hρ4 hρs
    rw [hcastB]
    have hE0 : 0 ≤ (C / ((s : ℝ) - 1 - ρ) ^ 2) ^ 2 := sq_nonneg _
    have hP0 : 0 ≤ 8 * (2 * (ρ : ℝ) + 1) ^ 3 * (8 * (2 * ((s : ℝ) - 1) + 1) ^ 3) := by
      have : (0 : ℝ) ≤ 2 * ((s : ℝ) - 1) + 1 := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
        linarith
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard hE0, mul_nonneg hP0 hE0]
  have hmain := wInt_nearCross_le_mul n x u hHO1 (by positivity)
    (div_nonneg (nearConstA_nonneg _ _) (Nat.cast_nonneg r)) hlow hA hB hKA hKB
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  -- `A / rlo + B / ρin ≤ (A + B) / rlo ≤ K 2^{-t}`
  have ht : ivGeoJ m L / 2 ≤ j := ivGeoIndexTrim_ge hj
  have h2r : (2 : ℝ) ^ (ivGeoJ m L / 2) ≤ r := by
    have := two_pow_mul_le_ivGeoLo (by omega : 2 ≤ m) ht
    have h1 : 2 ^ (ivGeoJ m L / 2) ≤ r :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) this
    exact_mod_cast h1
  have hr0 : (0 : ℝ) < r := by linarith
  have hrρ : (r : ℝ) ≤ ρ := by exact_mod_cast hLH
  have hinv : (1 : ℝ) / r ≤ (1 / 2) ^ (ivGeoJ m L / 2) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h2r
  have hB' : glueConst * C ^ 2 / ρ ≤ glueConst * C ^ 2 / r :=
    div_le_div_of_nonneg_left hglue0 hr0 hrρ
  have e1 : nearConstA C (criticalAxisConst 4) / r =
      nearConstA C (criticalAxisConst 4) * (1 / r) := by ring
  have e2 : glueConst * C ^ 2 / r = glueConst * C ^ 2 * (1 / r) := by ring
  calc nearConstA C (criticalAxisConst 4) / r + glueConst * C ^ 2 / ρ
      ≤ K * (1 / r) := by rw [hKdef, add_mul]; linarith
    _ ≤ K * (1 / 2) ^ (ivGeoJ m L / 2) := mul_le_mul_of_nonneg_left hinv hK0

/-- **Headline (P35-C13a):** #137's two-crossings headline on #134's growing-exponent blocks
with the near-source Prop discharged. The wide moment ratio on good points (`η → 0`), the
bad-source weight (`η' → 0`) and #130's far two disjoint buffer crossings (`ε → 0`) give the 4D
block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_of_growingExponent_nearUncond
    {Good : IvGoodPoint} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η' ε : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R)
    (hηt : Tendsto η atTop (nhds 0)) (hη't : Tendsto η' atTop (nhds 0))
    (hεt : Tendsto ε atTop (nhds 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hcross : InfVol4BufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨ε', hε', hε't, hnear⟩ := infVol4NearBufferTwoDisjointCrossings_uncond
  exact adc_4d_infinite_volume_block_wick_of_growingExponent_clean_twoCrossings hc₀ hc₁ hη hη'
    hε hε' hηt hη't hεt hε't hon hbad hcross hnear

end InfiniteVolume

end Triviality
end Ising
end StatMech
