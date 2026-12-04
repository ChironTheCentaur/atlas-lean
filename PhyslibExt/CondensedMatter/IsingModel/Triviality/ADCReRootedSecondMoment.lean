/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusHitDeficit

/-!
# Re-rooted annulus moments: the upper and lower halves of the moment ratio (P35-C4b)

PR #111 (`ADCAnnulusHitDeficit`) left the named Prop `InfVol4ReRootedAnnulusMomentRatio L S c₀ η`:
the `Z_u[1]`-weight of the points `u` where `c₀ Z_u[1] Z_u[N_k²] ≤ Z_u[N_k]²` (with
`Z_u[N_k²] > 0`) fails is at most `η R · Z[#(C₁ ∩ C₂)]`. Here `Z_u` is the four-current weight
restricted to `{u ∈ C₁ ∩ C₂}` and `N_k = #(A_k(u) ∩ C₁ ∩ C₂)`.

This file splits that Prop into its two halves, in the normalisation `E_u = Z_u / Z_u[1]`:

* **upper half** `E_u[N_k²] ≤ K` (a second-moment upper bound), and
* **lower half** `E_u[N_k] ≥ c` (a first-moment lower bound, ADC §6's core),

each with its own summed bad weight, and proves that together they give #111's Prop with
`c₀ = c² / K` and `η = η_up + η_low`.

## Proved without hypotheses

* `momentRatioBad_le_upper_add_lower` (any `Ω`): for `c, K > 0` and bounded `X ≥ 0`, the
  moment-ratio failure weight at `c₀ = c² / K` is at most the sum of the upper and lower failure
  weights. The positivity `Z_u[N²] > 0` that #111 needs comes from Paley–Zygmund.
* `doubleCurrentEventSum_reRoot₂` (finite graphs): ADC's re-rooting by switching for two targets,
  `Z^{B,∅}[x ↔ u, x ↔ v, x ↔ v'] = Z^{B ∆ {x,u}, {x,u}}[x ↔ v, x ↔ v']`: `u` becomes a source.
* `wInt_reRootedWeight_card_reRoot`, `wInt_reRootedWeight_cardSq_reRoot` (finite graphs): the
  re-rooted first and second moments as sums of single double-current connection sums in which
  `u` is a source of both currents, the form the three-vertex diagram is read off from:
  `Z_u[N_A²] = Σ_{v, v' ∈ A} Z^{x₁x₂ ∆ x₁u, x₁u}[x₁ ↔ v, v'] · Z^{x₃x₄ ∆ x₃u, x₃u}[x₃ ↔ v, v']`.
* `wInt_reRootedWeight_card_le_cardSq`: `Z_u[N_A] ≤ Z_u[N_A²]` (`N_A` is a count), so the upper
  half also bounds the first moment, `E_u[N_k] ≤ K`.

## Named Props and headline

* `InfVol4ReRootedSecondMomentUpper L S K η` (upper half; `η ≡ 1` proved).
* `InfVol4ReRootedFirstMomentLower L S c η` (lower half; `η ≡ 1` proved).
* `reRootedAnnulusMomentRatio_of_upper_lower`: both give #111's moment-ratio Prop with
  `c₀ = c² / K` and `η_up + η_low`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_upper_lower_of_outerMixing`: with #108's
  outer mixing, all errors `→ 0` and `c² ≤ K`, the 4D block-spin Wick limit at `L = R^{1/4}`.

## What is NOT done here

The upper half is **not** proved. The board packet proposed: a three-vertex switching diagram for
`Z^{x₁x₂,∅}[x₁ ↔ u, v, v']`, then the 4D pointwise IR bound `G ≤ C / r²` (#25) and regular-scale
doubling (#37). The first step is the obstruction: the existing two-vertex bound
(`sourced_doubleCurrent_twoVertex_hit_le`) goes through the ADC decoupling inequality
`adc_four_current_decoupling_general`, which is stated for the single event `x ↔ v`. A three-vertex
bound needs that decoupling for the joint event `x ↔ v ∧ x ↔ v'` with the sources `({x,u}, {u,y})`
that `doubleCurrentEventSum_reRoot₂` produces. Dropping `u` and reusing the two-vertex diagram
does not suffice: heuristically (with `G ≍ r^{-2}`, not machine-checked) it loses a factor of
order `r⁴` at scale `r = 4ᵏ` in `E_u[N_k²]`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Abstract: splitting the moment ratio -/

section Abstract

variable {Ω : Type*}

/-- **Upper failure weight:** `0` if `Z[X²] ≤ K Z[1]`, otherwise `Z[1]`. -/
noncomputable def upperMomentBad (w X : Ω → ℝ) (K : ℝ) : ℝ :=
  if wInt w (fun ω => X ω ^ 2) ≤ K * wInt w (fun _ => 1) then 0 else wInt w (fun _ => 1)

/-- **Lower failure weight:** `0` if `c Z[1] ≤ Z[X]`, otherwise `Z[1]`. -/
noncomputable def lowerMomentBad (w X : Ω → ℝ) (c : ℝ) : ℝ :=
  if c * wInt w (fun _ => 1) ≤ wInt w X then 0 else wInt w (fun _ => 1)

lemma upperMomentBad_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (K : ℝ) :
    0 ≤ upperMomentBad w X K := by
  unfold upperMomentBad
  split_ifs
  · exact le_rfl
  · exact wInt_nonneg hw0 fun _ => zero_le_one

lemma upperMomentBad_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (K : ℝ) :
    upperMomentBad w X K ≤ wInt w (fun _ => 1) := by
  unfold upperMomentBad
  split_ifs
  · exact wInt_nonneg hw0 fun _ => zero_le_one
  · exact le_rfl

lemma lowerMomentBad_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (c : ℝ) :
    0 ≤ lowerMomentBad w X c := by
  unfold lowerMomentBad
  split_ifs
  · exact le_rfl
  · exact wInt_nonneg hw0 fun _ => zero_le_one

lemma lowerMomentBad_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (c : ℝ) :
    lowerMomentBad w X c ≤ wInt w (fun _ => 1) := by
  unfold lowerMomentBad
  split_ifs
  · exact wInt_nonneg hw0 fun _ => zero_le_one
  · exact le_rfl

/-- **Splitting the moment ratio:** for `c, K > 0` and bounded `X ≥ 0`,
`momentRatioBad w X (c² / K) ≤ upperMomentBad w X K + lowerMomentBad w X c`. -/
theorem momentRatioBad_le_upper_add_lower {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {X : Ω → ℝ} {B : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B) {c K : ℝ} (hc : 0 < c)
    (hK : 0 < K) :
    momentRatioBad w X (c ^ 2 / K) ≤ upperMomentBad w X K + lowerMomentBad w X c := by
  have hU0 := upperMomentBad_nonneg hw0 X K
  have hL0 := lowerMomentBad_nonneg hw0 X c
  have hM := momentRatioBad_le hw0 X (c ^ 2 / K)
  have hZ1 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  have hZ2 : 0 ≤ wInt w (fun ω => X ω ^ 2) := wInt_nonneg hw0 fun ω => sq_nonneg _
  by_cases hup : wInt w (fun ω => X ω ^ 2) ≤ K * wInt w (fun _ => 1)
  · by_cases hlo : c * wInt w (fun _ => 1) ≤ wInt w X
    · rcases hZ1.lt_or_eq with hZ1p | hZ1z
      · have hZpos : 0 < wInt w X := lt_of_lt_of_le (mul_pos hc hZ1p) hlo
        have hpz := wInt_paley_zygmund hw hw0 hX0 hXB
        have hZpos' : 0 ≤ wInt w (fun ω => if 0 < X ω then 1 else 0) :=
          wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
        have hZ2p : 0 < wInt w (fun ω => X ω ^ 2) := by
          rcases hZ2.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h, mul_zero] at hpz
            nlinarith [sq_pos_of_pos hZpos]
        have hgood : c ^ 2 / K * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤
            (wInt w X) ^ 2 := by
          calc c ^ 2 / K * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2)
              ≤ c ^ 2 / K * wInt w (fun _ => 1) * (K * wInt w (fun _ => 1)) :=
                mul_le_mul_of_nonneg_left hup (by positivity)
            _ = (c * wInt w (fun _ => 1)) ^ 2 := by field_simp
            _ ≤ (wInt w X) ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
        unfold momentRatioBad
        simp only [hgood, hZ2p, and_self, ↓reduceIte]
        linarith
      · linarith
    · have : lowerMomentBad w X c = wInt w (fun _ => 1) := by
        unfold lowerMomentBad; simp [hlo]
      linarith
  · have : upperMomentBad w X K = wInt w (fun _ => 1) := by
      unfold upperMomentBad; simp [hup]
    linarith

end Abstract

/-! ## B. Finite graphs: re-rooted moments with `u` as a source -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Re-rooting by switching, two targets (ADC §6):**
`Z^{B,∅}[x ↔ u, x ↔ v, x ↔ v'] = Z^{B ∆ {x,u}, {x,u}}[x ↔ v, x ↔ v']`. -/
theorem doubleCurrentEventSum_reRoot₂ (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V) (x u v v' : V) :
    doubleCurrentEventSum G β J B ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v ∧
          CurrentConnected G m x v') =
      doubleCurrentEventSum G β J (B ∆ pairSrc x u) (pairSrc x u)
        (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v') := by
  rw [doubleCurrentEventSum_switch_pairSrc G β J B x u
    (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v')]
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  congr 1
  by_cases a : CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u <;>
    by_cases b : CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x v <;>
    by_cases b' : CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x v' <;>
    simp [a, b, b']

open Classical in
/-- **Re-rooted first moment, `u` as a source:**
`Z_u[N_A] = Σ_{v ∈ A} Z^{A₁ ∆ x₁u, x₁u}[x₁ ↔ v] · Z^{A₂ ∆ x₃u, x₃u}[x₃ ↔ v]`. -/
theorem wInt_reRootedWeight_card_reRoot {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (A : V → ℕ → Finset V)
    (x₁ x₃ u : V) (k : ℕ) :
    wInt (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u) (reRootedAnnulusCard G A x₁ x₃ u k) =
      ∑ v ∈ A u k,
        doubleCurrentEventSum G β J (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u)
            (fun m => CurrentConnected G m x₁ v) *
          doubleCurrentEventSum G β J (A₂ ∆ pairSrc x₃ u) (pairSrc x₃ u)
            (fun m => CurrentConnected G m x₃ v) := by
  rw [wInt_reRootedWeight_card G hβ hJ]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [doubleCurrentEventSum_reRoot, doubleCurrentEventSum_reRoot]

open Classical in
/-- **Re-rooted second moment, `u` as a source:** `Z_u[N_A²] = Σ_{v, v' ∈ A}`
`Z^{A₁ ∆ x₁u, x₁u}[x₁ ↔ v, v'] · Z^{A₂ ∆ x₃u, x₃u}[x₃ ↔ v, v']`. -/
theorem wInt_reRootedWeight_cardSq_reRoot {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (A : V → ℕ → Finset V)
    (x₁ x₃ u : V) (k : ℕ) :
    wInt (reRootedWeight G β J A₁ ∅ A₂ ∅ x₁ x₃ u)
        (fun q => reRootedAnnulusCard G A x₁ x₃ u k q ^ 2) =
      ∑ v ∈ A u k, ∑ v' ∈ A u k,
        doubleCurrentEventSum G β J (A₁ ∆ pairSrc x₁ u) (pairSrc x₁ u)
            (fun m => CurrentConnected G m x₁ v ∧ CurrentConnected G m x₁ v') *
          doubleCurrentEventSum G β J (A₂ ∆ pairSrc x₃ u) (pairSrc x₃ u)
            (fun m => CurrentConnected G m x₃ v ∧ CurrentConnected G m x₃ v') := by
  rw [wInt_reRootedWeight_cardSq G hβ hJ]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
  rw [doubleCurrentEventSum_reRoot₂, doubleCurrentEventSum_reRoot₂]

/-- **First moment below second moment:** `Z_u[N_A] ≤ Z_u[N_A²]`, since `N_A` is a count. -/
theorem wInt_reRootedWeight_card_le_cardSq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (A : V → ℕ → Finset V)
    (x₁ x₃ u : V) (k : ℕ) :
    wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (reRootedAnnulusCard G A x₁ x₃ u k) ≤
      wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
        (fun q => reRootedAnnulusCard G A x₁ x₃ u k q ^ 2) := by
  have hw := summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u
  have hw0 := reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u
  have hX0 := reRootedAnnulusCard_nonneg G A x₁ x₃ u k
  have hXB := reRootedAnnulusCard_le G A x₁ x₃ u k
  unfold wInt
  refine Summable.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left ?_ (hw0 q))
    (summable_mul_of_le_const hw hw0 hX0 hXB)
    (summable_mul_of_le_const hw hw0 (B := ((A u k).card : ℝ) ^ 2) (fun q => sq_nonneg _)
      fun q => pow_le_pow_left₀ (hX0 q) (hXB q) 2)
  unfold reRootedAnnulusCard
  beta_reduce
  exact_mod_cast Nat.le_self_pow two_ne_zero _

end FiniteGraph

/-! ## C. Infinite volume: the two halves and the reduction -/

section InfiniteVolume

/-- **Named Prop (P35-C4b, upper half): re-rooted second moment.** Eventually in `R`, for every
`L R`-separated quadruple in `B_{2R}`, eventually in `n`, in `B_n` at `β_c(4)`, for every chosen
scale `k ∈ S R`: the `Z_u[1]`-weight of the points `u` with `Z_u[N_k²] > K · Z_u[1]` is at most
`η R · Z[#(C₁ ∩ C₂)]`, where `N_k = #(A_k(u) ∩ C₁ ∩ C₂)`. -/
def InfVol4ReRootedSecondMomentUpper (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (K : ℝ) (η : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          upperMomentBad
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (reRootedAnnulusCard (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
            K ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **Named Prop (P35-C4b, lower half): re-rooted first moment.** As
`InfVol4ReRootedSecondMomentUpper`, with the bad points those where `Z_u[N_k] < c · Z_u[1]`. -/
def InfVol4ReRootedFirstMomentLower (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c : ℝ) (η : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          lowerMomentBad
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (reRootedAnnulusCard (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
            c ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **Sanity:** the upper half holds with `η ≡ 1`; its content is `η → 0`. -/
theorem reRootedSecondMomentUpper_one (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (K : ℝ) :
    InfVol4ReRootedSecondMomentUpper L S K fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => upperMomentBad_le
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ K).trans ?_
  exact sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _

/-- **Sanity:** the lower half holds with `η ≡ 1`; its content is `η → 0`. -/
theorem reRootedFirstMomentLower_one (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c : ℝ) :
    InfVol4ReRootedFirstMomentLower L S c fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => lowerMomentBad_le
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ c).trans ?_
  exact sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _

/-- **Reduction (P35-C4b):** the upper half with `K > 0, η_up` and the lower half with
`c > 0, η_low` give #111's moment-ratio Prop with `c₀ = c² / K` and `η_up + η_low`. -/
theorem reRootedAnnulusMomentRatio_of_upper_lower {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K) {ηU ηL : ℕ → ℝ}
    (hU : InfVol4ReRootedSecondMomentUpper L S K ηU)
    (hL : InfVol4ReRootedFirstMomentLower L S c ηL) :
    InfVol4ReRootedAnnulusMomentRatio L S (c ^ 2 / K) fun R => ηU R + ηL R := by
  filter_upwards [hU, hL] with R hUR hLR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hUR x₁ x₂ x₃ x₄ hsep, hLR x₁ x₂ x₃ x₄ hsep] with n hUn hLn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine (Finset.sum_le_sum fun u _ => momentRatioBad_le_upper_add_lower
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
    (reRootedAnnulusCard_nonneg G (fun u k => ivAnnulus n u.1 k) _ _ u k)
    (reRootedAnnulusCard_le G (fun u k => ivAnnulus n u.1 k) _ _ u k) hc hK).trans ?_
  rw [Finset.sum_add_distrib, add_mul]
  exact add_le_add (hUn h₁ h₂ h₃ h₄ k hk) (hLn h₁ h₂ h₃ h₄ k hk)

/-- **Headline (P35-C4b + P35-C3a + P35-C3b):** at `L R = ⌊R^{1/4}⌋`, for a scale family
`S R ⊆ ivScaleSet (L R)` with `#(S R) → ∞`, the re-rooted second-moment upper half
(`K > 0`, `η_up → 0`), the first-moment lower half (`c > 0`, `η_low → 0`, `c² ≤ K`) and #108's
outer mixing (`η₂ → 0`) give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_upper_lower_of_outerMixing
    {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hcK : c ^ 2 ≤ K) {ηU ηL η₂ : ℕ → ℝ} (hηU : ∀ R, 0 ≤ ηU R) (hηL : ∀ R, 0 ≤ ηL R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hηUt : Tendsto ηU atTop (nhds 0))
    (hηLt : Tendsto ηL atTop (nhds 0)) (hη₂t : Tendsto η₂ atTop (nhds 0))
    (hU : InfVol4ReRootedSecondMomentUpper (fun R => Nat.sqrt (Nat.sqrt R)) S K ηU)
    (hL : InfVol4ReRootedFirstMomentLower (fun R => Nat.sqrt (Nat.sqrt R)) S c ηL)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R)) S η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_momentRatio_of_outerMixing hS hSt
    (div_pos (pow_pos hc 2) hK) ((div_le_one hK).mpr hcK)
    (fun R => add_nonneg (hηU R) (hηL R)) hη₂ (by simpa using hηUt.add hηLt) hη₂t
    (reRootedAnnulusMomentRatio_of_upper_lower hc hK hU hL) hmix

end InfiniteVolume

end Triviality
end Ising
end StatMech
