/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCEmergentTreeIntersection

/-!
# Single-annulus hit deficit at the intersection point: re-rooted moments (P35-C3a)

PR #108 (`ADCEmergentTreeIntersection`) left the named Prop `InfVol4AnnulusHitDeficit L S c₀ η`:
for every chosen scale `k ∈ S R`,
`Σ_u (c₀ Z_u[1] - Z_u[A_k(u) meets C₁ ∩ C₂])⁺ ≤ η R · Z[#(C₁ ∩ C₂)]`,
where `Z_u` is the four-current weight restricted to `{u ∈ C₁ ∩ C₂}` (the re-rooted measure).

## Form check (rung 1)

* **Geometry is fine for every `u`.** Scales in `ivScaleSet (L R)` satisfy `4^{k+1} < L R`, and
  the sources are pairwise `L R`-separated, so at most one source lies within `4^{k+1}` of `u`.
  Under `Z_u` both `C₁ ∋ x₁, x₂, u` and `C₂ ∋ x₃, x₄, u`, so each cluster contains `u` and a
  point outside `B_{4^{k+1}}(u)`: both clusters cross `A_k(u)` for **every** `u`. No bad set of
  `u` is forced by the geometry.
* **The near-source `u` are not negligible.** With `x₁, x₃` at distance `L` the tree weight of
  `{u : |u - x₁| ≤ r}` is a fraction `≍ (r / L)²` of `Z[#(C₁ ∩ C₂)]` (heuristic, `G ≍ |x|^{-2}`).
  For the top scales `4^{k+1} ≍ L` this is a fixed fraction, so a proof must handle annuli
  around `u` that contain a source; a bad-set argument alone gives `η → 0` only for
  `4^{k+1} = o(L)`. Sparse families `S` with `max S R` of order `log₄ L - ω(1)` avoid this.
* **What it really asks.** If `Z_u[E_k] ≥ c₀ Z_u[1]` for every `u` and `k ∈ S R` (ADC's
  intersection property at regular scales, uniform in the position of `u`), the deficit is
  exactly `0`, i.e. `η₁ ≡ 0`. The Prop is that statement with a summed error.

## Proved without hypotheses (rung 2)

* `wInt_paley_zygmund` (any `Ω`): `Z[N]² ≤ Z[N > 0] · Z[N²]` for bounded `N ≥ 0`.
* `hitDeficit_le_momentRatioBad` (any `Ω`): the single-`u` deficit
  `(c₀ Z[1] - Z[N > 0])⁺` is `0` when `c₀ Z[1] Z[N²] ≤ Z[N]²` and `Z[N²] > 0`, and at most
  `c₀ Z[1]` otherwise.
* `wInt_reRootedWeight_one`, `wInt_reRootedWeight_card`, `wInt_reRootedWeight_cardSq` (finite
  graphs): the three re-rooted moments `Z_u[1]`, `Z_u[N_A]`, `Z_u[N_A²]` factor over the two
  independent double currents, as sums of single double-current connection sums
  `Z^{x₁x₂,∅}[x₁ ↔ u, v, …]`.
* `doubleCurrentEventSum_reRoot` (finite graphs): ADC's re-rooting by switching,
  `Z^{B,∅}[x ↔ u, x ↔ v] = Z^{B ∆ {x,u}, {x,u}}[x ↔ v]`: `u` becomes a source.

## Named Prop and headline

* `InfVol4ReRootedAnnulusMomentRatio L S c₀ η`: for every `k ∈ S R`, the `Z_u[1]`-weight of the
  points `u` where the re-rooted moment ratio fails, `c₀ Z_u[1] Z_u[N_k²] > Z_u[N_k]²` (or
  `Z_u[N_k²] = 0`), is at most `η R · Z[#(C₁ ∩ C₂)]`. Here `N_k = #(A_k(u) ∩ C₁ ∩ C₂)`.
  `η ≡ 1` is proved (`reRootedAnnulusMomentRatio_one`).
* `annulusHitDeficit_of_momentRatio`: that Prop with `η` gives #108's
  `InfVol4AnnulusHitDeficit L S c₀ (c₀ · η)` for `c₀ ≥ 0`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_momentRatio_of_outerMixing`: at
  `L R = ⌊R^{1/4}⌋`, `#(S R) → ∞`, the moment-ratio Prop and #108's outer-mixing Prop with
  `η, η₂ → 0` give the 4D block-spin Wick limit.

What stays open: the moment-ratio Prop itself, i.e. a lower bound on the re-rooted first moment
`Σ_{v ∈ A_k(u)} Z^{x₁x₂,∅}[x₁ ↔ u, v] Z^{x₃x₄,∅}[x₃ ↔ u, v]` and an upper bound on the second
moment by three-vertex diagrams, at the scales of `S R`. The lower bound needs a lower bound on
`Z^{u x₂, x₁ u}[u ↔ v]` (a connection probability with `u` as a source) of order `G(v - u)`,
which is where ADC use the regularity of the scale.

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

/-! ## A. Abstract: Paley–Zygmund and the single-point deficit -/

section Abstract

variable {Ω : Type*}

lemma summable_mul_of_le_const {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {X : Ω → ℝ} {B : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B) :
    Summable fun ω => w ω * X ω :=
  (hw.mul_right B).of_nonneg_of_le (fun ω => mul_nonneg (hw0 ω) (hX0 ω))
    fun ω => mul_le_mul_of_nonneg_left (hXB ω) (hw0 ω)

/-- **Paley–Zygmund in `wInt` form:** `Z[X]² ≤ Z[X > 0] · Z[X²]` for bounded `X ≥ 0`. -/
theorem wInt_paley_zygmund {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {X : Ω → ℝ} {B : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B) :
    (wInt w X) ^ 2 ≤
      wInt w (fun ω => if 0 < X ω then 1 else 0) * wInt w (fun ω => X ω ^ 2) := by
  unfold wInt
  refine tsum_paley_zygmund_mul hw0 hX0 ?_ (summable_mul_of_le_const hw hw0 hX0 hXB) ?_
  · exact summable_mul_of_le_const hw hw0 (B := 1) (fun ω => by split_ifs <;> norm_num)
      fun ω => by split_ifs <;> norm_num
  · exact summable_mul_of_le_const hw hw0 (B := B ^ 2) (fun ω => sq_nonneg _)
      fun ω => pow_le_pow_left₀ (hX0 ω) (hXB ω) 2

/-- **Moment-ratio failure weight:** `0` if `c₀ Z[1] Z[X²] ≤ Z[X]²` and `Z[X²] > 0`, otherwise
`Z[1]`. -/
noncomputable def momentRatioBad (w X : Ω → ℝ) (c₀ : ℝ) : ℝ :=
  if c₀ * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤ (wInt w X) ^ 2 ∧
      0 < wInt w (fun ω => X ω ^ 2)
    then 0 else wInt w (fun _ => 1)

lemma momentRatioBad_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (c₀ : ℝ) :
    0 ≤ momentRatioBad w X c₀ := by
  unfold momentRatioBad
  split_ifs
  · exact le_rfl
  · exact wInt_nonneg hw0 fun _ => zero_le_one

lemma momentRatioBad_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (c₀ : ℝ) :
    momentRatioBad w X c₀ ≤ wInt w (fun _ => 1) := by
  unfold momentRatioBad
  split_ifs
  · exact wInt_nonneg hw0 fun _ => zero_le_one
  · exact le_rfl

/-- **Hit lower bound from the moment ratio:** if `c₀ Z[1] Z[X²] ≤ Z[X]²` and `Z[X²] > 0`, then
`c₀ Z[1] ≤ Z[X > 0]`. -/
theorem le_wInt_pos_of_momentRatio {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {X : Ω → ℝ} {B : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B) {c₀ : ℝ}
    (hgood : c₀ * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤ (wInt w X) ^ 2)
    (hpos : 0 < wInt w (fun ω => X ω ^ 2)) :
    c₀ * wInt w (fun _ => 1) ≤ wInt w (fun ω => if 0 < X ω then 1 else 0) :=
  le_of_mul_le_mul_right (hgood.trans (wInt_paley_zygmund hw hw0 hX0 hXB)) hpos

/-- **Single-point deficit bound:** for `c₀ ≥ 0` and any `f` equal to the indicator of
`{X > 0}`, `(c₀ Z[1] - Z[f])⁺ ≤ c₀ · momentRatioBad w X c₀`. -/
theorem hitDeficit_le_momentRatioBad {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    {X : Ω → ℝ} {B : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {f : Ω → ℝ} (hf : ∀ ω, f ω = if 0 < X ω then 1 else 0) :
    max 0 (c₀ * wInt w (fun _ => 1) - wInt w f) ≤ c₀ * momentRatioBad w X c₀ := by
  have hfe : f = fun ω => if 0 < X ω then 1 else 0 := funext hf
  have hZ1 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  have hZf : 0 ≤ wInt w f := wInt_nonneg hw0 fun ω => by rw [hf ω]; split_ifs <;> norm_num
  unfold momentRatioBad
  split_ifs with h
  · rw [mul_zero]
    refine max_le le_rfl ?_
    have := le_wInt_pos_of_momentRatio hw hw0 hX0 hXB h.1 h.2
    rw [← hfe] at this
    linarith
  · exact max_le (mul_nonneg hc₀ hZ1) (by linarith)

end Abstract

/-! ## B. Finite graphs: the re-rooted annulus count and its moments -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `N_{A u k} = #(A u k ∩ C₁ ∩ C₂)` as a real-valued function of the four currents. -/
noncomputable def reRootedAnnulusCard (A : V → ℕ → Finset V) (x₁ x₃ u : V) (k : ℕ)
    (q : FourCurrentConfig G) : ℝ :=
  (((A u k).filter fun v =>
    CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ v ∧
    CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ v).card : ℝ)

lemma reRootedAnnulusCard_nonneg (A : V → ℕ → Finset V) (x₁ x₃ u : V) (k : ℕ)
    (q : FourCurrentConfig G) : 0 ≤ reRootedAnnulusCard G A x₁ x₃ u k q :=
  Nat.cast_nonneg _

lemma reRootedAnnulusCard_le (A : V → ℕ → Finset V) (x₁ x₃ u : V) (k : ℕ)
    (q : FourCurrentConfig G) : reRootedAnnulusCard G A x₁ x₃ u k q ≤ (A u k).card := by
  classical
  unfold reRootedAnnulusCard
  exact_mod_cast Finset.card_filter_le _ _

lemma reRootedHit_iff_card_pos (A : V → ℕ → Finset V) (x₁ x₃ u : V) (k : ℕ)
    (q : FourCurrentConfig G) :
    reRootedHit G A x₁ x₃ u k q ↔ 0 < reRootedAnnulusCard G A x₁ x₃ u k q := by
  classical
  unfold reRootedAnnulusCard reRootedHit
  rw [Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨v, hv, hc⟩; exact ⟨v, Finset.mem_filter.mpr ⟨hv, hc⟩⟩
  · rintro ⟨v, hv⟩; rw [Finset.mem_filter] at hv; exact ⟨v, hv.1, hv.2⟩

open Classical in
/-- **Single-`u` re-rooted deficit:** `(c₀ Z_u[1] - Z_u[E_k])⁺ ≤ c₀ · momentRatioBad`. -/
theorem reRooted_hitDeficit_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (A : V → ℕ → Finset V)
    (x₁ x₃ u : V) (k : ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    max 0 (c₀ * wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (fun _ => 1) -
        wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
          (fun q => if reRootedHit G A x₁ x₃ u k q then 1 else 0)) ≤
      c₀ * momentRatioBad (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
        (reRootedAnnulusCard G A x₁ x₃ u k) c₀ :=
  hitDeficit_le_momentRatioBad (summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
    (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u)
    (reRootedAnnulusCard_nonneg G A x₁ x₃ u k) (reRootedAnnulusCard_le G A x₁ x₃ u k) hc₀
    fun q => if_congr (reRootedHit_iff_card_pos G A x₁ x₃ u k q) rfl rfl

open Classical in
/-- **Re-rooted mass:** `Z_u[1] = Z^{A₁,B₁}[x₁ ↔ u] · Z^{A₂,B₂}[x₃ ↔ u]`. -/
theorem wInt_reRootedWeight_one {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ u : V) :
    wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (fun _ => 1) =
      doubleCurrentEventSum G β J A₁ B₁ (fun m => CurrentConnected G m x₁ u) *
        doubleCurrentEventSum G β J A₂ B₂ (fun m => CurrentConnected G m x₃ u) := by
  rw [← fourCurrent_tsum_and_eq_mul G hβ hJ A₁ B₁ A₂ B₂]
  unfold wInt reRootedWeight
  simp only [mul_one]

open Classical in
/-- **Re-rooted first moment:**
`Z_u[N_A] = Σ_{v ∈ A} Z^{A₁,B₁}[x₁ ↔ u, x₁ ↔ v] · Z^{A₂,B₂}[x₃ ↔ u, x₃ ↔ v]`. -/
theorem wInt_reRootedWeight_card {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (A : V → ℕ → Finset V)
    (x₁ x₃ u : V) (k : ℕ) :
    wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u) (reRootedAnnulusCard G A x₁ x₃ u k) =
      ∑ v ∈ A u k,
        doubleCurrentEventSum G β J A₁ B₁
            (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v) *
          doubleCurrentEventSum G β J A₂ B₂
            (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v) := by
  unfold wInt
  have hterm : ∀ q : FourCurrentConfig G,
      reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u q * reRootedAnnulusCard G A x₁ x₃ u k q =
      ∑ v ∈ A u k, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ v) ∧
            (CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ v)
          then 1 else 0) := by
    intro q
    unfold reRootedWeight reRootedAnnulusCard
    rw [Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc]
    congr 1
    split_ifs <;> simp_all
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun v _ =>
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact fourCurrent_tsum_and_eq_mul G hβ hJ A₁ B₁ A₂ B₂
    (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v)
    (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v)

open Classical in
/-- **Re-rooted second moment:** `Z_u[N_A²] = Σ_{v, v' ∈ A}`
`Z^{A₁,B₁}[x₁ ↔ u, v, v'] · Z^{A₂,B₂}[x₃ ↔ u, v, v']`. -/
theorem wInt_reRootedWeight_cardSq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (A : V → ℕ → Finset V)
    (x₁ x₃ u : V) (k : ℕ) :
    wInt (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
        (fun q => reRootedAnnulusCard G A x₁ x₃ u k q ^ 2) =
      ∑ v ∈ A u k, ∑ v' ∈ A u k,
        doubleCurrentEventSum G β J A₁ B₁
            (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
              CurrentConnected G m x₁ v') *
          doubleCurrentEventSum G β J A₂ B₂
            (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v ∧
              CurrentConnected G m x₃ v') := by
  unfold wInt
  have hterm : ∀ q : FourCurrentConfig G,
      reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u q * reRootedAnnulusCard G A x₁ x₃ u k q ^ 2 =
      ∑ v ∈ A u k, ∑ v' ∈ A u k, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ v ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ v') ∧
            (CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ v ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ v')
          then 1 else 0) := by
    intro q
    unfold reRootedWeight reRootedAnnulusCard
    rw [Finset.natCast_card_filter, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [mul_assoc]
    congr 1
    split_ifs <;> simp_all
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun v _ => summable_sum fun v' _ =>
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Summable.tsum_finsetSum (fun v' _ => summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  refine Finset.sum_congr rfl fun v' _ => ?_
  exact fourCurrent_tsum_and_eq_mul G hβ hJ A₁ B₁ A₂ B₂
    (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
      CurrentConnected G m x₁ v')
    (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v ∧
      CurrentConnected G m x₃ v')

open Classical in
/-- **Re-rooting by switching (ADC §6):** conditioning on `x ↔ u` turns `u` into a source,
`Z^{B,∅}[x ↔ u, x ↔ v] = Z^{B ∆ {x,u}, {x,u}}[x ↔ v]`. -/
theorem doubleCurrentEventSum_reRoot (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V) (x u v : V) :
    doubleCurrentEventSum G β J B ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) =
      doubleCurrentEventSum G β J (B ∆ pairSrc x u) (pairSrc x u)
        (fun m => CurrentConnected G m x v) := by
  rw [doubleCurrentEventSum_switch_pairSrc G β J B x u (fun m => CurrentConnected G m x v)]
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  congr 1
  by_cases a : CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u <;>
    by_cases b : CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x v <;>
    simp [a, b]

end FiniteGraph

/-! ## C. Infinite volume: the moment-ratio Prop and the reduction -/

section InfiniteVolume

/-- **Named Prop (P35-C3a, moment form): re-rooted annulus moment ratio.** Eventually in `R`,
for every `L R`-separated quadruple in `B_{2R}`, eventually in `n`, in `B_n` at `β_c(4)`, for
every chosen scale `k ∈ S R`: the `Z_u[1]`-weight of the points `u` at which
`c₀ Z_u[1] Z_u[N_k²] ≤ Z_u[N_k]²` with `Z_u[N_k²] > 0` fails is at most
`η R · Z[#(C₁ ∩ C₂)]`, where `N_k = #(A_k(u) ∩ C₁ ∩ C₂)`. -/
def InfVol4ReRootedAnnulusMomentRatio (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c₀ : ℝ) (η : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          momentRatioBad
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (reRootedAnnulusCard (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
            c₀ ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **Sanity:** the moment-ratio Prop holds with `η ≡ 1`; its content is `η → 0`. -/
theorem reRootedAnnulusMomentRatio_one (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c₀ : ℝ) :
    InfVol4ReRootedAnnulusMomentRatio L S c₀ fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ k _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => momentRatioBad_le
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ c₀).trans ?_
  exact sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _

/-- **Reduction (P35-C3a):** the moment-ratio Prop with `η` gives #108's single-annulus hit
deficit with `c₀ · η`, for `c₀ ≥ 0`. -/
theorem annulusHitDeficit_of_momentRatio {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) {η : ℕ → ℝ} (h : InfVol4ReRootedAnnulusMomentRatio L S c₀ η) :
    InfVol4AnnulusHitDeficit L S c₀ fun R => c₀ * η R := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine (Finset.sum_le_sum fun u _ => reRooted_hitDeficit_le G betaC_four_pos.le hJ
    _ _ _ _ (fun u k => ivAnnulus n u.1 k) _ _ u k hc₀).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn h₁ h₂ h₃ h₄ k hk) hc₀

/-- **Headline (P35-C3a moment form + P35-C3b):** at `L R = ⌊R^{1/4}⌋`, for a scale family
`S R ⊆ ivScaleSet (L R)` with `#(S R) → ∞`, the re-rooted moment-ratio Prop (`η → 0`) and #108's
outer mixing (`η₂ → 0`) with `0 < c₀ ≤ 1` give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_momentRatio_of_outerMixing
    {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R)))
    (hSt : Tendsto (fun R => (S R).card) atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    {η η₂ : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη₂ : ∀ R, 0 ≤ η₂ R)
    (hηt : Tendsto η atTop (nhds 0)) (hη₂t : Tendsto η₂ atTop (nhds 0))
    (hmom : InfVol4ReRootedAnnulusMomentRatio (fun R => Nat.sqrt (Nat.sqrt R)) S c₀ η)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R)) S η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_hitDeficit_of_outerMixing hS hSt hc₀ hc₁
    (fun R => mul_nonneg hc₀.le (hη R)) hη₂ (by simpa using hηt.const_mul c₀) hη₂t
    (annulusHitDeficit_of_momentRatio hc₀.le hmom) hmix

end InfiniteVolume

end Triviality
end Ising
end StatMech
