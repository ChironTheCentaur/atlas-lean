/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit

/-!
# Three-vertex tree-diagram bound and 4D critical bubble upper bounds (P35-C15a)

## A. The sourceless three-vertex tree diagram (finite graphs, proved)

For every finite ferromagnetic Ising graph (`β ≥ 0`, `J ≥ 0`) and all `a, b, c` (equal or not),

  `P^{∅,∅}[a ↔ b ∧ a ↔ c] ≤ ∑_z G(a,z) G(z,b) G(z,c) ⟨σ_a σ_b σ_c σ_z⟩`

(`sourceless_doubleCurrent_threeVertex_le_fourPt`; connections in `n₁ + n₂`). Route: switching on
`{a, b}` turns the sourceless pair into `Z^{ab,ab}[a ↔ c]` (`doubleCurrentEventSum_conn_conn_eq`);
the 5-vertex ADC decoupling `adc_four_current_decoupling_general` with right sources `{a, b}`,
the union bound over the meeting vertex `z`, and single-graph switching on `{a, z}` and `{c, z}`
evaluate each term as `Z(bz) Z(az) · Z(ab ∆ cz) Z(cz)`. Lebowitz's inequality
(`lebowitz_ursell4_nonpos`) then gives the three-pairing form
`sourceless_doubleCurrent_threeVertex_le` with `G(a,b)G(c,z) + G(a,c)G(b,z) + G(a,z)G(b,c)`.

This is not #117's `InfVol4ThreeVertexDiagramBound` (refuted in #123): that Prop asked a lattice
sum of products of such diagrams to be `≤ K · ∏ G` with `K = o(4^{4k})`, which the diagonal
`v = v'` defeats. Here the diagram is only an upper bound for one finite-graph probability, and on
the diagonals it is tight: `c = a` or `b = c` gives `G(a,b)² ≤ ∑_z G(a,z)² G(b,z)²`, whose `z = a`
(resp. `z = b`) term is already `G(a,b)²`. An exact brute-force check on twelve small graphs, five
`β`, uniform and random couplings (every triple `a, b, c`) found no violation; the largest ratio
LHS/RHS is `1` (on diagonals) and `≤ 0.66` on distinct triples.

## B. 4D critical bubbles, uniform in the box (proved, no hypothesis)

With `G_n = ⟨·⟩_{B_n, β_c(4)}` and the infrared bound `G_n(u,v) ≤ C / ‖u - v‖_∞²` (#25,
`ising4d_critical_box_pointwise_ir`), the sphere count `#S_r ≤ 8 (2r+1)³ ≤ 216 r³` (`r ≥ 1`, #128
`card_supDist_sphere_le`; `216 = 8 · 3³`) gives `∑_{‖v-u‖_∞ = r} G_n(u,v)² ≤ 216 C² / r`, and
`∑_{r = r₁}^{r₂} 1/r ≤ 1/r₁ + log (r₂/r₁)` (`sum_Icc_inv_le_log`). Hence, for every `n` and `u`:

* `box4_bubble_le_log`: `∑_{‖v-u‖_∞ ≤ L} G_n(u,v)² ≤ 1 + 216 C² (log L + 1)`;
* `box4_annulus_bubble_le_log`: `∑_{r₁ ≤ ‖v-u‖_∞ < r₂} G_n(u,v)² ≤ 216 C² (log (r₂/r₁) + 1)`
  for `1 ≤ r₁ ≤ r₂`;
* `box4_wide_double_bubble_le`: `∑_{v, v' ∈ A(u,r₁,r₂)} G_n(u,v)² G_n(v,v')²
  ≤ (∑_{v ∈ A(u,r₁,r₂)} G_n(u,v)²) (1 + 216 C² (log (2 r₂) + 1))`, since `A(u,r₁,r₂) ⊆ B(v, 2r₂)`.

Each holds for any `C` satisfying the box infrared bound (`Box4IR C`), and `box4_bubble_bounds`
packages all three with the `C` of #25, so the section rests on no named Prop.

## References

- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48 (random currents, switching lemma, tree diagrams).
- J. L. Lebowitz, *GHS and other inequalities*, Comm. Math. Phys. 35 (1974), 87–92.
- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6 (bubble bounds).
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. The sourceless three-vertex tree diagram -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Switching on `{a, b}`.** `Z^{∅,∅}[a ↔ b ∧ a ↔ c] = Z^{ab,ab}[a ↔ c]` (connections in
`n₁ + n₂`). -/
theorem doubleCurrentEventSum_conn_conn_eq (β : ℝ) (J : Sym2 V → ℝ) (a b c : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) =
      sourcePairConnSum G β J (pairSrc a b) (pairSrc a b) a c := by
  have hcomm : doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) =
      doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a c ∧ CurrentConnected G m a b) := by
    unfold doubleCurrentEventSum
    refine tsum_congr fun pq => by simp [and_comm]
  rw [hcomm, ← doubleCurrentEventSum_switch_pairSrc G β J ∅ a b
    (fun m => CurrentConnected G m a c)]
  rw [show (∅ : Finset V) ∆ pairSrc a b = pairSrc a b from bot_symmDiff _]
  unfold sourcePairConnSum doubleCurrentEventSum
  refine tsum_congr fun pq => by rw [ofEdgeFun_add]

open Classical in
/-- **Sourceless three-vertex tree-diagram bound (finite graphs, `β ≥ 0`, `J ≥ 0`, all
`a, b, c`).** `Z^{∅,∅}[a ↔ b ∧ a ↔ c] / Z(∅)² ≤ ∑_z G(a,z) G(z,b) G(z,c) ⟨σ_a σ_b σ_c σ_z⟩`. -/
theorem sourceless_doubleCurrent_threeVertex_le_fourPt {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b c : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) /
      (currentSum G β J ∅) ^ 2 ≤
    ∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z c * fourPt G β J a b c z := by
  classical
  set Z0 := currentSum G β J ∅
  have hZ0pos : 0 < Z0 := currentSum_empty_pos G β J
  have hZ0ne : Z0 ≠ 0 := hZ0pos.ne'
  have hdec := adc_four_current_decoupling_general G hβ hJ (pairSrc a b) a b c
  have hunion := fourCurrentClusterIntersectSum_le_sum_connSum G hβ hJ
    (pairSrc a b) (pairSrc a b) a c
  have heval : ∑ z : V,
        sourcePairConnSum G β J (pairSrc a b) ∅ a z *
          sourcePairConnSum G β J (pairSrc a b) ∅ c z =
      Z0 ^ 4 * ∑ z : V,
        twoPt G β J a z * twoPt G β J z b * twoPt G β J z c * fourPt G β J a b c z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, sourcePairConnSum_pairSrc_eq_mul_currentSum,
      pairSrc_symmDiff_pairSrc_left]
    have hquad : pairSrc a b ∆ pairSrc c z = quadSrc a b c z := rfl
    rw [hquad]
    unfold twoPt fourPt
    simp only [current_representation]
    rw [pairSrc_comm z b, pairSrc_comm z c, show currentSum G β J ∅ = Z0 from rfl]
    field_simp [hZ0ne]
  have hmul : doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) * Z0 ^ 2 ≤
      Z0 ^ 4 * ∑ z : V,
        twoPt G β J a z * twoPt G β J z b * twoPt G β J z c * fourPt G β J a b c z := by
    rw [doubleCurrentEventSum_conn_conn_eq]
    exact hdec.trans (hunion.trans heval.le)
  rw [div_le_iff₀ (sq_pos_of_pos hZ0pos)]
  have hmul' : doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) * Z0 ^ 2 ≤
      (∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z c *
        fourPt G β J a b c z) * Z0 ^ 2 * Z0 ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hmul' (sq_pos_of_pos hZ0pos)

open Classical in
/-- **Three-pairing form (Lebowitz).** `Z^{∅,∅}[a ↔ b ∧ a ↔ c] / Z(∅)² ≤ ∑_z G(a,z) G(z,b)
G(z,c) (G(a,b) G(c,z) + G(a,c) G(b,z) + G(a,z) G(b,c))`. -/
theorem sourceless_doubleCurrent_threeVertex_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b c : V) :
    doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m a b ∧ CurrentConnected G m a c) /
      (currentSum G β J ∅) ^ 2 ≤
    ∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z c *
      (twoPt G β J a b * twoPt G β J c z + twoPt G β J a c * twoPt G β J b z +
        twoPt G β J a z * twoPt G β J b c) := by
  refine (sourceless_doubleCurrent_threeVertex_le_fourPt G hβ hJ a b c).trans ?_
  refine Finset.sum_le_sum fun z _ => ?_
  have hU4 := lebowitz_ursell4_nonpos G hβ hJ a b c z
  unfold ursell4 at hU4
  have hpre : 0 ≤ twoPt G β J a z * twoPt G β J z b * twoPt G β J z c :=
    mul_nonneg (mul_nonneg (twoPt_nonneg_of_ferro G hβ hJ a z)
      (twoPt_nonneg_of_ferro G hβ hJ z b)) (twoPt_nonneg_of_ferro G hβ hJ z c)
  exact mul_le_mul_of_nonneg_left (by linarith) hpre

/-- **Diagonal tightness.** For `c = a` the diagram already dominates `G(a,b)²` through its
`z = a` term: `G(a,b)² ≤ ∑_z G(a,z) G(z,b) G(z,a) ⟨σ_a σ_b σ_a σ_z⟩`. -/
theorem threeVertex_diag_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (a b : V) :
    twoPt G β J a b ^ 2 ≤
      ∑ z : V, twoPt G β J a z * twoPt G β J z b * twoPt G β J z a * fourPt G β J a b a z := by
  have hE : ∀ A : Finset V, 0 ≤ expectationJ G β J A := fun A => by
    rw [current_representation]
    exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le
  have hterm : ∀ z, 0 ≤ twoPt G β J a z * twoPt G β J z b * twoPt G β J z a *
      fourPt G β J a b a z := fun z =>
    mul_nonneg (mul_nonneg (mul_nonneg (twoPt_nonneg_of_ferro G hβ hJ a z)
      (twoPt_nonneg_of_ferro G hβ hJ z b)) (twoPt_nonneg_of_ferro G hβ hJ z a)) (hE _)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => hterm z) (Finset.mem_univ a))
  have h4 : fourPt G β J a b a a = twoPt G β J a b := by
    unfold fourPt quadSrc twoPt
    rw [pairSrc_self, show pairSrc a b ∆ (∅ : Finset V) = pairSrc a b from symmDiff_bot _]
  rw [h4, twoPt_self]
  ring

end FiniteGraph

/-! ## B. 4D critical bubbles in the boxes `B_n` -/

section Bubble

/-- `‖v - u‖_∞` is symmetric. -/
lemma supDist_swap {d : ℕ} (x y : Site d) : supDist x y = supDist y x := by
  unfold supDist
  congr 1
  funext i
  rw [← Int.natAbs_neg]
  congr 1
  ring

/-- **Telescoping harmonic bound.** For `1 ≤ r₁ ≤ r₂`,
`∑_{r = r₁}^{r₂} 1/r ≤ 1/r₁ + log r₂ - log r₁`. -/
theorem sum_Icc_inv_le_log {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    ∑ r ∈ Finset.Icc r₁ r₂, (1 : ℝ) / r ≤ 1 / r₁ + (Real.log r₂ - Real.log r₁) := by
  induction r₂, h12 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h1.trans hk
    have hkpos : (0 : ℝ) < k := by linarith
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      push_cast
      rw [← Real.log_div (by positivity) hkpos.ne']
      have h := Real.one_sub_inv_le_log_of_pos (x := ((k : ℝ) + 1) / k) (by positivity)
      have he : 1 - (((k : ℝ) + 1) / k)⁻¹ = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      rw [he] at h
      exact h
    linarith

/-- The harmonic bound in the shape used below: for `1 ≤ r₁ ≤ r₂`,
`∑_{r = r₁}^{r₂} 1/r ≤ log (r₂ / r₁) + 1`. -/
theorem sum_Icc_inv_le_log_div {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    ∑ r ∈ Finset.Icc r₁ r₂, (1 : ℝ) / r ≤ Real.log ((r₂ : ℝ) / r₁) + 1 := by
  have h := sum_Icc_inv_le_log h1 h12
  have hr1 : (1 : ℝ) ≤ r₁ := by exact_mod_cast h1
  have hr2' : (1 : ℝ) ≤ r₂ := by exact_mod_cast h1.trans h12
  have hr2 : (0 : ℝ) < r₂ := by linarith
  rw [Real.log_div hr2.ne' (by linarith)]
  have : (1 : ℝ) / r₁ ≤ 1 := by rw [div_le_one (by linarith)]; exact hr1
  linarith

/-- The 4D box critical two-point function `G_n(x, u) = ⟨σ_x σ_u⟩_{B_n, β_c(4)}`. -/
noncomputable abbrev box4G (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) : ℝ :=
  twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x u

/-- The box infrared bound with constant `C`, uniformly in `n`:
`G_n(x, u) ≤ C / ‖u - x‖_∞²` for `u ≠ x`. -/
def Box4IR (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}), u ≠ x →
    box4G n x u ≤ C / (supDist x.1 u.1 : ℝ) ^ 2

/-- **The box infrared bound holds (#25, unconditional).** -/
theorem box4IR_exists : ∃ C : ℝ, 0 < C ∧ Box4IR C := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_box_pointwise_ir
  exact ⟨C, hC, fun n x u hux => h (boxFinset 4 n) x u hux⟩

lemma box4G_nonneg (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) : 0 ≤ box4G n x u :=
  twoPt_nonneg_of_ferro _ betaC_four_pos.le (fun e _ => unitEdgeCoupling_nonneg _ e) x u

lemma box4G_self (n : ℕ) (x : {v // v ∈ boxFinset 4 n}) : box4G n x x = 1 :=
  twoPt_self _ _ _ x

lemma box4G_comm (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) : box4G n x u = box4G n u x :=
  twoPt_comm _ _ _ x u

/-- `G_n(u,v)² ≤ C² / r⁴` at distance `r = ‖v - u‖_∞ ≥ 1`. -/
lemma box4G_sq_le {C : ℝ} (hIR : Box4IR C) (n : ℕ) (u v : {v // v ∈ boxFinset 4 n})
    (hr : 1 ≤ supDist u.1 v.1) :
    box4G n u v ^ 2 ≤ C ^ 2 / (supDist u.1 v.1 : ℝ) ^ 4 := by
  have hne : v ≠ u := by
    intro h
    rw [h, supDist_eq_zero_iff.2 rfl] at hr
    omega
  have h0 := box4G_nonneg n u v
  have h := hIR n u v hne
  have hd : (0 : ℝ) < (supDist u.1 v.1 : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ supDist u.1 v.1 := by exact_mod_cast hr
    positivity
  calc box4G n u v ^ 2 ≤ (C / (supDist u.1 v.1 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = C ^ 2 / (supDist u.1 v.1 : ℝ) ^ 4 := by rw [div_pow]; ring

/-- **One sphere.** `∑_{‖v - u‖_∞ = r} G_n(u,v)² ≤ 216 C² / r` for `r ≥ 1`
(`#S_r ≤ 8 (2r+1)³ ≤ 216 r³`). -/
theorem box4_sphere_bubble_le {C : ℝ} (hIR : Box4IR C) (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    {r : ℕ} (hr : 1 ≤ r) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => supDist u.1 v.1 = r), box4G n u v ^ 2 ≤ 216 * C ^ 2 * (1 / (r : ℝ)) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcard := card_supDist_sphere_le n u.1 r
  have hcardR : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v => supDist u.1 v.1 = r)).card : ℝ) ≤ 216 * (r : ℝ) ^ 3 := by
    have h1 : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => supDist u.1 v.1 = r)).card : ℝ) ≤ 8 * (2 * (r : ℝ) + 1) ^ 3 := by
      exact_mod_cast hcard
    have h2 : 8 * (2 * (r : ℝ) + 1) ^ 3 ≤ 216 * (r : ℝ) ^ 3 := by
      have : 2 * (r : ℝ) + 1 ≤ 3 * r := by linarith
      have h3 : (2 * (r : ℝ) + 1) ^ 3 ≤ (3 * r) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      nlinarith
    linarith
  calc ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun v => supDist u.1 v.1 = r), box4G n u v ^ 2
      ≤ ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun v => supDist u.1 v.1 = r), C ^ 2 / (r : ℝ) ^ 4 := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [Finset.mem_filter] at hv
        have := box4G_sq_le hIR n u v (by omega)
        rwa [hv.2] at this
    _ = (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun v => supDist u.1 v.1 = r)).card : ℝ) * (C ^ 2 / (r : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 216 * (r : ℝ) ^ 3 * (C ^ 2 / (r : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 216 * C ^ 2 * (1 / (r : ℝ)) := by
        have : (r : ℝ) ≠ 0 := by linarith
        field_simp

/-- **Closed annulus, harmonic form.** For `1 ≤ r₁`,
`∑_{r₁ ≤ ‖v - u‖_∞ ≤ r₂} G_n(u,v)² ≤ 216 C² ∑_{r = r₁}^{r₂} 1/r`. -/
theorem box4_closedAnnulus_bubble_le_harmonic {C : ℝ} (hIR : Box4IR C) (n : ℕ)
    (u : {v // v ∈ boxFinset 4 n}) {r₁ : ℕ} (h1 : 1 ≤ r₁) (r₂ : ℕ) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 ≤ r₂), box4G n u v ^ 2 ≤
      216 * C ^ 2 * ∑ r ∈ Finset.Icc r₁ r₂, (1 : ℝ) / r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => supDist u.1 v.1) (t := Finset.Icc r₁ r₂)
    (fun v hv => by rw [Finset.mem_filter] at hv; exact Finset.mem_Icc.2 hv.2)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr1 : 1 ≤ r := h1.trans (Finset.mem_Icc.1 hr).1
  refine le_trans (le_of_eq ?_) (box4_sphere_bubble_le hIR n u hr1)
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨h ▸ (Finset.mem_Icc.1 hr).1, h ▸ (Finset.mem_Icc.1 hr).2⟩, h⟩

/-- **4D critical bubble on a ball, uniform in `n` (`box4_bubble_le_log`).**
`∑_{‖v - u‖_∞ ≤ L} G_n(u,v)² ≤ 1 + 216 C² (log L + 1)`. -/
theorem box4_bubble_le_log {C : ℝ} (hIR : Box4IR C) (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (L : ℕ) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => supDist u.1 v.1 ≤ L), box4G n u v ^ 2 ≤
      1 + 216 * C ^ 2 * (Real.log L + 1) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter (fun v => supDist u.1 v.1 ≤ L))
    (fun v => v = u) (fun v => box4G n u v ^ 2)
  have hcentre : ∑ v ∈ ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v => supDist u.1 v.1 ≤ L)).filter (fun v => v = u), box4G n u v ^ 2 = 1 := by
    have : ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => supDist u.1 v.1 ≤ L)).filter (fun v => v = u) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        refine ⟨?_, rfl⟩
        rw [supDist_eq_zero_iff.2 rfl]; omega
    rw [this, Finset.sum_singleton, box4G_self, one_pow]
  have hrest : ∑ v ∈ ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v => supDist u.1 v.1 ≤ L)).filter (fun v => ¬ v = u), box4G n u v ^ 2 ≤
      216 * C ^ 2 * (Real.log L + 1) := by
    have hsub : ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => supDist u.1 v.1 ≤ L)).filter (fun v => ¬ v = u) =
        (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun v => 1 ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 ≤ L) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hL, hne⟩
        refine ⟨?_, hL⟩
        by_contra h0
        exact hne (Subtype.ext (supDist_eq_zero_iff.1 (by omega)))
      · rintro ⟨h1, hL⟩
        refine ⟨hL, fun h => ?_⟩
        subst h
        rw [supDist_eq_zero_iff.2 rfl] at h1
        omega
    rw [hsub]
    refine (box4_closedAnnulus_bubble_le_harmonic hIR n u le_rfl L).trans ?_
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      simp only [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 from one_pos), Finset.sum_empty,
        mul_zero, Nat.cast_zero, Real.log_zero, zero_add, mul_one]
      positivity
    · have h := sum_Icc_inv_le_log_div (r₁ := 1) le_rfl hL
      simp only [Nat.cast_one, div_one] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
  linarith

/-- **4D critical annulus bubble, uniform in `n` (`box4_annulus_bubble_le_log`).**
For `1 ≤ r₁ ≤ r₂`: `∑_{r₁ ≤ ‖v - u‖_∞ < r₂} G_n(u,v)² ≤ 216 C² (log (r₂/r₁) + 1)`. -/
theorem box4_annulus_bubble_le_log {C : ℝ} (hIR : Box4IR C) (n : ℕ)
    (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2 ≤
      216 * C ^ 2 * (Real.log ((r₂ : ℝ) / r₁) + 1) := by
  have hsub : (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) ⊆
      (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 ≤ r₂) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.1, hv.2.le⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => sq_nonneg _).trans ?_
  refine (box4_closedAnnulus_bubble_le_harmonic hIR n u h1 r₂).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_div h1 h12) (by positivity)

/-- **4D critical wide double bubble, uniform in `n` (`box4_wide_double_bubble_le`).** With
`A = A(u, r₁, r₂) = {r₁ ≤ ‖v - u‖_∞ < r₂}`:
`∑_{v, v' ∈ A} G_n(u,v)² G_n(v,v')² ≤ (∑_{v ∈ A} G_n(u,v)²) (1 + 216 C² (log (2 r₂) + 1))`. -/
theorem box4_wide_double_bubble_le {C : ℝ} (hIR : Box4IR C) (n : ℕ)
    (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
      ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
        box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
      (∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2) *
        (1 + 216 * C ^ 2 * (Real.log ((2 * r₂ : ℕ) : ℝ) + 1)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hsub : (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) ⊆
      (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      (fun v' => supDist v.1 v'.1 ≤ 2 * r₂) := by
    intro v' hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv' ⊢
    have := supDist_le_add v.1 u.1 v'.1
    rw [supDist_swap v.1 u.1] at this
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v' _ _ => sq_nonneg _).trans ?_
  exact box4_bubble_le_log hIR n v (2 * r₂)

/-- **All three 4D bubble bounds with the infrared constant of #25 (no hypothesis).** -/
theorem box4_bubble_bounds :
    ∃ C : ℝ, 0 < C ∧ Box4IR C ∧
      (∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (L : ℕ),
        ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun v => supDist u.1 v.1 ≤ L), box4G n u v ^ 2 ≤
        1 + 216 * C ^ 2 * (Real.log L + 1)) ∧
      (∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ), 1 ≤ r₁ → r₁ ≤ r₂ →
        ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2 ≤
        216 * C ^ 2 * (Real.log ((r₂ : ℝ) / r₁) + 1)) ∧
      (∀ (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ),
        ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
            (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
          ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
            (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
            box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
          (∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
            (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2) *
            (1 + 216 * C ^ 2 * (Real.log ((2 * r₂ : ℕ) : ℝ) + 1))) := by
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  exact ⟨C, hC, hIR, box4_bubble_le_log hIR, fun n u _ _ h1 h12 =>
    box4_annulus_bubble_le_log hIR n u h1 h12, box4_wide_double_bubble_le hIR⟩

end Bubble

end Triviality
end Ising
end StatMech
