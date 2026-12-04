/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoTargetSwitching
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCLocalAnnulusEvent

/-!
# Scale-dependent Chernoff and logarithmically sparse scales (P35-C5c)

PR #117 found that on dyadic annuli the re-rooted second moment grows like the scale index,
`E_u[N_k²] ≍ k` while `E_u[N_k] ≍ 1`, so #114's moment ratio holds at best with a
scale-dependent threshold `K k ≍ k`. Paley–Zygmund then gives the per-scale hitting constant
`c₀(k) = c² / K k ≍ 1/k`, and the constant-`c₀` Chernoff bounds of #103/#104/#108 no longer apply.
With #112's spacing `g = ⌊√#I⌋` the sum `Σ_{k ∈ S} 1/k` even tends to `0`.

This file carries the chain with a scale-dependent `c₀`.

## Proved without hypotheses

* `wInt_exp_hitCount_le_deficit_var` (any `Ω`, summable `w ≥ 0`, `c k ≤ 1`, `t ≥ 0`): with
  `a = 1 - e^{-t}` and rank weights `W_k = Π_{j ∈ I, j < k} (1 - a c_j)`,
  `Z[e^{-t N}] ≤ Π_{k ∈ I} (1 - a c_k) Z[1] + a Σ_{k ∈ I} W_k D_k(c_k)`.
* `sum_mul_chernoffRankWeight`: `Σ_{k ∈ I} a c_k W_k = 1 - Π_{k ∈ I} (1 - a c_k)` (telescoping),
  and `prod_one_sub_mul_le_exp`: `Π (1 - a c_k) ≤ exp(-a Σ c_k)`.
* `sum_fourCurrentReRootedFewSum_le_var` (finite graphs): if the summed deficit at scale `k` is at
  most `(c_k η₁ + e_k) Z[#(C₁ ∩ C₂)]`, then
  `Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ e^{t M} (exp(-a Σ c_k) + η₁ + Σ_k e_k) Z[#(C₁ ∩ C₂)]`.
  The part of the deficit proportional to `c_k` costs `η₁` in total (telescoping); the part that
  is not costs its sum over the scales.
* **Logarithmically sparse scales** `ivLogSparseScaleSet L`: every `g`-th regular scale with
  `g = max 1 ⌊√(log₂ #I)⌋`, `#I = ivScaleCount L`. The gap tends to `∞`
  (`tendsto_ivLogSparseGap`) and the harmonic sum diverges:
  `Tendsto (Σ_{k ∈ S} 1/(k+1)) atTop atTop` (`tendsto_sum_inv_ivLogSparseScaleSet`). The proof
  uses `k_i ≤ 2i + N₀` for the `i`-th regular scale (from `ivChi_regular_scales_ge`) and
  `log (T+1) ≤ Σ_{t < T} 1/(t+1)`, giving `Σ ≥ (g² - g) log 2 / (2g + N₀ + 1)`.

## Named Props and reductions

* `InfVol4SparseScaleMixingHitVar L S c η₁ e`: per chosen scale `k`, the summed deficit at
  `c k` is at most `(c k · η₁ R + e R k) Z[#(C₁ ∩ C₂)]`. Constant `c₀`, `η₁ = 0`, `e R k = η R`
  is #108's `InfVol4SparseScaleMixingHit` (`sparseScaleMixingHitVar_of_const`).
* `InfVol4AnnulusHitDeficitVar L S c η`: the single-annulus hit deficit at `c k` is at most
  `c k · η R · Z[#(C₁ ∩ C₂)]`.
* `annulusHitDeficitVar_of_upperK_lower`: #117's scale-dependent upper half (`K k > 0`, `η_U`)
  and #114's lower half (`c > 0`, `η_L`) give the hit deficit at `c k = c² / K k` with
  `η_U + η_L`. (Per scale this is #114's split, unchanged.)
* `sparseScaleMixingHitVar_of_hitDeficitVar_of_outerMixing`: plus #108's outer mixing `η₂`,
  the deficit Prop with `e R k = η₂ R`.
* `exists_reRootedClustering_of_sparseScaleMixingHitVar`: if `0 ≤ c ≤ 1`,
  `Σ_{k ∈ S R} c k → ∞`, `η₁ → 0` and `Σ_{k ∈ S R} e R k → 0`, there are `M → ∞` and `ε → 0`
  with `InfVol4ReRootedClustering L M ε`.

## Headlines

At `L R = ⌊R^{1/4}⌋`, `S R = ivLogSparseScaleSet (L R)`, `K k = C (k + 1)`, `c² ≤ C`:

* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_upperK_lower_logSparse`: #117's upper half
  at `K`, #114's lower half, #108's outer mixing with `#(S R) · η₂ R → 0` give the 4D block-spin
  Wick limit and `m₂ → ∞`.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_twoTarget_of_diagram_logSparse`: the same
  with the upper half replaced by #117's two named inputs, `AdcTwoTargetDecoupling` on every box
  and `InfVol4ThreeVertexDiagramBound` at `K k = C (k + 1)` (upper failure weight `0`).

## Form finding: the additive mixing error now costs `#S`

With a constant `c₀` (#104) the weights `W_k = ρ^{rank}` are geometric and an additive deficit
`η₂` per scale costs `η₂ / c₀` in total. With `c_k ≍ 1/k` and `g → ∞` the weights stay near `1`
on most chosen scales (`Σ_{j < k, j ∈ S} c_j ≍ (log k)/g → 0`), so an additive per-scale error
costs about `#S · η₂`. The hit-deficit part is proportional to `c_k` (#111's reduction gives
`c₀ · η`), so it still costs only `η₁`. Heuristically (not machine-checked): an outer-mixing
error decaying like `4^{-ε h}` with `h ≍ g/3` and `g = √(log #I)` does **not** beat
`#S ≍ #I / g`; harmonic divergence needs `g = o(log #I)` while additive summability needs
`g ≳ log #I`. A multiplicative mixing bound (error proportional to the hit weight at scale `k`)
would avoid this; that is the input to ask of ADC Thm 6.4. The per-scale error `e R k` in
`InfVol4SparseScaleMixingHitVar` is left general for that reason.

## Not done here

* `InfVol4ThreeVertexDiagramBound` at `K k = C (k + 1)` from #25 IR and #37 doubling: the
  diagram `D₃` contains a four-point function and a six-point function, which need upper bounds
  by two-point products (Lebowitz for the four-point function; no Gaussian `2n`-point upper bound
  is in the tree), and the ratio needs **lower** bounds on `G(x_i, u)` for every `u` in the box;
  then 4D lattice convolution estimates. None of that infrastructure exists yet.
* `AdcTwoTargetDecoupling` (P35-C5b, separate job), the lower half, outer mixing.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Sequential Chernoff with a scale-dependent constant -/

section Abstract

variable {Ω : Type*}

/-- **Rank weight** `W_k = Π_{j ∈ I, j < k} (1 - c_j a)`. -/
noncomputable def chernoffRankWeight (c : ℕ → ℝ) (a : ℝ) (I : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ j ∈ I.filter (· < k), (1 - c j * a)

lemma chernoffRankWeight_insert_self (c : ℕ → ℝ) (a : ℝ) {x : ℕ} {s : Finset ℕ}
    (hmin : ∀ y ∈ s, x < y) : chernoffRankWeight c a (insert x s) x = 1 := by
  unfold chernoffRankWeight
  rw [filter_insert_lt_min hmin, Finset.prod_empty]

lemma chernoffRankWeight_insert_of_mem (c : ℕ → ℝ) (a : ℝ) {x k : ℕ} {s : Finset ℕ}
    (hmin : ∀ y ∈ s, x < y) (hk : k ∈ s) :
    chernoffRankWeight c a (insert x s) k = (1 - c x * a) * chernoffRankWeight c a s k := by
  unfold chernoffRankWeight
  rw [filter_insert_lt_lt_of_mem hmin hk, Finset.prod_insert]
  intro hm
  exact lt_irrefl x (hmin x (Finset.mem_filter.1 hm).1)

lemma chernoffRankWeight_nonneg {c : ℕ → ℝ} {a : ℝ} (hc : ∀ j, 0 ≤ 1 - c j * a)
    (I : Finset ℕ) (k : ℕ) : 0 ≤ chernoffRankWeight c a I k :=
  Finset.prod_nonneg fun j _ => hc j

lemma chernoffRankWeight_le_one {c : ℕ → ℝ} {a : ℝ} (hc0 : ∀ j, 0 ≤ c j * a)
    (hc1 : ∀ j, c j * a ≤ 1) (I : Finset ℕ) (k : ℕ) : chernoffRankWeight c a I k ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => by linarith [hc1 j]) fun j _ => by linarith [hc0 j]

/-- **Telescoping:** `Σ_{k ∈ I} c_k a W_k = 1 - Π_{k ∈ I} (1 - c_k a)`. -/
theorem sum_mul_chernoffRankWeight (c : ℕ → ℝ) (a : ℝ) (I : Finset ℕ) :
    ∑ k ∈ I, c k * a * chernoffRankWeight c a I k = 1 - ∏ k ∈ I, (1 - c k * a) := by
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert x s hmin ih =>
    have hxs : x ∉ s := fun hx => lt_irrefl x (hmin x hx)
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs, chernoffRankWeight_insert_self c a hmin,
      Finset.sum_congr rfl fun k hk => by rw [chernoffRankWeight_insert_of_mem c a hmin hk]]
    have : ∑ k ∈ s, c k * a * ((1 - c x * a) * chernoffRankWeight c a s k) =
        (1 - c x * a) * ∑ k ∈ s, c k * a * chernoffRankWeight c a s k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, ih]
    ring

/-- `Π_{k ∈ I} (1 - c_k a) ≤ exp(-a Σ_{k ∈ I} c_k)` when every factor is nonnegative. -/
theorem prod_one_sub_mul_le_exp {c : ℕ → ℝ} {a : ℝ} (I : Finset ℕ)
    (hc : ∀ j ∈ I, 0 ≤ 1 - c j * a) :
    ∏ k ∈ I, (1 - c k * a) ≤ Real.exp (-(a * ∑ k ∈ I, c k)) := by
  calc ∏ k ∈ I, (1 - c k * a) ≤ ∏ k ∈ I, Real.exp (-(c k * a)) :=
        Finset.prod_le_prod₀ (fun j hj => hc j hj) fun j _ => by
          have := Real.add_one_le_exp (-(c j * a))
          linarith
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring

open Classical in
/-- **One Chernoff step** (the induction step of #103/#104 as a lemma, any constant `c₀`):
for `x` below every element of `s`, `t ≥ 0`, `a = 1 - e^{-t}`,
`Z[e^{-t N_{x ∪ s}}] ≤ (1 - c₀ a) Z[e^{-t N_s}] + a D_x(c₀)`. -/
theorem wInt_exp_hitCount_insert_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) (c₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) {x : ℕ} {s : Finset ℕ}
    (hmin : ∀ y ∈ s, x < y) :
    wInt w (fun ω => Real.exp (-t * (hitPattern E (insert x s) ω).card)) ≤
      (1 - c₀ * (1 - Real.exp (-t))) *
          wInt w (fun ω => Real.exp (-t * (hitPattern E s ω).card)) +
        (1 - Real.exp (-t)) * condHitDeficit w E (insert x s) c₀ x := by
  set a := 1 - Real.exp (-t) with ha_def
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hxs : x ∉ s := fun hx => lt_irrefl x (hmin x hx)
  have hDx : condHitDeficit w E (insert x s) c₀ x =
      ∑ T ∈ s.powerset, max 0
        (c₀ * wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
          wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0)) := by
    unfold condHitDeficit
    rw [filter_insert_lt_self hmin]
  have hpt : (fun ω => Real.exp (-t * (hitPattern E (insert x s) ω).card)) =
      fun ω => Real.exp (-t * (hitPattern E s ω).card) * (1 - a * (if E x ω then 1 else 0)) := by
    funext ω
    rw [card_hitPattern_insert E hxs ω, ha_def]
    split_ifs
    · rw [mul_add, Real.exp_add]; ring_nf
    · simp
  have h0 : (fun ω => Real.exp (-t * (hitPattern E s ω).card)) =
      fun ω => Real.exp (-t * (hitPattern E s ω).card) * (1 - 0 * (if E x ω then 1 else 0)) := by
    funext ω; ring
  rw [hpt, wInt_exp_step_decomp hw hw0 E x s t a, hDx, h0,
    wInt_exp_step_decomp hw hw0 E x s t 0, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  set Z := wInt w (fun ω => if hitPattern E s ω = T then 1 else 0)
  set ZE := wInt w (fun ω => if E x ω ∧ hitPattern E s ω = T then 1 else 0)
  have he0 : 0 < Real.exp (-t * T.card) := Real.exp_pos _
  have he1 : Real.exp (-t * T.card) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
  have hm0 : 0 ≤ max 0 (c₀ * Z - ZE) := le_max_left _ _
  have hm1 : c₀ * Z - ZE ≤ max 0 (c₀ * Z - ZE) := le_max_right _ _
  have hkey : Z - a * ZE ≤ (1 - c₀ * a) * (Z - 0 * ZE) + a * max 0 (c₀ * Z - ZE) := by
    nlinarith [mul_le_mul_of_nonneg_left hm1 ha0]
  calc Real.exp (-t * T.card) * (Z - a * ZE)
      ≤ Real.exp (-t * T.card) * ((1 - c₀ * a) * (Z - 0 * ZE) + a * max 0 (c₀ * Z - ZE)) :=
        mul_le_mul_of_nonneg_left hkey he0.le
    _ = (1 - c₀ * a) * (Real.exp (-t * T.card) * (Z - 0 * ZE)) +
          Real.exp (-t * T.card) * (a * max 0 (c₀ * Z - ZE)) := by ring
    _ ≤ (1 - c₀ * a) * (Real.exp (-t * T.card) * (Z - 0 * ZE)) + a * max 0 (c₀ * Z - ZE) := by
        have : 0 ≤ a * max 0 (c₀ * Z - ZE) := mul_nonneg ha0 hm0
        nlinarith

open Classical in
/-- **Sequential Chernoff with a scale-dependent constant.** For `c k ≤ 1` (all `k`), `t ≥ 0`,
`a = 1 - e^{-t}`:
`Z[e^{-t N}] ≤ Π_{k ∈ I} (1 - c_k a) Z[1] + a Σ_{k ∈ I} W_k D_k(c_k)`. -/
theorem wInt_exp_hitCount_le_deficit_var {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c : ℕ → ℝ} {t : ℝ} (hc : ∀ k, c k ≤ 1) (ht : 0 ≤ t) (I : Finset ℕ) :
    wInt w (fun ω => Real.exp (-t * (hitPattern E I ω).card)) ≤
      (∏ k ∈ I, (1 - c k * (1 - Real.exp (-t)))) * wInt w (fun _ => 1) +
        (1 - Real.exp (-t)) * ∑ k ∈ I, chernoffRankWeight c (1 - Real.exp (-t)) I k *
          condHitDeficit w E I (c k) k := by
  set a := 1 - Real.exp (-t) with ha_def
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
  have hρ : ∀ k, 0 ≤ 1 - c k * a := fun k => by
    rcases le_or_gt 0 (c k) with h | h
    · nlinarith [hc k]
    · nlinarith
  induction I using Finset.induction_on_min with
  | empty => simp [hitPattern]
  | insert x s hmin ih =>
    have hxs : x ∉ s := fun hx => lt_irrefl x (hmin x hx)
    have hstep := wInt_exp_hitCount_insert_le hw hw0 E (c x) ht hmin
    rw [← ha_def] at hstep
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, chernoffRankWeight_insert_self c a hmin,
      one_mul, Finset.sum_congr rfl fun k hk => by
        rw [chernoffRankWeight_insert_of_mem c a hmin hk, condHitDeficit_insert_of_mem hmin hk]]
    have hsum : ∑ k ∈ s, (1 - c x * a) * chernoffRankWeight c a s k *
          condHitDeficit w E s (c k) k =
        (1 - c x * a) * ∑ k ∈ s, chernoffRankWeight c a s k * condHitDeficit w E s (c k) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    have hρx : 0 ≤ 1 - c x * a := hρ x
    calc _ ≤ _ := hstep
      _ ≤ (1 - c x * a) * ((∏ k ∈ s, (1 - c k * a)) * wInt w (fun _ => 1) +
            a * ∑ k ∈ s, chernoffRankWeight c a s k * condHitDeficit w E s (c k) k) +
            a * condHitDeficit w E (insert x s) (c x) x := by
          have := mul_le_mul_of_nonneg_left ih hρx
          rw [mul_comm (c x) a] at this ⊢
          linarith
      _ = _ := by ring

end Abstract

/-! ## B. Finite graphs: summed deficits with a scale-dependent constant -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Finite-graph scale reduction with a scale-dependent constant.** For `0 ≤ c k ≤ 1`,
`t ≥ 0`, `η₁ ≥ 0`, `e k ≥ 0`: if for every `k ∈ I` the deficits at `c k` around all points sum
to at most `(c k η₁ + e k) Z[#(C₁ ∩ C₂)]`, then
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M] ≤ e^{t M} (exp(-a Σ_{k ∈ I} c k) + η₁ + Σ_{k ∈ I} e k) Z[#]`. -/
theorem sum_fourCurrentReRootedFewSum_le_var {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (I : Finset ℕ)
    (A : V → ℕ → Finset V) (x₁ x₃ : V) {c : ℕ → ℝ} {t η₁ : ℝ} {e : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) (ht : 0 ≤ t) (hη₁ : 0 ≤ η₁)
    (he : ∀ k, 0 ≤ e k)
    (h : ∀ k ∈ I, ∑ u : V, condHitDeficit (reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
      (fun k q => reRootedHit G A x₁ x₃ u k q) I (c k) k ≤
        (c k * η₁ + e k) * fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃) (M : ℝ) :
    ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u ≤
      Real.exp (t * M) * (Real.exp (-((1 - Real.exp (-t)) * ∑ k ∈ I, c k)) + η₁ +
        ∑ k ∈ I, e k) * fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  set a := 1 - Real.exp (-t) with ha_def
  set Zs := fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃
  set w := fun u => reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u
  set D := fun u k => condHitDeficit (w u) (fun k q => reRootedHit G A x₁ x₃ u k q) I (c k) k
  set W := chernoffRankWeight c a I
  set P := ∏ k ∈ I, (1 - c k * a)
  have ha0 : 0 ≤ a := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have ha1 : a ≤ 1 := by have := Real.exp_pos (-t); linarith
  have hca0 : ∀ k, 0 ≤ c k * a := fun k => mul_nonneg (hc0 k) ha0
  have hca1 : ∀ k, c k * a ≤ 1 := fun k =>
    (mul_le_of_le_one_right (hc0 k) ha1).trans (hc1 k)
  have hρ : ∀ k, 0 ≤ 1 - c k * a := fun k => by linarith [hca1 k]
  have hW0 : ∀ k, 0 ≤ W k := chernoffRankWeight_nonneg hρ I
  have hW1 : ∀ k, W k ≤ 1 := chernoffRankWeight_le_one hca0 hca1 I
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun k _ => hρ k
  have hZu := sum_wInt_reRootedWeight_le G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃
  have hZs : 0 ≤ Zs := le_trans (Finset.sum_nonneg fun u _ => wInt_nonneg
    (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u) fun _ => zero_le_one) hZu
  have htel := sum_mul_chernoffRankWeight c a I
  have hPexp : P ≤ Real.exp (-(a * ∑ k ∈ I, c k)) :=
    prod_one_sub_mul_le_exp I fun k _ => hρ k
  calc ∑ u : V, fourCurrentReRootedFewSum G β J A₁ B₁ A₂ B₂ I A M x₁ x₃ u
      ≤ ∑ u : V, Real.exp (t * M) * (P * wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ I, W k * D u k) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [fourCurrentReRootedFewSum_eq_wInt]
        exact wInt_hitCount_lt_le_of_mgf (summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
          (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u) _ ht I
          (wInt_exp_hitCount_le_deficit_var (summable_reRootedWeight G β J A₁ B₁ A₂ B₂ x₁ x₃ u)
            (reRootedWeight_nonneg G hβ hJ A₁ B₁ A₂ B₂ x₁ x₃ u) _ hc1 ht I) M
    _ = Real.exp (t * M) * (P * ∑ u : V, wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ I, W k * ∑ u : V, D u k) := by
        have hswap : ∑ u : V, ∑ k ∈ I, W k * D u k = ∑ k ∈ I, W k * ∑ u : V, D u k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap]
    _ ≤ Real.exp (t * M) * (P * Zs + a * ∑ k ∈ I, W k * ((c k * η₁ + e k) * Zs)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_left hZu hP0
        · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) ha0
          exact mul_le_mul_of_nonneg_left (h k hk) (hW0 k)
    _ = Real.exp (t * M) * (P + η₁ * (∑ k ∈ I, c k * a * W k) +
          a * ∑ k ∈ I, W k * e k) * Zs := by
        have : a * ∑ k ∈ I, W k * ((c k * η₁ + e k) * Zs) =
            (η₁ * (∑ k ∈ I, c k * a * W k) + a * ∑ k ∈ I, W k * e k) * Zs := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hZs
        have h1 : η₁ * (∑ k ∈ I, c k * a * W k) ≤ η₁ := by
          rw [htel]
          nlinarith
        have h2 : a * ∑ k ∈ I, W k * e k ≤ ∑ k ∈ I, e k := by
          have : ∑ k ∈ I, W k * e k ≤ ∑ k ∈ I, e k :=
            Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (he k) (hW1 k)
          have h0 : 0 ≤ ∑ k ∈ I, e k := Finset.sum_nonneg fun k _ => he k
          have h0' : 0 ≤ ∑ k ∈ I, W k * e k :=
            Finset.sum_nonneg fun k _ => mul_nonneg (hW0 k) (he k)
          nlinarith
        linarith

end FiniteGraph

/-! ## C. Logarithmically sparse scales -/

section LogSparse

/-- The gap `g = max 1 ⌊√(log₂ #I)⌋`, `#I = ivScaleCount L`. -/
noncomputable def ivLogSparseGap (L : ℕ) : ℕ := max 1 (Nat.sqrt (Nat.log 2 (ivScaleCount L)))

/-- **The logarithmically sparse family:** every `g`-th regular scale, `g = ivLogSparseGap L`. -/
noncomputable def ivLogSparseScaleSet (L : ℕ) : Finset ℕ :=
  sparseScales (ivLogSparseGap L) (ivScaleSet L)

lemma ivLogSparseScaleSet_subset (L : ℕ) : ivLogSparseScaleSet L ⊆ ivScaleSet L :=
  sparseScales_subset _ _

lemma ivLogSparseScaleSet_gap {L k j : ℕ} (hk : k ∈ ivLogSparseScaleSet L)
    (hj : j ∈ ivLogSparseScaleSet L) (hkj : k < j) : k + ivLogSparseGap L ≤ j :=
  sparseScales_gap hk hj hkj

lemma tendsto_nat_log_two_atTop : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2 ^ b)] with m hm
  exact Nat.le_log_of_pow_le (by norm_num) hm

/-- The gap tends to `∞` with `L`. -/
theorem tendsto_ivLogSparseGap {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ivLogSparseGap (L R)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _)
    (tendsto_sqrt_atTop.comp (tendsto_nat_log_two_atTop.comp (tendsto_ivScaleCount.comp hL)))

/-- `log (T + 1) ≤ Σ_{t < T} 1/(t+1)`. -/
lemma log_succ_le_sum_inv (T : ℕ) :
    Real.log ((T : ℝ) + 1) ≤ ∑ t ∈ Finset.range T, 1 / ((t : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hstep : Real.log (((T + 1 : ℕ) : ℝ) + 1) - Real.log ((T : ℝ) + 1) ≤
        1 / ((T : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hT.ne']
      have hq : 0 < (((T + 1 : ℕ) : ℝ) + 1) / ((T : ℝ) + 1) := by positivity
      refine (Real.log_le_sub_one_of_pos hq).trans (le_of_eq ?_)
      push_cast
      field_simp
      ring
    linarith

/-- The `i`-th regular scale (in increasing order) is at most `2 i + N₀`. -/
theorem orderEmbOfFin_ivScaleSet_le {N₀ : ℕ}
    (hN₀ : ∀ N : ℕ, N ≤ 2 * ((Finset.range N).filter IvRegularScale).card + N₀) (L : ℕ)
    (i : Fin (ivScaleSet L).card) : (ivScaleSet L).orderEmbOfFin rfl i ≤ 2 * i + N₀ := by
  classical
  have hsub : (Finset.range ((ivScaleSet L).orderEmbOfFin rfl i)).filter IvRegularScale ⊆
      (Finset.univ.filter fun j : Fin (ivScaleSet L).card => j < i).image
        ((ivScaleSet L).orderEmbOfFin rfl) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hkI : k ∈ ivScaleSet L := by
      have hei : (ivScaleSet L).orderEmbOfFin rfl i ∈ ivScaleSet L :=
        Finset.orderEmbOfFin_mem _ rfl i
      unfold ivScaleSet at hei ⊢
      rw [Finset.mem_filter, Finset.mem_range] at hei ⊢
      exact ⟨hk.1.trans hei.1, hk.2⟩
    have hrange : k ∈ Set.range ((ivScaleSet L).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hkI
    obtain ⟨j, rfl⟩ := hrange
    refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact ((ivScaleSet L).orderEmbOfFin rfl).lt_iff_lt.1 hk.1
  have hcard := Finset.card_le_card hsub
  have hcard2 : ((Finset.univ.filter fun j : Fin (ivScaleSet L).card => j < i).image
      ((ivScaleSet L).orderEmbOfFin rfl)).card ≤ (i : ℕ) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have := hN₀ ((ivScaleSet L).orderEmbOfFin rfl i)
  omega

/-- **Harmonic lower bound for every-`g`-th regular scale:**
`log (#I / g + 1) / (2 g + N₀ + 1) ≤ Σ_{k ∈ sparseScales g I} 1/(k+1)`, `I = ivScaleSet L`. -/
theorem log_div_le_sum_inv_sparseScales {N₀ : ℕ}
    (hN₀ : ∀ N : ℕ, N ≤ 2 * ((Finset.range N).filter IvRegularScale).card + N₀) (L : ℕ)
    {g : ℕ} (hg : 0 < g) :
    Real.log (((ivScaleSet L).card / g : ℕ) + 1) / (2 * g + N₀ + 1) ≤
      ∑ k ∈ sparseScales g (ivScaleSet L), 1 / ((k : ℝ) + 1) := by
  classical
  set I := ivScaleSet L
  set T := I.card / g
  have hlt : ∀ t, t < T → g * t < I.card := fun t h =>
    calc g * t < g * T := by gcongr
      _ ≤ I.card := Nat.mul_div_le _ _
  set f : ℕ → ℕ := fun t => if h : g * t < I.card then I.orderEmbOfFin rfl ⟨g * t, h⟩ else 0
  have hinj : Set.InjOn f (Finset.range T : Set ℕ) := by
    intro t ht t' ht' h
    simp only [Finset.coe_range, Set.mem_Iio] at ht ht'
    simp only [f, dite_eq_left (hlt t ht), dite_eq_left (hlt t' ht')] at h
    have := Fin.mk.inj_iff.1 ((I.orderEmbOfFin rfl).injective h)
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hsum : ∑ k ∈ sparseScales g I, 1 / ((k : ℝ) + 1) =
      ∑ t ∈ Finset.range T, 1 / ((f t : ℝ) + 1) := Finset.sum_image hinj
  rw [hsum]
  have hD : (0 : ℝ) < 2 * g + N₀ + 1 := by positivity
  rw [div_le_iff₀ hD]
  refine (log_succ_le_sum_inv T).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  have hft : (f t : ℝ) ≤ 2 * (g * t) + N₀ := by
    have := orderEmbOfFin_ivScaleSet_le hN₀ L ⟨g * t, hlt t ht'⟩
    simp only [f, dite_eq_left (hlt t ht')]
    exact_mod_cast this
  have hf0 : (0 : ℝ) < (f t : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hf0, one_mul]
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- `2^{g² - g} ≤ n / g` when `1 ≤ g` and `g² ≤ log₂ n`, `n ≠ 0`. -/
lemma two_pow_le_div_of_sq_le_log {n g : ℕ} (hn : n ≠ 0) (hg : 0 < g)
    (hgl : g * g ≤ Nat.log 2 n) : 2 ^ (g * g - g) ≤ n / g := by
  rw [Nat.le_div_iff_mul_le hg]
  have hg2 : g ≤ 2 ^ g := (Nat.lt_two_pow_self).le
  have hgg : g ≤ g * g := Nat.le_mul_of_pos_left g hg
  calc 2 ^ (g * g - g) * g ≤ 2 ^ (g * g - g) * 2 ^ g := Nat.mul_le_mul_left _ hg2
    _ = 2 ^ (g * g) := by rw [← pow_add, Nat.sub_add_cancel hgg]
    _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hgl
    _ ≤ n := Nat.pow_log_le_self 2 hn

/-- **The harmonic sum over the logarithmically sparse scales diverges.** -/
theorem tendsto_sum_inv_ivLogSparseScaleSet {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun R => ∑ k ∈ ivLogSparseScaleSet (L R), 1 / ((k : ℝ) + 1)) atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := ivChi_regular_scales_ge
  set g : ℕ → ℕ := fun R => ivLogSparseGap (L R) with hg
  have hgt : Tendsto g atTop atTop := tendsto_ivLogSparseGap hL
  have hnt : Tendsto (fun R => ivScaleCount (L R)) atTop atTop := tendsto_ivScaleCount.comp hL
  -- lower bound `(g - 1) log 2 / (N₀ + 3)` eventually
  have hlow : ∀ᶠ R in atTop, ((g R : ℝ) - 1) * Real.log 2 / (N₀ + 3) ≤
      ∑ k ∈ ivLogSparseScaleSet (L R), 1 / ((k : ℝ) + 1) := by
    have hsq : Tendsto (fun R => Nat.sqrt (Nat.log 2 (ivScaleCount (L R)))) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_nat_log_two_atTop.comp hnt)
    filter_upwards [hsq.eventually_ge_atTop 1, hnt.eventually_ge_atTop 1] with R hR1 hRn
    set n := ivScaleCount (L R)
    have hgR : g R = Nat.sqrt (Nat.log 2 n) := by
      simp only [hg, ivLogSparseGap]
      exact max_eq_right hR1
    have hg0 : 0 < g R := by rw [hgR]; exact hR1
    have hgl : g R * g R ≤ Nat.log 2 n := by rw [hgR]; exact Nat.sqrt_le _
    have hpow := two_pow_le_div_of_sq_le_log (by omega) hg0 hgl
    have hmain := log_div_le_sum_inv_sparseScales hN₀ (L R) hg0
    rw [ivScaleSet_card] at hmain
    refine le_trans ?_ hmain
    -- `(g - 1) log 2 / (N₀ + 3) ≤ log(n/g + 1) / (2g + N₀ + 1)`
    have hlog : ((g R * g R - g R : ℕ) : ℝ) * Real.log 2 ≤ Real.log (((n / g R : ℕ) : ℝ) + 1) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      have : ((2 : ℝ) ^ (g R * g R - g R)) ≤ ((n / g R : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
    have hcast : ((g R * g R - g R : ℕ) : ℝ) = (g R : ℝ) * ((g R : ℝ) - 1) := by
      rw [Nat.cast_sub (Nat.le_mul_of_pos_left _ hg0)]
      push_cast
      ring
    rw [hcast] at hlog
    have hg1 : (1 : ℝ) ≤ g R := by exact_mod_cast hg0
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hD : (0 : ℝ) < 2 * g R + N₀ + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) hD]
    have hk : ((g R : ℝ) - 1) * Real.log 2 * (2 * g R + N₀ + 1) ≤
        (g R : ℝ) * ((g R : ℝ) - 1) * Real.log 2 * (N₀ + 3) := by
      have h0 : 0 ≤ ((g R : ℝ) - 1) * Real.log 2 := mul_nonneg (by linarith) hl2.le
      have : (2 * (g R : ℝ) + N₀ + 1) ≤ (g R : ℝ) * (N₀ + 3) := by
        have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
        nlinarith
      nlinarith
    nlinarith
  have hup : Tendsto (fun R => ((g R : ℝ) - 1) * Real.log 2 / (N₀ + 3)) atTop atTop := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Tendsto (fun R => (g R : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hgt)
    have h2 := (h1.atTop_mul_const hl2)
    exact h2.atTop_div_const (by positivity)
  exact tendsto_atTop_mono' atTop hlow hup

end LogSparse

/-! ## D. Infinite volume: scale-dependent Props and the reduction -/

section InfiniteVolume

/-- **Named Prop (P35-C5c): sparse-scale hitting with a scale-dependent constant.** As #108's
`InfVol4SparseScaleMixingHit L S c₀ η`, with the deficit at scale `k` taken at `c k` and bounded
by `(c k · η₁ R + e R k) · Z[#(C₁ ∩ C₂)]`: a part proportional to `c k` plus a per-scale error. -/
def InfVol4SparseScaleMixingHitVar (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c : ℕ → ℝ) (η₁ : ℕ → ℝ)
    (e : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          condHitDeficit
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (fun k q => reRootedHit (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q)
            (S R) (c k) k ≤
        (c k * η₁ R + e R k) * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n))
          (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **Consistency:** #108's constant-`c₀` Prop is the case `c ≡ c₀`, `η₁ ≡ 0`, `e R k = η R`. -/
theorem sparseScaleMixingHitVar_of_const {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {c₀ : ℝ}
    {η : ℕ → ℝ} (h : InfVol4SparseScaleMixingHit L S c₀ η) :
    InfVol4SparseScaleMixingHitVar L S (fun _ => c₀) (fun _ => 0) fun R _ => η R := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk
  simpa using hn h₁ h₂ h₃ h₄ k hk

open Classical in
/-- **Named Prop (P35-C5c): single-annulus hit deficit at a scale-dependent constant.** For
every chosen scale `k`,
`Σ_u (c k · Z_u[1] - Z_u[A_k(u) meets C₁ ∩ C₂])⁺ ≤ c k · η R · Z[#(C₁ ∩ C₂)]`. -/
def InfVol4AnnulusHitDeficitVar (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (c : ℕ → ℝ) (η : ℕ → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          max 0 (c k * wInt
              (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
                (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
                (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
                ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u) (fun _ => 1) -
            wInt
              (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
                (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
                (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
                ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
              (fun q => if reRootedHit (graphS 4 (boxFinset 4 n))
                  (fun u k => ivAnnulus n u.1 k) ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q then 1 else 0)) ≤
        c k * η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- **Reduction (#114 split, scale by scale):** #117's scale-dependent upper half with
thresholds `K k > 0` and #114's lower half with `c > 0` give the hit deficit at
`c k = c² / K k` with `η_U + η_L`. -/
theorem annulusHitDeficitVar_of_upperK_lower {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {c : ℝ}
    {K : ℕ → ℝ} (hc : 0 < c) (hK : ∀ k, 0 < K k) {ηU ηL : ℕ → ℝ}
    (hU : InfVol4ReRootedSecondMomentUpperK L S K ηU)
    (hL : InfVol4ReRootedFirstMomentLower L S c ηL) :
    InfVol4AnnulusHitDeficitVar L S (fun k => c ^ 2 / K k) fun R => ηU R + ηL R := by
  filter_upwards [hU, hL] with R hUR hLR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hUR x₁ x₂ x₃ x₄ hsep, hLR x₁ x₂ x₃ x₄ hsep] with n hUn hLn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hc0 : 0 ≤ c ^ 2 / K k := div_nonneg (sq_nonneg c) (hK k).le
  refine (Finset.sum_le_sum fun u _ => (reRooted_hitDeficit_le G betaC_four_pos.le hJ
    _ _ _ _ (fun u k => ivAnnulus n u.1 k) _ _ u k hc0).trans
    (mul_le_mul_of_nonneg_left (momentRatioBad_le_upper_add_lower
      (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
      (reRootedAnnulusCard_nonneg G (fun u k => ivAnnulus n u.1 k) _ _ u k)
      (reRootedAnnulusCard_le G (fun u k => ivAnnulus n u.1 k) _ _ u k) hc (hK k)) hc0)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hUn h₁ h₂ h₃ h₄ k hk) (hLn h₁ h₂ h₃ h₄ k hk)) hc0

/-- **Split with outer mixing:** the scale-dependent hit deficit and #108's outer mixing `η₂`
give the scale-dependent deficit Prop with `e R k = η₂ R`. -/
theorem sparseScaleMixingHitVar_of_hitDeficitVar_of_outerMixing {L : ℕ → ℕ}
    {S : ℕ → Finset ℕ} {c : ℕ → ℝ} {η₁ η₂ : ℕ → ℝ} (h₁ : InfVol4AnnulusHitDeficitVar L S c η₁)
    (h₂ : InfVol4AnnulusOuterMixing L S η₂) :
    InfVol4SparseScaleMixingHitVar L S c η₁ fun R _ => η₂ R := by
  classical
  filter_upwards [h₁, h₂] with R hR₁ hR₂ x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR₁ x₁ x₂ x₃ x₄ hsep, hR₂ x₁ x₂ x₃ x₄ hsep] with n hn₁ hn₂ g₁ g₂ g₃ g₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have a := hn₁ g₁ g₂ g₃ g₄ k hk
  have b := hn₂ g₁ g₂ g₃ g₄ k hk
  rw [add_mul]
  refine le_trans (Finset.sum_le_sum fun u _ => condHitDeficit_le_hit_add_mixing
    (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
    (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ (S R) (c k) k) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add a b

/-- **Reduction:** for `S R ⊆ ivScaleSet (L R)`, `0 ≤ c ≤ 1`, `t ≥ 0`, `η₁ ≥ 0`, `e ≥ 0` and
any `M`, the scale-dependent Prop gives the re-rooted clustering Prop with
`ε R = e^{t M R} (exp(-a Σ_{k ∈ S R} c k) + η₁ R + Σ_{k ∈ S R} e R k)`, `a = 1 - e^{-t}`. -/
theorem infVol4ReRootedClustering_of_sparseScaleMixingHitVar {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {η₁ : ℕ → ℝ} {e : ℕ → ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (he : ∀ R k, 0 ≤ e R k) (M : ℕ → ℝ) (h : InfVol4SparseScaleMixingHitVar L S c η₁ e) :
    InfVol4ReRootedClustering L M fun R =>
      Real.exp (t * M R) * (Real.exp (-((1 - Real.exp (-t)) * ∑ k ∈ S R, c k)) + η₁ R +
        ∑ k ∈ S R, e R k) := by
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine le_trans (Finset.sum_le_sum fun u _ => fourCurrentReRootedFewSum_anti G
    betaC_four_pos.le hJ _ _ _ _ (hS R) _ (M R) _ _ u) ?_
  exact sum_fourCurrentReRootedFewSum_le_var _ betaC_four_pos.le hJ _ _ _ _ _ _ _ _ hc0 hc1 ht
    (hη₁ R) (he R) (hn h₁ h₂ h₃ h₄) (M R)

/-- **Reduction with a vanishing error:** for `S R ⊆ ivScaleSet (L R)`, `0 ≤ c ≤ 1`,
`Σ_{k ∈ S R} c k → ∞`, `η₁ ≥ 0`, `η₁ → 0`, `e ≥ 0`, `Σ_{k ∈ S R} e R k → 0`, there are `M > 0`
with `M → ∞` and `ε ≥ 0` with `ε → 0` such that `InfVol4ReRootedClustering L M ε`. -/
theorem exists_reRootedClustering_of_sparseScaleMixingHitVar {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ R, S R ⊆ ivScaleSet (L R)) {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (hct : Tendsto (fun R => ∑ k ∈ S R, c k) atTop atTop) {η₁ : ℕ → ℝ} {e : ℕ → ℕ → ℝ}
    (hη₁ : ∀ R, 0 ≤ η₁ R) (he : ∀ R k, 0 ≤ e R k) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (het : Tendsto (fun R => ∑ k ∈ S R, e R k) atTop (nhds 0))
    (h : InfVol4SparseScaleMixingHitVar L S c η₁ e) :
    ∃ M ε : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ InfVol4ReRootedClustering L M ε := by
  set a := 1 - Real.exp (-1) with ha
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have ha0 : 0 < a := by simp only [a]; linarith
  set f : ℕ → ℝ := fun R => Real.exp (-(a * ∑ k ∈ S R, c k)) + η₁ R + ∑ k ∈ S R, e R k
    with hf
  have hf0 : ∀ R, 0 < f R := fun R => by
    have := hη₁ R
    have := Finset.sum_nonneg fun k (_ : k ∈ S R) => he R k
    have := Real.exp_pos (-(a * ∑ k ∈ S R, c k))
    simp only [hf]; linarith
  have hft : Tendsto f atTop (nhds 0) := by
    have h1 : Tendsto (fun R => Real.exp (-(a * ∑ k ∈ S R, c k))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hct.const_mul_atTop ha0))
    simpa [hf] using (h1.add hη₁t).add het
  set g : ℕ → ℝ := fun R => Real.sqrt (f R) with hg
  have hg0 : ∀ R, 0 < g R := fun R => Real.sqrt_pos.2 (hf0 R)
  have hgsq : ∀ R, g R ^ 2 = f R := fun R => Real.sq_sqrt (hf0 R).le
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hft
    rw [Real.sqrt_zero] at this
    exact this
  set M : ℕ → ℝ := fun R => max 1 (Real.log (g R)⁻¹) with hM
  refine ⟨M, fun R => Real.exp (1 * M R) * f R,
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_,
    infVol4ReRootedClustering_of_sparseScaleMixingHitVar hS hc0 hc1 zero_le_one hη₁ he M h⟩
  · have hg' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg'.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · exact mul_nonneg (Real.exp_pos _).le (hf0 R).le
  · have hup : Tendsto (fun R => Real.exp 1 * f R + g R) atTop (nhds 0) := by
      simpa using (hft.const_mul (Real.exp 1)).add hgt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => mul_nonneg (Real.exp_pos _).le (hf0 R).le) fun R => ?_
    calc Real.exp (1 * M R) * f R
        = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [one_mul, hgsq]
      _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
      _ = Real.exp 1 * f R + g R := by rw [hgsq]

/-- **Headline (scale-dependent sparse Prop):** at `L R = ⌊R^{1/4}⌋`, for
`S R ⊆ ivScaleSet (L R)`, `0 ≤ c ≤ 1` with `Σ_{k ∈ S R} c k → ∞`, the scale-dependent Prop with
`η₁ → 0` and `Σ_{k ∈ S R} e R k → 0` gives the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_sparseScaleMixingHitVar
    {S : ℕ → Finset ℕ} (hS : ∀ R, S R ⊆ ivScaleSet (Nat.sqrt (Nat.sqrt R))) {c : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    (hct : Tendsto (fun R => ∑ k ∈ S R, c k) atTop atTop) {η₁ : ℕ → ℝ} {e : ℕ → ℕ → ℝ}
    (hη₁ : ∀ R, 0 ≤ η₁ R) (he : ∀ R k, 0 ≤ e R k) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (het : Tendsto (fun R => ∑ k ∈ S R, e R k) atTop (nhds 0))
    (h : InfVol4SparseScaleMixingHitVar (fun R => Nat.sqrt (Nat.sqrt R)) S c η₁ e) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨M, ε, hM, hMt, hε, hεt, hcl⟩ :=
    exists_reRootedClustering_of_sparseScaleMixingHitVar hS hc0 hc1 hct hη₁ he hη₁t het h
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε hMt hεt hcl

/-! ### Linear thresholds `K k = C (k + 1)` on the logarithmically sparse scales -/

/-- The linear threshold `K k = C (k + 1)`. -/
noncomputable def ivLinearK (C : ℝ) (k : ℕ) : ℝ := C * ((k : ℝ) + 1)

lemma ivLinearK_pos {C : ℝ} (hC : 0 < C) (k : ℕ) : 0 < ivLinearK C k := by
  unfold ivLinearK; positivity

lemma div_ivLinearK_nonneg (c : ℝ) {C : ℝ} (hC : 0 < C) (k : ℕ) :
    0 ≤ c ^ 2 / ivLinearK C k :=
  div_nonneg (sq_nonneg c) (ivLinearK_pos hC k).le

lemma div_ivLinearK_le_one {c C : ℝ} (hC : 0 < C) (hcC : c ^ 2 ≤ C) (k : ℕ) :
    c ^ 2 / ivLinearK C k ≤ 1 := by
  rw [div_le_one (ivLinearK_pos hC k)]
  unfold ivLinearK
  have : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  nlinarith

/-- **`Σ c²/K(k)` diverges on the logarithmically sparse scales.** -/
theorem tendsto_sum_div_ivLinearK {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) :
    Tendsto (fun R => ∑ k ∈ ivLogSparseScaleSet (L R), c ^ 2 / ivLinearK C k) atTop atTop := by
  have h := (tendsto_sum_inv_ivLogSparseScaleSet hL).const_mul_atTop
    (div_pos (pow_pos hc 2) hC)
  refine h.congr fun R => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold ivLinearK
  have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp

/-- **Headline (P35-C5c, upper and lower halves):** at `L R = ⌊R^{1/4}⌋` and
`S R = ivLogSparseScaleSet (L R)`, for `c > 0`, `C > 0`, `c² ≤ C`: #117's scale-dependent upper
half at `K k = C (k + 1)` (`η_U → 0`), #114's lower half at `c` (`η_L → 0`) and #108's outer
mixing with `#(S R) · η₂ R → 0` give the 4D block-spin Wick limit and `m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_upperK_lower_logSparse {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hcC : c ^ 2 ≤ C) {ηU ηL η₂ : ℕ → ℝ} (hηU : ∀ R, 0 ≤ ηU R)
    (hηL : ∀ R, 0 ≤ ηL R) (hη₂ : ∀ R, 0 ≤ η₂ R) (hηUt : Tendsto ηU atTop (nhds 0))
    (hηLt : Tendsto ηL atTop (nhds 0))
    (hη₂t : Tendsto (fun R => (ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))).card * η₂ R)
      atTop (nhds 0))
    (hU : InfVol4ReRootedSecondMomentUpperK (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) (ivLinearK C) ηU)
    (hL : InfVol4ReRootedFirstMomentLower (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) c ηL)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL4 : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  refine adc_4d_infinite_volume_block_wick_tendsto_zero_of_sparseScaleMixingHitVar
    (fun R => ivLogSparseScaleSet_subset _) (div_ivLinearK_nonneg c hC)
    (div_ivLinearK_le_one hC hcC) (tendsto_sum_div_ivLinearK hL4 hc hC)
    (fun R => add_nonneg (hηU R) (hηL R)) (fun R _ => hη₂ R) (by simpa using hηUt.add hηLt)
    ?_ (sparseScaleMixingHitVar_of_hitDeficitVar_of_outerMixing
      (annulusHitDeficitVar_of_upperK_lower hc (ivLinearK_pos hC) hU hL) hmix)
  refine hη₂t.congr fun R => ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **Headline (P35-C5c, via #117's two named inputs):** as
`adc_4d_infinite_volume_block_wick_tendsto_zero_of_upperK_lower_logSparse`, with the upper half
replaced by `AdcTwoTargetDecoupling` on every box and `InfVol4ThreeVertexDiagramBound` at
`K k = C (k + 1)` (upper failure weight `0`). -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_twoTarget_of_diagram_logSparse
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hcC : c ^ 2 ≤ C) {ηL η₂ : ℕ → ℝ}
    (hηL : ∀ R, 0 ≤ ηL R) (hη₂ : ∀ R, 0 ≤ η₂ R) (hηLt : Tendsto ηL atTop (nhds 0))
    (hη₂t : Tendsto (fun R => (ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))).card * η₂ R)
      atTop (nhds 0))
    (hD : ∀ n : ℕ, AdcTwoTargetDecoupling (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) (ivLinearK C))
    (hL : InfVol4ReRootedFirstMomentLower (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) c ηL)
    (hmix : InfVol4AnnulusOuterMixing (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivLogSparseScaleSet (Nat.sqrt (Nat.sqrt R))) η₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_of_upperK_lower_logSparse hc hC hcC
    (fun _ => le_rfl) hηL hη₂ tendsto_const_nhds hηLt hη₂t
    (reRootedSecondMomentUpperK_of_twoTarget_of_diagram hD hdiag) hL hmix

end InfiniteVolume

end Triviality
end Ising
end StatMech
