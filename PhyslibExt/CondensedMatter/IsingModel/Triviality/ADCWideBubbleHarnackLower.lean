/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D

/-!
# Wide bubble lower bound under a Harnack comparison; global count versus shell count (P35-C14b)

## Part 1. The bubble lower bound under an explicit Harnack comparison

#138 (`reRooted_pairConnCount_ratio_ge`) gives, on every finite ferromagnetic graph,

  `Z_u[1] · Σ_{v ∈ W} G(x₁,v) G(x₃,v) G(u,v)² ≤ G(x₁,u) G(x₃,u) · Z_u[N_W]`.

If `G(x₁,v) ≥ c₁ G(x₁,u)` and `G(x₃,v) ≥ c₃ G(x₃,u)` for every `v ∈ W` (`c₁, c₃ ≥ 0`), the
source factors cancel and `reRooted_pairConnCount_ge_of_harnack` proves

  `c₁ c₃ · (Σ_{v ∈ W} G(u,v)²) · Z_u[1] ≤ Z_u[N_W]`.

When `G(x₁,u) G(x₃,u) = 0` the normalization `Z_u[1]` vanishes, so no division is needed.

At `β_c(4)` on `B_n` (`ivRW_pairConnCount_ge_of_harnack`), with `Φ = freePhysTwoPoint 4 (β_c 4)`
and the comparison stated for `Φ`: eventually in `n`, for sources, root and `W` inside `B_M`,

  `(1/2)⁶ c₁ c₃ · (Σ_{v ∈ W} Φ(v-u)²) · Z_u[1] ≤ Z_u[N_W]`.

The lower side uses #138's interior bound `G_{B_n} ≥ (1/2) Φ` on `B_M`
(`ivRW_pairConnCount_ge_freePhys`); the normalization uses `G_{B_n}(a,b) ≤ Φ(b-a)`
(`freeCorr_le_freePhysTwoPoint_sub`).

**The comparison stays a hypothesis.** #135 proves Harnack only across runs of regular scales.
`ivRW_pairConnCount_ge_of_regularRuns` discharges the comparison there, with
`cᵢ = (4⁶)^{-jᵢ}` (`harnack_of_regular_run`): if scales `kᵢ, …, kᵢ+jᵢ-1` are regular, `u - xᵢ`
has a coordinate `≥ 4^{kᵢ}` and every `v - xᵢ` (`v ∈ W`) has all coordinates `≤ 4^{kᵢ+jᵢ-1}`.
Which scales are regular is not known; #135 shows only that they have positive density.

## Part 2. Global count versus shell count (finite graphs, exact)

#138's count `pairConnCount W u` asks `u ↔ v` in the full summed currents; #122 / #132's
`ivWideShellCount` asks that `v` lies on a crossing cluster of the shell-restricted currents.
Neither is below the other in general. The bridge is a walk argument:

* `exists_shellExit` (any finite graph, any `1`-Lipschitz height `f`): if `v ↔ w` in `m`,
  `lo ≤ f v < hi` and `f w ≤ lo`, then `v` is joined, by `m` restricted to the edges with both
  ends in `[lo, hi)`, to a vertex at height `lo` or at height `hi - 1`.
* `ivShell_exit`: with `f = ‖· - u‖_∞` and `w = u`, a `v` in the shell `[r₁, r₂)` connected to
  `u` reaches the inner sphere `r₁` or the outer sphere `r₂ - 1` inside the shell.
* `ivShellOneSided_of_not_crosses`: so if `v ↔ u` but `v` does not cross the shell, its shell
  cluster touches **exactly one** of the two spheres (`ivShellOneSided`).

The exact decomposition `pairConnCount_eq_cross_add_not` splits the global count into the `v`
that also cross in both currents and the rest; `pairConnCount_le_wideShell_add_err` bounds

  `N_W ≤ N^{sh}_W + Err₁ + Err₂`,   `Errᵢ = #{v ∈ W : u ↔ v in mᵢ, v one-sided in the shell}`,

for `W` inside the block annuli and inside the shell. Integrated against `ivRW`
(`wInt_ivRW_pairConnCount_le`) and combined with Part 1, `ivRW_wideShell_add_err_ge_of_harnack`
gives

  `(1/2)⁶ c₁ c₃ (Σ_{v ∈ W} Φ(v-u)²) Z_u[1] ≤ Z_u[N^{sh}_W] + Z_u[Err₁] + Z_u[Err₂]`.

The error terms are isolated, not bounded: bounding `Z_u[Errᵢ]` is the remaining step towards
`InfVol4WideFirstMomentLowerOn` (#132).

## Not done here

* No bound on the one-sided error `Z_u[Errᵢ]`.
* No use of #136's gradient bound: the comparison is a hypothesis, discharged only on regular runs.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, Section 6.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## Part 1: the bubble lower bound under a Harnack comparison -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `Z_u[N_W] ≥ 0`. -/
lemma wInt_reRooted_pairConnCount_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    0 ≤ wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
      (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) :=
  wInt_nonneg (reRootedWeight_nonneg G hβ hJ _ _ _ _ _ _ _)
    fun _ => pairConnCount_nonneg G _ _ _ _

open Classical in
/-- **Wide bubble lower bound under a Harnack comparison (finite graphs):** if
`G(x₁,v) ≥ c₁ G(x₁,u)` and `G(x₃,v) ≥ c₃ G(x₃,u)` on `W`, with `c₃ ≥ 0` (for `c₁ < 0` the
bound is trivial), then
`c₁ c₃ · (Σ_{v ∈ W} G(u,v)²) · Z_u[1] ≤ Z_u[N_W]`. -/
theorem reRooted_pairConnCount_ge_of_harnack {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) {c₁ c₃ : ℝ}
    (hc₃ : 0 ≤ c₃)
    (h₁ : ∀ v ∈ W, c₁ * twoPt G β J x₁ u ≤ twoPt G β J x₁ v)
    (h₃ : ∀ v ∈ W, c₃ * twoPt G β J x₃ u ≤ twoPt G β J x₃ v) :
    c₁ * c₃ * (∑ v ∈ W, twoPt G β J u v ^ 2) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) ≤
      wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) := by
  set Z1 := wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1)
    with hZ1d
  set ZN := wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
    (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2))
  have hn := twoPt_nonneg_fm G hβ hJ
  have hZN : 0 ≤ ZN := wInt_reRooted_pairConnCount_nonneg G hβ hJ x₁ x₂ x₃ x₄ u W
  set a := twoPt G β J x₁ u * twoPt G β J x₃ u with ha_def
  have ha : 0 ≤ a := mul_nonneg (hn _ _) (hn _ _)
  have hZ1 : Z1 = (currentSum G β J ∅) ^ 4 * (twoPt G β J u x₂ * twoPt G β J u x₄) * a := by
    rw [hZ1d, wInt_reRooted_one_eq G hβ hJ, ha_def]; ring
  have hZ1n : 0 ≤ Z1 := by
    rw [hZ1]; have := hn u x₂; have := hn u x₄; positivity
  have hratio := reRooted_pairConnCount_ratio_ge G hβ hJ x₁ x₂ x₃ x₄ u W
  -- the Harnack comparison, summed
  have hsum : c₁ * c₃ * a * (∑ v ∈ W, twoPt G β J u v ^ 2) ≤
      ∑ v ∈ W, twoPt G β J x₁ v * twoPt G β J x₃ v * twoPt G β J u v ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have e : c₁ * c₃ * a * twoPt G β J u v ^ 2 =
        (c₁ * twoPt G β J x₁ u) * (c₃ * twoPt G β J x₃ u) * twoPt G β J u v ^ 2 := by
      rw [ha_def]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (h₁ v hv) (h₃ v hv)
      (mul_nonneg hc₃ (hn _ _)) (hn _ _)) (sq_nonneg _)
  rcases ha.eq_or_lt with h0 | hpos
  · have : Z1 = 0 := by rw [hZ1, ← h0, mul_zero]
    rw [this, mul_zero]
    exact hZN
  · have key : a * (c₁ * c₃ * (∑ v ∈ W, twoPt G β J u v ^ 2) * Z1) ≤ a * ZN := by
      calc a * (c₁ * c₃ * (∑ v ∈ W, twoPt G β J u v ^ 2) * Z1) =
            Z1 * (c₁ * c₃ * a * (∑ v ∈ W, twoPt G β J u v ^ 2)) := by ring
        _ ≤ Z1 * ∑ v ∈ W, twoPt G β J x₁ v * twoPt G β J x₃ v * twoPt G β J u v ^ 2 :=
            mul_le_mul_of_nonneg_left hsum hZ1n
        _ ≤ a * ZN := hratio
    exact le_of_mul_le_mul_left key hpos

end FiniteGraph

/-! ### The box form at `β_c(4)` -/

section Box

open Classical in
/-- **Wide bubble lower bound at `β_c(4)` under a Harnack comparison (P35-C14b, Part 1):**
eventually in `n`, for sources, root and `W` inside `B_M`, if
`Φ(v-x₁) ≥ c₁ Φ(u-x₁)` and `Φ(v-x₃) ≥ c₃ Φ(u-x₃)` on `W` (`Φ = freePhysTwoPoint 4 (β_c 4)`),
then `(1/2)⁶ c₁ c₃ (Σ_{v ∈ W} Φ(v-u)²) Z_u[1] ≤ Z_u[N_W]`. -/
theorem ivRW_pairConnCount_ge_of_harnack (M : ℕ) :
    ∀ᶠ n in atTop, ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
      x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
      x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
      ∀ W : Finset {v // v ∈ boxFinset 4 n}, (∀ v ∈ W, v.1 ∈ boxFinset 4 M) →
      ∀ c₁ c₃ : ℝ, 0 ≤ c₁ → 0 ≤ c₃ →
      (∀ v ∈ W, c₁ * freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x₁.1) ≤
        freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - x₁.1)) →
      (∀ v ∈ W, c₃ * freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x₃.1) ≤
        freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - x₃.1)) →
        (1 / 2 : ℝ) ^ 6 * (c₁ * c₃) *
            (∑ v ∈ W, freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - u.1) ^ 2) *
            wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
          wInt (ivRW n x₁ x₂ x₃ x₄ u)
            (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
              (pairSum (graphS 4 (boxFinset 4 n)) q.1)
              (pairSum (graphS 4 (boxFinset 4 n)) q.2)) := by
  have hβ := betaC_four_pos.le
  filter_upwards [ivRW_pairConnCount_ge_freePhys M]
    with n hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW c₁ c₃ hc₁ hc₃ hH₁ hH₃
  refine le_trans ?_ (hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW)
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set Φ := freePhysTwoPoint 4 (Ising.betaC 4)
  have hΦ : ∀ z, 0 ≤ Φ z := freePhysTwoPoint_nonneg_fm hβ
  set Z0 := currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅
  have hG : ∀ a b : {v // v ∈ boxFinset 4 n},
      twoPt G (Ising.betaC 4) (unitEdgeCoupling G) a b ≤ Φ (b.1 - a.1) := fun a b => by
    rw [twoPt_graphS_unitEdge_eq_freeCorr]
    exact freeCorr_le_freePhysTwoPoint_sub hβ _ a b
  have hGn := twoPt_nonneg_fm G hβ hJ
  have hZ1 : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
      Z0 ^ 4 * (Φ (u.1 - x₁.1) * Φ (x₂.1 - u.1) * (Φ (u.1 - x₃.1) * Φ (x₄.1 - u.1))) := by
    rw [wInt_reRooted_one_eq G hβ hJ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (mul_le_mul (hG x₁ u) (hG u x₂) (hGn _ _) (hΦ _))
      (mul_le_mul (hG x₃ u) (hG u x₄) (hGn _ _) (hΦ _))
      (mul_nonneg (hGn _ _) (hGn _ _)) (mul_nonneg (hΦ _) (hΦ _))
  have hS : 0 ≤ ∑ v ∈ W, Φ (v.1 - u.1) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hc : 0 ≤ (1 / 2 : ℝ) ^ 6 * (c₁ * c₃) * ∑ v ∈ W, Φ (v.1 - u.1) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hZ1 hc).trans ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  have k₁ : c₁ * Φ (u.1 - x₁.1) * Φ (x₂.1 - u.1) ≤ Φ (v.1 - x₁.1) * Φ (x₂.1 - u.1) :=
    mul_le_mul_of_nonneg_right (hH₁ v hv) (hΦ _)
  have k₃ : c₃ * Φ (u.1 - x₃.1) * Φ (x₄.1 - u.1) ≤ Φ (v.1 - x₃.1) * Φ (x₄.1 - u.1) :=
    mul_le_mul_of_nonneg_right (hH₃ v hv) (hΦ _)
  have hZ : 0 ≤ (1 / 2 : ℝ) ^ 6 * Z0 ^ 4 * Φ (v.1 - u.1) ^ 2 := by positivity
  have hk : c₁ * Φ (u.1 - x₁.1) * Φ (x₂.1 - u.1) * (c₃ * Φ (u.1 - x₃.1) * Φ (x₄.1 - u.1)) ≤
      Φ (v.1 - x₁.1) * Φ (x₂.1 - u.1) * (Φ (v.1 - x₃.1) * Φ (x₄.1 - u.1)) :=
    mul_le_mul k₁ k₃ (by have := hΦ (u.1 - x₃.1); have := hΦ (x₄.1 - u.1); positivity)
      (mul_nonneg (hΦ _) (hΦ _))
  calc (1 / 2 : ℝ) ^ 6 * (c₁ * c₃) * Φ (v.1 - u.1) ^ 2 *
        (Z0 ^ 4 * (Φ (u.1 - x₁.1) * Φ (x₂.1 - u.1) * (Φ (u.1 - x₃.1) * Φ (x₄.1 - u.1)))) =
      ((1 / 2 : ℝ) ^ 6 * Z0 ^ 4 * Φ (v.1 - u.1) ^ 2) *
        (c₁ * Φ (u.1 - x₁.1) * Φ (x₂.1 - u.1) * (c₃ * Φ (u.1 - x₃.1) * Φ (x₄.1 - u.1))) := by
        ring
    _ ≤ ((1 / 2 : ℝ) ^ 6 * Z0 ^ 4 * Φ (v.1 - u.1) ^ 2) *
        (Φ (v.1 - x₁.1) * Φ (x₂.1 - u.1) * (Φ (v.1 - x₃.1) * Φ (x₄.1 - u.1))) :=
        mul_le_mul_of_nonneg_left hk hZ
    _ = (1 / 2 : ℝ) ^ 6 * Z0 ^ 4 * ((Φ (v.1 - x₁.1) * Φ (v.1 - u.1) * Φ (x₂.1 - u.1)) *
        (Φ (v.1 - x₃.1) * Φ (v.1 - u.1) * Φ (x₄.1 - u.1))) := by ring

/-- The Harnack comparison from a run of regular scales (#135): if `k, …, k+j-1` are regular,
`u - x` has a coordinate `≥ 4^k` and every coordinate of `v - x` is `≤ 4^{k+j-1}`, then
`(4⁶)^{-j} Φ(u-x) ≤ Φ(v-x)`. -/
theorem harnack_comparison_of_regular_run {k j : ℕ} (hj : 1 ≤ j)
    (hreg : ∀ l, k ≤ l → l < k + j → AxisRegularScale4 l) (x u v : Site 4)
    (hu : ∃ i, ((4 ^ k : ℕ) : ℤ) ≤ |(u - x) i|)
    (hv : ∀ l, |(v - x) l| ≤ ((4 ^ (k + j - 1) : ℕ) : ℤ)) :
    (regRatio4 ^ j)⁻¹ * freePhysTwoPoint 4 (Ising.betaC 4) (u - x) ≤
      freePhysTwoPoint 4 (Ising.betaC 4) (v - x) := by
  obtain ⟨i, hi⟩ := hu
  have h := harnack_of_regular_run hj hreg (u - x) (v - x) i hi hv
  have hR : 0 < regRatio4 ^ j := pow_pos (by norm_num [regRatio4]) _
  rw [inv_mul_le_iff₀ hR]
  exact h

open Classical in
/-- **Part 1 on regular runs:** the comparison of `ivRW_pairConnCount_ge_of_harnack` holds on runs
of regular scales around `x₁` and `x₃`, with `cᵢ = (4⁶)^{-jᵢ}`. -/
theorem ivRW_pairConnCount_ge_of_regularRuns (M : ℕ) {k₁ j₁ k₃ j₃ : ℕ} (hj₁ : 1 ≤ j₁)
    (hj₃ : 1 ≤ j₃) (hreg₁ : ∀ l, k₁ ≤ l → l < k₁ + j₁ → AxisRegularScale4 l)
    (hreg₃ : ∀ l, k₃ ≤ l → l < k₃ + j₃ → AxisRegularScale4 l) :
    ∀ᶠ n in atTop, ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
      x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
      x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
      ∀ W : Finset {v // v ∈ boxFinset 4 n}, (∀ v ∈ W, v.1 ∈ boxFinset 4 M) →
      (∃ i, ((4 ^ k₁ : ℕ) : ℤ) ≤ |(u.1 - x₁.1) i|) →
      (∃ i, ((4 ^ k₃ : ℕ) : ℤ) ≤ |(u.1 - x₃.1) i|) →
      (∀ v ∈ W, ∀ l, |(v.1 - x₁.1) l| ≤ ((4 ^ (k₁ + j₁ - 1) : ℕ) : ℤ)) →
      (∀ v ∈ W, ∀ l, |(v.1 - x₃.1) l| ≤ ((4 ^ (k₃ + j₃ - 1) : ℕ) : ℤ)) →
        (1 / 2 : ℝ) ^ 6 * ((regRatio4 ^ j₁)⁻¹ * (regRatio4 ^ j₃)⁻¹) *
            (∑ v ∈ W, freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - u.1) ^ 2) *
            wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
          wInt (ivRW n x₁ x₂ x₃ x₄ u)
            (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
              (pairSum (graphS 4 (boxFinset 4 n)) q.1)
              (pairSum (graphS 4 (boxFinset 4 n)) q.2)) := by
  filter_upwards [ivRW_pairConnCount_ge_of_harnack M]
    with n hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW hu₁ hu₃ hv₁ hv₃
  have hR : (0 : ℝ) ≤ regRatio4 := by norm_num [regRatio4]
  exact hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW _ _ (inv_nonneg.2 (pow_nonneg hR _))
    (inv_nonneg.2 (pow_nonneg hR _))
    (fun v hv => harnack_comparison_of_regular_run hj₁ hreg₁ x₁.1 u.1 v.1 hu₁ (hv₁ v hv))
    (fun v hv => harnack_comparison_of_regular_run hj₃ hreg₃ x₃.1 u.1 v.1 hu₃ (hv₃ v hv))

end Box

/-! ## Part 2: global count versus shell count -/

section ShellExit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- A current restricted to the edges satisfying `P` (the others set to `0`). -/
noncomputable def restrictCurrent (P : Sym2 V → Prop) (m : Current V) : Current V :=
  fun e => if P e then m e else 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Shell exit (any graph):** let `f` change by at most `1` along edges. If `v ↔ w` in `m`,
`lo ≤ f v < hi` and `f w ≤ lo`, then `v` is joined, by `m` restricted to the edges with both
ends in `[lo, hi)`, to a vertex at height `lo` or at height `hi - 1`. -/
theorem exists_shellExit (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    {lo hi : ℕ} (m : Current V) {v w : V} (hw : f w ≤ lo) (hvw : CurrentConnected G m v w)
    (hlo : lo ≤ f v) (hhi : f v < hi) :
    ∃ a, (f a = lo ∨ f a + 1 = hi) ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v a := by
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact ⟨_, Or.inl (le_antisymm hw hlo), CurrentConnected.refl G _ _⟩
  | @cons a b c hadj p ih =>
    by_cases hend : f a = lo ∨ f a + 1 = hi
    · exact ⟨a, hend, CurrentConnected.refl G _ _⟩
    push Not at hend
    have hab := hf a b hadj.1
    obtain ⟨y, hy, hc⟩ := ih hw (by omega) (by omega)
    refine ⟨y, hy, SimpleGraph.Reachable.trans ?_ hc⟩
    refine SimpleGraph.Adj.reachable ⟨hadj.1, ?_⟩
    have hP : ∀ x ∈ s(a, b), lo ≤ f x ∧ f x < hi := by
      intro x hx
      rcases Sym2.mem_iff.1 hx with h | h <;> rw [h] <;> omega
    unfold restrictCurrent
    simpa [hP] using hadj.2

/-- Adjacent sites of `graphS 4 S` are at sup-distance at most `1`. -/
lemma supDist_le_of_adj {S : Finset (Site 4)} {a b : {v // v ∈ S}} (h : (graphS 4 S).Adj a b)
    (u : Site 4) : supDist u b.1 ≤ supDist u a.1 + 1 := by
  refine (supDist_le_add u a.1 b.1).trans (Nat.add_le_add_left ?_ _)
  have hs : (∑ i, (a.1 i - b.1 i).natAbs) = 1 := h
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  rw [← hs, show b.1 i - a.1 i = -(a.1 i - b.1 i) by ring, Int.natAbs_neg]
  exact Finset.single_le_sum (f := fun i => (a.1 i - b.1 i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- **Shell exit in `B_n`:** if `u ↔ v` in `m` and `r₁ ≤ ‖v - u‖_∞ < r₂`, then inside the shell
`v` reaches the inner sphere `r₁` or the outer sphere `r₂ - 1`. -/
theorem ivShell_exit {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : Current {v // v ∈ boxFinset 4 n}) {v : {v // v ∈ boxFinset 4 n}}
    (hconn : CurrentConnected (graphS 4 (boxFinset 4 n)) m u v)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂) :
    (∃ a : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧
        CurrentConnected (graphS 4 (boxFinset 4 n))
          (restrictCurrent (ivShellEdge n u r₁ r₂) m) v a) ∨
      ∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
        CurrentConnected (graphS 4 (boxFinset 4 n))
          (restrictCurrent (ivShellEdge n u r₁ r₂) m) v b := by
  have hu0 : supDist u.1 u.1 ≤ r₁ := by rw [supDist_eq_zero_iff.2 rfl]; exact Nat.zero_le _
  obtain ⟨a, ha, hc⟩ := exists_shellExit (graphS 4 (boxFinset 4 n)) (fun a => supDist u.1 a.1)
    (fun a b h => ⟨supDist_le_of_adj h u.1, supDist_le_of_adj h.symm u.1⟩) m hu0
    (CurrentConnected.symm _ hconn) h₁ h₂
  rcases ha with ha | ha
  · exact Or.inl ⟨a, ha, hc⟩
  · exact Or.inr ⟨a, ha, hc⟩

/-- **One-sided shell cluster:** the shell cluster of `v` (current `m` restricted to the shell)
touches exactly one of the inner sphere `r₁` and the outer sphere `r₂ - 1`. -/
def ivShellOneSided (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ)
    (m : Current {v // v ∈ boxFinset 4 n}) (v : {v // v ∈ boxFinset 4 n}) : Prop :=
  ((∃ a : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) (restrictCurrent (ivShellEdge n u r₁ r₂) m) v a) ∧
    ¬ ∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) (restrictCurrent (ivShellEdge n u r₁ r₂) m) v b) ∨
  ((∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) (restrictCurrent (ivShellEdge n u r₁ r₂) m) v b) ∧
    ¬ ∃ a : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) (restrictCurrent (ivShellEdge n u r₁ r₂) m) v a)

/-- **Connected but not crossing means one-sided:** if `u ↔ v` in `m`, `v` is in the shell and
`v` is not on a crossing cluster of the shell-restricted current, then its shell cluster touches
exactly one sphere. -/
theorem ivShellOneSided_of_not_crosses {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : Current {v // v ∈ boxFinset 4 n}) {v : {v // v ∈ boxFinset 4 n}}
    (hconn : CurrentConnected (graphS 4 (boxFinset 4 n)) m u v)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂)
    (hx : ¬ ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m) v) :
    ivShellOneSided n u r₁ r₂ m v := by
  unfold ivShellCrosses at hx
  unfold ivShellOneSided
  rcases ivShell_exit u m hconn h₁ h₂ with h | h
  · exact Or.inl ⟨h, fun h' => hx ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' => hx ⟨h', h⟩⟩

end ShellExit

section Decomposition

open Classical in
/-- The shell-restricted summed current of a pair, as a restricted current. -/
lemma restrictConfig_sum₁_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Sym2 V → Prop) (q : FourCurrentConfig G) :
    (fun e => ofEdgeFun G (restrictConfig G P q).1.1 e + ofEdgeFun G (restrictConfig G P q).1.2 e) =
      restrictCurrent P (pairSum G q.1) := by
  funext e
  unfold restrictCurrent pairSum ofEdgeFun restrictConfig
  by_cases h : e ∈ G.edgeFinset <;> by_cases hP : P e <;> simp [h, hP]

open Classical in
/-- The shell-restricted summed current of the second pair, as a restricted current. -/
lemma restrictConfig_sum₂_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Sym2 V → Prop) (q : FourCurrentConfig G) :
    (fun e => ofEdgeFun G (restrictConfig G P q).2.1 e + ofEdgeFun G (restrictConfig G P q).2.2 e) =
      restrictCurrent P (pairSum G q.2) := by
  funext e
  unfold restrictCurrent pairSum ofEdgeFun restrictConfig
  by_cases h : e ∈ G.edgeFinset <;> by_cases hP : P e <;> simp [h, hP]

open Classical in
/-- **The shell-boundary error count:** the `v ∈ W` connected to `u` in `m` whose shell cluster
is one-sided. -/
noncomputable def ivShellBoundaryErr (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) : ℝ :=
  ((W.filter fun v => CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
    ivShellOneSided n u r₁ r₂ m v).card : ℝ)

lemma ivShellBoundaryErr_nonneg (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) :
    0 ≤ ivShellBoundaryErr n u W r₁ r₂ m :=
  Nat.cast_nonneg _

lemma ivShellBoundaryErr_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) :
    ivShellBoundaryErr n u W r₁ r₂ m ≤ W.card := by
  classical
  unfold ivShellBoundaryErr
  exact_mod_cast Finset.card_filter_le _ _

open Classical in
/-- **Exact decomposition of the global count:** `N_W` is the number of `v ∈ W` connected to `u`
in both currents that also cross the shell in both shell-restricted currents, plus the number of
those that do not. -/
theorem pairConnCount_eq_cross_add_not {n : ℕ} (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m₁ m₂ : Current {v // v ∈ boxFinset 4 n}) :
    pairConnCount (graphS 4 (boxFinset 4 n)) W u m₁ m₂ =
      ((W.filter fun v => (CurrentConnected (graphS 4 (boxFinset 4 n)) m₁ u v ∧
          CurrentConnected (graphS 4 (boxFinset 4 n)) m₂ u v) ∧
        (ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v ∧
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v)).card : ℝ) +
      ((W.filter fun v => (CurrentConnected (graphS 4 (boxFinset 4 n)) m₁ u v ∧
          CurrentConnected (graphS 4 (boxFinset 4 n)) m₂ u v) ∧
        ¬ (ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v ∧
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v)).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := W.filter fun v => CurrentConnected (graphS 4 (boxFinset 4 n)) m₁ u v ∧
      CurrentConnected (graphS 4 (boxFinset 4 n)) m₂ u v)
    (fun v => ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v ∧
      ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  unfold pairConnCount
  exact_mod_cast h.symm

open Classical in
/-- **Global count versus shell count (P35-C14b, Part 2):** for `W` inside the block annuli `B`
and inside the shell `[r₁, r₂)`,
`N_W ≤ N^{sh}_W + Err(n₁ + n₁') + Err(n₂ + n₂')`. -/
theorem pairConnCount_le_wideShell_add_err {n : ℕ} (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    pairConnCount (graphS 4 (boxFinset 4 n)) W u (pairSum (graphS 4 (boxFinset 4 n)) q.1)
        (pairSum (graphS 4 (boxFinset 4 n)) q.2) ≤
      ivWideShellCount n u B r₁ r₂ q +
        ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
        ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) := by
  set G := graphS 4 (boxFinset 4 n)
  set m₁ := pairSum G q.1
  set m₂ := pairSum G q.2
  rw [pairConnCount_eq_cross_add_not u W r₁ r₂ m₁ m₂, add_assoc]
  refine add_le_add ?_ ?_
  · unfold ivWideShellCount
    rw [restrictConfig_sum₁_eq, restrictConfig_sum₂_eq]
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hWB hv.1, hv.2.2⟩
  · unfold ivShellBoundaryErr
    have hsub : (W.filter fun v => (CurrentConnected G m₁ u v ∧ CurrentConnected G m₂ u v) ∧
        ¬ (ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v ∧
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v)) ⊆
        (W.filter fun v => CurrentConnected G m₁ u v ∧ ivShellOneSided n u r₁ r₂ m₁ v) ∪
          (W.filter fun v => CurrentConnected G m₂ u v ∧ ivShellOneSided n u r₁ r₂ m₂ v) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvW, ⟨hc₁, hc₂⟩, hx⟩ := hv
      obtain ⟨h₁, h₂⟩ := hWr v hvW
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hx₁ : ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v
      · have hx₂ : ¬ ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v :=
          fun h => hx ⟨hx₁, h⟩
        exact Or.inr ⟨hvW, hc₂, ivShellOneSided_of_not_crosses u m₂ hc₂ h₁ h₂ hx₂⟩
      · exact Or.inl ⟨hvW, hc₁, ivShellOneSided_of_not_crosses u m₁ hc₁ h₁ h₂ hx₁⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

open Classical in
/-- **Part 2, integrated against `ivRW`:** `Z_u[N_W] ≤ Z_u[N^{sh}_W] + Z_u[Err₁] + Z_u[Err₂]`. -/
theorem wInt_ivRW_pairConnCount_le {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2)) ≤
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) +
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)) +
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2)) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have sN : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      pairConnCount G W u (pairSum G q.1) (pairSum G q.2) :=
    summable_mul_of_abs_le hw hw0 (C := W.card) fun q => by
      rw [abs_of_nonneg (pairConnCount_nonneg G _ _ _ _)]
      unfold pairConnCount
      exact_mod_cast Finset.card_filter_le _ _
  have sS : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q * ivWideShellCount n u B r₁ r₂ q :=
    summable_mul_of_abs_le hw hw0 fun q => by
      rw [abs_of_nonneg (ivWideShellCount_nonneg n u B r₁ r₂ q)]
      exact ivWideShellCount_le n u B r₁ r₂ q
  have sE₁ : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      ivShellBoundaryErr n u W r₁ r₂ (pairSum G q.1) :=
    summable_mul_of_abs_le hw hw0 fun q => by
      rw [abs_of_nonneg (ivShellBoundaryErr_nonneg _ _ _ _ _ _)]
      exact ivShellBoundaryErr_le _ _ _ _ _ _
  have sE₂ : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      ivShellBoundaryErr n u W r₁ r₂ (pairSum G q.2) :=
    summable_mul_of_abs_le hw hw0 fun q => by
      rw [abs_of_nonneg (ivShellBoundaryErr_nonneg _ _ _ _ _ _)]
      exact ivShellBoundaryErr_le _ _ _ _ _ _
  have sSE : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      (ivWideShellCount n u B r₁ r₂ q + ivShellBoundaryErr n u W r₁ r₂ (pairSum G q.1)) :=
    (sS.add sE₁).congr fun q => by ring
  rw [← wInt_add_eq sS sE₁, ← wInt_add_eq sSE sE₂]
  refine wInt_mono hw0 sN ((sSE.add sE₂).congr fun q => by ring) fun q => ?_
  exact pairConnCount_le_wideShell_add_err u W B r₁ r₂ hWB hWr q

end Decomposition

/-! ## Parts 1 and 2 together -/

open Classical in
/-- **Shell count plus isolated boundary error, from below (P35-C14b):** eventually in `n`, for
sources, root and `W` inside `B_M`, `W` inside the block annuli `B` and the shell `[r₁, r₂)`, and
the Harnack comparison on `W`:
`(1/2)⁶ c₁ c₃ (Σ_{v ∈ W} Φ(v-u)²) Z_u[1] ≤ Z_u[N^{sh}_W] + Z_u[Err₁] + Z_u[Err₂]`. -/
theorem ivRW_wideShell_add_err_ge_of_harnack (M : ℕ) :
    ∀ᶠ n in atTop, ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
      x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
      x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
      ∀ W : Finset {v // v ∈ boxFinset 4 n}, (∀ v ∈ W, v.1 ∈ boxFinset 4 M) →
      ∀ (B : Finset ℕ) (r₁ r₂ : ℕ), W ⊆ (B.biUnion fun k => ivAnnulus n u.1 k) →
      (∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) →
      ∀ c₁ c₃ : ℝ, 0 ≤ c₁ → 0 ≤ c₃ →
      (∀ v ∈ W, c₁ * freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x₁.1) ≤
        freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - x₁.1)) →
      (∀ v ∈ W, c₃ * freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x₃.1) ≤
        freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - x₃.1)) →
        (1 / 2 : ℝ) ^ 6 * (c₁ * c₃) *
            (∑ v ∈ W, freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - u.1) ^ 2) *
            wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
          wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) +
            wInt (ivRW n x₁ x₂ x₃ x₄ u)
              (fun q => ivShellBoundaryErr n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)) +
            wInt (ivRW n x₁ x₂ x₃ x₄ u)
              (fun q => ivShellBoundaryErr n u W r₁ r₂
                (pairSum (graphS 4 (boxFinset 4 n)) q.2)) := by
  filter_upwards [ivRW_pairConnCount_ge_of_harnack M]
    with n hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW B r₁ r₂ hWB hWr c₁ c₃ hc₁ hc₃ hH₁ hH₃
  exact (hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW c₁ c₃ hc₁ hc₃ hH₁ hH₃).trans
    (wInt_ivRW_pairConnCount_le x₁ x₂ x₃ x₄ u W B r₁ r₂ hWB hWr)

end Triviality
end Ising
end StatMech
