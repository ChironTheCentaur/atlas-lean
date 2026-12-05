/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCThreeVertexAndBubbleUpper
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCFirstMomentBubbleLower
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The finite-bubble branch, the exact double bubble and the re-rooted second moment (P35-C15c)

Here `G = freePhysTwoPoint 4 β_c(4)` is the critical infinite-volume two-point function,
`χ(R) = Σ_{z ∈ B_R} G(z)` (`ivBallChi`), `B(L) = Σ_{z ∈ B_L} G(z)²` (`ivBubble4`) and
`tail(L) = Σ_{z ∉ B_L} G(z)²` (`ivBubbleTail`).

## Part A. The finite-bubble branch (0 named Props)

`adc_4d_block_wick_of_summable_bubble`: if `Σ_{z ∈ ℤ⁴} G(z)² < ∞`, the normalised Wick deviation
`(3 m₂(R)² - m₄(R)) / m₂(R)²` of the block spin `T_R = Σ_{x ∈ B_{2R}} σ_x` tends to `0`, and
`m₂(R) → ∞`. Ingredients, all proved here:

* **Box-shift monotonicity** `Σ_{x ∈ B_R} G(x + u) ≤ χ(R)` for every `u`
  (`sum_box_translate_le`), from #124's MMS coordinate monotonicity
  `freePhysTwoPoint_le_of_abs_le`. The map `t ↦ ((t + R) mod (2R+1)) - R` (`boxWrap`) sends every
  translate of `B_R` injectively into `B_R` and never increases `|x_k|`. Consequences:
  `row_R(u) ≤ χ(2R)` (`ivRow_le_ivBallChi`) and doubling `χ(2R) ≤ 16 χ(R)`
  (`ivBallChi_two_mul_le`, 16 translates of `B_R` cover `B_{2R}`).
* **`χ(R)/R² → 0`** (`tendsto_ivBallChi_div_sq`): split `B_R` at `K = ⌊√R⌋`; the inner part is
  `≤ K_b (2K+1)²` by the IR ball bound `Gc_ball_le`, the outer part `≤ (2R+1)² √tail(K)` by
  Cauchy–Schwarz.
* **Tree sum** (`tsum_ivRow_four_le`): `Σ'_u row(u)⁴ ≤ |B_{4R}| χ(2R)⁴ + χ(2R)² |B_{2R}|² tail(2R)`
  (near `u ∈ B_{4R}`: `row ≤ χ(2R)`; far: `row² ≤ |B_{2R}| Σ_x G(u-x)²` with every
  `u - x ∉ B_{2R}`).
* With the `M ≡ 1` tree bound `3 m₂² - m₄ ≤ 2 Σ'_u row⁴` (`iv_block_cumulant_le`) and
  `m₂ ≥ (2R+1)⁴ χ(R)`: `(3 m₂² - m₄)/m₂² ≤ 131072 ((χ(2R)/(2R+1)²)² + tail(2R))`
  (`ivBlock_wick_ratio_le`, every `R ≥ 1`).

## Part B. The double bubble with the exact bubble factor

* `iv_double_bubble_le` / `iv_wide_double_bubble_le`: for `A` inside the ball of radius `r₂`
  around `u`, `Σ_{v,v' ∈ A} G(v-u)² G(v'-v)² ≤ (Σ_{v ∈ A} G(v-u)²) · B(2 r₂)`.
* `box4_wide_double_bubble_le_bubble`: the finite-box form of #143's `box4_wide_double_bubble_le`
  with the factor `B_n(v, 2 r₂) = Σ_{‖v'-v‖_∞ ≤ 2r₂} G_n(v,v')²` (`box4Bubble`) kept exactly, and
  then `B_n(v, L) ≤ B(L)` uniformly in `n` and `v` (`box4Bubble_le_ivBubble4`). #143's
  `1 + 216 C² (log 2r₂ + 1)` is an upper bound for `B(2 r₂)`; the factor itself is finite exactly in
  the finite-bubble branch.

## Part C. The re-rooted second moment (finite graphs)

* `wInt_reRooted_pairConnCount_sq_eq`: under #111's re-rooted weight,
  `Z_u[N_W²] = Σ_{v,v' ∈ W} Z^{x₁u,ux₂}[u↔v ∧ u↔v'] · Z^{x₃u,ux₄}[u↔v ∧ u↔v']`
  (rooted form `wInt_fourCurrent_pairConnCount_sq`).
* `doubleCurrentEventSum_twoVertex_reroot`: `Z^{x₁u,ux₂}[u↔v ∧ u↔v'] = Z^{x₁v,vx₂}[u↔v ∧ u↔v']`.
  Both sides switch to `Z^{x₂x₁,∅}[u↔v ∧ u↔v' ∧ · ↔ x₂]`, and `u ↔ x₂ ⟺ v ↔ x₂` on `{u ↔ v}`.

## Part D. The planner's fixed-`c₀` catch

`firstMomentBad_le_momentRatioBad`: for an integer-valued count, Paley–Zygmund goodness at `c₀`
(`c₀ Z[1] Z[N²] ≤ Z[N]²`) forces `c₀ Z[1] ≤ Z[N]`, because `Z[N] ≤ Z[N²]`. Hence
`wideFirstMomentLowerOn_of_wideMomentRatio`: #122's `InfVol4WideMomentRatio` at `c₀` implies #132's
`InfVol4WideFirstMomentLowerOn` at level `c₀` with `β ≡ 1`, same `η`. So a fixed `c₀` needs the
mean count `Z_u[N]/Z_u[1]` to stay `≥ c₀` on most points. That mean count is about
`Σ_{v ∈ A} G(u,v)²` and tends to `0` on far blocks when the bubble is finite; this file does not
prove that first-moment upper bound, so the impossibility is shown only up to it. The
finite-bubble branch itself no longer needs the route: Part A closes it directly.

## References

- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021). Section numbers were not re-checked for this file.
- A. Messager, S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped BigOperators Topology symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## Part A. Box-shift monotonicity and doubling (from MMS) -/

section FiniteBubble

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- MMS coordinatewise monotonicity at `β_c(4)`: `G(y) ≤ G(x)` when `|x_k| ≤ |y_k|` for all `k`. -/
lemma bfGc_le_of_abs_le {x y : Site 4} (h : ∀ k, |x k| ≤ |y k|) : Gc y ≤ Gc x :=
  freePhysTwoPoint_le_of_abs_le betaC_four_pos.le h

/-- `G` is even. -/
lemma bfGc_neg (z : Site 4) : Gc (-z) = Gc z :=
  le_antisymm (bfGc_le_of_abs_le fun k => by simp) (bfGc_le_of_abs_le fun k => by simp)

/-- The ball susceptibility `χ(R) = Σ_{z ∈ B_R} G(z)` at `β_c(4)`. -/
noncomputable def ivBallChi (R : ℕ) : ℝ := ∑ z ∈ boxFinset 4 R, Gc z

/-- The ball bubble `B(L) = Σ_{z ∈ B_L} G(z)²` at `β_c(4)`. -/
noncomputable def ivBubble4 (L : ℕ) : ℝ := ∑ z ∈ boxFinset 4 L, Gc z ^ 2

/-- The bubble tail `Σ_{z ∉ B_L} G(z)²` at `β_c(4)` (a `tsum`; it is `0` if the bubble diverges). -/
noncomputable def ivBubbleTail (L : ℕ) : ℝ :=
  ∑' z : Site 4, if z ∈ boxFinset 4 L then 0 else Gc z ^ 2

lemma ivBallChi_nonneg (R : ℕ) : 0 ≤ ivBallChi R :=
  Finset.sum_nonneg fun z _ => Gc_nonneg z

lemma ivBubble4_nonneg (L : ℕ) : 0 ≤ ivBubble4 L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ivBubbleTail_nonneg (L : ℕ) : 0 ≤ ivBubbleTail L :=
  tsum_nonneg fun _z => by split_ifs <;> positivity

/-- `χ(R) ≥ G(0) = 1`. -/
lemma one_le_ivBallChi (R : ℕ) : 1 ≤ ivBallChi R := by
  rw [← Gc_origin]
  exact Finset.single_le_sum (fun z _ => Gc_nonneg z) (origin_mem_boxFinset_sub R)

/-- Coordinatewise wrap of `ℤ⁴` onto `B_R`: `t ↦ ((t + R) mod (2R+1)) - R`. -/
def boxWrap (R : ℕ) (x : Site 4) : Site 4 := fun k => (x k + R) % (2 * R + 1) - R

lemma boxWrap_mem (R : ℕ) (x : Site 4) : boxWrap R x ∈ boxFinset 4 R := by
  rw [mem_boxFinset]
  intro k
  have h1 := Int.emod_nonneg (x k + R) (by omega : (2 * (R : ℤ) + 1) ≠ 0)
  have h2 := Int.emod_lt_of_pos (x k + R) (by omega : (0 : ℤ) < 2 * R + 1)
  change ((x k + R) % (2 * R + 1) - R).natAbs ≤ R
  generalize (x k + R) % (2 * R + 1) = m at h1 h2
  omega

/-- The wrap never increases a coordinate's absolute value. -/
lemma abs_boxWrap_le (R : ℕ) (x : Site 4) (k : Fin 4) : |boxWrap R x k| ≤ |x k| := by
  have hm : (boxWrap R x k).natAbs ≤ R := (mem_boxFinset.mp (boxWrap_mem R x)) k
  by_cases h : (x k).natAbs ≤ R
  · have : boxWrap R x k = x k := by
      change (x k + R) % (2 * R + 1) - R = x k
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      ring
    rw [this]
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast (hm.trans (Nat.le_of_lt (not_le.mp h)))

/-- The wrap is injective on every translate of `B_R`. -/
lemma boxWrap_injOn (R : ℕ) (u : Site 4) :
    Set.InjOn (fun x => boxWrap R (x + u)) (boxFinset 4 R) := by
  intro x hx y hy hxy
  funext k
  have hx' : (x k).natAbs ≤ R := (mem_boxFinset.mp hx) k
  have hy' : (y k).natAbs ≤ R := (mem_boxFinset.mp hy) k
  have h := congrFun hxy k
  simp only [boxWrap, Pi.add_apply] at h
  have h2 : (x k + u k + R) % (2 * R + 1) = (y k + u k + R) % (2 * R + 1) := by linarith
  have hd : (2 * (R : ℤ) + 1) ∣ (y k + u k + R) - (x k + u k + R) := Int.ModEq.dvd h2
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  linarith

/-- **Box-shift monotonicity (from MMS):** `Σ_{x ∈ B_R} G(x + u) ≤ χ(R)` for every `u`. -/
theorem sum_box_translate_le (R : ℕ) (u : Site 4) :
    ∑ x ∈ boxFinset 4 R, Gc (x + u) ≤ ivBallChi R := by
  calc ∑ x ∈ boxFinset 4 R, Gc (x + u)
      ≤ ∑ x ∈ boxFinset 4 R, Gc (boxWrap R (x + u)) :=
        Finset.sum_le_sum fun x _ => bfGc_le_of_abs_le (abs_boxWrap_le R (x + u))
    _ = ∑ y ∈ (boxFinset 4 R).image (fun x => boxWrap R (x + u)), Gc y :=
        (Finset.sum_image (boxWrap_injOn R u)).symm
    _ ≤ ivBallChi R := Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
          exact boxWrap_mem R _)
        (fun y _ _ => Gc_nonneg y)

/-- **Row bound:** `row_R(u) = Σ_{x ∈ B_{2R}} G(u - x) ≤ χ(2R)` for every `u`. -/
theorem ivRow_le_ivBallChi (R : ℕ) (u : Site 4) : ivRow R u ≤ ivBallChi (2 * R) := by
  have h : ∀ x : Site 4, Gc (u - x) = Gc (x + -u) := fun x => by
    rw [← bfGc_neg]; congr 1; abel
  unfold ivRow
  simp_rw [h]
  exact sum_box_translate_le (2 * R) (-u)

/-- **Doubling (from MMS):** `χ(2R) ≤ 16 χ(R)`. -/
theorem ivBallChi_two_mul_le (R : ℕ) : ivBallChi (2 * R) ≤ 16 * ivBallChi R := by
  classical
  set C : Finset (Site 4) := Fintype.piFinset fun _ : Fin 4 => ({-(R : ℤ), (R : ℤ) + 1} : Finset ℤ)
  let c : Site 4 → Site 4 := fun z k => if z k ≤ 0 then -(R : ℤ) else R + 1
  have hc : ∀ z ∈ boxFinset 4 (2 * R), c z ∈ C := fun z _ => by
    simp only [C, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    intro k
    by_cases h : z k ≤ 0 <;> simp [c, h]
  have hsub : ∀ z ∈ boxFinset 4 (2 * R), z - c z ∈ boxFinset 4 R := fun z hz => by
    rw [mem_boxFinset] at hz ⊢
    intro k
    have := hz k
    change (z k - c z k).natAbs ≤ R
    by_cases h : z k ≤ 0 <;> simp only [c, h, ite_true, ite_false] <;> omega
  have hcard : C.card = 16 := by
    simp only [C, Fintype.card_piFinset, Finset.card_pair (by omega : -(R : ℤ) ≠ R + 1)]
    norm_num
  have hfib : ∀ y ∈ C,
      ∑ z ∈ (boxFinset 4 (2 * R)).filter (fun z => c z = y), Gc z ≤ ivBallChi R := by
    intro y _
    calc ∑ z ∈ (boxFinset 4 (2 * R)).filter (fun z => c z = y), Gc z
        = ∑ x ∈ ((boxFinset 4 (2 * R)).filter (fun z => c z = y)).image (fun z => z - y),
            Gc (x + y) := by
          rw [Finset.sum_image fun a _ b _ h => sub_left_injective h]
          simp only [sub_add_cancel]
      _ ≤ ∑ x ∈ boxFinset 4 R, Gc (x + y) := Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hz, hcz⟩ := Finset.mem_filter.mp hz
            rw [← hcz]
            exact hsub z hz)
          (fun x _ _ => Gc_nonneg _)
      _ ≤ ivBallChi R := sum_box_translate_le R y
  calc ivBallChi (2 * R)
      = ∑ y ∈ C, ∑ z ∈ (boxFinset 4 (2 * R)).filter (fun z => c z = y), Gc z :=
        (Finset.sum_fiberwise_of_maps_to hc _).symm
    _ ≤ ∑ _y ∈ C, ivBallChi R := Finset.sum_le_sum hfib
    _ = 16 * ivBallChi R := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num


/-! ## Part A. The bubble tail and `χ(R)/R² → 0` when the bubble is finite -/

lemma bf_tendsto_boxFinset_atTop : Tendsto (fun L : ℕ => boxFinset 4 L) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => boxFinset_mono h)
    fun z => (eventually_mem_boxFinset z).exists

lemma summable_ivBubbleTailFn (hS : Summable fun z : Site 4 => Gc z ^ 2) (L : ℕ) :
    Summable fun z : Site 4 => if z ∈ boxFinset 4 L then 0 else Gc z ^ 2 :=
  hS.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
    (fun z => by split_ifs <;> simp [sq_nonneg])

/-- **Tail identity:** `tail(L) = Σ_z G(z)² - B(L)` when the bubble is finite. -/
theorem ivBubbleTail_eq (hS : Summable fun z : Site 4 => Gc z ^ 2) (L : ℕ) :
    ivBubbleTail L = (∑' z, Gc z ^ 2) - ivBubble4 L := by
  have hsplit : ∀ z : Site 4, (if z ∈ boxFinset 4 L then Gc z ^ 2 else 0) +
      (if z ∈ boxFinset 4 L then 0 else Gc z ^ 2) = Gc z ^ 2 := fun z => by
    split_ifs <;> simp
  have h1 : HasSum (fun z => if z ∈ boxFinset 4 L then Gc z ^ 2 else 0) (ivBubble4 L) := by
    have : HasSum (fun z => if z ∈ boxFinset 4 L then Gc z ^ 2 else 0)
        (∑ z ∈ boxFinset 4 L, if z ∈ boxFinset 4 L then Gc z ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => ite_eq_right hz)
    convert this using 1
    exact (Finset.sum_congr rfl fun z hz => ite_eq_left hz).symm
  have h3 := h1.add (summable_ivBubbleTailFn hS L).hasSum
  simp_rw [hsplit] at h3
  unfold ivBubbleTail
  rw [h3.tsum_eq]
  ring

/-- **The bubble tail vanishes** when the bubble is finite. -/
theorem tendsto_ivBubbleTail (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto ivBubbleTail atTop (𝓝 0) := by
  have h : Tendsto ivBubble4 atTop (𝓝 (∑' z, Gc z ^ 2)) :=
    hS.hasSum.comp bf_tendsto_boxFinset_atTop
  have := (tendsto_const_nhds (x := ∑' z, Gc z ^ 2)).sub h
  simp only [sub_self] at this
  exact this.congr fun L => (ivBubbleTail_eq hS L).symm

lemma sum_sq_le_ivBubbleTail (hS : Summable fun z : Site 4 => Gc z ^ 2) {L : ℕ}
    (s : Finset (Site 4)) (hs : ∀ z ∈ s, z ∉ boxFinset 4 L) :
    ∑ z ∈ s, Gc z ^ 2 ≤ ivBubbleTail L :=
  calc ∑ z ∈ s, Gc z ^ 2 = ∑ z ∈ s, (if z ∈ boxFinset 4 L then 0 else Gc z ^ 2) :=
        Finset.sum_congr rfl fun z hz => (ite_eq_right (hs z hz)).symm
    _ ≤ ivBubbleTail L := (summable_ivBubbleTailFn hS L).sum_le_tsum s
        (fun z _ => by split_ifs <;> positivity)

/-- **Split bound for `χ`:** with the ball constant `K_b` of `Gc_ball_le`, for all `K, L`,
`χ(L) ≤ K_b (2K+1)² + (2L+1)² √tail(K)` (IR inside `B_K`, Cauchy–Schwarz outside). -/
theorem ivBallChi_le_split (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    ∃ Kb : ℝ, 0 < Kb ∧ ∀ K L : ℕ, ivBallChi L ≤
      Kb * (2 * K + 1 : ℝ) ^ 2 + (2 * L + 1 : ℝ) ^ 2 * Real.sqrt (ivBubbleTail K) := by
  classical
  obtain ⟨Kb, hKb, hball⟩ := Gc_ball_le
  refine ⟨Kb, hKb, fun K L => ?_⟩
  unfold ivBallChi
  rw [← Finset.sum_filter_add_sum_filter_not (boxFinset 4 L) (fun z => z ∈ boxFinset 4 K)]
  refine add_le_add ?_ ?_
  · refine hball K _ (Percolation.origin 4) fun w hw => ?_
    have hw := (Finset.mem_filter.mp hw).2
    unfold supDist
    refine Finset.sup_le fun i _ => ?_
    simpa [Percolation.origin] using (mem_boxFinset.mp hw) i
  · set s := (boxFinset 4 L).filter (fun z => z ∉ boxFinset 4 K)
    have hcs : (s.card : ℝ) ≤ (2 * L + 1 : ℝ) ^ 4 := by
      have := Finset.card_filter_le (boxFinset 4 L) (fun z => z ∉ boxFinset 4 K)
      rw [boxFinset_card] at this
      exact_mod_cast this
    have hsq : (∑ z ∈ s, Gc z) ^ 2 ≤ s.card * ∑ z ∈ s, Gc z ^ 2 := sq_sum_le_card_mul_sum_sq
    have ht : ∑ z ∈ s, Gc z ^ 2 ≤ ivBubbleTail K :=
      sum_sq_le_ivBubbleTail hS s fun z hz => (Finset.mem_filter.mp hz).2
    have hrw : (2 * L + 1 : ℝ) ^ 2 * Real.sqrt (ivBubbleTail K) =
        Real.sqrt ((2 * L + 1 : ℝ) ^ 4 * ivBubbleTail K) := by
      rw [Real.sqrt_mul (by positivity), show (2 * L + 1 : ℝ) ^ 4 = ((2 * L + 1) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hrw]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc (∑ z ∈ s, Gc z) ^ 2 ≤ s.card * ∑ z ∈ s, Gc z ^ 2 := hsq
      _ ≤ (2 * L + 1 : ℝ) ^ 4 * ivBubbleTail K :=
          mul_le_mul hcs ht (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma bf_tendsto_two_mul_add_one_atTop : Tendsto (fun L : ℕ => (2 * L + 1 : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun L => by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith)
    tendsto_natCast_atTop_atTop

/-- **`χ(L)/(2L+1)² → 0` when the bubble is finite** (split at `K = ⌊√L⌋`). -/
theorem tendsto_ivBallChi_div (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto (fun L : ℕ => ivBallChi L / (2 * L + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨Kb, hKb, key⟩ := ivBallChi_le_split hS
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have h1 : Tendsto (fun L : ℕ => 4 * Kb / (2 * L + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop bf_tendsto_two_mul_add_one_atTop
  have h2 : Tendsto (fun L : ℕ => Real.sqrt (ivBubbleTail (Nat.sqrt L))) atTop (𝓝 0) := by
    have := ((tendsto_ivBubbleTail hS).comp hsqrt).sqrt
    simpa using this
  refine squeeze_zero (fun L => div_nonneg (ivBallChi_nonneg L) (by positivity)) (fun L => ?_)
    (by simpa using h1.add h2)
  have hK := key (Nat.sqrt L) L
  have hpos : 0 < (2 * L + 1 : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hKK : (2 * (Nat.sqrt L : ℝ) + 1) ^ 2 ≤ 4 * (2 * L + 1) := by
    have a' : (Nat.sqrt L : ℝ) * Nat.sqrt L ≤ L := by exact_mod_cast Nat.sqrt_le L
    have b' : (Nat.sqrt L : ℝ) ≤ L := by exact_mod_cast Nat.sqrt_le_self L
    nlinarith
  have hA : Kb * (2 * (Nat.sqrt L : ℝ) + 1) ^ 2 ≤ 4 * Kb / (2 * L + 1) * (2 * L + 1 : ℝ) ^ 2 := by
    rw [show 4 * Kb / (2 * L + 1) * (2 * L + 1 : ℝ) ^ 2 = Kb * (4 * (2 * L + 1)) by
      field_simp]
    exact mul_le_mul_of_nonneg_left hKK hKb.le
  calc ivBallChi L ≤ _ := hK
    _ ≤ 4 * Kb / (2 * L + 1) * (2 * L + 1 : ℝ) ^ 2 +
          (2 * L + 1 : ℝ) ^ 2 * Real.sqrt (ivBubbleTail (Nat.sqrt L)) := add_le_add hA le_rfl
    _ = _ := by ring

/-- **`χ(R)/R² → 0` when the bubble is finite** (the packet's form). -/
theorem tendsto_ivBallChi_div_sq (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto (fun R : ℕ => ivBallChi R / (R : ℝ) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun R => div_nonneg (ivBallChi_nonneg R)
    (sq_nonneg _)) ?_ (by simpa using (tendsto_ivBallChi_div hS).const_mul 9)
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [show 9 * (ivBallChi R / (2 * R + 1 : ℝ) ^ 2) = ivBallChi R / ((2 * R + 1 : ℝ) ^ 2 / 9) by
    field_simp]
  exact div_le_div_of_nonneg_left (ivBallChi_nonneg R) (by positivity) (by nlinarith)

/-! ## Part A. The finite-bubble Wick limit (0 named Props) -/

/-- **Tree sum, near/far split:** for `R ≥ 1`,
`Σ'_u row(u)⁴ ≤ |B_{4R}| χ(2R)⁴ + χ(2R)² |B_{2R}|² tail(2R)`. -/
theorem tsum_ivRow_four_le (hS : Summable fun z : Site 4 => Gc z ^ 2) {R : ℕ} (hR : 1 ≤ R) :
    ∑' u, ivRow R u ^ 4 ≤
      ((boxFinset 4 (4 * R)).card : ℝ) * ivBallChi (2 * R) ^ 4 +
        ivBallChi (2 * R) ^ 2 * ((boxFinset 4 (2 * R)).card : ℝ) *
          (((boxFinset 4 (2 * R)).card : ℝ) * ivBubbleTail (2 * R)) := by
  classical
  obtain ⟨α, β, -, -, hK⟩ := ivRow_power_sum_le
  have hs4 := summable_of_sum_le (fun u => pow_nonneg (ivRow_nonneg R u) 4)
    (hK 4 (by norm_num) R hR)
  set B2 := boxFinset 4 (2 * R)
  set B4 := boxFinset 4 (4 * R)
  set c2 := ivBallChi (2 * R)
  set N2 : ℝ := (B2.card : ℝ)
  set tl : Site 4 → ℝ := fun z => if z ∈ B2 then 0 else Gc z ^ 2
  have hfar : ∀ u ∉ B4, ∀ x ∈ B2, u - x ∉ B2 := by
    intro u hu x hx hux
    apply hu
    rw [mem_boxFinset] at hx hux ⊢
    intro k
    have h1 := hx k
    have h2 := hux k
    have e : u k = (u - x) k + x k := by simp
    rw [e]
    have := Int.natAbs_add_le ((u - x) k) (x k)
    omega
  set F : Site 4 → ℝ := fun u =>
    (if u ∈ B4 then c2 ^ 4 else 0) + c2 ^ 2 * N2 * ∑ x ∈ B2, tl (u - x)
  have htl0 : ∀ z, 0 ≤ tl z := fun z => by simp only [tl]; split_ifs <;> positivity
  have hpt : ∀ u, ivRow R u ^ 4 ≤ F u := by
    intro u
    have hr0 := ivRow_nonneg R u
    have hr := ivRow_le_ivBallChi R u
    have hS0 : 0 ≤ c2 ^ 2 * N2 * ∑ x ∈ B2, tl (u - x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => htl0 _)
    by_cases hu : u ∈ B4
    · simp only [F, ite_eq_left hu]
      have : ivRow R u ^ 4 ≤ c2 ^ 4 := pow_le_pow_left₀ hr0 hr 4
      linarith
    · simp only [F, ite_eq_right hu, zero_add]
      have hsum : ∑ x ∈ B2, tl (u - x) = ∑ x ∈ B2, Gc (u - x) ^ 2 :=
        Finset.sum_congr rfl fun x hx => ite_eq_right (hfar u hu x hx)
      rw [hsum]
      have hcs : ivRow R u ^ 2 ≤ N2 * ∑ x ∈ B2, Gc (u - x) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hr2 : ivRow R u ^ 2 ≤ c2 ^ 2 := pow_le_pow_left₀ hr0 hr 2
      calc ivRow R u ^ 4 = ivRow R u ^ 2 * ivRow R u ^ 2 := by ring
        _ ≤ c2 ^ 2 * (N2 * ∑ x ∈ B2, Gc (u - x) ^ 2) :=
            mul_le_mul hr2 hcs (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
  have hA : HasSum (fun u => if u ∈ B4 then c2 ^ 4 else 0) ((B4.card : ℝ) * c2 ^ 4) := by
    have : HasSum (fun u => if u ∈ B4 then c2 ^ 4 else 0)
        (∑ u ∈ B4, if u ∈ B4 then c2 ^ 4 else 0) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => ite_eq_right hz)
    convert this using 1
    rw [Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const, nsmul_eq_mul]
  have hB : ∀ x ∈ B2, HasSum (fun u => tl (u - x)) (ivBubbleTail (2 * R)) := fun x _ =>
    (Equiv.subRight x).hasSum_iff.mpr (summable_ivBubbleTailFn hS (2 * R)).hasSum
  have hF : HasSum F ((B4.card : ℝ) * c2 ^ 4 + c2 ^ 2 * N2 * (N2 * ivBubbleTail (2 * R))) := by
    refine hA.add ?_
    have := (hasSum_sum hB).mul_left (c2 ^ 2 * N2)
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  exact hasSum_le hpt hs4.hasSum hF

/-- **Pointwise Wick ratio bound in the finite-bubble branch:** for `R ≥ 1`,
`(3 m₂² - m₄)/m₂² ≤ 131072 ((χ(2R)/(2R+1)²)² + tail(2R))`. -/
theorem ivBlock_wick_ratio_le (hS : Summable fun z : Site 4 => Gc z ^ 2) {R : ℕ} (hR : 1 ≤ R) :
    (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2 ≤
      131072 * ((ivBallChi (2 * R) / (2 * R + 1 : ℝ) ^ 2) ^ 2 + ivBubbleTail (2 * R)) := by
  classical
  obtain ⟨α, β, -, -, hK⟩ := ivRow_power_sum_le
  have hs4 := summable_of_sum_le (fun u => pow_nonneg (ivRow_nonneg R u) 4)
    (hK 4 (by norm_num) R hR)
  have hs3 := summable_of_sum_le (fun u => pow_nonneg (ivRow_nonneg R u) 3)
    (hK 3 (by norm_num) R hR)
  have hcum := iv_block_cumulant_le R 0 (m := 1) (nb := 0) one_pos
    (fun a b c d _ => by simpa using (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).2)
    (fun u a => by simp) hs4 hs3
  rw [← ivBlock_cumulant_eq R] at hcum
  simp only [div_one, mul_zero, zero_mul, add_zero] at hcum
  have hnum0 : 0 ≤ 3 * ivBlockM2 R ^ 2 - ivBlockM4 R := by
    rw [ivBlock_cumulant_eq R]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
        (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).1
  have htree := tsum_ivRow_four_le hS hR
  set c1 := ivBallChi R
  set c2 := ivBallChi (2 * R)
  set T := ivBubbleTail (2 * R)
  set B1 : ℝ := (2 * R + 1 : ℝ) ^ 4
  have hc1 : 1 ≤ c1 := one_le_ivBallChi R
  have hc2 : 0 ≤ c2 := ivBallChi_nonneg _
  have hc21 : c2 ≤ 16 * c1 := ivBallChi_two_mul_le R
  have hT : 0 ≤ T := ivBubbleTail_nonneg _
  have hB1 : 0 < B1 := by positivity
  have hcard4 : ((boxFinset 4 (4 * R)).card : ℝ) ≤ 256 * B1 := by
    rw [boxFinset_card]; push_cast
    have h : (2 * (4 * (R : ℝ)) + 1) ≤ 4 * (2 * R + 1) := by linarith
    calc (2 * (4 * (R : ℝ)) + 1) ^ 4 ≤ (4 * (2 * R + 1)) ^ 4 := by gcongr
      _ = 256 * B1 := by simp only [B1]; ring
  have hcard2 : ((boxFinset 4 (2 * R)).card : ℝ) ≤ 16 * B1 := by
    rw [boxFinset_card]; push_cast
    have h : (2 * (2 * (R : ℝ)) + 1) ≤ 2 * (2 * R + 1) := by linarith
    calc (2 * (2 * (R : ℝ)) + 1) ^ 4 ≤ (2 * (2 * R + 1)) ^ 4 := by gcongr
      _ = 16 * B1 := by simp only [B1]; ring
  set N4 : ℝ := ((boxFinset 4 (4 * R)).card : ℝ)
  set N2 : ℝ := ((boxFinset 4 (2 * R)).card : ℝ)
  have hN2 : 0 ≤ N2 := Nat.cast_nonneg _
  have hm2 : B1 * c1 ≤ ivBlockM2 R := by
    have := ivBlockM2_ge R
    simpa [B1, c1, ivBallChi] using this
  have hm2pos : 0 < B1 * c1 := by positivity
  have hc2sq : c2 ^ 2 ≤ 256 * c1 ^ 2 := by
    calc c2 ^ 2 ≤ (16 * c1) ^ 2 := pow_le_pow_left₀ hc2 hc21 2
      _ = 256 * c1 ^ 2 := by ring
  have hnum : 3 * ivBlockM2 R ^ 2 - ivBlockM4 R ≤
      131072 * (c2 ^ 2 / B1 + T) * (B1 * c1) ^ 2 := by
    have e1 : 2 * (N4 * c2 ^ 4) ≤ 131072 * (B1 * c2 ^ 2 * c1 ^ 2) := by
      calc 2 * (N4 * c2 ^ 4) = 2 * (N4 * c2 ^ 2 * c2 ^ 2) := by ring
        _ ≤ 2 * (256 * B1 * c2 ^ 2 * (256 * c1 ^ 2)) := by gcongr
        _ = 131072 * (B1 * c2 ^ 2 * c1 ^ 2) := by ring
    have e2 : 2 * (c2 ^ 2 * N2 * (N2 * T)) ≤ 131072 * (T * B1 ^ 2 * c1 ^ 2) := by
      calc 2 * (c2 ^ 2 * N2 * (N2 * T)) = 2 * (c2 ^ 2 * (N2 * N2) * T) := by ring
        _ ≤ 2 * (256 * c1 ^ 2 * (16 * B1 * (16 * B1)) * T) := by gcongr
        _ = 131072 * (T * B1 ^ 2 * c1 ^ 2) := by ring
    have hR' : 131072 * (c2 ^ 2 / B1 + T) * (B1 * c1) ^ 2 =
        131072 * (B1 * c2 ^ 2 * c1 ^ 2) + 131072 * (T * B1 ^ 2 * c1 ^ 2) := by
      field_simp
    rw [hR']
    calc 3 * ivBlockM2 R ^ 2 - ivBlockM4 R ≤ 2 * ∑' u, ivRow R u ^ 4 := hcum
      _ ≤ 2 * (N4 * c2 ^ 4 + c2 ^ 2 * N2 * (N2 * T)) := by gcongr
      _ ≤ _ := by linarith
  have hB1c : (2 * R + 1 : ℝ) ^ 2 * (2 * R + 1 : ℝ) ^ 2 = B1 := by simp only [B1]; ring
  rw [show (c2 / (2 * R + 1 : ℝ) ^ 2) ^ 2 = c2 ^ 2 / B1 by rw [div_pow, ← hB1c]; ring]
  calc (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2
      ≤ (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / (B1 * c1) ^ 2 :=
        div_le_div_of_nonneg_left hnum0 (by positivity)
          (pow_le_pow_left₀ hm2pos.le hm2 2)
    _ ≤ 131072 * (c2 ^ 2 / B1 + T) := by
        rw [div_le_iff₀ (by positivity)]
        exact hnum

/-- **The finite-bubble branch of the 4D dichotomy (P35-C15c, 0 named Props):** if the critical
bubble `Σ_{z ∈ ℤ⁴} G(z)²` is finite, the normalised Wick deviation of the block spin
`T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state tends to `0`, and
`m₂(R) → ∞`. -/
theorem adc_4d_block_wick_of_summable_bubble (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have h2R : Tendsto (fun R : ℕ => 2 * R) atTop atTop :=
    tendsto_atTop_mono (fun R => (by omega : R ≤ 2 * R)) tendsto_id
  have hq := (tendsto_ivBallChi_div hS).comp h2R
  have hp : Tendsto (fun R : ℕ => ivBallChi (2 * R) / (2 * R + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
    have hq' : Tendsto (fun R : ℕ => 4 * (ivBallChi (2 * R) / (2 * (2 * (R : ℝ)) + 1) ^ 2))
        atTop (𝓝 0) := by
      have := hq.const_mul 4
      rw [mul_zero] at this
      refine this.congr fun R => ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    refine squeeze_zero (fun R => div_nonneg (ivBallChi_nonneg _) (by positivity)) (fun R => ?_)
      hq'
    rw [show 4 * (ivBallChi (2 * R) / (2 * (2 * (R : ℝ)) + 1) ^ 2) =
      ivBallChi (2 * R) / ((2 * (2 * (R : ℝ)) + 1) ^ 2 / 4) by field_simp]
    refine div_le_div_of_nonneg_left (ivBallChi_nonneg _) (by positivity) ?_
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hT := (tendsto_ivBubbleTail hS).comp h2R
  have hbound : Tendsto (fun R : ℕ => 131072 * ((ivBallChi (2 * R) / (2 * R + 1 : ℝ) ^ 2) ^ 2 +
      ivBubbleTail (2 * R))) atTop (𝓝 0) := by
    simpa using ((hp.pow 2).add hT).const_mul 131072
  refine ⟨squeeze_zero' (Eventually.of_forall fun R => div_nonneg ?_ (sq_nonneg _)) ?_ hbound, ?_⟩
  · rw [ivBlock_cumulant_eq R]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
        (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).1
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact ivBlock_wick_ratio_le hS hR
  · refine tendsto_atTop_mono (fun R => ?_) tendsto_natCast_atTop_atTop
    have h1 := ivBlockM2_ge R
    have h2 : (1 : ℝ) ≤ ∑ z ∈ boxFinset 4 R, Gc z := one_le_ivBallChi R
    have h3 : (R : ℝ) ≤ (2 * R + 1 : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ 2 * R + 1 := by have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith
      nlinarith [one_le_pow₀ this (n := 3)]
    nlinarith

/-! ## Part B. The double bubble with the exact bubble factor -/

/-- An injective placement into `B_L` bounds a square sum by the ball bubble `B(L)`. -/
lemma sum_sq_comp_le_ivBubble4 {α : Type*} (A : Finset α) (f : α → Site 4) (L : ℕ)
    (hinj : Set.InjOn f A) (hf : ∀ a ∈ A, f a ∈ boxFinset 4 L) :
    ∑ a ∈ A, Gc (f a) ^ 2 ≤ ivBubble4 L := by
  classical
  have e : ∑ y ∈ A.image f, Gc y ^ 2 = ∑ a ∈ A, Gc (f a) ^ 2 := Finset.sum_image hinj
  rw [← e]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact hf a ha)
    (fun _ _ _ => sq_nonneg _)

lemma bf_natAbs_sub_le_supDist (x u : Site 4) (k : Fin 4) : (u k - x k).natAbs ≤ supDist x u :=
  Finset.le_sup (f := fun i => (u i - x i).natAbs) (Finset.mem_univ k)

lemma bf_supDist_le_of_sub_mem {x y : Site 4} {L : ℕ} (h : y - x ∈ boxFinset 4 L) :
    supDist x y ≤ L :=
  Finset.sup_le fun i _ => by simpa using (mem_boxFinset.mp h) i

/-- Two points within distance `r` of `u` differ by a point of `B_{2r}`. -/
lemma bf_sub_mem_box_of_supDist {u v v' : Site 4} {r : ℕ} (hv : supDist u v ≤ r)
    (hv' : supDist u v' ≤ r) : v' - v ∈ boxFinset 4 (2 * r) := by
  rw [mem_boxFinset]
  intro k
  have h1 := (bf_natAbs_sub_le_supDist u v k).trans hv
  have h2 := (bf_natAbs_sub_le_supDist u v' k).trans hv'
  change ((v' - v) k).natAbs ≤ 2 * r
  have e : (v' - v) k = (v' k - u k) - (v k - u k) := by simp
  rw [e]
  have := Int.natAbs_sub_le (v' k - u k) (v k - u k)
  omega

/-- **Infinite-volume double bubble with the exact factor:** for any finite `A` inside the ball
of radius `r` around `u`,
`Σ_{v, v' ∈ A} G(v - u)² G(v' - v)² ≤ (Σ_{v ∈ A} G(v - u)²) · B(2r)`. -/
theorem iv_double_bubble_le (u : Site 4) (A : Finset (Site 4)) (r : ℕ)
    (hA : ∀ v ∈ A, supDist u v ≤ r) :
    ∑ v ∈ A, ∑ v' ∈ A, Gc (v - u) ^ 2 * Gc (v' - v) ^ 2 ≤
      (∑ v ∈ A, Gc (v - u) ^ 2) * ivBubble4 (2 * r) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact sum_sq_comp_le_ivBubble4 A (fun v' => v' - v) (2 * r)
    (fun a _ b _ h => sub_left_injective h)
    fun v' hv' => bf_sub_mem_box_of_supDist (hA v hv) (hA v' hv')

/-- **Wide-annulus form** (`A ⊆ A(u, r₁, r₂)`): the factor is `B(2 r₂)`, not `log(2 r₂)`. -/
theorem iv_wide_double_bubble_le (u : Site 4) (A : Finset (Site 4)) (r₁ r₂ : ℕ)
    (hA : ∀ v ∈ A, r₁ ≤ supDist u v ∧ supDist u v < r₂) :
    ∑ v ∈ A, ∑ v' ∈ A, Gc (v - u) ^ 2 * Gc (v' - v) ^ 2 ≤
      (∑ v ∈ A, Gc (v - u) ^ 2) * ivBubble4 (2 * r₂) :=
  iv_double_bubble_le u A r₂ fun v hv => (hA v hv).2.le

/-- The finite-box bubble around `v`: `B_n(v, L) = Σ_{‖v' - v‖_∞ ≤ L} G_n(v, v')²`. -/
noncomputable def box4Bubble (n : ℕ) (v : {v // v ∈ boxFinset 4 n}) (L : ℕ) : ℝ :=
  ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter (fun v' => supDist v.1 v'.1 ≤ L),
    box4G n v v' ^ 2

/-- `G_n(v, v') ≤ G(v' - v)` (free boundary conditions are dominated by the infinite volume). -/
lemma box4G_le_Gc (n : ℕ) (v v' : {v // v ∈ boxFinset 4 n}) : box4G n v v' ≤ Gc (v'.1 - v.1) := by
  change twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) v v' ≤ _
  rw [twoPt_graphS_unitEdge_eq_freeCorr]
  exact freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le _ _ _

/-- **The box bubble is at most the infinite-volume ball bubble**, uniformly in `n` and `v`. -/
theorem box4Bubble_le_ivBubble4 (n : ℕ) (v : {v // v ∈ boxFinset 4 n}) (L : ℕ) :
    box4Bubble n v L ≤ ivBubble4 L := by
  unfold box4Bubble
  refine (Finset.sum_le_sum fun v' _ => pow_le_pow_left₀ (box4G_nonneg n v v')
    (box4G_le_Gc n v v') 2).trans ?_
  set A := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    (fun v' => supDist v.1 v'.1 ≤ L)
  have hinj : Set.InjOn (fun v' : {v // v ∈ boxFinset 4 n} => v'.1 - v.1) A := by
    intro a _ b _ h
    simp only at h
    exact Subtype.ext (sub_left_injective h)
  have hmem : ∀ v' ∈ A, (fun v' : {v // v ∈ boxFinset 4 n} => v'.1 - v.1) v' ∈ boxFinset 4 L := by
    intro v' hv'
    have h := (Finset.mem_filter.mp hv').2
    rw [mem_boxFinset]
    intro k
    simpa using (bf_natAbs_sub_le_supDist v.1 v'.1 k).trans h
  exact sum_sq_comp_le_ivBubble4 A _ L hinj hmem

/-- **Finite-box double bubble with the exact factor (refines #143's
`box4_wide_double_bubble_le`):** on the annulus `A = {r₁ ≤ ‖v - u‖_∞ < r₂}` of `B_n`,
`Σ_{v, v' ∈ A} G_n(u,v)² G_n(v,v')² ≤ Σ_{v ∈ A} G_n(u,v)² B_n(v, 2 r₂)
  ≤ (Σ_{v ∈ A} G_n(u,v)²) · B(2 r₂)`. -/
theorem box4_wide_double_bubble_le_bubble (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
      ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
        box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
      ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
        box4G n u v ^ 2 * box4Bubble n v (2 * r₂) ∧
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
      ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
        box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
      (∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2) *
        ivBubble4 (2 * r₂) := by
  set A := (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
    (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
  have h1 : ∑ v ∈ A, ∑ v' ∈ A, box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
      ∑ v ∈ A, box4G n u v ^ 2 * box4Bubble n v (2 * r₂) := by
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold box4Bubble
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v' hv' => ?_) (fun _ _ _ => sq_nonneg _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bf_supDist_le_of_sub_mem ?_⟩
    exact bf_sub_mem_box_of_supDist (Finset.mem_filter.mp hv).2.2.le
      (Finset.mem_filter.mp hv').2.2.le
  refine ⟨h1, h1.trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (box4Bubble_le_ivBubble4 n v _) (sq_nonneg _)

end FiniteBubble

/-! ## Part C. The re-rooted second moment: exact factorization and switching symmetry -/

section SecondMoment

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- `doubleCurrentEventSum` depends on the event only up to `↔`. -/
lemma doubleCurrentEventSum_congr (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    {P Q : Current V → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m ↔ Q m) :
    doubleCurrentEventSum G β J A B P = doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  exact tsum_congr fun pq => by rw [if_congr (h _) rfl rfl]

/-- `wInt` of a sum-event indicator against `pairW` is `doubleCurrentEventSum` (any instance). -/
lemma wInt_pairW_ind_eq_inst (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] :
    wInt (pairW G β J A B) (fun p => if P (pairSum G p) then 1 else 0) =
      doubleCurrentEventSum G β J A B P := by
  unfold wInt pairW pairSum doubleCurrentEventSum
  rfl

/-- **Product rule** for any two sum events: `Z^{A₁B₁A₂B₂}[P(n₁+n₁') ∧ Q(n₂+n₂')] =
Z^{A₁,B₁}[P] · Z^{A₂,B₂}[Q]`. -/
lemma wInt_fourCurrent_and {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (P Q : Current V → Prop)
    [DecidablePred P] [DecidablePred Q] :
    wInt (fourCurrentWeight G β J A₁ B₁ A₂ B₂)
        (fun q => if P (pairSum G q.1) ∧ Q (pairSum G q.2) then 1 else 0) =
      doubleCurrentEventSum G β J A₁ B₁ P * doubleCurrentEventSum G β J A₂ B₂ Q := by
  rw [fourCurrentWeight_eq_prodW]
  simp_rw [ite_and_eq_mul]
  rw [wInt_prodW_mul (summable_pairW G β J A₁ B₁) (summable_pairW G β J A₂ B₂)
    (pairW_nonneg G hβ hJ A₁ B₁) (pairW_nonneg G hβ hJ A₂ B₂)
    (f := fun p => if P (pairSum G p) then (1 : ℝ) else 0)
    (g := fun p => if Q (pairSum G p) then (1 : ℝ) else 0)
    (C := 1) (D := 1) (fun _ => abs_ite_one_zero_le _) (fun _ => abs_ite_one_zero_le _)]
  exact congrArg₂ (· * ·) (wInt_pairW_ind_eq_inst G β J A₁ B₁ P)
    (wInt_pairW_ind_eq_inst G β J A₂ B₂ Q)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
/-- `N_W² = Σ_{v, v' ∈ W} 1[u ↔ v, u ↔ v' in m₁] · 1[u ↔ v, u ↔ v' in m₂]`. -/
lemma pairConnCount_sq_eq (W : Finset V) (u : V) (m₁ m₂ : Current V) :
    pairConnCount G W u m₁ m₂ ^ 2 = ∑ v ∈ W, ∑ v' ∈ W,
      (if (CurrentConnected G m₁ u v ∧ CurrentConnected G m₁ u v') ∧
          (CurrentConnected G m₂ u v ∧ CurrentConnected G m₂ u v') then (1 : ℝ) else 0) := by
  unfold pairConnCount
  rw [Finset.natCast_card_filter, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
  by_cases h1 : CurrentConnected G m₁ u v <;> by_cases h2 : CurrentConnected G m₂ u v <;>
    by_cases h3 : CurrentConnected G m₁ u v' <;> by_cases h4 : CurrentConnected G m₂ u v' <;>
    simp [h1, h2, h3, h4]

open Classical in
/-- **Rooted second moment, exact:**
`Z^{A₁B₁A₂B₂}[N_W²] = Σ_{v,v' ∈ W} Z^{A₁,B₁}[u↔v ∧ u↔v'] · Z^{A₂,B₂}[u↔v ∧ u↔v']`. -/
theorem wInt_fourCurrent_pairConnCount_sq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (W : Finset V) (u : V) :
    wInt (fourCurrentWeight G β J A₁ B₁ A₂ B₂)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) =
      ∑ v ∈ W, ∑ v' ∈ W,
        doubleCurrentEventSum G β J A₁ B₁
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') *
          doubleCurrentEventSum G β J A₂ B₂
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') := by
  simp_rw [pairConnCount_sq_eq]
  unfold wInt
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun v _ => summable_sum fun v' _ =>
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Summable.tsum_finsetSum fun v' _ => summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _]
  refine Finset.sum_congr rfl fun v' _ => ?_
  have h2 := wInt_fourCurrent_and G hβ hJ A₁ B₁ A₂ B₂
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v')
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v')
  unfold wInt at h2
  beta_reduce at h2
  exact h2

open Classical in
/-- **Re-rooted second moment, exact factorization (P35-C15c (c)):** for #111's re-rooted weight
(sources `x₁x₂, ∅, x₃x₄, ∅`, weighted by `u ∈ C₁ ∩ C₂`),
`Z_u[N_W²] = Σ_{v,v' ∈ W} Z^{x₁u,ux₂}[u↔v ∧ u↔v'] · Z^{x₃u,ux₄}[u↔v ∧ u↔v']`. -/
theorem wInt_reRooted_pairConnCount_sq_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) =
      ∑ v ∈ W, ∑ v' ∈ W,
        doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') *
          doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') := by
  have hsum : ∀ (Q : FourCurrentConfig G → Prop) [DecidablePred Q], Summable fun q =>
      reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q *
        (if Q q then (1 : ℝ) else 0) := fun Q _ =>
    (summable_reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u).of_nonneg_of_le
      (fun q => mul_nonneg
        (reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q)
        (by split_ifs <;> norm_num))
      fun q => by
        have := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q
        split_ifs <;> simp [this]
  simp_rw [pairConnCount_sq_eq]
  unfold wInt
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun v _ => summable_sum fun v' _ => hsum _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Summable.tsum_finsetSum fun v' _ => hsum _]
  refine Finset.sum_congr rfl fun v' _ => ?_
  have h := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    (fun d => (CurrentConnected G d.1 u v ∧ CurrentConnected G d.1 u v') ∧
      (CurrentConnected G d.2 u v ∧ CurrentConnected G d.2 u v'))
  unfold wInt at h
  simp only [sumData] at h
  refine (tsum_mul_ite_congr _ _ _ fun _ => Iff.rfl).trans (h.trans ?_)
  have h2 := wInt_fourCurrent_and G hβ hJ (pairSrc x₁ x₂ ∆ pairSrc x₁ u) (pairSrc x₁ u)
    (pairSrc x₃ x₄ ∆ pairSrc x₃ u) (pairSrc x₃ u)
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v')
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v')
  unfold wInt at h2
  beta_reduce at h2
  refine (tsum_mul_ite_congr _ _ _ fun _ => Iff.rfl).trans (h2.trans ?_)
  rw [dce_reRooted_sources, dce_reRooted_sources]

open Classical in
/-- **Switching symmetry of the two-vertex event (P35-C15c (c)):**
`Z^{x₁u, ux₂}[u↔v ∧ u↔v'] = Z^{x₁v, vx₂}[u↔v ∧ u↔v']`. Both sides switch to
`Z^{x₂x₁, ∅}[u↔v ∧ u↔v' ∧ · ↔ x₂]`, and `u ↔ x₂ ⟺ v ↔ x₂` on `{u ↔ v}`. -/
theorem doubleCurrentEventSum_twoVertex_reroot (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') =
      doubleCurrentEventSum G β J (pairSrc x₁ v) (pairSrc v x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') := by
  have hu : pairSrc x₁ u = pairSrc x₂ x₁ ∆ pairSrc u x₂ := by
    rw [pairSrc_comm u x₂, pairSrc_symmDiff_pairSrc]
  have hv : pairSrc x₁ v = pairSrc x₂ x₁ ∆ pairSrc v x₂ := by
    rw [pairSrc_comm v x₂, pairSrc_symmDiff_pairSrc]
  rw [hu, hv, doubleCurrentEventSum_switch_pairSrc, doubleCurrentEventSum_switch_pairSrc]
  refine doubleCurrentEventSum_congr G β J _ _ fun m => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2⟩, CurrentConnected.trans G (CurrentConnected.symm G h1) h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2⟩, CurrentConnected.trans G h1 h3⟩

end SecondMoment

/-! ## Part D. The fixed-`c₀` audit: the moment ratio forces the first moment -/

section FixedC0

variable {Ω : Type*}

/-- For an integer-valued count (`0 ≤ X ≤ X²`), Paley–Zygmund goodness at `c₀` forces the first
moment: `firstMomentBad w X c₀ ≤ momentRatioBad w X c₀`. Indeed
`c₀ Z[1] Z[X²] ≤ Z[X]² ≤ Z[X] Z[X²]`, so `c₀ Z[1] ≤ Z[X]`. -/
theorem firstMomentBad_le_momentRatioBad {w X : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX : ∀ ω, X ω ≤ X ω ^ 2) (hs2 : Summable fun ω => w ω * X ω ^ 2)
    (c₀ : ℝ) : firstMomentBad w X c₀ ≤ momentRatioBad w X c₀ := by
  have hs1 : Summable fun ω => w ω * X ω :=
    hs2.of_nonneg_of_le (fun ω => mul_nonneg (hw ω) (hX0 ω))
      (fun ω => mul_le_mul_of_nonneg_left (hX ω) (hw ω))
  have h12 : wInt w X ≤ wInt w (fun ω => X ω ^ 2) :=
    hs1.tsum_le_tsum (fun ω => mul_le_mul_of_nonneg_left (hX ω) (hw ω)) hs2
  have h1 : 0 ≤ wInt w X := tsum_nonneg fun ω => mul_nonneg (hw ω) (hX0 ω)
  have hZ : 0 ≤ wInt w (fun _ => 1) := tsum_nonneg fun ω => mul_nonneg (hw ω) zero_le_one
  unfold firstMomentBad momentRatioBad
  by_cases hA : c₀ * wInt w (fun _ => 1) ≤ wInt w X
  · rw [ite_eq_left hA]
    split_ifs
    · exact le_rfl
    · exact hZ
  · rw [ite_eq_right hA]
    by_cases hB : c₀ * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤ (wInt w X) ^ 2 ∧
        0 < wInt w (fun ω => X ω ^ 2)
    · exfalso
      apply hA
      have : c₀ * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤
          wInt w X * wInt w (fun ω => X ω ^ 2) :=
        hB.1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h12 h1)
      exact le_of_mul_le_mul_right this hB.2
    · rw [ite_eq_right hB]

/-- **Audit catch 2, formal half:** #122's wide moment-ratio Prop at any `c₀ ≥ 0` implies #132's
first-moment Prop at level `c₀` with block weight `β ≡ 1` on all points, with the same `η`.
So a fixed `c₀` needs `Z_u[N] ≥ c₀ Z_u[1]` off an `η`-small set; in the finite-bubble branch the
mean count is expected to vanish on far blocks, which rules this out (the matching first-moment
upper bound is not proved here). -/
theorem wideFirstMomentLowerOn_of_wideMomentRatio {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {rlo rhi : ℕ → ℕ → ℕ} {c₀ : ℝ} {η : ℕ → ℝ}
    (h : InfVol4WideMomentRatio L T b rlo rhi c₀ η) :
    InfVol4WideFirstMomentLowerOn L T b rlo rhi (fun _ _ _ _ _ _ => True) (fun _ _ => 1) c₀ η := by
  classical
  filter_upwards [h] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ j hj
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) (hn h₁ h₂ h₃ h₄ j hj)
  set Gr := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ Gr.edgeFinset, 0 ≤ unitEdgeCoupling Gr e := fun e _ =>
    unitEdgeCoupling_nonneg Gr e
  have hw := reRootedWeight_nonneg Gr betaC_four_pos.le hJ (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅
    (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅ ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u
  set K : ℝ := (((b R j).biUnion fun k => ivAnnulus n u.1 k).card : ℝ)
  have hs2 : Summable fun q => ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u q *
      ivWideShellCount n u (b R j) (rlo R j) (rhi R j) q ^ 2 :=
    ((summable_reRootedWeight Gr _ _ _ _ _ _ _ _ u).mul_right (K ^ 2)).of_nonneg_of_le
      (fun q => mul_nonneg (hw q) (sq_nonneg _))
      (fun q => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ivWideShellCount_nonneg _ _ _ _ _ q)
        (ivWideShellCount_le _ _ _ _ _ q) 2) (hw q))
  simp only [ite_true, mul_one]
  exact firstMomentBad_le_momentRatioBad hw (ivWideShellCount_nonneg _ _ _ _ _)
    (fun q => by unfold ivWideShellCount; exact_mod_cast Nat.le_self_pow two_ne_zero _) hs2 c₀

end FixedC0

end Triviality
end Ising
end StatMech
