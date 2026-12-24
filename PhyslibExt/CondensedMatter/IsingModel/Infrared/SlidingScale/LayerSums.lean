/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.CosineSeries
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PosDefBlockBound

/-!
# Layer sums of a reflection positive kernel

Let `Φ n : ℤ^D → ℝ`, `n ∈ ℤ`, be the values of a two-point function on the layer at height `n`
over a hyperplane. Reflection positivity across the hyperplane, tested on finitely many points, says

`∑ c(i, k) c(j, k') Φ (a_i + a_j) (k' - k - a_i b) ≥ 0`   (`LayerRP`),

where `b ∈ ℤ^D` is `0` for a coordinate hyperplane and a unit vector for a diagonal one. If the
layers are summable, then for every momentum `Q` and `2 s = Q · b` the layer sums

`layerSum n = ∑_v Φ n v cos (Q · v + n s)`

have nonnegative Hankel form (`hankel_layerSum`). The proof tests with
`c_i cos (Q · k + a_i s)` and `c_i sin (Q · k + a_i s)` on a cube of side `N`, divides by `N ^ D`
and lets `N → ∞` (`tendsto_cube_average`).

`tsum_layers` sums the layers: if also `Φ (-n) (v + n b) = Φ n v`, then
`∑_{n, v} Φ n v cos (τ n + Q · v + n s) = cosSum layerSum τ`.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset Filter Topology StatMech.Ising.Scaling

variable {D : ℕ}

/-- `Q · v` for `v ∈ ℤ^D`. -/
noncomputable def dotZ (Q : Fin D → ℝ) (v : Fin D → ℤ) : ℝ := ∑ i, Q i * v i

lemma dotZ_add (Q : Fin D → ℝ) (v w : Fin D → ℤ) : dotZ Q (v + w) = dotZ Q v + dotZ Q w := by
  simp [dotZ, mul_add, sum_add_distrib]

lemma dotZ_sub (Q : Fin D → ℝ) (v w : Fin D → ℤ) : dotZ Q (v - w) = dotZ Q v - dotZ Q w := by
  simp [dotZ, mul_sub, sum_sub_distrib]

lemma dotZ_smul (Q : Fin D → ℝ) (n : ℤ) (v : Fin D → ℤ) : dotZ Q (n • v) = n * dotZ Q v := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring

/-! ### Averages over cubes -/

/-- Number of pairs in the cube `[0, N)^D` with difference `z`. -/
def overlap (D N : ℕ) (z : Fin D → ℤ) : ℕ := #{k ∈ cube D N | k + z ∈ cube D N}

lemma overlap_le (N : ℕ) (z : Fin D → ℤ) : overlap D N z ≤ N ^ D :=
  (card_filter_le _ _).trans (card_cube D N).le

lemma overlap_eq (N : ℕ) (z : Fin D → ℤ) : overlap D N z = ∏ i, (N - (z i).natAbs) := by
  have : ({k ∈ cube D N | k + z ∈ cube D N} : Finset _) =
      Fintype.piFinset fun i => Ico (max 0 (-z i)) (min (N : ℤ) (N - z i)) := by
    ext k
    simp only [mem_filter, mem_cube, Fintype.mem_piFinset, mem_Ico, Pi.add_apply, max_le_iff,
      lt_min_iff]
    constructor
    · rintro ⟨h, h'⟩ i
      have := h i; have := h' i; omega
    · intro h
      exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩
  rw [overlap, this, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  rw [Int.card_Ico]
  omega

lemma tendsto_overlap (z : Fin D → ℤ) :
    Tendsto (fun N : ℕ => (overlap D N z : ℝ) / (N : ℝ) ^ D) atTop (𝓝 1) := by
  have h1 : ∀ i, Tendsto (fun N : ℕ => ((N - (z i).natAbs : ℕ) : ℝ) / N) atTop (𝓝 1) := fun i => by
    have h : Tendsto (fun N : ℕ => 1 - ((z i).natAbs : ℝ) / N) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop ((z i).natAbs + 1)] with N hN
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self this]
  have h := tendsto_finsetProd (univ : Finset (Fin D)) fun i _ => h1 i
  simp only [prod_const_one] at h
  refine h.congr fun N => ?_
  rw [overlap_eq, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **Cube averages.** `N ^ (-D) ∑_{k, k' ∈ [0, N)^D} ψ (k' - k) → ∑ ψ` for summable `ψ`. -/
lemma tendsto_cube_average {ψ : (Fin D → ℤ) → ℝ} (hψ : Summable ψ) :
    Tendsto (fun N : ℕ => (∑ k ∈ cube D N, ∑ k' ∈ cube D N, ψ (k' - k)) / (N : ℝ) ^ D) atTop
      (𝓝 (∑' z, ψ z)) := by
  have hite : ∀ (N : ℕ) (k : Fin D → ℤ),
      Summable fun z => if k + z ∈ cube D N then ψ z else 0 := fun N k =>
    Summable.of_norm_bounded hψ.norm fun z => by split_ifs <;> simp
  have hrow : ∀ (N : ℕ) (k : Fin D → ℤ), ∑ k' ∈ cube D N, ψ (k' - k) =
      ∑' z, if k + z ∈ cube D N then ψ z else 0 := fun N k => by
    calc ∑ k' ∈ cube D N, ψ (k' - k) = ∑' k', if k' ∈ cube D N then ψ (k' - k) else 0 := by
          rw [tsum_eq_sum (s := cube D N) fun x hx => by simp [hx]]
          exact sum_congr rfl fun x hx => by simp [hx]
      _ = _ := by
          rw [← (Equiv.addLeft k).tsum_eq]
          simp
  have hrw : ∀ N : ℕ, (∑ k ∈ cube D N, ∑ k' ∈ cube D N, ψ (k' - k)) / (N : ℝ) ^ D =
      ∑' z, ψ z * ((overlap D N z : ℝ) / (N : ℝ) ^ D) := fun N => by
    simp_rw [hrow]
    rw [← Summable.tsum_finsetSum fun k _ => hite N k, ← tsum_div_const]
    refine tsum_congr fun z => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, overlap]
    ring
  simp_rw [hrw]
  refine tendsto_tsum_of_dominated_convergence (bound := fun z => |ψ z|) hψ.abs
    (fun z => by simpa using (tendsto_overlap z).const_mul (ψ z)) ?_
  refine Eventually.of_forall fun N z => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ ?_ (by positivity))
  exact_mod_cast overlap_le N z

/-! ### Hankel forms of layer sums -/

/-- Reflection positivity of the layers `Φ`, tested at the heights `a i` and on cubes. -/
def LayerRP (Φ : ℕ → (Fin D → ℤ) → ℝ) (b : Fin D → ℤ) (a : ℕ → ℕ) : Prop :=
  ∀ (M N : ℕ) (c : ℕ → (Fin D → ℤ) → ℝ), 0 ≤ ∑ i ∈ range M, ∑ j ∈ range M,
    ∑ k ∈ cube D N, ∑ k' ∈ cube D N,
      c i k * c j k' * Φ (a i + a j) (k' - k - (a i : ℤ) • b)

/-- The layer sum `∑_v Φ n v cos (Q · v + n s)`. -/
noncomputable def layerSum (Φ : ℕ → (Fin D → ℤ) → ℝ) (Q : Fin D → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  ∑' v, Φ n v * Real.cos (dotZ Q v + n * s)

/-- **Layer sums of a reflection positive kernel have nonnegative Hankel form.** -/
theorem hankel_layerSum {Φ : ℕ → (Fin D → ℤ) → ℝ} {b : Fin D → ℤ} {a : ℕ → ℕ}
    (hΦ : ∀ n, Summable (Φ n)) (hRP : LayerRP Φ b a) {Q : Fin D → ℝ} {s : ℝ}
    (hs : 2 * s = dotZ Q b) (M : ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range M, ∑ j ∈ range M, c i * c j * layerSum Φ Q s (a i + a j) := by
  let ψ : ℕ → ℕ → (Fin D → ℤ) → ℝ := fun i j z => Φ (a i + a j) (z - (a i : ℤ) • b) *
    Real.cos (dotZ Q (z - (a i : ℤ) • b) + ((a i + a j : ℕ) : ℝ) * s)
  have hterm : ∀ n, Summable fun v => Φ n v * Real.cos (dotZ Q v + n * s) := fun n =>
    Summable.of_norm_bounded (hΦ n).norm fun v => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hψs : ∀ i j, Summable (ψ i j) := fun i j =>
    (Equiv.subRight ((a i : ℤ) • b)).summable_iff.mpr (hterm (a i + a j))
  have hψt : ∀ i j, ∑' z, ψ i j z = layerSum Φ Q s (a i + a j) := fun i j =>
    (Equiv.subRight ((a i : ℤ) • b)).tsum_eq
      (fun v => Φ (a i + a j) v * Real.cos (dotZ Q v + ((a i + a j : ℕ) : ℝ) * s))
  have hlim : Tendsto (fun N : ℕ => ∑ i ∈ range M, ∑ j ∈ range M, c i * c j *
      ((∑ k ∈ cube D N, ∑ k' ∈ cube D N, ψ i j (k' - k)) / (N : ℝ) ^ D)) atTop
      (𝓝 (∑ i ∈ range M, ∑ j ∈ range M, c i * c j * layerSum Φ Q s (a i + a j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => by
      rw [← hψt]
      exact (tendsto_cube_average (hψs i j)).const_mul _
  refine ge_of_tendsto' hlim fun N => ?_
  have h1 := hRP M N fun i k => c i * Real.cos (dotZ Q k + a i * s)
  have h2 := hRP M N fun i k => c i * Real.sin (dotZ Q k + a i * s)
  have h3 := div_nonneg (add_nonneg h1 h2) (pow_nonneg (Nat.cast_nonneg N) D : (0 : ℝ) ≤ _)
  refine h3.trans_eq ?_
  simp only [← sum_add_distrib, sum_div, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun k' _ => ?_
  have hphase : dotZ Q (k' - k - (a i : ℤ) • b) + ((a i + a j : ℕ) : ℝ) * s =
      (dotZ Q k' + a j * s) - (dotZ Q k + a i * s) := by
    rw [dotZ_sub, dotZ_sub, dotZ_smul, ← hs]
    push_cast
    ring
  simp only [ψ]
  rw [hphase, Real.cos_sub]
  ring

/-! ### Summing the layers -/

section Layers

variable {Φ : ℤ → (Fin D → ℤ) → ℝ} {b : Fin D → ℤ} {Q : Fin D → ℝ} {s : ℝ}

lemma summable_phase {α : Type*} {f : α → ℝ} (hf : Summable f) (θ : α → ℝ) :
    Summable fun x => f x * Real.cos (θ x) :=
  Summable.of_norm_bounded hf.norm fun v => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- The layer at height `n` together with the layer at height `-n`. -/
lemma layer_add_neg (hΦ : ∀ n, Summable (Φ n)) (hsym : ∀ n v, Φ (-n) (v + n • b) = Φ n v)
    (hs : 2 * s = dotZ Q b) (τ : ℝ) (n : ℕ) :
    (∑' v, Φ (n : ℤ) v * Real.cos (τ * (n : ℤ) + dotZ Q v + (n : ℤ) * s)) +
      ∑' v, Φ (-(n : ℤ)) v * Real.cos (τ * (-(n : ℤ) : ℤ) + dotZ Q v + (-(n : ℤ) : ℤ) * s) =
      2 * (layerSum (fun n => Φ n) Q s n * Real.cos (n * τ)) := by
  rw [← (Equiv.addRight ((n : ℤ) • b)).tsum_eq
    (fun v => Φ (-(n : ℤ)) v * Real.cos (τ * (-(n : ℤ) : ℤ) + dotZ Q v + (-(n : ℤ) : ℤ) * s))]
  simp only [Equiv.coe_addRight, hsym]
  rw [← Summable.tsum_add (summable_phase (hΦ _) _) (summable_phase (hΦ _) _), layerSum,
    ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e1 : τ * ((n : ℤ) : ℝ) + dotZ Q v + ((n : ℤ) : ℝ) * s =
      (dotZ Q v + n * s) + n * τ := by push_cast; ring
  have e2 : τ * ((-(n : ℤ) : ℤ) : ℝ) + dotZ Q (v + (n : ℤ) • b) + ((-(n : ℤ) : ℤ) : ℝ) * s =
      (dotZ Q v + n * s) - n * τ := by
    rw [dotZ_add, dotZ_smul, ← hs]; push_cast; ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]
  ring

/-- **The full sum is the cosine series of the layer sums.** -/
theorem tsum_layers (hΦ : Summable fun p : ℤ × (Fin D → ℤ) => Φ p.1 p.2)
    (hsym : ∀ n v, Φ (-n) (v + n • b) = Φ n v) (hs : 2 * s = dotZ Q b) (τ : ℝ) :
    ∑' n : ℤ, ∑' v, Φ n v * Real.cos (τ * n + dotZ Q v + n * s) =
      cosSum (layerSum (fun n => Φ n) Q s) τ := by
  have hlay : ∀ n, Summable (Φ n) := fun n => hΦ.prod_factor n
  have hF : Summable fun p : ℤ × (Fin D → ℤ) =>
      Φ p.1 p.2 * Real.cos (τ * p.1 + dotZ Q p.2 + p.1 * s) := summable_phase hΦ _
  set h : ℤ → ℝ := fun n => ∑' v, Φ n v * Real.cos (τ * n + dotZ Q v + n * s) with hh
  have hhs : Summable h := hF.prod
  have hpos : Summable fun n : ℕ => h ((n + 1 : ℕ) : ℤ) :=
    hhs.comp_injective fun a b hab => by simpa using hab
  have hneg : Summable fun n : ℕ => h (-((n + 1 : ℕ) : ℤ)) :=
    hhs.comp_injective fun a b hab => by simpa using hab
  have hnat : Summable fun n : ℕ => h (n : ℤ) := hhs.comp_injective Nat.cast_injective
  have h1 := tsum_of_nat_of_neg_add_one (f := h) hnat (by simpa using hneg)
  rw [h1, hnat.tsum_eq_zero_add]
  have h2 : ∑' n : ℕ, h (-((n : ℤ) + 1)) = ∑' n : ℕ, h (-((n + 1 : ℕ) : ℤ)) := by simp
  rw [h2, add_assoc, ← hpos.tsum_add hneg]
  unfold cosSum
  congr 1
  · simp [hh, layerSum]
  · rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have := layer_add_neg hlay hsym hs τ (n + 1)
    simp only [hh]
    rw [this]
    push_cast
    rfl

/-- The layer sums over nonnegative heights are summable. -/
lemma summable_layerSum (hΦ : Summable fun p : ℤ × (Fin D → ℤ) => Φ p.1 p.2) :
    Summable (layerSum (fun n => Φ n) Q s) := by
  have hF : Summable fun p : ℤ × (Fin D → ℤ) =>
      Φ p.1 p.2 * Real.cos (dotZ Q p.2 + p.1 * s) := summable_phase hΦ _
  have := hF.prod.comp_injective (i := ((↑) : ℕ → ℤ)) Nat.cast_injective
  refine this.congr fun n => ?_
  simp [layerSum]

end Layers

end StatMech.Ising.Infrared.SlidingScale
