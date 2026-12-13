/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.KozmaNitzanExtension
public import MathlibExt.Probability.Percolation.OrientedFiniteRange
public import MathlibExt.Probability.Percolation.SlabBlockRenormalization
public import MathlibExt.Probability.Percolation.VanDenBergKeane
public import MathlibExt.Probability.Percolation.PcUpperOriented
public import MathlibExt.Probability.Percolation.SharpnessBelowPc
public import MathlibExt.Probability.Percolation.TranslationInvariance

/-!
# Unconditional critical percolation vanishing `θ_d(p_c(d)) = 0` (`d ≥ 2`) and BGN/GM theorems

This module completes the Kozma–Nitzan (2019) / Grimmett–Marstrand (1990) / Barsky–Grimmett–Newman
(1991) program unconditionally in all dimensions `d ≥ 2` (and slab/half-space theorems in `d ≥ 3`):

## Main results

* `StatMech.Percolation.exists_knScaleParams`: for `d ≥ 2`, `p₀ < 1`, `θ_d(p₀) > 0`, and `β > 0`,
  extracts a complete finite-graph renormalization package `P : KNScaleParams d` at a strictly
  smaller density `P.q < p₀`.
* `StatMech.Percolation.kn_finite_triangle_exit_lower`: layer-by-layer promise-keeping exploration
  on the finite tilted triangle `T_M`, combining `kn_root_relay_lemma`, `kn_relay_lemma`, a
  supermartingale product bound `≤ ((1 / 8) ^ 4) ^ |S|`, and
  `exists_closed_oriented_contour_with_parent` to obtain
  `ℙ_q(exitInSet d S_r (3 * r * M)) ≥ (3 / 8) * P.cm` uniformly in `M ≥ 1`.
* `StatMech.Percolation.exists_lt_theta_pos_of_theta_pos`: for every `d ≥ 2` and `p₀ ∈ [0, 1]`,
  `θ_d(p₀) > 0` implies `∃ q < p₀, θ_d(q) > 0`.
* `StatMech.Percolation.theta_pc_eq_zero`, `StatMech.Percolation.theta_pc_eq_zero_three`:
  unconditional absence of infinite clusters at criticality: `θ_d(p_c(d)) = 0` for all `d ≥ 2`
  (and `θ_3(p_c(3)) = 0`).
* `StatMech.Percolation.continuous_thetaOnUnit`,
  `StatMech.Percolation.continuous_thetaOnUnit_three`:
  unconditional global continuity of `p ↦ θ_d(p)` on `[0, 1]` for all `d ≥ 2` (and `d = 3`).
* `StatMech.Percolation.exists_lt_thetaSlab_pos_of_theta_pos`: for `d ≥ 3`, `θ_d(p₀) > 0` implies
  `∃ q < p₀, ∃ K, θ_{S(d, K)}(q) > 0`.
* `StatMech.Percolation.barsky_grimmett_newman_unconditional`: for all `d ≥ 3`,
  `p_c(ℍ_d) = p_c(ℤ^d)`, `lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)`, and `θ_{ℍ_d}(p_c(ℤ^d)) = 0`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice StatMech.ConfigSpace
open MathlibExt.Probability.Percolation.ThetaContinuityWanted

/-! ## A. Extraction of `KNScaleParams` below any supercritical `p₀ < 1` -/

section ParameterExtraction

/-- Given `d ≥ 2`, `p₀ < 1` with `θ_d(p₀) > 0`, and any target relay failure `β > 0`, there exists
a complete Kozma–Nitzan scale package `P : KNScaleParams d` with `P.q < p₀` and `P.β = β`. -/
theorem exists_knScaleParams {d : ℕ} (hd : 2 ≤ d) {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_lt1 : p₀ < 1)
    (hθ : 0 < theta d p₀ hp₀) {β : ℝ} (hβ : 0 < β) :
    ∃ P : KNScaleParams d, P.q < p₀ ∧ P.β = β := by
  have hd0 : 0 < d := by omega
  have hp₀_pos : 0 < p₀ := by
    by_contra h0
    have hp₀_eq : p₀ = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hlt_pc : p₀ < pc d := by rw [hp₀_eq]; exact (pc_nontrivial_elementary hd).1
    have hzero := theta_eq_zero_of_lt_pc hd0 hp₀ hlt_pc
    linarith
  let τ : ℝ := β / 8
  have hτ_pos : 0 < τ := by dsimp only [τ]; linarith
  have hτ_lt : τ < β / 4 := by dsimp only [τ]; linarith
  let γ : ℝ := min (τ * β / 16) β
  have hγ_pos : 0 < γ := lt_min (by positivity) hβ
  have hγ_le_β : γ ≤ β := min_le_right _ _
  have hγ_tau : 2 * γ / τ < β / 4 := by
    have h1 : γ ≤ τ * β / 16 := min_le_left _ _
    have h2 : 2 * γ / τ ≤ 2 * (τ * β / 16) / τ := by
      gcongr
    have h3 : 2 * (τ * β / 16) / τ = β / 8 := by field_simp [hτ_pos.ne']; ring
    linarith
  obtain ⟨m, hm_ge1, horth_p0⟩ := exists_seed_orthantFace_reach hd0 hp₀ hθ hγ_pos
  have hp₀R_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pos
  have hp₀_half_pos : (0 : ℝ) < (p₀ : ℝ) / 2 := by linarith
  let c_lo : ℝ := ((p₀ : ℝ) / 2) ^ (latEdges (boxFinset d m)).card
  have hc_lo_pos : 0 < c_lo := pow_pos hp₀_half_pos _
  let K₁ : ℕ := max 1 (Nat.ceil (20 / (β * c_lo)))
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK₁_ge : 20 / (β * c_lo) ≤ (K₁ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (20 / (β * c_lo))))
  let L_val : ℕ := (2 * (4 * m + 2) + 1) ^ d * K₁
  have h1p₀_pos : (0 : ℝ) < 1 - (p₀ : ℝ) := by
    have hlt : (p₀ : ℝ) < 1 := by exact_mod_cast hp₀_lt1
    linarith
  let b_lo : ℝ := (1 - (p₀ : ℝ)) ^ (2 * d * L_val)
  have hb_lo_pos : 0 < b_lo := pow_pos h1p₀_pos _
  let R : ℕ := max 1 (Nat.ceil (5 / (β * b_lo)))
  have hR_pos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hR_ge : 5 / (β * b_lo) ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (5 / (β * b_lo))))
  let r : ℕ := (2 * d + 20) * (R * (2 * m + 3)) + 20 + m
  have hmr : m ≤ r := by omega
  have hr_W : (2 * d + 20) * (R * (2 * m + 3)) + 20 ≤ r := by omega
  have hr_p0 := horth_p0 r hmr ⟨0, hd0⟩ true (fun _ => true)
  have h2r_p0 := horth_p0 (2 * r) (by omega) ⟨0, hd0⟩ true (fun _ => true)
  obtain ⟨q, hq, hq_ge_half, hq_lt_p0, horth_q⟩ :=
    exists_lt_two_scale_orthantFace_reach hd0 hp₀ hp₀_pos hr_p0 h2r_p0
  have hq_pos : 0 < q := by
    have hqR : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hp₀_half_pos hq_ge_half
    exact_mod_cast hqR
  have hq_lt1 : q < 1 := lt_trans hq_lt_p0 hp₀_lt1
  have hK₁_cheb : 4 / ((K₁ : ℝ) * (q : ℝ) ^ (latEdges (boxFinset d m)).card) < β / 4 := by
    have hq_pow : c_lo ≤ (q : ℝ) ^ (latEdges (boxFinset d m)).card :=
      pow_le_pow_left₀ hp₀_half_pos.le hq_ge_half _
    have hden_pos : 0 < (K₁ : ℝ) * (q : ℝ) ^ (latEdges (boxFinset d m)).card :=
      mul_pos (Nat.cast_pos.mpr hK₁_pos) (pow_pos (by exact_mod_cast hq_pos) _)
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 20 ≤ β * ((K₁ : ℝ) * c_lo) := by
      have hmul := mul_le_mul_of_nonneg_left hK₁_ge (mul_pos hβ hc_lo_pos).le
      have heq : β * c_lo * (20 / (β * c_lo)) = 20 := by
        field_simp [(mul_pos hβ hc_lo_pos).ne']
      linarith
    have h2 : β * ((K₁ : ℝ) * c_lo) ≤
        β * ((K₁ : ℝ) * (q : ℝ) ^ (latEdges (boxFinset d m)).card) := by
      gcongr
    linarith
  have hR_close :
      1 / ((1 - (q : ℝ)) ^ (2 * d * ((2 * (4 * m + 2) + 1) ^ d * K₁)) * (R : ℝ)) < β / 4 := by
    have h1q_ge : 1 - (p₀ : ℝ) ≤ 1 - (q : ℝ) := by
      have hlt : (q : ℝ) < (p₀ : ℝ) := by exact_mod_cast hq_lt_p0
      linarith
    have h1q_pos : (0 : ℝ) < 1 - (q : ℝ) := lt_of_lt_of_le h1p₀_pos h1q_ge
    have hq_pow : b_lo ≤ (1 - (q : ℝ)) ^ (2 * d * L_val) :=
      pow_le_pow_left₀ h1p₀_pos.le h1q_ge _
    have hden_pos : 0 < (1 - (q : ℝ)) ^ (2 * d * L_val) * (R : ℝ) :=
      mul_pos (pow_pos h1q_pos _) (Nat.cast_pos.mpr hR_pos)
    change 1 / ((1 - (q : ℝ)) ^ (2 * d * L_val) * (R : ℝ)) < β / 4
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 5 ≤ β * (b_lo * (R : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hR_ge (mul_pos hβ hb_lo_pos).le
      have heq : β * b_lo * (5 / (β * b_lo)) = 5 := by
        field_simp [(mul_pos hβ hb_lo_pos).ne']
      linarith
    have h2 : β * (b_lo * (R : ℝ)) ≤ β * ((1 - (q : ℝ)) ^ (2 * d * L_val) * (R : ℝ)) := by
      gcongr
    linarith
  exact ⟨{
    m := m
    hm := hm_ge1
    q := q
    hq := hq
    hq_pos := hq_pos
    hq_lt1 := hq_lt1
    β := β
    hβ := hβ
    τ := τ
    hτ_pos := hτ_pos
    hτ_lt := hτ_lt
    γ := γ
    hγ_pos := hγ_pos
    hγ_tau := hγ_tau
    hγ_le_β := hγ_le_β
    K₁ := K₁
    hK₁_pos := hK₁_pos
    hK₁_cheb := hK₁_cheb
    R := R
    hR_pos := hR_pos
    hR_close := hR_close
    r := r
    hmr := hmr
    hr_W := hr_W
    horth := fun ℓ hℓ i s σ => by linarith [horth_q ℓ hℓ i s σ]
  }, hq_lt_p0, rfl⟩

end ParameterExtraction

/-! ## B. Tilted triangle enumeration, coarse embedding, and promise-keeping exploration -/

section Exploration

/-- Row `a` of the tilted 2D oriented lattice: `(a, 2 j - a)` for `j = 0, ..., a`. -/
def layerRow (a : ℕ) : List (ℤ × ℤ) :=
  (List.range (a + 1)).map fun j : ℕ => ((a : ℤ), 2 * (j : ℤ) - (a : ℤ))

/-- Layer-by-layer enumeration of the tilted triangle
`T_M = {(a, b) : 0 ≤ a ≤ M, |b| ≤ a, 2 ∣ a + b}`. -/
def layerList (M : ℕ) : List (ℤ × ℤ) :=
  (List.range (M + 1)).flatMap layerRow

private lemma mem_layerRow_iff {a : ℕ} {v : ℤ × ℤ} :
    v ∈ layerRow a ↔ v.1 = (a : ℤ) ∧ -(a : ℤ) ≤ v.2 ∧ v.2 ≤ (a : ℤ) ∧ (v.1 + v.2) % 2 = 0 := by
  simp only [layerRow, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨rfl, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨((v.1 + v.2) / 2).toNat, by omega, ?_⟩
    ext <;> dsimp only <;> omega

private lemma mem_layerList_iff {M : ℕ} {v : ℤ × ℤ} :
    v ∈ layerList M ↔
      0 ≤ v.1 ∧ v.1 ≤ (M : ℤ) ∧ -v.1 ≤ v.2 ∧ v.2 ≤ v.1 ∧ (v.1 + v.2) % 2 = 0 := by
  simp only [layerList, List.mem_flatMap, List.mem_range, mem_layerRow_iff]
  constructor
  · rintro ⟨a, ha, h1, h2, h3, h4⟩
    omega
  · rintro ⟨h0, hM, hlo, hhi, heven⟩
    exact ⟨v.1.toNat, by omega, by omega, by omega, by omega, heven⟩

private lemma nodup_layerRow (a : ℕ) : (layerRow a).Nodup := by
  refine List.nodup_range.map (fun j₁ j₂ h => ?_)
  have h2 : 2 * (j₁ : ℤ) - (a : ℤ) = 2 * (j₂ : ℤ) - (a : ℤ) := congrArg Prod.snd h
  omega

private lemma nodup_layerList (M : ℕ) : (layerList M).Nodup := by
  rw [layerList, List.nodup_flatMap]
  refine ⟨fun a _ => nodup_layerRow a, ?_⟩
  refine List.nodup_range.imp fun {a₁ a₂} hne => ?_
  dsimp only [Function.onFun]
  rw [List.disjoint_iff_ne]
  intro v₁ hv₁ v₂ hv₂ heq
  rw [mem_layerRow_iff] at hv₁ hv₂
  rw [heq] at hv₁
  omega

private lemma layerList_succ (M : ℕ) : layerList (M + 1) = layerList M ++ layerRow (M + 1) := by
  simp only [layerList, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private lemma layerList_head (M : ℕ) :
    ∃ hpos : 0 < (layerList M).length, (layerList M)[0]'hpos = (0, 0) := by
  induction M with
  | zero =>
    refine ⟨by simp [layerList, layerRow], ?_⟩
    simp [layerList, layerRow]
  | succ M ih =>
    rcases ih with ⟨hpos, h0⟩
    have hpos' : 0 < (layerList (M + 1)).length := by
      rw [layerList_succ, List.length_append]; omega
    refine ⟨hpos', ?_⟩
    rw [list_getElem_of_eq (layerList_succ M) hpos', List.getElem_append_left hpos]
    exact h0

private lemma layerList_fst_mono (M : ℕ) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ < (layerList M).length) (h₂ : k₂ < (layerList M).length),
      k₁ ≤ k₂ → ((layerList M)[k₁]'h₁).1 ≤ ((layerList M)[k₂]'h₂).1 := by
  induction M with
  | zero =>
    intro k₁ k₂ h₁ h₂ _
    have hlen : (layerList 0).length = 1 := by simp [layerList, layerRow]
    have hk₁ : k₁ = 0 := by omega
    have hk₂ : k₂ = 0 := by omega
    subst hk₁; subst hk₂; exact le_rfl
  | succ M ih =>
    intro k₁ k₂ h₁ h₂ hle
    have hcoll := layerList_succ M
    rw [list_getElem_of_eq hcoll h₁, list_getElem_of_eq hcoll h₂]
    by_cases h₂lt : k₂ < (layerList M).length
    · have h₁lt : k₁ < (layerList M).length := lt_of_le_of_lt hle h₂lt
      rw [List.getElem_append_left h₁lt, List.getElem_append_left h₂lt]
      exact ih h₁lt h₂lt hle
    · have hmem₂ : (layerList M ++ layerRow (M + 1))[k₂]'(hcoll ▸ h₂) ∈ layerRow (M + 1) := by
        rw [List.getElem_append_right (not_lt.mp h₂lt)]
        exact List.getElem_mem _
      have hf₂ : ((layerList M ++ layerRow (M + 1))[k₂]'(hcoll ▸ h₂)).1 = ((M + 1 : ℕ) : ℤ) :=
        (mem_layerRow_iff.mp hmem₂).1
      rw [hf₂]
      by_cases h₁lt : k₁ < (layerList M).length
      · rw [List.getElem_append_left h₁lt]
        have hmem₁ := List.getElem_mem h₁lt
        have hf₁ := (mem_layerList_iff.mp hmem₁).2.1
        omega
      · have hmem₁ : (layerList M ++ layerRow (M + 1))[k₁]'(hcoll ▸ h₁) ∈
            layerRow (M + 1) := by
          rw [List.getElem_append_right (not_lt.mp h₁lt)]
          exact List.getElem_mem _
        have hf₁ := (mem_layerRow_iff.mp hmem₁).1
        omega

private lemma layerList_index_lt_of_fst_lt {M k₁ k₂ : ℕ}
    (h₁ : k₁ < (layerList M).length) (h₂ : k₂ < (layerList M).length)
    (hlt : ((layerList M)[k₁]'h₁).1 < ((layerList M)[k₂]'h₂).1) : k₁ < k₂ := by
  by_contra hge
  have hle : k₂ ≤ k₁ := not_lt.mp hge
  have hmono := layerList_fst_mono M h₂ h₁ hle
  omega

private lemma layerList_getElem_inj {M k₁ k₂ : ℕ}
    (h₁ : k₁ < (layerList M).length) (h₂ : k₂ < (layerList M).length)
    (heq : (layerList M)[k₁]'h₁ = (layerList M)[k₂]'h₂) : k₁ = k₂ :=
  (List.nodup_iff_injective_getElem.mp (nodup_layerList M))
    (a₁ := ⟨k₁, h₁⟩) (a₂ := ⟨k₂, h₂⟩) heq |> congrArg Fin.val

/-- Coarse cube center in `ℤ^d` (`d ≥ 2`) for an oriented lattice site `(a, b) ∈ ℤ × ℤ`,
moving along coordinates `0` and `1` with step `12 r + 1` and fixed at `0` in coordinates `≥ 2`. -/
def coarseCenter {d : ℕ} (r : ℕ) (v : ℤ × ℤ) : Site d :=
  fun j =>
    if j.1 = 0 then ((12 * r + 1 : ℕ) : ℤ) * ((v.1 + v.2) / 2)
    else if j.1 = 1 then ((12 * r + 1 : ℕ) : ℤ) * ((v.1 - v.2) / 2)
    else 0

private lemma coarseCenter_zero {d : ℕ} (r : ℕ) : coarseCenter (d := d) r (0, 0) = origin d := by
  funext j
  simp only [coarseCenter, origin]
  split_ifs <;> norm_num

private lemma coarseCenter_step_up {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (v : ℤ × ℤ) :
    coarseCenter (d := d) r (v.1 + 1, v.2 + 1) =
      coarseCenter (d := d) r v + coarseStep r ⟨0, by omega⟩ := by
  funext j
  simp only [coarseCenter, Pi.add_apply, coarseStep]
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    simp only [hjeq, ↓reduceIte]
    have hdiv : (v.1 + 1 + (v.2 + 1)) / 2 = (v.1 + v.2) / 2 + 1 := by omega
    rw [hdiv]; push_cast; ring
  · have hjne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
    simp only [hj0, hjne, ↓reduceIte, add_zero]
    split_ifs
    · have hdiv : (v.1 + 1 - (v.2 + 1)) / 2 = (v.1 - v.2) / 2 := by omega
      rw [hdiv]
    · rfl

private lemma coarseCenter_step_down {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (v : ℤ × ℤ) :
    coarseCenter (d := d) r (v.1 + 1, v.2 - 1) =
      coarseCenter (d := d) r v + coarseStep r ⟨1, by omega⟩ := by
  funext j
  simp only [coarseCenter, Pi.add_apply, coarseStep]
  by_cases hj1 : j.1 = 1
  · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
    simp only [hjeq, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    have hdiv : (v.1 + 1 - (v.2 - 1)) / 2 = (v.1 - v.2) / 2 + 1 := by omega
    rw [hdiv]; push_cast; ring
  · have hjne : j ≠ ⟨1, by omega⟩ := fun h => hj1 (congrArg Fin.val h)
    simp only [hj1, hjne, ↓reduceIte, add_zero]
    split_ifs
    · have hdiv : (v.1 + 1 + (v.2 - 1)) / 2 = (v.1 + v.2) / 2 := by omega
      rw [hdiv]
    · rfl

private lemma coarseCube_disjoint_of_even_ne {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    {u v : ℤ × ℤ} (hu : (u.1 + u.2) % 2 = 0) (hv : (v.1 + v.2) % 2 = 0) (hne : u ≠ v) :
    Disjoint (coarseCube r (coarseCenter (d := d) r u)).toFinset
      (coarseCube r (coarseCenter (d := d) r v)).toFinset := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  have hcoord : (u.1 + u.2) / 2 ≠ (v.1 + v.2) / 2 ∨ (u.1 - u.2) / 2 ≠ (v.1 - v.2) / 2 := by
    by_contra hall
    push Not at hall
    apply hne
    ext <;> omega
  rcases hcoord with h0 | h1
  · have hxu0 := (IntBox.mem_cube_toFinset.mp hxu) ⟨0, by omega⟩
    have hxv0 := (IntBox.mem_cube_toFinset.mp hxv) ⟨0, by omega⟩
    simp only [coarseCenter, ↓reduceIte] at hxu0 hxv0
    push_cast at hxu0 hxv0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hdiff : (u.1 + u.2) / 2 + 1 ≤ (v.1 + v.2) / 2 := by omega
      nlinarith
    · have hdiff : (v.1 + v.2) / 2 + 1 ≤ (u.1 + u.2) / 2 := by omega
      nlinarith
  · have hxu1 := (IntBox.mem_cube_toFinset.mp hxu) ⟨1, by omega⟩
    have hxv1 := (IntBox.mem_cube_toFinset.mp hxv) ⟨1, by omega⟩
    simp only [coarseCenter, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hxu1 hxv1
    push_cast at hxu1 hxv1
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hdiff : (u.1 - u.2) / 2 + 1 ≤ (v.1 - v.2) / 2 := by omega
      nlinarith
    · have hdiff : (v.1 - v.2) / 2 + 1 ≤ (u.1 - u.2) / 2 := by omega
      nlinarith

private lemma origin_notMem_twoCubeBox_of_pos_layer {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    {v : ℤ × ℤ} (hv1 : 1 ≤ v.1) (hvlo : -v.1 ≤ v.2) (_hvhi : v.2 ≤ v.1)
    (heven : (v.1 + v.2) % 2 = 0) (dir : Fin d) :
    origin d ∉ (twoCubeBox r (coarseCenter (d := d) r v) dir).toFinset := by
  intro hmem
  have hpos : 1 ≤ (v.1 + v.2) / 2 ∨ 1 ≤ (v.1 - v.2) / 2 := by omega
  rcases hpos with hp | hq
  · have h0 := (IntBox.mem_toFinset.mp hmem) ⟨0, by omega⟩
    simp only [twoCubeBox, coarseCenter, origin, ↓reduceIte] at h0
    push_cast at h0
    nlinarith
  · have h1 := (IntBox.mem_toFinset.mp hmem) ⟨1, by omega⟩
    simp only [twoCubeBox, coarseCenter, origin, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at h1
    push_cast at h1
    nlinarith

/-- Symmetric slab of half-thickness `6 r` around `x_{d-1} = 0` when `d ≥ 3` (all of `ℤ^2` when
`d = 2`). -/
def symSlab (d r : ℕ) : Set (Site d) :=
  {x : Site d | ∀ h : 3 ≤ d, -(6 * (r : ℤ)) ≤ x ⟨d - 1, by omega⟩ ∧
    x ⟨d - 1, by omega⟩ ≤ 6 * (r : ℤ)}

private lemma origin_mem_symSlab (d r : ℕ) : origin d ∈ symSlab d r := by
  intro h; simp only [origin]; omega

private lemma coarseCube_subset_symSlab {d : ℕ} (r : ℕ) (v : ℤ × ℤ) :
    ((coarseCube r (coarseCenter (d := d) r v)).toFinset : Set (Site d)) ⊆ symSlab d r := by
  intro x hx h3
  have hxlast := (IntBox.mem_cube_toFinset.mp (Finset.mem_coe.mp hx)) ⟨d - 1, by omega⟩
  have hne0 : d - 1 ≠ 0 := by omega
  have hne1 : d - 1 ≠ 1 := by omega
  simp only [coarseCenter, hne0, hne1, ↓reduceIte] at hxlast
  push_cast at hxlast
  omega

private lemma innerBox_layerM_notMem_box {d : ℕ} (hd : 2 ≤ d) (r M : ℕ) (hM : 1 ≤ M)
    {v : ℤ × ℤ} (hv1 : v.1 = (M : ℤ)) (_hvlo : -v.1 ≤ v.2) (_hvhi : v.2 ≤ v.1)
    (heven : (v.1 + v.2) % 2 = 0) {x : Site d}
    (hx : x ∈ (innerBox r (coarseCenter (d := d) r v)).toFinset) :
    x ∉ box d (3 * r * M) := by
  intro hbox
  have hbig : (M : ℤ) ≤ 2 * ((v.1 + v.2) / 2) ∨ (M : ℤ) ≤ 2 * ((v.1 - v.2) / 2) := by omega
  rcases hbig with h0 | h1
  · have hx0 := (IntBox.mem_cube_toFinset.mp hx) ⟨0, by omega⟩
    have hb0 : (x ⟨0, by omega⟩).natAbs ≤ 3 * r * M := hbox ⟨0, by omega⟩
    simp only [coarseCenter, ↓reduceIte] at hx0
    push_cast at hx0
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    have hprod : (12 * (r : ℤ) + 1) * (M : ℤ) ≤
        (12 * (r : ℤ) + 1) * (2 * ((v.1 + v.2) / 2)) := by
      nlinarith
    have hbound : (x ⟨0, by omega⟩) ≤ 3 * (r : ℤ) * (M : ℤ) := by
      have : (x ⟨0, by omega⟩) ≤ ((3 * r * M : ℕ) : ℤ) := by omega
      push_cast at this; exact this
    nlinarith
  · have hx1 := (IntBox.mem_cube_toFinset.mp hx) ⟨1, by omega⟩
    have hb1 : (x ⟨1, by omega⟩).natAbs ≤ 3 * r * M := hbox ⟨1, by omega⟩
    simp only [coarseCenter, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hx1
    push_cast at hx1
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    have hprod : (12 * (r : ℤ) + 1) * (M : ℤ) ≤
        (12 * (r : ℤ) + 1) * (2 * ((v.1 - v.2) / 2)) := by
      nlinarith
    have hbound : (x ⟨1, by omega⟩) ≤ 3 * (r : ℤ) * (M : ℤ) := by
      have : (x ⟨1, by omega⟩) ≤ ((3 * r * M : ℕ) : ℤ) := by omega
      push_cast at this; exact this
    nlinarith

/-- Any open walk in `A` from `origin d` to a site outside `box d n` witnesses `exitInSet d A n`. -/
private lemma exitInSet_of_connectedWithin_notMem_box {d n : ℕ} {A : Set (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} {h0 : origin d ∈ A} {v : Site d} {hv : v ∈ A}
    (hvOut : v ∉ box d n)
    (hconn : ConnectedWithin d ω A ⟨origin d, h0⟩ ⟨v, hv⟩) :
    ω ∈ exitInSet d A n := by
  classical
  rcases hconn with ⟨p⟩
  have hex : ∃ k : ℕ, k ≤ p.length ∧ (p.getVert k).1 ∉ box d n :=
    ⟨p.length, le_rfl, by simpa [SimpleGraph.Walk.getVert_length] using hvOut⟩
  let m := Nat.find hex
  have hm_spec : m ≤ p.length ∧ (p.getVert m).1 ∉ box d n := Nat.find_spec hex
  have hm_min : ∀ k < m, (p.getVert k).1 ∈ box d n := by
    intro k hk; by_contra hnot
    exact Nat.find_min hex hk ⟨hk.le.trans hm_spec.1, hnot⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have h0out := hm_spec.2
    rw [hm0', SimpleGraph.Walk.getVert_zero] at h0out
    exact h0out (origin_mem_box d n)
  have hprev_box : (p.getVert (m - 1)).1 ∈ box d n := hm_min (m - 1) (by omega)
  have hadj_m : (hypercubicLattice d).Adj (p.getVert (m - 1)).1 (p.getVert m).1 := by
    have h1 := p.adj_getVert_succ (show m - 1 < p.length by omega)
    rw [show m - 1 + 1 = m by omega] at h1
    exact h1.1
  have hm_box1 : (p.getVert m).1 ∈ box d (n + 1) := by
    rw [mem_box_iff_linfNorm_le] at hprev_box ⊢
    exact (linfNorm_le_add_one_of_adj hadj_m).trans (by omega)
  have hprefix_in : ∀ k ≤ m, (p.getVert k).1 ∈ box d (n + 1) := by
    intro k hk
    rcases hk.lt_or_eq with hlt | rfl
    · have hkn := hm_min k hlt
      rw [mem_box_iff_linfNorm_le] at hkn ⊢; omega
    · exact hm_box1
  have hwalk : ∀ k (hk : k ≤ m),
      ConnectedWithin d ω (A ∩ box d (n + 1))
        ⟨origin d, ⟨h0, origin_mem_box d (n + 1)⟩⟩
        ⟨(p.getVert k).1, ⟨(p.getVert k).2, hprefix_in k hk⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0eq : (p.getVert 0).1 = origin d := by simp [SimpleGraph.Walk.getVert_zero]
      have hsub : (⟨(p.getVert 0).1, ⟨(p.getVert 0).2, hprefix_in 0 (Nat.zero_le m)⟩⟩ :
          ↥(A ∩ box d (n + 1))) = ⟨origin d, ⟨h0, origin_mem_box d (n + 1)⟩⟩ := Subtype.ext h0eq
      rw [hsub]; exact connectedWithin_refl ω (A ∩ box d (n + 1)) _
    | succ k ih =>
      intro hk
      have hadj : (openSubgraphInduce d ω A).Adj (p.getVert k) (p.getVert (k + 1)) :=
        p.adj_getVert_succ (by omega)
      have hadj' : (openSubgraphInduce d ω (A ∩ box d (n + 1))).Adj
          ⟨(p.getVert k).1, ⟨(p.getVert k).2, hprefix_in k (by omega)⟩⟩
          ⟨(p.getVert (k + 1)).1, ⟨(p.getVert (k + 1)).2, hprefix_in (k + 1) hk⟩⟩ := hadj
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hadj')
  exact ⟨h0, (p.getVert m).1, (p.getVert m).2, hm_box1, hm_spec.2, hwalk m le_rfl⟩

/-- Masking a configuration to an edge subset `S ⊆ ↥F`. -/
private def maskConfig {E : Type*} [DecidableEq E] (S : Finset E) (ω : E → Bool) : E → Bool :=
  fun e => if e ∈ S then ω e else false

private lemma knConnSet_mask_mono {V E : Type*} [DecidableEq E]
    (ends : E → V × V) {S₁ S₂ : Finset E} (hsub : S₁ ⊆ S₂)
    (ω : E → Bool) (o : V) (T : Finset V)
    (h : knConnSet ends (maskConfig S₁ ω) o T) :
    knConnSet ends (maskConfig S₂ ω) o T :=
  knConnSet_mono (fun e he => by
    dsimp only [maskConfig] at he ⊢
    split_ifs at he with h1
    rw [ite_eq_left (hsub h1)]
    exact he) h

private lemma knConnSet_mask_le_full {V E : Type*} [DecidableEq E]
    (ends : E → V × V) (S : Finset E) (ω : E → Bool) (o : V) (T : Finset V)
    (h : knConnSet ends (maskConfig S ω) o T) :
    knConnSet ends ω o T :=
  knConnSet_mono (fun e he => by
    dsimp only [maskConfig] at he
    split_ifs at he
    exact he) h

/-- Canonical embedding of the edge image `S.image Subtype.val` back into `↥F`. -/
private def subEdgeEmbed {E : Type*} [DecidableEq E] {F : Finset E} (S : Finset ↥F) :
    ↥(S.image Subtype.val) ↪ ↥F where
  toFun e := ⟨e.1, by rcases Finset.mem_image.mp e.2 with ⟨e', _, heq⟩; exact heq ▸ e'.2⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : ↥F → E) h)

/-- Translating connectivity on a masked edge subset `S ⊆ ↥F` into connectivity on the subgraph
`(V, S.image Subtype.val)`. -/
private lemma knConnSet_mask_iff_sub {d : ℕ}
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (S : Finset ↥F) (ω : ↥F → Bool) (o : ↥V) (T : Finset ↥V) :
    let F_sub : Finset (Sym2 (Site d)) := S.image Subtype.val
    let hF_sub : F_sub ⊆ latEdges V :=
      (Finset.image_subset_iff.mpr fun e _ => e.2).trans hF
    knConnSet (latEnds V F hF) (maskConfig S ω) o T ↔
      knConnSet (latEnds V F_sub hF_sub) (fun e => ω (subEdgeEmbed S e)) o T := by
  intro F_sub hF_sub
  let ι := subEdgeEmbed S
  have hadj_iff : ∀ u v : ↥V,
      knAdj (latEnds V F hF) (maskConfig S ω) u v ↔
        knAdj (latEnds V F_sub hF_sub) (fun e => ω (ι e)) u v := by
    intro u v
    rw [knAdj_latEnds_iff, knAdj_latEnds_iff]
    constructor
    · rintro ⟨hadj, hmem, hopen⟩
      dsimp only [maskConfig] at hopen
      split_ifs at hopen with heS
      refine ⟨hadj, Finset.mem_image.mpr ⟨⟨s(u.1, v.1), hmem⟩, heS, rfl⟩, hopen⟩
    · rintro ⟨hadj, hmem_sub, hopen⟩
      rcases Finset.mem_image.mp hmem_sub with ⟨e', heS, heq⟩
      have hmem : s(u.1, v.1) ∈ F := heq ▸ e'.2
      have heS' : (⟨s(u.1, v.1), hmem⟩ : ↥F) ∈ S := by
        convert heS using 1; exact Subtype.ext heq.symm
      refine ⟨hadj, hmem, ?_⟩
      dsimp only [maskConfig]
      rw [ite_eq_left heS']
      exact hopen
  have hconn_iff : ∀ u v : ↥V,
      knConn (latEnds V F hF) (maskConfig S ω) u v ↔
        knConn (latEnds V F_sub hF_sub) (fun e => ω (ι e)) u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact knConn_refl _ _ _
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj_iff _ _).mp hstep)
    · intro h
      induction h with
      | refl => exact knConn_refl _ _ _
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hadj_iff _ _).mpr hstep)
  exact exists_congr fun t => and_congr Iff.rfl (hconn_iff o t)

/-! ### Finite-triangle exploration definitions and modular lemmas -/

private noncomputable abbrev knFConst : ℝ := ((1 : ℝ) / 8) ^ 4
private noncomputable abbrev knDeltaConst : ℝ := knFConst / 2

private def triQ {d : ℕ} (P : KNScaleParams d) (v : ℤ × ℤ) : Finset (Site d) :=
  (coarseCube P.r (coarseCenter P.r v)).toFinset

private def triV {d : ℕ} (P : KNScaleParams d) (M : ℕ) : Finset (Site d) :=
  (layerList M).toFinset.biUnion (triQ P)

private noncomputable def triF {d : ℕ} (P : KNScaleParams d) (M : ℕ) :
    Finset (Sym2 (Site d)) :=
  latEdges (triV P M)

private noncomputable def triEnds {d : ℕ} (P : KNScaleParams d) (M : ℕ) :
    ↥(triF P M) → ↥(triV P M) × ↥(triV P M) :=
  latEnds (triV P M) (triF P M) Finset.Subset.rfl

private lemma tri_zero_mem_toFinset (M : ℕ) : (0, 0) ∈ (layerList M).toFinset := by
  obtain ⟨hpos, h0⟩ := layerList_head M
  rw [List.mem_toFinset, ← h0]; exact List.getElem_mem hpos

private lemma tri_Q_sub_V {d : ℕ} (P : KNScaleParams d) (M : ℕ) {v : ℤ × ℤ}
    (hv : v ∈ (layerList M).toFinset) : triQ P v ⊆ triV P M :=
  Finset.subset_biUnion_of_mem (triQ P) hv

private lemma tri_origin_mem_Q0 {d : ℕ} (P : KNScaleParams d) : origin d ∈ triQ P (0, 0) := by
  dsimp only [triQ, coarseCube]; rw [coarseCenter_zero, IntBox.mem_cube_toFinset]
  intro k; simp only [origin]; omega

private lemma tri_origin_mem_V {d : ℕ} (P : KNScaleParams d) (M : ℕ) : origin d ∈ triV P M :=
  tri_Q_sub_V P M (tri_zero_mem_toFinset M) (tri_origin_mem_Q0 P)

private def triOrigin {d : ℕ} (P : KNScaleParams d) (M : ℕ) : ↥(triV P M) :=
  ⟨origin d, tri_origin_mem_V P M⟩

private lemma tri_Q_disj {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d) (M : ℕ)
    {u v : ℤ × ℤ} (hu : u ∈ (layerList M).toFinset) (hv : v ∈ (layerList M).toFinset)
    (hne : u ≠ v) : Disjoint (triQ P u) (triQ P v) :=
  coarseCube_disjoint_of_even_ne hd P.r
    (mem_layerList_iff.mp (List.mem_toFinset.mp hu)).2.2.2.2
    (mem_layerList_iff.mp (List.mem_toFinset.mp hv)).2.2.2.2 hne

private def triISub {d : ℕ} (P : KNScaleParams d) (M : ℕ) (v : ℤ × ℤ) : Finset ↥(triV P M) :=
  Finset.univ.filter fun x : ↥(triV P M) =>
    x.1 ∈ (innerBox P.r (coarseCenter P.r v)).toFinset

private def triPref (M k : ℕ) : Finset (ℤ × ℤ) :=
  ((layerList M).take k).toFinset

private def triVPref {d : ℕ} (P : KNScaleParams d) (M k : ℕ) : Finset (Site d) :=
  (triPref M k).biUnion (triQ P)

private noncomputable def triERev {d : ℕ} (P : KNScaleParams d) (M k : ℕ) :
    Finset ↥(triF P M) :=
  Finset.univ.filter fun e : ↥(triF P M) => e.1 ∈ latEdges (triVPref P M k)

private noncomputable def triESeed {d : ℕ} (P : KNScaleParams d) (M : ℕ) :
    Finset ↥(triF P M) :=
  Finset.univ.filter fun e : ↥(triF P M) => e.1 ∈ latEdges (boxFinset d P.m)

private noncomputable def triPQ {d : ℕ} (P : KNScaleParams d) (M : ℕ) : ↥(triF P M) → ℝ :=
  fun _ => (P.q : ℝ)

private noncomputable def triPRoot {d : ℕ} (P : KNScaleParams d) (M : ℕ) : ↥(triF P M) → ℝ :=
  knFix (triESeed P M) (fun _ => true) (triPQ P M)

private noncomputable def triEPair {d : ℕ} (P : KNScaleParams d) (M : ℕ) (u w : ℤ × ℤ) :
    Finset ↥(triF P M) :=
  Finset.univ.filter fun e : ↥(triF P M) => e.1 ∈ latEdges (triQ P u ∪ triQ P w)

private noncomputable def triFStep {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (w : ℤ × ℤ) : Finset ↥(triF P M) :=
  triERev P M (k + 1) ∪ triEPair P M ((layerList M)[k]'hk) w

private lemma tri_pq_bounds {d : ℕ} (P : KNScaleParams d) (M : ℕ) (e : ↥(triF P M)) :
    0 ≤ triPQ P M e ∧ triPQ P M e ≤ 1 :=
  ⟨P.q.coe_nonneg, by exact_mod_cast P.hq⟩

private lemma tri_pRoot_bounds {d : ℕ} (P : KNScaleParams d) (M : ℕ) (e : ↥(triF P M)) :
    0 ≤ triPRoot P M e ∧ triPRoot P M e ≤ 1 :=
  knFix_bounds (tri_pq_bounds P M) (triESeed P M) _ e

private lemma tri_Bm_sub_Q0 {d : ℕ} (P : KNScaleParams d) : boxFinset d P.m ⊆ triQ P (0, 0) := by
  intro x hx
  dsimp only [triQ, coarseCube]; rw [coarseCenter_zero, IntBox.mem_cube_toFinset]
  intro k
  have hxk : (x k).natAbs ≤ P.m := (mem_boxFinset.mp hx) k
  have hmr := P.hmr
  simp only [origin]; omega

private lemma tri_pref_sub_T (M k : ℕ) : triPref M k ⊆ (layerList M).toFinset := by
  intro v hv
  exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))

private lemma tri_pref_mono {M k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) : triPref M k₁ ⊆ triPref M k₂ := by
  intro v hv
  rw [triPref, List.mem_toFinset] at hv ⊢
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [List.length_take] at hi
  have hi1 : i < k₁ := (lt_min_iff.mp hi).1
  have hiL : i < (layerList M).length := (lt_min_iff.mp hi).2
  rw [List.getElem_take]
  have hi2 : i < ((layerList M).take k₂).length := by
    rw [List.length_take]; exact lt_min (by omega) hiL
  simpa [List.getElem_take] using List.getElem_mem hi2

private lemma tri_ERev_mono {d : ℕ} (P : KNScaleParams d) {M k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    triERev P M k₁ ⊆ triERev P M k₂ := by
  intro e he
  rw [triERev, Finset.mem_filter] at he ⊢
  exact ⟨Finset.mem_univ _,
    latEdges_mono (Finset.biUnion_subset_biUnion_of_subset_left (triQ P) (tri_pref_mono hle)) he.2⟩

private lemma tri_getElem_mem_pref {M k j : ℕ} (hj : j < (layerList M).length) (hjk : j < k) :
    (layerList M)[j]'hj ∈ triPref M k := by
  rw [triPref, List.mem_toFinset]
  have hlt : j < ((layerList M).take k).length := by rw [List.length_take]; exact lt_min hjk hj
  simpa [List.getElem_take] using List.getElem_mem hlt

private lemma tri_getElem_notMem_pref {M k j : ℕ} (hj : j < (layerList M).length) (hkj : k ≤ j) :
    (layerList M)[j]'hj ∉ triPref M k := by
  intro hmem
  rw [triPref, List.mem_toFinset] at hmem
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  rw [List.length_take] at hi
  have hik : i < k := (lt_min_iff.mp hi).1
  have hiL : i < (layerList M).length := (lt_min_iff.mp hi).2
  rw [List.getElem_take] at heq
  have hij := layerList_getElem_inj hiL hj heq
  omega

private lemma tri_pair_disj_rev {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d) (M : ℕ)
    {k k' : ℕ} (hk : k < (layerList M).length) (hk' : k' < (layerList M).length) (hlt : k < k') :
    Disjoint (triEPair P M ((layerList M)[k]'hk) ((layerList M)[k']'hk')) (triERev P M k) := by
  rw [Finset.disjoint_left]
  intro e heP heR
  have he1 := (Finset.mem_filter.mp heP).2
  have he2 := (Finset.mem_filter.mp heR).2
  rcases mem_latEdges_iff.mp he1 with ⟨x₁, hx₁, _, _, _, heq1⟩
  rcases mem_latEdges_iff.mp he2 with ⟨x₂, hx₂, y₂, hy₂, _, heq2⟩
  rw [heq2, Sym2.eq_iff] at heq1
  have hx₁_in_pref : x₁ ∈ triVPref P M k := by
    rcases heq1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
  rcases Finset.mem_biUnion.mp hx₁_in_pref with ⟨u, huPref, hxu⟩
  have huT := tri_pref_sub_T M k huPref
  have hne_k : u ≠ (layerList M)[k]'hk := fun h => tri_getElem_notMem_pref hk le_rfl (h ▸ huPref)
  have hne_k' : u ≠ (layerList M)[k']'hk' :=
    fun h => tri_getElem_notMem_pref hk' hlt.le (h ▸ huPref)
  rcases Finset.mem_union.mp hx₁ with hxk | hxk'
  · exact Finset.disjoint_left.mp
      (tri_Q_disj hd P M huT (List.mem_toFinset.mpr (List.getElem_mem hk)) hne_k) hxu hxk
  · exact Finset.disjoint_left.mp
      (tri_Q_disj hd P M huT (List.mem_toFinset.mpr (List.getElem_mem hk')) hne_k') hxu hxk'

private lemma tri_fstep_inter_rev {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d) (M : ℕ)
    {k k' : ℕ} (hk : k < (layerList M).length) (hk' : k' < (layerList M).length) (hlt : k < k') :
    triFStep P M k hk ((layerList M)[k']'hk') ∩ triERev P M k' = triERev P M (k + 1) := by
  ext e
  simp only [Finset.mem_inter, triFStep, Finset.mem_union]
  constructor
  · rintro ⟨he1 | he2, heR⟩
    · exact he1
    · have hP := (Finset.mem_filter.mp he2).2
      have hR := (Finset.mem_filter.mp heR).2
      rcases mem_latEdges_iff.mp hP with ⟨x, hx, y, hy, hadj, heq1⟩
      rcases mem_latEdges_iff.mp hR with ⟨a, ha, b, hb, _, heq2⟩
      rw [heq2, Sym2.eq_iff] at heq1
      have hxV : x ∈ triVPref P M k' := by rcases heq1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
      have hyV : y ∈ triVPref P M k' := by rcases heq1 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
      have hnot_k' : ∀ z ∈ triVPref P M k', z ∉ triQ P ((layerList M)[k']'hk') := by
        intro z hzV hzk'
        rcases Finset.mem_biUnion.mp hzV with ⟨u, huPref, hzu⟩
        have hne : u ≠ (layerList M)[k']'hk' :=
          fun h => tri_getElem_notMem_pref hk' le_rfl (h ▸ huPref)
        exact Finset.disjoint_left.mp
          (tri_Q_disj hd P M (tri_pref_sub_T M k' huPref)
            (List.mem_toFinset.mpr (List.getElem_mem hk')) hne) hzu hzk'
      have hxQ : x ∈ triQ P ((layerList M)[k]'hk) :=
        (Finset.mem_union.mp hx).resolve_right (hnot_k' x hxV)
      have hyQ : y ∈ triQ P ((layerList M)[k]'hk) :=
        (Finset.mem_union.mp hy).resolve_right (hnot_k' y hyV)
      have hsub : triQ P ((layerList M)[k]'hk) ⊆ triVPref P M (k + 1) :=
        Finset.subset_biUnion_of_mem (triQ P) (tri_getElem_mem_pref hk (by omega))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [heq2]
      rcases heq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact latEdges_mem_of_adj (hsub hxQ) (hsub hyQ) hadj
      · rw [Sym2.eq_swap]; exact latEdges_mem_of_adj (hsub hxQ) (hsub hyQ) hadj
  · intro he
    exact ⟨Or.inl he, tri_ERev_mono P (by omega : k + 1 ≤ k') he⟩

private lemma tri_fstep_sub_rev {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    {k k' : ℕ} (hk : k < (layerList M).length) (hk' : k' < (layerList M).length) (hlt : k < k') :
    triFStep P M k hk ((layerList M)[k']'hk') ⊆ triERev P M (k' + 1) := by
  intro e he
  rcases Finset.mem_union.mp he with he1 | he2
  · exact tri_ERev_mono P (by omega : k + 1 ≤ k' + 1) he1
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsub : triQ P ((layerList M)[k]'hk) ∪ triQ P ((layerList M)[k']'hk') ⊆
        triVPref P M (k' + 1) :=
      Finset.union_subset
        (Finset.subset_biUnion_of_mem (triQ P) (tri_getElem_mem_pref hk (by omega)))
        (Finset.subset_biUnion_of_mem (triQ P) (tri_getElem_mem_pref hk' (by omega)))
    exact latEdges_mono hsub (Finset.mem_filter.mp he2).2

private lemma tri_relay_step {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d) (M : ℕ)
    {k k' : ℕ} (hk : k < (layerList M).length) (hk' : k' < (layerList M).length)
    (hk1 : 1 ≤ k) (hlt : k < k')
    (hchild : (layerList M)[k']'hk' = (((layerList M)[k]'hk).1 + 1, ((layerList M)[k]'hk).2 + 1) ∨
      (layerList M)[k']'hk' = (((layerList M)[k]'hk).1 + 1, ((layerList M)[k]'hk).2 - 1))
    (η : ↥(triERev P M k) → Bool) :
    knProb (knFix (triERev P M k) η (triPRoot P M))
      (fun ω =>
        knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
        ¬ knConnSet (triEnds P M) (maskConfig (triFStep P M k hk ((layerList M)[k']'hk')) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) ≤
      ((d : ℝ) + 6) * P.β := by
  classical
  obtain ⟨hNpos, hL0⟩ := layerList_head M
  let p_k := knFix (triERev P M k) η (triPRoot P M)
  have hp_k_b : ∀ e, 0 ≤ p_k e ∧ p_k e ≤ 1 :=
    knFix_bounds (tri_pRoot_bounds P M) (triERev P M k) η
  let S := triFStep P M k hk ((layerList M)[k']'hk')
  have hsub_rev : triERev P M (k + 1) ⊆ S := Finset.subset_union_left
  have hmono_ev :
      knProb p_k (fun ω =>
        knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
        ¬ knConnSet (triEnds P M) (maskConfig S ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) ≤
      knProb p_k (fun ω =>
        knConnSet (triEnds P M) (maskConfig S ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
        ¬ knConnSet (triEnds P M) (maskConfig S ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) :=
    knProb_mono hp_k_b fun ω ⟨h1, h2⟩ => ⟨knConnSet_mask_mono (triEnds P M) hsub_rev ω _ _ h1, h2⟩
  refine hmono_ev.trans ?_
  let F_sub : Finset (Sym2 (Site d)) := S.image Subtype.val
  have hF_sub : F_sub ⊆ latEdges (triV P M) :=
    (Finset.image_subset_iff.mpr fun e _ => e.2).trans Finset.Subset.rfl
  let ι : ↥F_sub ↪ ↥(triF P M) := subEdgeEmbed S
  have hcomp := knProb_comp_embedding ι (fun e => p_k (ι e)) p_k (fun _ => rfl)
    (fun ω₀ => knConnSet (latEnds (triV P M) F_sub hF_sub) ω₀
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
      ¬ knConnSet (latEnds (triV P M) F_sub hF_sub) ω₀
        (triOrigin P M) (triISub P M ((layerList M)[k']'hk')))
  have hEq_ev :
      knProb p_k (fun ω =>
        knConnSet (triEnds P M) (maskConfig S ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
        ¬ knConnSet (triEnds P M) (maskConfig S ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) =
      knProb (fun e => p_k (ι e))
        (fun ω₀ => knConnSet (latEnds (triV P M) F_sub hF_sub) ω₀
            (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
          ¬ knConnSet (latEnds (triV P M) F_sub hF_sub) ω₀
            (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) := by
    rw [← hcomp]
    exact congrArg (knProb p_k) (funext fun ω => propext
      (and_congr (knConnSet_mask_iff_sub (triV P M) (triF P M) Finset.Subset.rfl S ω _ _)
        (not_congr (knConnSet_mask_iff_sub (triV P M) (triF P M) Finset.Subset.rfl S ω _ _))))
  rw [hEq_ev]
  let dir : Fin d :=
    if (layerList M)[k']'hk' = (((layerList M)[k]'hk).1 + 1, ((layerList M)[k]'hk).2 + 1)
    then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hc'_eq : coarseCenter (d := d) P.r ((layerList M)[k']'hk') =
      coarseCenter (d := d) P.r ((layerList M)[k]'hk) + coarseStep P.r dir := by
    dsimp only [dir]
    rcases hchild with hup | hdn
    · rw [ite_eq_left hup, hup]; exact coarseCenter_step_up hd P.r _
    · have hne : (layerList M)[k']'hk' ≠
          (((layerList M)[k]'hk).1 + 1, ((layerList M)[k]'hk).2 + 1) := by
        intro h; rw [hdn] at h; have := congrArg Prod.snd h; omega
      rw [ite_eq_right hne, hdn]; exact coarseCenter_step_down hd P.r _
  have htwo_eq : (twoCubeBox P.r (coarseCenter (d := d) P.r ((layerList M)[k]'hk)) dir).toFinset =
      triQ P ((layerList M)[k]'hk) ∪ triQ P ((layerList M)[k']'hk') := by
    rw [twoCubeBox_eq_union, ← hc'_eq]; rfl
  have hHV : (twoCubeBox P.r (coarseCenter (d := d) P.r ((layerList M)[k]'hk)) dir).toFinset ⊆
      triV P M := by
    rw [htwo_eq]
    exact Finset.union_subset
      (tri_Q_sub_V P M (List.mem_toFinset.mpr (List.getElem_mem hk)))
      (tri_Q_sub_V P M (List.mem_toFinset.mpr (List.getElem_mem hk')))
  have hHF :
      latEdges (twoCubeBox P.r (coarseCenter (d := d) P.r ((layerList M)[k]'hk)) dir).toFinset ⊆
      F_sub := by
    intro e he
    rw [htwo_eq] at he
    have heFM : e ∈ triF P M := latEdges_mono (htwo_eq ▸ hHV) he
    refine Finset.mem_image.mpr ⟨⟨e, heFM⟩, ?_, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  have hpH : ∀ e : ↥F_sub,
      e.1 ∈ latEdges
        (twoCubeBox P.r (coarseCenter (d := d) P.r ((layerList M)[k]'hk)) dir).toFinset →
      p_k (ι e) = (P.q : ℝ) := by
    intro e he
    rw [htwo_eq] at he
    have heP : ι e ∈ triEPair P M ((layerList M)[k]'hk) ((layerList M)[k']'hk') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hnotRev : ι e ∉ triERev P M k :=
      Finset.disjoint_left.mp (tri_pair_disj_rev hd P M hk hk' hlt) heP
    have hnotSeed : ι e ∉ triESeed P M := by
      intro hseed
      have heS := (Finset.mem_filter.mp hseed).2
      have hsub0 : boxFinset d P.m ⊆ triVPref P M k :=
        (tri_Bm_sub_Q0 P).trans
          (Finset.subset_biUnion_of_mem (triQ P) (hL0 ▸ tri_getElem_mem_pref hNpos hk1))
      exact hnotRev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, latEdges_mono hsub0 heS⟩)
    dsimp only [p_k, triPRoot, knFix, triPQ]
    rw [dite_eq_right hnotRev, dite_eq_right hnotSeed]
  have hLk_spec := mem_layerList_iff.mp (List.getElem_mem hk)
  have hLk_pos : 1 ≤ ((layerList M)[k]'hk).1 := by
    by_contra h0
    have hfst0 : ((layerList M)[k]'hk).1 = 0 := by omega
    have hsnd0 : ((layerList M)[k]'hk).2 = 0 := by omega
    have heq0 : (layerList M)[k]'hk = (0, 0) := Prod.ext hfst0 hsnd0
    have hk0 : k = 0 := layerList_getElem_inj hk hNpos (heq0.trans hL0.symm)
    omega
  have ho_out : (triOrigin P M).1 ∉
      (twoCubeBox P.r (coarseCenter (d := d) P.r ((layerList M)[k]'hk)) dir).toFinset :=
    origin_notMem_twoCubeBox_of_pos_layer hd P.r hLk_pos hLk_spec.2.2.1 hLk_spec.2.2.2.1
      hLk_spec.2.2.2.2 dir
  have hrel := kn_relay_lemma P (triV P M) F_sub hF_sub (fun e => p_k (ι e))
    (fun e => hp_k_b (ι e)) (coarseCenter P.r ((layerList M)[k]'hk)) dir hHV hHF hpH
    (triOrigin P M) ho_out
  have hIeq : (Finset.univ.filter fun v : ↥(triV P M) =>
      v.1 ∈ (innerBox P.r (coarseCenter P.r ((layerList M)[k]'hk) +
        coarseStep P.r dir)).toFinset) =
      triISub P M ((layerList M)[k']'hk') := by
    dsimp only [triISub]; rw [hc'_eq]
  dsimp only at hrel
  rw [hIeq] at hrel
  exact hrel

private lemma tri_relay_root {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d) (M : ℕ)
    {k' : ℕ} (hk' : k' < (layerList M).length)
    (hchild : (layerList M)[k']'hk' = (1, 1) ∨ (layerList M)[k']'hk' = (1, -1)) :
    let hNpos := (layerList_head M).1
    knProb (triPRoot P M) (fun ω =>
        ¬ knConnSet (triEnds P M) (maskConfig (triFStep P M 0 hNpos ((layerList M)[k']'hk')) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) ≤
      ((d : ℝ) + 7) * P.β := by
  classical
  obtain ⟨hNpos, hL0⟩ := layerList_head M
  intro _
  let S := triFStep P M 0 hNpos ((layerList M)[k']'hk')
  let F_sub : Finset (Sym2 (Site d)) := S.image Subtype.val
  have hF_sub : F_sub ⊆ latEdges (triV P M) :=
    (Finset.image_subset_iff.mpr fun e _ => e.2).trans Finset.Subset.rfl
  let ι : ↥F_sub ↪ ↥(triF P M) := subEdgeEmbed S
  have hcomp := knProb_comp_embedding ι (fun e => triPRoot P M (ι e)) (triPRoot P M) (fun _ => rfl)
    (fun ω₀ => ¬ knConnSet (latEnds (triV P M) F_sub hF_sub) ω₀
      (triOrigin P M) (triISub P M ((layerList M)[k']'hk')))
  have hEq_ev :
      knProb (triPRoot P M) (fun ω =>
        ¬ knConnSet (triEnds P M) (maskConfig S ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) =
      knProb (fun e => triPRoot P M (ι e))
        (fun ω₀ => ¬ knConnSet (latEnds (triV P M) F_sub hF_sub) ω₀
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) := by
    rw [← hcomp]
    exact congrArg (knProb (triPRoot P M)) (funext fun ω => propext
      (not_congr (knConnSet_mask_iff_sub (triV P M) (triF P M) Finset.Subset.rfl S ω _ _)))
  rw [hEq_ev]
  let dir : Fin d := if (layerList M)[k']'hk' = (1, 1) then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hc'_eq : coarseCenter (d := d) P.r ((layerList M)[k']'hk') =
      origin d + coarseStep P.r dir := by
    dsimp only [dir]
    rcases hchild with hup | hdn
    · rw [ite_eq_left hup, hup, ← coarseCenter_zero (d := d) P.r]
      exact coarseCenter_step_up hd P.r (0, 0)
    · have hne : (layerList M)[k']'hk' ≠ (1, 1) := by
        intro h; rw [hdn] at h; have := congrArg Prod.snd h; omega
      rw [ite_eq_right hne, hdn, ← coarseCenter_zero (d := d) P.r]
      exact coarseCenter_step_down hd P.r (0, 0)
  have htwo_eq : (twoCubeBox P.r (origin d) dir).toFinset =
      triQ P ((layerList M)[0]'hNpos) ∪ triQ P ((layerList M)[k']'hk') := by
    rw [twoCubeBox_eq_union, hL0]
    dsimp only [triQ]
    rw [coarseCenter_zero, hc'_eq]
  have hHV : (twoCubeBox P.r (origin d) dir).toFinset ⊆ triV P M := by
    rw [htwo_eq]
    exact Finset.union_subset
      (tri_Q_sub_V P M (List.mem_toFinset.mpr (List.getElem_mem hNpos)))
      (tri_Q_sub_V P M (List.mem_toFinset.mpr (List.getElem_mem hk')))
  have hHF : latEdges (twoCubeBox P.r (origin d) dir).toFinset ⊆ F_sub := by
    intro e he
    rw [htwo_eq] at he
    have heFM : e ∈ triF P M := latEdges_mono (htwo_eq ▸ hHV) he
    refine Finset.mem_image.mpr ⟨⟨e, heFM⟩, ?_, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  have hpH : ∀ e : ↥F_sub, e.1 ∈ latEdges (twoCubeBox P.r (origin d) dir).toFinset →
      (e.1 ∈ latEdges (boxFinset d P.m) → triPRoot P M (ι e) = 1) ∧
      (e.1 ∉ latEdges (boxFinset d P.m) → triPRoot P M (ι e) = (P.q : ℝ)) := by
    intro e _
    constructor
    · intro hem
      have hmem : ι e ∈ triESeed P M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hem⟩
      dsimp only [triPRoot, knFix]
      rw [dite_eq_left hmem]; simp only [↓reduceIte]
    · intro hnm
      have hnot : ι e ∉ triESeed P M := fun h => hnm (Finset.mem_filter.mp h).2
      dsimp only [triPRoot, knFix, triPQ]
      rw [dite_eq_right hnot]
  have hrel := kn_root_relay_lemma P (triV P M) F_sub hF_sub (fun e => triPRoot P M (ι e))
    (fun e => tri_pRoot_bounds P M (ι e)) dir hHV hHF hpH
  have hIeq : (Finset.univ.filter fun v : ↥(triV P M) =>
      v.1 ∈ (innerBox P.r (origin d + coarseStep P.r dir)).toFinset) =
      triISub P M ((layerList M)[k']'hk') := by
    dsimp only [triISub]; rw [hc'_eq]
  dsimp only at hrel
  rw [hIeq] at hrel
  exact hrel

private def triChildSite (v : ℤ × ℤ) (b : Bool) : ℤ × ℤ :=
  if b then (v.1 + 1, v.2 + 1) else (v.1 + 1, v.2 - 1)

private def triPromise {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (b : Bool)
    (η : ↥(triERev P M (k + 1)) → Bool) : Prop :=
  ((layerList M)[k]'hk).1 < (M : ℤ) →
    1 - knDeltaConst ≤ knProb (knFix (triERev P M (k + 1)) η (triPRoot P M))
      (fun ω => knConnSet (triEnds P M)
        (maskConfig (triFStep P M k hk (triChildSite ((layerList M)[k]'hk) b)) ω)
        (triOrigin P M) (triISub P M (triChildSite ((layerList M)[k]'hk) b)))

private def triGoodSub {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (η : ↥(triERev P M (k + 1)) → Bool) : Prop :=
  (k = 0 ∨ knConnSet (triEnds P M)
    (fun e => if h : e ∈ triERev P M (k + 1) then η ⟨e, h⟩ else false)
    (triOrigin P M) (triISub P M ((layerList M)[k]'hk))) ∧
  triPromise P M k hk true η ∧ triPromise P M k hk false η

private def triGoodAt {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (ω : ↥(triF P M) → Bool) : Prop :=
  triGoodSub P M k hk (fun e => ω e.1)

private def triHasGoodParentSub {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (η : ↥(triERev P M k) → Bool) : Prop :=
  ∃ (j : ℕ) (hj : j < k),
    triGoodSub P M j (hj.trans hk)
      (fun e => η ⟨e.1, tri_ERev_mono P (by omega : j + 1 ≤ k) e.2⟩) ∧
    ((layerList M)[k]'hk =
        (((layerList M)[j]'(hj.trans hk)).1 + 1, ((layerList M)[j]'(hj.trans hk)).2 + 1) ∨
     (layerList M)[k]'hk =
        (((layerList M)[j]'(hj.trans hk)).1 + 1, ((layerList M)[j]'(hj.trans hk)).2 - 1))

private def triHasGoodParent {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (ω : ↥(triF P M) → Bool) : Prop :=
  triHasGoodParentSub P M k hk (fun e => ω e.1)

private def triBadAt {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (k : ℕ) (hk : k < (layerList M).length) (ω : ↥(triF P M) → Bool) : Prop :=
  triHasGoodParent P M k hk ω ∧ ¬ triGoodAt P M k hk ω

private lemma tri_child_idx {M k : ℕ} (hk : k < (layerList M).length) (b : Bool)
    (hltM : ((layerList M)[k]'hk).1 < (M : ℤ)) :
    ∃ (k' : ℕ) (hk' : k' < (layerList M).length),
      k < k' ∧ (layerList M)[k']'hk' = triChildSite ((layerList M)[k]'hk) b := by
  have hspec := mem_layerList_iff.mp (List.getElem_mem hk)
  have hmem : triChildSite ((layerList M)[k]'hk) b ∈ layerList M := by
    rw [mem_layerList_iff]
    cases b <;> simp only [triChildSite, ↓reduceIte, Bool.false_eq_true] <;> omega
  obtain ⟨k', hk', heq⟩ := List.getElem_of_mem hmem
  have hfst : ((layerList M)[k]'hk).1 < ((layerList M)[k']'hk').1 := by
    rw [heq]; cases b <;> simp only [triChildSite, ↓reduceIte, Bool.false_eq_true] <;> omega
  exact ⟨k', hk', layerList_index_lt_of_fst_lt hk hk' hfst, heq⟩

private lemma tri_good0_prob {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (hβ_root : 2 * (((d : ℝ) + 7) * P.β) / knDeltaConst ≤ 1 / 2)
    (M : ℕ) (hM : 1 ≤ M) :
    (1 : ℝ) / 2 ≤ knProb (triPRoot P M) (triGoodAt P M 0 (layerList_head M).1) := by
  classical
  obtain ⟨hNpos, hL0⟩ := layerList_head M
  have hδ_pos : 0 < knDeltaConst := by norm_num
  have hfail_dir : ∀ b : Bool,
      knProb (triPRoot P M) (fun ω => ¬ triPromise P M 0 hNpos b (fun e => ω e.1)) ≤
        (((d : ℝ) + 7) * P.β) / knDeltaConst := by
    intro b
    have hlt0 : ((layerList M)[0]'hNpos).1 < (M : ℤ) := by rw [hL0]; dsimp only; omega
    obtain ⟨k', hk', _, hk'eq⟩ := tri_child_idx hNpos b hlt0
    have hchild : (layerList M)[k']'hk' = (1, 1) ∨ (layerList M)[k']'hk' = (1, -1) := by
      rw [hk'eq, hL0]; cases b <;> simp [triChildSite]
    have hmk := knProb_sub_markov_fix (tri_pRoot_bounds P M) (triERev P M 1) (fun _ => True)
      (fun ω => ¬ knConnSet (triEnds P M)
        (maskConfig (triFStep P M 0 hNpos ((layerList M)[k']'hk')) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) (τ := knDeltaConst)
    have hEq1 : knProb (triPRoot P M) (fun ω => ¬ triPromise P M 0 hNpos b (fun e => ω e.1)) =
        knProb (triPRoot P M) (fun ω => True ∧
          knDeltaConst < knProb (knFix (triERev P M 1) (fun e => ω e.1) (triPRoot P M))
            (fun ω' => ¬ knConnSet (triEnds P M)
              (maskConfig (triFStep P M 0 hNpos ((layerList M)[k']'hk')) ω')
              (triOrigin P M) (triISub P M ((layerList M)[k']'hk')))) := by
      refine congrArg (knProb (triPRoot P M)) (funext fun ω => propext ?_)
      simp only [triPromise, hlt0, forall_true_left, ← hk'eq, true_and]
      rw [knProb_compl, not_le]
      constructor <;> intro h <;> linarith
    have hEq2 : knProb (triPRoot P M) (fun ω => True ∧
        ¬ knConnSet (triEnds P M)
          (maskConfig (triFStep P M 0 hNpos ((layerList M)[k']'hk')) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) =
        knProb (triPRoot P M) (fun ω =>
          ¬ knConnSet (triEnds P M)
            (maskConfig (triFStep P M 0 hNpos ((layerList M)[k']'hk')) ω)
            (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) :=
      congrArg (knProb (triPRoot P M)) (funext fun _ => true_and _)
    rw [← hEq1, hEq2] at hmk
    rw [le_div_iff₀ hδ_pos, mul_comm]
    exact hmk.trans (tri_relay_root hd P M hk' hchild)
  have hnotGood0 : knProb (triPRoot P M) (fun ω => ¬ triGoodAt P M 0 hNpos ω) ≤ 1 / 2 := by
    have hcov : ∀ ω, ¬ triGoodAt P M 0 hNpos ω →
        (¬ triPromise P M 0 hNpos true (fun e => ω e.1)) ∨
        (¬ triPromise P M 0 hNpos false (fun e => ω e.1)) := by
      intro ω hng
      by_contra h
      push Not at h
      exact hng ⟨Or.inl rfl, h.1, h.2⟩
    have h1 := (knProb_mono (tri_pRoot_bounds P M) hcov).trans
      (knProb_or_le (tri_pRoot_bounds P M) _ _)
    have h2 := hfail_dir true
    have h3 := hfail_dir false
    have hsum : ((d : ℝ) + 7) * P.β / knDeltaConst + ((d : ℝ) + 7) * P.β / knDeltaConst =
        2 * (((d : ℝ) + 7) * P.β) / knDeltaConst := by rw [← add_div, ← two_mul]
    linarith
  rw [knProb_compl] at hnotGood0
  linarith

private lemma tri_cond_fail_part1 {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (M : ℕ) {k : ℕ} (hk : k < (layerList M).length)
    (η : ↥(triERev P M k) → Bool) (hpar : triHasGoodParentSub P M k hk η) :
    knProb (knFix (triERev P M k) η (triPRoot P M)) (fun ω =>
      ¬ knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk))) ≤ knDeltaConst := by
  classical
  rcases hpar with ⟨j, hjk, hGoodj, hchild⟩
  let p_k := knFix (triERev P M k) η (triPRoot P M)
  have hp_k_b : ∀ e, 0 ≤ p_k e ∧ p_k e ≤ 1 :=
    knFix_bounds (tri_pRoot_bounds P M) (triERev P M k) η
  have hjN : j < (layerList M).length := hjk.trans hk
  have hsub := tri_fstep_sub_rev P M hjN hk hjk
  have hmono : knProb p_k (fun ω =>
      ¬ knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk))) ≤
      knProb p_k (fun ω =>
        ¬ knConnSet (triEnds P M) (maskConfig (triFStep P M j hjN ((layerList M)[k]'hk)) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk))) :=
    knProb_mono hp_k_b fun ω hnot h =>
      hnot (knConnSet_mask_mono (triEnds P M) hsub ω _ _ h)
  refine hmono.trans ?_
  let η_j1 : ↥(triERev P M (j + 1)) → Bool :=
    fun e => η ⟨e.1, tri_ERev_mono P (by omega : j + 1 ≤ k) e.2⟩
  let p_j1 := knFix (triERev P M (j + 1)) η_j1 (triPRoot P M)
  let D : Finset ↥(triF P M) := triERev P M k \ triERev P M (j + 1)
  let η_D : ↥D → Bool := fun e => η ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩
  have hp_k_eq : p_k = knFix D η_D p_j1 := by
    funext e
    dsimp only [p_k, p_j1, knFix, D, η_D, η_j1]
    by_cases hek : e ∈ triERev P M k
    · rw [dite_eq_left hek]
      by_cases hej : e ∈ triERev P M (j + 1)
      · have hnotD : e ∉ triERev P M k \ triERev P M (j + 1) :=
          fun h => (Finset.mem_sdiff.mp h).2 hej
        rw [dite_eq_right hnotD, dite_eq_left hej]
      · have heD : e ∈ triERev P M k \ triERev P M (j + 1) := Finset.mem_sdiff.mpr ⟨hek, hej⟩
        rw [dite_eq_left heD]
    · have hnotD : e ∉ triERev P M k \ triERev P M (j + 1) :=
        fun h => hek (Finset.mem_sdiff.mp h).1
      have hnotj : e ∉ triERev P M (j + 1) :=
        fun h => hek (tri_ERev_mono P (by omega : j + 1 ≤ k) h)
      rw [dite_eq_right hek, dite_eq_right hnotD, dite_eq_right hnotj]
  have hdisj_D : Disjoint D (triFStep P M j hjN ((layerList M)[k]'hk)) := by
    rw [Finset.disjoint_left]
    intro e heD heS
    have hek := (Finset.mem_sdiff.mp heD).1
    have hnotj := (Finset.mem_sdiff.mp heD).2
    have hinter : e ∈ triFStep P M j hjN ((layerList M)[k]'hk) ∩ triERev P M k :=
      Finset.mem_inter.mpr ⟨heS, hek⟩
    rw [tri_fstep_inter_rev hd P M hjN hk hjk] at hinter
    exact hnotj hinter
  have hdep_compl : ∀ ω₁ ω₂, (∀ e, e ∉ D → ω₁ e = ω₂ e) →
      ((¬ knConnSet (triEnds P M) (maskConfig (triFStep P M j hjN ((layerList M)[k]'hk)) ω₁)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk))) ↔
       (¬ knConnSet (triEnds P M) (maskConfig (triFStep P M j hjN ((layerList M)[k]'hk)) ω₂)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)))) := by
    intro ω₁ ω₂ h
    have hmask : maskConfig (triFStep P M j hjN ((layerList M)[k]'hk)) ω₁ =
        maskConfig (triFStep P M j hjN ((layerList M)[k]'hk)) ω₂ := by
      funext e; dsimp only [maskConfig]
      split_ifs with heS
      · exact h e (Finset.disjoint_right.mp hdisj_D heS)
      · rfl
    rw [hmask]
  rw [hp_k_eq, knProb_fix_of_dependsOn_compl D η_D p_j1 _ hdep_compl, knProb_compl]
  have hj_lt_M : ((layerList M)[j]'hjN).1 < (M : ℤ) := by
    have hk_le := (mem_layerList_iff.mp (List.getElem_mem hk)).2.1
    rcases hchild with hup | hdn
    · have := congrArg Prod.fst hup; dsimp only at this; omega
    · have := congrArg Prod.fst hdn; dsimp only at this; omega
  have hprom : 1 - knDeltaConst ≤ knProb p_j1 (fun ω =>
      knConnSet (triEnds P M) (maskConfig (triFStep P M j hjN ((layerList M)[k]'hk)) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk))) := by
    rcases hchild with hup | hdn
    · have hp := hGoodj.2.1 hj_lt_M
      simpa only [triChildSite, ↓reduceIte, ← hup] using hp
    · have hp := hGoodj.2.2 hj_lt_M
      simpa only [triChildSite, Bool.false_eq_true, ↓reduceIte, ← hdn] using hp
  linarith

private lemma tri_cond_fail_part2 {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (M : ℕ) {k : ℕ} (hk : k < (layerList M).length) (hk1 : 1 ≤ k)
    (η : ↥(triERev P M k) → Bool) (b : Bool) :
    knProb (knFix (triERev P M k) η (triPRoot P M)) (fun ω =>
      knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
      ¬ triPromise P M k hk b (fun e => ω e.1)) ≤ (((d : ℝ) + 6) * P.β) / knDeltaConst := by
  classical
  have hδ_pos : 0 < knDeltaConst := by norm_num
  let p_k := knFix (triERev P M k) η (triPRoot P M)
  have hp_k_b : ∀ e, 0 ≤ p_k e ∧ p_k e ≤ 1 :=
    knFix_bounds (tri_pRoot_bounds P M) (triERev P M k) η
  by_cases hltM : ((layerList M)[k]'hk).1 < (M : ℤ)
  · obtain ⟨k', hk', hkk', hk'eq⟩ := tri_child_idx hk b hltM
    have hchild' :
        (layerList M)[k']'hk' = (((layerList M)[k]'hk).1 + 1, ((layerList M)[k]'hk).2 + 1) ∨
        (layerList M)[k']'hk' = (((layerList M)[k]'hk).1 + 1, ((layerList M)[k]'hk).2 - 1) := by
      rw [hk'eq]; cases b <;> simp [triChildSite]
    let ReachK : (↥(triERev P M (k + 1)) → Bool) → Prop := fun η₁ =>
      knConnSet (triEnds P M)
        (fun e => if h : e ∈ triERev P M (k + 1) then η₁ ⟨e, h⟩ else false)
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk))
    have hReachK_iff : ∀ ω,
        knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ↔
        ReachK (fun e => ω e.1) := by
      intro ω; dsimp only [ReachK]
      have hfeq : maskConfig (triERev P M (k + 1)) ω =
          (fun e : ↥(triF P M) => if h : e ∈ triERev P M (k + 1) then ω e else false) := by
        funext e; unfold maskConfig; by_cases h : e ∈ triERev P M (k + 1) <;> simp [h]
      rw [hfeq]
    have hfix_over : ∀ η₁ : ↥(triERev P M (k + 1)) → Bool,
        knFix (triERev P M (k + 1)) η₁ p_k = knFix (triERev P M (k + 1)) η₁ (triPRoot P M) := by
      intro η₁; funext e; dsimp only [knFix, p_k]
      by_cases h1 : e ∈ triERev P M (k + 1)
      · rw [dite_eq_left h1, dite_eq_left h1]
      · have hnotk : e ∉ triERev P M k :=
          fun h => h1 (tri_ERev_mono P (by omega : k ≤ k + 1) h)
        rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right hnotk]
    have hmk := knProb_sub_markov_fix hp_k_b (triERev P M (k + 1)) ReachK
      (fun ω => ¬ knConnSet (triEnds P M)
        (maskConfig (triFStep P M k hk ((layerList M)[k']'hk')) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) (τ := knDeltaConst)
    have hEq1 :
        knProb p_k (fun ω =>
          knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
            (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
          ¬ triPromise P M k hk b (fun e => ω e.1)) =
        knProb p_k (fun ω => ReachK (fun e => ω e.1) ∧
          knDeltaConst < knProb (knFix (triERev P M (k + 1)) (fun e => ω e.1) p_k)
            (fun ω' => ¬ knConnSet (triEnds P M)
              (maskConfig (triFStep P M k hk ((layerList M)[k']'hk')) ω')
              (triOrigin P M) (triISub P M ((layerList M)[k']'hk')))) := by
      refine congrArg (knProb p_k) (funext fun ω => propext ?_)
      refine and_congr (hReachK_iff ω) ?_
      simp only [triPromise, hltM, forall_true_left, ← hk'eq, hfix_over]
      rw [knProb_compl, not_le]
      constructor <;> intro h <;> linarith
    have hEq2 :
        knProb p_k (fun ω => ReachK (fun e => ω e.1) ∧
          ¬ knConnSet (triEnds P M) (maskConfig (triFStep P M k hk ((layerList M)[k']'hk')) ω)
            (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) =
        knProb p_k (fun ω =>
          knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
            (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
          ¬ knConnSet (triEnds P M) (maskConfig (triFStep P M k hk ((layerList M)[k']'hk')) ω)
            (triOrigin P M) (triISub P M ((layerList M)[k']'hk'))) :=
      congrArg (knProb p_k) (funext fun ω => propext (and_congr (hReachK_iff ω).symm Iff.rfl))
    rw [← hEq1, hEq2] at hmk
    rw [le_div_iff₀ hδ_pos, mul_comm]
    exact hmk.trans (tri_relay_step hd P M hk hk' hk1 hkk' hchild' η)
  · have hzero : knProb p_k (fun ω =>
        knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
          (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
        ¬ triPromise P M k hk b (fun e => ω e.1)) = 0 := by
      have hfalse : (fun ω : ↥(triF P M) → Bool =>
          knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
            (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
          ¬ triPromise P M k hk b (fun e => ω e.1)) = fun _ => False := by
        funext ω; exact propext ⟨fun ⟨_, hnp⟩ => hnp (fun h => absurd h hltM), False.elim⟩
      rw [hfalse, knProb_eq_knExp]; simp [knExp_const]
    rw [hzero]
    exact div_nonneg (mul_nonneg (by positivity) P.hβ.le) hδ_pos.le

private lemma tri_cond_fail {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (hβ_step : knDeltaConst + 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst ≤ knFConst)
    (M : ℕ) {k : ℕ} (hk : k < (layerList M).length) (hk1 : 1 ≤ k)
    (η : ↥(triERev P M k) → Bool) (hpar : triHasGoodParentSub P M k hk η) :
    knProb (knFix (triERev P M k) η (triPRoot P M))
      (fun ω => ¬ triGoodAt P M k hk ω) ≤ knFConst := by
  let p_k := knFix (triERev P M k) η (triPRoot P M)
  have hp_k_b : ∀ e, 0 ≤ p_k e ∧ p_k e ≤ 1 :=
    knFix_bounds (tri_pRoot_bounds P M) (triERev P M k) η
  let B1 : (↥(triF P M) → Bool) → Prop := fun ω =>
    ¬ knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
      (triOrigin P M) (triISub P M ((layerList M)[k]'hk))
  let B2 : (↥(triF P M) → Bool) → Prop := fun ω =>
    knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
      (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
    ¬ triPromise P M k hk true (fun e => ω e.1)
  let B3 : (↥(triF P M) → Bool) → Prop := fun ω =>
    knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
      (triOrigin P M) (triISub P M ((layerList M)[k]'hk)) ∧
    ¬ triPromise P M k hk false (fun e => ω e.1)
  have hcov : ∀ ω, ¬ triGoodAt P M k hk ω → B1 ω ∨ B2 ω ∨ B3 ω := by
    intro ω hng
    by_cases hR : knConnSet (triEnds P M) (maskConfig (triERev P M (k + 1)) ω)
        (triOrigin P M) (triISub P M ((layerList M)[k]'hk))
    · by_cases hP1 : triPromise P M k hk true (fun e => ω e.1)
      · by_cases hP2 : triPromise P M k hk false (fun e => ω e.1)
        · exfalso; apply hng
          refine ⟨Or.inr ?_, hP1, hP2⟩
          have hfeq : (fun e : ↥(triF P M) =>
              if h : e ∈ triERev P M (k + 1) then ω e else false) =
              maskConfig (triERev P M (k + 1)) ω := by
            funext e; dsimp only [maskConfig]; by_cases h : e ∈ triERev P M (k + 1) <;> simp [h]
          rwa [hfeq]
        · exact Or.inr (Or.inr ⟨hR, hP2⟩)
      · exact Or.inr (Or.inl ⟨hR, hP1⟩)
    · exact Or.inl hR
  have h1 := knProb_mono hp_k_b hcov
  have h2 := knProb_or_le hp_k_b B1 (fun ω => B2 ω ∨ B3 ω)
  have h3 := knProb_or_le hp_k_b B2 B3
  have hb1 : knProb p_k B1 ≤ knDeltaConst := tri_cond_fail_part1 hd P M hk η hpar
  have hb2 : knProb p_k B2 ≤ ((d : ℝ) + 6) * P.β / knDeltaConst :=
    tri_cond_fail_part2 hd P M hk hk1 η true
  have hb3 : knProb p_k B3 ≤ ((d : ℝ) + 6) * P.β / knDeltaConst :=
    tri_cond_fail_part2 hd P M hk hk1 η false
  change knProb p_k (fun ω => ¬ triGoodAt P M k hk ω) ≤ knFConst
  calc knProb p_k (fun ω => ¬ triGoodAt P M k hk ω)
      ≤ knProb p_k (fun ω => B1 ω ∨ B2 ω ∨ B3 ω) := h1
    _ ≤ knProb p_k B1 + knProb p_k (fun ω => B2 ω ∨ B3 ω) := h2
    _ ≤ knProb p_k B1 + (knProb p_k B2 + knProb p_k B3) := add_le_add le_rfl h3
    _ ≤ knDeltaConst +
          (((d : ℝ) + 6) * P.β / knDeltaConst + ((d : ℝ) + 6) * P.β / knDeltaConst) :=
        add_le_add hb1 (add_le_add hb2 hb3)
    _ = knDeltaConst + 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst := by
        rw [← add_div, ← two_mul]
    _ ≤ knFConst := hβ_step

private lemma tri_supermart {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (hβ_step : knDeltaConst + 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst ≤ knFConst)
    (M : ℕ) (m : ℕ) (hm : m ≤ (layerList M).length)
    (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k ∧ k < m) :
    knProb (triPRoot P M) (fun ω => triGoodAt P M 0 (layerList_head M).1 ω ∧
      ∀ k ∈ S, ∃ hk : k < (layerList M).length, triBadAt P M k hk ω) ≤ knFConst ^ S.card := by
  classical
  have hf_pos : 0 < knFConst := by norm_num
  have hNpos := (layerList_head M).1
  induction m generalizing S with
  | zero =>
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
      have := (hS k hk).2; omega
    subst hSe
    simp only [Finset.card_empty, pow_zero]
    exact knProb_le_one (tri_pRoot_bounds P M) _
  | succ m ih =>
    by_cases hmS : m ∈ S
    · have hmN : m < (layerList M).length := by omega
      have hm_pos : 1 ≤ m := (hS m hmS).1
      let S' : Finset ℕ := S.erase m
      have hS' : ∀ k ∈ S', 1 ≤ k ∧ k < m := by
        intro k hk
        have hmem := Finset.mem_erase.mp hk
        have h := hS k hmem.2
        omega
      have hcard : S.card = S'.card + 1 := (Finset.card_erase_add_one hmS).symm
      let A_prev : (↥(triERev P M m) → Bool) → Prop := fun η =>
        triGoodSub P M 0 hNpos (fun e => η ⟨e.1, tri_ERev_mono P (by omega : 1 ≤ m) e.2⟩) ∧
        (∀ k ∈ S', ∃ hk : k < m,
          triHasGoodParentSub P M k (hk.trans hmN)
            (fun e => η ⟨e.1, tri_ERev_mono P (by omega : k ≤ m) e.2⟩) ∧
          ¬ triGoodSub P M k (hk.trans hmN)
            (fun e => η ⟨e.1, tri_ERev_mono P (by omega : k + 1 ≤ m) e.2⟩)) ∧
        triHasGoodParentSub P M m hmN η
      have hsub_ev :
          knProb (triPRoot P M) (fun ω => triGoodAt P M 0 hNpos ω ∧
            ∀ k ∈ S, ∃ hk : k < (layerList M).length, triBadAt P M k hk ω) ≤
          knProb (triPRoot P M) (fun ω => A_prev (fun e => ω e.1) ∧ ¬ triGoodAt P M m hmN ω) := by
        refine knProb_mono (tri_pRoot_bounds P M) fun ω ⟨hG0, hall⟩ => ?_
        obtain ⟨_, hBadm⟩ := hall m hmS
        refine ⟨⟨hG0, fun k hk' => ?_, hBadm.1⟩, hBadm.2⟩
        obtain ⟨_, hBadk⟩ := hall k (Finset.mem_of_mem_erase hk')
        exact ⟨(hS' k hk').2, hBadk⟩
      have hcond := knProb_cond_le (tri_pRoot_bounds P M) (triERev P M m) A_prev
        (fun ω => ¬ triGoodAt P M m hmN ω) knFConst
        fun η hA => tri_cond_fail hd P hβ_step M hmN hm_pos η hA.2.2
      have hA_le : knProb (triPRoot P M) (fun ω => A_prev (fun e => ω e.1)) ≤
          knProb (triPRoot P M) (fun ω => triGoodAt P M 0 hNpos ω ∧
            ∀ k ∈ S', ∃ hk : k < (layerList M).length, triBadAt P M k hk ω) := by
        refine knProb_mono (tri_pRoot_bounds P M) fun ω ⟨hG0, hall', _⟩ => ⟨hG0, fun k hk' => ?_⟩
        obtain ⟨hk, hBadk⟩ := hall' k hk'
        exact ⟨hk.trans hmN, hBadk⟩
      calc knProb (triPRoot P M) (fun ω => triGoodAt P M 0 hNpos ω ∧
              ∀ k ∈ S, ∃ hk : k < (layerList M).length, triBadAt P M k hk ω)
          ≤ knProb (triPRoot P M)
              (fun ω => A_prev (fun e => ω e.1) ∧ ¬ triGoodAt P M m hmN ω) := hsub_ev
        _ ≤ knFConst * knProb (triPRoot P M) (fun ω => A_prev (fun e => ω e.1)) := hcond
        _ ≤ knFConst * knProb (triPRoot P M) (fun ω => triGoodAt P M 0 hNpos ω ∧
              ∀ k ∈ S', ∃ hk : k < (layerList M).length, triBadAt P M k hk ω) :=
            mul_le_mul_of_nonneg_left hA_le hf_pos.le
        _ ≤ knFConst * knFConst ^ S'.card :=
            mul_le_mul_of_nonneg_left (ih (by omega) S' hS') hf_pos.le
        _ = knFConst ^ S.card := by rw [hcard, pow_succ']
    · refine ih (by omega) S fun k hk => ?_
      have h := hS k hk
      have hne : k ≠ m := fun heq => hmS (heq ▸ hk)
      omega

private def triReachLayerM {d : ℕ} (P : KNScaleParams d) (M : ℕ)
    (ω : ↥(triF P M) → Bool) : Prop :=
  ∃ (k : ℕ) (hk : k < (layerList M).length),
    ((layerList M)[k]'hk).1 = (M : ℤ) ∧
    knConnSet (triEnds P M) ω (triOrigin P M) (triISub P M ((layerList M)[k]'hk))

private lemma tri_contour_fail {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (hβ_step : knDeltaConst + 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst ≤ knFConst)
    (M : ℕ) (hM : 1 ≤ M) :
    knProb (triPRoot P M)
      (fun ω => triGoodAt P M 0 (layerList_head M).1 ω ∧ ¬ triReachLayerM P M ω) ≤ 1 / 8 := by
  classical
  obtain ⟨hNpos, hL0⟩ := layerList_head M
  let N := (layerList M).length
  let WordEvent : (L_len : ℕ) → (Fin L_len → Fin 4) → (↥(triF P M) → Bool) → Prop :=
    fun L_len w ω =>
      IsValidContourWord L_len (List.ofFn w) ∧
      triGoodAt P M 0 hNpos ω ∧
      ∀ s ∈ wordClosedSites (List.ofFn w),
        ∃ (k : ℕ) (hk : k < N), 1 ≤ k ∧ (layerList M)[k]'hk = s ∧ triBadAt P M k hk ω
  have hcov : ∀ ω, (triGoodAt P M 0 hNpos ω ∧ ¬ triReachLayerM P M ω) →
      ∃ L_len ∈ Finset.Icc 4 (4 * N), ∃ w : Fin L_len → Fin 4, WordEvent L_len w ω := by
    intro ω ⟨hG0, hnReach⟩
    let OpenSite : ℤ × ℤ → Prop := fun v =>
      ∃ (k : ℕ) (hk : k < N), (layerList M)[k]'hk = v ∧ triGoodAt P M k hk ω
    have hOpen0 : OpenSite (0, 0) := ⟨0, hNpos, hL0, hG0⟩
    have hReachOpen : ∀ {v : ℤ × ℤ}, OrientedReachable OpenSite v → OpenSite v := by
      intro v hv; cases hv <;> assumption
    have hfin : (orientedCluster OpenSite).Finite := by
      refine (layerList M).toFinset.finite_toSet.subset fun v hv => ?_
      rcases hReachOpen hv with ⟨k, hk, rfl, _⟩
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hk))
    obtain ⟨L_len, ds, hvalid, hclosed⟩ :=
      exists_closed_oriented_contour_with_parent hOpen0 hfin
    have hclosed_bad : ∀ s ∈ wordClosedSites ds,
        ∃ (k : ℕ) (hk : k < N), 1 ≤ k ∧ (layerList M)[k]'hk = s ∧ triBadAt P M k hk ω := by
      intro s hs
      obtain ⟨hnOpen, u, huCl, hpar⟩ := hclosed s hs
      obtain ⟨j, hj, hju, hGoodj⟩ := hReachOpen huCl
      have hu_lt_M : u.1 < (M : ℤ) := by
        have hu_le : u.1 ≤ (M : ℤ) := by
          rw [← hju]; exact (mem_layerList_iff.mp (List.getElem_mem hj)).2.1
        by_contra hge
        have huM : u.1 = (M : ℤ) := by omega
        have hj_pos : j ≠ 0 := by
          intro h0; subst h0; rw [hL0] at hju; have := congrArg Prod.fst hju
          dsimp only at this; omega
        have hconnj := hGoodj.1.resolve_left hj_pos
        have hfeq : (fun e : ↥(triF P M) =>
            if h : e ∈ triERev P M (j + 1) then ω e else false) =
            maskConfig (triERev P M (j + 1)) ω := by
          funext e; dsimp only [maskConfig]; by_cases h : e ∈ triERev P M (j + 1) <;> simp [h]
        rw [hfeq] at hconnj
        exact hnReach ⟨j, hj, by rwa [hju],
          knConnSet_mask_le_full (triEnds P M) _ ω _ _ hconnj⟩
      have hu_spec := mem_layerList_iff.mp (hju ▸ List.getElem_mem hj)
      have hs_mem : s ∈ layerList M := by
        rw [mem_layerList_iff]
        rcases hpar with rfl | rfl <;> dsimp only <;> omega
      obtain ⟨k, hk, hks⟩ := List.getElem_of_mem hs_mem
      have hfst_lt : ((layerList M)[j]'hj).1 < ((layerList M)[k]'hk).1 := by
        rw [hju, hks]; rcases hpar with rfl | rfl <;> dsimp only <;> omega
      have hjk : j < k := layerList_index_lt_of_fst_lt hj hk hfst_lt
      have hk1 : 1 ≤ k := by omega
      have hpar' :
          (layerList M)[k]'hk = (((layerList M)[j]'hj).1 + 1, ((layerList M)[j]'hj).2 + 1) ∨
          (layerList M)[k]'hk = (((layerList M)[j]'hj).1 + 1, ((layerList M)[j]'hj).2 - 1) := by
        rw [hju, hks]; exact hpar
      have hHasP : triHasGoodParent P M k hk ω := ⟨j, hjk, hGoodj, hpar'⟩
      have hNotG : ¬ triGoodAt P M k hk ω := fun hG => hnOpen ⟨k, hk, hks, hG⟩
      exact ⟨k, hk, hk1, hks, hHasP, hNotG⟩
    have hcard_le_N : (wordClosedSites ds).card ≤ N := by
      let idxOf : ℤ × ℤ → ℕ := fun s =>
        if h : ∃ (k : ℕ) (hk : k < N), (layerList M)[k]'hk = s then h.choose else 0
      have hinj : Set.InjOn idxOf (wordClosedSites ds : Set (ℤ × ℤ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨k₁, hk₁, _, h₁, _⟩ := hclosed_bad s₁ (Finset.mem_coe.mp hs₁)
        obtain ⟨k₂, hk₂, _, h₂, _⟩ := hclosed_bad s₂ (Finset.mem_coe.mp hs₂)
        have hex₁ : ∃ (k : ℕ) (hk : k < N), (layerList M)[k]'hk = s₁ := ⟨k₁, hk₁, h₁⟩
        have hex₂ : ∃ (k : ℕ) (hk : k < N), (layerList M)[k]'hk = s₂ := ⟨k₂, hk₂, h₂⟩
        have hs₁_eq : (layerList M)[idxOf s₁]'(by
            simp only [idxOf, dite_eq_left hex₁]; exact hex₁.choose_spec.1) = s₁ := by
          simp only [idxOf, dite_eq_left hex₁]; exact hex₁.choose_spec.2
        have hs₂_eq : (layerList M)[idxOf s₂]'(by
            simp only [idxOf, dite_eq_left hex₂]; exact hex₂.choose_spec.1) = s₂ := by
          simp only [idxOf, dite_eq_left hex₂]; exact hex₂.choose_spec.2
        rw [← hs₁_eq, ← hs₂_eq]; simp only [heq]
      have hsub : (wordClosedSites ds).image idxOf ⊆ Finset.range N := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
        obtain ⟨k₀, hk₀, _, h₀, _⟩ := hclosed_bad s hs
        have hex : ∃ (k : ℕ) (hk : k < N), (layerList M)[k]'hk = s := ⟨k₀, hk₀, h₀⟩
        simp only [idxOf, dite_eq_left hex, Finset.mem_range]
        exact hex.choose_spec.1
      calc (wordClosedSites ds).card
          = ((wordClosedSites ds).image idxOf).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range N).card := Finset.card_le_card hsub
        _ = N := Finset.card_range N
    have hL_Icc : L_len ∈ Finset.Icc 4 (4 * N) :=
      Finset.mem_Icc.mpr ⟨hvalid.2.1, hvalid.2.2.trans (Nat.mul_le_mul_left 4 hcard_le_N)⟩
    let w : Fin L_len → Fin 4 := fun i => ds.get (i.cast hvalid.1.symm)
    have hw : List.ofFn w = ds := by
      apply List.ext_get (by simp [hvalid.1])
      intro i _ _; simp [w]
    exact ⟨L_len, hL_Icc, w, by rw [hw]; exact hvalid, hG0, by rw [hw]; exact hclosed_bad⟩
  have hword_le : ∀ (L_len : ℕ) (w : Fin L_len → Fin 4),
      knProb (triPRoot P M) (WordEvent L_len w) ≤ ((1 : ℝ) / 8) ^ L_len := by
    intro L_len w
    by_cases hval : IsValidContourWord L_len (List.ofFn w) ∧
        ∀ s ∈ wordClosedSites (List.ofFn w),
          ∃ (k : ℕ) (hk : k < N), 1 ≤ k ∧ (layerList M)[k]'hk = s
    · let idxOf : ℤ × ℤ → ℕ := fun s =>
        if h : ∃ (k : ℕ) (hk : k < N), 1 ≤ k ∧ (layerList M)[k]'hk = s then h.choose else 0
      let S : Finset ℕ := (wordClosedSites (List.ofFn w)).image idxOf
      have hS_bounds : ∀ k ∈ S, 1 ≤ k ∧ k < N := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
        have hex := hval.2 s hs
        simp only [idxOf, dite_eq_left hex]
        exact ⟨hex.choose_spec.2.1, hex.choose_spec.1⟩
      have hinj : Set.InjOn idxOf (wordClosedSites (List.ofFn w) : Set (ℤ × ℤ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have hex₁ := hval.2 s₁ (Finset.mem_coe.mp hs₁)
        have hex₂ := hval.2 s₂ (Finset.mem_coe.mp hs₂)
        have h1 : (layerList M)[idxOf s₁]'(by
            simp only [idxOf, dite_eq_left hex₁]; exact hex₁.choose_spec.1) = s₁ := by
          simp only [idxOf, dite_eq_left hex₁]; exact hex₁.choose_spec.2.2
        have h2 : (layerList M)[idxOf s₂]'(by
            simp only [idxOf, dite_eq_left hex₂]; exact hex₂.choose_spec.1) = s₂ := by
          simp only [idxOf, dite_eq_left hex₂]; exact hex₂.choose_spec.2.2
        rw [← h1, ← h2]; simp only [heq]
      have hScard : S.card = (wordClosedSites (List.ofFn w)).card :=
        Finset.card_image_of_injOn hinj
      have hsub : ∀ ω, WordEvent L_len w ω →
          triGoodAt P M 0 hNpos ω ∧ ∀ k ∈ S, ∃ hk : k < N, triBadAt P M k hk ω := by
        intro ω ⟨_, hG0, hall⟩
        refine ⟨hG0, fun k hkS => ?_⟩
        rcases Finset.mem_image.mp hkS with ⟨s, hs, rfl⟩
        have hex := hval.2 s hs
        obtain ⟨k₀, hk₀, _, hks, hBad⟩ := hall s hs
        have hidx_lt : idxOf s < N := by
          simp only [idxOf, dite_eq_left hex]; exact hex.choose_spec.1
        have hidx_eq : (layerList M)[idxOf s]'hidx_lt = s := by
          simp only [idxOf, dite_eq_left hex]; exact hex.choose_spec.2.2
        have heq_k : idxOf s = k₀ := layerList_getElem_inj hidx_lt hk₀ (hidx_eq.trans hks.symm)
        exact ⟨hidx_lt, by subst heq_k; exact hBad⟩
      calc knProb (triPRoot P M) (WordEvent L_len w)
          ≤ knProb (triPRoot P M) (fun ω => triGoodAt P M 0 hNpos ω ∧
              ∀ k ∈ S, ∃ hk : k < N, triBadAt P M k hk ω) :=
            knProb_mono (tri_pRoot_bounds P M) hsub
        _ ≤ knFConst ^ S.card := tri_supermart hd P hβ_step M N le_rfl S hS_bounds
        _ = ((1 : ℝ) / 8) ^ (4 * S.card) := by rw [← pow_mul]
        _ ≤ ((1 : ℝ) / 8) ^ L_len :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [hScard]; exact hval.1.2.2)
    · have hzero : knProb (triPRoot P M) (WordEvent L_len w) = 0 := by
        have hfalse : WordEvent L_len w = fun _ => False := by
          funext ω
          exact propext ⟨fun ⟨hv, _, hall⟩ => hval ⟨hv, fun s hs => by
            obtain ⟨k, hk, hk1, hks, _⟩ := hall s hs; exact ⟨k, hk, hk1, hks⟩⟩, False.elim⟩
        rw [hfalse, knProb_eq_knExp]; simp [knExp_const]
      rw [hzero]; positivity
  have hsumm : Summable (fun k : ℕ => if 4 ≤ k then ((1 : ℝ) / 2) ^ k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity])
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  calc knProb (triPRoot P M) (fun ω => triGoodAt P M 0 hNpos ω ∧ ¬ triReachLayerM P M ω)
      ≤ knProb (triPRoot P M) (fun ω => ∃ L_len ∈ Finset.Icc 4 (4 * N),
          ∃ w ∈ (Finset.univ : Finset (Fin L_len → Fin 4)), WordEvent L_len w ω) :=
        knProb_mono (tri_pRoot_bounds P M) fun ω hω => by
          obtain ⟨L_len, hL, w, hw⟩ := hcov ω hω
          exact ⟨L_len, hL, w, Finset.mem_univ _, hw⟩
    _ ≤ ∑ L_len ∈ Finset.Icc 4 (4 * N),
          knProb (triPRoot P M) (fun ω =>
            ∃ w ∈ (Finset.univ : Finset (Fin L_len → Fin 4)), WordEvent L_len w ω) :=
        knProb_bexists_le (tri_pRoot_bounds P M) _ _
    _ ≤ ∑ L_len ∈ Finset.Icc 4 (4 * N),
          ∑ w : Fin L_len → Fin 4, knProb (triPRoot P M) (WordEvent L_len w) :=
        Finset.sum_le_sum fun _ _ => knProb_bexists_le (tri_pRoot_bounds P M) _ _
    _ ≤ ∑ L_len ∈ Finset.Icc 4 (4 * N), ∑ _w : Fin L_len → Fin 4, ((1 : ℝ) / 8) ^ L_len :=
        Finset.sum_le_sum fun L_len _ => Finset.sum_le_sum fun w _ => hword_le L_len w
    _ = ∑ L_len ∈ Finset.Icc 4 (4 * N), ((1 : ℝ) / 2) ^ L_len := by
        refine Finset.sum_congr rfl fun L_len _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
        norm_num
    _ = ∑ L_len ∈ Finset.Icc 4 (4 * N),
          (if 4 ≤ L_len then ((1 : ℝ) / 2) ^ L_len else 0) := by
        refine Finset.sum_congr rfl fun L_len hL => ?_
        rw [ite_eq_left (Finset.mem_Icc.mp hL).1]
    _ ≤ ∑' L_len : ℕ, (if 4 ≤ L_len then ((1 : ℝ) / 2) ^ L_len else 0) :=
        hsumm.sum_le_tsum (Finset.Icc 4 (4 * N)) fun _ _ => by split_ifs <;> positivity
    _ = 1 / 8 := tsum_half_pow_ge_four

/-- **Finite-triangle layer-by-layer promise-keeping exploration (Kozma–Nitzan 2019):**
if `P : KNScaleParams d` has `P.β = δ² / (10 * (d + 10))` with `δ = (1 / 8)⁴ / 2`, then for every
triangle depth `M ≥ 1`, the origin exits `box d (3 * P.r * M)` inside the symmetric slab
`symSlab d P.r` with probability at least `(3 / 8) * P.cm`. -/
theorem kn_finite_triangle_exit_lower {d : ℕ} (hd : 2 ≤ d) (P : KNScaleParams d)
    (hβ_eq : P.β = (((1 : ℝ) / 8) ^ 4 / 2) ^ 2 / (10 * ((d : ℝ) + 10)))
    (M : ℕ) (hM : 1 ≤ M) :
    (3 : ℝ) / 8 * P.cm ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) P.q P.hq).real
        (exitInSet d (symSlab d P.r) (3 * P.r * M)) := by
  classical
  have hδ_pos : 0 < knDeltaConst := by norm_num
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hβ_step : knDeltaConst + 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst ≤ knFConst := by
    have h1 : 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst =
        2 * ((d : ℝ) + 6) / (10 * ((d : ℝ) + 10)) * knDeltaConst := by
      rw [hβ_eq]; field_simp [hδ_pos.ne']
    have h2 : 2 * ((d : ℝ) + 6) / (10 * ((d : ℝ) + 10)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : 2 * (((d : ℝ) + 6) * P.β) / knDeltaConst ≤ knDeltaConst := by
      rw [h1]; nlinarith
    linarith
  have hβ_root : 2 * (((d : ℝ) + 7) * P.β) / knDeltaConst ≤ 1 / 2 := by
    have h1 : 2 * (((d : ℝ) + 7) * P.β) / knDeltaConst =
        2 * ((d : ℝ) + 7) / (10 * ((d : ℝ) + 10)) * knDeltaConst := by
      rw [hβ_eq]; field_simp [hδ_pos.ne']
    have h2 : 2 * ((d : ℝ) + 7) / (10 * ((d : ℝ) + 10)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hδ_lt : knDeltaConst ≤ 1 / 2 := by norm_num
    rw [h1]; nlinarith
  have hGood0 := tri_good0_prob hd P hβ_root M hM
  have hCont := tri_contour_fail hd P hβ_step M hM
  have hReach_root : (3 : ℝ) / 8 ≤ knProb (triPRoot P M) (triReachLayerM P M) := by
    have hsplit : knProb (triPRoot P M) (triGoodAt P M 0 (layerList_head M).1) ≤
        knProb (triPRoot P M) (triReachLayerM P M) +
        knProb (triPRoot P M)
          (fun ω => triGoodAt P M 0 (layerList_head M).1 ω ∧ ¬ triReachLayerM P M ω) := by
      refine (knProb_mono (tri_pRoot_bounds P M) fun ω hG0 => ?_).trans
        (knProb_or_le (tri_pRoot_bounds P M) _ _)
      by_cases hR : triReachLayerM P M ω
      · exact Or.inl hR
      · exact Or.inr ⟨hG0, hR⟩
    linarith
  have hE_seed_card : (triESeed P M).card = (latEdges (boxFinset d P.m)).card := by
    have himg : (triESeed P M).image Subtype.val = latEdges (boxFinset d P.m) := by
      ext e
      simp only [Finset.mem_image, triESeed, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro hem
        have heF : e ∈ triF P M :=
          latEdges_mono ((tri_Bm_sub_Q0 P).trans (tri_Q_sub_V P M (tri_zero_mem_toFinset M))) hem
        exact ⟨⟨e, heF⟩, hem, rfl⟩
    rw [← Finset.card_image_of_injective (triESeed P M) Subtype.val_injective, himg]
  have hReach_q : (3 : ℝ) / 8 * P.cm ≤ knProb (triPQ P M) (triReachLayerM P M) := by
    let AllT : (↥(triESeed P M) → Bool) → Prop := fun η => ∀ e : ↥(triESeed P M), η e = true
    have hge : knProb (triPQ P M) (fun ω => AllT (fun e => ω e.1) ∧ triReachLayerM P M ω) ≤
        knProb (triPQ P M) (triReachLayerM P M) :=
      knProb_mono (tri_pq_bounds P M) fun _ h => h.2
    have heq : knProb (triPQ P M) (fun ω => AllT (fun e => ω e.1) ∧ triReachLayerM P M ω) =
        P.cm * knProb (triPRoot P M) (triReachLayerM P M) := by
      rw [knProb_and_fix_eq_sum (triESeed P M) (triPQ P M) AllT]
      rw [Finset.sum_eq_single (fun _ : ↥(triESeed P M) => true)]
      · have hAll : AllT (fun _ : ↥(triESeed P M) => true) := fun _ => rfl
        rw [ite_eq_left hAll]
        congr 1
        unfold knSubWeight KNScaleParams.cm
        calc ∏ e : ↥(triESeed P M), (if true then triPQ P M e.1 else 1 - triPQ P M e.1)
            = ∏ _e : ↥(triESeed P M), (P.q : ℝ) := by simp [triPQ]
          _ = (P.q : ℝ) ^ (triESeed P M).card := by simp
          _ = (P.q : ℝ) ^ (latEdges (boxFinset d P.m)).card := by rw [hE_seed_card]
      · intro η _ hne
        have hnAll : ¬ AllT η := fun hAll => hne (funext hAll)
        rw [ite_eq_right hnAll]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc (3 : ℝ) / 8 * P.cm
        = P.cm * ((3 : ℝ) / 8) := mul_comm _ _
      _ ≤ P.cm * knProb (triPRoot P M) (triReachLayerM P M) :=
          mul_le_mul_of_nonneg_left hReach_root P.cm_pos.le
      _ = knProb (triPQ P M) (fun ω => AllT (fun e => ω e.1) ∧ triReachLayerM P M ω) := heq.symm
      _ ≤ knProb (triPQ P M) (triReachLayerM P M) := hge
  change (3 : ℝ) / 8 * P.cm ≤
    knProb (fun _ : ↥(triF P M) => (P.q : ℝ)) (triReachLayerM P M) at hReach_q
  rw [← realProb_eq_knProb_of_dependsOn P.q P.hq (triF P M) (triReachLayerM P M)] at hReach_q
  refine hReach_q.trans (measureReal_mono ?_)
  intro ω hω
  rcases hω with ⟨k, hk, hkM, v, hvI, hconn⟩
  have hVM_sub_S : (triV P M : Set (Site d)) ⊆ symSlab d P.r := by
    intro x hx
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨u, _, hxu⟩
    exact coarseCube_subset_symSlab P.r u (Finset.mem_coe.mpr hxu)
  obtain ⟨_, _, hwithin_V⟩ :=
    (knConn_latEnds_iff_withinConn (triV P M) ω (triOrigin P M) v).mp hconn
  have hwithin_S : ConnectedWithin d ω (symSlab d P.r)
      ⟨origin d, origin_mem_symSlab d P.r⟩ ⟨v.1, hVM_sub_S v.2⟩ :=
    connectedWithin_mono_set ω hVM_sub_S hwithin_V
  have hk_spec := mem_layerList_iff.mp (List.getElem_mem hk)
  have hv_out : v.1 ∉ box d (3 * P.r * M) :=
    innerBox_layerM_notMem_box hd P.r M hM hkM hk_spec.2.2.1 hk_spec.2.2.2.1 hk_spec.2.2.2.2
      (Finset.mem_filter.mp hvI).2
  exact exitInSet_of_connectedWithin_notMem_box hv_out hwithin_S

end Exploration

/-! ## C. Limit `M → ∞`, slab shift, and unconditional critical continuity theorems -/

section Capstones

/-- Taking `M → ∞` in `kn_finite_triangle_exit_lower`: whenever `d ≥ 2`, `p₀ < 1`, and
`0 < θ_d(p₀)`, there exist `q < p₀` and `r : ℕ` with `0 < θ_{symSlab d r}(q)`. -/
theorem exists_lt_thetaSymSlab_pos_of_theta_pos {d : ℕ} (hd : 2 ≤ d)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hp₀_lt1 : p₀ < 1) (hθ : 0 < theta d p₀ hp₀) :
    ∃ (q : ℝ≥0) (hq : q ≤ 1) (r : ℕ), 0 < q ∧ q < p₀ ∧ 0 < thetaInSet d (symSlab d r) q hq := by
  let β : ℝ := (((1 : ℝ) / 8) ^ 4 / 2) ^ 2 / (10 * ((d : ℝ) + 10))
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨P, hq_lt, hPβ⟩ := exists_knScaleParams hd hp₀ hp₀_lt1 hθ hβ
  have hr_pos : 1 ≤ P.r := by have := P.hr_W; omega
  have hlb_all : ∀ n : ℕ, (3 : ℝ) / 8 * P.cm ≤
      (bernoulliProductMeasure (E := Sym2 (Site d)) P.q P.hq).real
        (exitInSet d (symSlab d P.r) n) := by
    intro n
    have hM := kn_finite_triangle_exit_lower hd P hPβ (n + 1) (by omega)
    have hle : n ≤ 3 * P.r * (n + 1) := by
      have h1 : 1 * (n + 1) ≤ (3 * P.r) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
      omega
    exact hM.trans (measureReal_mono (exitInSet_antitone d (symSlab d P.r) hle))
  have hθ_ge : (3 : ℝ) / 8 * P.cm ≤ thetaInSet d (symSlab d P.r) P.q P.hq :=
    ge_of_tendsto (tendsto_exitInSet_thetaInSet d (symSlab d P.r) P.q P.hq)
      (Eventually.of_forall hlb_all)
  exact ⟨P.q, P.hq, P.r, P.hq_pos, hq_lt, lt_of_lt_of_le (by linarith [P.cm_pos]) hθ_ge⟩

/-- **Unconditional openness of supercritical bulk percolation (`d ≥ 2`):**
whenever `θ_d(p₀) > 0`, there exists `q < p₀` with `θ_d(q) > 0`. -/
theorem exists_lt_theta_pos_of_theta_pos {d : ℕ} (hd : 2 ≤ d)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hθ : 0 < theta d p₀ hp₀) :
    ∃ (q : ℝ≥0) (hq : q ≤ 1), q < p₀ ∧ 0 < theta d q hq := by
  by_cases hlt1 : p₀ < 1
  · obtain ⟨q, hq, r, _, hq_lt, hsym⟩ := exists_lt_thetaSymSlab_pos_of_theta_pos hd hp₀ hlt1 hθ
    exact ⟨q, hq, hq_lt, lt_of_lt_of_le hsym (thetaInSet_le_theta (symSlab d r) q hq)⟩
  · have hp₀1 : p₀ = 1 := le_antisymm hp₀ (not_lt.mp hlt1)
    let q : ℝ≥0 := 16383 / 16384
    have hq1 : q ≤ 1 := by exact_mod_cast (by norm_num : (16383 : ℝ) / 16384 ≤ 1)
    have hq_lt : q < p₀ := by
      rw [hp₀1]; exact_mod_cast (by norm_num : (16383 : ℝ) / 16384 < 1)
    have hpc_lt : pc d < q :=
      lt_of_le_of_lt (pc_le_8191_div_8192_of_two_le hd)
        (by exact_mod_cast (by norm_num : (8191 : ℝ) / 8192 < 16383 / 16384))
    have hq_pos : 0 < theta d q hq1 := by
      by_contra hnp
      have hq0 : theta d q hq1 = 0 := le_antisymm (not_lt.mp hnp) (theta_nonneg d q hq1)
      exact (not_le_of_gt hpc_lt) (le_pc_of_mem_subcriticalSet ⟨hq1, hq0⟩)
    exact ⟨q, hq1, hq_lt, hq_pos⟩

/-- **Unconditional absence of percolation at criticality (`d ≥ 2`):**
for every dimension `d ≥ 2`, `θ_d(p_c(d)) = 0`. -/
theorem theta_pc_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    theta d (pc d) pc_le_one = 0 := by
  by_contra hne
  have hpos : 0 < theta d (pc d) pc_le_one :=
    lt_of_le_of_ne (theta_nonneg d (pc d) pc_le_one) (Ne.symm hne)
  obtain ⟨q, hq, hq_lt, hq_pos⟩ := exists_lt_theta_pos_of_theta_pos hd pc_le_one hpos
  have hq0 := theta_eq_zero_of_lt_pc (by omega) hq hq_lt
  linarith

/-- **3D critical percolation continuity:** `θ_3(p_c(3)) = 0`. -/
theorem theta_pc_eq_zero_three : theta 3 (pc 3) pc_le_one = 0 :=
  theta_pc_eq_zero (by omega)

/-- **Unconditional global continuity of `θ_d` on `[0, 1]` (`d ≥ 2`):**
for every `d ≥ 2`, the percolation probability `p ↦ θ_d(p)` is continuous on `[0, 1]`. -/
theorem continuous_thetaOnUnit {d : ℕ} (hd : 2 ≤ d) : Continuous (thetaOnUnit d) :=
  (continuous_thetaOnUnit_iff_theta_pc_eq_zero (by omega)).mpr (theta_pc_eq_zero hd)

/-- **3D global continuity of the percolation probability:**
`p ↦ θ_3(p)` is continuous on `[0, 1]`. -/
theorem continuous_thetaOnUnit_three : Continuous (thetaOnUnit 3) :=
  continuous_thetaOnUnit (by omega)

/-- **Unconditional slab percolation below `p₀` (`d ≥ 3`):**
whenever `d ≥ 3` and `θ_d(p₀) > 0`, there exist `q < p₀` and a finite slab thickness `K` such that
`θ_{S(d, K)}(q) > 0`. -/
theorem exists_lt_thetaSlab_pos_of_theta_pos {d : ℕ} (hd : 3 ≤ d)
    {p₀ : ℝ≥0} (hp₀ : p₀ ≤ 1) (hθ : 0 < theta d p₀ hp₀) :
    ∃ (q : ℝ≥0) (hq : q ≤ 1) (K : ℕ), q < p₀ ∧ 0 < thetaSlab d K q hq := by
  -- Reduce to `p₀' < 1` if `p₀ = 1`
  obtain ⟨p₁, hp₁, hp₁_lt1, hp₁_le, hθ₁⟩ :
      ∃ (p₁ : ℝ≥0) (hp₁ : p₁ ≤ 1), p₁ < 1 ∧ p₁ ≤ p₀ ∧ 0 < theta d p₁ hp₁ := by
    by_cases hlt1 : p₀ < 1
    · exact ⟨p₀, hp₀, hlt1, le_rfl, hθ⟩
    · obtain ⟨q₀, hq₀, hlt, hpos⟩ := exists_lt_theta_pos_of_theta_pos (by omega) hp₀ hθ
      have hp₀1 : p₀ = 1 := le_antisymm hp₀ (not_lt.mp hlt1)
      exact ⟨q₀, hq₀, hp₀1 ▸ hlt, hlt.le, hpos⟩
  obtain ⟨q, hq, r, hq_pos, hq_lt1, hsym_pos⟩ :=
    exists_lt_thetaSymSlab_pos_of_theta_pos (by omega) hp₁ hp₁_lt1 hθ₁
  -- Shift `symSlab d r` (`-6 r ≤ x_{d-1} ≤ 6 r`) by `+6 r • e_{d-1}` onto `slabVerts d (12 * r)`
  let t : Site d := fun j => if j.1 = d - 1 then (6 * r : ℤ) else 0
  let g : Multiplicative (Site d) := Multiplicative.ofAdd t
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) q hq
  let E_shift : Set (ConfigSpace (Sym2 (Site d))) :=
    (shift g⁻¹ : ConfigSpace (Sym2 (Site d)) → _) ⁻¹' percolationEventInSet d (symSlab d r)
  have hpres := (bernoulli_translationInvariant (E := Sym2 (Site d))
    (G := Multiplicative (Site d)) q hq) g⁻¹
  have hmeas_sym : MeasurableSet (percolationEventInSet d (symSlab d r)) :=
    measurableSet_percolationEventInSet d (symSlab d r)
  have hE_meas_eq : μ E_shift = μ (percolationEventInSet d (symSlab d r)) :=
    hpres.measure_preimage hmeas_sym.nullMeasurableSet
  have hE_pos : 0 < μ E_shift := by
    rw [hE_meas_eq]
    by_contra h0
    have heq0 : μ (percolationEventInSet d (symSlab d r)) = 0 := le_antisymm (not_lt.mp h0) bot_le
    change 0 < μ.real (percolationEventInSet d (symSlab d r)) at hsym_pos
    rw [Measure.real, heq0, ENNReal.toReal_zero] at hsym_pos
    linarith
  have ht_mem_box : t ∈ slabBoxFinset d (12 * r) (6 * r) := by
    rw [mem_slabBoxFinset]
    refine ⟨fun i => ?_, fun _ => ?_⟩
    · dsimp only [t]; split_ifs <;> omega
    · dsimp only [t]; simp only [↓reduceIte]; omega
  have hE_sub : ∀ ω ∈ E_shift, ∃ a ∈ slabBoxFinset d (12 * r) (6 * r),
      (clusterInSet d (slabVerts d (12 * r)) ω a).Infinite := by
    intro ω hω
    refine ⟨t, ht_mem_box, ?_⟩
    have hinf_sym : (clusterInSet d (symSlab d r) (shift g⁻¹ ω) (origin d)).Infinite := hω
    have hmap_sub :
        (fun x : Site d => t + x) '' clusterInSet d (symSlab d r) (shift g⁻¹ ω) (origin d) ⊆
          clusterInSet d (slabVerts d (12 * r)) ω t := by
      rintro _ ⟨y, ⟨h0S, hyS, ⟨p⟩⟩, rfl⟩
      have ht_slab : t ∈ slabVerts d (12 * r) := (mem_slabBoxFinset.mp ht_mem_box).2
      have hty_slab : t + y ∈ slabVerts d (12 * r) := by
        intro _
        have hyb := hyS hd
        simp only [Pi.add_apply, t, ↓reduceIte]
        push_cast; omega
      refine ⟨ht_slab, hty_slab, ?_⟩
      let f : openSubgraphInduce d (shift g⁻¹ ω) (symSlab d r) →g
          openSubgraphInduce d ω (slabVerts d (12 * r)) :=
        { toFun := fun u => ⟨t + u.1, fun _ => by
            have hub := u.2 hd
            simp only [Pi.add_apply, t, ↓reduceIte]; push_cast; omega⟩
          map_rel' := fun {u v} huv => by
            refine ⟨(hypercubicLattice_adj_add_left t u.1 v.1).mpr huv.1, ?_⟩
            have hopen : shift g⁻¹ ω s(u.1, v.1) = true := huv.2
            have hsmul : (g⁻¹)⁻¹ • s(u.1, v.1) = s(t + u.1, t + v.1) := by
              rw [inv_inv]; rfl
            change ω s(t + u.1, t + v.1) = true
            simpa only [shift_apply, hsmul] using hopen }
      have h0eq : f ⟨origin d, h0S⟩ = ⟨t, ht_slab⟩ := Subtype.ext (add_zero t)
      have hyeq : f ⟨y, hyS⟩ = ⟨t + y, hty_slab⟩ := rfl
      rw [← h0eq, ← hyeq]
      exact ⟨p.map f⟩
    exact (hinf_sym.image (add_right_injective t).injOn).mono hmap_sub
  have hslab_pos : 0 < thetaSlab d (12 * r) q hq :=
    thetaSlab_pos_of_box_percolation_pos hq hq_pos hE_sub hE_pos
  exact ⟨q, hq, 12 * r, lt_of_lt_of_le hq_lt1 hp₁_le, hslab_pos⟩

/-- **Unconditional Grimmett–Marstrand (1990) sprinkling-to-slab theorem (`d ≥ 3`).** -/
theorem grimmettMarstrandSprinkling_unconditional {d : ℕ} (hd : 3 ≤ d) :
    GrimmettMarstrandSprinkling d := by
  intro p q hp hq hθ hpq
  obtain ⟨r, hr, K, hr_lt, hslab⟩ := exists_lt_thetaSlab_pos_of_theta_pos hd hp hθ
  exact ⟨K, lt_of_lt_of_le hslab
    (thetaInSet_mono_p d (slabVerts d K) hr hq (hr_lt.le.trans hpq.le))⟩

/-- **Unconditional Barsky–Grimmett–Newman (1991) half-space supercritical openness (`d ≥ 3`).** -/
theorem halfSpaceSupercriticalOpen_unconditional {d : ℕ} (hd : 3 ≤ d) :
    HalfSpaceSupercriticalOpen d := by
  intro p hp hhalf
  have hθ : 0 < theta d p hp := lt_of_lt_of_le hhalf (thetaHalfSpace_le_theta d p hp)
  exact exists_lt_thetaSlab_pos_of_theta_pos hd hp hθ

/-- **Unconditional Grimmett–Marstrand (1990) & Barsky–Grimmett–Newman (1991) Master Theorem
(`d ≥ 3`):**
1. `p_c(ℍ_d) = p_c(ℤ^d)`,
2. `lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)`,
3. `θ_{ℍ_d}(p_c(ℤ^d)) = 0`. -/
theorem barsky_grimmett_newman_unconditional {d : ℕ} (hd : 3 ≤ d) :
    pcHalfSpace d = pc d ∧
      Tendsto (pcSlab d) atTop (nhds (pc d)) ∧
      thetaHalfSpace d (pc d) pc_le_one = 0 :=
  barsky_grimmett_newman_master
    (halfSpaceSupercriticalOpen_unconditional hd)
    (grimmettMarstrandSprinkling_unconditional hd)

end Capstones

end Percolation
end StatMech
