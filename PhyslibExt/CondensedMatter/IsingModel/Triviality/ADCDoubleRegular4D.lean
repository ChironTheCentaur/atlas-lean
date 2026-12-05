/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreMaster
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3SlackAndGoodHarnack
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScales4D

/-!
# Double-regular scales of the critical 4D two-point function (P35-C24b)

Here `G = freePhysTwoPoint 4 β_c(4)` (infinite volume), `a_s = G(4^s e₀)` (#135's `critAxis4`)
and `S_K = 1 + ∑_{s ≤ K} 4^{4s} a_s`. This is the scale machinery of the single-current mixing
blueprint (Lemmas C and D of the R-C3b audit). Reference: Aizenman-Duminil-Copin, *Marginal
triviality of the scaling limits of critical 4D Ising and φ⁴₄ models* (Ann. Math. 2021), §5.4-§6.

## What is proved (no named hypothesis)

* **Relative Harnack** (`gc_harnack_rel`). #150's `gc_harnack` with #136's relative gradient
  `|G(r e + y) - G((r+1) e + y)| ≤ (2/r) G(⌊r/2⌋ e)` in place of `C_g / r³`: for `‖z‖_∞ = D`,
  `‖z' - z‖_∞ ≤ w`, `2w ≤ D`, `D - w ≥ 2`, `|G(z') - G(z)| ≤ (16 w / D) G(⌊(D-w)/2⌋ e₀)`.
* **Double-regular scales** (`DoubleRegular4 K`): `K ≥ 2`, `a_s ≤ 4⁹⁶ a_{s+1}` for
  `s ∈ {K-1, K, K+1}`, and `S_K ≤ 256 · 4^{4K} a_K`. At such a scale, for `4^K ≤ ‖z‖_∞ ≤ 2·4^K`
  and `2w ≤ ‖z‖_∞`: `|G(z') - G(z)| ≤ 16 · 4²⁸⁸ (w / 4^K) G(z)` (`doubleRegular4_harnack`, and the
  `supDist` form `doubleRegular4_harnack_supDist`); and the diagonal ratio is uniform:
  `∑_{‖y‖_∞ ≤ 4^{K+1}} G(y) ≤ C_diag 4^{4K} G(z)` on `‖z‖_∞ ≤ 2·4^K`, `C_diag = 20736 · 256 · 4¹⁹²`
  (`doubleRegular4_box_sum_le`, from `∑_{‖y‖_∞ ≤ 4^{K+1}} G ≤ 20736 S_K`, any `K`).
* **Log-free density** (`doubleRegular4_density`): there are `t₁, t₂` with
  `4303 B ≤ 40800 #DR[A, B) + 13738 A + 8160 (t₁ + 1) + 1275 t₂ + 81600` for all `2 ≤ A ≤ B`.
  (The packet asks this for `B ≥ 8A`; it holds for every `B ≥ A`.) So every window `[A, 8A)` with
  `A` large holds a double-regular scale (`exists_doubleRegular4_window`).
* **Tower-2 packing** (`t2DR_packing`, `t2DR_gap`). On #163's mixing sub-annuli
  `t2RM j i = 4^{e_i}` (no change to `t2Step`), `t2DR j i ∈ [e_i, 8 e_i)` is double-regular for
  every `1 ≤ i ≤ j`, eventually in `R`, uniformly in `j ∈ t2T R`, with `t2RM j i ≤ 4^K`,
  `4^{K+4} ≤ t2RM j (i+1)`, `t2Rhi j ^ 8 ≤ 4^K`, `(4^K)^8 ≤ t2Out j ≤ adL R`, and `(4^{K_i})^8 ≤
  4^{K_{i'}}` for `i + 2 ≤ i' ≤ j`. Odd indices `2m + 1`, `m < 2N(R)`, `N(R) = (t2M R - 1)/4 → ∞`,
  all lie in `[1, j]` (`t2DR_index_le`, `tendsto_t2DRN`): two blocks of `N(R)` scales.

## Not done here

The finite-volume transfer (`G_n ≤ G`, `G_n / G → 1` on finite sets), the switching identities and
the `L²` assembly belong to P35-C24a / P35-C24d.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. Relative Harnack from the relative axis gradient -/

section RelHarnack

lemma dr_axis_eq (i : Fin 4) (r : ℕ) : Gc (axisPoint i r) = Gc (axisPoint 0 r) :=
  freePhysTwoPoint_single_eq betaC_four_pos.le i 0 (r : ℤ)

lemma dr_axis_anti {n m : ℕ} (h : n ≤ m) : Gc (axisPoint 0 m) ≤ Gc (axisPoint 0 n) :=
  freePhysTwoPoint_axisPoint_anti betaC_four_pos.le 0 0 h

lemma dr_Gc_nonneg (z : Site 4) : 0 ≤ Gc z := freePhysTwoPoint_nonneg betaC_four_pos.le z

/-- One relative axis step: if `p_i = r ≥ 2`, `|G(p) - G(p + e_i)| ≤ (2/r) G(⌊r/2⌋ e₀)`. -/
lemma gh_step_rel (p : Site 4) (i : Fin 4) {r : ℕ} (hr : 2 ≤ r) (hp : p i = r) :
    |Gc p - Gc (Function.update p i (p i + 1))| ≤ (2 / (r : ℝ)) * Gc (axisPoint 0 (r / 2)) := by
  have h := freePhysTwoPoint_critical_gradient_le (d := 4) (by norm_num) i
    (Function.update p i 0) (by simp) hr
  have e1 : axisPoint i r + Function.update p i 0 = p := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [axisPoint, hp]
    · simp [axisPoint, hk]
  have e2 : axisPoint i (r + 1) + Function.update p i 0 = Function.update p i (p i + 1) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [axisPoint, hp]
    · simp [axisPoint, hk]
  rw [e1, e2, dr_axis_eq] at h
  exact h

/-- A run of `k` axis steps from `p_i ≥ D ≥ 2`: `|G(p) - G(p + k e_i)| ≤ k (2/D) G(⌊D/2⌋ e₀)`. -/
lemma gh_run_rel (p : Site 4) (i : Fin 4) {D : ℕ} (hD : 2 ≤ D) (hp : (D : ℤ) ≤ p i) (k : ℕ) :
    |Gc p - Gc (Function.update p i (p i + k))| ≤
      k * ((2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set q := Function.update p i (p i + k)
    have hq : q i = ((p i + k).toNat : ℕ) := by simp [q]; omega
    have hr : D ≤ (p i + k).toNat := by omega
    have hstep := gh_step_rel q i (hD.trans hr) hq
    have hqq : Function.update q i (q i + 1) =
        Function.update p i (p i + ((k + 1 : ℕ) : ℤ)) := by
      simp only [q, Function.update_idem, Function.update_self]; push_cast; ring_nf
    rw [hqq] at hstep
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hmono : (2 / (((p i + k).toNat : ℕ) : ℝ)) * Gc (axisPoint 0 ((p i + k).toNat / 2)) ≤
        (2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2)) := by
      have h1 : 2 / (((p i + k).toNat : ℕ) : ℝ) ≤ 2 / (D : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hD0 (by exact_mod_cast hr)
      have h2 := dr_axis_anti (Nat.div_le_div_right (c := 2) hr)
      calc (2 / (((p i + k).toNat : ℕ) : ℝ)) * Gc (axisPoint 0 ((p i + k).toNat / 2))
          ≤ (2 / (D : ℝ)) * Gc (axisPoint 0 ((p i + k).toNat / 2)) :=
            mul_le_mul_of_nonneg_right h1 (dr_Gc_nonneg _)
        _ ≤ (2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc |Gc p - Gc (Function.update p i (p i + ((k + 1 : ℕ) : ℤ)))|
        ≤ |Gc p - Gc q| + |Gc q - Gc (Function.update p i (p i + ((k + 1 : ℕ) : ℤ)))| :=
          abs_sub_le _ _ _
      _ ≤ k * ((2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2))) +
            (2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2)) := add_le_add ih (hstep.trans hmono)
      _ = ((k + 1 : ℕ) : ℝ) * ((2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2))) := by push_cast; ring

/-- **Relative Harnack (0 Props).** If `‖z‖_∞ = D` (attained at `i`), `‖z' - z‖_∞ ≤ w`, `2w ≤ D`
and `D - w ≥ 2`, then `|G(z') - G(z)| ≤ (16 w / D) G(⌊(D - w)/2⌋ e₀)`. -/
theorem gc_harnack_rel (z z' : Site 4) (i : Fin 4) {D w : ℕ} (hzi : |z i| = D)
    (hz : ∀ k, |z k| ≤ D) (hzz : ∀ k, |z' k - z k| ≤ w) (hDw : 2 * w ≤ D) (h2 : 2 ≤ D - w) :
    |Gc z' - Gc z| ≤ 16 * w / (D : ℝ) * Gc (axisPoint 0 ((D - w) / 2)) := by
  set a : Site 4 := fun k => |z k|
  have ha : Gc z = Gc a := gh_abs_eq z
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDw' : (D : ℝ) ≤ 2 * ((D - w : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; have : (2 * w : ℝ) ≤ D := by exact_mod_cast hDw
    linarith
  have hDw0 : (0 : ℝ) < ((D - w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - w)
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  set g := Gc (axisPoint 0 ((D - w) / 2)) with hg
  have hg0 : 0 ≤ g := dr_Gc_nonneg _
  -- upper half: `G(z') ≤ G(a) + (16 w / D) g`
  have hup : Gc z' ≤ Gc a + 16 * w / (D : ℝ) * g := by
    set bm : Site 4 := fun k => max (a k - w) 0
    have h1 : Gc z' ≤ Gc bm := bfGc_le_of_abs_le fun k => by
      simp only [bm, a]
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (abs_nonneg _)
      have := hzz k
      have := abs_sub_abs_le_abs_sub (z k) (z' k)
      rw [abs_sub_comm] at this
      linarith
    have hai : a i = D := hzi
    have hbmi : bm i = ((D - w : ℕ) : ℤ) := by
      simp only [bm, hai]; rw [max_eq_left (by omega)]; push_cast [Nat.cast_sub (by omega : w ≤ D)]
      ring
    set p : Site 4 := Function.update bm i (a i)
    have htr := gh_transfer_all p a i
      (fun k hk => by
        simp only [p, Function.update_of_ne hk, bm, a]
        exact max_le (by linarith) (abs_nonneg _))
      (fun k hk => by
        simp only [p, Function.update_of_ne hk, bm, a, hai]
        exact max_le (by linarith [hz k]) (by omega))
    set E := ∑ k ∈ univ.erase i, (a k - p k)
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun k hk => by
      have hk' : k ≠ i := Finset.ne_of_mem_erase hk
      simp only [p, Function.update_of_ne hk', bm, a]
      exact sub_nonneg.mpr (max_le (by linarith) (abs_nonneg _))
    have hE3 : E ≤ 3 * w := gh_sum_erase_le i _ fun k => by
      by_cases hk : k = i
      · subst hk; simp [p]
      · simp only [p, Function.update_of_ne hk, bm]
        have := le_max_left (a k - w) 0
        linarith
    have hupd : Function.update p i (a i + E) =
        Function.update bm i (bm i + ((w + E).toNat : ℕ)) := by
      simp only [p, Function.update_idem]
      congr 1
      rw [hbmi, hai]; push_cast [Nat.cast_sub (by omega : w ≤ D)]; omega
    rw [hupd] at htr
    have hrun := gh_run_rel bm i h2 (le_of_eq hbmi.symm) ((w + E).toNat)
    have hk4 : (((w + E).toNat : ℕ) : ℝ) ≤ 4 * w := by
      have : ((w + E).toNat : ℤ) ≤ 4 * w := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ (((w + E).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : (((w + E).toNat : ℕ) : ℝ) * (2 / ((D - w : ℕ) : ℝ)) ≤ 16 * w / (D : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hDw0 hD0]
      calc (((w + E).toNat : ℕ) : ℝ) * 2 * (D : ℝ) ≤ (4 * w) * 2 * (D : ℝ) := by gcongr
        _ = 8 * w * (D : ℝ) := by ring
        _ ≤ 8 * w * (2 * ((D - w : ℕ) : ℝ)) := by gcongr
        _ = 16 * w * ((D - w : ℕ) : ℝ) := by ring
    have hb : (((w + E).toNat : ℕ) : ℝ) * ((2 / ((D - w : ℕ) : ℝ)) * g) ≤
        16 * w / (D : ℝ) * g := by
      calc (((w + E).toNat : ℕ) : ℝ) * ((2 / ((D - w : ℕ) : ℝ)) * g)
          = ((((w + E).toNat : ℕ) : ℝ) * (2 / ((D - w : ℕ) : ℝ))) * g := by ring
        _ ≤ 16 * w / (D : ℝ) * g := mul_le_mul_of_nonneg_right hc hg0
    have := (abs_le.mp hrun).2
    linarith
  -- lower half: `G(a) - (16 w / D) g ≤ G(z')`
  have hlo : Gc a - 16 * w / (D : ℝ) * g ≤ Gc z' := by
    have hai : a i = D := hzi
    set bp : Site 4 := fun k => a k + w
    have h1 : Gc bp ≤ Gc z' := bfGc_le_of_abs_le fun k => by
      simp only [bp, a]
      rw [abs_of_nonneg (show (0 : ℤ) ≤ |z k| + w by positivity)]
      have := hzz k
      have := abs_sub_abs_le_abs_sub (z' k) (z k)
      linarith
    set p : Site 4 := Function.update a i (a i + w)
    have htr := gh_transfer_all p bp i
      (fun k hk => by simp only [p, Function.update_of_ne hk, bp]; omega)
      (fun k hk => by simp only [p, Function.update_of_ne hk, bp, hai, a]; linarith [hz k])
    have hsum : ∑ k ∈ univ.erase i, (bp k - p k) = 3 * w := by
      rw [Finset.sum_congr rfl fun k hk => by
        rw [show bp k - p k = (w : ℤ) by
          simp only [p, Function.update_of_ne (Finset.ne_of_mem_erase hk), bp]; ring]]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    rw [hsum] at htr
    have hupd : Function.update p i (bp i + 3 * w) =
        Function.update a i (a i + ((4 * w : ℕ) : ℤ)) := by
      simp only [p, Function.update_idem, bp]; push_cast; ring_nf
    rw [hupd] at htr
    have hrun := gh_run_rel a i (by omega) (le_of_eq hai.symm) (4 * w)
    have hgD : Gc (axisPoint 0 (D / 2)) ≤ g := dr_axis_anti (Nat.div_le_div_right (by omega))
    have hb : ((4 * w : ℕ) : ℝ) * ((2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2))) ≤
        16 * w / (D : ℝ) * g := by
      have hG0 := dr_Gc_nonneg (axisPoint 0 (D / 2))
      have h8 : 8 * (w : ℝ) / D ≤ 16 * w / D := div_le_div_of_nonneg_right (by linarith) hD0.le
      calc ((4 * w : ℕ) : ℝ) * ((2 / (D : ℝ)) * Gc (axisPoint 0 (D / 2)))
          = 8 * (w : ℝ) / D * Gc (axisPoint 0 (D / 2)) := by push_cast; ring
        _ ≤ 16 * w / (D : ℝ) * Gc (axisPoint 0 (D / 2)) := mul_le_mul_of_nonneg_right h8 hG0
        _ ≤ 16 * w / (D : ℝ) * g := mul_le_mul_of_nonneg_left hgD (by positivity)
    have := (abs_le.mp hrun).2
    linarith
  rw [ha, abs_le]
  constructor <;> linarith

end RelHarnack

/-! ## B. Double-regular scales -/

section DoubleRegular

/-- The drop ratio `4⁹⁶` of a double-regular run. -/
@[irreducible] def drRatio : ℝ := 4 ^ 96

lemma drRatio_nonneg : (0 : ℝ) ≤ drRatio := by
  norm_num [drRatio]

/-- `a_s ≤ 4⁹⁶ a_{s+1}`. -/
def DrReg (s : ℕ) : Prop := critAxis4 s ≤ drRatio * critAxis4 (s + 1)

noncomputable instance (s : ℕ) : Decidable (DrReg s) := Classical.dec _

/-- `S_K = 1 + ∑_{s ≤ K} 4^{4s} a_s`. -/
noncomputable def drS (K : ℕ) : ℝ :=
  1 + ∑ s ∈ Finset.range (K + 1), (4 : ℝ) ^ (4 * s) * critAxis4 s

/-- `S_K ≤ 256 · 4^{4K} a_K`. -/
def DrSGood (K : ℕ) : Prop := drS K ≤ 256 * (4 : ℝ) ^ (4 * K) * critAxis4 K

noncomputable instance (K : ℕ) : Decidable (DrSGood K) := Classical.dec _

/-- **Double-regular scale:** `K ≥ 2`, the 3-run `a_s ≤ 4⁹⁶ a_{s+1}` (`s = K-1, K, K+1`), and
`S_K ≤ 256 · 4^{4K} a_K`. -/
def DoubleRegular4 (K : ℕ) : Prop :=
  2 ≤ K ∧ DrReg (K - 1) ∧ DrReg K ∧ DrReg (K + 1) ∧ DrSGood K

noncomputable instance (K : ℕ) : Decidable (DoubleRegular4 K) := Classical.dec _

/-- `a_{K-1} ≤ 4²⁸⁸ a_{K+2}` at a double-regular scale. -/
lemma DoubleRegular4.axis_le {K : ℕ} (h : DoubleRegular4 K) :
    critAxis4 (K - 1) ≤ (4 : ℝ) ^ 288 * critAxis4 (K + 2) := by
  obtain ⟨hK, h1, h2, h3, -⟩ := h
  have e : K - 1 + 1 = K := by omega
  have h1' : critAxis4 (K - 1) ≤ drRatio * critAxis4 K := by
    have := h1; rw [DrReg, e] at this; exact this
  have h3' : critAxis4 (K + 1) ≤ drRatio * critAxis4 (K + 2) := h3
  have hr := drRatio_nonneg
  have e2 : (4 : ℝ) ^ 288 = drRatio * (drRatio * drRatio) := by
    rw [drRatio, ← pow_add, ← pow_add]
  rw [e2]
  calc critAxis4 (K - 1) ≤ drRatio * critAxis4 K := h1'
    _ ≤ drRatio * (drRatio * critAxis4 (K + 1)) := mul_le_mul_of_nonneg_left h2 hr
    _ ≤ drRatio * (drRatio * (drRatio * critAxis4 (K + 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3' hr) hr
    _ = drRatio * (drRatio * drRatio) * critAxis4 (K + 2) := by ring

/-- `a_K ≤ 4¹⁹² a_{K+2}` at a double-regular scale. -/
lemma DoubleRegular4.axis_le_two {K : ℕ} (h : DoubleRegular4 K) :
    critAxis4 K ≤ (4 : ℝ) ^ 192 * critAxis4 (K + 2) := by
  obtain ⟨-, -, h2, h3, -⟩ := h
  have h3' : critAxis4 (K + 1) ≤ drRatio * critAxis4 (K + 2) := h3
  have hr := drRatio_nonneg
  have e2 : (4 : ℝ) ^ 192 = drRatio * drRatio := by rw [drRatio, ← pow_add]
  rw [e2]
  calc critAxis4 K ≤ drRatio * critAxis4 (K + 1) := h2
    _ ≤ drRatio * (drRatio * critAxis4 (K + 2)) := mul_le_mul_of_nonneg_left h3' hr
    _ = drRatio * drRatio * critAxis4 (K + 2) := by ring

/-- On `‖z‖_∞ ≤ 2·4^K`: `a_{K+2} ≤ G(z)`. -/
lemma critAxis4_add_two_le {K : ℕ} (z : Site 4) (hz : ∀ k, |z k| ≤ ((2 * 4 ^ K : ℕ) : ℤ)) :
    critAxis4 (K + 2) ≤ Gc z := by
  refine le_trans ?_ (freePhysTwoPoint4_axis_four_le betaC_four_pos.le z hz)
  have e : 4 ^ (K + 2) = 16 * 4 ^ K := by ring
  exact dr_axis_anti (by rw [e]; omega)

/-- **Relative Harnack at a double-regular scale.** For `‖z‖_∞ = D ∈ [4^K, 2·4^K]` (attained at
`i`), `‖z' - z‖_∞ ≤ w` and `2w ≤ D`: `|G(z') - G(z)| ≤ 16 · 4²⁸⁸ (w / 4^K) G(z)`. -/
theorem doubleRegular4_harnack {K : ℕ} (hK : DoubleRegular4 K) (z z' : Site 4) (i : Fin 4)
    {D w : ℕ} (hzi : |z i| = D) (hz : ∀ k, |z k| ≤ D) (hD1 : 4 ^ K ≤ D) (hD2 : D ≤ 2 * 4 ^ K)
    (hzz : ∀ k, |z' k - z k| ≤ w) (hDw : 2 * w ≤ D) :
    |Gc z' - Gc z| ≤ 16 * (4 : ℝ) ^ 288 * (w / (4 : ℝ) ^ K) * Gc z := by
  have hK2 := hK.1
  have h16 : 16 ≤ 4 ^ K :=
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hK2
  have h2 : 2 ≤ D - w := by omega
  have hrel := gc_harnack_rel z z' i hzi hz hzz hDw h2
  have hax : Gc (axisPoint 0 ((D - w) / 2)) ≤ critAxis4 (K - 1) := by
    refine dr_axis_anti ?_
    have e : 4 ^ K = 4 * 4 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hlow : critAxis4 (K + 2) ≤ Gc z :=
    critAxis4_add_two_le z fun k => (hz k).trans (by exact_mod_cast hD2)
  have hGz := dr_Gc_nonneg z
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have h4K : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
  have hc0 : (0 : ℝ) ≤ (4 : ℝ) ^ 288 := by positivity
  have hg : Gc (axisPoint 0 ((D - w) / 2)) ≤ (4 : ℝ) ^ 288 * Gc z :=
    hax.trans (hK.axis_le.trans (mul_le_mul_of_nonneg_left hlow hc0))
  generalize (4 : ℝ) ^ 288 = c at hc0 hg ⊢
  calc |Gc z' - Gc z| ≤ 16 * w / (D : ℝ) * Gc (axisPoint 0 ((D - w) / 2)) := hrel
    _ ≤ 16 * w / (D : ℝ) * (c * Gc z) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ 16 * w / ((4 : ℝ) ^ K) * (c * Gc z) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) h4K (by exact_mod_cast hD1))
          (mul_nonneg hc0 hGz)
    _ = 16 * c * (w / (4 : ℝ) ^ K) * Gc z := by ring

/-- The `supDist` form: for `4^K ≤ ‖v - x‖_∞ ≤ 2·4^K`, `‖v' - v‖_∞ ≤ w` and `2w ≤ ‖v - x‖_∞`,
`|G(v' - x) - G(v - x)| ≤ 16 · 4²⁸⁸ (w / 4^K) G(v - x)`. -/
theorem doubleRegular4_harnack_supDist {K : ℕ} (hK : DoubleRegular4 K) {x v v' : Site 4}
    {w : ℕ} (h1 : 4 ^ K ≤ supDist x v) (h2 : supDist x v ≤ 2 * 4 ^ K) (hv : supDist v v' ≤ w)
    (hw : 2 * w ≤ supDist x v) :
    |Gc (v' - x) - Gc (v - x)| ≤ 16 * (4 : ℝ) ^ 288 * (w / (4 : ℝ) ^ K) * Gc (v - x) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (v k - x k).natAbs
  have hzi : |(v - x) i| = (supDist x v : ℤ) := by
    rw [Pi.sub_apply, Int.abs_eq_natAbs, supDist, hi]
  have hz : ∀ k, |(v - x) k| ≤ (supDist x v : ℤ) := fun k => by
    rw [Pi.sub_apply, Int.abs_eq_natAbs]
    exact_mod_cast bf_natAbs_sub_le_supDist x v k
  have hzz : ∀ k, |(v' - x) k - (v - x) k| ≤ (w : ℤ) := fun k => by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right, Int.abs_eq_natAbs]
    exact_mod_cast (bf_natAbs_sub_le_supDist v v' k).trans hv
  exact doubleRegular4_harnack hK (v - x) (v' - x) i hzi hz h1 h2 hzz hw

/-- `(2 · 4^{s+1} + 1)^4 ≤ 20736 · 4^{4s}`, every `s`. -/
lemma card_box_four_pow_succ_le (s : ℕ) : (2 * 4 ^ (s + 1) + 1) ^ 4 ≤ 20736 * 4 ^ (4 * s) := by
  have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have h : 2 * 4 ^ (s + 1) + 1 ≤ 12 * 4 ^ s := by rw [pow_succ]; omega
  calc (2 * 4 ^ (s + 1) + 1) ^ 4 ≤ (12 * 4 ^ s) ^ 4 := Nat.pow_le_pow_left h 4
    _ = 20736 * 4 ^ (4 * s) := by ring

/-- One shell: `∑_{‖y‖ ≤ 4^{s+1}} G ≤ ∑_{‖y‖ ≤ 4^s} G + 20736 · 4^{4s} a_s`. -/
lemma box_sum_step (s : ℕ) :
    ∑ y ∈ boxFinset 4 (4 ^ (s + 1)), Gc y ≤
      ∑ y ∈ boxFinset 4 (4 ^ s), Gc y + 20736 * (4 : ℝ) ^ (4 * s) * critAxis4 s := by
  have hsub : boxFinset 4 (4 ^ s) ⊆ boxFinset 4 (4 ^ (s + 1)) := fun y hy => by
    rw [mem_boxFinset, mem_box] at hy ⊢
    intro k; exact (hy k).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
  rw [← Finset.sum_sdiff hsub]
  have hout : ∀ y ∈ boxFinset 4 (4 ^ (s + 1)) \ boxFinset 4 (4 ^ s), Gc y ≤ critAxis4 s := by
    intro y hy
    rw [Finset.mem_sdiff, mem_boxFinset, mem_boxFinset, mem_box, mem_box] at hy
    obtain ⟨-, hy⟩ := hy
    push Not at hy
    obtain ⟨k, hk⟩ := hy
    have hk' : ((4 ^ s : ℕ) : ℤ) ≤ |y k| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hk.le
    exact freePhysTwoPoint_le_axis_of_coord betaC_four_pos.le y k hk' 0
  have h1 := Finset.sum_le_card_nsmul _ _ _ hout
  have hcard : ((boxFinset 4 (4 ^ (s + 1)) \ boxFinset 4 (4 ^ s)).card : ℝ) ≤
      20736 * (4 : ℝ) ^ (4 * s) := by
    have := (Finset.card_le_card (Finset.sdiff_subset (s := boxFinset 4 (4 ^ (s + 1)))
      (t := boxFinset 4 (4 ^ s)))).trans
      ((boxFinset_card 4 (4 ^ (s + 1))).le.trans (card_box_four_pow_succ_le s))
    exact_mod_cast this
  have ha := (critAxis4_pos s).le
  rw [nsmul_eq_mul] at h1
  have h2 : ((boxFinset 4 (4 ^ (s + 1)) \ boxFinset 4 (4 ^ s)).card : ℝ) * critAxis4 s ≤
      20736 * (4 : ℝ) ^ (4 * s) * critAxis4 s := mul_le_mul_of_nonneg_right hcard ha
  linarith

/-- **Box sum by scales:** `∑_{‖y‖_∞ ≤ 4^{K+1}} G(y) ≤ 20736 S_K`, every `K`. -/
theorem box_sum_le_drS (K : ℕ) : ∑ y ∈ boxFinset 4 (4 ^ (K + 1)), Gc y ≤ 20736 * drS K := by
  have hbase : ∑ y ∈ boxFinset 4 (4 ^ 0), Gc y ≤ 81 := by
    have h := Finset.sum_le_card_nsmul (boxFinset 4 (4 ^ 0)) (fun y => Gc y) 1
      fun y _ => freePhysTwoPoint_le_one betaC_four_pos.le y
    rw [boxFinset_card] at h
    norm_num at h ⊢
    exact h
  have key : ∀ K, ∑ y ∈ boxFinset 4 (4 ^ (K + 1)), Gc y ≤
      81 + 20736 * ∑ s ∈ Finset.range (K + 1), (4 : ℝ) ^ (4 * s) * critAxis4 s := by
    intro K
    induction K with
    | zero =>
      have := box_sum_step 0
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      linarith
    | succ K ih =>
      have := box_sum_step (K + 1)
      rw [Finset.sum_range_succ]
      linarith
  have := key K
  unfold drS
  linarith

/-- The uniform diagonal constant `C_diag = 20736 · 256 · 4¹⁹²`. -/
@[irreducible] def drCdiag : ℝ := 20736 * 256 * 4 ^ 192

/-- **Uniform diagonal ratio at a double-regular scale:** for `‖z‖_∞ ≤ 2·4^K`,
`∑_{‖y‖_∞ ≤ 4^{K+1}} G(y) ≤ C_diag · 4^{4K} · G(z)`. -/
theorem doubleRegular4_box_sum_le {K : ℕ} (hK : DoubleRegular4 K) (z : Site 4)
    (hz : ∀ k, |z k| ≤ ((2 * 4 ^ K : ℕ) : ℤ)) :
    ∑ y ∈ boxFinset 4 (4 ^ (K + 1)), Gc y ≤ drCdiag * (4 : ℝ) ^ (4 * K) * Gc z := by
  have h1 := box_sum_le_drS K
  have h2 : drS K ≤ 256 * (4 : ℝ) ^ (4 * K) * critAxis4 K := hK.2.2.2.2
  have h3 := hK.axis_le_two
  have h4 := critAxis4_add_two_le z hz
  have h44 : (0 : ℝ) ≤ (4 : ℝ) ^ (4 * K) := by positivity
  calc ∑ y ∈ boxFinset 4 (4 ^ (K + 1)), Gc y ≤ 20736 * drS K := h1
    _ ≤ 20736 * (256 * (4 : ℝ) ^ (4 * K) * critAxis4 K) := by linarith
    _ ≤ 20736 * (256 * (4 : ℝ) ^ (4 * K) * ((4 : ℝ) ^ 192 * critAxis4 (K + 2))) := by
        gcongr
    _ ≤ 20736 * (256 * (4 : ℝ) ^ (4 * K) * ((4 : ℝ) ^ 192 * Gc z)) := by gcongr
    _ = drCdiag * (4 : ℝ) ^ (4 * K) * Gc z := by unfold drCdiag; ring

end DoubleRegular

/-! ## C. Log-free density of double-regular scales -/

section Density

/-- Scales `s ∈ [A, B)` with `a_s > 4⁹⁶ a_{s+1}`. -/
noncomputable def drIrr (A B : ℕ) : Finset ℕ := (Finset.Ico A B).filter fun s => ¬ DrReg s

/-- Scales `K ∈ [A, B)` with `S_K ≤ 256 · 4^{4K} a_K`. -/
noncomputable def drSOk (A B : ℕ) : Finset ℕ := (Finset.Ico A B).filter fun K => DrSGood K

/-- Scales `K ∈ [A, B)` with `S_K > 256 · 4^{4K} a_K`. -/
noncomputable def drSBad (A B : ℕ) : Finset ℕ := (Finset.Ico A B).filter fun K => ¬ DrSGood K

/-- The double-regular scales in `[A, B)`. -/
noncomputable def drScales (A B : ℕ) : Finset ℕ :=
  (Finset.Ico A B).filter fun K => DoubleRegular4 K

lemma Ico_add_succ_eq_insert (A n : ℕ) :
    Finset.Ico A (A + n + 1) = insert (A + n) (Finset.Ico A (A + n)) :=
  Nat.Ico_succ_right_eq_insert_Ico (by omega)

/-- Telescoping: every scale with `a_s > 4⁹⁶ a_{s+1}` costs a factor `4⁹⁶`. -/
lemma critAxis4_mul_drRatio_pow_le (A n : ℕ) :
    critAxis4 (A + n) * drRatio ^ (drIrr A (A + n)).card ≤ critAxis4 A := by
  induction n with
  | zero => simp [drIrr]
  | succ n ih =>
    have hR := drRatio_nonneg
    have hpow0 : (0 : ℝ) ≤ drRatio ^ (drIrr A (A + n)).card := pow_nonneg hR _
    have hset : drIrr A (A + (n + 1)) =
        if DrReg (A + n) then drIrr A (A + n) else insert (A + n) (drIrr A (A + n)) := by
      rw [show A + (n + 1) = A + n + 1 by ring, drIrr, Ico_add_succ_eq_insert,
        Finset.filter_insert]
      by_cases h : DrReg (A + n)
      · simp [h, drIrr]
      · simp [h, drIrr]
    have hsucc : critAxis4 (A + (n + 1)) ≤ critAxis4 (A + n) := critAxis4_succ_le (A + n)
    rw [hset]
    by_cases h : DrReg (A + n)
    · rw [ite_eq_left h]
      exact le_trans (mul_le_mul_of_nonneg_right hsucc hpow0) ih
    · rw [ite_eq_right h]
      have hnot : A + n ∉ drIrr A (A + n) := by simp [drIrr]
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      unfold DrReg at h
      have hlt : drRatio * critAxis4 (A + n + 1) < critAxis4 (A + n) := lt_of_not_ge h
      calc critAxis4 (A + (n + 1)) * (drRatio ^ (drIrr A (A + n)).card * drRatio)
          = (drRatio * critAxis4 (A + n + 1)) * drRatio ^ (drIrr A (A + n)).card := by
            rw [show A + (n + 1) = A + n + 1 by omega]; ring
        _ ≤ critAxis4 (A + n) * drRatio ^ (drIrr A (A + n)).card :=
            mul_le_mul_of_nonneg_right hlt.le hpow0
        _ ≤ critAxis4 A := ih

/-- **Few scales with a `4⁹⁶` drop:** `96 · #drIrr[A, B) + 2A ≤ 3B + t`. -/
theorem drIrr_card_le : ∃ t : ℕ, ∀ A B : ℕ, A ≤ B → 96 * (drIrr A B).card + 2 * A ≤ 3 * B + t := by
  obtain ⟨C, hC, hup⟩ := critAxis4_le_exists
  have hc := criticalAxisConst_pos (d := 4) (by norm_num)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (C / criticalAxisConst 4) (by norm_num : (1 : ℝ) < 4)
  refine ⟨t, fun A B hAB => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hAB
  set N := (drIrr A (A + n)).card
  have h1 := critAxis4_mul_drRatio_pow_le A n
  have hlo := critAxis4_ge (A + n)
  have hhi := hup A
  have hkey : criticalAxisConst 4 * (4 : ℝ) ^ (96 * N + 2 * A) ≤
      C * (4 : ℝ) ^ (3 * (A + n)) := by
    have hR : drRatio ^ N = (4 : ℝ) ^ (96 * N) := by rw [drRatio, ← pow_mul]
    have h4B : (0 : ℝ) < ((4 : ℝ) ^ (A + n)) ^ 3 := by positivity
    have h4A : (0 : ℝ) < ((4 : ℝ) ^ A) ^ 2 := by positivity
    have hchain : criticalAxisConst 4 / ((4 : ℝ) ^ (A + n)) ^ 3 * (4 : ℝ) ^ (96 * N) ≤
        C / ((4 : ℝ) ^ A) ^ 2 := by
      rw [← hR]
      exact le_trans (mul_le_mul_of_nonneg_right hlo (pow_nonneg drRatio_nonneg _))
        (h1.trans hhi)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h4B h4A] at hchain
    have e1 : ((4 : ℝ) ^ A) ^ 2 = (4 : ℝ) ^ (2 * A) := by rw [← pow_mul, mul_comm]
    have e2 : ((4 : ℝ) ^ (A + n)) ^ 3 = (4 : ℝ) ^ (3 * (A + n)) := by rw [← pow_mul, mul_comm]
    rw [e1, e2] at hchain
    calc criticalAxisConst 4 * (4 : ℝ) ^ (96 * N + 2 * A)
        = criticalAxisConst 4 * (4 : ℝ) ^ (96 * N) * (4 : ℝ) ^ (2 * A) := by rw [pow_add]; ring
      _ ≤ C * (4 : ℝ) ^ (3 * (A + n)) := hchain
  have hfin : (4 : ℝ) ^ (96 * N + 2 * A) < (4 : ℝ) ^ (3 * (A + n) + t) := by
    rw [pow_add (4 : ℝ) (3 * (A + n)) t]
    have := (div_lt_iff₀ hc).mp ht
    have h3 : (0 : ℝ) < (4 : ℝ) ^ (3 * (A + n)) := by positivity
    calc (4 : ℝ) ^ (96 * N + 2 * A) ≤ C * (4 : ℝ) ^ (3 * (A + n)) / criticalAxisConst 4 := by
          rw [le_div_iff₀ hc]; linarith
      _ < (4 : ℝ) ^ t * criticalAxisConst 4 * (4 : ℝ) ^ (3 * (A + n)) / criticalAxisConst 4 := by
          gcongr
      _ = (4 : ℝ) ^ (3 * (A + n)) * (4 : ℝ) ^ t := by field_simp
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp hfin
  omega

lemma drS_succ (K : ℕ) : drS (K + 1) = drS K + (4 : ℝ) ^ (4 * (K + 1)) * critAxis4 (K + 1) := by
  unfold drS; rw [Finset.sum_range_succ]; ring

lemma drS_term_le (K : ℕ) : (4 : ℝ) ^ (4 * K) * critAxis4 K ≤ drS K := by
  unfold drS
  have h := Finset.single_le_sum (f := fun s => (4 : ℝ) ^ (4 * s) * critAxis4 s)
    (fun s _ => mul_nonneg (by positivity) (critAxis4_pos s).le)
    (Finset.self_mem_range_succ K)
  linarith

lemma one_le_drS (K : ℕ) : 1 ≤ drS K := by
  unfold drS
  have : 0 ≤ ∑ s ∈ Finset.range (K + 1), (4 : ℝ) ^ (4 * s) * critAxis4 s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (critAxis4_pos s).le
  linarith

/-- `S_{K+1} ≤ 257 S_K` always. -/
lemma drS_succ_le (K : ℕ) : drS (K + 1) ≤ 257 * drS K := by
  have h1 := drS_succ K
  have h2 := drS_term_le K
  have h3 : critAxis4 (K + 1) ≤ critAxis4 K := critAxis4_succ_le K
  have h4 : (4 : ℝ) ^ (4 * (K + 1)) * critAxis4 (K + 1) ≤
      256 * ((4 : ℝ) ^ (4 * K) * critAxis4 K) := by
    have e : (4 : ℝ) ^ (4 * (K + 1)) = 256 * (4 : ℝ) ^ (4 * K) := by ring
    rw [e]
    have : (0 : ℝ) ≤ 256 * (4 : ℝ) ^ (4 * K) := by positivity
    nlinarith
  linarith

/-- At a scale with `S_{K+1} > 256 · 4^{4(K+1)} a_{K+1}`: `255 S_{K+1} ≤ 256 S_K`. -/
lemma drS_succ_le_of_bad {K : ℕ} (h : ¬ DrSGood (K + 1)) : 255 * drS (K + 1) ≤ 256 * drS K := by
  have h1 := drS_succ K
  have h2 : 256 * (4 : ℝ) ^ (4 * (K + 1)) * critAxis4 (K + 1) < drS (K + 1) := lt_of_not_ge h
  linarith

/-- `(256/255)^h ≤ 4^{⌊h/255⌋ + 1}`. -/
lemma q_pow_le_four_pow (h : ℕ) : ((256 : ℝ) / 255) ^ h ≤ 4 ^ (h / 255 + 1) := by
  have hq1 : (1 : ℝ) ≤ 256 / 255 := by norm_num
  have h255 : ((256 : ℝ) / 255) ^ 255 ≤ 4 := by norm_num
  have hrem : ((256 : ℝ) / 255) ^ (h % 255) ≤ 4 :=
    (pow_le_pow_right₀ hq1 (Nat.mod_lt h (by norm_num)).le).trans h255
  calc ((256 : ℝ) / 255) ^ h = ((256 : ℝ) / 255) ^ (255 * (h / 255) + h % 255) := by
        rw [Nat.div_add_mod]
    _ = (((256 : ℝ) / 255) ^ 255) ^ (h / 255) * ((256 : ℝ) / 255) ^ (h % 255) := by
        rw [pow_add, pow_mul]
    _ ≤ (4 : ℝ) ^ (h / 255) * 4 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h255 _) hrem (by positivity)
          (by positivity)
    _ = 4 ^ (h / 255 + 1) := by rw [pow_succ]

/-- Telescoping of `S`: `S_{A+n} ≤ 257^g (256/255)^h S_A` with `g`, `h` the good and bad counts
on `[A+1, A+n+1)`. -/
lemma drS_tele (A n : ℕ) :
    drS (A + n) ≤ (257 : ℝ) ^ (drSOk (A + 1) (A + 1 + n)).card *
      ((256 : ℝ) / 255) ^ (drSBad (A + 1) (A + 1 + n)).card * drS A := by
  induction n with
  | zero => simp [drSOk, drSBad]
  | succ n ih =>
    have hins := Ico_add_succ_eq_insert (A + 1) n
    rw [show A + 1 + (n + 1) = A + 1 + n + 1 by ring, show A + (n + 1) = A + n + 1 by ring]
    have hS0 : 0 ≤ drS (A + n) := zero_le_one.trans (one_le_drS _)
    have hg0 : (0 : ℝ) ≤ (257 : ℝ) ^ (drSOk (A + 1) (A + 1 + n)).card := by positivity
    have hh0 : (0 : ℝ) ≤ ((256 : ℝ) / 255) ^ (drSBad (A + 1) (A + 1 + n)).card := by positivity
    have hnot1 : A + 1 + n ∉ drSOk (A + 1) (A + 1 + n) := by simp [drSOk]
    have hnot2 : A + 1 + n ∉ drSBad (A + 1) (A + 1 + n) := by simp [drSBad]
    have e : A + n + 1 = A + 1 + n := by ring
    by_cases hg : DrSGood (A + 1 + n)
    · have h1 : drSOk (A + 1) (A + 1 + n + 1) = insert (A + 1 + n) (drSOk (A + 1) (A + 1 + n)) := by
        rw [drSOk, hins, Finset.filter_insert, ite_eq_left hg]; rfl
      have h2 : drSBad (A + 1) (A + 1 + n + 1) = drSBad (A + 1) (A + 1 + n) := by
        rw [drSBad, hins, Finset.filter_insert, ite_eq_right (not_not.mpr hg)]; rfl
      rw [h1, h2, Finset.card_insert_of_notMem hnot1, pow_succ]
      calc drS (A + n + 1) ≤ 257 * drS (A + n) := drS_succ_le _
        _ ≤ 257 * ((257 : ℝ) ^ (drSOk (A + 1) (A + 1 + n)).card *
              ((256 : ℝ) / 255) ^ (drSBad (A + 1) (A + 1 + n)).card * drS A) := by linarith
        _ = _ := by ring
    · have h1 : drSOk (A + 1) (A + 1 + n + 1) = drSOk (A + 1) (A + 1 + n) := by
        rw [drSOk, hins, Finset.filter_insert, ite_eq_right hg]; rfl
      have h2 : drSBad (A + 1) (A + 1 + n + 1) =
          insert (A + 1 + n) (drSBad (A + 1) (A + 1 + n)) := by
        rw [drSBad, hins, Finset.filter_insert, ite_eq_left hg]; rfl
      rw [h1, h2, Finset.card_insert_of_notMem hnot2, pow_succ]
      have hb := drS_succ_le_of_bad (K := A + n) (by rw [e]; exact hg)
      calc drS (A + n + 1) ≤ (256 / 255) * drS (A + n) := by linarith
        _ ≤ (256 / 255) * ((257 : ℝ) ^ (drSOk (A + 1) (A + 1 + n)).card *
              ((256 : ℝ) / 255) ^ (drSBad (A + 1) (A + 1 + n)).card * drS A) := by
            have := ih; gcongr
        _ = _ := by ring

lemma sum_range_sixteen_le (n : ℕ) : ∑ s ∈ Finset.range n, (16 : ℝ) ^ s ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) ≤ 16 ^ n := by positivity
    linarith

/-- Upper bound `S_A ≤ (1 + C) 16^{A+1}` (`C` the IR constant of `critAxis4_le_exists`). -/
lemma drS_le {C : ℝ} (hC : 0 < C) (hup : ∀ k : ℕ, critAxis4 k ≤ C / ((4 : ℝ) ^ k) ^ 2) (A : ℕ) :
    drS A ≤ (1 + C) * (16 : ℝ) ^ (A + 1) := by
  have hterm : ∀ s, (4 : ℝ) ^ (4 * s) * critAxis4 s ≤ C * 16 ^ s := fun s => by
    have h := hup s
    have h4 : (0 : ℝ) < ((4 : ℝ) ^ s) ^ 2 := by positivity
    have e : (4 : ℝ) ^ (4 * s) = (16 : ℝ) ^ s * ((4 : ℝ) ^ s) ^ 2 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    rw [e]
    calc (16 : ℝ) ^ s * ((4 : ℝ) ^ s) ^ 2 * critAxis4 s
        ≤ (16 : ℝ) ^ s * ((4 : ℝ) ^ s) ^ 2 * (C / ((4 : ℝ) ^ s) ^ 2) := by gcongr
      _ = C * 16 ^ s := by field_simp
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.range (A + 1)) => hterm s
  rw [← Finset.mul_sum] at hsum
  have hg := sum_range_sixteen_le (A + 1)
  have h16 : (1 : ℝ) ≤ 16 ^ (A + 1) := one_le_pow₀ (by norm_num)
  unfold drS
  nlinarith

/-- Lower bound `c · 4^K ≤ S_K`. -/
lemma drS_ge (K : ℕ) : criticalAxisConst 4 * (4 : ℝ) ^ K ≤ drS K := by
  refine le_trans ?_ (drS_term_le K)
  have h := critAxis4_ge K
  have h4 : (0 : ℝ) < ((4 : ℝ) ^ K) ^ 3 := by positivity
  calc criticalAxisConst 4 * (4 : ℝ) ^ K
      = (4 : ℝ) ^ (4 * K) * (criticalAxisConst 4 / ((4 : ℝ) ^ K) ^ 3) := by
        field_simp; ring
    _ ≤ (4 : ℝ) ^ (4 * K) * critAxis4 K := by gcongr

/-- Every good-`S` scale is double-regular unless one of its three run scales has a `4⁹⁶`
drop: `#drSOk[A'+1, B) ≤ #drScales[A'+1, B) + 3 #drIrr[A', B+1)`. -/
lemma drSOk_card_le {A' B : ℕ} (hA : 1 ≤ A') :
    (drSOk (A' + 1) B).card ≤ (drScales (A' + 1) B).card + 3 * (drIrr A' (B + 1)).card := by
  set I := drIrr A' (B + 1)
  have hsub : drSOk (A' + 1) B ⊆
      drScales (A' + 1) B ∪ (I.image (· + 1) ∪ (I ∪ I.image (· - 1))) := by
    intro K hK
    simp only [drSOk, Finset.mem_filter, Finset.mem_Ico] at hK
    obtain ⟨⟨h1, h2⟩, hg⟩ := hK
    by_cases hdr : DoubleRegular4 K
    · refine Finset.mem_union_left _ ?_
      simp only [drScales, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨h1, h2⟩, hdr⟩
    · refine Finset.mem_union_right _ ?_
      by_cases r1 : DrReg (K - 1)
      · by_cases r2 : DrReg K
        · have r3 : ¬ DrReg (K + 1) := fun r3 => hdr ⟨by omega, r1, r2, r3, hg⟩
          refine Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨K + 1, ?_, by omega⟩))
          simp only [I, drIrr, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, r3⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [I, drIrr, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, r2⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨K - 1, ?_, by omega⟩)
        simp only [I, drIrr, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, r1⟩
  have h0 := Finset.card_le_card hsub
  have h1 := Finset.card_union_le (drScales (A' + 1) B) (I.image (· + 1) ∪ (I ∪ I.image (· - 1)))
  have h2 := Finset.card_union_le (I.image (· + 1)) (I ∪ I.image (· - 1))
  have h3 := Finset.card_union_le I (I.image (· - 1))
  have h4 := Finset.card_image_le (s := I) (f := (· + 1))
  have h5 := Finset.card_image_le (s := I) (f := (· - 1))
  omega

/-- **Log-free density of double-regular scales.** There are `t₁, t₂` such that for all
`2 ≤ A ≤ B`: `4303 B ≤ 40800 #DR[A, B) + 13738 A + 8160 (t₁ + 1) + 1275 t₂ + 81600`. -/
theorem doubleRegular4_density :
    ∃ t₁ t₂ : ℕ, ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      4303 * B ≤ 40800 * (drScales A B).card + 13738 * A + 8160 * (t₁ + 1) + 1275 * t₂ + 81600 := by
  obtain ⟨t₂, ht₂⟩ := drIrr_card_le
  obtain ⟨C, hC, hup⟩ := critAxis4_le_exists
  have hc := criticalAxisConst_pos (d := 4) (by norm_num)
  obtain ⟨t₁, ht₁⟩ := pow_unbounded_of_one_lt ((1 + C) / criticalAxisConst 4)
    (by norm_num : (1 : ℝ) < 4)
  refine ⟨t₁, t₂, fun A B hA hAB => ?_⟩
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, B = A' + 1 + n := ⟨B - (A' + 1), by omega⟩
  set g := (drSOk (A' + 1) (A' + 1 + n)).card with hgdef
  set h := (drSBad (A' + 1) (A' + 1 + n)).card with hhdef
  have hgh : g + h = n := by
    rw [hgdef, hhdef, drSOk, drSBad, Finset.card_filter_add_card_filter_not,
      Nat.card_Ico]
    omega
  -- the exponent inequality
  have hexp : A' + n ≤ 5 * g + (h / 255 + 1) + t₁ + 2 * (A' + 1) := by
    have htele := drS_tele A' n
    have hlow := drS_ge (A' + n)
    have hupS := drS_le hC hup A'
    have hq := q_pow_le_four_pow h
    have h257 : (257 : ℝ) ^ g ≤ (4 : ℝ) ^ (5 * g) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) g
    have h16 : (16 : ℝ) ^ (A' + 1) = (4 : ℝ) ^ (2 * (A' + 1)) := by
      rw [pow_mul]; norm_num
    have hS0 : 0 ≤ drS A' := zero_le_one.trans (one_le_drS _)
    have hct : 1 + C ≤ criticalAxisConst 4 * (4 : ℝ) ^ t₁ := by
      have := (div_lt_iff₀ hc).mp ht₁; linarith
    have hchain : criticalAxisConst 4 * (4 : ℝ) ^ (A' + n) ≤
        criticalAxisConst 4 * (4 : ℝ) ^ (5 * g + (h / 255 + 1) + t₁ + 2 * (A' + 1)) := by
      calc criticalAxisConst 4 * (4 : ℝ) ^ (A' + n) ≤ drS (A' + n) := hlow
        _ ≤ (257 : ℝ) ^ g * ((256 : ℝ) / 255) ^ h * drS A' := htele
        _ ≤ (4 : ℝ) ^ (5 * g) * (4 : ℝ) ^ (h / 255 + 1) * ((1 + C) * (16 : ℝ) ^ (A' + 1)) :=
            mul_le_mul (mul_le_mul h257 hq (by positivity) (by positivity)) hupS hS0
              (by positivity)
        _ ≤ (4 : ℝ) ^ (5 * g) * (4 : ℝ) ^ (h / 255 + 1) *
              ((criticalAxisConst 4 * (4 : ℝ) ^ t₁) * (16 : ℝ) ^ (A' + 1)) := by gcongr
        _ = criticalAxisConst 4 * (4 : ℝ) ^ (5 * g + (h / 255 + 1) + t₁ + 2 * (A' + 1)) := by
            rw [h16, pow_add, pow_add, pow_add]; ring
    have := le_of_mul_le_mul_left hchain hc
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp this
  have hdiv : h / 255 * 255 ≤ h := Nat.div_mul_le_self h 255
  have hok := drSOk_card_le (A' := A') (B := A' + 1 + n) (by omega)
  have hirr := ht₂ A' (A' + 1 + n + 1) (by omega)
  rw [← hgdef] at hok
  omega

/-- **Every window `[A, 8A)` with `A` large holds a double-regular scale.** -/
theorem exists_doubleRegular4_window :
    ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → ∃ K, A ≤ K ∧ K < 8 * A ∧ DoubleRegular4 K := by
  obtain ⟨t₁, t₂, h⟩ := doubleRegular4_density
  refine ⟨8160 * (t₁ + 1) + 1275 * t₂ + 81600 + 2, fun A hA => ?_⟩
  have := h A (8 * A) (by omega) (by omega)
  have hpos : 0 < (drScales A (8 * A)).card := by omega
  obtain ⟨K, hK⟩ := Finset.card_pos.1 hpos
  simp only [drScales, Finset.mem_filter, Finset.mem_Ico] at hK
  exact ⟨K, hK.1.1, hK.1.2, hK.2⟩

end Density

/-! ## D. Packing into tower 2 -/

section Packing

open Classical in
/-- A double-regular scale in `[A, 8A)` when there is one (the least), else `A`. -/
noncomputable def drPick (A : ℕ) : ℕ :=
  if h : ∃ K, A ≤ K ∧ K < 8 * A ∧ DoubleRegular4 K then Nat.find h else A

lemma drPick_spec {A : ℕ} (h : ∃ K, A ≤ K ∧ K < 8 * A ∧ DoubleRegular4 K) :
    A ≤ drPick A ∧ drPick A < 8 * A ∧ DoubleRegular4 (drPick A) := by
  rw [drPick, dite_eq_left h]; exact Nat.find_spec h

/-- Exponents of #163's mixing sub-annuli: `t2RM j i = 4^{t2ME j i}` for `i ≤ j + 2`. -/
noncomputable def t2ME (j i : ℕ) : ℕ := t2Ch (t2H (t2A j) j) i

lemma t2RM_eq_pow {j i : ℕ} (hi : i ≤ j + 2) : t2RM j i = 4 ^ t2ME j i := by
  refine min_eq_left ?_
  unfold t2Out t2O
  exact four_pow_le_four_pow (t2Ch_mono _ hi)

lemma t2ME_succ_ge (j i : ℕ) : 8 * t2ME j i + 4 ≤ t2ME j (i + 1) :=
  t2Step_ge (t2Ch (t2H (t2A j) j) i)

lemma t2ME_mono (j : ℕ) : Monotone (t2ME j) := t2Ch_mono _

lemma t2ME_ge (j i : ℕ) : j + 2 ≤ t2ME j i := by
  obtain ⟨hA, hW, hB, hH, -, -⟩ := t2_facts j
  have h0 := le_t2A j
  have h1 := le_t2Ch (t2H (t2A j) j) i
  unfold t2ME
  omega

/-- The double-regular scale chosen in the `i`-th mixing sub-annulus of block `j`. -/
noncomputable def t2DR (j i : ℕ) : ℕ := drPick (t2ME j i)

lemma t2DR_spec {A₀ : ℕ} (hA₀ : ∀ A, A₀ ≤ A → ∃ K, A ≤ K ∧ K < 8 * A ∧ DoubleRegular4 K)
    {j i : ℕ} (h : A₀ ≤ t2ME j i) :
    t2ME j i ≤ t2DR j i ∧ t2DR j i < 8 * t2ME j i ∧ DoubleRegular4 (t2DR j i) :=
  drPick_spec (hA₀ _ h)

/-- **Packing into tower 2 (0 Props, no `t2Step` change).** Eventually in `R`, for `j ∈ t2T R` and
every `1 ≤ i ≤ j`, `K = t2DR j i` is double-regular, its scales `[4^K, 4^{K+4}]` sit in the
sub-annulus `[t2RM j i, t2RM j (i+1)]`, `t2Rhi j ^ 8 ≤ 4^K`, and `(4^K)^8 ≤ t2Out j ≤ adL R`. -/
theorem t2DR_packing : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i, 1 ≤ i → i ≤ j →
    DoubleRegular4 (t2DR j i) ∧ t2RM j i ≤ 4 ^ t2DR j i ∧
      4 ^ (t2DR j i + 4) ≤ t2RM j (i + 1) ∧ t2Rhi j ^ 8 ≤ 4 ^ t2DR j i ∧
      (4 ^ t2DR j i) ^ 8 ≤ t2Out j ∧ (4 ^ t2DR j i) ^ 8 ≤ adL R := by
  obtain ⟨A₀, hA₀⟩ := exists_doubleRegular4_window
  filter_upwards [tendsto_t2J_half.eventually_ge_atTop A₀] with R hR j hj i hi1 hij
  have hjge := t2T_ge hj
  have hge := t2ME_ge j i
  obtain ⟨hK1, hK2, hDR⟩ := t2DR_spec hA₀ (j := j) (i := i) (by omega)
  have s0 : 8 * t2ME j 0 + 4 ≤ t2ME j 1 := t2ME_succ_ge j 0
  have s1 := t2ME_succ_ge j i
  have s2 : 8 * t2ME j (i + 1) + 4 ≤ t2ME j (i + 2) := t2ME_succ_ge j (i + 1)
  have m1 := t2ME_mono j (show 1 ≤ i from hi1)
  have m2 := t2ME_mono j (show i + 2 ≤ j + 2 by omega)
  have hout : (4 ^ t2DR j i) ^ 8 ≤ t2Out j := by
    rw [← pow_mul]
    exact four_pow_le_four_pow (by unfold t2O; change _ ≤ t2ME j (j + 2); omega)
  refine ⟨hDR, ?_, ?_, ?_, hout, hout.trans (t2Out_le_adL hj)⟩
  · rw [t2RM_eq_pow (by omega)]; exact four_pow_le_four_pow hK1
  · rw [t2RM_eq_pow (by omega)]; exact four_pow_le_four_pow (by omega)
  · unfold t2Rhi; rw [← pow_mul]
    exact four_pow_le_four_pow (by change t2ME j 0 * 8 ≤ _; omega)

/-- **Gaps between used scales:** for `1 ≤ i`, `i + 2 ≤ i' ≤ j`, `8 K_i ≤ K_{i'}`, so
`(4^{K_i})^8 ≤ 4^{K_{i'}}`. -/
theorem t2DR_gap : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i i', 1 ≤ i → i + 2 ≤ i' → i' ≤ j →
    8 * t2DR j i ≤ t2DR j i' ∧ (4 ^ t2DR j i) ^ 8 ≤ 4 ^ t2DR j i' := by
  obtain ⟨A₀, hA₀⟩ := exists_doubleRegular4_window
  filter_upwards [tendsto_t2J_half.eventually_ge_atTop A₀] with R hR j hj i i' hi1 hii' hi'j
  have hjge := t2T_ge hj
  obtain ⟨hK1, hK2, -⟩ := t2DR_spec hA₀ (j := j) (i := i) (by have := t2ME_ge j i; omega)
  obtain ⟨hK1', -, -⟩ := t2DR_spec hA₀ (j := j) (i := i') (by have := t2ME_ge j i'; omega)
  have s1 := t2ME_succ_ge j i
  have s2 : 8 * t2ME j (i + 1) + 4 ≤ t2ME j (i + 2) := t2ME_succ_ge j (i + 1)
  have m := t2ME_mono j hii'
  have h8 : 8 * t2DR j i ≤ t2DR j i' := by omega
  refine ⟨h8, ?_⟩
  rw [← pow_mul]; exact four_pow_le_four_pow (by omega)

/-- Scales per block: `N(R) = (t2M R - 1) / 4`. -/
noncomputable def t2DRN (R : ℕ) : ℕ := (t2M R - 1) / 4

lemma t2DRN_le (R : ℕ) : 4 * t2DRN R + 1 ≤ t2M R := by
  unfold t2DRN t2M; omega

/-- The odd indices `2m + 1`, `m < 2 N(R)` (two blocks of `N(R)`), lie in `[1, j]`. -/
lemma t2DR_index_le {R j m : ℕ} (hj : j ∈ t2T R) (hm : m < 2 * t2DRN R) :
    1 ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ j := by
  have h1 := t2DRN_le R
  have h2 := t2M_le hj
  omega

theorem tendsto_t2DRN : Tendsto t2DRN atTop atTop := by
  refine tendsto_atTop_mono (fun R => ?_)
    ((Nat.tendsto_div_const_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_t2J_half)
  simp only [Function.comp, t2DRN, t2M]
  omega

end Packing

end Triviality
end Ising
end StatMech
