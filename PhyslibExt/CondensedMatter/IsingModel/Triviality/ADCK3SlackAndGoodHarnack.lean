/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCMultiPointAndSecondMoment
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical

/-!
# Good-Harnack sources and the uniform wide second moment (P35-C17a)

Wave 29 packet. Here `G = freePhysTwoPoint 4 β_c(4)` (infinite volume) and `G_n` is the critical
two-point function of the box `B_n`. Reference: Aizenman-Duminil-Copin, *Marginal triviality of
the scaling limits of critical 4D Ising and φ⁴₄ models* (Ann. Math. 2021), §5.5 and §6.

## What is proved (no named hypothesis unless stated)

* **Part A (Harnack from the axis gradient).** #136 bounds the gradient only along an axis whose
  coordinate is large: `|G(r e_i + y) - G((r+1) e_i + y)| ≤ C_g / r³` (`y_i = 0`, `r ≥ 2`).
  MMS reflection through a diagonal plane `x_i - x_j = m` (`gh_transfer`) moves mass from a small
  coordinate to the dominant one: `G(p + s e_i) ≤ G(p + s e_j)` for `p_j ≤ p_i`, `s ≥ 0`. Together
  with coordinatewise monotonicity this gives, for `‖z‖_∞ = D` and `‖z' - z‖_∞ ≤ w ≤ D/2`,
  `|G(z') - G(z)| ≤ 32 w C_g / D³` (`gc_harnack`), with no lower bound on `G` needed.
* **Part B (`GoodHarnack4`).** `GoodHarnackPt L x u` says `‖u - x‖_∞ = D ≥ 2L` and
  `G(u - x) ≥ 64 C_g L / D³`; `GoodHarnack4` asks it for the four sources. Then
  `½ G(u - x) ≤ G(v - x) ≤ (3/2) G(u - x)` on `‖v - u‖_∞ ≤ L` (`goodHarnackPt_harnack`), hence on
  `B(u, whi_j)` for every `j ∈ T_adapt(R)` with `L = L(R)`; and, eventually in `n` on a fixed box,
  `G_n(x, v) ≤ 3 G_n(x, u)` and `G_n(x, u) ≤ 4 G_n(x, v)` (`goodHarnackPt_box`).
* **Part C (uniform second moment).** On the infinite-bubble branch, at a `GoodHarnack4`
  quintuple and `j ∈ T_adapt(R)`, with `W_j` the window `wlo_j ≤ ‖v - u‖_∞ < whi_j`:
  `Z_u[N_{W_j}²] ≤ 36 · 3⁴ · (2 + 625 C²) · B(W_j)² · Z_u[1]`, eventually in `n` on a fixed box
  (`box4_adaptive_secondMoment_le`), from #149's `box4_reRooted_secondMoment_le_of_clusterSlack`
  and #148's `B(2 whi_j) ≤ (2 + 625 C²) B(W_j)`. It takes #149's named Prop `K3ClusterSlack` on
  `W_j` as input (not a new Prop): the packet's part (a), a proof of `K3ClusterSlack`, is not done.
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

/-! ## Part A. Harnack from the axis gradient and diagonal MMS -/

section Harnack

/-- The gradient constant of #136 (`ising4d_critical_gradient_le_uncond`). -/
noncomputable def ghC : ℝ := Classical.choose ising4d_critical_gradient_le_uncond

lemma ghC_pos : 0 < ghC := (Classical.choose_spec ising4d_critical_gradient_le_uncond).1

lemma ghC_spec (i : Fin 4) (y : Site 4) (hy : y i = 0) (r : ℕ) (hr : 2 ≤ r) :
    |Gc (axisPoint i r + y) - Gc (axisPoint i (r + 1) + y)| ≤ ghC / (r : ℝ) ^ 3 :=
  (Classical.choose_spec ising4d_critical_gradient_le_uncond).2 i y hy r hr

/-- `G` depends only on the absolute values of the coordinates. -/
lemma gh_abs_eq (z : Site 4) : Gc z = Gc (fun k => |z k|) :=
  le_antisymm (bfGc_le_of_abs_le fun k => by simp) (bfGc_le_of_abs_le fun k => by simp)

/-- **Diagonal transfer (MMS through `x_i - x_j = p_i - p_j`):** for `p_j ≤ p_i` and `s ≥ 0`,
`G(p + s e_i) ≤ G(p + s e_j)`. -/
lemma gh_transfer (p : Site 4) {i j : Fin 4} (hij : i ≠ j) {s : ℤ} (hs : 0 ≤ s)
    (hji : p j ≤ p i) :
    Gc (Function.update p i (p i + s)) ≤ Gc (Function.update p j (p j + s)) := by
  set L := (diagRefl i j hij (p i - p j)).toCross
  have h0 : L.ht (Percolation.origin 4) ≤ 0 := by
    simp [L, LatticeReflection.toCross, diagRefl, Percolation.origin]; omega
  have hy : L.ht (Function.update p j (p j + s)) ≤ 0 := by
    simp [L, LatticeReflection.toCross, diagRefl, hij]; omega
  have h := freePhysTwoPoint_crossReflect_le L h0 betaC_four_pos.le hy
  have hρ : L.ρ (Function.update p j (p j + s)) = Function.update p i (p i + s) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [L, LatticeReflection.toCross, diagRefl]; ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [L, LatticeReflection.toCross, diagRefl, hki, ite_false, ite_true]
        rw [Function.update_of_ne hij, Function.update_of_ne hki]; simp
      · simp [L, LatticeReflection.toCross, diagRefl, hki, hkj]
  rwa [hρ] at h

/-- One axis step: if `p_i = r ≥ 2`, `|G(p) - G(p + e_i)| ≤ C_g / r³`. -/
lemma gh_step (p : Site 4) (i : Fin 4) {r : ℕ} (hr : 2 ≤ r) (hp : p i = r) :
    |Gc p - Gc (Function.update p i (p i + 1))| ≤ ghC / (r : ℝ) ^ 3 := by
  have h := ghC_spec i (Function.update p i 0) (by simp) r hr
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
  rwa [e1, e2] at h

/-- A run of `k` axis steps from `p_i ≥ D ≥ 2`: `|G(p) - G(p + k e_i)| ≤ k C_g / D³`. -/
lemma gh_run (p : Site 4) (i : Fin 4) {D : ℕ} (hD : 2 ≤ D) (hp : (D : ℤ) ≤ p i) (k : ℕ) :
    |Gc p - Gc (Function.update p i (p i + k))| ≤ k * ghC / (D : ℝ) ^ 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set q := Function.update p i (p i + k)
    have hq : q i = ((p i + k).toNat : ℕ) := by simp [q]; omega
    have hr : D ≤ (p i + k).toNat := by omega
    have hstep := gh_step q i (hD.trans hr) hq
    have hqq : Function.update q i (q i + 1) = Function.update p i (p i + ((k + 1 : ℕ) : ℤ)) := by
      simp only [q, Function.update_idem, Function.update_self]; push_cast; ring_nf
    rw [hqq] at hstep
    have hD0 : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
    have hmono : ghC / (((p i + k).toNat : ℕ) : ℝ) ^ 3 ≤ ghC / (D : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left ghC_pos.le hD0 (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hr) 3)
    calc |Gc p - Gc (Function.update p i (p i + ((k + 1 : ℕ) : ℤ)))|
        ≤ |Gc p - Gc q| + |Gc q - Gc (Function.update p i (p i + ((k + 1 : ℕ) : ℤ)))| :=
          abs_sub_le _ _ _
      _ ≤ k * ghC / (D : ℝ) ^ 3 + ghC / (D : ℝ) ^ 3 := add_le_add ih (hstep.trans hmono)
      _ = ((k + 1 : ℕ) : ℝ) * ghC / (D : ℝ) ^ 3 := by push_cast; ring

/-- **Transfer of all the excess to one axis.** If `p_i = q_i`, and `p_k ≤ q_k`, `p_k ≤ q_i` for
`k ≠ i`, then `G(p[i ↦ q_i + Σ_{k ≠ i} (q_k - p_k)]) ≤ G(q)`. -/
lemma gh_transfer_all (p q : Site 4) (i : Fin 4) (hpq : ∀ k, k ≠ i → p k ≤ q k)
    (hpi : ∀ k, k ≠ i → p k ≤ q i) :
    Gc (Function.update p i (q i + ∑ k ∈ univ.erase i, (q k - p k))) ≤ Gc q := by
  classical
  let Q : Finset (Fin 4) → Site 4 := fun s k =>
    if k = i then q i + ∑ k' ∈ s, (q k' - p k') else if k ∈ s then p k else q k
  have key : ∀ s : Finset (Fin 4), i ∉ s → Gc (Q s) ≤ Gc q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : Q ∅ = q := by funext k; by_cases hk : k = i <;> simp [Q, hk]
      rw [this]
    | insert j s hj ih =>
      intro hi
      have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j s)
      have hi' : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      have hsnn : 0 ≤ ∑ k' ∈ s, (q k' - p k') :=
        Finset.sum_nonneg fun k hk => sub_nonneg.mpr (hpq k fun h => hi' (h ▸ hk))
      let P : Site 4 := fun k => if k = i then Q s i else if k = j then p j else Q s k
      have hP1 : Function.update P j (P j + (q j - p j)) = Q s := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [P, Q, hji, hj]
        · by_cases hki : k = i
          · subst hki; simp [P, Function.update_of_ne hkj]
          · simp [P, hki, hkj]
      have hP2 : Function.update P i (P i + (q j - p j)) = Q (insert j s) := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [P, Q, Finset.sum_insert hj]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [P, Q, hki]
          · simp [P, Q, hki, hkj]
      have htr := gh_transfer P (Ne.symm hji) (sub_nonneg.mpr (hpq j hji))
        (by
          have := hpi j hji
          rw [Finset.sum_sub_distrib] at hsnn
          simp [P, hji, Q]; linarith)
      rw [hP1, hP2] at htr
      exact htr.trans (ih hi')
  have hfin : Q (univ.erase i) = Function.update p i (q i + ∑ k ∈ univ.erase i, (q k - p k)) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [Q]
    · simp [Q, hki]
  rw [← hfin]
  exact key _ (Finset.notMem_erase i _)

lemma gh_sum_erase_le (i : Fin 4) (f : Fin 4 → ℤ) {w : ℤ} (hf : ∀ k, f k ≤ w) :
    ∑ k ∈ univ.erase i, f k ≤ 3 * w := by
  have h := Finset.sum_le_card_nsmul (univ.erase i) f w fun k _ => hf k
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at h
  simpa using h

/-- **Harnack from the axis gradient (0 Props).** If `‖z‖_∞ = D` (attained at `i`),
`‖z' - z‖_∞ ≤ w`, `2w ≤ D` and `D - w ≥ 2`, then `|G(z') - G(z)| ≤ 32 w C_g / D³`. -/
theorem gc_harnack (z z' : Site 4) (i : Fin 4) {D w : ℕ} (hzi : |z i| = D)
    (hz : ∀ k, |z k| ≤ D) (hzz : ∀ k, |z' k - z k| ≤ w) (hDw : 2 * w ≤ D) (h2 : 2 ≤ D - w) :
    |Gc z' - Gc z| ≤ 32 * w * ghC / (D : ℝ) ^ 3 := by
  set a : Site 4 := fun k => |z k|
  have ha : Gc z = Gc a := gh_abs_eq z
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hDw' : (D : ℝ) ≤ 2 * ((D - w : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; have : (2 * w : ℝ) ≤ D := by exact_mod_cast hDw
    linarith
  have hcube : (D : ℝ) ^ 3 ≤ 8 * ((D - w : ℕ) : ℝ) ^ 3 := by
    have h0 : (0 : ℝ) ≤ D := hD0.le
    calc (D : ℝ) ^ 3 ≤ (2 * ((D - w : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ h0 hDw' 3
      _ = 8 * ((D - w : ℕ) : ℝ) ^ 3 := by ring
  have hC := ghC_pos
  -- upper half: `G(z') ≤ G(a) + 32 w C_g / D³`
  have hup : Gc z' ≤ Gc a + 32 * w * ghC / (D : ℝ) ^ 3 := by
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
    have hrun := gh_run bm i h2 (le_of_eq hbmi.symm) ((w + E).toNat)
    have hk4 : (((w + E).toNat : ℕ) : ℝ) ≤ 4 * w := by
      have : ((w + E).toNat : ℤ) ≤ 4 * w := by omega
      exact_mod_cast this
    have hDw0 : (0 : ℝ) < ((D - w : ℕ) : ℝ) ^ 3 := by
      have : 0 < D - w := by omega
      positivity
    have hb : (((w + E).toNat : ℕ) : ℝ) * ghC / ((D - w : ℕ) : ℝ) ^ 3 ≤
        32 * w * ghC / (D : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ hDw0 (by positivity)]
      have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      calc (((w + E).toNat : ℕ) : ℝ) * ghC * (D : ℝ) ^ 3
          ≤ (4 * w) * ghC * (8 * ((D - w : ℕ) : ℝ) ^ 3) := by
            gcongr
        _ = 32 * w * ghC * ((D - w : ℕ) : ℝ) ^ 3 := by ring
    have := (abs_le.mp hrun).2
    linarith
  -- lower half: `G(a) - 32 w C_g / D³ ≤ G(z')`
  have hlo : Gc a - 32 * w * ghC / (D : ℝ) ^ 3 ≤ Gc z' := by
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
    have hrun := gh_run a i (by omega) (le_of_eq hai.symm) (4 * w)
    have hb : ((4 * w : ℕ) : ℝ) * ghC / (D : ℝ) ^ 3 ≤ 32 * w * ghC / (D : ℝ) ^ 3 := by
      gcongr; push_cast; have : (0 : ℝ) ≤ w := Nat.cast_nonneg _
      linarith
    have := (abs_le.mp hrun).2
    linarith
  rw [ha, abs_le]
  constructor <;> linarith

end Harnack

/-! ## Part B. Good-Harnack sources -/

section GoodHarnack

/-- **Good-Harnack source** at scale `L`: `D = ‖u - x‖_∞ ≥ 2L` and `G(u - x) ≥ 64 C_g L / D³`
(`C_g` the gradient constant of #136, `C_g = 32 C_IR` there). -/
def GoodHarnackPt (L : ℕ) (x u : Site 4) : Prop :=
  2 * L ≤ supDist x u ∧ 64 * ghC * L / (supDist x u : ℝ) ^ 3 ≤ Gc (u - x)

/-- **`GoodHarnack4`:** all four sources are good-Harnack for the re-rooting point `u`. -/
def GoodHarnack4 (L : ℕ) (x₁ x₂ x₃ x₄ u : Site 4) : Prop :=
  GoodHarnackPt L x₁ u ∧ GoodHarnackPt L x₂ u ∧ GoodHarnackPt L x₃ u ∧ GoodHarnackPt L x₄ u

/-- **Harnack `(1/2, 3/2)` at a good-Harnack source (0 Props):** for `L ≥ 2` and
`‖v - u‖_∞ ≤ L`, `½ G(u - x) ≤ G(v - x) ≤ (3/2) G(u - x)`. -/
theorem goodHarnackPt_harnack {L : ℕ} (hL : 2 ≤ L) {x u : Site 4} (h : GoodHarnackPt L x u)
    (v : Site 4) (hv : supDist u v ≤ L) :
    1 / 2 * Gc (u - x) ≤ Gc (v - x) ∧ Gc (v - x) ≤ 3 / 2 * Gc (u - x) := by
  obtain ⟨hD, hG⟩ := h
  set D := supDist x u with hDdef
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (u k - x k).natAbs
  have hzi : |(u - x) i| = (D : ℤ) := by
    rw [Pi.sub_apply, Int.abs_eq_natAbs, hDdef, supDist, hi]
  have hz : ∀ k, |(u - x) k| ≤ (D : ℤ) := fun k => by
    rw [Pi.sub_apply, Int.abs_eq_natAbs]
    exact_mod_cast bf_natAbs_sub_le_supDist x u k
  have hzz : ∀ k, |(v - x) k - (u - x) k| ≤ (L : ℤ) := fun k => by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right, Int.abs_eq_natAbs]
    exact_mod_cast (bf_natAbs_sub_le_supDist u v k).trans hv
  have hH := gc_harnack (u - x) (v - x) i hzi hz hzz hD (by omega)
  have hD0 : (0 : ℝ) < (D : ℝ) ^ 3 := by
    have : 0 < D := by omega
    positivity
  have e : 32 * (L : ℝ) * ghC / (D : ℝ) ^ 3 = (64 * ghC * L / (D : ℝ) ^ 3) / 2 := by ring
  rw [e] at hH
  have := abs_le.mp hH
  constructor <;> linarith [this.1, this.2]

/-- On `T_adapt(R)` the Harnack ball `B(u, whi_j)` has radius at most `L(R)`, and `L(R) ≥ 4`. -/
lemma adWhi_le_adL {R j : ℕ} (hj : j ∈ adT R) : adWhi j ≤ adL R ∧ 4 ≤ adL R :=
  ⟨((four_pow_le_four_pow (by omega)).trans (adRhi_le_adOut j)).trans (adOut_le_adL hj),
    ((four_le_adRhi j).trans (adRhi_le_adOut j)).trans (adOut_le_adL hj)⟩

/-- **Harnack on `B(u, whi_j)` for every `j ∈ T_adapt(R)` (P35-C17a (b)(i), 0 Props).** -/
theorem goodHarnack4_harnack_adT {R j : ℕ} (hj : j ∈ adT R) {x₁ x₂ x₃ x₄ u : Site 4}
    (h : GoodHarnack4 (adL R) x₁ x₂ x₃ x₄ u) (v : Site 4) (hv : supDist u v ≤ adWhi j) :
    ∀ x ∈ ({x₁, x₂, x₃, x₄} : Finset (Site 4)),
      1 / 2 * Gc (u - x) ≤ Gc (v - x) ∧ Gc (v - x) ≤ 3 / 2 * Gc (u - x) := by
  obtain ⟨hW, hL⟩ := adWhi_le_adL hj
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  have hv' := hv.trans hW
  rcases hx with rfl | rfl | rfl | rfl
  · exact goodHarnackPt_harnack (by omega) h.1 v hv'
  · exact goodHarnackPt_harnack (by omega) h.2.1 v hv'
  · exact goodHarnackPt_harnack (by omega) h.2.2.1 v hv'
  · exact goodHarnackPt_harnack (by omega) h.2.2.2 v hv'

/-- **Box Harnack `(1/4, 3)` (0 Props).** On a fixed box `B_M`, eventually in `n`: for every
`L ≥ 2`, a good-Harnack pair `x, u ∈ B_M` and `‖v - u‖_∞ ≤ L`, `G_n(x, v) ≤ 3 G_n(x, u)`, and
`G_n(x, u) ≤ 4 G_n(x, v)` when also `v ∈ B_M`. (#138's `freeCorr_box_ge_uniform` gives
`G_n ≥ ½ G` on `B_M`; `G_n ≤ G` always.) -/
theorem goodHarnackPt_box (M : ℕ) :
    ∀ᶠ n in atTop, ∀ L : ℕ, 2 ≤ L → ∀ x u v : {v // v ∈ boxFinset 4 n},
      x.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M → GoodHarnackPt L x.1 u.1 →
      supDist u.1 v.1 ≤ L →
        box4G n x v ≤ 3 * box4G n x u ∧
          (v.1 ∈ boxFinset 4 M → box4G n x u ≤ 4 * box4G n x v) := by
  filter_upwards [freeCorr_box_ge_uniform (d := 4) betaC_four_pos.le (c := 1 / 2)
    (by norm_num) M] with n hn L hL x u v hx hu hg hv
  have e : ∀ a b : {v // v ∈ boxFinset 4 n},
      box4G n a b = freeCorr 4 (Ising.betaC 4) (boxFinset 4 n) a b := fun a b =>
    twoPt_graphS_unitEdge_eq_freeCorr 4 (boxFinset 4 n) _ a b
  have hH := goodHarnackPt_harnack hL hg v.1 hv
  have hxu := hn x u hx hu
  rw [← e] at hxu
  have hxv := box4G_le_Gc n x v
  have hxu' := box4G_le_Gc n x u
  refine ⟨by linarith [hH.2], fun hvM => ?_⟩
  have hxv' := hn x v hx hvM
  rw [← e] at hxv'
  linarith [hH.1]

end GoodHarnack

/-! ## Part C. The uniform wide second moment on good-Harnack quintuples -/

section SecondMoment

/-- The window `W_j(u) = {v : wlo_j ≤ ‖v - u‖_∞ < whi_j}` of block `j` around `u`, in `B_n`. -/
noncomputable def adWindowSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun v => adWlo j ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < adWhi j

lemma adWlo_le_adWhi (j : ℕ) : adWlo j ≤ adWhi j :=
  four_pow_le_four_pow (by have := adB_ge j; omega)

lemma one_le_adWlo (j : ℕ) : 1 ≤ adWlo j := Nat.one_le_pow _ _ (by norm_num)

/-- **The window bubble in `B_n` is at most `B(W_j)`:** `Σ_{v ∈ W_j(u)} G_n(u, v)² ≤ B(W_j)`,
uniformly in `n` and `u`. -/
theorem box4_window_bubble_le_adBub (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) :
    ∑ v ∈ adWindowSet n u j, box4G n u v ^ 2 ≤ adBub j := by
  classical
  have h1 : ∑ v ∈ adWindowSet n u j, box4G n u v ^ 2 ≤
      ∑ v ∈ adWindowSet n u j, Gc (v.1 - u.1) ^ 2 :=
    Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (box4G_nonneg n u v) (box4G_le_Gc n u v) 2
  have hsub : boxFinset 4 (adWlo j - 1) ⊆ boxFinset 4 (adWhi j - 1) :=
    boxFinset_mono (by have := adWlo_le_adWhi j; omega)
  have hB : adBub j = ∑ z ∈ boxFinset 4 (adWhi j - 1) \ boxFinset 4 (adWlo j - 1), Gc z ^ 2 := by
    unfold adBub ivBubble4
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hB]
  refine h1.trans ?_
  have hinj : Set.InjOn (fun v : {v // v ∈ boxFinset 4 n} => v.1 - u.1) (adWindowSet n u j) :=
    fun a _ b _ h => Subtype.ext (sub_left_injective h)
  rw [← Finset.sum_image (f := fun z => Gc z ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => sq_nonneg _)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  simp only [adWindowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  refine Finset.mem_sdiff.mpr ⟨?_, fun hlo => ?_⟩
  · rw [mem_boxFinset]
    intro k
    have := bf_natAbs_sub_le_supDist u.1 v.1 k
    change ((v.1 - u.1) k).natAbs ≤ adWhi j - 1
    simp only [Pi.sub_apply]
    omega
  · have := bf_supDist_le_of_sub_mem hlo
    have := one_le_adWlo j
    omega

open Classical in
/-- **The uniform wide second moment on good-Harnack quintuples (P35-C17a (c)).** There is
`C' > 0` (`C' = 2 + 625 C²`, #148) such that on the infinite-bubble branch, for every fixed box
`B_M`, eventually in `n`: for every `R`, `j ∈ T_adapt(R)` and every `GoodHarnack4 (L(R))`
quintuple `x₁, …, x₄, u ∈ B_M`, given #149's `K3ClusterSlack` for both source pairs on `W_j(u)`,
`Z_u[N_{W_j}²] ≤ 36 · 3⁴ · C' · B(W_j)² · Z_u[1]`. -/
theorem box4_adaptive_secondMoment_le :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (_ : ¬ Summable fun z : Site 4 => Gc z ^ 2) (M : ℕ),
      ∀ᶠ n in atTop, ∀ (R j : ℕ), j ∈ adT R →
      ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
        x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
        x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
        GoodHarnack4 (adL R) x₁.1 x₂.1 x₃.1 x₄.1 u.1 →
        (∀ v ∈ adWindowSet n u j, ∀ v' ∈ adWindowSet n u j,
          K3ClusterSlack (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₁ x₂ u v v') →
        (∀ v ∈ adWindowSet n u j, ∀ v' ∈ adWindowSet n u j,
          K3ClusterSlack (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ x₄ u v v') →
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
            (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) (adWindowSet n u j) u
              (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
          36 * 3 ^ 4 * C' * adBub j ^ 2 * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  obtain ⟨C', hC', hdbl⟩ := exists_ivBubble4_two_adWhi_le
  refine ⟨C', hC', fun hS M => ?_⟩
  filter_upwards [goodHarnackPt_box M] with n hn R j hj x₁ x₂ x₃ x₄ u hx₁ hx₂ hx₃ hx₄ hu hg
    hs₁ hs₂
  set W := adWindowSet n u j
  obtain ⟨hWL, hL4⟩ := adWhi_le_adL hj
  have hL2 : 2 ≤ adL R := by omega
  have hWr : ∀ v ∈ W, supDist u.1 v.1 ≤ adWhi j := fun v hv => by
    simp only [W, adWindowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv.2.le
  have hWL' : ∀ v ∈ W, supDist u.1 v.1 ≤ adL R := fun v hv => (hWr v hv).trans hWL
  have hcomm : ∀ a b : {v // v ∈ boxFinset 4 n}, box4G n a b = box4G n b a := fun a b =>
    mp_twoPt_comm _ _ _ a b
  have hH₁ : ∀ z ∈ W, box4G n x₁ z ≤ 3 * box4G n x₁ u := fun z hz =>
    (hn (adL R) hL2 x₁ u z hx₁ hu hg.1 (hWL' z hz)).1
  have hH₂ : ∀ z ∈ W, box4G n z x₂ ≤ 3 * box4G n u x₂ := fun z hz => by
    rw [hcomm z x₂, hcomm u x₂]
    exact (hn (adL R) hL2 x₂ u z hx₂ hu hg.2.1 (hWL' z hz)).1
  have hH₃ : ∀ z ∈ W, box4G n x₃ z ≤ 3 * box4G n x₃ u := fun z hz =>
    (hn (adL R) hL2 x₃ u z hx₃ hu hg.2.2.1 (hWL' z hz)).1
  have hH₄ : ∀ z ∈ W, box4G n z x₄ ≤ 3 * box4G n u x₄ := fun z hz => by
    rw [hcomm z x₄, hcomm u x₄]
    exact (hn (adL R) hL2 x₄ u z hx₄ hu hg.2.2.2 (hWL' z hz)).1
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have h := box4_reRooted_secondMoment_le_of_clusterSlack n x₁ x₂ x₃ x₄ u W (adWhi j) hWr
    h3 h3 h3 h3 hH₁ hH₂ hH₃ hH₄ hs₁ hs₂
  have hB := box4_window_bubble_le_adBub n u j
  have hI := hdbl hS j
  have hB0 : 0 ≤ ∑ v ∈ W, box4G n u v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hI0 : 0 ≤ ivBubble4 (2 * adWhi j) := ivBubble4_nonneg _
  have hZ : 0 ≤ wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) :=
    wInt_nonneg (reRootedWeight_nonneg _ betaC_four_pos.le
      (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ u) fun _ => zero_le_one
  have hA0 : 0 ≤ adBub j := hB0.trans hB
  refine h.trans ?_
  have key : (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * adWhi j) ≤ adBub j * (C' * adBub j) :=
    mul_le_mul hB hI hI0 hA0
  have e : 36 * (3 * 3 * 3 * 3) * (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * adWhi j) *
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) = 36 * 3 ^ 4 *
        ((∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * adWhi j)) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by ring
  rw [e]
  calc 36 * 3 ^ 4 * ((∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * adWhi j)) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1)
      ≤ 36 * 3 ^ 4 * (adBub j * (C' * adBub j)) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
        gcongr
    _ = _ := by ring

end SecondMoment

end Triviality
end Ising
end StatMech
