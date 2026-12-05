/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeMixing
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3SlackAndGoodHarnack
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentClosure

/-!
# The three-core 4D headline (P35-C18a)

Wave 30 packet, base #150 + #151 + #152. Here `G = freePhysTwoPoint 4 β_c(4)` and `G_n` is the
critical two-point function of the box `B_n`. Reference: Aizenman-Duminil-Copin, *Marginal
triviality of the scaling limits of critical 4D Ising and φ⁴₄ models* (Ann. Math. 2021), §5-§6.
#151's `DoubleCurrentSourceMono` is false (Wave 30 planner audit) and is not used here.

## What is proved

* **Part A, `hbad` (0 Props).** With `GoodHarnack4Box R x₁ x₂ x₃ x₄ u := GoodHarnack4 (L R) … ∧
  u ∈ B_{R³}` (`L(R) = ⌊R^{1/4}⌋`), `InfVol4BlockBadWeight5` holds with `η'(R) = K / L(R)³`
  (`blockBadWeight5_goodHarnack4Box`). Three regions: `u ∈ B_{4R}` is #150's near bound;
  `‖u‖_∞ > 4R` uses one bad source (`G < 64 C_g L / D³`), one infrared source (`G ≤ C / D²`) and
  two rows `≤ χ(2R) ≤ 16 χ_R`, so `χ_R²` cancels against `m₂ ≥ (2R+1)⁴ χ_R` and the shell sum
  `Σ ‖u‖⁻⁵ ≤ 216 / (4R)` leaves `L / R ≤ L⁻³`; `‖u‖_∞ > R³` uses four infrared factors only.
* **Core 1 (`ShellLowerCoreHyp`).** The statement of #151's `dce_shell_lower` as a Prop; #151's
  per-vertex and box first-moment bounds are re-proved from it alone
  (`dce_ivShellPair_ge_coreHyp`, `box_shellFirstMoment_ge_coreHyp`).
* **Core 2 (`K3Perm6BoundHyp C₃`).** The six-permutation `k = 3` bound up to a constant `C₃`;
  #149's `K3ClusterSlack` gives `C₃ = 1`. #149/#150's second moments are re-proved for any `C₃`
  (`mp_reRooted_secondMoment_le_C3`, `box4_reRooted_secondMoment_le_C3`,
  `box4_adaptive_secondMoment_le_coreHyp`: `Z_u[N_{W_j}²] ≤ 36·3⁴·C₃²·C'·B(W_j)²·Z_u[1]` for
  `pairConnCount` on the window).
* **Headline (`adc_4d_three_core_headline_of_moments`).** #152's two-branch block-summed theorem
  with `GoodHarnack4Box` and `hbad` discharged: `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from the
  5-point moment Props `hlo`, `hup` (on `GoodHarnack4Box` points) and Core 3
  (`InfVol4BallMergePieces`), each on the infinite-bubble branch only.

## Not done (PARTIAL)

* **`hlo` (packet (c)).** `adBlock` keeps only the *regular* scales of the window `W_j`, and
  `ivWideShellCount` counts only `v` in those annuli. So `hlo` with `β = B(W_j)` needs the regular
  annuli to carry a fixed fraction of the window bubble, `Σ_{k ∈ adBlock} Σ_{A_k} G² ≥ c' B(W_j)`.
  Regular scales are only at least half of all scales (#135), and no bound on the bubble of the
  irregular ones is known here; this is a missing input, not wiring.
* **`hup` (packet (b)).** Done for `pairConnCount` on Core 2. The bridge to `ivWideShellCount`
  (`adRhi12` family, sourceless crossing bound for the part outside the cluster of `u`) is not
  done.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## Part A. The block-summed bad weight -/

section BadWeight

/-- **`GoodHarnack4Box`:** `GoodHarnack4` at scale `L(R)` and `u ∈ B_{R³}`. -/
def GoodHarnack4Box (R : ℕ) (x₁ x₂ x₃ x₄ u : Site 4) : Prop :=
  GoodHarnack4 (adL R) x₁ x₂ x₃ x₄ u ∧ u ∈ boxFinset 4 (R ^ 3)

lemma tc_mem_boxFinset_iff (u : Site 4) (m : ℕ) : u ∈ boxFinset 4 m ↔ supNorm4 u ≤ m := by
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm4 u
    simp only [mem_boxFinset, mem_box] at hu
    have := hu i
    omega
  · intro hu
    simp only [mem_boxFinset, mem_box]
    intro i
    have := natAbs_le_supNorm4 u i
    omega

/-- `‖x‖_∞ ≤ m` on `B_m`. -/
lemma tc_supDist_origin_le {x : Site 4} {m : ℕ} (hx : x ∈ boxFinset 4 m) :
    supDist (Percolation.origin 4) x ≤ m :=
  (tc_mem_boxFinset_iff x m).1 hx

/-- Far from the block, every source is at distance `≥ ‖u‖_∞ / 2`. -/
lemma tc_far_dist {R : ℕ} {x u : Site 4} (hx : x ∈ boxFinset 4 (2 * R))
    (hu : 4 * R < supNorm4 u) : supNorm4 u ≤ 2 * supDist x u ∧ 2 * R < supDist x u := by
  have h1 := supDist_le_add (Percolation.origin 4) x u
  have h2 := tc_supDist_origin_le hx
  unfold supNorm4 at hu ⊢
  constructor <;> omega

/-- **Infrared bound in `supDist` form:** `G(u - x) ≤ C / ‖u - x‖_∞²` for `x ≠ u`. -/
lemma tc_Gc_le_inv_sq : ∃ C : ℝ, 0 < C ∧ ∀ x u : Site 4, 1 ≤ supDist x u →
    Gc (u - x) ≤ C / (supDist x u : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := ising4d_critical_pointwise_le
  refine ⟨C, hC, fun x u hxu => ?_⟩
  have hne : u - x ≠ Percolation.origin 4 := by
    intro he
    have : supDist x u = 0 := by
      unfold supDist
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
      have := congrFun he i
      simp only [Pi.sub_apply, Percolation.origin] at this
      simp [this]
    omega
  exact h _ hne

/-- `Σ_{r ∈ (M, K]} r⁻² + 1 / max M K ≤ 1 / M` for `M ≥ 1`. -/
lemma tc_sum_inv_sq_le {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ r ∈ Finset.Ioc M K, (1 : ℝ) / (r : ℝ) ^ 2 + 1 / (max M K : ℕ) ≤ 1 / M := by
  induction K with
  | zero => simp
  | succ K ih =>
    by_cases hK : K + 1 ≤ M
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, zero_add, max_eq_left hK]
    · rw [Finset.sum_Ioc_succ_top (by omega)]
      rw [max_eq_right (by omega : M ≤ K)] at ih
      rw [max_eq_right (by omega : M ≤ K + 1)]
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      have hkey : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ^ 2 + 1 / ((K + 1 : ℕ) : ℝ) ≤ 1 / (K : ℝ) := by
        push_cast
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith

/-- **Shell sum, inverse fifth power:** `Σ_{u ∈ S, ‖u‖_∞ > M} ‖u‖_∞⁻⁵ ≤ 216 / M` for `M ≥ 1`. -/
lemma tc_shell_sum_inv_five (S : Finset (Site 4)) {M : ℕ} (hM : 1 ≤ M) :
    ∑ u ∈ S.filter (fun u => M < supNorm4 u), (1 : ℝ) / (supNorm4 u : ℝ) ^ 5 ≤ 216 / M := by
  classical
  obtain ⟨K, hK⟩ := exists_subset_boxFinset S
  have hmaps : ∀ u ∈ S.filter (fun u => M < supNorm4 u), supNorm4 u ∈ Finset.Ioc M K := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_Ioc.2 ⟨hu.2, (tc_mem_boxFinset_iff u K).1 (hK hu.1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ Finset.Ioc M K,
      ∑ u ∈ (S.filter fun u => M < supNorm4 u) with supNorm4 u = r,
        (1 : ℝ) / (supNorm4 u : ℝ) ^ 5 ≤ 216 * (1 / (r : ℝ) ^ 2) := by
    intro r hr
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.1 hr).1; omega
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
    have hsub : ((S.filter fun u => M < supNorm4 u).filter fun u => supNorm4 u = r) ⊆
        (boxFinset 4 K).filter fun x => supDist x (Percolation.origin 4) = r := by
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      refine ⟨hK hu.1.1, ?_⟩
      rw [gh_supDist_comm]
      exact hu.2
    have hc : ((((S.filter fun u => M < supNorm4 u).filter fun u => supNorm4 u = r).card : ℕ)
        : ℝ) ≤ 8 * (2 * r + 1) ^ 3 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (gh_card_sphere_le K _ r)
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h3 : (2 * (r : ℝ) + 1) ^ 3 ≤ (3 * r) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hr5 : (0 : ℝ) < (r : ℝ) ^ 5 := by positivity
    calc _ ≤ 8 * (2 * (r : ℝ) + 1) ^ 3 * (1 / (r : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 8 * (3 * r) ^ 3 * (1 / (r : ℝ) ^ 5) := by gcongr
      _ = 216 * (1 / (r : ℝ) ^ 2) := by field_simp; ring
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have h := tc_sum_inv_sq_le hM K
  have h0 : (0 : ℝ) ≤ 1 / ((max M K : ℕ) : ℝ) := by positivity
  have h' : ∑ r ∈ Finset.Ioc M K, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / M := by linarith
  calc 216 * ∑ r ∈ Finset.Ioc M K, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 216 * (1 / M) :=
        mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = 216 / M := by ring

/-- The ratio `(4R+1)⁴` of the source block. -/
lemma tc_card_block (R : ℕ) : ((boxFinset 4 (2 * R)).card : ℝ) = (4 * R + 1 : ℝ) ^ 4 := by
  rw [boxFinset_card]; push_cast; ring

open Classical in
/-- **Far region, pointwise (0 Props):** for `‖u‖_∞ > 4R`, the bad part of the four-source tree
sum is `≤ K (4R+1)⁸ L χ_R² / ‖u‖_∞⁵`: one bad source (`G < 64 C_g L / D³`), one infrared source
(`G ≤ C / D²`), and two rows `≤ χ(2R) ≤ 16 χ_R`. -/
theorem tc_far_pointwise : ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, ∀ u : Site 4, 4 * R < supNorm4 u →
    4 * ghBadRow (adL R) R u * ivRow R u ^ 3 ≤
      K * ((4 * R + 1 : ℝ) ^ 8 * adL R * ivBallChi R ^ 2) / (supNorm4 u : ℝ) ^ 5 := by
  classical
  obtain ⟨C, hC, hIR⟩ := tc_Gc_le_inv_sq
  have hg := ghC_pos
  refine ⟨4 * (512 * ghC) * (4 * C) * 256, by positivity, fun R u hu => ?_⟩
  set L := adL R
  set N : ℝ := (supNorm4 u : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ supNorm4 u := by omega
    simp only [N]; exact_mod_cast this
  have hN0 : 0 < N := by linarith
  set B := boxFinset 4 (2 * R)
  set T4 : ℝ := (4 * R + 1 : ℝ) ^ 4
  have hT4 : (0 : ℝ) ≤ T4 := by positivity
  -- the two pointwise source bounds
  have hdist : ∀ x ∈ B, N ≤ 2 * (supDist x u : ℝ) ∧ (2 * R : ℝ) < supDist x u := by
    intro x hx
    obtain ⟨h1, h2⟩ := tc_far_dist hx hu
    exact ⟨by simp only [N]; exact_mod_cast h1, by exact_mod_cast h2⟩
  have hIRx : ∀ x ∈ B, Gc (u - x) ≤ 4 * C / N ^ 2 := by
    intro x hx
    obtain ⟨h1, _⟩ := hdist x hx
    have hD1 : 1 ≤ supDist x u := by
      obtain ⟨_, h2⟩ := tc_far_dist hx hu; omega
    have hD : (0 : ℝ) < supDist x u := by exact_mod_cast hD1
    refine (hIR x u hD1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := mul_le_mul h1 h1 hN0.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
  have hbadx : ∀ x ∈ B, (if GoodHarnackPt L x u then 0 else Gc (u - x)) ≤
      512 * ghC * L / N ^ 3 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hdist x hx
    have hD : (0 : ℝ) < supDist x u := by linarith [show (0 : ℝ) ≤ 2 * R by positivity]
    split_ifs with hgd
    · positivity
    · have hL : 2 * L ≤ supDist x u := by
        obtain ⟨_, h3⟩ := tc_far_dist hx hu
        have := adL_le R
        omega
      have hlt : Gc (u - x) < 64 * ghC * L / (supDist x u : ℝ) ^ 3 := by
        by_contra hc
        exact hgd ⟨hL, not_lt.mp hc⟩
      refine hlt.le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hN3 : N ^ 3 ≤ 8 * (supDist x u : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ hN0.le h1 3
        nlinarith
      have : (0 : ℝ) ≤ 64 * ghC * L := by positivity
      nlinarith
  have hbad : ghBadRow L R u ≤ T4 * (512 * ghC * L / N ^ 3) := by
    unfold ghBadRow
    refine (Finset.sum_le_sum hbadx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, tc_card_block]
  have hrow1 : ivRow R u ≤ T4 * (4 * C / N ^ 2) := by
    unfold ivRow
    refine (Finset.sum_le_sum hIRx).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, tc_card_block]
  have hrow2 : ivRow R u ≤ 16 * ivBallChi R :=
    (ivRow_le_ivBallChi R u).trans (ivBallChi_two_mul_le R)
  have hrow0 : 0 ≤ ivRow R u := Finset.sum_nonneg fun _ _ => Gc_nonneg _
  have hb0 : 0 ≤ ghBadRow L R u := ghBadRow_nonneg L R u
  have hsq : ivRow R u ^ 2 ≤ (16 * ivBallChi R) ^ 2 := pow_le_pow_left₀ hrow0 hrow2 2
  calc 4 * ghBadRow L R u * ivRow R u ^ 3
      = 4 * ghBadRow L R u * ivRow R u * ivRow R u ^ 2 := by ring
    _ ≤ 4 * (T4 * (512 * ghC * L / N ^ 3)) * (T4 * (4 * C / N ^ 2)) *
          (16 * ivBallChi R) ^ 2 := by
        gcongr
    _ = 4 * (512 * ghC) * (4 * C) * 256 * (T4 * T4 * L * ivBallChi R ^ 2) / N ^ 5 := by
        field_simp; ring
    _ = _ := by simp only [T4]; ring

open Classical in
/-- **Out region, pointwise:** for `‖u‖_∞ > 4R`, `row(u) ≤ (4R+1)⁴ · 4C / ‖u‖_∞²`. -/
theorem tc_row_far_le : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ∀ u : Site 4, 4 * R < supNorm4 u →
    ivRow R u ≤ (4 * R + 1 : ℝ) ^ 4 * (4 * C) / (supNorm4 u : ℝ) ^ 2 := by
  obtain ⟨C, hC, hIR⟩ := tc_Gc_le_inv_sq
  refine ⟨C, hC, fun R u hu => ?_⟩
  set N : ℝ := (supNorm4 u : ℝ)
  have hN0 : 0 < N := by
    have : 1 ≤ supNorm4 u := by omega
    have : (1 : ℝ) ≤ N := by simp only [N]; exact_mod_cast this
    linarith
  have hIRx : ∀ x ∈ boxFinset 4 (2 * R), Gc (u - x) ≤ 4 * C / N ^ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := tc_far_dist hx hu
    have hD1 : 1 ≤ supDist x u := by omega
    have hD : (0 : ℝ) < supDist x u := by exact_mod_cast hD1
    have h1' : N ≤ 2 * (supDist x u : ℝ) := by simp only [N]; exact_mod_cast h1
    refine (hIR x u hD1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := mul_le_mul h1' h1' hN0.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
  unfold ivRow
  refine (Finset.sum_le_sum hIRx).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, tc_card_block]
  ring

/-- The four-fold sum over subtype sources as a four-fold `Finset` sum. -/
lemma tc_sum4_coe (s : Finset (Site 4)) (f : Site 4 → Site 4 → Site 4 → Site 4 → ℝ) :
    ∑ a : {v // v ∈ s}, ∑ b : {v // v ∈ s}, ∑ c : {v // v ∈ s}, ∑ d : {v // v ∈ s},
        f a.1 b.1 c.1 d.1 = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, f a b c d := by
  calc _ = ∑ a : {v // v ∈ s}, ∑ b : {v // v ∈ s}, ∑ c : {v // v ∈ s}, ∑ d ∈ s,
        f a.1 b.1 c.1 d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_coe_sort s (f a.1 b.1 c.1)
    _ = ∑ a : {v // v ∈ s}, ∑ b : {v // v ∈ s}, ∑ c ∈ s, ∑ d ∈ s, f a.1 b.1 c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_coe_sort s (fun c => ∑ d ∈ s, f a.1 b.1 c d)
    _ = ∑ a : {v // v ∈ s}, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, f a.1 b c d :=
        Finset.sum_congr rfl fun a _ =>
          Finset.sum_coe_sort s (fun b => ∑ c ∈ s, ∑ d ∈ s, f a.1 b c d)
    _ = _ := Finset.sum_coe_sort s (fun a => ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, f a b c d)

open Classical in
/-- The bad part of the tree sum at one re-rooting point `u`, sources in `B_{2R}`. -/
noncomputable def tcBadF (R : ℕ) (u : Site 4) : ℝ :=
  ∑ x₁ ∈ boxFinset 4 (2 * R), ∑ x₂ ∈ boxFinset 4 (2 * R), ∑ x₃ ∈ boxFinset 4 (2 * R),
    ∑ x₄ ∈ boxFinset 4 (2 * R),
      (if GoodHarnack4Box R x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u)

open Classical in
lemma tcBadF_nonneg (R : ℕ) (u : Site 4) : 0 ≤ tcBadF R u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [ivTreeTerm_nonneg]

open Classical in
/-- `tcBadF ≤ (bad GoodHarnack4 part) + 1_{u ∉ B_{R³}} row(u)⁴`. -/
lemma tcBadF_le (R : ℕ) (u : Site 4) :
    tcBadF R u ≤
      (∑ x₁ ∈ boxFinset 4 (2 * R), ∑ x₂ ∈ boxFinset 4 (2 * R), ∑ x₃ ∈ boxFinset 4 (2 * R),
        ∑ x₄ ∈ boxFinset 4 (2 * R),
          (if GoodHarnack4 (adL R) x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u)) +
        (if u ∈ boxFinset 4 (R ^ 3) then 0 else ivRow R u ^ 4) := by
  classical
  set B := boxFinset 4 (2 * R)
  have hrow : ivRow R u ^ 4 = ∑ x₁ ∈ B, ∑ x₂ ∈ B, ∑ x₃ ∈ B, ∑ x₄ ∈ B,
      ivTreeTerm x₁ x₂ x₃ x₄ u := by
    unfold ivTreeTerm
    rw [gh_sum4]
    unfold ivRow
    ring
  by_cases hu : u ∈ boxFinset 4 (R ^ 3)
  · rw [ite_eq_left hu, add_zero]
    unfold tcBadF
    refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
    unfold GoodHarnack4Box
    simp only [hu, and_true, le_refl]
  · rw [ite_eq_right hu, hrow]
    have h0 : 0 ≤ ∑ x₁ ∈ B, ∑ x₂ ∈ B, ∑ x₃ ∈ B, ∑ x₄ ∈ B,
        (if GoodHarnack4 (adL R) x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [ivTreeTerm_nonneg]
    refine le_add_of_nonneg_of_le h0 (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_)
    unfold GoodHarnack4Box
    simp only [hu, and_false, ite_false, le_refl]

/-- `L(R)⁴ ≤ R`. -/
lemma tc_adL_pow_four_le (R : ℕ) : adL R ^ 4 ≤ R := by
  have h1 := Nat.sqrt_le' (Nat.sqrt R)
  have h2 := Nat.sqrt_le' R
  calc adL R ^ 4 = (Nat.sqrt (Nat.sqrt R) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt R) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ R := h2

/-- `1 ≤ L(R)` for `R ≥ 1`. -/
lemma tc_one_le_adL {R : ℕ} (hR : 1 ≤ R) : 1 ≤ adL R :=
  Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hR)

/-- Far-region arithmetic: `K X 216 / (4R) ≤ (54 · 256 K) L⁻³ m₂²` with
`X = (4R+1)⁸ L χ_R²`. -/
lemma tc_far_arith {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) :
    K * ((4 * R + 1 : ℝ) ^ 8 * adL R * ivBallChi R ^ 2) * (216 / ((4 * R : ℕ) : ℝ)) ≤
      54 * 256 * K / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 := by
  set L := adL R
  set c := ivBallChi R
  set T : ℝ := 2 * R + 1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast tc_one_le_adL hR
  have hL4 : (L : ℝ) ^ 4 ≤ R := by exact_mod_cast tc_adL_pow_four_le R
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hc : 0 ≤ c := (zero_le_one).trans (one_le_ivBallChi R)
  have hm2 : T ^ 4 * c ≤ ivBlockM2 R := ivBlockM2_ge R
  have hm2sq : (T ^ 4 * c) ^ 2 ≤ ivBlockM2 R ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm2 2
  have h41 : (4 * R + 1 : ℝ) ^ 8 ≤ 256 * T ^ 8 := by
    have : (4 * R + 1 : ℝ) ≤ 2 * T := by simp only [T]; linarith
    calc (4 * R + 1 : ℝ) ^ 8 ≤ (2 * T) ^ 8 := pow_le_pow_left₀ (by positivity) this 8
      _ = 256 * T ^ 8 := by ring
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
  have hR0 : (0 : ℝ) < 4 * R := by positivity
  have e : K * ((4 * R + 1 : ℝ) ^ 8 * L * c ^ 2) * (216 / (4 * R)) * (L : ℝ) ^ 3 =
      54 * K * (4 * R + 1 : ℝ) ^ 8 * c ^ 2 * ((L : ℝ) ^ 4 / R) := by
    field_simp; ring
  rw [e]
  have hq : (L : ℝ) ^ 4 / R ≤ 1 := by rw [div_le_one (by positivity)]; exact hL4
  have hX : 0 ≤ 54 * K * (4 * R + 1 : ℝ) ^ 8 * c ^ 2 := by positivity
  calc 54 * K * (4 * R + 1 : ℝ) ^ 8 * c ^ 2 * ((L : ℝ) ^ 4 / R)
      ≤ 54 * K * (4 * R + 1 : ℝ) ^ 8 * c ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hq hX
    _ ≤ 54 * K * (256 * T ^ 8) * c ^ 2 := by gcongr
    _ = 54 * 256 * K * (T ^ 4 * c) ^ 2 := by ring
    _ ≤ 54 * 256 * K * ivBlockM2 R ^ 2 := by gcongr

/-- Out-region arithmetic: `(4/3) 625 (R³+1)⁴ (A / (R³+1)²)⁴ ≤ K' L⁻³ m₂²` with
`A = (4R+1)⁴ · 4C`. -/
lemma tc_out_arith {C : ℝ} {R : ℕ} (hR : 1 ≤ R) :
    4 / 3 * (625 * ((R ^ 3 + 1 : ℕ) : ℝ) ^ 4 *
        ((4 * R + 1 : ℝ) ^ 4 * (4 * C) / ((R ^ 3 + 1 : ℕ) : ℝ) ^ 2) ^ 4) ≤
      4 / 3 * 625 * 2 ^ 16 * 256 * C ^ 4 * 3 ^ 8 / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 := by
  set L := adL R
  set c := ivBallChi R
  set T : ℝ := 2 * R + 1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast tc_one_le_adL hR
  have hLR : (L : ℝ) ≤ R := by exact_mod_cast adL_le R
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hc : 1 ≤ c := one_le_ivBallChi R
  have hm2 : T ^ 4 * c ≤ ivBlockM2 R := ivBlockM2_ge R
  have hm2sq : (T ^ 4 * c) ^ 2 ≤ ivBlockM2 R ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm2 2
  set Q : ℝ := ((R ^ 3 + 1 : ℕ) : ℝ)
  have hQ : (R : ℝ) ^ 3 ≤ Q := by simp only [Q]; push_cast; linarith
  have hQ0 : 0 < Q := by positivity
  have e : 4 / 3 * (625 * Q ^ 4 * ((4 * R + 1 : ℝ) ^ 4 * (4 * C) / Q ^ 2) ^ 4) =
      (4 / 3 * 625 * 256 * C ^ 4) * (4 * R + 1 : ℝ) ^ 16 / Q ^ 4 := by
    field_simp; ring
  rw [e]
  have hT : T ≤ 3 * R := by simp only [T]; linarith
  have h41 : (4 * R + 1 : ℝ) ^ 16 ≤ 2 ^ 16 * T ^ 16 := by
    have : (4 * R + 1 : ℝ) ≤ 2 * T := by simp only [T]; linarith
    calc (4 * R + 1 : ℝ) ^ 16 ≤ (2 * T) ^ 16 := pow_le_pow_left₀ (by positivity) this 16
      _ = 2 ^ 16 * T ^ 16 := by ring
  have hT8 : T ^ 8 ≤ 3 ^ 8 * (R : ℝ) ^ 8 := by
    calc T ^ 8 ≤ (3 * R) ^ 8 := pow_le_pow_left₀ (by positivity) hT 8
      _ = 3 ^ 8 * (R : ℝ) ^ 8 := by ring
  have hQ4 : (R : ℝ) ^ 12 ≤ Q ^ 4 := by
    calc (R : ℝ) ^ 12 = ((R : ℝ) ^ 3) ^ 4 := by ring
      _ ≤ Q ^ 4 := pow_le_pow_left₀ (by positivity) hQ 4
  have hL3 : (L : ℝ) ^ 3 * (R : ℝ) ^ 8 ≤ (R : ℝ) ^ 12 := by
    have h1 : (L : ℝ) ^ 3 ≤ (R : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hLR 3
    have h2 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
    have : (L : ℝ) ^ 3 ≤ (R : ℝ) ^ 4 := h1.trans h2
    calc (L : ℝ) ^ 3 * (R : ℝ) ^ 8 ≤ (R : ℝ) ^ 4 * (R : ℝ) ^ 8 := by gcongr
      _ = (R : ℝ) ^ 12 := by ring
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  set K0 : ℝ := 4 / 3 * 625 * 256 * C ^ 4
  have eR : 4 / 3 * 625 * 2 ^ 16 * 256 * C ^ 4 * 3 ^ 8 / (L : ℝ) ^ 3 * ivBlockM2 R ^ 2 =
      K0 * 2 ^ 16 * 3 ^ 8 * ivBlockM2 R ^ 2 / (L : ℝ) ^ 3 := by simp only [K0]; ring
  rw [eR, div_le_div_iff₀ (by positivity) hL0]
  have hK0 : 0 ≤ K0 := by positivity
  have hc2 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ hc
  calc K0 * (4 * R + 1 : ℝ) ^ 16 * (L : ℝ) ^ 3
      ≤ K0 * (2 ^ 16 * T ^ 16) * (L : ℝ) ^ 3 := by gcongr
    _ = K0 * 2 ^ 16 * T ^ 8 * ((L : ℝ) ^ 3 * T ^ 8) := by ring
    _ ≤ K0 * 2 ^ 16 * T ^ 8 * ((L : ℝ) ^ 3 * (3 ^ 8 * (R : ℝ) ^ 8)) := by gcongr
    _ = K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 * ((L : ℝ) ^ 3 * (R : ℝ) ^ 8) := by ring
    _ ≤ K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 * (R : ℝ) ^ 12 := by gcongr
    _ ≤ K0 * 2 ^ 16 * 3 ^ 8 * (T ^ 8 * c ^ 2) * Q ^ 4 := by
        have : 0 ≤ K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 := by positivity
        calc K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 * (R : ℝ) ^ 12
            ≤ K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 * Q ^ 4 := mul_le_mul_of_nonneg_left hQ4 this
          _ ≤ K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 * c ^ 2 * Q ^ 4 := by
              have : 0 ≤ K0 * 2 ^ 16 * 3 ^ 8 * T ^ 8 * Q ^ 4 := by positivity
              nlinarith
          _ = _ := by ring
    _ = K0 * 2 ^ 16 * 3 ^ 8 * (T ^ 4 * c) ^ 2 * Q ^ 4 := by ring
    _ ≤ K0 * 2 ^ 16 * 3 ^ 8 * ivBlockM2 R ^ 2 * Q ^ 4 := by gcongr
    _ = _ := by ring

open Classical in
/-- **Block-summed bad weight on every finite set of re-rooting points (0 Props):** for `R ≥ 2`,
`Σ_{u ∈ S} Σ_{x ∈ B_{2R}⁴, ¬ GoodHarnack4Box} Π G(u - x_i) ≤ K L(R)⁻³ m₂(R)²`. Three regions:
`u ∈ B_{4R}` (#150's near bound), `‖u‖_∞ > 4R` (`tc_far_pointwise`, the `χ_R²` cancels against
`m₂ ≥ (2R+1)⁴ χ_R`), `‖u‖_∞ > R³` (four infrared factors). -/
theorem tc_badF_sum_le : ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 2 ≤ R → ∀ S : Finset (Site 4),
    ∑ u ∈ S, tcBadF R u ≤ K / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 := by
  classical
  obtain ⟨Kn, hKn, hnear⟩ := goodHarnack4_badWeight_near_le
  obtain ⟨Kf, hKf, hfar⟩ := tc_far_pointwise
  obtain ⟨C, hC, hrowfar⟩ := tc_row_far_le
  refine ⟨Kn + 54 * 256 * Kf + 4 / 3 * 625 * 2 ^ 16 * 256 * C ^ 4 * 3 ^ 8, by positivity,
    fun R hR S => ?_⟩
  set B := boxFinset 4 (2 * R)
  set A : Site 4 → ℝ := fun u => ∑ x₁ ∈ B, ∑ x₂ ∈ B, ∑ x₃ ∈ B, ∑ x₄ ∈ B,
    (if GoodHarnack4 (adL R) x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u)
  have hA0 : ∀ u, 0 ≤ A u := fun u =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [ivTreeTerm_nonneg]
  have hR1 : 1 ≤ R := by omega
  -- split: tree part and out part
  have h1 : ∑ u ∈ S, tcBadF R u ≤ ∑ u ∈ S, A u +
      ∑ u ∈ S, (if u ∈ boxFinset 4 (R ^ 3) then 0 else ivRow R u ^ 4) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun u _ => tcBadF_le R u
  -- near
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun u => u ∈ boxFinset 4 (4 * R)) A
  have hnear' : ∑ u ∈ S.filter (fun u => u ∈ boxFinset 4 (4 * R)), A u ≤
      Kn / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 := by
    refine le_trans ?_ (hnear R hR1)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.1 hu).2)
      fun u _ _ => hA0 u
  -- far
  have hfar' : ∑ u ∈ S.filter (fun u => u ∉ boxFinset 4 (4 * R)), A u ≤
      54 * 256 * Kf / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 := by
    have hf : S.filter (fun u => u ∉ boxFinset 4 (4 * R)) =
        S.filter (fun u => 4 * R < supNorm4 u) := by
      refine Finset.filter_congr fun u _ => ?_
      rw [tc_mem_boxFinset_iff]; omega
    rw [hf]
    set X : ℝ := (4 * R + 1 : ℝ) ^ 8 * adL R * ivBallChi R ^ 2
    have hpt : ∀ u ∈ S.filter (fun u => 4 * R < supNorm4 u),
        A u ≤ Kf * X * (1 / (supNorm4 u : ℝ) ^ 5) := by
      intro u hu
      have hu' := (Finset.mem_filter.1 hu).2
      refine (gh_four_fold_le (adL R) R u).trans ((hfar R u hu').trans (le_of_eq ?_))
      ring
    have h4R : 1 ≤ 4 * R := by omega
    have hsh := tc_shell_sum_inv_five S h4R
    have hX : 0 ≤ Kf * X := by
      have := (zero_le_one).trans (one_le_ivBallChi R); positivity
    calc _ ≤ ∑ u ∈ S.filter (fun u => 4 * R < supNorm4 u), Kf * X * (1 / (supNorm4 u : ℝ) ^ 5) :=
          Finset.sum_le_sum hpt
      _ = Kf * X * ∑ u ∈ S.filter (fun u => 4 * R < supNorm4 u), 1 / (supNorm4 u : ℝ) ^ 5 := by
          rw [Finset.mul_sum]
      _ ≤ Kf * X * (216 / ((4 * R : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsh hX
      _ ≤ _ := tc_far_arith hKf.le hR1
  -- out
  have hout' : ∑ u ∈ S, (if u ∈ boxFinset 4 (R ^ 3) then 0 else ivRow R u ^ 4) ≤
      4 / 3 * 625 * 2 ^ 16 * 256 * C ^ 4 * 3 ^ 8 / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 := by
    have e : ∑ u ∈ S, (if u ∈ boxFinset 4 (R ^ 3) then 0 else ivRow R u ^ 4) =
        ∑ u ∈ S.filter (fun u => R ^ 3 + 1 ≤ supNorm4 u), ivRow R u ^ 4 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u ∈ boxFinset 4 (R ^ 3)
      · have := (tc_mem_boxFinset_iff u _).1 h
        rw [ite_eq_left h, ite_eq_right (by omega)]
      · have := (tc_mem_boxFinset_iff u _).not.1 h
        rw [ite_eq_right h, ite_eq_left (by omega)]
    rw [e]
    have h4R3 : 4 * R ≤ R ^ 3 := by
      have h2 : 4 ≤ R * R := Nat.mul_le_mul hR hR
      calc 4 * R ≤ R * R * R := Nat.mul_le_mul_right R h2
        _ = R ^ 3 := by ring
    refine le_trans (far_power_sum_le S (T := R ^ 3 + 1) (by omega)
      (A := (4 * R + 1 : ℝ) ^ 4 * (4 * C)) (by positivity) (f := ivRow R)
      (fun u => Finset.sum_nonneg fun _ _ => Gc_nonneg _) (fun u _ hu => ?_)
      (p := 4) (by norm_num)) (tc_out_arith (C := C) hR1)
    exact hrowfar R u (by omega)
  have htot := hsplit ▸ h1
  calc ∑ u ∈ S, tcBadF R u ≤ _ := h1
    _ = (∑ u ∈ S.filter (fun u => u ∈ boxFinset 4 (4 * R)), A u +
          ∑ u ∈ S.filter (fun u => u ∉ boxFinset 4 (4 * R)), A u) +
        ∑ u ∈ S, (if u ∈ boxFinset 4 (R ^ 3) then 0 else ivRow R u ^ 4) := by rw [hsplit]
    _ ≤ (Kn / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 +
          54 * 256 * Kf / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2) +
        4 / 3 * 625 * 2 ^ 16 * 256 * C ^ 4 * 3 ^ 8 / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 :=
        add_le_add (add_le_add hnear' hfar') hout'
    _ = _ := by ring

open Classical in
/-- **Part A (P35-C18a (a), 0 Props): the block-summed bad weight.** With the good predicate
`GoodHarnack4Box`, `InfVol4BlockBadWeight5` holds with `η'(R) = K / L(R)³ → 0`. -/
theorem blockBadWeight5_goodHarnack4Box : ∃ K : ℝ, 0 < K ∧
    InfVol4BlockBadWeight5 adL (fun R _ => GoodHarnack4Box R) (fun R => K / (adL R : ℝ) ^ 3) := by
  classical
  obtain ⟨K, hK, hsum⟩ := tc_badF_sum_le
  refine ⟨K, hK, blockBadWeight5_of_ivTree ?_⟩
  filter_upwards [eventually_ge_atTop 2] with R hR
  set B := boxFinset 4 (2 * R)
  set bad : Site 4 → Site 4 → Site 4 → Site 4 → Site 4 → ℝ := fun a b c d u =>
    if GoodHarnack4Box R a b c d u then 0 else ivTreeTerm a b c d u
  have hbad0 : ∀ a b c d u, 0 ≤ bad a b c d u := fun a b c d u => by
    simp only [bad]; split_ifs <;> simp [ivTreeTerm_nonneg]
  calc ∑ x₁ : {v // v ∈ B}, ∑ x₂ : {v // v ∈ B}, ∑ x₃ : {v // v ∈ B}, ∑ x₄ : {v // v ∈ B},
        (if IvSeparated4 (adL R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ∑' u, bad x₁.1 x₂.1 x₃.1 x₄.1 u else 0)
      ≤ ∑ x₁ : {v // v ∈ B}, ∑ x₂ : {v // v ∈ B}, ∑ x₃ : {v // v ∈ B}, ∑ x₄ : {v // v ∈ B},
          ∑' u, bad x₁.1 x₂.1 x₃.1 x₄.1 u := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
        split_ifs
        · exact le_rfl
        · exact tsum_nonneg fun u => hbad0 _ _ _ _ u
    _ = ∑' u, ∑ x₁ : {v // v ∈ B}, ∑ x₂ : {v // v ∈ B}, ∑ x₃ : {v // v ∈ B},
          ∑ x₄ : {v // v ∈ B}, bad x₁.1 x₂.1 x₃.1 x₄.1 u :=
        sum4_tsum_comm (V := {v // v ∈ B}) (fun a b c d u => bad a.1 b.1 c.1 d.1 u)
          fun a b c d => summable_ivTreeTerm_bad _ a.1 b.1 c.1 d.1
    _ = ∑' u, tcBadF R u := by
        refine tsum_congr fun u => ?_
        exact tc_sum4_coe B (fun a b c d => bad a b c d u)
    _ ≤ K / (adL R : ℝ) ^ 3 * ivBlockM2 R ^ 2 :=
        Real.tsum_le_of_sum_le (fun u => tcBadF_nonneg R u) fun S => hsum R hR S

/-- The rate `K / L(R)³` of Part A tends to `0` (#150's `tendsto_const_div_adL_cube`). -/
theorem tendsto_tc_badRate (K : ℝ) : Tendsto (fun R => K / (adL R : ℝ) ^ 3) atTop (𝓝 0) :=
  tendsto_const_div_adL_cube K

end BadWeight

/-! ## Part C. Core 1: `ShellLowerCoreHyp` and the box shell first moment -/

section ShellCore

open Classical in
/-- **Core 1 (`ShellLowerCoreHyp`).** The statement of #151's `dce_shell_lower`, as a Prop over
every finite ferromagnetic graph: for vertex sets `S, T` and vertices `x₁, u, v, x₂`,
`Z^{x₁u, ux₂}[u ↔_S v ∧ v ↔_T x₁]
  ≥ Z₀² G(u,x₂) (G(x₁,v)G(u,v) - G(x₁,v)(G - G_S)(u,v) - (G - G_T)(x₁,v) G(u,v))`.
#151 derives it from `DoubleCurrentSourceMono`, which is false (Wave 30 planner audit); this core
needs only connectivity source monotonicity, `(M1)` and `(M2)`. The `Hyp` suffix keeps it apart
from the same statement as named in P35-C18b's file. -/
def ShellLowerCoreHyp : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (S T : Finset W) (x₁ u v x₂ : W),
      (currentSum H β J ∅) ^ 2 * twoPt H β J u x₂ *
          (twoPt H β J x₁ v * twoPt H β J u v -
            twoPt H β J x₁ v * (twoPt H β J u v - twoPt H β (couplingIn J S) u v) -
            (twoPt H β J x₁ v - twoPt H β (couplingIn J T) x₁ v) * twoPt H β J u v) ≤
        doubleCurrentEventSum H β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => ConnIn H S m u v ∧ ConnIn H T m v x₁)

/-- `ShellLowerCoreHyp` is the conclusion of #151's `dce_shell_lower`; this records only that it is
no stronger than #151's (false) hypothesis. Nothing below uses this direction. -/
theorem shellLowerCoreHyp_of_sourceMono (hSM : DoubleCurrentSourceMono) : ShellLowerCoreHyp :=
  fun _ _ _ H _ _ _ hβ hJ S T x₁ u v x₂ => dce_shell_lower H hSM hβ hJ S T x₁ u v x₂

open Classical in
/-- **Per-vertex box lower bound:** under `ShellLowerCoreHyp`, if
`G(u,v) - G_{B(u,r₂)}(u,v) ≤ ε_S`, `G(v,x) - G_{B_n ∖ B(u,r₁)}(v,x) ≤ ε_T G(u,x)` and
`c_H G(u,x) ≤ G(v,x) ≤ M_H G(u,x)`, then
`Z^{xu,uy}[E(x,v)] ≥ Z₀² G(u,y) G(u,x) ((c_H - ε_T) G(u,v) - M_H ε_S)_+`. -/
theorem dce_ivShellPair_ge_coreHyp (hcore : ShellLowerCoreHyp) {n : ℕ}
    (u x y v : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) {εS εT cH MH : ℝ} (hεS : 0 ≤ εS)
    (hS : ivG n u v - twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ≤ εS)
    (hT : ivG n v x - twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v x ≤
        εT * ivG n u x)
    (hH : cH * ivG n u x ≤ ivG n v x ∧ ivG n v x ≤ MH * ivG n u x) :
    (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 * ivG n u y * ivG n u x *
        max ((cH - εT) * ivG n u v - MH * εS) 0 ≤
      doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc u y)
        (ivShellPairEvent n u r₁ r₂ x v) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have h := hcore _ G _ _ hβ hJ (ivBallSet n u r₂) (ivOutSet n u r₁) x u v y
  rw [twoPt_comm_fm G _ _ x v, twoPt_comm_fm G _ (couplingIn _ _) x v] at h
  have hD := doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x u) (pairSrc u y)
    (ivShellPairEvent n u r₁ r₂ x v)
  have hZ := sq_nonneg (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅)
  have huy : 0 ≤ ivG n u y := twoPt_nonneg_fm G hβ hJ u y
  have hux : 0 ≤ ivG n u x := twoPt_nonneg_fm G hβ hJ u x
  have huv : 0 ≤ ivG n u v := twoPt_nonneg_fm G hβ hJ u v
  have hvx : 0 ≤ ivG n v x := twoPt_nonneg_fm G hβ hJ v x
  rcases le_total ((cH - εT) * ivG n u v - MH * εS) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero]
    exact hD
  rw [max_eq_left hpos]
  have hbr : ivG n u x * ((cH - εT) * ivG n u v - MH * εS) ≤
      ivG n v x * ivG n u v -
        ivG n v x * (ivG n u v - twoPt G (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling G) (ivBallSet n u r₂)) u v) -
        (ivG n v x - twoPt G (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling G) (ivOutSet n u r₁)) v x) * ivG n u v := by
    nlinarith [mul_le_mul_of_nonneg_right hH.1 huv, mul_le_mul_of_nonneg_left hS hvx,
      mul_le_mul_of_nonneg_right hT huv, mul_le_mul_of_nonneg_right hH.2 hεS]
  have hK := mul_nonneg hZ huy
  calc _ = (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅) ^ 2 * ivG n u y *
        (ivG n u x * ((cH - εT) * ivG n u v - MH * εS)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbr hK
    _ ≤ _ := h
    _ = _ := by unfold ivShellPairEvent; congr

open Classical in
/-- **Box shell first-moment lower bound (P35-C17b, (c), box form):** under
`DoubleCurrentSourceMono`, there are `C₁, C₂ ≥ 0` (those of `box4G_sub_ball_le_inv` and
`box4G_sub_outside_le_harnack`) such that at `β_c(4)` on every `B_n`: if `W` lies in the block
annuli `B`, `r₁² ≤ ‖v - u‖_∞ ≤ r₂ / 2` on `W`, the sources `x₁, x₃` are at distance
`≥ max r₁ (r₂ - 1)` from `u`, the ball Harnack `G(y,x) ≤ M G(u,x)` holds on `B(u,r₁)` and the
Harnack comparison `c_H G(u,x) ≤ G(v,x) ≤ M_H G(u,x)` holds on `W` (for `x = x₁, x₃`), then with
`a = c_H - C₂ M / r₁ ≥ 0` and `δ = M_H C₁ / r₂`,

  `(a² Σ_W G(u,v)² - 2 a δ Σ_W G(u,v)) Z_u[1] ≤ Z_u[N^{sh}_W]`. -/
theorem box_shellFirstMoment_ge_coreHyp (hcore : ShellLowerCoreHyp) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
      (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ) (M cH MH : ℝ),
      2 ≤ r₁ → 2 ≤ r₂ → W ⊆ (B.biUnion fun k => ivAnnulus n u.1 k) →
      (∀ v ∈ W, r₁ ^ 2 ≤ supDist u.1 v.1 ∧ 2 * supDist u.1 v.1 ≤ r₂) →
      (∀ x, x = x₁ ∨ x = x₃ → r₁ ≤ supDist u.1 x.1 ∧ r₂ ≤ supDist u.1 x.1 + 1) →
      0 ≤ M → 0 ≤ MH →
      (∀ x, x = x₁ ∨ x = x₃ → ∀ y : {v // v ∈ boxFinset 4 n}, supDist u.1 y.1 < r₁ →
        ivG n y x ≤ M * ivG n u x) →
      (∀ x, x = x₁ ∨ x = x₃ → ∀ v ∈ W, cH * ivG n u x ≤ ivG n v x ∧ ivG n v x ≤ MH * ivG n u x) →
      0 ≤ cH - C₂ * M / r₁ →
      ((cH - C₂ * M / r₁) ^ 2 * ∑ v ∈ W, ivG n u v ^ 2 -
          2 * (cH - C₂ * M / r₁) * (MH * C₁ / r₂) * ∑ v ∈ W, ivG n u v) *
          wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) := by
  obtain ⟨C₁, hC₁, hball⟩ := box4G_sub_ball_le_inv
  obtain ⟨C₂, hC₂, hout⟩ := box4G_sub_outside_le_harnack
  refine ⟨C₁, C₂, hC₁, hC₂, fun n x₁ x₂ x₃ x₄ u W B r₁ r₂ M cH MH hr₁ hr₂ hWB hW hx hM hMH
    hHb hH ha => ?_⟩
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set a := cH - C₂ * M / r₁ with ha_def
  set Z := currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅
  have hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂ := fun v hv => by
    obtain ⟨h1, h2⟩ := hW v hv
    have := Nat.le_self_pow two_ne_zero r₁
    constructor <;> omega
  have hεS : 0 ≤ C₁ / r₂ := by positivity
  -- the per-vertex bound for one source pair
  have hper : ∀ x y, (x = x₁ ∨ x = x₃) → ∀ v ∈ W,
      Z ^ 2 * ivG n u y * ivG n u x * max (a * ivG n u v - MH * C₁ / r₂) 0 ≤
        doubleCurrentEventSum G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u) (pairSrc u y)
          (ivShellPairEvent n u r₁ r₂ x v) := by
    intro x y hxx v hv
    obtain ⟨h1, h2⟩ := hW v hv
    obtain ⟨hx1, _⟩ := hx x hxx
    have hS := (hball n u v r₂ hr₂ h2).2
    have hT := (hout n u v x r₁ M hr₁ h1 hx1 hM fun y hy => by
      simpa only [twoPt_eq_twoPointJ] using hHb x hxx y hy).2
    simp only [← twoPt_eq_twoPointJ] at hS hT
    have := dce_ivShellPair_ge_coreHyp hcore u x y v r₁ r₂ hεS hS (εT := C₂ * M / r₁)
      hT (hH x hxx v hv)
    rw [ha_def]
    simpa only [mul_div_assoc] using this
  have hone := wInt_reRooted_one_eq G hβ hJ x₁ x₂ x₃ x₄ u
  rw [twoPt_comm_fm G _ _ x₁ u, twoPt_comm_fm G _ _ x₃ u] at hone
  set K := Z ^ 2 * ivG n u x₂ * ivG n u x₁ * (Z ^ 2 * ivG n u x₄ * ivG n u x₃) with hK_def
  have hg : ∀ a b, 0 ≤ ivG n a b := fun a b => twoPt_nonneg_fm G hβ hJ a b
  have hK1 : 0 ≤ Z ^ 2 * ivG n u x₂ * ivG n u x₁ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hg _ _)) (hg _ _)
  have hK3 : 0 ≤ Z ^ 2 * ivG n u x₄ * ivG n u x₃ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hg _ _)) (hg _ _)
  have hK0 : 0 ≤ K := mul_nonneg hK1 hK3
  have hone' : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) = K := by
    rw [hone, hK_def]; ring
  have hsum : ((a ^ 2 * ∑ v ∈ W, ivG n u v ^ 2 -
        2 * a * (MH * C₁ / r₂) * ∑ v ∈ W, ivG n u v)) * K =
      ∑ v ∈ W, K * (a ^ 2 * ivG n u v ^ 2 - 2 * a * (MH * C₁ / r₂) * ivG n u v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hone', hsum]
  refine le_trans (Finset.sum_le_sum fun v hv => ?_)
    (wInt_ivRW_wideShell_ge_sum x₁ x₂ x₃ x₄ u W B r₁ r₂ hWB hWr (hx x₁ (Or.inl rfl)).2
      (hx x₃ (Or.inr rfl)).2)
  have p1 := hper x₁ x₂ (Or.inl rfl) v hv
  have p3 := hper x₃ x₄ (Or.inr rfl) v hv
  have hmax := sq_sub_le_max_sq (δ := MH * C₁ / r₂) ha (twoPt_nonneg_fm G hβ hJ u v)
  have hm0 := le_max_right (a * ivG n u v - MH * C₁ / r₂) 0
  calc K * (a ^ 2 * ivG n u v ^ 2 - 2 * a * (MH * C₁ / r₂) * ivG n u v)
      ≤ K * max (a * ivG n u v - MH * C₁ / r₂) 0 ^ 2 := by
        exact mul_le_mul_of_nonneg_left hmax hK0
    _ = (Z ^ 2 * ivG n u x₂ * ivG n u x₁ * max (a * ivG n u v - MH * C₁ / r₂) 0) *
        (Z ^ 2 * ivG n u x₄ * ivG n u x₃ * max (a * ivG n u v - MH * C₁ / r₂) 0) := by
        rw [hK_def]; ring
    _ ≤ _ := mul_le_mul p1 p3 (mul_nonneg hK3 hm0)
        (le_trans (mul_nonneg hK1 hm0) p1)

end ShellCore

/-! ## Part D. Core 2: `K3Perm6BoundHyp` -/

section K3Core

open Classical in
/-- **Core 2 (`K3Perm6BoundHyp C₃`).** On every finite ferromagnetic graph,
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ C₃ Z(∅)² Σ_{π ∈ S₃(u,v,w)} G(x,π₁) G(π₁,π₂) G(π₂,π₃) G(π₃,y)`.
Any constant `C₃` serves the second moment; #149's `K3ClusterSlack` gives `C₃ = 1`. -/
def K3Perm6BoundHyp (C₃ : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ x y u v w : W,
      doubleCurrentEventSum H β J (pairSrc x u) (pairSrc u y)
          (fun m => CurrentConnected H m u v ∧ CurrentConnected H m u w) ≤
        C₃ * (currentSum H β J ∅ ^ 2 * mpPerm6 H β J x y u v w)

/-- **`K3ClusterSlack` everywhere gives `K3Perm6BoundHyp 1`** (#149's six-permutation reduction). -/
theorem k3Perm6BoundHyp_one_of_clusterSlack
    (h : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
      ∀ x y u v w : W, K3ClusterSlack H β J x y u v w) :
    K3Perm6BoundHyp 1 := fun W _ _ H _ β J hβ hJ x y u v w => by
  rw [one_mul]
  exact mp_k3_le_perm6_of_clusterSlack H hβ hJ x y u v w (h W H β J hβ hJ x y u v w)

/-- `K3Perm6BoundHyp` is monotone in the constant. -/
theorem K3Perm6BoundHyp.mono {C₃ C₃' : ℝ} (h : K3Perm6BoundHyp C₃) (hC : C₃ ≤ C₃') :
    K3Perm6BoundHyp C₃' :=
  fun W _ _ H _ β J hβ hJ x y u v w => by
    refine (h W H β J hβ hJ x y u v w).trans (mul_le_mul_of_nonneg_right hC ?_)
    exact mul_nonneg (sq_nonneg _) (by
      unfold mpPerm6
      have t := mp_twoPt_nonneg H hβ hJ
      have := t x u; have := t u v; have := t v w; have := t w y; have := t u w; have := t w v
      have := t v y; have := t x v; have := t v u; have := t u y; have := t x w; have := t w u
      positivity)

end K3Core

/-! ## Part F. The second moment on Core 2 -/

section SecondMomentCore

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Re-rooted wide second moment with a `k = 3` constant `C₃`** (#149's
`mp_reRooted_secondMoment_le` with the six-permutation bound up to `C₃`).
Under #111's re-rooted weight (sources `x₁x₂, ∅, x₃x₄, ∅`, weighted by `u ∈ C₁ ∩ C₂`), if the
six-permutation bound holds for `(x₁,x₂)` and `(x₃,x₄)` at all `v, v' ∈ W` and Harnack holds on `W`,
`Z_u[N_W²] ≤ 12 C₃² M₁M₂M₃M₄ · Z_u[1] · (2 Σ_{v,v'∈W} G(u,v)² G(v,v')² + (Σ_{v∈W} G(u,v)²)²)`. -/
theorem mp_reRooted_secondMoment_le_C3 {C₃ : ℝ} (hC₃ : 0 ≤ C₃) {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V)
    {M₁ M₂ M₃ M₄ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄)
    (hH₁ : ∀ z ∈ W, twoPt G β J x₁ z ≤ M₁ * twoPt G β J x₁ u)
    (hH₂ : ∀ z ∈ W, twoPt G β J z x₂ ≤ M₂ * twoPt G β J u x₂)
    (hH₃ : ∀ z ∈ W, twoPt G β J x₃ z ≤ M₃ * twoPt G β J x₃ u)
    (hH₄ : ∀ z ∈ W, twoPt G β J z x₄ ≤ M₄ * twoPt G β J u x₄)
    (hk₁ : ∀ v ∈ W, ∀ v' ∈ W, doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') ≤
      C₃ * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x₁ x₂ u v v'))
    (hk₂ : ∀ v ∈ W, ∀ v' ∈ W, doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') ≤
      C₃ * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x₃ x₄ u v v')) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) ≤
      12 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) *
        (2 * ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2 +
          (∑ v ∈ W, twoPt G β J u v ^ 2) ^ 2) := by
  have t0 := mp_twoPt_nonneg G hβ hJ
  rw [wInt_reRooted_pairConnCount_sq_eq G hβ hJ, wInt_reRootedWeight_one G hβ hJ,
    mp_dce_conn_source, mp_dce_conn_source]
  set Z := currentSum G β J ∅
  set P₁ := twoPt G β J x₁ u * twoPt G β J u x₂
  set P₂ := twoPt G β J x₃ u * twoPt G β J u x₄
  set X : V → V → ℝ := fun v v' => twoPt G β J u v * twoPt G β J v v' +
    twoPt G β J u v' * twoPt G β J v' v + twoPt G β J u v * twoPt G β J u v'
  have hP₁ : 0 ≤ P₁ := mul_nonneg (t0 _ _) (t0 _ _)
  have hP₂ : 0 ≤ P₂ := mul_nonneg (t0 _ _) (t0 _ _)
  have hX : ∀ v v', 0 ≤ X v v' := fun v v' => by
    simp only [X]
    exact add_nonneg (add_nonneg (mul_nonneg (t0 _ _) (t0 _ _)) (mul_nonneg (t0 _ _) (t0 _ _)))
      (mul_nonneg (t0 _ _) (t0 _ _))
  -- each pair factor
  have hQ : ∀ v ∈ W, ∀ v' ∈ W,
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') *
        doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') ≤
      (C₃ * (Z ^ 2 * (2 * M₁ * M₂ * P₁ * X v v'))) *
        (C₃ * (Z ^ 2 * (2 * M₃ * M₄ * P₂ * X v v'))) := by
    intro v hv v' hv'
    have e₁ := (hk₁ v hv v' hv').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mpPerm6_le_harnack G hβ hJ x₁ x₂ u v v' hM₁ hM₂ (hH₁ v hv) (hH₁ v' hv') (hH₂ v hv)
        (hH₂ v' hv')) (sq_nonneg Z)) hC₃)
    have e₂ := (hk₂ v hv v' hv').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mpPerm6_le_harnack G hβ hJ x₃ x₄ u v v' hM₃ hM₄ (hH₃ v hv) (hH₃ v' hv') (hH₄ v hv)
        (hH₄ v' hv')) (sq_nonneg Z)) hC₃)
    exact mul_le_mul e₁ e₂ (doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _)
      (mul_nonneg hC₃ (mul_nonneg (sq_nonneg Z) (by have := hX v v'; positivity)))
  -- `X² ≤ 3 (t₁² + t₂² + t₃²)`
  have hXsq : ∀ v v', X v v' ^ 2 ≤ 3 * ((twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
      (twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
      (twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2)) := by
    intro v v'
    simp only [X]
    nlinarith [sq_nonneg (twoPt G β J u v * twoPt G β J v v' -
        twoPt G β J u v' * twoPt G β J v' v),
      sq_nonneg (twoPt G β J u v * twoPt G β J v v' - twoPt G β J u v * twoPt G β J u v'),
      sq_nonneg (twoPt G β J u v' * twoPt G β J v' v - twoPt G β J u v * twoPt G β J u v')]
  have hswap : ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2 =
      ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2 := Finset.sum_comm
  have hprod : ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2 =
      (∑ v ∈ W, twoPt G β J u v ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hM : 0 ≤ M₁ * M₂ * M₃ * M₄ := by positivity
  calc ∑ v ∈ W, ∑ v' ∈ W, _ ≤ ∑ v ∈ W, ∑ v' ∈ W,
        (C₃ * (Z ^ 2 * (2 * M₁ * M₂ * P₁ * X v v'))) *
          (C₃ * (Z ^ 2 * (2 * M₃ * M₄ * P₂ * X v v'))) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun v' hv' => hQ v hv v' hv'
    _ = 4 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) * (Z ^ 2 * P₁ * (Z ^ 2 * P₂)) *
          ∑ v ∈ W, ∑ v' ∈ W, X v v' ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        ring
    _ ≤ 4 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) * (Z ^ 2 * P₁ * (Z ^ 2 * P₂)) *
          ∑ v ∈ W, ∑ v' ∈ W, 3 * ((twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
            (twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
            (twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2)) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => hXsq v v') ?_
        have : 0 ≤ Z ^ 2 * P₁ * (Z ^ 2 * P₂) := by positivity
        positivity
    _ = 12 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) * (Z ^ 2 * P₁ * (Z ^ 2 * P₂)) *
          (2 * ∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2 +
            (∑ v ∈ W, twoPt G β J u v ^ 2) ^ 2) := by
        have e : ∑ v ∈ W, ∑ v' ∈ W, 3 * ((twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
            (twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
            (twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2)) =
            3 * (∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J v v' ^ 2) +
              3 * (∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v' ^ 2 * twoPt G β J v' v ^ 2) +
              3 * (∑ v ∈ W, ∑ v' ∈ W, twoPt G β J u v ^ 2 * twoPt G β J u v' ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e, hswap, hprod]
        ring
    _ = _ := rfl

end SecondMomentCore

section SecondMomentCoreBox

open Classical in
/-- **4D wide second moment with a `k = 3` constant `C₃`** (#149's `box4_reRooted_secondMoment_le`).
In `B_n` at `β_c(4)`, for `W` inside `B(u, r₂)`, Harnack `G_n(x_i, z) ≤ M_i G_n(x_i, u)` on `W`
(`M_i ≥ 1`) and the six-permutation bound for both source pairs on `W`,
`Z_u[N_W²] ≤ 36 C₃² M₁M₂M₃M₄ · B_n(u,W) · B(2 r₂) · Z_u[1]`, with `B_n(u,W) = Σ_{v ∈ W} G_n(u,v)²`
and `B(L) = ivBubble4 L`; uniform in `n`. -/
theorem box4_reRooted_secondMoment_le_C3 {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (n : ℕ)
    (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₂ : ℕ) (hW : ∀ v ∈ W, supDist u.1 v.1 ≤ r₂)
    {M₁ M₂ M₃ M₄ : ℝ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄)
    (hH₁ : ∀ z ∈ W, box4G n x₁ z ≤ M₁ * box4G n x₁ u)
    (hH₂ : ∀ z ∈ W, box4G n z x₂ ≤ M₂ * box4G n u x₂)
    (hH₃ : ∀ z ∈ W, box4G n x₃ z ≤ M₃ * box4G n x₃ u)
    (hH₄ : ∀ z ∈ W, box4G n z x₄ ≤ M₄ * box4G n u x₄)
    (hk₁ : ∀ v ∈ W, ∀ v' ∈ W,
      doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ u) (pairSrc u x₂)
          (fun m => CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
            CurrentConnected (graphS 4 (boxFinset 4 n)) m u v') ≤
        C₃ * (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ^ 2 *
          mpPerm6 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₁ x₂ u v v'))
    (hk₂ : ∀ v ∈ W, ∀ v' ∈ W,
      doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₃ u) (pairSrc u x₄)
          (fun m => CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
            CurrentConnected (graphS 4 (boxFinset 4 n)) m u v') ≤
        C₃ * (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅ ^ 2 *
          mpPerm6 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ x₄ u v v')) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
      36 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) * (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * r₂) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ : (0 : ℝ) ≤ Ising.betaC 4 := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have h := mp_reRooted_secondMoment_le_C3 G hC₃ hβ hJ x₁ x₂ x₃ x₄ u W hM₁ hM₂ hM₃ hM₄ hH₁ hH₂ hH₃
    hH₄ hk₁ hk₂
  set B := ∑ v ∈ W, box4G n u v ^ 2
  set I := ivBubble4 (2 * r₂)
  have hZ1 : 0 ≤ wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) :=
    wInt_nonneg (reRootedWeight_nonneg G hβ hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDB : ∑ v ∈ W, ∑ v' ∈ W, box4G n u v ^ 2 * box4G n v v' ^ 2 ≤ B * I := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (box4_ballBubble_le n u W r₂ hW v (hW v hv)) (sq_nonneg _)
  have hBI : B ≤ I := by
    refine le_trans ?_ (box4Bubble_le_ivBubble4 n u (2 * r₂))
    unfold box4Bubble
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun _ _ _ => sq_nonneg _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hW v hv).trans (by omega)⟩
  have hsum : 2 * ∑ v ∈ W, ∑ v' ∈ W, box4G n u v ^ 2 * box4G n v v' ^ 2 + B ^ 2 ≤ 3 * (B * I) := by
    nlinarith [mul_le_mul_of_nonneg_left hBI hB]
  have hM : 0 ≤ M₁ * M₂ * M₃ * M₄ := by positivity
  refine h.trans ?_
  calc 12 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) *
        (2 * ∑ v ∈ W, ∑ v' ∈ W, box4G n u v ^ 2 * box4G n v v' ^ 2 + B ^ 2)
      ≤ 12 * (C₃ ^ 2 * (M₁ * M₂ * M₃ * M₄)) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) *
          (3 * (B * I)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end SecondMomentCoreBox

section SecondMomentCoreAdaptive

open Classical in
/-- **The uniform wide second moment on Core 2 (P35-C18a (b), `pairConnCount` form).** #150's
`box4_adaptive_secondMoment_le` with `K3Perm6BoundHyp C₃` in place of per-window
`K3ClusterSlack`. There is `C' > 0` (`C' = 2 + 625 C²`, #148) such that, for every `C₃ ≥ 0` with
`K3Perm6BoundHyp C₃`, on the infinite-bubble branch, for every fixed box `B_M`, eventually in `n`:
for every `R`, `j ∈ T_adapt(R)` and every `GoodHarnack4 (L(R))` quintuple `x₁, …, x₄, u ∈ B_M`,
`Z_u[N_{W_j}²] ≤ 36 · 3⁴ · C₃² · C' · B(W_j)² · Z_u[1]`. -/
theorem box4_adaptive_secondMoment_le_coreHyp :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ →
      ∀ (_ : ¬ Summable fun z : Site 4 => Gc z ^ 2) (M : ℕ),
      ∀ᶠ n in atTop, ∀ (R j : ℕ), j ∈ adT R →
      ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
        x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
        x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
        GoodHarnack4 (adL R) x₁.1 x₂.1 x₃.1 x₄.1 u.1 →
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
            (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) (adWindowSet n u j) u
              (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
          36 * 3 ^ 4 * C₃ ^ 2 * C' * adBub j ^ 2 * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  obtain ⟨C', hC', hdbl⟩ := exists_ivBubble4_two_adWhi_le
  refine ⟨C', hC', fun {C₃} hC₃ hk3 hS M => ?_⟩
  filter_upwards [goodHarnackPt_box M] with n hn R j hj x₁ x₂ x₃ x₄ u hx₁ hx₂ hx₃ hx₄ hu hg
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
  have hβ4 : (0 : ℝ) ≤ Ising.betaC 4 := betaC_four_pos.le
  have hJ4 : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  have h := box4_reRooted_secondMoment_le_C3 hC₃ n x₁ x₂ x₃ x₄ u W (adWhi j) hWr
    h3 h3 h3 h3 hH₁ hH₂ hH₃ hH₄
    (fun v _ v' _ => hk3 _ (graphS 4 (boxFinset 4 n)) _ _ hβ4 hJ4 x₁ x₂ u v v')
    (fun v _ v' _ => hk3 _ (graphS 4 (boxFinset 4 n)) _ _ hβ4 hJ4 x₃ x₄ u v v')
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
  have e : 36 * (C₃ ^ 2 * (3 * 3 * 3 * 3)) * (∑ v ∈ W, box4G n u v ^ 2) *
      ivBubble4 (2 * adWhi j) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) = 36 * 3 ^ 4 * C₃ ^ 2 *
        ((∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * adWhi j)) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by ring
  rw [e]
  calc 36 * 3 ^ 4 * C₃ ^ 2 * ((∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * adWhi j)) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1)
      ≤ 36 * 3 ^ 4 * C₃ ^ 2 * (adBub j * (C' * adBub j)) *
          wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
        gcongr
    _ = _ := by ring

end SecondMomentCoreAdaptive

/-! ## Part E. The master headline -/

section Headline

open Classical in
/-- **Master headline, bad weight discharged (P35-C18a (d), PARTIAL).** #152's two-branch
block-summed theorem with the good predicate `GoodHarnack4Box` and Part A's 0-Prop bad weight:
the 4D critical block cumulant ratio `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`, given the 5-point
first and second moment Props on `GoodHarnack4Box` points and `InfVol4BallMergePieces` (Core 3),
each only on the infinite-bubble branch. -/
theorem adc_4d_three_core_headline_of_moments
    {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R)
        (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R)
        (fun _ j => adBub j) C ηU)
    (hpieces : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨K, hK, hbad⟩ := blockBadWeight5_goodHarnack4Box
  exact adc_4d_block_wick_two_branch_summed5_of_mergePieces hc hC hc₁ hc₁₁ hηL hηU
    (fun R => div_nonneg hK.le (by positivity)) hηLt hηUt (tendsto_tc_badRate K) δ ε₁ ε₂ hδ
    hε₁ hε₂ hδεt hlow hup (fun _ => hbad) hpieces

end Headline

end Triviality
end Ising
end StatMech
