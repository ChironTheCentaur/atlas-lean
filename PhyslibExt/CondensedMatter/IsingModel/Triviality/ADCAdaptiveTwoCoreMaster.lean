/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreClosure
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCoverAndClusterCrossings

/-!
# The adaptive two-core master (P35-C21a)

The P35-C19a two-core headline (#157) rested on two new Props, `InfVol4AdShellOneSided5` (θ → 0)
and `InfVol4AdOffClusterUpper5` (η → 0). Its tower had no room for fourth-power sub-annuli inside
the shell. This file builds a second adaptive tower whose shell carries fourth-power sub-annuli on
both sides of the bubble window. It then proves both Props on that tower from #159 and #161 and
assembles a headline with no new Props.

## Main results

* `t2A`, `t2Win`, `t2Rlo`, `t2Rhi`, `t2Out`, `t2RI`, `t2RO`, `t2RM`, `t2J`, `t2T`, `t2M`
  (**tower 2**). Exponents are in base 4. The sub-annulus step `t2Step e = 4 b(e)` (with
  `b = adBNext`) gives `t_{i+1} ≥ t_i⁴ + 1`, and the sub-window `[4^{2e}, 4^{b(e)})` has bubble
  `≥ 1` on the infinite-bubble branch. Block `j` has:
  * the inner shell radius `rlo = 4^{a_j}`;
  * `j + 2` inner sub-annuli in `[rlo + 2, wlo]`;
  * the bubble window `[4^{2w}, 4^{b(w)})`;
  * `j + 2` outer sub-annuli in `[whi + 1, rhi - 1]`;
  * `j + 2` mixing sub-annuli in `[rhi, ρout]`.

  Every scale condition of the generic chain is proved, and `J(R) → ∞`.
* `offClusterUpperOn_of_box` and `tendsto_t2_offRate`: part (b). `InfVol4AdOffClusterUpper5` is
  proved on any tower (C_D = 1) through #161's `ivPairOffClusterCrossing_le` on the outer piece
  `[whi + 1, rhi - 1]`. Its rate tends to `0` on tower 2, because `rhi - 1 ≥ whi¹²` there and the
  new `offClusterK_le_wide` gives `offClusterK C s ρ ≤ 746496 C² s³ / (ρ - 1)`.
* `shellOneSidedOn_of_goodMerge2`: part (c). The one-sided Prop follows from two-source good
  merges on the inner and outer sub-annuli, with `θ = 2 (err_I + err_O)`. The merges come from
  `InfVol4BallInterMixing2` and `InfVol4InterClusterTwoCrossings2`
  (`goodMerge2_of_mixing_cluster`).
* `firstMomentLower5_on_of_oneSided` and `secondMomentUpper5_on_of_offCluster`: #157's `hlo` and
  `hup` on any tower of doubling windows.
* `adc_4d_two_core_master`: part (d). The output is `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`. It
  needs Core 2 (`K3Perm6BoundHyp C₃`). On the infinite-bubble branch it also needs
  `InfVol4BallInterMixing2` and `InfVol4InterClusterTwoCrossings2` on the three sub-annulus
  families of tower 2, with shared rates such that `Σ_{i<M} (δm + ε₁ + M² θ_D') → 0`. The
  Markov threshold is `τ = 1/M²`, and the off-cluster constants `κ = 746496 C² / 4^{J/2}` are
  proved internally.

## Planner claims checked

* "The headline rests on K2SlackRestrictMono": **not in this base.** #160
  (`K2SlackRestrictMono → K3Perm6Bound 1`) is stacked on #156, not on #159 or #161. The headline
  therefore takes Core 2 as `K3Perm6BoundHyp C₃`. Merging #160 would swap it in directly.
* "(b) from #161's `ivPairOffClusterCrossing_le`": **true.** #161's `offClusterK_pow4_le` alone
  does not make the summed rate vanish (`whi⁸` count factor), so the wide bound
  `offClusterK_le_wide` is added.
* "(c) from #159's `_of_pieces2` plus #161's `interExtra2_of_cluster`": **not as stated.**
  `InfVol4BallMergePieces2` has a `Fail2` term that mixing and InterExtra do not bound. Part D
  therefore re-runs #159's chain from #161's good-merge bound (`GoodMerge2`) itself.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Bubble-doubling windows `[4^{2a}, 4^{b(a)})` -/

section Windows

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- Inner radius `4^{2a}` of the doubling window of exponent `a`. -/
noncomputable def mwWlo (a : ℕ) : ℕ := 4 ^ (2 * a)

/-- Outer radius `4^{b(a)}` of the doubling window of exponent `a`, `b(a) = adBNext a`. -/
noncomputable def mwWhi (a : ℕ) : ℕ := 4 ^ adBNext a

/-- The window bubble `B(4^{b(a)} - 1) - B(4^{2a} - 1)`. -/
noncomputable def mwBub (a : ℕ) : ℝ := ivBubble4 (mwWhi a - 1) - ivBubble4 (mwWlo a - 1)

/-- The scale indices `k ∈ [2a, b(a))` whose annuli `[4^k, 4^{k+1})` tile the window. -/
noncomputable def mwBlock (a : ℕ) : Finset ℕ := Finset.Ico (2 * a) (adBNext a)

/-- #148's window of block `j` is the doubling window of exponent `a_j`. -/
lemma adBub_eq_mwBub (j : ℕ) : adBub j = mwBub (adA j) := rfl

lemma one_le_mwWlo (a : ℕ) : 1 ≤ mwWlo a := Nat.one_le_pow _ _ (by norm_num)

lemma mwWlo_le_mwWhi (a : ℕ) : mwWlo a ≤ mwWhi a :=
  four_pow_le_four_pow (by have := adBNext_ge a; omega)

lemma mwWlo_lt_mwWhi (a : ℕ) : mwWlo a < mwWhi a :=
  Nat.pow_lt_pow_right (by norm_num) (by have := adBNext_ge a; omega)

/-- **Doubling (infinite-bubble branch):** `B(4^{2a}) + 1 ≤ B(W(a))`. -/
theorem ivBubble4_mwWlo_add_one_le_mwBub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (a : ℕ) :
    ivBubble4 (mwWlo a) + 1 ≤ mwBub a := by
  have h := adBNext_spec hS a
  have hm : ivBubble4 (mwWlo a - 1) ≤ ivBubble4 (mwWlo a) := ivBubble4_mono (by omega)
  unfold mwBub mwWhi
  unfold mwWlo at hm ⊢
  linarith

/-- **`B(W(a)) ≥ 1`** on the infinite-bubble branch, for every exponent `a`. -/
theorem one_le_mwBub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (a : ℕ) : 1 ≤ mwBub a := by
  have := ivBubble4_mwWlo_add_one_le_mwBub hS a
  have := ivBubble4_nonneg (mwWlo a)
  linarith

/-- **Uniform doubling:** `B(2 · 4^{b(a)}) ≤ C' B(W(a))` for every `a` (`C' = 2 + 625 C²`). -/
theorem exists_ivBubble4_two_mwWhi_le :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (_ : ¬ Summable fun z : Site 4 => Gc z ^ 2) (a : ℕ),
      ivBubble4 (2 * mwWhi a) ≤ C' * mwBub a := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_pointwise_le
  refine ⟨2 + 625 * C ^ 2, by positivity, fun hS a => ?_⟩
  have hw : 1 ≤ mwWhi a := Nat.one_le_pow _ _ (by norm_num)
  have h1 := ivBubble4_two_mul_le hC.le hIR hw
  have h2 := ivBubble4_mwWlo_add_one_le_mwBub hS a
  have h3 := one_le_mwBub hS a
  have h4 : ivBubble4 (mwWhi a - 1) = mwBub a + ivBubble4 (mwWlo a - 1) := by
    unfold mwBub; ring
  have h5 : ivBubble4 (mwWlo a - 1) ≤ ivBubble4 (mwWlo a) := ivBubble4_mono (by omega)
  have h6 : 0 ≤ C ^ 2 := sq_nonneg C
  nlinarith

/-- The window set of exponent `a` around `u`. -/
noncomputable abbrev mwSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (a : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  ivWindowSet n u (mwWlo a) (mwWhi a)

lemma mem_mwSet {n : ℕ} {u v : {v // v ∈ boxFinset 4 n}} {a : ℕ} :
    v ∈ mwSet n u a ↔ mwWlo a ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < mwWhi a := by
  unfold mwSet ivWindowSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- **The window bubble in `B_n` is at most `B(W(a))`.** -/
theorem box4_window_bubble_le_mwBub (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (a : ℕ) :
    ∑ v ∈ mwSet n u a, box4G n u v ^ 2 ≤ mwBub a := by
  classical
  have h1 : ∑ v ∈ mwSet n u a, box4G n u v ^ 2 ≤ ∑ v ∈ mwSet n u a, Gc (v.1 - u.1) ^ 2 :=
    Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (box4G_nonneg n u v) (box4G_le_Gc n u v) 2
  have hsub : boxFinset 4 (mwWlo a - 1) ⊆ boxFinset 4 (mwWhi a - 1) :=
    boxFinset_mono (by have := mwWlo_le_mwWhi a; omega)
  have hB : mwBub a = ∑ z ∈ boxFinset 4 (mwWhi a - 1) \ boxFinset 4 (mwWlo a - 1), Gc z ^ 2 := by
    unfold mwBub ivBubble4
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hB]
  refine h1.trans ?_
  have hinj : Set.InjOn (fun v : {v // v ∈ boxFinset 4 n} => v.1 - u.1) (mwSet n u a) :=
    fun a _ b _ h => Subtype.ext (sub_left_injective h)
  rw [← Finset.sum_image (f := fun z => Gc z ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => sq_nonneg _)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  rw [mem_mwSet] at hv
  refine Finset.mem_sdiff.mpr ⟨?_, fun hlo => ?_⟩
  · rw [mem_boxFinset]
    intro k
    have := bf_natAbs_sub_le_supDist u.1 v.1 k
    change ((v.1 - u.1) k).natAbs ≤ mwWhi a - 1
    simp only [Pi.sub_apply]
    omega
  · have := bf_supDist_le_of_sub_mem hlo
    have := one_le_mwWlo a
    omega

/-- **The window bubble from below:** if `u + B_{4^{b(a)} - 1} ⊆ B_n`, then
`B(W(a)) ≤ Σ_{v ∈ W(a)} G(v - u)²`. -/
theorem mwBub_le_window_sum (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (a : ℕ)
    (hu : ∀ z ∈ boxFinset 4 (mwWhi a - 1), u.1 + z ∈ boxFinset 4 n) :
    mwBub a ≤ ∑ v ∈ mwSet n u a, Gc (v.1 - u.1) ^ 2 := by
  classical
  have hsub : boxFinset 4 (mwWlo a - 1) ⊆ boxFinset 4 (mwWhi a - 1) :=
    boxFinset_mono (by have := mwWlo_le_mwWhi a; omega)
  have hB : mwBub a = ∑ z ∈ boxFinset 4 (mwWhi a - 1) \ boxFinset 4 (mwWlo a - 1), Gc z ^ 2 := by
    unfold mwBub ivBubble4
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hB]
  have hinj : Set.InjOn (fun v : {v // v ∈ boxFinset 4 n} => v.1 - u.1) (mwSet n u a) :=
    fun a _ b _ h => Subtype.ext (sub_left_injective h)
  rw [← Finset.sum_image (f := fun z => Gc z ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => sq_nonneg _)
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
  refine Finset.mem_image.mpr ⟨⟨u.1 + z, hu z hz₁⟩, ?_, by simp⟩
  have hd : u.1 + z - u.1 = z := add_sub_cancel_left _ _
  have hup : supDist u.1 (u.1 + z) ≤ mwWhi a - 1 :=
    bf_supDist_le_of_sub_mem (by rw [hd]; exact hz₁)
  have hlo : ¬ supDist u.1 (u.1 + z) ≤ mwWlo a - 1 := fun h => hz₂ (by
    rw [mem_boxFinset]
    intro k
    have := (bf_natAbs_sub_le_supDist u.1 (u.1 + z) k).trans h
    have e : (u.1 + z) k - u.1 k = z k := by simp
    rw [e] at this
    exact this)
  have h1 := one_le_mwWlo a
  have h2 := mwWlo_lt_mwWhi a
  rw [mem_mwSet]
  simp only
  omega

/-- **The window scales tile the window:** `⋃_{k ∈ [2a, b(a))} A_k(u) = W(a)`. -/
theorem biUnion_mwBlock_eq (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (a : ℕ) :
    ((mwBlock a).biUnion fun k => ivAnnulus n u.1 k) = mwSet n u a := by
  ext v
  rw [Finset.mem_biUnion, mem_mwSet]
  have hA : ∀ k, v ∈ ivAnnulus n u.1 k ↔
      4 ^ k ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < 4 ^ (k + 1) := fun k => by
    unfold ivAnnulus
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  unfold mwWlo mwWhi
  constructor
  · rintro ⟨k, hk, hv⟩
    rw [hA] at hv
    simp only [mwBlock, Finset.mem_Ico] at hk
    exact ⟨(Nat.pow_le_pow_right (by norm_num) hk.1).trans hv.1,
      hv.2.trans_le (Nat.pow_le_pow_right (by norm_num) hk.2)⟩
  · rintro ⟨hv₁, hv₂⟩
    have hd : supDist u.1 v.1 ≠ 0 := by
      have := Nat.one_le_pow (2 * a) 4 (by norm_num); omega
    refine ⟨Nat.log 4 (supDist u.1 v.1), ?_, (hA _).2 ⟨Nat.pow_log_le_self 4 hd,
      Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
    simp only [mwBlock, Finset.mem_Ico]
    exact ⟨Nat.le_log_of_pow_le (by norm_num) hv₁, Nat.log_lt_of_lt_pow hd hv₂⟩

end Windows

/-! ## A'. Core 2's window second moment on any doubling window -/

section WindowSecondMoment

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Core 2 second moment on any doubling window (0 Props).** #154's
`box4_adaptive_secondMoment_le_coreHyp` with the block `j` replaced by any separation scale `L`
and window exponent `a` with `4 ≤ L`, `4^{b(a)} ≤ L`: there is `C' > 0` such that, for every
`C₃ ≥ 0` with `K3Perm6BoundHyp C₃`, on the infinite-bubble branch, for every box `B_M`,
eventually in `n`, `Z_u[N_{W(a)}²] ≤ 36 · 3⁴ · C₃² · C' · B(W(a))² · Z_u[1]` at
`GoodHarnack4 L` quintuples in `B_M`. -/
theorem box4_mw_secondMoment_le_coreHyp :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ →
      ∀ (_ : ¬ Summable fun z : Site 4 => Gc z ^ 2) (M : ℕ),
      ∀ᶠ n in atTop, ∀ (L a : ℕ), 4 ≤ L → mwWhi a ≤ L →
      ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
        x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
        x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
        GoodHarnack4 L x₁.1 x₂.1 x₃.1 x₄.1 u.1 →
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
            (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) (mwSet n u a) u
              (pairSum _ q.1) (pairSum _ q.2) ^ 2) ≤
          36 * 3 ^ 4 * C₃ ^ 2 * C' * mwBub a ^ 2 * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  obtain ⟨C', hC', hdbl⟩ := exists_ivBubble4_two_mwWhi_le
  refine ⟨C', hC', fun {C₃} hC₃ hk3 hS M => ?_⟩
  filter_upwards [goodHarnackPt_box M] with n hn L a hL4 hWL x₁ x₂ x₃ x₄ u hx₁ hx₂ hx₃ hx₄ hu hg
  set W := mwSet n u a
  have hL2 : 2 ≤ L := by omega
  have hWr : ∀ v ∈ W, supDist u.1 v.1 ≤ mwWhi a := fun v hv => (mem_mwSet.1 hv).2.le
  have hWL' : ∀ v ∈ W, supDist u.1 v.1 ≤ L := fun v hv => (hWr v hv).trans hWL
  have hcomm : ∀ a b : {v // v ∈ boxFinset 4 n}, box4G n a b = box4G n b a := fun a b =>
    mp_twoPt_comm _ _ _ a b
  have hH₁ : ∀ z ∈ W, box4G n x₁ z ≤ 3 * box4G n x₁ u := fun z hz =>
    (hn L hL2 x₁ u z hx₁ hu hg.1 (hWL' z hz)).1
  have hH₂ : ∀ z ∈ W, box4G n z x₂ ≤ 3 * box4G n u x₂ := fun z hz => by
    rw [hcomm z x₂, hcomm u x₂]
    exact (hn L hL2 x₂ u z hx₂ hu hg.2.1 (hWL' z hz)).1
  have hH₃ : ∀ z ∈ W, box4G n x₃ z ≤ 3 * box4G n x₃ u := fun z hz =>
    (hn L hL2 x₃ u z hx₃ hu hg.2.2.1 (hWL' z hz)).1
  have hH₄ : ∀ z ∈ W, box4G n z x₄ ≤ 3 * box4G n u x₄ := fun z hz => by
    rw [hcomm z x₄, hcomm u x₄]
    exact (hn L hL2 x₄ u z hx₄ hu hg.2.2.2 (hWL' z hz)).1
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hβ4 : (0 : ℝ) ≤ Ising.betaC 4 := betaC_four_pos.le
  have hJ4 : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  have h := box4_reRooted_secondMoment_le_C3 hC₃ n x₁ x₂ x₃ x₄ u W (mwWhi a) hWr
    h3 h3 h3 h3 hH₁ hH₂ hH₃ hH₄
    (fun v _ v' _ => hk3 _ (graphS 4 (boxFinset 4 n)) _ _ hβ4 hJ4 x₁ x₂ u v v')
    (fun v _ v' _ => hk3 _ (graphS 4 (boxFinset 4 n)) _ _ hβ4 hJ4 x₃ x₄ u v v')
  have hB := box4_window_bubble_le_mwBub n u a
  have hI := hdbl hS a
  have hB0 : 0 ≤ ∑ v ∈ W, box4G n u v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hI0 : 0 ≤ ivBubble4 (2 * mwWhi a) := ivBubble4_nonneg _
  have hA0 : 0 ≤ mwBub a := hB0.trans hB
  have hZ : 0 ≤ wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) :=
    wInt_nonneg (reRootedWeight_nonneg _ betaC_four_pos.le
      (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ u) fun _ => zero_le_one
  refine h.trans ?_
  have key : (∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * mwWhi a) ≤ mwBub a * (C' * mwBub a) :=
    mul_le_mul hB hI hI0 hA0
  have e : 36 * (C₃ ^ 2 * (3 * 3 * 3 * 3)) * (∑ v ∈ W, box4G n u v ^ 2) *
      ivBubble4 (2 * mwWhi a) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) = 36 * 3 ^ 4 * C₃ ^ 2 *
        ((∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * mwWhi a)) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by ring
  rw [e]
  calc 36 * 3 ^ 4 * C₃ ^ 2 * ((∑ v ∈ W, box4G n u v ^ 2) * ivBubble4 (2 * mwWhi a)) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1)
      ≤ 36 * 3 ^ 4 * C₃ ^ 2 * (mwBub a * (C' * mwBub a)) *
          wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
        gcongr
    _ = _ := by ring

end WindowSecondMoment

/-! ## B. `hlo` and `hup` on any tower of doubling windows -/

section MomentsOn

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Named Prop (off-cluster shell crossings on any tower).** #157's `InfVol4AdOffClusterUpper5`
with the index sets `T`, the scale blocks `b`, the shell radii `rlo, rhi` and the window bubble
`β` as parameters. -/
def InfVol4OffClusterUpperOn (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ) (β : ℕ → ℝ) (Good : IvGoodPoint5) (CD : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
            secondMomentBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (fun q => ivOffClusterCount n u (b j) (rlo j) (rhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
                ivOffClusterCount n u (b j) (rlo j) (rhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.2)) (CD * β j ^ 2) else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **#157's off-cluster Prop is the instance on #148's tower.** -/
theorem infVol4AdOffClusterUpper5_iff (Good : IvGoodPoint5) (CD : ℝ) (η : ℕ → ℝ) :
    InfVol4AdOffClusterUpper5 Good CD η ↔
      InfVol4OffClusterUpperOn adL adT adBlockAll adRlo adRhi adBub Good CD η := Iff.rfl

open Classical in
/-- **`hlo` on any tower of doubling windows (0 Props beyond the one-sided Prop).** #157's
`firstMomentLower5_all_of_oneSided` with #148's blocks replaced by any index sets `T`, window
exponents `A`, and shells `[rlo_j, rhi_j) ⊇ W(A_j)`, provided `4 ≤ L(R)` and `4^{b(A_j)} ≤ L(R)`
on `T(R)`. -/
theorem firstMomentLower5_on_of_oneSided :
    ∃ c : ℝ, 0 < c ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ → ∃ τ : ℝ, 0 < τ ∧
      ∀ {T : ℕ → Finset ℕ} {A rlo rhi : ℕ → ℕ} {θ : ℕ → ℝ},
      (∀ R, ∀ j ∈ T R, mwWhi (A j) ≤ adL R ∧ 4 ≤ adL R) →
      (∀ j, rlo j ≤ mwWlo (A j) ∧ mwWhi (A j) ≤ rhi j) →
      (¬ Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4ShellOneSidedOn adL T rlo (fun j => mwWlo (A j)) (fun j => mwWhi (A j)) rhi
        (fun R _ => GoodHarnack4Box R) θ →
      InfVol4WideFirstMomentLower5 adL T (fun _ j => mwBlock (A j)) (fun _ j => rlo j)
        (fun _ j => rhi j) (fun R _ => GoodHarnack4Box R) (fun _ j => mwBub (A j)) c
        (fun R => θ R / τ) := by
  obtain ⟨C', hC', hsec⟩ := box4_mw_secondMoment_le_coreHyp
  refine ⟨1 / 512, by norm_num, fun {C₃} hC₃ hk3 => ?_⟩
  set b0 : ℝ := 36 * 3 ^ 4 * C₃ ^ 2 * C' + 1 with hb0
  have hb0p : 0 < b0 := by positivity
  set τ : ℝ := (1 / 256 : ℝ) ^ 2 / (4 * b0) with hτ
  have hτp : 0 < τ := by positivity
  refine ⟨τ, hτp, fun {T A rlo rhi θ} hWLT hshell hS hOS => ?_⟩
  unfold InfVol4ShellOneSidedOn at hOS
  unfold InfVol4WideFirstMomentLower5
  filter_upwards [hOS, eventually_ge_atTop 1] with R hR hR1 x₁ x₂ x₃ x₄ hsep
  set M := R ^ 3 + 2 * R with hM
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep, hsec hC₃ hk3 hS M, ivRW_pairConnCount_ge_of_harnack M,
    eventually_ge_atTop M] with n hn hn2 hn1 hnM h₁ h₂ h₃ h₄ j hj
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  have hB1 : mwBub (A j) ≥ 1 := one_le_mwBub hS (A j)
  have hxM : ∀ x : {v // v ∈ boxFinset 4 (2 * R)}, x.1 ∈ boxFinset 4 M := fun x =>
    boxFinset_mono (by omega) x.2
  obtain ⟨hWL, hL4⟩ := hWLT R j hj
  have hL2 : 2 ≤ adL R := by omega
  have hLR : adL R ≤ R := adL_le R
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
        firstMomentBad (ivRW n X₁ X₂ X₃ X₄ u)
          (ivWideShellCount n u (mwBlock (A j)) (rlo j) (rhi j)) (1 / 512 * mwBub (A j))
        else 0) ≤
      1 / τ * (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
        wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
          if ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j)
              (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
            ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j)
              (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) := by
    intro u
    set G := graphS 4 (boxFinset 4 n)
    have hβ := betaC_four_pos.le
    have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
      unitEdgeCoupling_nonneg G e
    have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃ u
    set w := ivRW n X₁ X₂ X₃ X₄ u
    have hZ0 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
    set OS : FourCurrentConfig G → ℝ := fun q =>
      if ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j) (pairSum G q.1) ∨
        ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j) (pairSum G q.2) then 1 else 0
    have hOS0 : 0 ≤ wInt w OS := wInt_nonneg hw0 fun q => by
      simp only [OS]; split_ifs <;> norm_num
    split_ifs with hg
    swap
    · simp
    obtain ⟨hg4, huR⟩ := hg
    have huM : u.1 ∈ boxFinset 4 M := boxFinset_mono (by omega) huR
    set W := mwSet n u (A j)
    have hWd : ∀ v ∈ W, supDist u.1 v.1 ≤ adL R := fun v hv =>
      (mem_mwSet.1 hv).2.le.trans hWL
    have hWM : ∀ v ∈ W, v.1 ∈ boxFinset 4 M := fun v hv =>
      boxFinset_mono (by omega) (tc2_mem_box_of_supDist huR ((hWd v hv).trans hLR))
    have hH₁ : ∀ v ∈ W, 1 / 2 * freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - X₁.1) ≤
        freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - X₁.1) := fun v hv =>
      (goodHarnackPt_harnack hL2 hg4.1 v.1 (hWd v hv)).1
    have hH₃ : ∀ v ∈ W, 1 / 2 * freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - X₃.1) ≤
        freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - X₃.1) := fun v hv =>
      (goodHarnackPt_harnack hL2 hg4.2.2.1 v.1 (hWd v hv)).1
    have h1raw := hn1 X₁ X₂ X₃ X₄ u (hxM x₁) (hxM x₂) (hxM x₃) (hxM x₄) huM W hWM (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) hH₁ hH₃
    have hbub : mwBub (A j) ≤ ∑ v ∈ W, Gc (v.1 - u.1) ^ 2 := by
      refine mwBub_le_window_sum n u (A j) fun z hz => ?_
      have hd : supDist u.1 (u.1 + z) ≤ mwWhi (A j) - 1 :=
        bf_supDist_le_of_sub_mem (by rw [add_sub_cancel_left]; exact hz)
      have hd' : supDist u.1 (u.1 + z) ≤ 2 * R := hd.trans (by omega)
      exact boxFinset_mono (by omega) (tc2_mem_box_of_supDist huR hd')
    set a : ℝ := 1 / 256 * mwBub (A j) with ha_def
    have ha : 0 < a := by positivity
    have h1 : a * wInt w (fun _ => 1) ≤ wInt w (fun q => pairConnCount G W u
        (pairSum G q.1) (pairSum G q.2)) := by
      refine le_trans ?_ h1raw
      have := mul_le_mul_of_nonneg_right hbub hZ0
      rw [ha_def]
      nlinarith
    set b : ℝ := b0 * mwBub (A j) ^ 2 with hb_def
    have hb : 0 < b := by positivity
    have h2 : wInt w (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) ≤
        b * wInt w (fun _ => 1) := by
      refine (hn2 (adL R) (A j) hL4 hWL X₁ X₂ X₃ X₄ u (hxM x₁) (hxM x₂) (hxM x₃) (hxM x₄) huM
        hg4).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      rw [hb_def, hb0]
      nlinarith [sq_nonneg (mwBub (A j))]
    have hτab : τ ≤ a ^ 2 / (4 * b) := le_of_eq (by
      rw [hτ, ha_def, hb_def]
      have : mwBub (A j) ≠ 0 := by linarith
      field_simp)
    have hWB : W ⊆ (mwBlock (A j)).biUnion fun k => ivAnnulus n u.1 k := by
      rw [biUnion_mwBlock_eq]
    have hWsh : ∀ v ∈ W, rlo j ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < rhi j := fun v hv =>
      ⟨(hshell j).1.trans (mem_mwSet.1 hv).1, (mem_mwSet.1 hv).2.trans_le (hshell j).2⟩
    by_cases hos : wInt w OS ≤ τ * wInt w (fun _ => 1)
    · have hsh := wInt_wideShell_ge_of_moments X₁ X₂ X₃ X₄ u W (mwBlock (A j)) (rlo j) (rhi j)
        hWB hWsh ha hb h1 h2 hos hτab
      have hz : firstMomentBad w (ivWideShellCount n u (mwBlock (A j)) (rlo j) (rhi j))
          (1 / 512 * mwBub (A j)) = 0 := by
        have hc : 1 / 512 * mwBub (A j) * wInt w (fun _ => 1) ≤
            wInt w (ivWideShellCount n u (mwBlock (A j)) (rlo j) (rhi j)) :=
          le_trans (le_of_eq (by rw [ha_def]; ring)) hsh
        unfold firstMomentBad
        exact ite_eq_left_iff.mpr fun h => absurd hc h
      rw [hz]
      exact mul_nonneg (by positivity) hOS0
    · replace hos := lt_of_not_ge hos
      refine (firstMomentBad_le hw0 _ _).trans ?_
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hτp]
      linarith
  calc _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, 1 / τ *
        (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
          wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
            if ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
              ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = 1 / τ * ∑ u : {v // v ∈ boxFinset 4 n},
        (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
          wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
            if ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
              ivOneSidedIn n u (mwSet n u (A j)) (rlo j) (rhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / τ * (θ R * ivCard n X₁ X₂ X₃ X₄) :=
        mul_le_mul_of_nonneg_left (hn h₁ h₂ h₃ h₄ j hj) (by positivity)
    _ = θ R / τ * ivCard n X₁ X₂ X₃ X₄ := by ring

open Classical in
/-- **`hup` on any tower of doubling windows (0 Props beyond the off-cluster Prop).** #157's
`secondMomentUpper5_all_of_offCluster` on any index sets `T`, window exponents `A` and shells,
provided `4 ≤ L(R)` and `4^{b(A_j)} ≤ L(R)` on `T(R)`. -/
theorem secondMomentUpper5_on_of_offCluster :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ →
      ∀ {T : ℕ → Finset ℕ} {A rlo rhi : ℕ → ℕ} {CD : ℝ} {η : ℕ → ℝ},
      (∀ R, ∀ j ∈ T R, mwWhi (A j) ≤ adL R ∧ 4 ≤ adL R) →
      (¬ Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4OffClusterUpperOn adL T (fun j => mwBlock (A j)) rlo rhi (fun j => mwBub (A j))
        (fun R _ => GoodHarnack4Box R) CD η →
      InfVol4WideSecondMomentUpper5 adL T (fun _ j => mwBlock (A j)) (fun _ j => rlo j)
        (fun _ j => rhi j) (fun R _ => GoodHarnack4Box R) (fun _ j => mwBub (A j))
        (2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * CD) η := by
  obtain ⟨C', hC', hsec⟩ := box4_mw_secondMoment_le_coreHyp
  refine ⟨C', hC', fun {C₃} hC₃ hk3 {T A rlo rhi CD η} hWLT hS hoff => ?_⟩
  unfold InfVol4OffClusterUpperOn at hoff
  unfold InfVol4WideSecondMomentUpper5
  filter_upwards [hoff] with R hR x₁ x₂ x₃ x₄ hsep
  set M := R ^ 3 + 2 * R with hM
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep, hsec hC₃ hk3 hS M] with n hn hn2 h₁ h₂ h₃ h₄ j hj
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  have hxM : ∀ x : {v // v ∈ boxFinset 4 (2 * R)}, x.1 ∈ boxFinset 4 M := fun x =>
    boxFinset_mono (by omega) x.2
  obtain ⟨hWL, hL4⟩ := hWLT R j hj
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) (hn h₁ h₂ h₃ h₄ j hj)
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃ u
  set w := ivRW n X₁ X₂ X₃ X₄ u
  split_ifs with hg
  swap
  · exact le_rfl
  obtain ⟨hg4, huR⟩ := hg
  have huM : u.1 ∈ boxFinset 4 M := boxFinset_mono (by omega) huR
  set D : FourCurrentConfig G → ℝ := fun q =>
    ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.1) +
      ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.2)
  by_cases hD : wInt w (fun q => D q ^ 2) ≤ CD * mwBub (A j) ^ 2 * wInt w (fun _ => 1)
  · have h2 : wInt w (fun q => pairConnCount G
          ((mwBlock (A j)).biUnion fun k => ivAnnulus n u.1 k)
          u (pairSum G q.1) (pairSum G q.2) ^ 2) ≤
        36 * 3 ^ 4 * C₃ ^ 2 * C' * mwBub (A j) ^ 2 * wInt w (fun _ => 1) := by
      rw [biUnion_mwBlock_eq]
      exact hn2 (adL R) (A j) hL4 hWL X₁ X₂ X₃ X₄ u (hxM x₁) (hxM x₂) (hxM x₃) (hxM x₄) huM hg4
    have hsh := wInt_wideShell_sq_le_of_moments X₁ X₂ X₃ X₄ u (mwBlock (A j)) (rlo j) (rhi j)
      h2 hD
    have hz : secondMomentBad w (ivWideShellCount n u (mwBlock (A j)) (rlo j) (rhi j))
        ((2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * CD) * mwBub (A j) ^ 2) = 0 := by
      have hc : wInt w (fun q => ivWideShellCount n u (mwBlock (A j)) (rlo j) (rhi j) q ^ 2) ≤
          (2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * CD) * mwBub (A j) ^ 2 * wInt w (fun _ => 1) :=
        le_trans hsh (le_of_eq (by ring))
      unfold secondMomentBad
      exact ite_eq_left_iff.mpr fun h => absurd hc h
    rw [hz]
    exact secondMomentBad_nonneg hw0 _ _
  · have hz : secondMomentBad w D (CD * mwBub (A j) ^ 2) = wInt w (fun _ => 1) := by
      unfold secondMomentBad
      exact ite_eq_right_iff.mpr fun h => absurd h hD
    change _ ≤ secondMomentBad w D (CD * mwBub (A j) ^ 2)
    rw [hz]
    exact secondMomentBad_le hw0 _ _

end MomentsOn

/-! ## C. The off-cluster Prop is proved (0 Props) -/

section OffCluster

/-- **Second-moment failure weight by Markov:** `secondMomentBad w X b ≤ Z[X²] / b` for `b > 0`. -/
lemma secondMomentBad_le_div {Ω : Type*} {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) {b : ℝ}
    (hb : 0 < b) : secondMomentBad w X b ≤ wInt w (fun ω => X ω ^ 2) / b := by
  unfold secondMomentBad
  split_ifs with h
  · exact div_nonneg (wInt_nonneg hw0 fun ω => sq_nonneg _) hb.le
  · rw [le_div_iff₀ hb]
    push Not at h
    linarith

/-- The window has at most `(2 · 4^{b(a)} + 1)⁴` points. -/
lemma card_mwSet_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (a : ℕ) :
    (mwSet n u a).card ≤ (2 * mwWhi a + 1) ^ 4 := by
  classical
  have hinj : Set.InjOn (fun v : {v // v ∈ boxFinset 4 n} => v.1 - u.1) (mwSet n u a) :=
    fun a _ b _ h => Subtype.ext (sub_left_injective h)
  rw [← Finset.card_image_of_injOn hinj, ← boxFinset_card]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  have hv' := (mem_mwSet.1 hv).2
  rw [mem_boxFinset]
  intro k
  have := bf_natAbs_sub_le_supDist u.1 v.1 k
  simp only [Pi.sub_apply]
  omega

variable {n : ℕ}

open Classical in
/-- **Deterministic (0 Props):** a window vertex on a crossing cluster of the shell `[r₁, r₂)` not
joined to `u` gives a buffer crossing of `[wh + 1, r₂ - 1)` that starts off the cluster of `u`,
when the window lies below `wh` and `wh + 2 ≤ r₂`. -/
theorem offCluster_of_offClusterCount_pos (u : {v // v ∈ boxFinset 4 n}) {B : Finset ℕ}
    {r₁ wh r₂ : ℕ} (hr : wh + 2 ≤ r₂)
    (hB : ∀ v ∈ B.biUnion (fun k => ivAnnulus n u.1 k), supDist u.1 v.1 < wh)
    (k : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)
    (hpos : 0 < ivOffClusterCount n u B r₁ r₂ (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) :
    OffClusterBufferCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
      (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) u k := by
  set G := graphS 4 (boxFinset 4 n)
  unfold ivOffClusterCount at hpos
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  rw [Finset.mem_filter] at hv
  obtain ⟨hvB, ⟨-, b, hb, hvb⟩, hnot⟩ := hv
  have hvb' : CurrentConnected G (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun G k)) v b :=
    conn_restrict_mono_adj G _ (fun _ _ _ he z hz => (he z hz).2) hvb
  obtain ⟨c, d, hc, hd, hcd, hvc⟩ := exists_crossing_ball u hr k (hB v hvB) hb hvb'
  refine ⟨c, d, hc, hd, hcd, fun huc => hnot ?_⟩
  have hvc' : CurrentConnected G (ofEdgeFun G k) v c := by
    have := conn_restrict_mono_adj G (E' := fun _ => True) _ (fun _ _ _ _ => trivial) hvc
    rwa [restrictCurrent_true] at this
  exact SimpleGraph.Reachable.trans huc (SimpleGraph.Reachable.symm hvc')

open Classical in
/-- **Pointwise (0 Props):** `D(n₁ + n₂)² ≤ |W|² · 1[off-cluster crossing of `[wh+1, r₂-1)`]`. -/
lemma offClusterCount_sq_le (u : {v // v ∈ boxFinset 4 n}) {B : Finset ℕ} {r₁ wh r₂ : ℕ}
    (hr : wh + 2 ≤ r₂)
    (hB : ∀ v ∈ B.biUnion (fun k => ivAnnulus n u.1 k), supDist u.1 v.1 < wh)
    (p : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) ×
      (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)) :
    ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) p) ^ 2 ≤
      ((B.biUnion fun k => ivAnnulus n u.1 k).card : ℝ) ^ 2 *
        (if OffClusterBufferCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
          (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) u (pairSumE (graphS 4 (boxFinset 4 n)) p)
        then 1 else 0) := by
  set G := graphS 4 (boxFinset 4 n)
  have hk : pairSum G p = ofEdgeFun G (pairSumE G p) := by
    rw [ofEdgeFun_pairSumE]
    rfl
  have h0 := ivOffClusterCount_nonneg n u B r₁ r₂ (pairSum G p)
  have hle := ivOffClusterCount_le n u B r₁ r₂ (pairSum G p)
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    have : (0 : ℝ) ≤ ((B.biUnion fun k => ivAnnulus n u.1 k).card : ℝ) ^ 2 *
        (if OffClusterBufferCrossing G (ivInnerEdge n u (wh + 1))
          (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) u (pairSumE G p) then 1 else 0) :=
      mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
    simpa using this
  · rw [hk] at h
    rw [ite_eq_left (offCluster_of_offClusterCount_pos u hr hB (pairSumE G p) h), mul_one]
    exact pow_le_pow_left₀ h0 hle 2

open Classical in
/-- **Per point (0 Props):** under the re-rooted weight,
`Z_u[(D(n₁+n₁') + D(n₂+n₂'))²] ≤ 4 |W|² κ Z_u[1]`, with `κ = offClusterK C (wh + 1) (r₂ - 1)`
from #161's double-current off-cluster bound. -/
theorem wInt_ivRW_offCluster_sq_le {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C)
    (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n}) {B : Finset ℕ} {r₁ wh r₂ : ℕ}
    (hwh : 1 ≤ wh) (hr : wh + 3 < r₂)
    (hB : ∀ v ∈ B.biUnion (fun k => ivAnnulus n u.1 k), supDist u.1 v.1 < wh) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q =>
        (ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
          ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2)) ^ 2) ≤
      4 * ((B.biUnion fun k => ivAnnulus n u.1 k).card : ℝ) ^ 2 *
        offClusterK C (wh + 1) (r₂ - 1) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  set N : ℝ := ((B.biUnion fun k => ivAnnulus n u.1 k).card : ℝ)
  set κ := offClusterK C (wh + 1) (r₂ - 1)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hwS := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  set Off : (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) → Prop := fun m =>
    OffClusterBufferCrossing G (ivInnerEdge n u (wh + 1))
      (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) u (fun e => m e.1)
  have hE : ∀ p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
      (fun e : ↥G.edgeFinset => pairSum G p e.1) = pairSumE G p := fun p => by
    funext e
    unfold pairSum pairSumE ofEdgeFun
    rw [dite_eq_left e.2, dite_eq_left e.2]
  have hOff : ∀ p, (if OffClusterBufferCrossing G (ivInnerEdge n u (wh + 1))
      (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) u (pairSumE G p) then (1 : ℝ) else 0) ≤
      (if Off (pairSum G p) then 1 else 0) := fun p => by
    have : Off (pairSum G p) ↔ OffClusterBufferCrossing G (ivInnerEdge n u (wh + 1))
        (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) u (pairSumE G p) := by
      simp only [Off]; rw [hE p]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (this.2 h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hD : ∀ p, ivOffClusterCount n u B r₁ r₂ (pairSum G p) ^ 2 ≤
      N ^ 2 * (if Off (pairSum G p) then 1 else 0) := fun p =>
    (offClusterCount_sq_le u (by omega) hB p).trans
      (mul_le_mul_of_nonneg_left (hOff p) (sq_nonneg _))
  have hs : ∀ (Q : FourCurrentConfig G → Prop) [DecidablePred Q], Summable fun q =>
      ivRW n x₁ x₂ x₃ x₄ u q * (if Q q then (1 : ℝ) else 0) := fun Q _ =>
    summable_mul_of_abs_le hwS hw0 fun q => abs_ite_one_zero_le _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hbd : ∀ q : FourCurrentConfig G, |(ivOffClusterCount n u B r₁ r₂ (pairSum G q.1) +
      ivOffClusterCount n u B r₁ r₂ (pairSum G q.2)) ^ 2| ≤ (2 * N) ^ 2 := fun q => by
    have a1 := ivOffClusterCount_nonneg n u B r₁ r₂ (pairSum G q.1)
    have a2 := ivOffClusterCount_nonneg n u B r₁ r₂ (pairSum G q.2)
    have b1 := ivOffClusterCount_le n u B r₁ r₂ (pairSum G q.1)
    have b2 := ivOffClusterCount_le n u B r₁ r₂ (pairSum G q.2)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (add_nonneg a1 a2) (by linarith) 2
  have hsum2 : Summable fun q : FourCurrentConfig G => ivRW n x₁ x₂ x₃ x₄ u q *
      (2 * N ^ 2 * ((if Off (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
          then (1 : ℝ) else 0) +
        (if Off (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u then 1 else 0))) :=
    summable_mul_of_abs_le hwS hw0 (C := 2 * N ^ 2 * 2) fun q => by
      rw [abs_le]
      constructor
      · have : 0 ≤ 2 * N ^ 2 * ((if Off (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
            then (1 : ℝ) else 0) +
          (if Off (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u then 1 else 0)) :=
          mul_nonneg (by positivity) (by split_ifs <;> norm_num)
        nlinarith [sq_nonneg N]
      · have h1 : ((if Off (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
            then (1 : ℝ) else 0) +
          (if Off (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u then 1 else 0)) ≤
            2 := by
          split_ifs <;> norm_num
        nlinarith [sq_nonneg N]
  have hpt : ∀ q : FourCurrentConfig G, ivRW n x₁ x₂ x₃ x₄ u q ≠ 0 →
      (ivOffClusterCount n u B r₁ r₂ (pairSum G q.1) +
        ivOffClusterCount n u B r₁ r₂ (pairSum G q.2)) ^ 2 ≤
      2 * N ^ 2 * ((if Off (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
          then (1 : ℝ) else 0) +
        (if Off (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u then 1 else 0)) := by
    intro q hq
    have hc : CurrentConnected G (pairSum G q.1) x₁ u ∧
        CurrentConnected G (pairSum G q.2) x₃ u := by
      by_contra hc
      apply hq
      exact mul_eq_zero_of_right _ (ite_eq_right hc)
    have e1 : (if Off (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
        then (1 : ℝ) else 0) = if Off (pairSum G q.1) then 1 else 0 := by
      by_cases h : Off (pairSum G q.1) <;> simp [h, hc.1]
    have e2 : (if Off (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u
        then (1 : ℝ) else 0) = if Off (pairSum G q.2) then 1 else 0 := by
      by_cases h : Off (pairSum G q.2) <;> simp [h, hc.2]
    rw [e1, e2]
    have d1 := hD q.1
    have d2 := hD q.2
    nlinarith [sq_nonneg (ivOffClusterCount n u B r₁ r₂ (pairSum G q.1) -
      ivOffClusterCount n u B r₁ r₂ (pairSum G q.2))]
  refine (wInt_mono_of_ne_zero hw0 (summable_mul_of_abs_le hwS hw0 hbd) hsum2 hpt).trans ?_
  rw [wInt_const_mul_eq]
  rw [wInt_add_eq (hs _) (hs _)]
  have hpair : ∀ y x : {v // v ∈ boxFinset 4 n},
      wInt (ivPairW2 n y x u) (fun p => if Off (pairSum G p) ∧
          CurrentConnected G (pairSum G p) x u then 1 else 0) ≤
        κ * (wInt (ivSingleW n y u) (fun _ => 1) * wInt (ivSingleW n x u) (fun _ => 1)) := by
    intro y x
    have hwp := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc y u) (pairSrc x u)
    have hwp0 := pairW_nonneg G hβ hJ (pairSrc y u) (pairSrc x u)
    refine le_trans (wInt_mono hwp0
      (summable_mul_of_abs_le hwp hwp0 fun p => abs_ite_one_zero_le _)
      (summable_mul_of_abs_le hwp hwp0 fun p => abs_ite_one_zero_le _) fun p => ?_)
      (ivPairOffClusterCrossing_le hC hIR n y x u (ρin := wh + 1) (ρout := r₂ - 1) (by omega)
        (by omega))
    by_cases h : Off (pairSum G p) ∧ CurrentConnected G (pairSum G p) x u
    · rw [ite_eq_left h]
      have hoff := h.1
      simp only [Off] at hoff
      rw [hE p] at hoff
      exact (ite_eq_left hoff).ge
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  have hL := wInt_ivRW_left_le n x₁ x₂ x₃ x₄ u Off (hpair x₂ x₁)
  have hR := wInt_ivRW_right_le n x₁ x₂ x₃ x₄ u Off (hpair x₄ x₃)
  nlinarith [sq_nonneg N]

end OffCluster

section OffClusterSummed

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The off-cluster rate of a tower: `Σ_{j ∈ T(R)} 4 |W_j|² offClusterK C (whi_j + 1) (rhi_j - 1)`,
with `|W_j| ≤ (2 whi_j + 1)⁴`. -/
noncomputable def offRate (C : ℝ) (T : ℕ → Finset ℕ) (A rhi : ℕ → ℕ) (R : ℕ) : ℝ :=
  ∑ j ∈ T R, 4 * (((2 * mwWhi (A j) + 1) ^ 4 : ℕ) : ℝ) ^ 2 *
    offClusterK C (mwWhi (A j) + 1) (rhi j - 1)

open Classical in
/-- **The off-cluster Prop on any tower (0 Props).** On the infinite-bubble branch, for any index
sets `T`, window exponents `A` and outer shell radii with `4^{b(A_j)} + 3 < rhi_j`, the off-cluster
Prop holds with `C_D = 1` and rate `offRate C T A rhi`, for every good predicate. -/
theorem offClusterUpperOn_of_box {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) {L : ℕ → ℕ}
    {T : ℕ → Finset ℕ} {A rlo rhi : ℕ → ℕ} (hgeo : ∀ j, mwWhi (A j) + 3 < rhi j)
    (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (Good : IvGoodPoint5) :
    InfVol4OffClusterUpperOn L T (fun j => mwBlock (A j)) rlo rhi (fun j => mwBub (A j)) Good 1
      (offRate C T A rhi) := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j hj => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set κ := offClusterK C (mwWhi (A j) + 1) (rhi j - 1)
  have hκ : 0 ≤ κ := by unfold κ offClusterK; positivity
  set Nb : ℝ := (((2 * mwWhi (A j) + 1) ^ 4 : ℕ) : ℝ)
  set tj : ℝ := 4 * Nb ^ 2 * κ
  have htj : 0 ≤ tj := by positivity
  have htR : tj ≤ offRate C T A rhi R := by
    unfold offRate
    exact Finset.single_le_sum (f := fun j => 4 * (((2 * mwWhi (A j) + 1) ^ 4 : ℕ) : ℝ) ^ 2 *
      offClusterK C (mwWhi (A j) + 1) (rhi j - 1))
      (fun i _ => by unfold offClusterK; positivity) hj
  have hB1 := one_le_mwBub hS (A j)
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
        secondMomentBad (ivRW n X₁ X₂ X₃ X₄ u)
          (fun q => ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.1) +
            ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.2))
          (1 * mwBub (A j) ^ 2) else 0) ≤ tj * wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) := by
    intro u
    have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃ u
    have hZ0 : 0 ≤ wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) :=
      wInt_nonneg hw0 fun _ => zero_le_one
    split_ifs
    · have hb : (0 : ℝ) < 1 * mwBub (A j) ^ 2 := by positivity
      refine (secondMomentBad_le_div hw0 _ hb).trans ?_
      have hB : ∀ v ∈ (mwBlock (A j)).biUnion (fun k => ivAnnulus n u.1 k),
          supDist u.1 v.1 < mwWhi (A j) := fun v hv => by
        rw [biUnion_mwBlock_eq] at hv
        exact (mem_mwSet.1 hv).2
      have hsq := wInt_ivRW_offCluster_sq_le hC hIR X₁ X₂ X₃ X₄ u (r₁ := rlo j)
        (Nat.one_le_pow _ _ (by norm_num)) (hgeo j) hB
      have hN : (((mwBlock (A j)).biUnion fun k => ivAnnulus n u.1 k).card : ℝ) ≤ Nb := by
        rw [biUnion_mwBlock_eq]
        exact Nat.cast_le.2 (card_mwSet_le n u (A j))
      have hN2 : (((mwBlock (A j)).biUnion fun k => ivAnnulus n u.1 k).card : ℝ) ^ 2 ≤ Nb ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
      have hD0 : 0 ≤ wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
          (ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.1) +
            ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.2)) ^ 2) :=
        wInt_nonneg hw0 fun q => sq_nonneg _
      have hb1 : 1 ≤ 1 * mwBub (A j) ^ 2 := by nlinarith
      calc _ ≤ wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
            (ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.1) +
              ivOffClusterCount n u (mwBlock (A j)) (rlo j) (rhi j) (pairSum G q.2)) ^ 2) :=
            div_le_self hD0 hb1
        _ ≤ _ := hsq
        _ ≤ tj * wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN2 (by norm_num : (0 : ℝ) ≤ 4)) hκ) hZ0
    · exact mul_nonneg htj hZ0
  calc _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, tj * wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = tj * ∑ u : {v // v ∈ boxFinset 4 n}, wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ tj * ivCard n X₁ X₂ X₃ X₄ :=
        mul_le_mul_of_nonneg_left (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ X₂) ∅
          (pairSrc X₃ X₄) ∅ X₁ X₃) htj
    _ ≤ offRate C T A rhi R * ivCard n X₁ X₂ X₃ X₄ := by
        refine mul_le_mul_of_nonneg_right htR ?_
        exact (Finset.sum_nonneg fun u _ => wInt_nonneg (reRootedWeight_nonneg G hβ hJ _ _ _ _ _ _
          u) fun _ => zero_le_one).trans
          (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃)

end OffClusterSummed

/-! ## D. The one-sided Prop from two-source mixing and the in-cluster residual -/

section OneSidedFromMixing

open Classical in
/-- The two-source good-exterior merge bound on sub-radii `r`, slack `ε`, bad weight `δ` (the form
produced by #161's `goodMerge2_of_mixing_interExtra`). -/
def GoodMerge2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ → ℕ)
    (c₁ : ℝ) (ε δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, GoodExt a →
          c₁ * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a)
                (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
              ε R i * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
          δ R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

/-- The merge-chain error `(1 - c₁)^M + Σ_{i < M} (c₁ δ_i + ε_i)`. -/
noncomputable def chainErr (c₁ : ℝ) (M : ℕ) (δ ε : ℕ → ℝ) : ℝ :=
  (1 - c₁) ^ M + ∑ i ∈ range M, (c₁ * δ i + ε i)

lemma chainErr_nonneg {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1) (M : ℕ) {δ ε : ℕ → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hε : ∀ i, 0 ≤ ε i) : 0 ≤ chainErr c₁ M δ ε :=
  add_nonneg (pow_nonneg (by linarith) _) (Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg hc0 (hδ i)) (hε i))

open Classical in
/-- **#161's two-source good merge from mixing and the in-cluster residual (0 new Props).** -/
theorem goodMerge2_of_mixing_cluster {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C)
    {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ}
    {ε₁ δm θD' κ τ : ℕ → ℕ → ℝ} (hτ : ∀ R i, 0 < τ R i)
    (hr : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, 1 ≤ r R j i ∧ r R j i + 1 < r R j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, offClusterK C (r R j i) (r R j (i + 1)) ≤ κ R i)
    (hmix : InfVol4BallInterMixing2 T ρout M r c₁ ε₁ δm)
    (hcl : InfVol4InterClusterTwoCrossings2 T ρout M r θD') :
    GoodMerge2 T ρout M r c₁ (fun R i => ε₁ R i + τ R i)
      (fun R i => δm R i + (θD' R i + κ R i) / τ R i) :=
  goodMerge2_of_mixing_interExtra hτ hmix (interExtra2_of_cluster hC hIR hr hκ hcl)

open Classical in
/-- **Two disjoint crossings of a two-source pair from the good merge bound (0 Props).** #159's
`ivPairW2_twoCross_le_of_pieces2` with the pieces replaced by the merge bound itself. -/
theorem ivPairW2_twoCross_le_of_goodMerge2 {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε δ : ℕ → ℕ → ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1)
    (hr : ∀ R j, Monotone (r R j)) (hε : ∀ R i, 0 ≤ ε R i)
    (h : GoodMerge2 T ρout M r c₁ ε δ) :
    ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 →
        wInt (ivPairW2 n x₁ x₂ u) (fun p => if TwoDisjointBufferCrossings
            (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j 0))
            (fun e => ¬ ivInnerEdge n u (r R j (M R)) e)
            (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
          chainErr c₁ (M R) (δ R) (ε R) *
            (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x₁ x₂ h₁ h₂
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u) (pairSrc x₂ u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x₁ u) (pairSrc x₂ u)
  set E := ivSubMergeD n u (r R j)
  set Z := wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)
  have hstep : wInt (ivPairW2 n x₁ x₂ u) (fun p => if TwoDisjointBufferCrossings G
      (ivInnerEdge n u (r R j 0)) (fun e => ¬ ivInnerEdge n u (r R j (M R)) e)
        (pairSumE G p) then 1 else 0) ≤
      wInt (ivPairW2 n x₁ x₂ u) (fun p => if ∀ i ∈ range (M R), ¬ E i p then 1 else 0) := by
    refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _)
      (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _) fun p => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd (fun i hi => ?_) h2
      have hi' := Finset.mem_range.1 hi
      exact not_not.2 (twoDisjointBufferCrossings_mono G
        (fun e he v hv => (he v hv).trans_le (hr R j (Nat.zero_le i)))
        (fun e he hin => he fun v hv => (hin v hv).trans_le (hr R j hi')) h1)
    · exact zero_le_one
    · exact le_rfl
  have hdef : ∀ i ∈ range (M R), condHitDeficit (ivPairW2 n x₁ x₂ u) E (range (M R)) c₁ i ≤
      (c₁ * δ R i + ε R i) * Z := by
    intro i hi
    obtain ⟨GoodExt, hG, hB⟩ := hn j hj u x₁ x₂ h₁ h₂ i (Finset.mem_range.1 hi)
    obtain ⟨hs, hX, hS, heq⟩ := ivExtBall2_basics n x₁ x₂ u (r R j (i + 1))
    have hSE : ∀ a, 0 ≤ wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a)
        (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) := fun a =>
      (ivBallW2_unit n x₁ x₂ u _ a (fun b => by split_ifs <;> norm_num)
        (fun b => by split_ifs <;> norm_num)).1
    refine (ivSubMergeD_condHitDeficit_le2 n x₁ x₂ u (hr R j) _ hc0 i).trans ?_
    refine (tsum_deficit_le_goodBad (X := ivExtW n u (r R j (i + 1)))
      (S := fun a => wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1))
      (SE := fun a => wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a)
        (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0))
      GoodExt hX hS hSE hs hc0 (hε R i) hG).trans ?_
    rw [heq, wInt_ivPairW2_one]
    calc c₁ * (∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) + ε R i * Z
        ≤ c₁ * (δ R i * Z) + ε R i * Z := by gcongr
      _ = (c₁ * δ R i + ε R i) * Z := by ring
  refine hstep.trans ((wInt_noHit_le_deficit_sum hw hw0 E hc0 hc1 _).trans ?_)
  rw [show wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u) (pairSrc x₂ u))
      (fun _ => 1) = Z from wInt_ivPairW2_one n x₁ x₂ u, Finset.card_range]
  unfold chainErr
  rw [add_mul, Finset.sum_mul]
  exact (add_le_add_iff_left _).2 (Finset.sum_le_sum hdef)

open Classical in
/-- **The one-sided window Prop on any radii from two-source good merges (0 new Props).** #159's
`shellOneSidedOn_of_pieces2` with #158's pieces replaced by the good merge bound on the inner
sub-radii `rI ⊆ [rlo + 2, wlo]` and outer sub-radii `rO ⊆ [whi + 1, rhi - 1]`:
`θ = 2 (err_I + err_O)`. -/
theorem shellOneSidedOn_of_goodMerge2 {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {rlo wlo whi rhi : ℕ → ℕ}
    {Good : IvGoodPoint5} {ρfar : ℕ → ℕ → ℕ}
    (hfar : ∀ R n (x₁ x₂ x₃ x₄ : Site 4) (u : {v // v ∈ boxFinset 4 n}),
      Good R n x₁ x₂ x₃ x₄ u.1 → ∀ j ∈ T R,
        ρfar R j ≤ supDist u.1 x₁ ∧ ρfar R j ≤ supDist u.1 x₂ ∧
          ρfar R j ≤ supDist u.1 x₃ ∧ ρfar R j ≤ supDist u.1 x₄)
    (hgeo : ∀ R, ∀ j ∈ T R, rlo j + 2 ≤ wlo j ∧ wlo j ≤ whi j ∧ whi j + 2 ≤ rhi j ∧
      rhi j ≤ ρfar R j)
    {MI MO : ℕ → ℕ} {rI rO : ℕ → ℕ → ℕ → ℕ}
    (hrI : ∀ R j, Monotone (rI R j)) (hrO : ∀ R j, Monotone (rO R j))
    (hI0 : ∀ R, ∀ j ∈ T R, rlo j + 2 ≤ rI R j 0 ∧ rI R j (MI R) ≤ wlo j)
    (hO0 : ∀ R, ∀ j ∈ T R, whi j + 1 ≤ rO R j 0 ∧ rO R j (MO R) ≤ rhi j - 1)
    {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1) {εI δI εO δO : ℕ → ℕ → ℝ}
    (hεI : ∀ R i, 0 ≤ εI R i) (hδI : ∀ R i, 0 ≤ δI R i)
    (hεO : ∀ R i, 0 ≤ εO R i) (hδO : ∀ R i, 0 ≤ δO R i)
    (hPI : GoodMerge2 T ρfar MI rI c₁ εI δI) (hPO : GoodMerge2 T ρfar MO rO c₁ εO δO) :
    InfVol4ShellOneSidedOn L T rlo wlo whi rhi Good fun R =>
      2 * (chainErr c₁ (MI R) (δI R) (εI R) + chainErr c₁ (MO R) (δO R) (εO R)) := by
  filter_upwards [ivPairW2_twoCross_le_of_goodMerge2 hc0 hc1 hrI hεI hPI,
    ivPairW2_twoCross_le_of_goodMerge2 hc0 hc1 hrO hεO hPO] with R hIR hOR
  intro x₁ x₂ x₃ x₄ _
  filter_upwards [hIR, hOR] with n hIn hOn
  intro h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set θ := 2 * (chainErr c₁ (MI R) (δI R) (εI R) + chainErr c₁ (MO R) (δO R) (εO R))
  have hθ : 0 ≤ θ := mul_nonneg zero_le_two (add_nonneg
    (chainErr_nonneg hc0 hc1 _ (hδI R) (hεI R)) (chainErr_nonneg hc0 hc1 _ (hδO R) (hεO R)))
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hgeo R j hj
  obtain ⟨hi0, hiM⟩ := hI0 R j hj
  obtain ⟨ho0, hoM⟩ := hO0 R j hj
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left
      (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃) hθ))
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃ u
  split_ifs with hG
  · obtain ⟨d₁, d₂, d₃, d₄⟩ := hfar R n x₁.1 x₂.1 x₃.1 x₄.1 u hG j hj
    have hI := fun (y x : {v // v ∈ boxFinset 4 n}) (hy : ρfar R j ≤ supDist u.1 y.1)
        (hx : ρfar R j ≤ supDist u.1 x.1) =>
      (wInt_ivPairW2_twoCross_mono n y x u hi0 hiM).trans (hIn j hj u y x hy hx)
    have hO := fun (y x : {v // v ∈ boxFinset 4 n}) (hy : ρfar R j ≤ supDist u.1 y.1)
        (hx : ρfar R j ≤ supDist u.1 x.1) =>
      (wInt_ivPairW2_twoCross_mono n y x u ho0 hoM).trans (hOn j hj u y x hy hx)
    exact wInt_ivRW_oneSided_le n X₁ X₂ X₃ X₄ u (ivWindowSet n u (wlo j) (whi j))
      (fun v hv => (Finset.mem_filter.1 hv).2) hg1 hg2 hg3 (hg4.trans d₁) (hg4.trans d₃)
      (hI X₂ X₁ d₂ d₁) (hO X₂ X₁ d₂ d₁) (hI X₄ X₃ d₄ d₃) (hO X₄ X₃ d₄ d₃)
  · exact mul_nonneg hθ (wInt_nonneg hw0 fun _ => zero_le_one)

end OneSidedFromMixing

/-! ## E. Constants and the tower with fourth-power sub-annuli -/

section Tower2

/-- **Wide off-cluster constant (0 Props):** for `1 ≤ s` and `2 s ≤ ρ - 1`,
`offClusterK C s ρ ≤ 746496 C² s³ / (ρ - 1)`. -/
theorem offClusterK_le_wide {C : ℝ} {s ρ : ℕ} (hs : 1 ≤ s) (hρ : 2 * s ≤ ρ - 1) :
    offClusterK C s ρ ≤ 746496 * C ^ 2 * (s : ℝ) ^ 3 / ((ρ - 1 : ℕ) : ℝ) := by
  unfold offClusterK
  set t : ℝ := (s : ℝ) with htdef
  set X : ℝ := ((ρ - 1 : ℕ) : ℝ) with hXdef
  have ht : (1 : ℝ) ≤ t := by rw [htdef]; exact_mod_cast hs
  have hX2 : 2 * t ≤ X := by rw [htdef, hXdef]; exact_mod_cast hρ
  have hX0 : 0 < X := by linarith
  set D := X - t
  have hD : X ≤ 2 * D := by simp only [D]; linarith
  have hDpos : 0 < D := by linarith
  have hD4 : X ^ 4 ≤ 16 * D ^ 4 := by
    calc X ^ 4 ≤ (2 * D) ^ 4 := pow_le_pow_left₀ hX0.le hD 4
      _ = 16 * D ^ 4 := by ring
  have hratio : X ^ 4 / D ^ 4 ≤ 16 := by
    rw [div_le_iff₀ (pow_pos hDpos 4)]; linarith
  rw [le_div_iff₀ hX0]
  calc _ = 46656 * C ^ 2 * t ^ 3 * (X ^ 4 / D ^ 4) := by
        field_simp
        ring
    _ ≤ 46656 * C ^ 2 * t ^ 3 * 16 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 746496 * C ^ 2 * t ^ 3 := by ring

/-- **Fourth-power off-cluster constant (0 Props):** for `2 ≤ s` and `s⁴ + 1 ≤ ρ`,
`offClusterK C s ρ ≤ 746496 C² / s` (#161's `offClusterK_pow4_le` off the exact scale). -/
theorem offClusterK_le_of_pow4_le {C : ℝ} {s ρ : ℕ} (hs : 2 ≤ s) (hρ : s ^ 4 + 1 ≤ ρ) :
    offClusterK C s ρ ≤ 746496 * C ^ 2 / (s : ℝ) := by
  have h4 : s ^ 4 ≤ ρ - 1 := by omega
  have h2s : 2 * s ≤ s ^ 4 := by
    calc 2 * s ≤ s * s := Nat.mul_le_mul_right _ hs
      _ ≤ s ^ 4 := by
        rw [show s ^ 4 = s * s * (s * s) by ring]
        exact Nat.le_mul_of_pos_right _ (by positivity)
  refine (offClusterK_le_wide (by omega) (h2s.trans h4)).trans ?_
  have ht : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hX : (s : ℝ) ^ 4 ≤ ((ρ - 1 : ℕ) : ℝ) := by exact_mod_cast h4
  have hs0 : (0 : ℝ) < s := by linarith
  rw [div_le_div_iff₀ ((pow_pos hs0 4).trans_le hX) hs0]
  calc 746496 * C ^ 2 * (s : ℝ) ^ 3 * s = 746496 * C ^ 2 * (s : ℝ) ^ 4 := by ring
    _ ≤ 746496 * C ^ 2 * ((ρ - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hX (by positivity)

/-- `(k + 2)^p / 4^k → 0`. -/
lemma tendsto_add_two_pow_div_four_pow (p : ℕ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ p / 4 ^ k) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : (1 : ℝ) < 4)).comp
    (tendsto_add_atTop_nat 2)
  have h' := h.const_mul 16
  rw [mul_zero] at h'
  refine h'.congr fun k => ?_
  simp only [Function.comp, Nat.cast_add, Nat.cast_ofNat, pow_add]
  field_simp
  norm_num

/-! ### Exponents -/

/-- One sub-annulus step on base-4 exponents: `e ↦ 4 b(e)` with `b = adBNext`, so that
`t_{i+1} = 4^{4 b(e)} ≥ t_i⁴ + 1` and the sub-window `[4^{2e}, 4^{b(e)})` (bubble `≥ 1` on the
infinite-bubble branch, `one_le_mwBub`) sits in `[t_i, t_{i+1})`. -/
noncomputable def t2Step (e : ℕ) : ℕ := 4 * adBNext e

/-- The chain of sub-annulus exponents started at `e`. -/
noncomputable def t2Ch (e : ℕ) : ℕ → ℕ
  | 0 => e
  | i + 1 => t2Step (t2Ch e i)

/-- Window exponent of a block with inner exponent `a`: `j + 2` inner sub-annuli above `a + 1`. -/
noncomputable def t2W (a j : ℕ) : ℕ := t2Ch (a + 1) (j + 2)

/-- Outer shell exponent: `j + 2` outer sub-annuli above the window, plus one. -/
noncomputable def t2H (a j : ℕ) : ℕ := t2Ch (adBNext (t2W a j) + 1) (j + 2) + 1

/-- Outer mixing buffer exponent: `j + 2` mixing sub-annuli above the shell. -/
noncomputable def t2O (a j : ℕ) : ℕ := t2Ch (t2H a j) (j + 2)

/-- **Inner exponents of tower 2:** `a_0 = 2`, `a_{j+1} = O_j + 1`. -/
noncomputable def t2A : ℕ → ℕ
  | 0 => 2
  | j + 1 => t2O (t2A j) j + 1

/-- Window index of block `j` (window `[4^{2 w_j}, 4^{b(w_j)})`). -/
noncomputable def t2Win (j : ℕ) : ℕ := t2W (t2A j) j

/-- Inner shell radius `rlo_j = 4^{a_j}`. -/
noncomputable def t2Rlo (j : ℕ) : ℕ := 4 ^ t2A j

/-- Outer shell radius `rhi_j`. -/
noncomputable def t2Rhi (j : ℕ) : ℕ := 4 ^ t2H (t2A j) j

/-- Outer buffer radius `ρout_j`. -/
noncomputable def t2Out (j : ℕ) : ℕ := 4 ^ t2O (t2A j) j

/-- Inner sub-annuli in `[rlo_j + 2, wlo_j]`. -/
noncomputable def t2RI (j i : ℕ) : ℕ := 4 ^ t2Ch (t2A j + 1) i

/-- Outer sub-annuli in `[whi_j + 1, rhi_j - 1]`. -/
noncomputable def t2RO (j i : ℕ) : ℕ := 4 ^ t2Ch (adBNext (t2Win j) + 1) i

/-- Mixing sub-annuli in `[rhi_j, ρout_j]`, capped at `ρout_j`. -/
noncomputable def t2RM (j i : ℕ) : ℕ := min (4 ^ t2Ch (t2H (t2A j) j) i) (t2Out j)

open Classical in
/-- The number of blocks below `L(R)`. -/
noncomputable def t2J (R : ℕ) : ℕ := Nat.findGreatest (fun j => t2Out j ≤ adL R) (adL R)

/-- The tower-2 index set `[⌊J/2⌋, J)`. -/
noncomputable def t2T (R : ℕ) : Finset ℕ := Finset.Ico (t2J R / 2) (t2J R)

/-- The number of sub-annuli `M(R) = ⌊J/2⌋ + 2` in each family. -/
noncomputable def t2M (R : ℕ) : ℕ := t2J R / 2 + 2

lemma t2Step_ge (e : ℕ) : 8 * e + 4 ≤ t2Step e := by
  have := adBNext_ge e; unfold t2Step; omega

lemma t2Ch_succ_ge (e i : ℕ) : 4 * t2Ch e i + 1 ≤ t2Ch e (i + 1) := by
  have := t2Step_ge (t2Ch e i)
  change 4 * t2Ch e i + 1 ≤ t2Step (t2Ch e i)
  omega

lemma t2Ch_mono (e : ℕ) : Monotone (t2Ch e) :=
  monotone_nat_of_le_succ fun i => by have := t2Ch_succ_ge e i; omega

lemma le_t2Ch (e i : ℕ) : e ≤ t2Ch e i := t2Ch_mono e (Nat.zero_le i)

lemma t2Ch_ge_sixteen {e i : ℕ} (hi : 2 ≤ i) : 16 * e ≤ t2Ch e i := by
  have h1 := t2Ch_succ_ge e 0
  have h2 := t2Ch_succ_ge e 1
  have h3 := t2Ch_mono e hi
  change 4 * e + 1 ≤ t2Ch e 1 at h1
  change 4 * t2Ch e 1 + 1 ≤ t2Ch e 2 at h2
  omega

/-- **The exponent facts of one block.** -/
lemma t2_facts (j : ℕ) :
    2 ≤ t2A j ∧ 16 * (t2A j + 1) ≤ t2Win j ∧ 2 * t2Win j + 1 ≤ adBNext (t2Win j) ∧
      16 * (adBNext (t2Win j) + 1) + 1 ≤ t2H (t2A j) j ∧
      16 * t2H (t2A j) j ≤ t2O (t2A j) j ∧ t2A (j + 1) = t2O (t2A j) j + 1 := by
  refine ⟨?_, t2Ch_ge_sixteen (by omega), adBNext_ge _, ?_, t2Ch_ge_sixteen (by omega), rfl⟩
  · cases j with
    | zero => exact le_rfl
    | succ j =>
      have h0 := le_t2Ch (t2H (t2A j) j) (j + 2)
      have h1 : 1 ≤ t2H (t2A j) j := by unfold t2H; omega
      have h2 : t2A (j + 1) = t2O (t2A j) j + 1 := rfl
      unfold t2O at h2
      omega
  · have := t2Ch_ge_sixteen (e := adBNext (t2W (t2A j) j) + 1) (i := j + 2) (by omega)
    change 16 * (adBNext (t2W (t2A j) j) + 1) + 1 ≤ t2H (t2A j) j
    unfold t2H; omega

lemma t2A_lt_succ (j : ℕ) : t2A j < t2A (j + 1) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := t2_facts j; omega

lemma t2A_strictMono : StrictMono t2A := strictMono_nat_of_lt_succ t2A_lt_succ

lemma le_t2A (j : ℕ) : j + 2 ≤ t2A j := by
  induction j with
  | zero => simp [t2A]
  | succ j ih => have := t2A_lt_succ j; omega

lemma four_le_four_pow {e : ℕ} (he : 1 ≤ e) : 4 ≤ 4 ^ e := by
  calc 4 = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ e := four_pow_le_four_pow he

/-- `(4^e)⁴ + 1 ≤ 4^{e'}` for `4e + 1 ≤ e'`. -/
lemma four_pow_pow4_add_one_le {e e' : ℕ} (h : 4 * e + 1 ≤ e') : (4 ^ e) ^ 4 + 1 ≤ 4 ^ e' := by
  have h1 : (4 ^ e) ^ 4 = 4 ^ (4 * e) := by rw [← pow_mul, mul_comm]
  have h2 : 4 ^ (4 * e + 1) ≤ 4 ^ e' := four_pow_le_four_pow h
  have h3 : 1 ≤ 4 ^ (4 * e) := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ] at h2
  omega

lemma t2Rlo_pow_le (j : ℕ) (k : ℕ) (hk : k * t2A j ≤ t2O (t2A j) j) : t2Rlo j ^ k ≤ t2Out j := by
  unfold t2Rlo t2Out; rw [← pow_mul, mul_comm]; exact four_pow_le_four_pow hk

lemma t2Out_le_t2Rlo {j j' : ℕ} (h : j < j') : t2Out j ≤ t2Rlo j' := by
  unfold t2Out t2Rlo
  refine four_pow_le_four_pow ?_
  have := (t2_facts j).2.2.2.2.2
  have := t2A_strictMono.monotone (show j + 1 ≤ j' by omega)
  omega

lemma t2Out_strictMono : StrictMono t2Out := strictMono_nat_of_lt_succ fun j => by
  have h1 : t2Out j ≤ t2Rlo (j + 1) := t2Out_le_t2Rlo (Nat.lt_succ_self j)
  have h2 : t2Rlo (j + 1) < t2Out (j + 1) := by
    unfold t2Rlo t2Out
    refine Nat.pow_lt_pow_right (by norm_num) ?_
    obtain ⟨-, a, b, c, d, -⟩ := t2_facts (j + 1); omega
  exact h1.trans_lt h2

lemma j_lt_t2Out (j : ℕ) : j < t2Out j :=
  calc j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    _ ≤ t2Out j := by
        unfold t2Out; refine four_pow_le_four_pow ?_
        obtain ⟨-, a, b, c, d, -⟩ := t2_facts j; have := le_t2A j; omega

lemma t2Out_le_adL {R j : ℕ} (hj : j ∈ t2T R) : t2Out j ≤ adL R := by
  have hj' := (Finset.mem_Ico.1 hj).2
  have hJ : t2J R ≠ 0 := by omega
  have h := Nat.findGreatest_of_ne_zero (P := fun j => t2Out j ≤ adL R) rfl hJ
  exact (t2Out_strictMono.monotone hj'.le).trans h

theorem tendsto_t2J : Tendsto t2J atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [tendsto_adL.eventually_ge_atTop (t2Out k)] with R hR
  exact Nat.le_findGreatest ((j_lt_t2Out k).le.trans hR) hR

lemma tendsto_t2J_half : Tendsto (fun R => t2J R / 2) atTop atTop :=
  (Nat.tendsto_div_const_atTop (by norm_num)).comp tendsto_t2J

theorem tendsto_card_t2T : Tendsto (fun R => (t2T R).card) atTop atTop := by
  refine tendsto_atTop_mono (fun R => ?_) tendsto_t2J_half
  simp only [t2T, Nat.card_Ico]
  omega

lemma tendsto_t2M : Tendsto t2M atTop atTop :=
  tendsto_atTop_mono (fun R => by unfold t2M; omega) tendsto_t2J_half

lemma t2T_ge {R j : ℕ} (hj : j ∈ t2T R) : t2J R / 2 ≤ j := (Finset.mem_Ico.1 hj).1

lemma t2M_le {R j : ℕ} (hj : j ∈ t2T R) : t2M R ≤ j + 2 := by
  have := t2T_ge hj; unfold t2M; omega

end Tower2

/-! ### Radii -/

section Tower2Radii

lemma four_pow_add_le {e e' : ℕ} (h : e + 1 ≤ e') : 4 ^ e + 3 * 4 ^ e ≤ 4 ^ e' := by
  have := four_pow_le_four_pow h
  rw [pow_succ] at this
  omega

lemma one_le_four_pow (e : ℕ) : 1 ≤ 4 ^ e := Nat.one_le_pow _ _ (by norm_num)

/-- **The five gap conditions** of the generic chain on tower 2. -/
lemma t2_gaps (j : ℕ) : 4 ≤ t2Rlo j ∧ t2Rlo j ^ 4 ≤ t2Rhi j ∧ t2Rhi j + 1 < t2Out j ∧
    t2Rhi j ^ 4 ≤ t2Out j ∧ t2Rlo j ^ 7 ≤ t2Out j := by
  obtain ⟨hA, hW, hB, hH, hO, -⟩ := t2_facts j
  have h4 : t2Rhi j ^ 4 ≤ t2Out j := by
    unfold t2Rhi t2Out; rw [← pow_mul]; exact four_pow_le_four_pow (by omega)
  refine ⟨four_le_four_pow (by omega), ?_, ?_, h4, ?_⟩
  · unfold t2Rlo t2Rhi; rw [← pow_mul]; exact four_pow_le_four_pow (by omega)
  · exact (add_one_lt_pow_four (by unfold t2Rhi; exact four_le_four_pow (by omega))).trans_le h4
  · unfold t2Rlo t2Out; rw [← pow_mul]; exact four_pow_le_four_pow (by omega)

lemma t2Rhi_le_t2Out (j : ℕ) : t2Rhi j ≤ t2Out j := by
  have := (t2_gaps j).2.2.1; omega

lemma t2Rlo_le_t2Out (j : ℕ) : t2Rlo j ≤ t2Out j := by
  obtain ⟨h4, hp, -, -, -⟩ := t2_gaps j
  exact (Nat.le_self_pow (by norm_num) _).trans (hp.trans (t2Rhi_le_t2Out j))

lemma two_pow_mul_le_t2Rlo {j t : ℕ} (htj : t ≤ j) : 2 ^ t * 2 ^ j ≤ t2Rlo j :=
  calc 2 ^ t * 2 ^ j ≤ 2 ^ j * 2 ^ j :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) htj)
    _ = 4 ^ j := by rw [← mul_pow]; norm_num
    _ ≤ t2Rlo j := four_pow_le_four_pow (by have := le_t2A j; omega)

lemma t2RM_mono (j : ℕ) : Monotone (t2RM j) := fun _ _ h =>
  min_le_min_right _ (four_pow_le_four_pow (t2Ch_mono _ h))

lemma t2Rhi_le_t2RM (j i : ℕ) : t2Rhi j ≤ t2RM j i :=
  le_min (four_pow_le_four_pow (le_t2Ch _ _)) (t2Rhi_le_t2Out j)

lemma t2RM_le_t2Out (j i : ℕ) : t2RM j i ≤ t2Out j := min_le_right _ _

lemma t2RM_eq {R j i : ℕ} (hj : j ∈ t2T R) (hi : i ≤ t2M R) :
    t2RM j i = 4 ^ t2Ch (t2H (t2A j) j) i := by
  refine min_eq_left ?_
  unfold t2Out t2O
  exact four_pow_le_four_pow (t2Ch_mono _ (by have := t2M_le hj; omega))

/-- **The windows are disjoint across blocks.** -/
theorem t2Block_disjoint (T : Set ℕ) : T.PairwiseDisjoint fun j => mwBlock (t2Win j) := by
  have key : ∀ i j, i < j → adBNext (t2Win i) ≤ 2 * t2Win j := fun i j h => by
    obtain ⟨-, -, -, hH, hO, hA⟩ := t2_facts i
    obtain ⟨-, hW, -, -, -, -⟩ := t2_facts j
    have := t2A_strictMono.monotone (show i + 1 ≤ j by omega)
    omega
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro k hki hkj
  simp only [mwBlock, Finset.mem_Ico] at hki hkj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := key i j h; omega
  · have := key j i h; omega

/-- The window `[4^{2w_j}, 4^{b(w_j)})` sits in the shell `[rlo_j, rhi_j)`. -/
lemma t2_shell (j : ℕ) : t2Rlo j ≤ mwWlo (t2Win j) ∧ mwWhi (t2Win j) ≤ t2Rhi j := by
  obtain ⟨hA, hW, hB, hH, hO, -⟩ := t2_facts j
  exact ⟨four_pow_le_four_pow (by omega), four_pow_le_four_pow (by omega)⟩

lemma t2_window_le_adL {R j : ℕ} (hj : j ∈ t2T R) : mwWhi (t2Win j) ≤ adL R ∧ 4 ≤ adL R := by
  obtain ⟨hA, hW, hB, hH, hO, -⟩ := t2_facts j
  have hout := t2Out_le_adL hj
  have h1 : mwWhi (t2Win j) ≤ t2Out j := four_pow_le_four_pow (by omega)
  exact ⟨h1.trans hout, ((t2_gaps j).1.trans (t2Rlo_le_t2Out j)).trans hout⟩

/-- Geometry of the one-sided reduction on tower 2. -/
lemma t2_oneSided_geo {R j : ℕ} (hj : j ∈ t2T R) :
    t2Rlo j + 2 ≤ mwWlo (t2Win j) ∧ mwWlo (t2Win j) ≤ mwWhi (t2Win j) ∧
      mwWhi (t2Win j) + 2 ≤ t2Rhi j ∧ t2Rhi j ≤ 2 * adL R := by
  obtain ⟨hA, hW, hB, hH, hO, -⟩ := t2_facts j
  refine ⟨?_, mwWlo_le_mwWhi _, ?_, ?_⟩
  · have := four_pow_add_le (e := t2A j) (e' := 2 * t2Win j) (by omega)
    have := one_le_four_pow (t2A j)
    unfold t2Rlo mwWlo; omega
  · have := four_pow_add_le (e := adBNext (t2Win j)) (e' := t2H (t2A j) j) (by omega)
    have := one_le_four_pow (adBNext (t2Win j))
    unfold t2Rhi mwWhi; omega
  · have := (t2Rhi_le_t2Out j).trans (t2Out_le_adL hj); omega

lemma t2_inner_ends {R j : ℕ} (hj : j ∈ t2T R) :
    t2Rlo j + 2 ≤ t2RI j 0 ∧ t2RI j (t2M R) ≤ mwWlo (t2Win j) := by
  constructor
  · have := four_pow_add_le (e := t2A j) (e' := t2A j + 1) le_rfl
    have := one_le_four_pow (t2A j)
    unfold t2Rlo t2RI; change _ ≤ 4 ^ (t2A j + 1); omega
  · have h1 := t2Ch_mono (t2A j + 1) (show t2M R ≤ j + 2 from t2M_le hj)
    have h2 : t2Ch (t2A j + 1) (j + 2) = t2Win j := rfl
    unfold t2RI mwWlo
    exact four_pow_le_four_pow (by omega)

lemma t2_outer_ends {R j : ℕ} (hj : j ∈ t2T R) :
    mwWhi (t2Win j) + 1 ≤ t2RO j 0 ∧ t2RO j (t2M R) ≤ t2Rhi j - 1 := by
  constructor
  · have h := four_pow_add_le (e := adBNext (t2Win j)) (e' := adBNext (t2Win j) + 1) le_rfl
    have h1 := one_le_four_pow (adBNext (t2Win j))
    change 4 ^ adBNext (t2Win j) + 1 ≤ 4 ^ t2Ch (adBNext (t2Win j) + 1) 0
    exact (by omega : 4 ^ adBNext (t2Win j) + 1 ≤ 4 ^ (adBNext (t2Win j) + 1))
  · have h1 := t2Ch_mono (adBNext (t2Win j) + 1) (show t2M R ≤ j + 2 from t2M_le hj)
    have h2 : t2Ch (adBNext (t2Win j) + 1) (j + 2) + 1 = t2H (t2A j) j := rfl
    have := four_pow_add_le (e := t2Ch (adBNext (t2Win j) + 1) (t2M R))
      (e' := t2H (t2A j) j) (by omega)
    unfold t2RO t2Rhi; omega

lemma t2_offGeo (j : ℕ) : mwWhi (t2Win j) + 3 < t2Rhi j := by
  obtain ⟨hA, hW, hB, hH, hO, -⟩ := t2_facts j
  have := four_pow_add_le (e := adBNext (t2Win j)) (e' := t2H (t2A j) j) (by omega)
  have := four_le_four_pow (e := adBNext (t2Win j)) (by omega)
  unfold mwWhi t2Rhi; omega

/-- **One fourth-power step (0 Props):** for `4e + 1 ≤ e'` and `k ≤ e`, `1 ≤ e`, the sub-annulus
`[4^e, 4^{e'})` has width `≥ 2` and `offClusterK C 4^e 4^{e'} ≤ 746496 C² / 4^k`. -/
lemma t2_sub_step {C : ℝ} {e e' k : ℕ} (h : 4 * e + 1 ≤ e') (hk : k ≤ e) (he : 1 ≤ e) :
    (1 ≤ 4 ^ e ∧ 4 ^ e + 1 < 4 ^ e') ∧
      offClusterK C (4 ^ e) (4 ^ e') ≤ 746496 * C ^ 2 / (4 : ℝ) ^ k := by
  have hs : 4 ≤ 4 ^ e := four_le_four_pow he
  have hp := four_pow_pow4_add_one_le h
  have hlt := add_one_lt_pow_four hs
  refine ⟨⟨by omega, by omega⟩, (offClusterK_le_of_pow4_le (by omega) hp).trans ?_⟩
  have hk' : (4 : ℝ) ^ k ≤ ((4 ^ e : ℕ) : ℝ) := by
    push_cast; exact pow_le_pow_right₀ (by norm_num) hk
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk'

end Tower2Radii

/-! ## F. Rates on tower 2 -/

section Tower2Rates

/-- The off-cluster rate constant `K = 4 · 3⁸ · 8 · 746496`. -/
noncomputable def t2OffK : ℝ := 4 * 3 ^ 8 * 8 * 746496

/-- **One off-cluster term is `≤ K C² / 4^j` (0 Props).** -/
theorem t2_offTerm_le {C : ℝ} (j : ℕ) :
    4 * (((2 * mwWhi (t2Win j) + 1) ^ 4 : ℕ) : ℝ) ^ 2 *
        offClusterK C (mwWhi (t2Win j) + 1) (t2Rhi j - 1) ≤ t2OffK * C ^ 2 / (4 : ℝ) ^ j := by
  obtain ⟨hA, hW, hB, hH, hO, -⟩ := t2_facts j
  set x := mwWhi (t2Win j) with hxdef
  have hx4 : 4 ≤ x := four_le_four_pow (by omega)
  have hxj : 4 ^ j ≤ x := four_pow_le_four_pow (by have := le_t2A j; omega)
  -- `x¹² + 2 ≤ rhi`
  have hx12 : x ^ 12 + 2 ≤ t2Rhi j := by
    have h1 : x ^ 12 = 4 ^ (12 * adBNext (t2Win j)) := by
      rw [hxdef, mwWhi, ← pow_mul, mul_comm]
    have := four_pow_add_le (e := 12 * adBNext (t2Win j)) (e' := t2H (t2A j) j) (by omega)
    have := one_le_four_pow (12 * adBNext (t2Win j))
    unfold t2Rhi; omega
  have hx2 : 2 * (x + 1) ≤ x ^ 12 := by
    have : x * x ≤ x ^ 12 := by
      calc x * x = x ^ 2 := (sq x).symm
        _ ≤ x ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith
  have hK := offClusterK_le_wide (C := C) (s := x + 1) (ρ := t2Rhi j - 1) (by omega)
    (by omega)
  have hY : (((x : ℝ)) ^ 12) ≤ ((t2Rhi j - 1 - 1 : ℕ) : ℝ) := by
    have : x ^ 12 ≤ t2Rhi j - 1 - 1 := by omega
    exact_mod_cast this
  set X : ℝ := (x : ℝ)
  have hX1 : (1 : ℝ) ≤ X := by simp only [X]; exact_mod_cast (show 1 ≤ x by omega)
  have hX0 : 0 < X := by linarith
  have hXj : (4 : ℝ) ^ j ≤ X := by simp only [X]; exact_mod_cast hxj
  have hcast : (((2 * x + 1) ^ 4 : ℕ) : ℝ) = (2 * X + 1) ^ 4 := by push_cast; rfl
  have hcast1 : (((x + 1 : ℕ)) : ℝ) = X + 1 := by push_cast; rfl
  rw [hcast]
  rw [hcast1] at hK
  have e1 : ((2 * X + 1) ^ 4) ^ 2 ≤ 3 ^ 8 * X ^ 8 := by
    have : 2 * X + 1 ≤ 3 * X := by linarith
    calc ((2 * X + 1) ^ 4) ^ 2 ≤ ((3 * X) ^ 4) ^ 2 := by gcongr
      _ = 3 ^ 8 * X ^ 8 := by ring
  have e2 : 746496 * C ^ 2 * (X + 1) ^ 3 / ((t2Rhi j - 1 - 1 : ℕ) : ℝ) ≤
      746496 * C ^ 2 * (8 * X ^ 3) / X ^ 12 := by
    apply div_le_div₀ (by positivity) _ (by positivity) hY
    have : (X + 1) ^ 3 ≤ (2 * X) ^ 3 := by gcongr; linarith
    nlinarith [sq_nonneg C]
  have hK0 : 0 ≤ offClusterK C (x + 1) (t2Rhi j - 1) := by unfold offClusterK; positivity
  calc 4 * ((2 * X + 1) ^ 4) ^ 2 * offClusterK C (x + 1) (t2Rhi j - 1)
      ≤ 4 * (3 ^ 8 * X ^ 8) * (746496 * C ^ 2 * (8 * X ^ 3) / X ^ 12) := by
        gcongr
        exact hK.trans e2
    _ = t2OffK * C ^ 2 / X := by unfold t2OffK; field_simp
    _ ≤ t2OffK * C ^ 2 / (4 : ℝ) ^ j :=
        div_le_div_of_nonneg_left (by unfold t2OffK; positivity) (by positivity) hXj

/-- **The off-cluster rate of tower 2 tends to `0` (0 Props).** -/
theorem tendsto_t2_offRate (C : ℝ) :
    Tendsto (offRate C t2T t2Win t2Rhi) atTop (𝓝 0) := by
  have hlim := ((tendsto_add_two_pow_div_four_pow 1).comp tendsto_t2J_half).const_mul
    (t2OffK * C ^ 2)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun R => ?_) (fun R => ?_) hlim
  · unfold offRate
    exact Finset.sum_nonneg fun j _ => by unfold offClusterK; positivity
  · set k := t2J R / 2
    have hterm : ∀ j ∈ t2T R, 4 * (((2 * mwWhi (t2Win j) + 1) ^ 4 : ℕ) : ℝ) ^ 2 *
        offClusterK C (mwWhi (t2Win j) + 1) (t2Rhi j - 1) ≤ t2OffK * C ^ 2 / (4 : ℝ) ^ k :=
      fun j hj => (t2_offTerm_le j).trans (div_le_div_of_nonneg_left
        (by unfold t2OffK; positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (t2T_ge hj)))
    have hcard : ((t2T R).card : ℝ) ≤ (k : ℝ) + 2 := by
      have : (t2T R).card ≤ k + 2 := by simp only [t2T, Nat.card_Ico, k]; omega
      exact_mod_cast this
    unfold offRate
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Function.comp, pow_one]
    calc ((t2T R).card : ℝ) * (t2OffK * C ^ 2 / 4 ^ k)
        ≤ ((k : ℝ) + 2) * (t2OffK * C ^ 2 / 4 ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by unfold t2OffK; positivity)
      _ = t2OffK * C ^ 2 * (((k : ℝ) + 2) / 4 ^ k) := by ring

end Tower2Rates

/-! ## G. The master headline -/

section Master

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

lemma t2RI_step {C : ℝ} {R j : ℕ} (hj : j ∈ t2T R) (i : ℕ) :
    (1 ≤ t2RI j i ∧ t2RI j i + 1 < t2RI j (i + 1)) ∧
      offClusterK C (t2RI j i) (t2RI j (i + 1)) ≤ 746496 * C ^ 2 / (4 : ℝ) ^ (t2J R / 2) := by
  have h1 := le_t2Ch (t2A j + 1) i
  have h2 := le_t2A j
  have h3 := t2T_ge hj
  exact t2_sub_step (t2Ch_succ_ge _ _) (by omega) (by omega)

lemma t2RO_step {C : ℝ} {R j : ℕ} (hj : j ∈ t2T R) (i : ℕ) :
    (1 ≤ t2RO j i ∧ t2RO j i + 1 < t2RO j (i + 1)) ∧
      offClusterK C (t2RO j i) (t2RO j (i + 1)) ≤ 746496 * C ^ 2 / (4 : ℝ) ^ (t2J R / 2) := by
  obtain ⟨hA, hW, hB, -, -, -⟩ := t2_facts j
  have h1 := le_t2Ch (adBNext (t2Win j) + 1) i
  have h2 := le_t2A j
  have h3 := t2T_ge hj
  exact t2_sub_step (t2Ch_succ_ge _ _) (by omega) (by omega)

lemma t2RM_step {C : ℝ} {R j : ℕ} (hj : j ∈ t2T R) {i : ℕ} (hi : i < t2M R) :
    (1 ≤ t2RM j i ∧ t2RM j i + 1 < t2RM j (i + 1)) ∧
      offClusterK C (t2RM j i) (t2RM j (i + 1)) ≤ 746496 * C ^ 2 / (4 : ℝ) ^ (t2J R / 2) := by
  rw [t2RM_eq hj hi.le, t2RM_eq hj hi]
  obtain ⟨hA, hW, hB, hH, -, -⟩ := t2_facts j
  have h1 := le_t2Ch (t2H (t2A j) j) i
  have h2 := le_t2A j
  have h3 := t2T_ge hj
  exact t2_sub_step (t2Ch_succ_ge _ _) (by omega) (by omega)

/-- Two-source mixing at `x₁ = x₂` is one-source mixing. -/
theorem ballInterMixing_of_two {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm : ℕ → ℕ → ℝ}
    (h : InfVol4BallInterMixing2 T ρout M r c₁ ε₁ δm) :
    InfVol4BallInterMixing T ρout M r c₁ ε₁ δm := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux i hi
  obtain ⟨G, hG, hB⟩ := hn j hj u x x hux hux i hi
  exact ⟨G, hG, by rw [sq]; exact hB⟩

open Classical in
/-- **The adaptive two-core master theorem (P35-C21a).** `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`
from Core 2 (`K3Perm6BoundHyp`) and, on the infinite-bubble branch, the two-source mixing Prop
`InfVol4BallInterMixing2` and the in-cluster residual `InfVol4InterClusterTwoCrossings2` on the
three fourth-power sub-annulus families of tower 2 (inner `t2RI`, outer `t2RO`, mixing `t2RM`),
with shared rates `δm, ε₁, θ_D'` such that `Σ_{i<M} (δm + ε₁ + M² θ_D') → 0`.
The one-sided shell Prop, the off-cluster upper Prop, the bad weight, every off-cluster constant
and every scale condition are proved here (0 new Props). -/
theorem adc_4d_two_core_master
    {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hk3 : K3Perm6BoundHyp C₃)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    (δm ε₁ θD' : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R),
      (δm R i + ε₁ R i + (t2M R : ℝ) ^ 2 * θD' R i)) atTop (𝓝 0))
    (hmixI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i) c₁ ε₁ δm)
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hmixO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i) c₁ ε₁ δm)
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hmixM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing2 t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i) c₁ ε₁ δm)
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  by_cases hS : Summable fun z : Site 4 => Gc z ^ 2
  · exact adc_4d_block_wick_of_summable_bubble hS
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  -- the Markov threshold `τ = 1/M²` and the uniform off-cluster constant `κ`
  set Mr : ℕ → ℝ := fun R => (t2M R : ℝ) with hMr
  have hM2 : ∀ R, (2 : ℝ) ≤ Mr R := fun R => by
    simp only [Mr]; exact_mod_cast (show 2 ≤ t2M R by unfold t2M; omega)
  set τ : ℕ → ℕ → ℝ := fun R _ => 1 / Mr R ^ 2 with hτdef
  have hτ : ∀ R i, 0 < τ R i := fun R i => by
    have := hM2 R; simp only [τ]; positivity
  set κ : ℕ → ℕ → ℝ := fun R _ => 746496 * C ^ 2 / (4 : ℝ) ^ (t2J R / 2) with hκdef
  have hκ0 : ∀ R i, 0 ≤ κ R i := fun R i => by simp only [κ]; positivity
  set δ : ℕ → ℕ → ℝ := fun R i => δm R i + (θD' R i + κ R i) / τ R i with hδdef
  set ε : ℕ → ℕ → ℝ := fun R i => ε₁ R i + τ R i with hεdef
  have hδ : ∀ R i, 0 ≤ δ R i := fun R i =>
    add_nonneg (hδm R i) (div_nonneg (add_nonneg (hθD' R i) (hκ0 R i)) (hτ R i).le)
  have hε : ∀ R i, 0 ≤ ε R i := fun R i => add_nonneg (hε₁ R i) (hτ R i).le
  -- the summed rate
  have hκt : Tendsto (fun R => 746496 * C ^ 2 * (((t2J R / 2 : ℕ) : ℝ) + 2) ^ 3 /
      (4 : ℝ) ^ (t2J R / 2)) atTop (𝓝 0) := by
    have := ((tendsto_add_two_pow_div_four_pow 3).comp tendsto_t2J_half).const_mul
      (746496 * C ^ 2)
    rw [mul_zero] at this
    refine this.congr fun R => ?_
    simp only [Function.comp]
    ring
  have hinv : Tendsto (fun R => 1 / Mr R) atTop (𝓝 0) := by
    have : Tendsto Mr atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_t2M
    refine this.inv_tendsto_atTop.congr fun R => ?_
    simp [one_div]
  have hsum : Tendsto (fun R => ∑ i ∈ range (t2M R), (c₁ * δ R i + ε R i)) atTop (𝓝 0) := by
    have hup := (hrate.add hκt).add hinv
    rw [add_zero, add_zero] at hup
    refine squeeze_zero (fun R => Finset.sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg hc₁.le (hδ R i)) (hε R i)) (fun R => ?_) hup
    have hMpos : 0 < Mr R := by linarith [hM2 R]
    have hpt : ∀ i ∈ range (t2M R), c₁ * δ R i + ε R i ≤
        (δm R i + ε₁ R i + Mr R ^ 2 * θD' R i) + (Mr R ^ 2 * κ R i + 1 / Mr R ^ 2) := by
      intro i _
      have hdiv : (θD' R i + κ R i) / τ R i = Mr R ^ 2 * θD' R i + Mr R ^ 2 * κ R i := by
        simp only [τ]; field_simp
      simp only [δ, ε, hdiv]
      have hnn : 0 ≤ δm R i + (Mr R ^ 2 * θD' R i + Mr R ^ 2 * κ R i) := by
        have := hκ0 R i; have := hθD' R i; have := hδm R i; positivity
      have := mul_le_of_le_one_left hnn hc₁₁
      simp only [τ] at this ⊢
      linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    have hk : (t2M R : ℝ) = ((t2J R / 2 : ℕ) : ℝ) + 2 := by
      unfold t2M; push_cast; ring
    rw [Finset.sum_add_distrib]
    have e2 : ∑ x ∈ range (t2M R), (Mr R ^ 2 * κ R x + 1 / Mr R ^ 2) =
        746496 * C ^ 2 * (((t2J R / 2 : ℕ) : ℝ) + 2) ^ 3 / (4 : ℝ) ^ (t2J R / 2) + 1 / Mr R := by
      simp only [κ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [Mr]; rw [hk]; field_simp
    rw [e2]
    simp only [Mr]
    linarith
  have hchain : Tendsto (fun R => chainErr c₁ (t2M R) (δ R) (ε R)) atTop (𝓝 0) := by
    have hp : Tendsto (fun R => (1 - c₁) ^ t2M R) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp tendsto_t2M
    simpa [chainErr] using hp.add hsum
  -- the three sub-annulus families
  have hrI : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i < t2M R,
      1 ≤ t2RI j i ∧ t2RI j i + 1 < t2RI j (i + 1) :=
    Eventually.of_forall fun R j hj i _ => (t2RI_step (C := C) hj i).1
  have hκI : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i < t2M R,
      offClusterK C (t2RI j i) (t2RI j (i + 1)) ≤ κ R i :=
    Eventually.of_forall fun R j hj i _ => (t2RI_step hj i).2
  have hrO : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i < t2M R,
      1 ≤ t2RO j i ∧ t2RO j i + 1 < t2RO j (i + 1) :=
    Eventually.of_forall fun R j hj i _ => (t2RO_step (C := C) hj i).1
  have hκO : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i < t2M R,
      offClusterK C (t2RO j i) (t2RO j (i + 1)) ≤ κ R i :=
    Eventually.of_forall fun R j hj i _ => (t2RO_step hj i).2
  have hrM : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i < t2M R,
      1 ≤ t2RM j i ∧ t2RM j i + 1 < t2RM j (i + 1) :=
    Eventually.of_forall fun R j hj i hi => (t2RM_step (C := C) hj hi).1
  have hκM : ∀ᶠ R in atTop, ∀ j ∈ t2T R, ∀ i < t2M R,
      offClusterK C (t2RM j i) (t2RM j (i + 1)) ≤ κ R i :=
    Eventually.of_forall fun R j hj i hi => (t2RM_step hj hi).2
  -- (c) the one-sided shell Prop
  have gI := goodMerge2_of_mixing_cluster hC.le hIR hτ hrI hκI (hmixI hS) (hclI hS)
  have gO := goodMerge2_of_mixing_cluster hC.le hIR hτ hrO hκO (hmixO hS) (hclO hS)
  have hOS := shellOneSidedOn_of_goodMerge2 (L := adL) (T := t2T) (rlo := t2Rlo)
    (wlo := fun j => mwWlo (t2Win j)) (whi := fun j => mwWhi (t2Win j)) (rhi := t2Rhi)
    (Good := fun R _ => GoodHarnack4Box R) (ρfar := fun R _ => 2 * adL R)
    (MI := t2M) (MO := t2M) (rI := fun _ j i => t2RI j i) (rO := fun _ j i => t2RO j i)
    (fun R n x₁ x₂ x₃ x₄ u hG j _ => by
      obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩, -⟩ := hG
      simp only [supDist_comm_k2 u.1]
      exact ⟨h1, h2, h3, h4⟩)
    (fun R j hj => t2_oneSided_geo hj)
    (fun _ j _ _ h => four_pow_le_four_pow (t2Ch_mono _ h))
    (fun _ j _ _ h => four_pow_le_four_pow (t2Ch_mono _ h))
    (fun R j hj => t2_inner_ends hj) (fun R j hj => t2_outer_ends hj) hc₁.le hc₁₁
    hε hδ hε hδ gI gO
  -- the first moment
  obtain ⟨c, hc, hlo⟩ := firstMomentLower5_on_of_oneSided
  obtain ⟨τ₁, hτ₁, hlo'⟩ := hlo hC₃ hk3
  have hlow := hlo' (T := t2T) (A := t2Win) (rlo := t2Rlo) (rhi := t2Rhi)
    (fun R j hj => t2_window_le_adL hj) t2_shell hS hOS
  -- (b) the off-cluster Prop and the second moment
  obtain ⟨C', hC', hup⟩ := secondMomentUpper5_on_of_offCluster
  have hoff := offClusterUpperOn_of_box hC.le hIR (L := adL) (T := t2T) (A := t2Win)
    (rlo := t2Rlo) (rhi := t2Rhi) t2_offGeo hS (fun R _ => GoodHarnack4Box R)
  have hupp := hup hC₃ hk3 (fun R j hj => t2_window_le_adL hj) hS hoff
  -- the bad weight and the good-exterior merge bound on the mixing family
  obtain ⟨K, hK, hbad⟩ := blockBadWeight5_goodHarnack4Box
  have hgood := goodBall_of_mixing_interExtra hτ (ballInterMixing_of_two (hmixM hS))
    (interExtra2_of_cluster hC.le hIR hrM hκM (hclM hS))
  have hθt : Tendsto (fun R => 2 * (chainErr c₁ (t2M R) (δ R) (ε R) +
      chainErr c₁ (t2M R) (δ R) (ε R)) / τ₁) atTop (𝓝 0) := by
    simpa using ((hchain.add hchain).const_mul 2).div_const τ₁
  exact adc_4d_block_wick_of_scales_summed5_of_goodBallOn (T := t2T)
    (S := fun R => (t2T R).biUnion fun j => mwBlock (t2Win j))
    (b := fun _ j => mwBlock (t2Win j)) (rlo := fun _ j => t2Rlo j) (rhi := fun _ j => t2Rhi j)
    (ρout := fun _ j => t2Out j) (t := fun R => t2J R / 2) (M := t2M)
    (r := fun _ j i => t2RM j i)
    (fun _ _ _ h => t2Out_le_t2Rlo h)
    (fun _ _ hj => Finset.subset_biUnion_of_mem (fun j => mwBlock (t2Win j)) hj)
    (fun _ => t2Block_disjoint _) tendsto_card_t2T (fun _ j _ => t2_gaps j)
    (fun _ j => t2Rhi_le_t2Out j)
    (fun R j hj => (t2Rlo_le_t2Out j).trans ((t2Out_le_adL hj).trans (adL_le R)))
    (fun _ _ hj => two_pow_mul_le_t2Rlo (t2T_ge hj)) tendsto_t2J_half
    (fun _ j i _ => t2Rhi_le_t2RM j i) (fun _ j i _ => t2RM_le_t2Out j (i + 1))
    (fun _ j => t2RM_mono j) tendsto_t2M
    (fun _ j => lt_of_lt_of_le one_pos (one_le_mwBub hS _)) hc (by positivity) hc₁ hc₁₁
    (fun R => div_nonneg (mul_nonneg zero_le_two (add_nonneg
      (chainErr_nonneg hc₁.le hc₁₁ _ (hδ R) (hε R))
      (chainErr_nonneg hc₁.le hc₁₁ _ (hδ R) (hε R)))) hτ₁.le)
    (fun R => Finset.sum_nonneg fun j _ => by unfold offClusterK; positivity)
    (fun R => div_nonneg hK.le (by positivity)) hθt (tendsto_t2_offRate C)
    (tendsto_tc_badRate K) δ ε hδ hε hsum hlow hupp hbad hgood

end Master

end Triviality
end Ising
end StatMech
