/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveThreeCoreHeadline
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergePiecesClosure

/-!
# The two-core 4D headline (P35-C19a), PARTIAL

Wave 31 packet, base #153 + #154. Here `G = freePhysTwoPoint 4 β_c(4)`. Reference:
Aizenman-Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄
models* (Ann. Math. 2021), §5-§6.

## Part A. Regular scales dropped (0 Props)

#152's clustering chain (`InfVol4ReRootedClusteringAdd`, its clean-block chain,
`summedTree_of_clusteringAdd`, `adc_4d_block_wick_of_scales_summed5_of_goodBall`) is re-proved with
the regular scale set `ivScaleSet (L R)` replaced by an **arbitrary** `S R : Finset ℕ` (suffix
`On`). The proofs are #152's, unchanged: none uses `IvRegularScale`, only that distinct annuli
`A_k(u)` are disjoint and that the blocks lie in `S R`. This checks the Wave 31 planner's claim by
machine. The blocks become **all** window scales, `adBlockAll j = [2 a_j, b_j)`, whose annuli tile
the window `[wlo_j, whi_j)` exactly (`biUnion_adBlockAll_eq`); with #154's 0-Prop bad weight on
`GoodHarnack4Box` this gives `adc_4d_all_scales_headline_of_moments`. This removes #154's
regular-share gap.

## Parts B-D. `hlo` and `hup` without Core 1

* `N^{sh}_W ≥ N_W - N_W · 1[OS]` pointwise (`pairConnCount_sub_oneSided_le_wideShell`), with `OS`
  the event that some window vertex joined to `u` has a one-sided shell cluster (`ivOneSidedIn`).
* `N^{sh}_W ≤ N_W + D₁ + D₂` pointwise (`wideShell_le_pairConnCount_add_off`), with `D_l` the window
  vertices on shell-crossing clusters of `n_l + n_l'` not joined to `u` (`ivOffClusterCount`).
* Weighted Cauchy-Schwarz in AM-GM form (`wInt_mul_ind_le`), and the per-point transfers
  `wInt_wideShell_ge_of_moments`, `wInt_wideShell_sq_le_of_moments`.
* `firstMomentLower5_all_of_oneSided`: `hlo` (`c = 1/512`, `β = B(W_j)`) from Core 2, the 0-Prop
  first moment of `N_W` (#141, Harnack `1/2` from `GoodHarnack4`) and the named Prop
  `InfVol4AdShellOneSided5` (rate `θ`; `η = θ/τ` by Markov). `ShellLowerCoreHyp` is not used.
* `secondMomentUpper5_all_of_offCluster`: `hup` from Core 2 and the named Prop
  `InfVol4AdOffClusterUpper5`.

## Part E. Headline

`adc_4d_two_core_headline`: `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from Core 2 (`K3Perm6BoundHyp C₃`),
Core 3 (`InfVol4BallMergePieces`), `InfVol4AdShellOneSided5` and `InfVol4AdOffClusterUpper5`.

## Not done (why PARTIAL)

* **The two crossing Props are new inputs, not Core 3.** Both concern the double currents
  `n_l + n_l'` with sources `x_l u, u x_l'` on the shell `[rlo_j, rhi_j)`. Core 3 (#152, #153) and
  #145's `bufferTwoCrossings_of_subAnnulusCondMergeD` concern the pair `xu, xu` on the buffer
  `[rhi_j, ρout_j]`. So the planner's "Core 1 vanishes" holds only modulo a 2-source crossing input
  on the shell (P35-C19c (a) is generalizing #153 to two sources).
* **The 3-buffer tower is not built.** On #148's tower the shell pieces are `[rlo, rlo²)` and
  `[whi, whi⁴)`, too thin to hold `j + 2` nested `[t, t⁴)` sub-annuli; the planner's geometric decay
  for the one-sided event needs `wlo = rlo^{4^{j+2}}`, `rhi = whi^{4^{j+2}}`, which means
  re-doing #148's tower facts and bubble doubling.
* **The deterministic two-crossing lemma** (one-sided `⇒` two disjoint crossings of `[rlo, wlo)` or
  `[whi, rhi)`) is not formalized; it is correct on paper (see the PR) and would turn
  `InfVol4AdShellOneSided5` into a pure two-crossing statement.
* `InfVol4AdOffClusterUpper5` needs cluster conditioning on `C(u)` plus #145's sourceless crossing
  bound; no conditioning lemma exists in the tree yet.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## Part A. All window scales -/

section AllScales

/-- **Block `j`, all scales:** every `k` with `2 a_j ≤ k < b_j`; the annuli `[4^k, 4^{k+1})` tile
the window `[wlo_j, whi_j)`. -/
noncomputable def adBlockAll (j : ℕ) : Finset ℕ := Finset.Ico (2 * adA j) (adB j)

/-- **All-scale blocks are disjoint.** -/
theorem adBlockAll_disjoint (T : Set ℕ) : T.PairwiseDisjoint adBlockAll := by
  have key : ∀ i j, i < j → adB i ≤ 2 * adA j := fun i j h => by
    have h1 := adA_succ_ge i
    have h2 := adA_strictMono.monotone (show i + 1 ≤ j by omega)
    omega
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro k hki hkj
  simp only [adBlockAll, Finset.mem_Ico] at hki hkj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := key i j h; omega
  · have := key j i h; omega

lemma adBlock_subset_adBlockAll (L j : ℕ) : adBlock L j ⊆ adBlockAll j := fun k hk => by
  simp only [adBlock, Finset.mem_filter] at hk
  simp only [adBlockAll, Finset.mem_Ico]
  exact hk.2

end AllScales

/-! ## Part A'. The clustering chain on an arbitrary scale set -/

section ChainOn

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Re-rooted clustering with an additive per-quadruple error:**
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M R] ≤ ε R · Z[#(C₁ ∩ C₂)] + K R · E R n x`. -/
def InfVol4ReRootedClusteringAddOn (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (M ε K : ℕ → ℝ)
    (E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n),
      ∑ u : {v // v ∈ boxFinset 4 n},
          fourCurrentReRootedFewSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
            (S R) (fun u k => ivAnnulus n u.1 k) (M R)
            ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u ≤
        ε R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ + K R * E R n x₁.1 x₂.1 x₃.1 x₄.1

/-- **Chain on clean blocks with an additive error.** #120's
`infVol4ReRootedClustering_of_blockEv_clean` with the hit deficit bounded by
`η₁ R · Z[#(C₁ ∩ C₂)] + E`; the error `E` comes out multiplied by
`K R = e^{t M R} a Σ_{i < #(T R)} ρ^i / ρ^4`. -/
theorem infVol4ReRootedClusteringAddOn_of_blockEv_clean {L : ℕ → ℕ} {S T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ S R)
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R)) {c₀ t : ℝ}
    {η₁ η₂ γ : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ)
    {E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ}
    (h₁ : InfVol4EvHitDeficitAdd L T Ev c₀ η₁ E) (h₂ : InfVol4EvOuterMixingClean L T Ev rlo ρout η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    InfVol4ReRootedClusteringAddOn L S M (fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ (T R).card +
        (1 - Real.exp (-t)) * (η₁ R + η₂ R) *
          ∑ i ∈ Finset.range (T R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) /
        (1 - c₀ * (1 - Real.exp (-t))) ^ 4 + γ R)
      (fun R => Real.exp (t * M R) * ((1 - Real.exp (-t)) *
          ∑ i ∈ Finset.range (T R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) /
        (1 - c₀ * (1 - Real.exp (-t))) ^ 4) E := by
  classical
  filter_upwards [h₁, h₂, hg] with R hR₁ hR₂ hRg x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR₁ x₁ x₂ x₃ x₄ hsep, hR₂ x₁ x₂ x₃ x₄ hsep, hRg x₁ x₂ x₃ x₄ hsep] with
    n hn₁ hn₂ hng g₁ g₂ g₃ g₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, g₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, g₃⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set Zs := ivCard n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩
  set Eb := E R n x₁.1 x₂.1 x₃.1 x₄.1
  set w := fun u => ivRW n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩ u
  set I : {v // v ∈ boxFinset 4 n} → Finset ℕ :=
    fun u => (T R).filter fun j => IvClean (rlo R) (ρout R) xs u.1 j
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hρpos : 0 < ρ := by
    have := Real.exp_pos (-t)
    nlinarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hw : ∀ u, Summable (w u) := fun u => summable_reRootedWeight G _ _ _ _ _ _ _ _ u
  have hw0 : ∀ u, ∀ q, 0 ≤ w u q := fun u =>
    reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u
  have hIS : ∀ u, I u ⊆ T R := fun u => Finset.filter_subset _ _
  have hID : ∀ u, (T R \ I u).card ≤ 4 := fun u =>
    card_sdiff_filter_ivClean_le (hord R) (T R) xs u.1
  -- the deficits on clean blocks
  set Dc : {v // v ∈ boxFinset 4 n} → ℕ → ℝ := fun u k =>
    if k ∈ I u then condHitDeficit (w u) (Ev R n X₁ X₃ u) (I u) c₀ k else 0
  have hDc : ∀ k ∈ T R, ∑ u, Dc u k ≤ (η₁ R + η₂ R) * Zs + Eb := by
    intro k hk
    have hpt : ∀ u, Dc u k ≤
        max 0 (c₀ * wInt (w u) (fun _ => 1) -
          wInt (w u) (fun q => if Ev R n X₁ X₃ u k q then 1 else 0)) +
        (if IvClean (rlo R) (ρout R) xs u.1 k then
          outerMixingDefect (w u) (Ev R n X₁ X₃ u) (I u) k else 0) := by
      intro u
      simp only [Dc]
      by_cases hku : k ∈ I u
      · have hcl : IvClean (rlo R) (ρout R) xs u.1 k := (Finset.mem_filter.1 hku).2
        rw [ite_eq_left hku, ite_eq_left hcl]
        exact condHitDeficit_le_hit_add_mixing (hw u) (hw0 u) _ (I u) c₀ k
      · rw [ite_eq_right hku]
        have : 0 ≤ if IvClean (rlo R) (ρout R) xs u.1 k then
            outerMixingDefect (w u) (Ev R n X₁ X₃ u) (I u) k else 0 := by
          split_ifs
          · exact outerMixingDefect_nonneg _ _ _ _
          · exact le_rfl
        have := le_max_left 0 (c₀ * wInt (w u) (fun _ => 1) -
          wInt (w u) (fun q => if Ev R n X₁ X₃ u k q then 1 else 0))
        linarith
    refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
    rw [Finset.sum_add_distrib]
    have e₁ := hn₁ g₁ g₂ g₃ g₄ k hk
    have e₂ := hn₂ g₁ g₂ g₃ g₄ k hk
    change _ ≤ η₁ R * Zs + Eb at e₁
    change _ ≤ η₂ R * Zs at e₂
    linarith
  have hDc0 : ∀ u k, 0 ≤ Dc u k := fun u k => by
    simp only [Dc]
    split_ifs
    · exact condHitDeficit_nonneg _ _ _ _ _
    · exact le_rfl
  -- per point: block reduction, glue, clean Chernoff
  have hu : ∀ u : {v // v ∈ boxFinset 4 n},
      ρ ^ 4 * wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R
          then 1 else 0) ≤
        Real.exp (t * M R) * (ρ ^ (T R).card * wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * Dc u k) := by
    intro u
    have := wInt_count_lt_le_clean (hw u) (hw0 u) (Ev R n X₁ X₃ u) hc0 hc₀ ht (hIS u) (hID u)
      (M R)
    refine this.trans (le_of_eq ?_)
    congr 2
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Dc]
    split_ifs
    · rfl
    · simp
  have hZu := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc X₁ ⟨x₂.1, g₂⟩) ∅
    (pairSrc X₃ ⟨x₄.1, g₄⟩) ∅ X₁ X₃
  have hch : ρ ^ 4 * ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
        if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R then 1 else 0) ≤
      Real.exp (t * M R) * (ρ ^ (T R).card + a * (η₁ R + η₂ R) *
        ∑ i ∈ Finset.range (T R).card, ρ ^ i) * Zs +
        Real.exp (t * M R) * (a * ∑ i ∈ Finset.range (T R).card, ρ ^ i) * Eb := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ => hu u).trans ?_
    have hswap : ∑ u : {v // v ∈ boxFinset 4 n}, ∑ k ∈ T R,
          ρ ^ ((T R).filter (· < k)).card * Dc u k =
        ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ∑ u, Dc u k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    calc _ = Real.exp (t * M R) * (ρ ^ (T R).card * ∑ u, wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ∑ u, Dc u k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hswap]
      _ ≤ Real.exp (t * M R) * (ρ ^ (T R).card * Zs +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ((η₁ R + η₂ R) * Zs + Eb)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hZu (pow_nonneg hρpos.le _)
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) ha0
            exact mul_le_mul_of_nonneg_left (hDc k hk) (pow_nonneg hρpos.le _)
      _ = _ := by
          rw [← Finset.sum_mul, sum_rank_pow_eq_geom]
          ring
  have hglue := hng g₁ g₂ g₃ g₄
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρpos 4
  have hch' : ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
        if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R then 1 else 0) ≤
      Real.exp (t * M R) * (ρ ^ (T R).card + a * (η₁ R + η₂ R) *
        ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 * Zs +
        Real.exp (t * M R) * (a * ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 * Eb := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hρ4]
    linarith
  calc _ = ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
          if ((hitPattern (fun k q => ivHit n X₁ X₃ u k q) (S R) q).card : ℝ) <
            M R then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => fourCurrentReRootedFewSum_eq_wInt G _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
          if ((hitPattern (blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R)) (T R) q).card : ℝ) <
            M R then 1 else 0) :=
        Finset.sum_le_sum fun u _ =>
          wInt_mono (hw0 u) (summable_mul_of_abs_le (hw u) (hw0 u) fun ω => abs_ite_one_zero_le _)
            (summable_mul_of_abs_le (hw u) (hw0 u) fun ω => abs_ite_one_zero_le _)
            fun q => ite_card_lt_le_block _ (b R) (T R) (S R) (hb R) (hd R) (M R) q
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n},
          (wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R
              then 1 else 0) +
            ∑ j ∈ T R, wInt (w u) (fun q => if Ev R n X₁ X₃ u j q ∧
              ¬ blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R) j q then 1 else 0)) :=
        Finset.sum_le_sum fun u _ => wInt_count_lt_le_glue (hw u) (hw0 u) _ _ (T R) (M R)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        change _ ≤ _ * Zs + _ * Eb
        rw [add_mul]
        linarith [hch', hglue]

theorem exists_reRootedClusteringAddOn_of_blockEv_clean {L : ℕ → ℕ} {S T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ S R)
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ η₂ γ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hγ : ∀ R, 0 ≤ γ R) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    {E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ} {η' : ℕ → ℝ} (hη' : ∀ R, 0 ≤ η' R)
    (hη't : Tendsto η' atTop (nhds 0))
    (h₁ : InfVol4EvHitDeficitAdd L T Ev c₀ η₁ E) (h₂ : InfVol4EvOuterMixingClean L T Ev rlo ρout η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    ∃ M ε K : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ (∀ R, 0 ≤ K R) ∧ Tendsto (fun R => K R * η' R) atTop (nhds 0) ∧
      InfVol4ReRootedClusteringAddOn L S M ε K E := by
  set η : ℕ → ℝ := fun R => η₁ R + η₂ R with hηdef
  have hη : ∀ R, 0 ≤ η R := fun R => add_nonneg (hη₁ R) (hη₂ R)
  have hηt : Tendsto η atTop (nhds 0) := by simpa using hη₁t.add hη₂t
  set ρ := 1 - c₀ * (1 - Real.exp (-1)) with hρ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρ0 4
  set f : ℕ → ℝ := fun R => ρ ^ (T R).card + η R / c₀ + η' R with hf
  have hf0 : ∀ R, 0 < f R := fun R => by
    have := hη R
    have : 0 ≤ η R / c₀ := div_nonneg this hc₀.le
    have := pow_pos hρ0 (T R).card
    have := hη' R
    simp only [hf]; linarith
  have hft : Tendsto f atTop (nhds 0) := by
    have h1 : Tendsto (fun R => ρ ^ (T R).card) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hTt
    have h2 : Tendsto (fun R => η R / c₀) atTop (nhds 0) := by
      simpa using hηt.div_const c₀
    simpa [hf] using (h1.add h2).add hη't
  set g : ℕ → ℝ := fun R => Real.sqrt (f R) with hg'
  have hg0 : ∀ R, 0 < g R := fun R => Real.sqrt_pos.2 (hf0 R)
  have hgsq : ∀ R, g R ^ 2 = f R := fun R => Real.sq_sqrt (hf0 R).le
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hft
    rw [Real.sqrt_zero] at this
    exact this
  set M : ℕ → ℝ := fun R => max 1 (Real.log (g R)⁻¹) with hM
  have hX0 : ∀ R, 0 ≤ Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) := fun R => by
    have := hη R
    have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
    simp only [hηdef] at *
    positivity
  have ha0 : 0 ≤ 1 - Real.exp (-1) := by linarith
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 +
        γ R, fun R => Real.exp (1 * M R) * ((1 - Real.exp (-1)) *
          ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4,
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_, fun R => ?_, ?_,
    infVol4ReRootedClusteringAddOn_of_blockEv_clean hord hb hd hc₀.le hc₁ zero_le_one M h₁ h₂ hg⟩
  · have hg'' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg''.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · exact add_nonneg (div_nonneg (hX0 R) hρ4.le) (hγ R)
  · have hup : Tendsto (fun R => (Real.exp 1 * f R + g R) / ρ ^ 4 + γ R) atTop (nhds 0) := by
      simpa using (((hft.const_mul (Real.exp 1)).add hgt).div_const (ρ ^ 4)).add hγt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => add_nonneg (div_nonneg (hX0 R) hρ4.le) (hγ R)) fun R => ?_
    have hmain : Real.exp (1 * M R) * (ρ ^ (T R).card +
        (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) ≤
        Real.exp 1 * f R + g R :=
      calc _ ≤ Real.exp (M R) * (ρ ^ (T R).card + η R / c₀) := mixingError_le hc₀ hc₁ (hη R) _
        _ ≤ Real.exp (M R) * f R := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            simp only [hf]; linarith [hη' R]
        _ = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
        _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
        _ = Real.exp 1 * f R + g R := by rw [hgsq]
    have := div_le_div_of_nonneg_right hmain hρ4.le
    linarith
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg ha0 (Finset.sum_nonneg fun i _ => pow_nonneg hρ0.le i))) hρ4.le
  · have hup : Tendsto (fun R => (Real.exp 1 * f R + g R) / (c₀ * ρ ^ 4)) atTop (nhds 0) := by
      simpa using ((hft.const_mul (Real.exp 1)).add hgt).div_const (c₀ * ρ ^ 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg ha0 (Finset.sum_nonneg fun i _ => pow_nonneg hρ0.le i))) hρ4.le) (hη' R))
      fun R => ?_
    have hgeom := one_sub_mul_geom_le_one hρ0.le (T R).card
    have hS : (1 - Real.exp (-1)) * ∑ i ∈ Finset.range (T R).card, ρ ^ i ≤ 1 / c₀ := by
      rw [le_div_iff₀ hc₀]
      have h1ρ : 1 - ρ = c₀ * (1 - Real.exp (-1)) := by rw [hρ]; ring
      rw [h1ρ] at hgeom
      linarith
    have hfη : η' R ≤ f R := by
      have := hη R
      have := div_nonneg this hc₀.le
      have := pow_pos hρ0 (T R).card
      simp only [hf]; linarith
    have hmain : Real.exp (M R) * f R ≤ Real.exp 1 * f R + g R := by
      calc Real.exp (M R) * f R = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
        _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
        _ = Real.exp 1 * f R + g R := by rw [hgsq]
    have hSn : 0 ≤ (1 - Real.exp (-1)) * ∑ i ∈ Finset.range (T R).card, ρ ^ i :=
      mul_nonneg ha0 (Finset.sum_nonneg fun i _ => pow_nonneg hρ0.le i)
    calc Real.exp (1 * M R) * ((1 - Real.exp (-1)) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) /
          ρ ^ 4 * η' R
        ≤ Real.exp (M R) * (1 / c₀) / ρ ^ 4 * f R := by
          rw [one_mul]
          have h1 : Real.exp (M R) * ((1 - Real.exp (-1)) *
              ∑ i ∈ Finset.range (T R).card, ρ ^ i) ≤ Real.exp (M R) * (1 / c₀) :=
            mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le
          have h2 := div_le_div_of_nonneg_right h1 hρ4.le
          exact mul_le_mul h2 hfη (hη' R) (by positivity)
      _ = Real.exp (M R) * f R / (c₀ * ρ ^ 4) := by field_simp
      _ ≤ (Real.exp 1 * f R + g R) / (c₀ * ρ ^ 4) :=
          div_le_div_of_nonneg_right hmain (by positivity)


open Classical in
/-- **Summed tree bound from additive clustering and the block-summed bad weight.** With the
hit-deficit error `E = c₀ Z(∅)⁴ · badTree₅`, `InfVol4ReRootedClusteringAddOn L S M ε K E` and
`InfVol4BlockBadWeight5 L Good η'` give
`InfVol4SummedTreeDiagram L (2(ε + 1/M)) (2 c₀ K η' m₂²)`. -/
theorem summedTree_of_clusteringAddOn {L : ℕ → ℕ} {S : ℕ → Finset ℕ} {M ε K η' : ℕ → ℝ}
    {Good : IvGoodPoint5}
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hM : ∀ R, 0 < M R) (hε : ∀ R, 0 ≤ ε R) (hK : ∀ R, 0 ≤ K R)
    (hcl : InfVol4ReRootedClusteringAddOn L S M ε K
      (fun R n x₁ x₂ x₃ x₄ => c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁ x₂ x₃ x₄)))
    (hbad : InfVol4BlockBadWeight5 L Good η') :
    InfVol4SummedTreeDiagram L (fun R => 2 * (ε R + 1 / M R))
      (fun R => 2 * c₀ * K R * η' R * ivBlockM2 R ^ 2) := by
  filter_upwards [hcl, hbad] with R hR hbR
  set B := {v // v ∈ boxFinset 4 (2 * R)}
  set a := ε R + 1 / M R
  have ha : 0 ≤ a := add_nonneg (hε R) (by have := hM R; positivity)
  have hkc : 0 ≤ 2 * c₀ * K R := by have := hK R; positivity
  -- per quadruple, eventually in `n`
  have hq : ∀ x₁ x₂ x₃ x₄ : B, ∀ᶠ n : ℕ in atTop,
      (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivBoxNegU4 x₁.1 x₂.1 x₃.1 x₄.1 n else 0) ≤
        2 * a * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1
          else 0) +
        2 * c₀ * K R * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0) := by
    intro x₁ x₂ x₃ x₄
    by_cases hs : IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1
    · filter_upwards [hR x₁ x₂ x₃ x₄ hs, eventually_ge_atTop (2 * R)] with n hn hnR
      have hm : ∀ x : B, x.1 ∈ boxFinset 4 n := fun x => boxFinset_mono hnR x.2
      simp only [hs, ite_true]
      set G := graphS 4 (boxFinset 4 n)
      have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
        unitEdgeCoupling_nonneg G e
      have hle := fourCurrentClusterIntersectSum_le_reRooted G betaC_four_pos.le hJ
        (pairSrc ⟨x₁.1, hm x₁⟩ ⟨x₂.1, hm x₂⟩) ∅ (pairSrc ⟨x₃.1, hm x₃⟩ ⟨x₄.1, hm x₄⟩) ∅
        (S R) (fun u k => ivAnnulus n u.1 k)
        (fun u _ _ hjj => ivAnnulus_disjoint n u.1 hjj) (hM R) ⟨x₁.1, hm x₁⟩ ⟨x₃.1, hm x₃⟩
      have hc := hn (hm x₁) (hm x₂) (hm x₃) (hm x₄)
      have hD := neg_ursell4_le_of_cluster_add G betaC_four_pos.le hJ
        ⟨x₁.1, hm x₁⟩ ⟨x₂.1, hm x₂⟩ ⟨x₃.1, hm x₃⟩ ⟨x₄.1, hm x₄⟩ (a := a)
        (D := K R * (c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1)))
        (by simp only [a, add_mul]; linarith)
      have hZ4 : 0 < ivZ0 n ^ 4 := pow_pos (currentSum_empty_pos G _ _) 4
      have hDe : 2 * (K R * (c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1))) /
          currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅ ^ 4 =
          2 * c₀ * K R * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 := by
        change _ / ivZ0 n ^ 4 = _
        rw [show 2 * (K R * (c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1))) =
          (2 * c₀ * K R * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1) * ivZ0 n ^ 4 by ring,
          mul_div_cancel_right₀ _ hZ4.ne']
      rw [hDe] at hD
      rw [ivBoxNegU4_eq (hm x₁) (hm x₂) (hm x₃) (hm x₄)]
      have htr := box_treeDiagram_le_ivTree (hm x₁) (hm x₂) (hm x₃) (hm x₄)
      have h2a : 0 ≤ 2 * a := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htr h2a]
    · exact Eventually.of_forall fun n => by
        simp only [hs, ite_false, mul_zero, add_zero, le_refl]
  have hall : ∀ᶠ n : ℕ in atTop, ∀ x₁ x₂ x₃ x₄ : B,
      (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivBoxNegU4 x₁.1 x₂.1 x₃.1 x₄.1 n else 0) ≤
        2 * a * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1
          else 0) +
        2 * c₀ * K R * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0) :=
    eventually_all.2 fun x₁ => eventually_all.2 fun x₂ => eventually_all.2 fun x₃ =>
      eventually_all.2 fun x₄ => hq x₁ x₂ x₃ x₄
  have hlim : Tendsto (fun n => ∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
      (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivBoxNegU4 x₁.1 x₂.1 x₃.1 x₄.1 n else 0))
      atTop (𝓝 (∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
        (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then -ivUrsell4 x₁.1 x₂.1 x₃.1 x₄.1
          else 0))) := by
    refine tendsto_finsetSum _ fun x₁ _ => tendsto_finsetSum _ fun x₂ _ =>
      tendsto_finsetSum _ fun x₃ _ => tendsto_finsetSum _ fun x₄ _ => ?_
    by_cases hs : IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1
    · simp only [hs, ite_true]; exact tendsto_ivBoxNegU4 _ _ _ _
    · simp only [hs, ite_false]; exact tendsto_const_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [hall, hbR] with n hn hbn
  calc _ ≤ ∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
        (2 * a * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1
          else 0) +
        2 * c₀ * K R * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0)) :=
        Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun x₃ _ => Finset.sum_le_sum fun x₄ _ => hn x₁ x₂ x₃ x₄
    _ = 2 * a * (∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1 else 0)) +
        2 * c₀ * K R * (∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
            ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hbn hkc
        simp only [a] at this ⊢
        linarith

open Classical in
/-- **Block-summed headline on any admissible block scales (P35-C17c (a)).** As #148's
`adc_4d_block_wick_of_scales_momentSplit_of_goodBall`, with the 5-point good predicate (arity of
P35-C17a's `GoodHarnack4`): the pointwise moment Props on good points and the **block-summed** bad
weight `Σ_{sep x ∈ B_{2R}⁴} Σ_{u not good} Π⟨σ_{x_i} σ_u⟩ ≤ η' m₂²` replace #125's per-quadruple
bad-source weight. -/
theorem adc_4d_block_wick_of_scales_summed5_of_goodBallOn
    {S T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ} {rlo rhi ρout : ℕ → ℕ → ℕ} {t M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ S R)
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    (hgaps : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ^ 4 ≤ rhi R j ∧ rhi R j + 1 < ρout R j ∧
      rhi R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j)
    (hρ : ∀ R j, rhi R j ≤ ρout R j) (hR : ∀ R, ∀ j ∈ T R, rlo R j ≤ R)
    (hlo : ∀ R, ∀ j ∈ T R, 2 ^ t R * 2 ^ j ≤ rlo R j) (ht : Tendsto t atTop atTop)
    (hrin : ∀ R j i, i < M R → rhi R j ≤ r R j i)
    (hrout : ∀ R j i, i < M R → r R j (i + 1) ≤ ρout R j)
    (hrmono : ∀ R j, Monotone (r R j)) (hMt : Tendsto M atTop atTop)
    {Good : IvGoodPoint5} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (M R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLower5 adL T b rlo rhi Good β c ηL)
    (hup : InfVol4WideSecondMomentUpper5 adL T b rlo rhi Good β C ηU)
    (hbad : InfVol4BlockBadWeight5 adL Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  -- glue (#128) and near crossings (#139) on these scales
  obtain ⟨Kg, hKg, hglue⟩ := infVol4BlockGlue_of_scales adL T b rlo rhi t
    (fun R j hj => (hgaps R j hj).1) (fun R j hj => (hgaps R j hj).2.1) hlo
  have hgap' : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ≤ rhi R j ∧ 4 ≤ rhi R j ∧
      rhi R j + 1 < ρout R j ∧ rhi R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j := by
    intro R j hj
    obtain ⟨h4, hp, h1, h2, h3⟩ := hgaps R j hj
    have hle : rlo R j ≤ rhi R j :=
      (Nat.le_self_pow (by norm_num) _).trans hp
    exact ⟨h4, hle, h4.trans hle, h1, h2, h3⟩
  obtain ⟨Kn, hKn, hnear⟩ := infVol4NearBufferTwoDisjointCrossings_of_scales T rlo rhi ρout t
    hgap' hR fun R j hj => (Nat.le_mul_of_pos_right _ (by positivity)).trans (hlo R j hj)
  -- far crossings from the good-exterior merge bound (#145, #142)
  have hmerge := subAnnulusCondMergeD_of_goodBall (T := T) (ρout := ρout) (M := M) hc₁.le
    hrmono δ ε hε hgood
  have hcross := bufferTwoCrossings_of_subAnnulusCondMergeD hc₁.le hc₁₁ hrin hrout hmerge
  -- the additive hit deficit from the 5-point moment Props
  set c₀ := min (c ^ 2 / C) 1
  have hc₀ : 0 < c₀ := lt_min (by positivity) one_pos
  have hhit := evHitDeficitAdd_of_five (b := b) (rlo := rlo) (rhi := rhi) hβ hc hC hc₀.le
    (min_le_left (c ^ 2 / C) 1) hlow hup
  have hη : ∀ R, 0 ≤ ηL R + ηU R := fun R => add_nonneg (hηL R) (hηU R)
  have hηt : Tendsto (fun R => ηL R + ηU R) atTop (𝓝 0) := by simpa using hηLt.add hηUt
  set εf : ℕ → ℝ := fun R => (1 - c₁) ^ M R + ∑ i ∈ range (M R), (c₁ * δ R i + ε R i)
  have hεf : ∀ R, 0 ≤ εf R := fun R => add_nonneg (pow_nonneg (by linarith) _)
    (Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg hc₁.le (hδ R i)) (hε R i))
  have hεft : Tendsto εf atTop (𝓝 0) := tendsto_subMerge_eps hc₁ hc₁₁ hMt hδεt
  set εn : ℕ → ℝ := fun R => Kn * (1 / 2) ^ t R
  have hεn : ∀ R, 0 ≤ εn R := fun R => mul_nonneg hKn (by positivity)
  have hεnt : Tendsto εn atTop (𝓝 0) := tendsto_glue_error ht
  have hγ : ∀ R, 0 ≤ Kg * (1 / 2 : ℝ) ^ t R := fun R => mul_nonneg hKg (by positivity)
  have hγt : Tendsto (fun R => Kg * (1 / 2 : ℝ) ^ t R) atTop (𝓝 0) := tendsto_glue_error ht
  -- the additive clean chain
  obtain ⟨Mc, ε₀, K, hM, hMct, hε₀, hε₀t, hK, hKt, hcl⟩ :=
    exists_reRootedClusteringAddOn_of_blockEv_clean
    hord hb hd hTt hc₀ (min_le_right _ _)
    (fun R => mul_nonneg hc₀.le (hη R))
    (fun R => mul_nonneg zero_le_two (mul_nonneg (by norm_num) (add_nonneg (hεf R) (hεn R))))
    hγ (by simpa using hηt.const_mul c₀)
    (by simpa using ((hεft.add hεnt).const_mul 4).const_mul 2) hγt hη' hη't hhit
    (evOuterMixingClean_of_sumBoxMixingClean
      (ivWideShellEv_sumLocal (ρin := rhi) (fun R j _ => le_rfl)
        fun R j _ j' _ hjj' => hord R j j' hjj')
      (sumBoxMixingClean_of_singleCurrent hεf hεn (singleCurrentBoxMixing_of_twoCrossings hρ hcross)
        (nearSingleCurrentBoxMixing_of_twoCrossings hρ hnear))) hglue
  -- the summed tree bound and the summed Wick limit
  have hT := summedTree_of_clusteringAddOn hc₀.le hM hε₀ hK hcl hbad
  refine adc_4d_block_wick_of_summedTree adL
    (A := fun R => 2 * (ε₀ R + 1 / Mc R)) (ζ := fun R => 2 * c₀ * K R * η' R)
    (fun R => mul_nonneg zero_le_two (add_nonneg (hε₀ R) (by have := hM R; positivity)))
    hT quarter_scale_rate ?_ ?_
  · have := (hε₀t.add hMct.inv_tendsto_atTop).const_mul 2
    simpa [one_div] using this
  · have := hKt.const_mul (2 * c₀)
    simpa [mul_assoc] using this

open Classical in
/-- **Block-summed infinite-bubble branch on the adaptive blocks.** #148's adaptive branch with the
5-point moment Props and the block-summed bad weight `InfVol4BlockBadWeight5`. -/
theorem adc_4d_block_wick_adaptive_summed5_of_goodBall_all
    (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2)
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLower5 adL adT (fun _ j => adBlockAll j)
      (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : InfVol4WideSecondMomentUpper5 adL adT (fun _ j => adBlockAll j)
      (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : InfVol4BlockBadWeight5 adL Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ adT R, ∀ u x : {v // v ∈ boxFinset 4 n},
      adOut j ≤ supDist u.1 x.1 → ∀ i < adSubM R,
        ∃ GoodExt : IvExtPair n u (adSubR j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (adSubR j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (adSubR j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (adSubR j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_of_scales_summed5_of_goodBallOn (T := adT)
    (S := fun R => (adT R).biUnion adBlockAll)
    (b := fun _ j => adBlockAll j) (rlo := fun _ j => adRlo j) (rhi := fun _ j => adRhi j)
    (ρout := fun _ j => adOut j) (t := fun R => adJ R / 2) (M := adSubM)
    (r := fun _ j i => adSubR j i)
    (fun _ _ _ h => adOut_le_adRlo h) (fun _ _ hj => Finset.subset_biUnion_of_mem adBlockAll hj)
    (fun _ => adBlockAll_disjoint _) tendsto_card_adT
    (fun _ j _ => ⟨four_le_adRlo j, adRlo_pow_four_le j, adRhi_add_one_lt j,
      adRhi_pow_four_le j, adRlo_pow_seven_le j⟩)
    (fun _ j => adRhi_le_adOut j)
    (fun R j hj => ((adRlo_le_adRhi j).trans (adRhi_le_adOut j)).trans
      ((adOut_le_adL hj).trans (adL_le R)))
    (fun _ _ hj => two_pow_mul_le_adRlo (adT_ge hj)) tendsto_adJ_half
    (fun _ j i _ => adRhi_le_adSubR j i) (fun _ j i _ => adSubR_le_adOut j (i + 1))
    (fun _ j => adSubR_mono j) tendsto_adSubM
    (fun _ j => lt_of_lt_of_le one_pos (one_le_adBub hS j)) hc hC hc₁ hc₁₁ hηL hηU hη'
    hηLt hηUt hη't δ ε hδ hε hδεt hlow hup hbad hgood

open Classical in
/-- **The two-branch 4D block-Wick theorem, block-summed (P35-C17c (a)).** As #148's
`adc_4d_block_wick_two_branch`, with the 5-point good predicate and the block-summed bad weight;
every hypothesis is used only on the infinite-bubble branch `¬ Summable G²`. -/
theorem adc_4d_block_wick_two_branch_summed5_all
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun _ j => adBlockAll j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun _ j => adBlockAll j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hgood : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ adT R, ∀ u x : {v // v ∈ boxFinset 4 n},
      adOut j ≤ supDist u.1 x.1 → ∀ i < adSubM R,
        ∃ GoodExt : IvExtPair n u (adSubR j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (adSubR j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (adSubR j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (adSubR j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  by_cases hS : Summable fun z : Site 4 => Gc z ^ 2
  · exact adc_4d_block_wick_of_summable_bubble hS
  · exact adc_4d_block_wick_adaptive_summed5_of_goodBall_all hS hc hC hc₁ hc₁₁ hηL hηU hη'
      hηLt hηUt hη't δ ε hδ hε hδεt (hlow hS) (hup hS) (hbad hS) (hgood hS)

open Classical in
/-- **Two-branch block-summed theorem from the merge pieces (P35-C17c (a)+(b)).** The good-exterior
ball bound of `adc_4d_block_wick_two_branch_summed5` is replaced by the single named Prop
`InfVol4BallMergePieces` on `T_adapt`'s nested sub-annuli, with slack `ε₁ + ε₂`. -/
theorem adc_4d_block_wick_two_branch_summed5_of_mergePieces_all
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun _ j => adBlockAll j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun _ j => adBlockAll j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hpieces : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_two_branch_summed5_all hc hC hc₁ hc₁₁ hηL hηU hη' hηLt hηUt hη't δ
    (fun R i => ε₁ R i + ε₂ R i) hδ (fun R i => add_nonneg (hε₁ R i) (hε₂ R i)) hδεt
    hlow hup hbad fun hS => goodBall_of_ballMergePieces (hpieces hS)

end ChainOn

/-! ## Part A''. The all-scale headline with the bad weight discharged -/

section AllScaleHeadline

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **All-scale headline, bad weight discharged (P35-C19a (a)).** #154's
`adc_4d_three_core_headline_of_moments` with the regular-scale blocks `adBlock (L R) j` replaced by
all window scales `adBlockAll j`: `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`, given the 5-point moment
Props on `GoodHarnack4Box` points for the shell counts on **all** scales of the window, and Core 3
(`InfVol4BallMergePieces`), each on the infinite-bubble branch only. No regularity enters. -/
theorem adc_4d_all_scales_headline_of_moments
    {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun _ j => adBlockAll j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R)
        (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun _ j => adBlockAll j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R)
        (fun _ j => adBub j) C ηU)
    (hpieces : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨K, hK, hbad⟩ := blockBadWeight5_goodHarnack4Box
  exact adc_4d_block_wick_two_branch_summed5_of_mergePieces_all hc hC hc₁ hc₁₁ hηL hηU
    (fun R => div_nonneg hK.le (by positivity)) hηLt hηUt (tendsto_tc_badRate K) δ ε₁ ε₂ hδ
    hε₁ hε₂ hδεt hlow hup (fun _ => hbad) hpieces

end AllScaleHeadline

/-! ## Part B. Deterministic count comparisons and a weighted Cauchy-Schwarz -/

section Counts

/-- **The all-scale annuli tile the window:** `⋃_{k ∈ [2a_j, b_j)} A_k(u) = W_j(u)`. -/
theorem biUnion_adBlockAll_eq (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) :
    ((adBlockAll j).biUnion fun k => ivAnnulus n u.1 k) = adWindowSet n u j := by
  ext v
  rw [Finset.mem_biUnion]
  have hW : v ∈ adWindowSet n u j ↔
      4 ^ (2 * adA j) ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < 4 ^ adB j := by
    unfold adWindowSet adWlo adWhi
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hA : ∀ k, v ∈ ivAnnulus n u.1 k ↔
      4 ^ k ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < 4 ^ (k + 1) := fun k => by
    unfold ivAnnulus
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rw [hW]
  constructor
  · rintro ⟨k, hk, hv⟩
    rw [hA] at hv
    simp only [adBlockAll, Finset.mem_Ico] at hk
    exact ⟨(Nat.pow_le_pow_right (by norm_num) hk.1).trans hv.1,
      hv.2.trans_le (Nat.pow_le_pow_right (by norm_num) hk.2)⟩
  · rintro ⟨hv₁, hv₂⟩
    have hd : supDist u.1 v.1 ≠ 0 := by
      have := Nat.one_le_pow (2 * adA j) 4 (by norm_num); omega
    refine ⟨Nat.log 4 (supDist u.1 v.1), ?_, (hA _).2 ⟨Nat.pow_log_le_self 4 hd,
      Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
    simp only [adBlockAll, Finset.mem_Ico]
    exact ⟨Nat.le_log_of_pow_le (by norm_num) hv₁, Nat.log_lt_of_lt_pow hd hv₂⟩

open Classical in
/-- **One-sided window event** of a current `m`: some `v ∈ W` is joined to `u` in `m` but its
cluster in the shell-restricted `m` meets only one boundary of the shell `[r₁, r₂)`. -/
def ivOneSidedIn (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (W : Finset {v // v ∈ boxFinset 4 n})
    (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) : Prop :=
  ∃ v ∈ W, CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧ ivShellOneSided n u r₁ r₂ m v

open Classical in
/-- **The deficit of the shell count is carried by the one-sided event (0 Props):** for `W`
inside the block annuli `B` and inside the shell `[r₁, r₂)`,
`N_W - N_W · 1[OS(n₁+n₁') ∨ OS(n₂+n₂')] ≤ N^{sh}_W`. -/
theorem pairConnCount_sub_oneSided_le_wideShell {n : ℕ} (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    pairConnCount (graphS 4 (boxFinset 4 n)) W u (pairSum (graphS 4 (boxFinset 4 n)) q.1)
        (pairSum (graphS 4 (boxFinset 4 n)) q.2) -
      pairConnCount (graphS 4 (boxFinset 4 n)) W u (pairSum (graphS 4 (boxFinset 4 n)) q.1)
        (pairSum (graphS 4 (boxFinset 4 n)) q.2) *
        (if ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
            ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) ≤
      ivWideShellCount n u B r₁ r₂ q := by
  set G := graphS 4 (boxFinset 4 n)
  set m₁ := pairSum G q.1
  set m₂ := pairSum G q.2
  split_ifs with hOS
  · rw [mul_one, sub_self]
    exact ivWideShellCount_nonneg n u B r₁ r₂ q
  · rw [mul_zero, sub_zero, pairConnCount_eq_cross_add_not u W r₁ r₂ m₁ m₂]
    have hD : (W.filter fun v => (CurrentConnected G m₁ u v ∧ CurrentConnected G m₂ u v) ∧
        ¬ (ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v ∧
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro v hvW ⟨⟨hc₁, hc₂⟩, hx⟩
      obtain ⟨h₁, h₂⟩ := hWr v hvW
      apply hOS
      by_cases hx₁ : ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v
      · exact Or.inr ⟨v, hvW, hc₂,
          ivShellOneSided_of_not_crosses u m₂ hc₂ h₁ h₂ fun h => hx ⟨hx₁, h⟩⟩
      · exact Or.inl ⟨v, hvW, hc₁, ivShellOneSided_of_not_crosses u m₁ hc₁ h₁ h₂ hx₁⟩
    rw [hD, Finset.card_empty, Nat.cast_zero, add_zero]
    unfold ivWideShellCount
    rw [restrictConfig_sum₁_eq, restrictConfig_sum₂_eq]
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hWB hv.1, hv.2.2⟩

open Classical in
/-- **Off-cluster crossing count** of a current `m`: the `v ∈ ⋃_{k ∈ B} A_k(u)` on a crossing
cluster of the shell-restricted `m` that are **not** joined to `u` in `m`. -/
noncomputable def ivOffClusterCount (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (B : Finset ℕ)
    (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) : ℝ :=
  (((B.biUnion fun k => ivAnnulus n u.1 k).filter fun v =>
    ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m) v ∧
      ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) m u v).card : ℝ)

lemma ivOffClusterCount_nonneg (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (B : Finset ℕ)
    (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) : 0 ≤ ivOffClusterCount n u B r₁ r₂ m :=
  Nat.cast_nonneg _

lemma ivOffClusterCount_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (B : Finset ℕ)
    (r₁ r₂ : ℕ) (m : Current {v // v ∈ boxFinset 4 n}) :
    ivOffClusterCount n u B r₁ r₂ m ≤ (B.biUnion fun k => ivAnnulus n u.1 k).card := by
  classical
  unfold ivOffClusterCount
  exact_mod_cast Finset.card_filter_le _ _

open Classical in
/-- **Shell count versus global count (0 Props):** with `W = ⋃_{k ∈ B} A_k(u)`,
`N^{sh}_W ≤ N_W + D(n₁+n₁') + D(n₂+n₂')`, `D` the off-cluster crossing count. -/
theorem wideShell_le_pairConnCount_add_off {n : ℕ} (u : {v // v ∈ boxFinset 4 n})
    (B : Finset ℕ) (r₁ r₂ : ℕ) (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    ivWideShellCount n u B r₁ r₂ q ≤
      pairConnCount (graphS 4 (boxFinset 4 n)) (B.biUnion fun k => ivAnnulus n u.1 k) u
          (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2) +
        ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
        ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) := by
  set G := graphS 4 (boxFinset 4 n)
  set U := B.biUnion fun k => ivAnnulus n u.1 k
  unfold ivWideShellCount pairConnCount ivOffClusterCount
  rw [restrictConfig_sum₁_eq, restrictConfig_sum₂_eq]
  have hsub : (U.filter fun v =>
        ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) (pairSum G q.1)) v ∧
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) (pairSum G q.2)) v) ⊆
      ((U.filter fun v => CurrentConnected G (pairSum G q.1) u v ∧
          CurrentConnected G (pairSum G q.2) u v) ∪
        (U.filter fun v =>
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) (pairSum G q.1)) v ∧
            ¬ CurrentConnected G (pairSum G q.1) u v)) ∪
        (U.filter fun v =>
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) (pairSum G q.2)) v ∧
            ¬ CurrentConnected G (pairSum G q.2) u v) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h₁ : CurrentConnected G (pairSum G q.1) u v
    · by_cases h₂ : CurrentConnected G (pairSum G q.2) u v
      · exact Or.inl (Or.inl ⟨hv.1, h₁, h₂⟩)
      · exact Or.inr ⟨hv.1, hv.2.2, h₂⟩
    · exact Or.inl (Or.inr ⟨hv.1, hv.2.1, h₁⟩)
  have := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact_mod_cast this

end Counts

section WeightedCS

variable {Ω : Type*}

/-- **Weighted Cauchy-Schwarz, AM-GM form:** for `s > 0` and bounded `X`,
`Z[X · 1_E] ≤ (s/2) Z[X²] + (1/(2s)) Z[1_E]`. -/
theorem wInt_mul_ind_le {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → ℝ}
    {K : ℝ} (hX : ∀ ω, |X ω| ≤ K) (E : Ω → Prop) [DecidablePred E] {s : ℝ} (hs : 0 < s) :
    wInt w (fun ω => X ω * if E ω then 1 else 0) ≤
      s / 2 * wInt w (fun ω => X ω ^ 2) + 1 / (2 * s) * wInt w (fun ω => if E ω then 1 else 0) := by
  have s1 : Summable fun ω => w ω * X ω ^ 2 :=
    summable_mul_of_abs_le hw hw0 (C := K ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hX ω) 2
  have s2 : Summable fun ω => w ω * (if E ω then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hw hw0 (C := 1) fun ω => by split_ifs <;> simp
  have s3 : Summable fun ω => w ω * (X ω * if E ω then (1 : ℝ) else 0) :=
    summable_mul_of_abs_le hw hw0 (C := K) fun ω => by
      split_ifs
      · simpa using hX ω
      · simpa using (abs_nonneg _).trans (hX ω)
  unfold wInt
  rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left _).tsum_add (s2.mul_left _)]
  refine s3.tsum_le_tsum (fun ω => ?_) ((s1.mul_left _).add (s2.mul_left _))
  have hw := hw0 ω
  have key : X ω ≤ s / 2 * X ω ^ 2 + 1 / (2 * s) := by
    have e : s / 2 * X ω ^ 2 + 1 / (2 * s) - X ω = (s * X ω - 1) ^ 2 / (2 * s) := by
      field_simp
      ring
    have : 0 ≤ (s * X ω - 1) ^ 2 / (2 * s) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  beta_reduce
  split_ifs
  · nlinarith [mul_le_mul_of_nonneg_left key hw]
  · nlinarith [mul_nonneg hw (sq_nonneg (X ω))]

end WeightedCS

/-! ## Part C. Per-point moment transfers -/

section PerPoint

open Classical in
/-- **First moment of the shell count from the global count (0 Props).** For one re-rooting point
`u`, with `W` in the block annuli and in the shell: if `Z_u[N_W] ≥ a Z_u[1]`,
`Z_u[N_W²] ≤ b Z_u[1]` and the one-sided event has `Z_u[OS] ≤ θ Z_u[1]` with `θ ≤ a²/(4b)`, then
`Z_u[N^{sh}] ≥ (a/2) Z_u[1]`. The proof is `N^{sh} ≥ N_W - N_W 1_{OS}` and weighted
Cauchy-Schwarz. -/
theorem wInt_wideShell_ge_of_moments {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) {a b θ : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    (h1 : a * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
        (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2)))
    (h2 : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
        (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2) ^ 2) ≤
      b * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1))
    (h3 : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q =>
        if ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
          ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) ≤
      θ * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1))
    (hθ : θ ≤ a ^ 2 / (4 * b)) :
    a / 2 * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  set w := ivRW n x₁ x₂ x₃ x₄ u
  set N : FourCurrentConfig G → ℝ := fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)
  set E : FourCurrentConfig G → Prop := fun q =>
    ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∨ ivOneSidedIn n u W r₁ r₂ (pairSum G q.2)
  have hNb : ∀ q, |N q| ≤ W.card := fun q => by
    rw [abs_of_nonneg (pairConnCount_nonneg G _ _ _ _)]
    unfold pairConnCount
    exact_mod_cast Finset.card_filter_le _ _
  set s := a / (2 * b) with hs_def
  have hs : 0 < s := by positivity
  have hCS : wInt w (fun ω => N ω * if E ω then 1 else 0) ≤
      s / 2 * wInt w (fun ω => N ω ^ 2) + 1 / (2 * s) * wInt w (fun ω => if E ω then 1 else 0) :=
    wInt_mul_ind_le hw hw0 hNb E hs
  have hZ0 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  have hsN : Summable fun q => w q * N q := summable_mul_of_abs_le hw hw0 hNb
  have hsNE : Summable fun q => w q * (N q * if E q then 1 else 0) :=
    summable_mul_of_abs_le hw hw0 (C := W.card) fun q => by
      split_ifs
      · simpa using hNb q
      · simp only [mul_zero, abs_zero]; exact (abs_nonneg _).trans (hNb q)
  have hsS : Summable fun q => w q * ivWideShellCount n u B r₁ r₂ q :=
    summable_mul_of_abs_le hw hw0 fun q => by
      rw [abs_of_nonneg (ivWideShellCount_nonneg n u B r₁ r₂ q)]
      exact ivWideShellCount_le n u B r₁ r₂ q
  have hdiff : wInt w N - wInt w (fun q => N q * if E q then 1 else 0) ≤
      wInt w (fun q => ivWideShellCount n u B r₁ r₂ q) := by
    unfold wInt
    rw [← hsN.tsum_sub hsNE]
    refine (hsN.sub hsNE).tsum_le_tsum (fun q => ?_) hsS
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (pairConnCount_sub_oneSided_le_wideShell u W B r₁ r₂ hWB hWr q) (hw0 q)
  change wInt w (fun q => N q ^ 2) ≤ _ at h2
  change wInt w (fun q => if E q then 1 else 0) ≤ _ at h3
  have e1 : s / 2 * wInt w (fun q => N q ^ 2) ≤ s / 2 * (b * wInt w (fun _ => 1)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : 1 / (2 * s) * wInt w (fun q => if E q then 1 else 0) ≤
      1 / (2 * s) * (θ * wInt w (fun _ => 1)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e3 : 1 / (2 * s) * (θ * wInt w (fun _ => 1)) ≤
      1 / (2 * s) * (a ^ 2 / (4 * b) * wInt w (fun _ => 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ hZ0) (by positivity)
  have e4 : s / 2 * (b * wInt w (fun _ => 1)) +
      1 / (2 * s) * (a ^ 2 / (4 * b) * wInt w (fun _ => 1)) = a / 2 * wInt w (fun _ => 1) := by
    rw [hs_def]
    field_simp
    ring
  linarith

open Classical in
/-- **Second moment of the shell count from the global count (0 Props).** With
`U = ⋃_{k ∈ B} A_k(u)`: if `Z_u[N_U²] ≤ b Z_u[1]` and `Z_u[(D₁ + D₂)²] ≤ d Z_u[1]` (`D_l` the
off-cluster crossing counts), then `Z_u[(N^{sh})²] ≤ (2b + 2d) Z_u[1]`. -/
theorem wInt_wideShell_sq_le_of_moments {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (B : Finset ℕ) (r₁ r₂ : ℕ) {b d : ℝ}
    (h2 : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => pairConnCount (graphS 4 (boxFinset 4 n))
        (B.biUnion fun k => ivAnnulus n u.1 k) u
        (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2) ^ 2) ≤
      b * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1))
    (hD : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q =>
        (ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
          ivOffClusterCount n u B r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2)) ^ 2) ≤
      d * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1)) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q ^ 2) ≤
      (2 * b + 2 * d) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  set w := ivRW n x₁ x₂ x₃ x₄ u
  set U := B.biUnion fun k => ivAnnulus n u.1 k
  set K : ℝ := (U.card : ℝ)
  set N : FourCurrentConfig G → ℝ := fun q => pairConnCount G U u (pairSum G q.1) (pairSum G q.2)
  set D : FourCurrentConfig G → ℝ := fun q =>
    ivOffClusterCount n u B r₁ r₂ (pairSum G q.1) + ivOffClusterCount n u B r₁ r₂ (pairSum G q.2)
  have hN0 : ∀ q, 0 ≤ N q := fun q => pairConnCount_nonneg G _ _ _ _
  have hNb : ∀ q, N q ≤ K := fun q => by
    simp only [N, K]
    unfold pairConnCount
    exact_mod_cast Finset.card_filter_le _ _
  have hD0 : ∀ q, 0 ≤ D q := fun q =>
    add_nonneg (ivOffClusterCount_nonneg _ _ _ _ _ _) (ivOffClusterCount_nonneg _ _ _ _ _ _)
  have hDb : ∀ q, D q ≤ 2 * K := fun q => by
    have := ivOffClusterCount_le n u B r₁ r₂ (pairSum G q.1)
    have := ivOffClusterCount_le n u B r₁ r₂ (pairSum G q.2)
    simp only [D]
    linarith
  have hS0 : ∀ q, 0 ≤ ivWideShellCount n u B r₁ r₂ q := ivWideShellCount_nonneg n u B r₁ r₂
  have hSb : ∀ q, ivWideShellCount n u B r₁ r₂ q ≤ K := ivWideShellCount_le n u B r₁ r₂
  have sN : Summable fun q => w q * N q ^ 2 :=
    summable_mul_of_abs_le hw hw0 (C := K ^ 2) fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hN0 q) (hNb q) 2
  have sD : Summable fun q => w q * D q ^ 2 :=
    summable_mul_of_abs_le hw hw0 (C := (2 * K) ^ 2) fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hD0 q) (hDb q) 2
  have sS : Summable fun q => w q * ivWideShellCount n u B r₁ r₂ q ^ 2 :=
    summable_mul_of_abs_le hw hw0 (C := K ^ 2) fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hS0 q) (hSb q) 2
  have hpt : ∀ q, ivWideShellCount n u B r₁ r₂ q ^ 2 ≤ 2 * N q ^ 2 + 2 * D q ^ 2 := fun q => by
    have h := wideShell_le_pairConnCount_add_off u B r₁ r₂ q
    have hle : ivWideShellCount n u B r₁ r₂ q ≤ N q + D q := by
      simp only [N, D]; linarith
    nlinarith [hS0 q, sq_nonneg (N q - D q)]
  have hsum : wInt w (fun q => ivWideShellCount n u B r₁ r₂ q ^ 2) ≤
      2 * wInt w (fun q => N q ^ 2) + 2 * wInt w (fun q => D q ^ 2) := by
    unfold wInt
    rw [← tsum_mul_left, ← tsum_mul_left, ← (sN.mul_left 2).tsum_add (sD.mul_left 2)]
    refine sS.tsum_le_tsum (fun q => ?_) ((sN.mul_left 2).add (sD.mul_left 2))
    nlinarith [mul_le_mul_of_nonneg_left (hpt q) (hw0 q)]
  have hZ0 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  change wInt w (fun q => N q ^ 2) ≤ _ at h2
  change wInt w (fun q => D q ^ 2) ≤ _ at hD
  nlinarith

end PerPoint

/-! ## Part D. The box-level moment Props on all window scales -/

section BoxLevel

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- A site within sup-distance `b` of a point of `B_a` lies in `B_{a+b}`. -/
lemma tc2_mem_box_of_supDist {a b : ℕ} {x y : Site 4} (hx : x ∈ boxFinset 4 a)
    (h : supDist x y ≤ b) : y ∈ boxFinset 4 (a + b) := by
  rw [mem_boxFinset] at hx ⊢
  intro k
  have h1 := hx k
  have h2 := (bf_natAbs_sub_le_supDist x y k).trans h
  have e : y k = x k + (y k - x k) := by ring
  rw [e]
  exact (Int.natAbs_add_le _ _).trans (by omega)

/-- **The window bubble from below:** if the translate `u + B_{whi_j - 1}` lies in `B_n`, then
`B(W_j) ≤ Σ_{v ∈ W_j(u)} G(v - u)²`. -/
theorem adBub_le_window_sum (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (j : ℕ)
    (hu : ∀ z ∈ boxFinset 4 (adWhi j - 1), u.1 + z ∈ boxFinset 4 n) :
    adBub j ≤ ∑ v ∈ adWindowSet n u j, Gc (v.1 - u.1) ^ 2 := by
  classical
  have hsub : boxFinset 4 (adWlo j - 1) ⊆ boxFinset 4 (adWhi j - 1) :=
    boxFinset_mono (by have := adWlo_le_adWhi j; omega)
  have hB : adBub j = ∑ z ∈ boxFinset 4 (adWhi j - 1) \ boxFinset 4 (adWlo j - 1), Gc z ^ 2 := by
    unfold adBub ivBubble4
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hB]
  have hinj : Set.InjOn (fun v : {v // v ∈ boxFinset 4 n} => v.1 - u.1) (adWindowSet n u j) :=
    fun a _ b _ h => Subtype.ext (sub_left_injective h)
  rw [← Finset.sum_image (f := fun z => Gc z ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => sq_nonneg _)
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
  refine Finset.mem_image.mpr ⟨⟨u.1 + z, hu z hz₁⟩, ?_, by simp⟩
  have hd : u.1 + z - u.1 = z := add_sub_cancel_left _ _
  have hup : supDist u.1 (u.1 + z) ≤ adWhi j - 1 :=
    bf_supDist_le_of_sub_mem (by rw [hd]; exact hz₁)
  have hlo : ¬ supDist u.1 (u.1 + z) ≤ adWlo j - 1 := fun h => hz₂ (by
    rw [mem_boxFinset]
    intro k
    have := (bf_natAbs_sub_le_supDist u.1 (u.1 + z) k).trans h
    have e : (u.1 + z) k - u.1 k = z k := by simp
    rw [e] at this
    exact this)
  have h1 := one_le_adWlo j
  have h2 : 1 ≤ adWhi j := h1.trans (adWlo_le_adWhi j)
  unfold adWindowSet
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by simp only; omega, by simp only; omega⟩

lemma adRlo_le_adWlo (j : ℕ) : adRlo j ≤ adWlo j :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma adWhi_le_adRhi (j : ℕ) : adWhi j ≤ adRhi j :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The window lies in the shell `[rlo_j, rhi_j)`. -/
lemma adWindow_in_shell {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) :
    ∀ v ∈ adWindowSet n u j, adRlo j ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < adRhi j := by
  intro v hv
  unfold adWindowSet at hv
  rw [Finset.mem_filter] at hv
  exact ⟨(adRlo_le_adWlo j).trans hv.2.1, hv.2.2.trans_le (adWhi_le_adRhi j)⟩

open Classical in
/-- **Named Prop (2-source one-sided window event, block-summed).** Eventually in `R`, for every
`L(R)`-separated quadruple in `B_{2R}`, eventually in `n`, for every `j ∈ T_adapt(R)`:
`Σ_{u good} Z_u[OS_j(n₁+n₁') ∨ OS_j(n₂+n₂')] ≤ θ R · Z[#(C₁ ∩ C₂)]`, where `OS_j(m)` says that
some `v ∈ W_j(u)` joined to `u` in `m` has a one-sided cluster in the shell-restricted `m`
(`ivOneSidedIn`, shell `[rlo_j, rhi_j)`). The currents `n₁+n₁'` carry sources `x₁u, ux₂`. -/
def InfVol4AdShellOneSided5 (Good : IvGoodPoint5) (θ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (adL R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ adT R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
            wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun q =>
              if ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
                ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) ≤
        θ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

open Classical in
/-- **Named Prop (off-cluster shell crossings, second moment on good points).** As
`InfVol4WideSecondMomentUpper5` on all window scales, for `D₁ + D₂` instead of `N^{sh}`: the
window vertices on a crossing cluster of the shell-restricted `n_l + n_l'` that is not the cluster
of `u` in `n_l + n_l'`. -/
def InfVol4AdOffClusterUpper5 (Good : IvGoodPoint5) (CD : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (adL R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ adT R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
            secondMomentBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (fun q => ivOffClusterCount n u (adBlockAll j) (adRlo j) (adRhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.1) +
                ivOffClusterCount n u (adBlockAll j) (adRlo j) (adRhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.2)) (CD * adBub j ^ 2) else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

open Classical in
/-- **Sanity:** `InfVol4AdShellOneSided5` holds with `θ ≡ 1`; its content is `θ → 0`. -/
theorem infVol4AdShellOneSided5_one (Good : IvGoodPoint5) :
    InfVol4AdShellOneSided5 Good fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  rw [one_mul]
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ ⟨x₂.1, h₂⟩) ∅ (pairSrc X₃ ⟨x₄.1, h₄⟩) ∅ X₁ X₃)
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ ⟨x₂.1, h₂⟩) ∅ (pairSrc X₃ ⟨x₄.1, h₄⟩) ∅
    X₁ X₃ u
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc X₁ ⟨x₂.1, h₂⟩) ∅ (pairSrc X₃ ⟨x₄.1, h₄⟩) ∅ X₁ X₃ u
  split_ifs
  · exact wInt_mono hw0 (summable_mul_of_abs_le hw hw0 (C := 1) fun q => by split_ifs <;> simp)
      (summable_mul_of_abs_le hw hw0 (C := 1) fun q => by simp) fun q => by
        split_ifs <;> norm_num
  · exact wInt_nonneg hw0 fun _ => zero_le_one

open Classical in
/-- **Sanity:** `InfVol4AdOffClusterUpper5` holds with `η ≡ 1`; its content is `η → 0`. -/
theorem infVol4AdOffClusterUpper5_one (Good : IvGoodPoint5) (CD : ℝ) :
    InfVol4AdOffClusterUpper5 Good CD fun _ => 1 := by
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  rw [one_mul]
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ ⟨x₂.1, h₂⟩) ∅ (pairSrc X₃ ⟨x₄.1, h₄⟩) ∅ X₁ X₃)
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ ⟨x₂.1, h₂⟩) ∅ (pairSrc X₃ ⟨x₄.1, h₄⟩) ∅
    X₁ X₃ u
  split_ifs
  · exact secondMomentBad_le hw0 _ _
  · exact wInt_nonneg hw0 fun _ => zero_le_one

open Classical in
/-- **`hlo` on all window scales without Core 1 (P35-C19a (c)).** There is `c > 0` such that for
every `C₃ ≥ 0` with Core 2 (`K3Perm6BoundHyp C₃`) there is `τ > 0` with: on the infinite-bubble
branch, the one-sided Prop with rate `θ` gives `InfVol4WideFirstMomentLower5` on `GoodHarnack4Box`
points with `β = B(W_j)` and `η = θ / τ`. Inputs: the 0-Prop first moment of `N_W` (#141 Harnack
form, `c₁ = 1/256`), Core 2's second moment (#154), the count comparison
`N^{sh} ≥ N_W - N_W 1_{OS}` and weighted Cauchy-Schwarz; points with `Z_u[OS] > τ Z_u[1]` are
charged to the Prop by Markov. -/
theorem firstMomentLower5_all_of_oneSided :
    ∃ c : ℝ, 0 < c ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ → ∃ τ : ℝ, 0 < τ ∧
      ∀ {θ : ℕ → ℝ}, (¬ Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4AdShellOneSided5 (fun R _ => GoodHarnack4Box R) θ →
      InfVol4WideFirstMomentLower5 adL adT (fun _ j => adBlockAll j) (fun _ j => adRlo j)
        (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R) (fun _ j => adBub j) c
        (fun R => θ R / τ) := by
  obtain ⟨C', hC', hsec⟩ := box4_adaptive_secondMoment_le_coreHyp
  refine ⟨1 / 512, by norm_num, fun {C₃} hC₃ hk3 => ?_⟩
  set b0 : ℝ := 36 * 3 ^ 4 * C₃ ^ 2 * C' + 1 with hb0
  have hb0p : 0 < b0 := by positivity
  set τ : ℝ := (1 / 256 : ℝ) ^ 2 / (4 * b0) with hτ
  have hτp : 0 < τ := by positivity
  refine ⟨τ, hτp, fun {θ} hS hOS => ?_⟩
  unfold InfVol4AdShellOneSided5 at hOS
  unfold InfVol4WideFirstMomentLower5
  filter_upwards [hOS, eventually_ge_atTop 1] with R hR hR1 x₁ x₂ x₃ x₄ hsep
  set M := R ^ 3 + 2 * R with hM
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep, hsec hC₃ hk3 hS M, ivRW_pairConnCount_ge_of_harnack M,
    eventually_ge_atTop M] with n hn hn2 hn1 hnM h₁ h₂ h₃ h₄ j hj
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  have hB1 : adBub j ≥ 1 := one_le_adBub hS j
  have hxM : ∀ x : {v // v ∈ boxFinset 4 (2 * R)}, x.1 ∈ boxFinset 4 M := fun x =>
    boxFinset_mono (by omega) x.2
  obtain ⟨hWL, hL4⟩ := adWhi_le_adL hj
  have hL2 : 2 ≤ adL R := by omega
  have hLR : adL R ≤ R := adL_le R
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
        firstMomentBad (ivRW n X₁ X₂ X₃ X₄ u)
          (ivWideShellCount n u (adBlockAll j) (adRlo j) (adRhi j)) (1 / 512 * adBub j)
        else 0) ≤
      1 / τ * (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
        wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
          if ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
              (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
            ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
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
      if ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j) (pairSum G q.1) ∨
        ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j) (pairSum G q.2) then 1 else 0
    have hOS0 : 0 ≤ wInt w OS := wInt_nonneg hw0 fun q => by
      simp only [OS]; split_ifs <;> norm_num
    split_ifs with hg
    swap
    · simp
    obtain ⟨hg4, huR⟩ := hg
    have huM : u.1 ∈ boxFinset 4 M := boxFinset_mono (by omega) huR
    set W := adWindowSet n u j
    have hWd : ∀ v ∈ W, supDist u.1 v.1 ≤ adL R := fun v hv => by
      unfold W adWindowSet at hv
      rw [Finset.mem_filter] at hv
      exact hv.2.2.le.trans hWL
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
    have hbub : adBub j ≤ ∑ v ∈ W, Gc (v.1 - u.1) ^ 2 := by
      refine adBub_le_window_sum n u j fun z hz => ?_
      have hd : supDist u.1 (u.1 + z) ≤ adWhi j - 1 :=
        bf_supDist_le_of_sub_mem (by rw [add_sub_cancel_left]; exact hz)
      exact boxFinset_mono (by omega) (tc2_mem_box_of_supDist huR (hd.trans (by omega)))
    set a : ℝ := 1 / 256 * adBub j with ha_def
    have ha : 0 < a := by positivity
    have h1 : a * wInt w (fun _ => 1) ≤ wInt w (fun q => pairConnCount G W u
        (pairSum G q.1) (pairSum G q.2)) := by
      refine le_trans ?_ h1raw
      have := mul_le_mul_of_nonneg_right hbub hZ0
      rw [ha_def]
      nlinarith
    set b : ℝ := b0 * adBub j ^ 2 with hb_def
    have hb : 0 < b := by positivity
    have h2 : wInt w (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) ≤
        b * wInt w (fun _ => 1) := by
      refine (hn2 R j hj X₁ X₂ X₃ X₄ u (hxM x₁) (hxM x₂) (hxM x₃) (hxM x₄) huM hg4).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      rw [hb_def, hb0]
      nlinarith [sq_nonneg (adBub j)]
    have hτab : τ ≤ a ^ 2 / (4 * b) := le_of_eq (by
      rw [hτ, ha_def, hb_def]
      have : adBub j ≠ 0 := by linarith
      field_simp)
    have hWB : W ⊆ (adBlockAll j).biUnion fun k => ivAnnulus n u.1 k := by
      rw [biUnion_adBlockAll_eq]
    by_cases hos : wInt w OS ≤ τ * wInt w (fun _ => 1)
    · have hsh := wInt_wideShell_ge_of_moments X₁ X₂ X₃ X₄ u W (adBlockAll j) (adRlo j) (adRhi j)
        hWB (adWindow_in_shell u j) ha hb h1 h2 hos hτab
      have hz : firstMomentBad w (ivWideShellCount n u (adBlockAll j) (adRlo j) (adRhi j))
          (1 / 512 * adBub j) = 0 := by
        have hc : 1 / 512 * adBub j * wInt w (fun _ => 1) ≤
            wInt w (ivWideShellCount n u (adBlockAll j) (adRlo j) (adRhi j)) :=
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
            if ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
              ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = 1 / τ * ∑ u : {v // v ∈ boxFinset 4 n},
        (if GoodHarnack4Box R x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
          wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun q =>
            if ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
              ivOneSidedIn n u (adWindowSet n u j) (adRlo j) (adRhi j)
                (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / τ * (θ R * ivCard n X₁ X₂ X₃ X₄) :=
        mul_le_mul_of_nonneg_left (hn h₁ h₂ h₃ h₄ j hj) (by positivity)
    _ = θ R / τ * ivCard n X₁ X₂ X₃ X₄ := by ring

open Classical in
/-- **`hup` on all window scales (P35-C19a (b)).** There is `C' > 0` such that for every
`C₃ ≥ 0` with Core 2: on the infinite-bubble branch, the off-cluster Prop with constant `C_D` and
rate `η` gives `InfVol4WideSecondMomentUpper5` on `GoodHarnack4Box` points with `β = B(W_j)`,
`C = 2 · 36 · 3⁴ · C₃² · C' + 2 C_D` and the same `η`. Inputs: Core 2's second moment (#154) and
`N^{sh} ≤ N_W + D₁ + D₂` (the all-scale annuli tile the window). -/
theorem secondMomentUpper5_all_of_offCluster :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {C₃ : ℝ}, 0 ≤ C₃ → K3Perm6BoundHyp C₃ → ∀ {CD : ℝ} {η : ℕ → ℝ},
      (¬ Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4AdOffClusterUpper5 (fun R _ => GoodHarnack4Box R) CD η →
      InfVol4WideSecondMomentUpper5 adL adT (fun _ j => adBlockAll j) (fun _ j => adRlo j)
        (fun _ j => adRhi j) (fun R _ => GoodHarnack4Box R) (fun _ j => adBub j)
        (2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * CD) η := by
  obtain ⟨C', hC', hsec⟩ := box4_adaptive_secondMoment_le_coreHyp
  refine ⟨C', hC', fun {C₃} hC₃ hk3 {CD} {η} hS hoff => ?_⟩
  unfold InfVol4AdOffClusterUpper5 at hoff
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
    ivOffClusterCount n u (adBlockAll j) (adRlo j) (adRhi j) (pairSum G q.1) +
      ivOffClusterCount n u (adBlockAll j) (adRlo j) (adRhi j) (pairSum G q.2)
  by_cases hD : wInt w (fun q => D q ^ 2) ≤ CD * adBub j ^ 2 * wInt w (fun _ => 1)
  · have h2 : wInt w (fun q => pairConnCount G ((adBlockAll j).biUnion fun k => ivAnnulus n u.1 k)
          u (pairSum G q.1) (pairSum G q.2) ^ 2) ≤
        36 * 3 ^ 4 * C₃ ^ 2 * C' * adBub j ^ 2 * wInt w (fun _ => 1) := by
      rw [biUnion_adBlockAll_eq]
      exact hn2 R j hj X₁ X₂ X₃ X₄ u (hxM x₁) (hxM x₂) (hxM x₃) (hxM x₄) huM hg4
    have hsh := wInt_wideShell_sq_le_of_moments X₁ X₂ X₃ X₄ u (adBlockAll j) (adRlo j) (adRhi j)
      h2 hD
    have hz : secondMomentBad w (ivWideShellCount n u (adBlockAll j) (adRlo j) (adRhi j))
        ((2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * CD) * adBub j ^ 2) = 0 := by
      have hc : wInt w (fun q => ivWideShellCount n u (adBlockAll j) (adRlo j) (adRhi j) q ^ 2) ≤
          (2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * CD) * adBub j ^ 2 * wInt w (fun _ => 1) :=
        le_trans hsh (le_of_eq (by ring))
      unfold secondMomentBad
      exact ite_eq_left_iff.mpr fun h => absurd hc h
    rw [hz]
    exact secondMomentBad_nonneg hw0 _ _
  · have hz : secondMomentBad w D (CD * adBub j ^ 2) = wInt w (fun _ => 1) := by
      unfold secondMomentBad
      exact ite_eq_right_iff.mpr fun h => absurd h hD
    change _ ≤ secondMomentBad w D (CD * adBub j ^ 2)
    rw [hz]
    exact secondMomentBad_le hw0 _ _

end BoxLevel

/-! ## Part E. The two-core headline -/

section TwoCoreHeadline

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **The two-core 4D headline (P35-C19a (d), PARTIAL).** On all window scales, with Core 1
(`ShellLowerCoreHyp`) **not used**: the 4D critical block cumulant ratio
`(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`, given

* **Core 2** `K3Perm6BoundHyp C₃` (any `C₃ ≥ 0`),
* **Core 3** `InfVol4BallMergePieces` on the buffer sub-annuli,
* the **2-source one-sided window Prop** `InfVol4AdShellOneSided5` with rate `θ → 0`, and
* the **off-cluster crossing Prop** `InfVol4AdOffClusterUpper5` with some constant `C_D > 0` and
  rate `η_D → 0`,

each used only on the infinite-bubble branch. The last two are crossing statements for the double
currents `n₁ + n₁'` (sources `x₁u, ux₂`) on the shell `[rlo_j, rhi_j)`; neither is an instance of
Core 3 as stated (#152/#153 treat the pair `xu, xu` on the buffer `[rhi_j, ρout_j]`). -/
theorem adc_4d_two_core_headline
    {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hk3 : K3Perm6BoundHyp C₃)
    {θ : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R) (hθt : Tendsto θ atTop (𝓝 0))
    {CD : ℝ} (hCD : 0 < CD) {ηD : ℕ → ℝ} (hηD : ∀ R, 0 ≤ ηD R) (hηDt : Tendsto ηD atTop (𝓝 0))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hos : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4AdShellOneSided5 (fun R _ => GoodHarnack4Box R) θ)
    (hoff : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4AdOffClusterUpper5 (fun R _ => GoodHarnack4Box R) CD ηD)
    (hpieces : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨c, hc, hlo⟩ := firstMomentLower5_all_of_oneSided
  obtain ⟨τ, hτ, hlo'⟩ := hlo hC₃ hk3
  obtain ⟨C', hC', hup⟩ := secondMomentUpper5_all_of_offCluster
  exact adc_4d_all_scales_headline_of_moments hc (by positivity) hc₁ hc₁₁
    (fun R => div_nonneg (hθ R) hτ.le) hηD (by simpa using hθt.div_const τ) hηDt δ ε₁ ε₂ hδ hε₁
    hε₂ hδεt (fun hS => hlo' hS (hos hS)) (fun hS => hup hC₃ hk3 hS (hoff hS)) hpieces

end TwoCoreHeadline

end Triviality
end Ising
end StatMech
