/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterEdgeDel
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallInterMixingPZ

/-!
# The tower-2 master on the window moments (P35-C22-pz-wire)

`adc_4d_two_core_master_of_edgeDel` (P35-C22-wire) takes Core 3b as `InfVol4BallInterMixing2`
on the three tower-2 families. P35-C21c reduced that Prop to the two window moments
`InfVol4BallPZMoments2` (`ballInterMixing2_of_pzMoments`, `c₁ = 1/K`, `ε₁ = 0`), on any windows.
This file plugs the reduction into the master. There is no new mathematics.

## Windows

The moment Prop names a window `[wlo, whi)` in each sub-annulus, and by `ivPZ_mass_forced` the
window must carry intersection mass `≥ 1/K`. Tower 2 already carries such windows: the
sub-annulus `[4^e, 4^{t2Step e})` contains the doubling window `[4^{2e}, 4^{b(e)})`
(`mwWlo e`, `mwWhi e`), with bubble `≥ 1` on the infinite-bubble branch (`one_le_mwBub`) and
`whi⁴ = t_{i+1}` exactly (`t2Sub_window`).

#164's own windows `[t², pzWinHi t)` with radii `pzSubNext` are a different sequence: tower 2 steps
on base-4 exponents by bubble doubling, #164 steps on radii by bubble increment one. They do not
coincide, and the master does not need them to: the moment Prop is parametric in the windows.
The comparison is one-sided (`pzWinHi_le_mwWhi`): #164's window after `t = 4^e` ends no later
than tower 2's, so `[t², pzWinHi t) ⊆ [t², mwWhi e)` and `pzWinHi(t)⁴ ≤ 4^{t2Step e}`.

## Main results

* `t2Sub_window`, `one_le_t2SubBub`: the tower-2 sub-windows sit at `[t_i², t_{i+1}^{1/4})`
  and have bubble `≥ 1`.
* `pzWinHi_le_mwWhi`, `pzWinHi_pow_four_le`: #164's window is inside tower 2's.
* `adc_4d_two_core_master_of_pzMoments`: the master on `K2SlackEdgeDelMono`,
  `InfVol4BallPZMoments2` and `InfVol4InterClusterTwoCrossings2` on the three tower-2 families
  with the tower-2 windows.
* `adc_4d_two_core_master_of_crossVertUniform`: the same with the moments taken from #164's
  single-current Prop `InfVol4BallCrossVertUniform` (`δ_mix = 0`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-- The critical free-boundary two-point function in `d = 4` (as in the master's file). -/
local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. Tower-2 sub-windows -/

/-- Lower end `4^{2 e_i}` of the window of the `i`-th sub-annulus of the chain from `e₀`. -/
noncomputable abbrev t2SubWlo (e₀ i : ℕ) : ℕ := mwWlo (t2Ch e₀ i)

/-- Upper end `4^{b(e_i)}` of the window of the `i`-th sub-annulus of the chain from `e₀`. -/
noncomputable abbrev t2SubWhi (e₀ i : ℕ) : ℕ := mwWhi (t2Ch e₀ i)

/-- **The window sits at `[t_i², t_{i+1}^{1/4})`:** with `t_i = 4^{e_i}`, the window starts at
`t_i²`, is non-empty, and its end to the fourth power is `t_{i+1}`. -/
theorem t2Sub_window (e₀ i : ℕ) :
    (4 ^ t2Ch e₀ i) ^ 2 = t2SubWlo e₀ i ∧ t2SubWlo e₀ i < t2SubWhi e₀ i ∧
      t2SubWhi e₀ i ^ 4 = 4 ^ t2Ch e₀ (i + 1) := by
  refine ⟨?_, mwWlo_lt_mwWhi _, ?_⟩
  · change (4 ^ t2Ch e₀ i) ^ 2 = 4 ^ (2 * t2Ch e₀ i)
    rw [← pow_mul, mul_comm]
  · change (4 ^ adBNext (t2Ch e₀ i)) ^ 4 = 4 ^ t2Step (t2Ch e₀ i)
    unfold t2Step
    rw [← pow_mul, mul_comm]

/-- **Every tower-2 sub-window has bubble `≥ 1`** on the infinite-bubble branch. -/
theorem one_le_t2SubBub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (e₀ i : ℕ) :
    1 ≤ mwBub (t2Ch e₀ i) := by
  exact one_le_mwBub hS _

/-- **#164's window ends no later than tower 2's.** After `t = 4^e`, `pzWinHi t` (bubble
increment `≥ 1`) is at most `mwWhi e` (bubble doubling). -/
theorem pzWinHi_le_mwWhi (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (e : ℕ) :
    pzWinHi (4 ^ e) ≤ mwWhi e := by
  have ht : (4 ^ e) ^ 2 = 4 ^ (2 * e) := by rw [← pow_mul, mul_comm]
  have hw : (4 ^ e) ^ 2 < mwWhi e ∧
      ivBubble4 ((4 ^ e) ^ 2 - 1) + 1 ≤ ivBubble4 (mwWhi e - 1) := by
    refine ⟨?_, ?_⟩
    · rw [ht]
      exact Nat.pow_lt_pow_right (by norm_num) (by have := adBNext_ge e; omega)
    · have h1 := adBNext_spec hS e
      have h2 : ivBubble4 ((4 ^ e) ^ 2 - 1) ≤ ivBubble4 (4 ^ (2 * e)) :=
        ivBubble4_mono (by omega)
      have h3 := ivBubble4_nonneg (4 ^ (2 * e))
      unfold mwWhi
      linarith
  unfold pzWinHi
  split_ifs with h
  · exact Nat.find_min' h hw
  · exact absurd ⟨_, hw⟩ h

/-- **#164's next radius stays inside tower 2's step:** `pzWinHi(4^e)⁴ ≤ 4^{t2Step e}`. -/
theorem pzWinHi_pow_four_le (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (e : ℕ) :
    pzWinHi (4 ^ e) ^ 4 ≤ 4 ^ t2Step e := by
  have h := Nat.pow_le_pow_left (pzWinHi_le_mwWhi hS e) 4
  have h4 := (t2Sub_window e 0).2.2
  exact h.trans_eq h4

/-! ## B. The master on the window moments -/

open Filter Topology Finset in
/-- **The tower-2 master on the window moments (P35-C22-pz-wire).**
`adc_4d_two_core_master_of_edgeDel` with each `InfVol4BallInterMixing2` replaced by
`InfVol4BallPZMoments2` on the same family, with the tower-2 windows `[mwWlo e_i, mwWhi e_i)`
(`c₁ = 1/K`, `ε₁ = 0`). Chain starts: inner `t2A j + 1`, outer `b(w_j) + 1`, mixing `t2H`.
Core 2 is `K2SlackEdgeDelMono`; Core 3a stays `InfVol4InterClusterTwoCrossings2`. The rate is
`Σ_{i<M} (δm + M² θ_D') → 0`. -/
theorem adc_4d_two_core_master_of_pzMoments (hM : K2SlackEdgeDelMono)
    {K : ℝ} (hK : 1 ≤ K) (m : ℕ → ℕ → ℝ) (hm : ∀ R i, 0 < m R i)
    (δm θD' : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R),
      (δm R i + (t2M R : ℝ) ^ 2 * θD' R i)) atTop (𝓝 0))
    (hpzI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i)
        (fun _ j i => t2SubWlo (t2A j + 1) i) (fun _ j i => t2SubWhi (t2A j + 1) i) m K δm)
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hpzO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2 t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i)
        (fun _ j i => t2SubWlo (adBNext (t2Win j) + 1) i)
        (fun _ j i => t2SubWhi (adBNext (t2Win j) + 1) i) m K δm)
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hpzM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2 t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i)
        (fun _ j i => t2SubWlo (t2H (t2A j) j) i) (fun _ j i => t2SubWhi (t2H (t2A j) j) i)
        m K δm)
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  exact adc_4d_two_core_master_of_edgeDel hM (one_div_pos.2 hK0) ((div_le_one hK0).2 hK)
    δm (fun _ _ => 0) θD' hδm (fun _ _ => le_rfl) hθD' (by simpa only [add_zero] using hrate)
    (fun hS => ballInterMixing2_of_pzMoments hm hK0 (hpzI hS)) hclI
    (fun hS => ballInterMixing2_of_pzMoments hm hK0 (hpzO hS)) hclO
    (fun hS => ballInterMixing2_of_pzMoments hm hK0 (hpzM hS)) hclM

open Filter Topology Finset in
/-- **The tower-2 master on uniform single-current crossing bounds.**
`adc_4d_two_core_master_of_pzMoments` with the moments from #164's `InfVol4BallCrossVertUniform`
(`MixGood` = all, `δ_mix = 0`): on each family, `m ≤ Σ_W g²` and `Σ_{W²} h² ≤ K m²` over the
tower-2 windows. The rate is `Σ_{i<M} M² θ_D' → 0`. -/
theorem adc_4d_two_core_master_of_crossVertUniform (hM : K2SlackEdgeDelMono)
    {K : ℝ} (hK : 1 ≤ K) (m : ℕ → ℕ → ℝ) (hm : ∀ R i, 0 < m R i)
    (θD' : ℕ → ℕ → ℝ) (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R), (t2M R : ℝ) ^ 2 * θD' R i) atTop (𝓝 0))
    {g : ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ}
    {h : ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ}
    (hg : ∀ R i n u v, 0 ≤ g R i n u v)
    (hmgI : ∀ R j i n u, m R i ≤ ∑ v ∈ ivWindow n u (t2SubWlo (t2A j + 1) i)
      (t2SubWhi (t2A j + 1) i), g R i n u v ^ 2)
    (hhKI : ∀ R j i n u, ∑ p ∈ ivWindow n u (t2SubWlo (t2A j + 1) i) (t2SubWhi (t2A j + 1) i) ×ˢ
      ivWindow n u (t2SubWlo (t2A j + 1) i) (t2SubWhi (t2A j + 1) i),
        h R i n u p.1 p.2 ^ 2 ≤ K * m R i ^ 2)
    (hUI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallCrossVertUniform t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i)
        (fun _ j i => t2SubWlo (t2A j + 1) i) (fun _ j i => t2SubWhi (t2A j + 1) i) g h)
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hmgO : ∀ R j i n u, m R i ≤ ∑ v ∈ ivWindow n u (t2SubWlo (adBNext (t2Win j) + 1) i)
      (t2SubWhi (adBNext (t2Win j) + 1) i), g R i n u v ^ 2)
    (hhKO : ∀ R j i n u, ∑ p ∈ ivWindow n u (t2SubWlo (adBNext (t2Win j) + 1) i)
        (t2SubWhi (adBNext (t2Win j) + 1) i) ×ˢ ivWindow n u
        (t2SubWlo (adBNext (t2Win j) + 1) i) (t2SubWhi (adBNext (t2Win j) + 1) i),
        h R i n u p.1 p.2 ^ 2 ≤ K * m R i ^ 2)
    (hUO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallCrossVertUniform t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i)
        (fun _ j i => t2SubWlo (adBNext (t2Win j) + 1) i)
        (fun _ j i => t2SubWhi (adBNext (t2Win j) + 1) i) g h)
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hmgM : ∀ R j i n u, m R i ≤ ∑ v ∈ ivWindow n u (t2SubWlo (t2H (t2A j) j) i)
      (t2SubWhi (t2H (t2A j) j) i), g R i n u v ^ 2)
    (hhKM : ∀ R j i n u, ∑ p ∈ ivWindow n u (t2SubWlo (t2H (t2A j) j) i)
        (t2SubWhi (t2H (t2A j) j) i) ×ˢ ivWindow n u (t2SubWlo (t2H (t2A j) j) i)
        (t2SubWhi (t2H (t2A j) j) i), h R i n u p.1 p.2 ^ 2 ≤ K * m R i ^ 2)
    (hUM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallCrossVertUniform t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i)
        (fun _ j i => t2SubWlo (t2H (t2A j) j) i) (fun _ j i => t2SubWhi (t2H (t2A j) j) i) g h)
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_two_core_master_of_pzMoments hM hK m hm (fun _ _ => 0) θD' (fun _ _ => le_rfl)
    hθD' (by simpa only [zero_add] using hrate)
    (fun hS => pzMoments2_of_crossVertUniform hg hmgI hhKI (hUI hS)) hclI
    (fun hS => pzMoments2_of_crossVertUniform hg hmgO hhKO (hUO hS)) hclO
    (fun hS => pzMoments2_of_crossVertUniform hg hmgM hhKM (hUM hS)) hclM

end Triviality
end Ising
end StatMech
