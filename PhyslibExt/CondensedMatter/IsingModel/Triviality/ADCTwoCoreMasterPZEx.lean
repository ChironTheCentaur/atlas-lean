/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZ
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleEdgeDeriv

/-!
# Per-exterior window moments and the tower-2 master on `D_e ≥ 0` (P35-C22-pz-fix)

The planner's audit of #164 (inherited by #167) found two statement defects in Core 3b.

* **Blocker 1.** `InfVol4BallPZMoments2` asks for one mean `m R i` for every block `j ∈ T R`
  and every exterior pair `a`. Paley–Zygmund pins `m` to within `√K` of `Z_a[N_W] / Z_a`
  (`m ≤ E_a[N] ≤ √(E_a[N²]) ≤ √K m`), so one `m` per `(R, i)` forces the window means of all
  blocks and all good exteriors into one factor-`√K` band. On tower 2 the planner estimates the
  ratio across `j` to grow like `2^{J/2}`. `InfVol4BallPZMoments2Ex` chooses `m > 0` per
  exterior instead; it keeps `MixGood` and the bad-set weight `δ_mix`, and is implied by the old
  Prop (`pzMoments2Ex_of_pzMoments`).
* **Blocker 2.** `pzMoments2_of_crossVertUniform` takes `m ≤ Σ_W g²` for **every** box `n` and
  centre `u`. On `B_0` every window that starts at `lo ≥ 1` is empty (`ivWindow_zero_eq_empty`),
  so that hypothesis is false for every `m > 0` (`not_window_mass_all`), in particular on every
  tower-2 window (`not_window_mass_t2`): `adc_4d_two_core_master_of_crossVertUniform` is vacuous.
  `pzMoments2Ex_of_crossVertGood` asks instead, eventually in `R` and in `n`, for every block,
  sub-annulus and centre, that `Σ_W g² > 0` and `Σ_{W²} h² ≤ K (Σ_W g²)²`, with `g, h` allowed to
  depend on `j`; the mean is then `Σ_W g²` itself.

There is no new mathematics. Blocker 3 (#164's `pzWinHi` windows) does not reach this file:
tower 2 uses its own `[mwWlo, mwWhi)` windows (P35-C22-pz-wire). Blocker 4 (the two copies of
`ballInterMixing_of_two`, #163 and #164) is not touched here.

## Main results

* `InfVol4BallPZMoments2Ex`, `ballInterMixing2_of_pzMomentsEx` (`c₁ = 1/K`, `ε₁ = 0`).
* `InfVol4BallCrossVertUniformJ`, `pzMoments2Ex_of_crossVertGood` (`MixGood` = all,
  `δ_mix = 0`).
* `adc_4d_two_core_master_of_derivZero_pzEx`: the tower-2 master on `K2SlackDerivZeroNonneg`,
  `InfVol4BallPZMoments2Ex` and `InfVol4InterClusterTwoCrossings2` only.
* `adc_4d_two_core_master_of_derivZero_crossVertGood`: the same with the moments from
  `InfVol4BallCrossVertUniformJ` and the eventual window condition.
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Triviality

open Filter Topology Finset
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-- The critical free-boundary two-point function in `d = 4` (as in the master's file). -/
local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. Blocker 2: windows are empty on `B_0` -/

open Classical in
/-- On `B_0` every window that starts at `lo ≥ 1` is empty. -/
lemma ivWindow_zero_eq_empty (u : {v // v ∈ boxFinset 4 0}) {lo hi : ℕ} (hlo : 1 ≤ lo) :
    ivWindow 0 u lo hi = ∅ := by
  rw [ivWindow, Finset.filter_eq_empty_iff]
  rintro v - ⟨h, -⟩
  have hv : v.1 = u.1 := by
    funext i
    have h1 := (mem_box.1 (mem_boxFinset.1 v.2)) i
    have h2 := (mem_box.1 (mem_boxFinset.1 u.2)) i
    rw [Int.natAbs_eq_zero.1 (Nat.le_zero.1 h1), Int.natAbs_eq_zero.1 (Nat.le_zero.1 h2)]
  rw [hv, supDist_self_zero] at h
  omega

open Classical in
/-- **Blocker 2 (#164).** A positive mean cannot be bounded by window sums on every box: the
hypothesis `∀ n u, m ≤ Σ_{ivWindow n u lo hi} g²` is false for every `m > 0` once `lo ≥ 1`. -/
theorem not_window_mass_all {lo hi : ℕ} (hlo : 1 ≤ lo) {m : ℝ} (hm : 0 < m)
    (g : (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ) :
    ¬ ∀ n u, m ≤ ∑ v ∈ ivWindow n u lo hi, g n u v ^ 2 := by
  intro h
  have h0 := h 0 ⟨fun _ => 0, mem_boxFinset.2 (mem_box.2 fun _ => by simp)⟩
  rw [ivWindow_zero_eq_empty _ hlo, Finset.sum_empty] at h0
  linarith

open Classical in
/-- **Blocker 2 on tower 2.** Every tower-2 window starts at `4^{2e} ≥ 1`, so the window-mass
hypotheses of `adc_4d_two_core_master_of_crossVertUniform` cannot hold for any `m > 0`. -/
theorem not_window_mass_t2 (e₀ i : ℕ) {m : ℝ} (hm : 0 < m)
    (g : (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ) :
    ¬ ∀ n u, m ≤ ∑ v ∈ ivWindow n u (t2SubWlo e₀ i) (t2SubWhi e₀ i), g n u v ^ 2 :=
  not_window_mass_all (Nat.one_le_pow _ _ (by norm_num)) hm g

/-! ## B. Blocker 1: the mean chosen per exterior -/

open Classical in
/-- **Named Prop (P35-C22-pz-fix): two moments of the window count, mean per exterior.** As
`InfVol4BallPZMoments2`, but each good exterior pair `a` of `B(u, r_{i+1})` chooses its own
mean `m > 0` with `m Z_a ≤ Z_a[N_W]` and `Z_a[N_W²] ≤ K m² Z_a`, `W = [wlo, whi)`; the other
exterior pairs carry `≤ δ_mix · Z^{x₁u}[1] Z^{x₂u}[1]`. -/
def InfVol4BallPZMoments2Ex (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r wlo whi : ℕ → ℕ → ℕ → ℕ) (K : ℝ) (δm : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      ∃ MixGood : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, MixGood a → ∃ m : ℝ, 0 < m ∧
          m * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun b =>
                (ivInterCount n u (r R j i) (r R j (i + 1)) (wlo R j i) (whi R j i)
                  b.1.1 b.2.1 : ℝ)) ∧
          wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun b =>
              (ivInterCount n u (r R j i) (r R j (i + 1)) (wlo R j i) (whi R j i)
                b.1.1 b.2.1 : ℝ) ^ 2) ≤
            K * m ^ 2 * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if MixGood a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
          δm R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

/-- **The per-exterior Prop is weaker (0 Props):** a positive shared mean is in particular a
mean per exterior. -/
theorem pzMoments2Ex_of_pzMoments {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r wlo whi : ℕ → ℕ → ℕ → ℕ} {m : ℕ → ℕ → ℝ} {K : ℝ} {δm : ℕ → ℕ → ℝ}
    (hm : ∀ R i, 0 < m R i) (h : InfVol4BallPZMoments2 T ρout M r wlo whi m K δm) :
    InfVol4BallPZMoments2Ex T ρout M r wlo whi K δm := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x₁ x₂ h₁ h₂ i hi
  obtain ⟨MixGood, hG, hB⟩ := hn j hj u x₁ x₂ h₁ h₂ i hi
  exact ⟨MixGood, fun a ha => ⟨m R i, hm R i, hG a ha⟩, hB⟩

/-- **Core 3b from per-exterior moments (0 Props beyond the moment Prop):**
`InfVol4BallPZMoments2Ex` gives `InfVol4BallInterMixing2` with `c₁ = 1/K` and `ε₁ = 0`. -/
theorem ballInterMixing2_of_pzMomentsEx {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r wlo whi : ℕ → ℕ → ℕ → ℕ} {K : ℝ} {δm : ℕ → ℕ → ℝ} (hK : 0 < K)
    (h : InfVol4BallPZMoments2Ex T ρout M r wlo whi K δm) :
    InfVol4BallInterMixing2 T ρout M r (1 / K) (fun _ _ => 0) δm := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x₁ x₂ h₁ h₂ i hi
  obtain ⟨MixGood, hG, hB⟩ := hn j hj u x₁ x₂ h₁ h₂ i hi
  refine ⟨MixGood, fun a ha => ?_, hB⟩
  obtain ⟨m, hm, h1, h2⟩ := hG a ha
  rw [zero_mul, add_zero]
  exact ivBallInter2_lower_of_moments n x₁ x₂ u _ _ _ _ a hm hK h1 h2

/-! ## C. The moments from block-indexed single-current bounds -/

open Classical in
/-- **Named Prop (P35-C22-pz-fix): `InfVol4BallCrossVertUniform` with block-indexed bounds.**
The one- and two-point crossing bounds `g, h` of one interior current may depend on the block
`j` as well as on `(R, i, n, u)`. -/
def InfVol4BallCrossVertUniformJ (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r wlo whi : ℕ → ℕ → ℕ → ℕ)
    (g : ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ)
    (h : ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      ∀ a₁ : CurOn (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e),
        (∀ v ∈ ivWindow n u (wlo R j i) (whi R j i),
          g R j i n u v * wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun _ => 1) ≤
            wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun c =>
              if BufCrossVert (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) c.1 v then 1 else 0)) ∧
        (∀ p ∈ ivWindow n u (wlo R j i) (whi R j i) ×ˢ ivWindow n u (wlo R j i) (whi R j i),
          wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun c =>
              if BufCrossVert (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                  (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) c.1 p.1 ∧
                BufCrossVert (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                  (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) c.1 p.2 then 1 else 0) ≤
            h R j i n u p.1 p.2 * wInt (ivInSingleW n x u (r R j (i + 1)) a₁) (fun _ => 1))

open Classical in
/-- The window condition of `pzMoments2Ex_of_crossVertGood`, eventually in `R` and in `n`: for
every block, sub-annulus and centre, `Σ_W g² > 0` and `Σ_{W²} h² ≤ K (Σ_W g²)²`. -/
def IvWindowGood (T : ℕ → Finset ℕ) (M : ℕ → ℕ) (wlo whi : ℕ → ℕ → ℕ → ℕ) (K : ℝ)
    (g : ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ)
    (h : ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ i < M R, ∀ u : {v // v ∈ boxFinset 4 n},
    0 < ∑ v ∈ ivWindow n u (wlo R j i) (whi R j i), g R j i n u v ^ 2 ∧
    ∑ p ∈ ivWindow n u (wlo R j i) (whi R j i) ×ˢ ivWindow n u (wlo R j i) (whi R j i),
        h R j i n u p.1 p.2 ^ 2 ≤
      K * (∑ v ∈ ivWindow n u (wlo R j i) (whi R j i), g R j i n u v ^ 2) ^ 2

open Classical in
/-- **The per-exterior moments from block-indexed single-current bounds (0 Props,
`MixGood` = all, `δ_mix = 0`).** The window condition is asked only eventually in `R` and `n`:
`Σ_W g² > 0` and `Σ_{W²} h² ≤ K (Σ_W g²)²`. The mean of every exterior is `Σ_W g²`. -/
theorem pzMoments2Ex_of_crossVertGood {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r wlo whi : ℕ → ℕ → ℕ → ℕ}
    {g : ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ}
    {h : ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ} {K : ℝ}
    (hg : ∀ R j i n u v, 0 ≤ g R j i n u v)
    (hW : IvWindowGood T M wlo whi K g h)
    (hU : InfVol4BallCrossVertUniformJ T ρout M r wlo whi g h) :
    InfVol4BallPZMoments2Ex T ρout M r wlo whi K (fun _ _ => 0) := by
  filter_upwards [hU, hW] with R hR hWR
  filter_upwards [hR, hWR] with n hn hWn j hj u x₁ x₂ h₁ h₂ i hi
  have hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
      0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e := fun e _ =>
    unitEdgeCoupling_nonneg _ e
  obtain ⟨hpos, hK⟩ := hWn j hj i hi u
  refine ⟨fun _ => True, fun a _ => ⟨_, hpos, ?_⟩, ?_⟩
  · obtain ⟨hl₁, hu₁⟩ := hn j hj u x₁ h₁ i hi a.1
    obtain ⟨hl₂, hu₂⟩ := hn j hj u x₂ h₂ i hi a.2
    exact inPairW2_moments_of_single (graphS 4 (boxFinset 4 n)) betaC_four_pos.le hJ _ _ _ a _ _
      _ (hg R j i n u) hl₁ hl₂ hu₁ hu₂ le_rfl hK
  · simp only [↓reduceIte, mul_zero, zero_mul, tsum_zero, le_refl]

/-! ## D. The tower-2 master on `D_e ≥ 0` and the per-exterior moments -/

/-- **The tower-2 master on `K2SlackDerivZeroNonneg` and per-exterior moments
(P35-C22-pz-fix).** `adc_4d_two_core_master_of_edgeDel` with Core 2 from #166's derivative Prop
and each `InfVol4BallInterMixing2` from `InfVol4BallPZMoments2Ex` on the same family and the
tower-2 windows `[mwWlo e_i, mwWhi e_i)` (`c₁ = 1/K`, `ε₁ = 0`). It rests on
`K2SlackDerivZeroNonneg`, `InfVol4BallPZMoments2Ex` and `InfVol4InterClusterTwoCrossings2` only.
The rate is `Σ_{i<M} (δm + M² θ_D') → 0`. -/
theorem adc_4d_two_core_master_of_derivZero_pzEx (hD : K2SlackDerivZeroNonneg)
    {K : ℝ} (hK : 1 ≤ K)
    (δm θD' : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R),
      (δm R i + (t2M R : ℝ) ^ 2 * θD' R i)) atTop (𝓝 0))
    (hpzI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2Ex t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i)
        (fun _ j i => t2SubWlo (t2A j + 1) i) (fun _ j i => t2SubWhi (t2A j + 1) i) K δm)
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hpzO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2Ex t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i)
        (fun _ j i => t2SubWlo (adBNext (t2Win j) + 1) i)
        (fun _ j i => t2SubWhi (adBNext (t2Win j) + 1) i) K δm)
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hpzM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallPZMoments2Ex t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i)
        (fun _ j i => t2SubWlo (t2H (t2A j) j) i) (fun _ j i => t2SubWhi (t2H (t2A j) j) i)
        K δm)
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  exact adc_4d_two_core_master_of_edgeDel (k2SlackEdgeDelMono_of_derivZero hD)
    (one_div_pos.2 hK0) ((div_le_one hK0).2 hK)
    δm (fun _ _ => 0) θD' hδm (fun _ _ => le_rfl) hθD' (by simpa only [add_zero] using hrate)
    (fun hS => ballInterMixing2_of_pzMomentsEx hK0 (hpzI hS)) hclI
    (fun hS => ballInterMixing2_of_pzMomentsEx hK0 (hpzO hS)) hclO
    (fun hS => ballInterMixing2_of_pzMomentsEx hK0 (hpzM hS)) hclM

open Classical in
/-- **The tower-2 master on `D_e ≥ 0` and block-indexed single-current bounds.**
`adc_4d_two_core_master_of_derivZero_pzEx` with each moment Prop from
`InfVol4BallCrossVertUniformJ` and the window condition `IvWindowGood` (`δ_mix = 0`). Replaces
`adc_4d_two_core_master_of_crossVertUniform`, whose window hypotheses cannot hold
(`not_window_mass_t2`). The rate is `Σ_{i<M} M² θ_D' → 0`. -/
theorem adc_4d_two_core_master_of_derivZero_crossVertGood (hD : K2SlackDerivZeroNonneg)
    {K : ℝ} (hK : 1 ≤ K) (θD' : ℕ → ℕ → ℝ) (hθD' : ∀ R i, 0 ≤ θD' R i)
    (hrate : Tendsto (fun R => ∑ i ∈ range (t2M R), (t2M R : ℝ) ^ 2 * θD' R i) atTop (𝓝 0))
    {g : ℕ → ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ}
    {h : ℕ → ℕ → ℕ → ℕ → (n : ℕ) → {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} →
      {v // v ∈ boxFinset 4 n} → ℝ}
    (hg : ∀ k R j i n u v, 0 ≤ g k R j i n u v)
    (hWI : IvWindowGood t2T t2M (fun _ j i => t2SubWlo (t2A j + 1) i)
      (fun _ j i => t2SubWhi (t2A j + 1) i) K (g 0) (h 0))
    (hWO : IvWindowGood t2T t2M (fun _ j i => t2SubWlo (adBNext (t2Win j) + 1) i)
      (fun _ j i => t2SubWhi (adBNext (t2Win j) + 1) i) K (g 1) (h 1))
    (hWM : IvWindowGood t2T t2M (fun _ j i => t2SubWlo (t2H (t2A j) j) i)
      (fun _ j i => t2SubWhi (t2H (t2A j) j) i) K (g 2) (h 2))
    (hUI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallCrossVertUniformJ t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RI j i)
        (fun _ j i => t2SubWlo (t2A j + 1) i) (fun _ j i => t2SubWhi (t2A j + 1) i) (g 0) (h 0))
    (hclI : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RI j i) θD')
    (hUO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallCrossVertUniformJ t2T (fun R _ => 2 * adL R) t2M (fun _ j i => t2RO j i)
        (fun _ j i => t2SubWlo (adBNext (t2Win j) + 1) i)
        (fun _ j i => t2SubWhi (adBNext (t2Win j) + 1) i) (g 1) (h 1))
    (hclO : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun R _ => 2 * adL R) t2M
        (fun _ j i => t2RO j i) θD')
    (hUM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallCrossVertUniformJ t2T (fun _ j => t2Out j) t2M (fun _ j i => t2RM j i)
        (fun _ j i => t2SubWlo (t2H (t2A j) j) i) (fun _ j i => t2SubWhi (t2H (t2A j) j) i)
        (g 2) (h 2))
    (hclM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4InterClusterTwoCrossings2 t2T (fun _ j => t2Out j) t2M
        (fun _ j i => t2RM j i) θD') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_two_core_master_of_derivZero_pzEx hD hK (fun _ _ => 0) θD' (fun _ _ => le_rfl)
    hθD' (by simpa only [zero_add] using hrate)
    (fun hS => pzMoments2Ex_of_crossVertGood (hg 0) hWI (hUI hS)) hclI
    (fun hS => pzMoments2Ex_of_crossVertGood (hg 1) hWO (hUO hS)) hclO
    (fun hS => pzMoments2Ex_of_crossVertGood (hg 2) hWM (hUM hS)) hclM

end Triviality
end Ising
end StatMech
