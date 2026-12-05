/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZEx

/-!
# The one-core 4D master: glue for single-current mixing on good points (P35-C23-cleanadd-glue)

Plumbing only; no new mathematics. Here `G = freePhysTwoPoint 4 β_c(4)`. Reference:
Aizenman-Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄
models* (Ann. Math. 2021), §5-§6.

#163's master needs six Core 3 inputs on tower 2 (mixing and inter-cluster crossings on the inner,
outer and mixing sub-annulus families). This file replaces all six by two named Props: the
one-sided window Prop on tower 2, and single-current box mixing for sources that are good-Harnack
for the re-rooting point. Sources that are not good are paid for by the bad tree weight, which
the 0-Prop `blockBadWeight5_goodHarnack4Box` already bounds.

## Main results

* `InfVol4SingleCurrentBoxMixingGood`: #125's `InfVol4SingleCurrentBoxMixing` with the distance
  condition `ρout ≤ |x - u|_∞` replaced by a predicate `Good₁ R x u` (for `x ∈ B_{2R}`).
  `singleCurrentBoxMixingGood_one` is the `ε ≡ 1` sanity bound, and
  `singleCurrentBoxMixingGood_t2_of_far` shows that #125's Prop on tower 2 implies the new one
  for `t2Good1`, so the new Prop is no stronger there.
* `InfVol4ReRootedSumBoxMixingCleanAdd`, `InfVol4EvOuterMixingCleanAdd`: #137's clean shapes with
  an additive per-quadruple error `E R n x₁ x₂ x₃ x₄` on the right.
* `sumBoxMixingCleanAdd_of_singleCurrentGood`: on a good point the four-current defect is at most
  `4 ε Z_u[1]` (as #137's `sumBoxMixingClean_of_singleCurrent`), on a bad point at most `Z_u[1]`;
  so `δ = 4 ε` and `E = Z(∅)⁴ · ivBadTree5`.
* `evOuterMixingCleanAdd_of_sumBoxMixingCleanAdd`: as #137's
  `evOuterMixingClean_of_sumBoxMixingClean`, with `η = 2 δ` and error `2 E`.
* `infVol4ReRootedClusteringAddOn_of_blockEv_cleanAdd`,
  `exists_reRootedClusteringAddOn_of_blockEv_cleanAdd`: #157's additive chain with the outer
  mixing error carried along; the errors add, `E ≥ E₁ + E₂`.
* `adc_4d_master_of_derivZero_oneSided_singleMix`: `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from
  `K2SlackDerivZeroNonneg`, `InfVol4T2ShellOneSided5 θ` (`θ → 0`) and
  `InfVol4SingleCurrentBoxMixingGood t2T t2Rhi t2Out t2Good1 ε` (`ε → 0`). The two mixing Props
  are only needed on the infinite-bubble branch. With `E₁ = c₀ Z(∅)⁴ · bad` (hit deficit) and
  `E₂ = 2 Z(∅)⁴ · bad` (outer mixing), #157's `summedTree_of_clusteringAddOn` is used unchanged
  with `c₀' = c₀ + 2`.

## Planner claims checked

* The packet's `InfVol4AdShellOneSided5` is #157's Prop on tower 1 (`adT`, `adRlo`, `adRhi`;
  `infVol4AdShellOneSided5_iff`). Tower 2 needs the same shape on its own radii, which is
  `InfVol4T2ShellOneSided5` (the `InfVol4ShellOneSidedOn` instance #163 feeds to
  `firstMomentLower5_on_of_oneSided`). The headline takes that instance.
* The packet's source condition `x ∈ B_{2 L(R)}` would leave the sources in
  `B_{2R} \ B_{2 L(R)}` (`L(R) = ⌊√⌊√R⌋⌋ ≤ R`) without a bound, so the glue could not use it.
  The Prop uses `x ∈ B_{2R}`, as #137's near Prop does, and has no `L` argument.
* The far and near single-current Props, #145's crossings, #139's near buffer and the
  good-exterior merge bound are not used.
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

/-! ## A. The interface shapes -/

section Shapes

open Classical in
/-- **Named Prop: single-current box mixing at good sources.** As #125's
`InfVol4SingleCurrentBoxMixing`, for every source `x ∈ B_{2R}` with `Good₁ R x u` in place of
`ρout R j ≤ |x - u|_∞`. `ε ≡ 1` is proved; the content is `ε → 0`. -/
def InfVol4SingleCurrentBoxMixingGood (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ)
    (Good₁ : ℕ → Site 4 → Site 4 → Prop) (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    x.1 ∈ boxFinset 4 (2 * R) → Good₁ R x.1 u.1 →
      ∀ A B : Set (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ),
      |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (ρin R j)))
          (restrictCur _ (ivOuterEdge n u (ρout R j))) A B| ≤
        ε R * wInt (ivSingleW n x u) (fun _ => 1)

/-- **Sanity:** good-source single-current box mixing holds with `ε ≡ 1`. -/
theorem singleCurrentBoxMixingGood_one (T : ℕ → Finset ℕ) (ρin ρout : ℕ → ℕ → ℕ)
    (Good₁ : ℕ → Site 4 → Site 4 → Prop) :
    InfVol4SingleCurrentBoxMixingGood T ρin ρout Good₁ fun _ => 1 := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ _ A B => ?_
  rw [one_mul]
  exact abs_innerOuterDefect_le (summable_singleW _ _ _ _) (singleW_nonneg _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _) _ _ _ _

/-- **The good-source predicate of the headline:** `x` is good-Harnack for `u` at scale `L(R)`,
and `u ∈ B_{R³}` (one source of `GoodHarnack4Box`). -/
def t2Good1 (R : ℕ) (x u : Site 4) : Prop :=
  GoodHarnackPt (adL R) x u ∧ u ∈ boxFinset 4 (R ^ 3)

/-- `GoodHarnack4Box` makes each of the four sources `t2Good1`. -/
lemma t2Good1_of_goodHarnack4Box {R : ℕ} {x₁ x₂ x₃ x₄ u : Site 4}
    (h : GoodHarnack4Box R x₁ x₂ x₃ x₄ u) :
    t2Good1 R x₁ u ∧ t2Good1 R x₂ u ∧ t2Good1 R x₃ u ∧ t2Good1 R x₄ u := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, hu⟩ := h
  exact ⟨⟨h₁, hu⟩, ⟨h₂, hu⟩, ⟨h₃, hu⟩, ⟨h₄, hu⟩⟩

/-- **#125's far Prop on tower 2 implies the good-source Prop.** A `t2Good1` source is at
distance `≥ 2 L(R) ≥ t2Out j` from `u` for `j ∈ t2T R`. -/
theorem singleCurrentBoxMixingGood_t2_of_far {ρin : ℕ → ℕ → ℕ} {ε : ℕ → ℝ}
    (h : InfVol4SingleCurrentBoxMixing t2T ρin (fun _ j => t2Out j) ε) :
    InfVol4SingleCurrentBoxMixingGood t2T ρin (fun _ j => t2Out j) t2Good1 ε := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x _ hg A B
  refine hn j hj u x ?_ A B
  have h2 := hg.1.1
  have h3 := t2Out_le_adL hj
  rw [supDist_comm_k2 u.1]
  omega

/-- **The one-sided window Prop on tower 2.** #157's `InfVol4AdShellOneSided5` shape on
tower 2's radii (`rlo = t2Rlo`, window `[mwWlo, mwWhi)` of `t2Win`, `rhi = t2Rhi`) with the
good set `GoodHarnack4Box`; it is what #163's master derives from its six Core 3 inputs. -/
abbrev InfVol4T2ShellOneSided5 (θ : ℕ → ℝ) : Prop :=
  InfVol4ShellOneSidedOn adL t2T t2Rlo (fun j => mwWlo (t2Win j)) (fun j => mwWhi (t2Win j))
    t2Rhi (fun R _ => GoodHarnack4Box R) θ

open Classical in
/-- **Named Prop shape: sum box mixing on clean blocks with an additive error.** #137's
`InfVol4ReRootedSumBoxMixingClean` with `+ E R n x₁ x₂ x₃ x₄` on the right. -/
def InfVol4ReRootedSumBoxMixingCleanAdd (L : ℕ → ℕ) (T : ℕ → Finset ℕ)
    (rlo ρin ρout : ℕ → ℕ → ℕ) (δ : ℕ → ℝ) (E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ T R,
      ∀ A B : {v // v ∈ boxFinset 4 n} →
        Set ((Sym2 {v // v ∈ boxFinset 4 n} → ℕ) × (Sym2 {v // v ∈ boxFinset 4 n} → ℕ)),
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if IvClean (rlo R) (ρout R) ![x₁.1, x₂.1, x₃.1, x₄.1] u.1 k then
            |innerOuterDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)| else 0) ≤
        δ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ + E R n x₁.1 x₂.1 x₃.1 x₄.1

open Classical in
/-- **Named Prop shape: outer mixing on clean blocks with an additive error.** #137's
`InfVol4EvOuterMixingClean` with `+ E R n x₁ x₂ x₃ x₄` on the right. -/
def InfVol4EvOuterMixingCleanAdd (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (Ev : IvEventFamily)
    (rlo ρout : ℕ → ℕ → ℕ) (η : ℕ → ℝ) (E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ) :
    Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if IvClean (rlo R) (ρout R) ![x₁.1, x₂.1, x₃.1, x₄.1] u.1 k then
            outerMixingDefect (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
              ((T R).filter fun j => IvClean (rlo R) (ρout R) ![x₁.1, x₂.1, x₃.1, x₄.1] u.1 j) k
          else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ + E R n x₁.1 x₂.1 x₃.1 x₄.1

end Shapes

/-! ## B. Sum box mixing and outer mixing with the bad tree as additive error -/

section CleanAdd

/-- **Sum box mixing on clean blocks from good-source single-current mixing (clone of #137's
`sumBoxMixingClean_of_singleCurrent`).** At a good point `u` (`Good` makes every source
`Good₁`) the four-current defect is at most `4 ε Z_u[1]`; at any other point it is at most
`Z_u[1]`, and the points that are not good weigh `Z(∅)⁴ · ivBadTree5` in total. -/
theorem sumBoxMixingCleanAdd_of_singleCurrentGood {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {rlo ρin ρout : ℕ → ℕ → ℕ} {Good₁ : ℕ → Site 4 → Site 4 → Prop} {Good : IvGoodPoint5}
    {ε : ℕ → ℝ} (hε : ∀ R, 0 ≤ ε R)
    (hG : ∀ R n x₁ x₂ x₃ x₄ u, Good R n x₁ x₂ x₃ x₄ u →
      Good₁ R x₁ u ∧ Good₁ R x₂ u ∧ Good₁ R x₃ u ∧ Good₁ R x₄ u)
    (hS : InfVol4SingleCurrentBoxMixingGood T ρin ρout Good₁ ε) :
    InfVol4ReRootedSumBoxMixingCleanAdd L T rlo ρin ρout (fun R => 4 * ε R)
      (fun R n x₁ x₂ x₃ x₄ => ivZ0 n ^ 4 * ivBadTree5 Good R n x₁ x₂ x₃ x₄) := by
  classical
  filter_upwards [hS] with R hSR x₁ x₂ x₃ x₄ _
  filter_upwards [hSR] with n hSn h₁ h₂ h₃ h₄ k hk A B
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set Z : {v // v ∈ boxFinset 4 n} → ℝ := fun u => wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)
  have hZ0 : ∀ u, 0 ≤ Z u := fun u =>
    wInt_nonneg (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        |innerOuterDefect (ivRW n X₁ X₂ X₃ X₄ u) (ivSumIn n u (ρin R k))
          (ivSumOut n u (ρout R k)) (A u) (B u)| else 0) ≤
        4 * ε R * Z u + (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then 0 else Z u) := by
    intro u
    have hnn : 0 ≤ 4 * ε R * Z u := mul_nonneg (mul_nonneg (by norm_num) (hε R)) (hZ0 u)
    by_cases hg : Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1
    · obtain ⟨g₁, g₂, g₃, g₄⟩ := hG R n _ _ _ _ _ hg
      rw [ite_eq_left hg, add_zero]
      split_ifs with hcl
      · have hsw := innerOuterDefect_reRooted_sum_eq G betaC_four_pos.le hJ (pairSrc X₁ X₂)
          (pairSrc X₃ X₄) X₁ X₃ u (ivInnerEdge n u (ρin R k)) (ivOuterEdge n u (ρout R k))
          (A u) (B u)
        rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hsw
        have hZ := wInt_reRootedWeight_sumEvent G betaC_four_pos.le hJ (pairSrc X₁ X₂)
          (pairSrc X₃ X₄) X₁ X₃ u fun _ => True
        simp only [ite_true] at hZ
        rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc] at hZ
        have h4 := innerOuterDefect_fourCurrent_le G betaC_four_pos.le hJ (pairSrc X₂ u)
          (pairSrc X₁ u) (pairSrc X₄ u) (pairSrc X₃ u) (ivInnerEdge n u (ρin R k))
          (ivOuterEdge n u (ρout R k)) (hSn k hk u X₂ x₂.2 g₂) (hSn k hk u X₁ x₁.2 g₁)
          (hSn k hk u X₄ x₄.2 g₄) (hSn k hk u X₃ x₃.2 g₃) (sumData G ⁻¹' A u)
          (sumData G ⁻¹' B u)
        calc _ = _ := congrArg abs hsw
          _ ≤ _ := h4
          _ = 4 * ε R * Z u := by rw [← hZ]; ring
      · exact hnn
    · rw [ite_eq_right hg]
      split_ifs with hcl
      · have := abs_innerOuterDefect_le (w := ivRW n X₁ X₂ X₃ X₄ u)
          (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
          (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
          (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)
        linarith
      · linarith [hZ0 u]
  have hsumZ : ∑ u, Z u ≤ ivCard n X₁ X₂ X₃ X₄ :=
    sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _
  have hb : ∑ u : {v // v ∈ boxFinset 4 n},
      (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then 0 else Z u) =
      ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 := by
    unfold ivBadTree5
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · simp
    · exact wInt_ivRW_one_eq_corrT h₁ h₂ h₃ h₄ u
  have h4ε : 0 ≤ 4 * ε R := mul_nonneg (by norm_num) (hε R)
  calc _ ≤ ∑ u, (4 * ε R * Z u + (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then 0 else Z u)) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = 4 * ε R * ∑ u, Z u +
          ∑ u, (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then 0 else Z u) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        rw [hb]
        linarith [mul_le_mul_of_nonneg_left hsumZ h4ε]

/-- **Outer mixing on clean blocks from sum box mixing, additive errors** (clone of #137's
`evOuterMixingClean_of_sumBoxMixingClean`): `η = 2 δ` and the error doubles. -/
theorem evOuterMixingCleanAdd_of_sumBoxMixingCleanAdd {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {Ev : IvEventFamily} {rlo ρin ρout : ℕ → ℕ → ℕ} {δ : ℕ → ℝ}
    {E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ} (hloc : IvEvSumLocal T Ev ρin ρout)
    (hM : InfVol4ReRootedSumBoxMixingCleanAdd L T rlo ρin ρout δ E) :
    InfVol4EvOuterMixingCleanAdd L T Ev rlo ρout (fun R => 2 * δ R)
      (fun R n x₁ x₂ x₃ x₄ => 2 * E R n x₁ x₂ x₃ x₄) := by
  classical
  filter_upwards [hM] with R hMR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hMR x₁ x₂ x₃ x₄ hsep] with n hMn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set I : {v // v ∈ boxFinset 4 n} → Finset ℕ :=
    fun u => (T R).filter fun j => IvClean (rlo R) (ρout R) xs u.1 j
  set A := fun u : {v // v ∈ boxFinset 4 n} =>
    {s | ∃ q', ivSumIn n u (ρin R k) q' = s ∧ Ev R n X₁ X₃ u k q'}
  set B := fun (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) =>
    {s | ∃ q', ivSumOut n u (ρout R k) q' = s ∧ Ev R n X₁ X₃ u j q'}
  have hloc' : ∀ u : {v // v ∈ boxFinset 4 n}, ∃ B₁ B₂,
      outerMixingDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u) (I u) k ≤
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) B₁| +
          |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) B₂| := by
    intro u
    obtain ⟨B₁, B₂, hB⟩ := outerMixingDefect_le_of_local
      (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) (Ev R n X₁ X₃ u) (I u) k
      (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B u)
    refine ⟨B₁, B₂, hB.trans (le_of_eq ?_)⟩
    have ha : wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u k)
        (fun q => ivSumIn n u (ρin R k) q ∈ A u) = 0 :=
      wSymmDiff_eq_zero_of_iff fun q => iff_mem_image_of_const _ _
        (fun q q' hqq => (hloc R n X₁ X₃ u k hk q q').1 hqq) q
    have hb : ∑ j ∈ (I u).filter (k < ·),
        wSymmDiff (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u j)
          (fun q => ivSumOut n u (ρout R k) q ∈ B u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨hjI, hkj⟩ := Finset.mem_filter.1 hj
        have hjS : j ∈ T R := (Finset.mem_filter.1 hjI).1
        exact wSymmDiff_eq_zero_of_iff fun q => iff_mem_image_of_const _ _
          (fun q q' hqq => (hloc R n X₁ X₃ u k hk q q').2 j hjS hkj hqq) q
    rw [ha, hb]
    ring
  choose B₁ B₂ hB using hloc'
  have m1 := hMn h₁ h₂ h₃ h₄ k hk A B₁
  have m2 := hMn h₁ h₂ h₃ h₄ k hk A B₂
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        outerMixingDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u) (Ev R n X₁ X₃ u) (I u) k
        else 0) ≤
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B₁ u)| else 0) +
      (if IvClean (rlo R) (ρout R) xs u.1 k then
        |innerOuterDefect (ivRW n X₁ ⟨x₂.1, h₂⟩ X₃ ⟨x₄.1, h₄⟩ u)
            (ivSumIn n u (ρin R k)) (ivSumOut n u (ρout R k)) (A u) (B₂ u)| else 0) := by
    intro u
    split_ifs
    · exact hB u
    · simp
  refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

/-- **Chain on clean blocks, both errors additive (clone of #157's
`infVol4ReRootedClusteringAddOn_of_blockEv_clean`).** The hit deficit is bounded by
`η₁ R · Z[#(C₁ ∩ C₂)] + E₁` and the clean outer mixing by `η₂ R · Z[#(C₁ ∩ C₂)] + E₂`; any
`E ≥ E₁ + E₂` comes out multiplied by `K R = e^{t M R} a Σ_{i < #(T R)} ρ^i / ρ^4`. The proof is
#157's, with `E₂` carried through the per-block deficit sum. -/
theorem infVol4ReRootedClusteringAddOn_of_blockEv_cleanAdd {L : ℕ → ℕ} {S T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ S R)
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R)) {c₀ t : ℝ}
    {η₁ η₂ γ : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ)
    {E E₁ E₂ : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ}
    (hE : ∀ R n x₁ x₂ x₃ x₄, E₁ R n x₁ x₂ x₃ x₄ + E₂ R n x₁ x₂ x₃ x₄ ≤ E R n x₁ x₂ x₃ x₄)
    (h₁ : InfVol4EvHitDeficitAdd L T Ev c₀ η₁ E₁)
    (h₂ : InfVol4EvOuterMixingCleanAdd L T Ev rlo ρout η₂ E₂)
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
    change _ ≤ η₁ R * Zs + E₁ R n x₁.1 x₂.1 x₃.1 x₄.1 at e₁
    change _ ≤ η₂ R * Zs + E₂ R n x₁.1 x₂.1 x₃.1 x₄.1 at e₂
    linarith [hE R n x₁.1 x₂.1 x₃.1 x₄.1]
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

/-- **Choice of `M`, `ε`, `K` for the chain with both errors additive** (clone of #157's
`exists_reRootedClusteringAddOn_of_blockEv_clean`): `M → ∞`, `ε → 0` and `K η' → 0`. -/
theorem exists_reRootedClusteringAddOn_of_blockEv_cleanAdd {L : ℕ → ℕ} {S T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ S R)
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ η₂ γ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hγ : ∀ R, 0 ≤ γ R) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    {E E₁ E₂ : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ}
    (hE : ∀ R n x₁ x₂ x₃ x₄, E₁ R n x₁ x₂ x₃ x₄ + E₂ R n x₁ x₂ x₃ x₄ ≤ E R n x₁ x₂ x₃ x₄)
    {η' : ℕ → ℝ} (hη' : ∀ R, 0 ≤ η' R)
    (hη't : Tendsto η' atTop (nhds 0))
    (h₁ : InfVol4EvHitDeficitAdd L T Ev c₀ η₁ E₁)
    (h₂ : InfVol4EvOuterMixingCleanAdd L T Ev rlo ρout η₂ E₂)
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
    infVol4ReRootedClusteringAddOn_of_blockEv_cleanAdd hord hb hd hc₀.le hc₁ zero_le_one M hE h₁ h₂
      hg⟩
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

end CleanAdd

/-! ## C. The one-core master -/

section Master

open Classical in
/-- **The one-core 4D master (P35-C23-cleanadd-glue).** `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`,
resting on Core 2 as `K2SlackDerivZeroNonneg` (#166) and, on the infinite-bubble branch, on two
named Props on tower 2: the one-sided window Prop `InfVol4T2ShellOneSided5 θ` (`θ → 0`) and
good-source single-current box mixing `InfVol4SingleCurrentBoxMixingGood` on `[t2Rhi, t2Out]`
with `Good₁ = t2Good1` (`ε → 0`). The first moment is #163's (`firstMomentLower5_on_of_oneSided`),
the second moment and the off-cluster Prop are 0-Prop (#163), the bad weight and the glue are
0-Prop (#154, #128), and the clean outer mixing comes from
`sumBoxMixingCleanAdd_of_singleCurrentGood` with the bad points as additive error. -/
theorem adc_4d_master_of_derivZero_oneSided_singleMix (hD : K2SlackDerivZeroNonneg)
    {θ ε : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R) (hθt : Tendsto θ atTop (𝓝 0))
    (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hOS : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4T2ShellOneSided5 θ)
    (hSM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  by_cases hS : Summable fun z : Site 4 => Gc z ^ 2
  · exact adc_4d_block_wick_of_summable_bubble hS
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  have hk3 : K3Perm6BoundHyp 1 :=
    k3Perm6BoundHyp_one_of_edgeDel (k2SlackEdgeDelMono_of_derivZero hD)
  -- the first moment from the one-sided Prop
  obtain ⟨c, hc, hlo⟩ := firstMomentLower5_on_of_oneSided
  obtain ⟨τ₁, hτ₁, hlo'⟩ := hlo zero_le_one hk3
  have hlow := hlo' (T := t2T) (A := t2Win) (rlo := t2Rlo) (rhi := t2Rhi)
    (fun R j hj => t2_window_le_adL hj) t2_shell hS (hOS hS)
  -- the second moment (0-Prop off-cluster bound)
  obtain ⟨C', hC', hup⟩ := secondMomentUpper5_on_of_offCluster
  have hoff := offClusterUpperOn_of_box hC.le hIR (L := adL) (T := t2T) (A := t2Win)
    (rlo := t2Rlo) (rhi := t2Rhi) t2_offGeo hS (fun R _ => GoodHarnack4Box R)
  have hupp := hup zero_le_one hk3 (fun R j hj => t2_window_le_adL hj) hS hoff
  -- the bad weight and the glue
  obtain ⟨Kb, hKb, hbad⟩ := blockBadWeight5_goodHarnack4Box
  obtain ⟨Kg, hKg, hglue⟩ := infVol4BlockGlue_of_scales adL t2T
    (fun _ j => mwBlock (t2Win j)) (fun _ j => t2Rlo j) (fun _ j => t2Rhi j)
    (fun R => t2J R / 2) (fun _ j _ => (t2_gaps j).1) (fun _ j _ => (t2_gaps j).2.1)
    (fun _ _ hj => two_pow_mul_le_t2Rlo (t2T_ge hj))
  -- the additive hit deficit
  set C₂ : ℝ := 2 * (36 * 3 ^ 4 * 1 ^ 2 * C') + 2 * 1 with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  set c₀ := min (c ^ 2 / C₂) 1 with hc₀def
  have hc₀ : 0 < c₀ := lt_min (by positivity) one_pos
  have hhit := evHitDeficitAdd_of_five (b := fun _ j => mwBlock (t2Win j))
    (rlo := fun _ j => t2Rlo j) (rhi := fun _ j => t2Rhi j)
    (fun _ j => lt_of_lt_of_le one_pos (one_le_mwBub hS _)) hc hC₂ hc₀.le
    (min_le_left _ _) hlow hupp
  set ηL : ℕ → ℝ := fun R => θ R / τ₁
  set ηU : ℕ → ℝ := offRate C t2T t2Win t2Rhi
  have hη : ∀ R, 0 ≤ ηL R + ηU R := fun R => add_nonneg (div_nonneg (hθ R) hτ₁.le)
    (Finset.sum_nonneg fun j _ => by unfold offClusterK; positivity)
  have hηt : Tendsto (fun R => ηL R + ηU R) atTop (𝓝 0) := by
    simpa using (hθt.div_const τ₁).add (tendsto_t2_offRate C)
  -- the clean outer mixing with the bad tree as additive error
  have hout := evOuterMixingCleanAdd_of_sumBoxMixingCleanAdd
    (ivWideShellEv_sumLocal (b := fun _ j => mwBlock (t2Win j)) (rlo := fun _ j => t2Rlo j)
      (ρin := fun _ j => t2Rhi j) (ρout := fun _ j => t2Out j) (fun R j _ => le_rfl)
      fun R j _ j' _ hjj' => t2Out_le_t2Rlo hjj')
    (sumBoxMixingCleanAdd_of_singleCurrentGood (L := adL) (rlo := fun _ j => t2Rlo j)
      (Good₁ := t2Good1) (Good := fun R _ => GoodHarnack4Box R) hε
      (fun _ _ _ _ _ _ _ hg => t2Good1_of_goodHarnack4Box hg) (hSM hS))
  -- the additive clean chain, `E₁ + E₂ = (c₀ + 2) Z(∅)⁴ · bad`
  obtain ⟨Mc, ε₀, K, hM, hMct, hε₀, hε₀t, hK, hKt, hcl⟩ :=
    exists_reRootedClusteringAddOn_of_blockEv_cleanAdd
      (S := fun R => (t2T R).biUnion fun j => mwBlock (t2Win j))
      (E := fun R n x₁ x₂ x₃ x₄ => (c₀ + 2) *
        (ivZ0 n ^ 4 * ivBadTree5 (fun R _ => GoodHarnack4Box R) R n x₁ x₂ x₃ x₄))
      (fun _ _ _ h => t2Out_le_t2Rlo h)
      (fun _ _ hj => Finset.subset_biUnion_of_mem (fun j => mwBlock (t2Win j)) hj)
      (fun _ => t2Block_disjoint _) tendsto_card_t2T hc₀ (min_le_right _ _)
      (fun R => mul_nonneg hc₀.le (hη R))
      (fun R => mul_nonneg zero_le_two (mul_nonneg (by norm_num) (hε R)))
      (fun R => mul_nonneg hKg (by positivity))
      (by simpa using hηt.const_mul c₀) (by simpa using (hεt.const_mul 4).const_mul 2)
      (tendsto_glue_error tendsto_t2J_half)
      (fun R n x₁ x₂ x₃ x₄ => le_of_eq (by ring))
      (η' := fun R => Kb / (adL R : ℝ) ^ 3)
      (fun R => div_nonneg hKb.le (by positivity)) (tendsto_tc_badRate Kb) hhit hout hglue
  -- the summed tree bound (#157, unchanged, `c₀' = c₀ + 2`) and the summed Wick limit
  have hT := summedTree_of_clusteringAddOn (c₀ := c₀ + 2) (by linarith : (0 : ℝ) ≤ c₀ + 2) hM hε₀
    hK hcl hbad
  refine adc_4d_block_wick_of_summedTree adL
    (A := fun R => 2 * (ε₀ R + 1 / Mc R))
    (ζ := fun R => 2 * (c₀ + 2) * K R * (Kb / (adL R : ℝ) ^ 3))
    (fun R => mul_nonneg zero_le_two (add_nonneg (hε₀ R) (by have := hM R; positivity)))
    hT quarter_scale_rate ?_ ?_
  · have := (hε₀t.add hMct.inv_tendsto_atTop).const_mul 2
    simpa [one_div] using this
  · have := hKt.const_mul (2 * (c₀ + 2))
    simpa [mul_assoc] using this

end Master

end Triviality
end Ising
end StatMech
