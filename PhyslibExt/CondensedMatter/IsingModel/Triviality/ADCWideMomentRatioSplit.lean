/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBlockGlueUncond

/-!
# Wide moment-ratio split and a non-cancelling two-pair bound (P35-C10a)

## Part 1. Splitting the wide moment ratio (#122 / #128)

#128's headline `adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue_four` still takes
`InfVol4WideMomentRatioOn`: for good re-rooting points `u`, the Paley–Zygmund ratio
`c₀ Z_u[1] Z_u[N²] ≤ Z_u[N]²` of the wide count `N = N^w_j(u)`, up to failure weight `η`.

For a positive block scale weight `β R j` (the role of ADC Lemma 6.2's wide-annulus bubble
increment), this file names the two halves

* `InfVol4WideFirstMomentLowerOn … β c η_L`:  `Z_u[N] ≥ c · β R j · Z_u[1]`,
* `InfVol4WideSecondMomentUpperOn … β C η_U`: `Z_u[N²] ≤ C · (β R j)² · Z_u[1]`,

each with its own failure weight, and proves (`wideMomentRatioOn_of_first_second`) that together
they give `InfVol4WideMomentRatioOn` at every `c₀ ≤ c² / C`, with failure weight `η_L + η_U`.
The scale `β` cancels: `c₀ Z₁ Z₂ ≤ (c²/C) Z₁ · C β² Z₁ = (c β Z₁)² ≤ Z[N]²`. The pointwise step is
`momentRatioBad_le_first_add_second`; `Z_u[N²] > 0` comes from Paley–Zygmund once `Z_u[N] > 0`.

Wired into #128: `adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_momentSplit` (any `m ≥ 4`)
and `..._momentSplit_four`, at `c₀ = min (c²/C) 1`, so no hypothesis `c² ≤ C` is needed.

## Part 2. `Z^{ux₂,∅}[v ↔ w ∧ v' ↔ w']` without self-cancellation (finite graphs, proved)

#117 (`threeVertex_hit_le_of_twoTarget`) bounds this by `Z(B ∆ vw ∆ v'w') · Z(vw ∆ v'w')` after
switching twice. Here it is split by cluster structure instead, on every finite ferromagnetic graph
(`β ≥ 0`, `J ≥ 0`), with `B = {u, x₂}` (`pairSrc u x₂`), `Z₀ = Z(∅)`, `G = ⟨σσ⟩`:

* **diagonal** `v = v'` (`twoPair_diag_le`): `Z^{B,∅}[v ↔ w ∧ v ↔ w'] ≤ Z₀² G(v,w) ⟨σ_{B ∆ vw}⟩`;
* **disjoint clusters** (`twoPair_disjoint_le`):
  `Z^{B,∅}[v ↔ w ∧ v' ↔ w' ∧ v ↮ v'] ≤`
  `Z₀² (G(v,w)² G(v',w') ⟨σ_{B ∆ v'w'}⟩ + G(v',w')² G(v,w) ⟨σ_{B ∆ vw}⟩)`;
* **same cluster, `u` outside it** (`twoPair_sameCluster_out_le`):
  `Z^{B,∅}[v ↔ w, v', w' ∧ u ↮ v] ≤ G(u,x₂) · Z^{∅,∅}[v ↔ w, v', w']`;
* **assembly** (`twoPair_le_split`): the total is at most the disjoint bound, plus the same-cluster
  bound, plus the remaining term `Z^{B,∅}[u ↔ v, w, v', w']` (`u` in the common cluster).

Method: one switching (`doubleCurrentEventSum_switch_pairSrc`) moves the far pair into the
sources; the event then fixes the set `S` of vertices off the cluster of `v` (or `v'`) and every
remaining source lies in `S`. The general cluster bound `dce_le_of_cluster` factorizes both
currents on `S` (`doubleCurrentEventSum_factor_rightB` twice) and applies Griffiths II on `S`
(`expectationJ_couplingIn_mono`), leaving `Z^{∅,∅}[v ↔ w] = Z(vw)²`.

The planner's case bounds were checked before use: all three hold as stated (the disjoint case
splits on whether `u` lies in the cluster of `v`; the parity of `{u, x₂}` is carried by adding
`u ↔ x₂`, which the source set forces, before switching).

## Not done here

* Bounding `Z^{∅,∅}[v ↔ w, v', w']` and `Z^{B,∅}[u ↔ v, w, v', w']` by tree diagrams.
* The infinite-volume moment Props themselves (`c`, `C`, `η_L, η_U → 0` at `β_c(4)`).

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48 (switching lemma).
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## Part 1, abstract: splitting the moment ratio -/

section Abstract

variable {Ω : Type*}

/-- **First-moment failure weight:** `0` if `a Z[1] ≤ Z[X]`, otherwise `Z[1]`. -/
noncomputable def firstMomentBad (w X : Ω → ℝ) (a : ℝ) : ℝ :=
  if a * wInt w (fun _ => 1) ≤ wInt w X then 0 else wInt w (fun _ => 1)

/-- **Second-moment failure weight:** `0` if `Z[X²] ≤ b Z[1]`, otherwise `Z[1]`. -/
noncomputable def secondMomentBad (w X : Ω → ℝ) (b : ℝ) : ℝ :=
  if wInt w (fun ω => X ω ^ 2) ≤ b * wInt w (fun _ => 1) then 0 else wInt w (fun _ => 1)

lemma firstMomentBad_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (a : ℝ) :
    0 ≤ firstMomentBad w X a := by
  unfold firstMomentBad
  split_ifs
  · exact le_rfl
  · exact wInt_nonneg hw0 fun _ => zero_le_one

lemma firstMomentBad_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (a : ℝ) :
    firstMomentBad w X a ≤ wInt w (fun _ => 1) := by
  unfold firstMomentBad
  split_ifs
  · exact wInt_nonneg hw0 fun _ => zero_le_one
  · exact le_rfl

lemma secondMomentBad_nonneg {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (b : ℝ) :
    0 ≤ secondMomentBad w X b := by
  unfold secondMomentBad
  split_ifs
  · exact le_rfl
  · exact wInt_nonneg hw0 fun _ => zero_le_one

lemma secondMomentBad_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (b : ℝ) :
    secondMomentBad w X b ≤ wInt w (fun _ => 1) := by
  unfold secondMomentBad
  split_ifs
  · exact wInt_nonneg hw0 fun _ => zero_le_one
  · exact le_rfl

/-- **Pointwise split:** for `c, C, β > 0` and `c₀ ≤ c² / C`, the moment-ratio failure weight is
at most the first-moment failure at `c β` plus the second-moment failure at `C β²`. -/
theorem momentRatioBad_le_first_add_second {w : Ω → ℝ} (hw : Summable w)
    (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → ℝ} {B : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hXB : ∀ ω, X ω ≤ B)
    {c C β c₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β) (hc₀ : c₀ ≤ c ^ 2 / C) :
    momentRatioBad w X c₀ ≤ firstMomentBad w X (c * β) + secondMomentBad w X (C * β ^ 2) := by
  have hZ1 : 0 ≤ wInt w (fun _ => 1) := wInt_nonneg hw0 fun _ => zero_le_one
  have hZ2 : 0 ≤ wInt w (fun ω => X ω ^ 2) := wInt_nonneg hw0 fun ω => sq_nonneg _
  have hF := firstMomentBad_nonneg hw0 X (c * β)
  have hS := secondMomentBad_nonneg hw0 X (C * β ^ 2)
  have hM := momentRatioBad_le hw0 X c₀
  by_cases h1 : c * β * wInt w (fun _ => 1) ≤ wInt w X
  · by_cases h2 : wInt w (fun ω => X ω ^ 2) ≤ C * β ^ 2 * wInt w (fun _ => 1)
    · have hF0 : firstMomentBad w X (c * β) = 0 := by unfold firstMomentBad; rw [ite_eq_left h1]
      have hS0 : secondMomentBad w X (C * β ^ 2) = 0 := by
        unfold secondMomentBad; rw [ite_eq_left h2]
      rw [hF0, hS0, add_zero]
      rcases hZ1.eq_or_lt with h0 | hpos
      · rw [← h0] at hM; exact hM
      · have hX : 0 < wInt w X := lt_of_lt_of_le (by positivity) h1
        have hPZ := wInt_paley_zygmund hw hw0 hX0 hXB
        have hind : 0 ≤ wInt w (fun ω => if 0 < X ω then 1 else 0) :=
          wInt_nonneg hw0 fun ω => by split_ifs <;> norm_num
        have hZ2pos : 0 < wInt w (fun ω => X ω ^ 2) := by
          rcases hZ2.eq_or_lt with h | h
          · rw [← h, mul_zero] at hPZ; nlinarith
          · exact h
        have hgood : c₀ * wInt w (fun _ => 1) * wInt w (fun ω => X ω ^ 2) ≤ (wInt w X) ^ 2 := by
          set Z1 := wInt w (fun _ => 1)
          set Z2 := wInt w (fun ω => X ω ^ 2)
          have hA : c₀ * Z1 * Z2 ≤ c ^ 2 / C * Z1 * Z2 := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right hc₀ (mul_nonneg hZ1 hZ2)
          have hB : c ^ 2 / C * Z1 * Z2 ≤ c ^ 2 / C * Z1 * (C * β ^ 2 * Z1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have hE : c ^ 2 / C * Z1 * (C * β ^ 2 * Z1) = (c * β * Z1) ^ 2 := by
            field_simp
          have hD : (c * β * Z1) ^ 2 ≤ (wInt w X) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          linarith
        unfold momentRatioBad
        rw [ite_eq_left ⟨hgood, hZ2pos⟩]
    · have hS1 : secondMomentBad w X (C * β ^ 2) = wInt w (fun _ => 1) := by
        unfold secondMomentBad; rw [ite_eq_right h2]
      linarith
  · have hF1 : firstMomentBad w X (c * β) = wInt w (fun _ => 1) := by
      unfold firstMomentBad; rw [ite_eq_right h1]
    linarith

end Abstract

/-! ## Part 1, infinite volume: the two moment Props and the split -/

section InfVol

open Classical in
/-- **Named Prop (P35-C10a-L): wide first moment from below on good points.**
For a block scale weight `β R j`: `Σ_{u good} [Z_u[N] < c β Z_u[1]] Z_u[1] ≤ η R · Z[#(C₁ ∩ C₂)]`,
with `N = N^w_j(u)` the wide shell count. -/
def InfVol4WideFirstMomentLowerOn (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint) (β : ℕ → ℕ → ℝ) (c : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j then
            firstMomentBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) (c * β R j) else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

open Classical in
/-- **Named Prop (P35-C10a-U): wide second moment from above on good points.**
`Σ_{u good} [Z_u[N²] > C β² Z_u[1]] Z_u[1] ≤ η R · Z[#(C₁ ∩ C₂)]`. -/
def InfVol4WideSecondMomentUpperOn (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint) (β : ℕ → ℕ → ℝ) (C : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j then
            secondMomentBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) (C * β R j ^ 2) else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **Sanity:** the first-moment Prop holds with `η ≡ 1`; its content is `η → 0`. -/
theorem wideFirstMomentLowerOn_one (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint) (β : ℕ → ℕ → ℝ) (c : ℝ) :
    InfVol4WideFirstMomentLowerOn L T b rlo rhi Good β c fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => ?_).trans
    (sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _)
  split_ifs
  · exact firstMomentBad_le (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ _
  · exact wInt_nonneg (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
      fun _ => zero_le_one

/-- **Sanity:** the second-moment Prop holds with `η ≡ 1`; its content is `η → 0`. -/
theorem wideSecondMomentUpperOn_one (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint) (β : ℕ → ℕ → ℝ) (C : ℝ) :
    InfVol4WideSecondMomentUpperOn L T b rlo rhi Good β C fun _ => 1 := by
  classical
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ j _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [one_mul]
  refine (Finset.sum_le_sum fun u _ => ?_).trans
    (sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ _ _ _ _ _)
  split_ifs
  · exact secondMomentBad_le (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u) _ _
  · exact wInt_nonneg (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
      fun _ => zero_le_one

/-- **The split (P35-C10a part 1):** for a positive block scale weight `β`, `c, C > 0` and any
`c₀ ≤ c² / C`, the first-moment lower Prop (`η_L`) and the second-moment upper Prop (`η_U`) give
`InfVol4WideMomentRatioOn` with `η_L + η_U`. -/
theorem wideMomentRatioOn_of_first_second {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {rlo rhi : ℕ → ℕ → ℕ} {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ}
    (hβ : ∀ R j, 0 < β R j) {c C c₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₀ : c₀ ≤ c ^ 2 / C)
    {ηL ηU : ℕ → ℝ}
    (hlow : InfVol4WideFirstMomentLowerOn L T b rlo rhi Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn L T b rlo rhi Good β C ηU) :
    InfVol4WideMomentRatioOn L T b rlo rhi Good c₀ fun R => ηL R + ηU R := by
  classical
  filter_upwards [hlow, hup] with R hR hR' x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep, hR' x₁ x₂ x₃ x₄ hsep] with n hn hn' h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [add_mul]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    ((Finset.sum_add_distrib).le.trans (add_le_add (hn h₁ h₂ h₃ h₄ j hj) (hn' h₁ h₂ h₃ h₄ j hj)))
  split_ifs
  · exact momentRatioBad_le_first_add_second
      (summable_reRootedWeight G _ _ _ _ _ _ _ _ u)
      (reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u)
      (ivWideShellCount_nonneg n u (b R j) (rlo R j) (rhi R j))
      (ivWideShellCount_le n u (b R j) (rlo R j) (rhi R j)) hc hC (hβ R j) hc₀
  · simp

/-- **Headline (P35-C10a, #128 with the moment ratio split), any `m ≥ 4`:** the wide first-moment
lower Prop and second-moment upper Prop at a positive block scale `β`, the bad-source weight,
single-current box mixing and the buffer weight give the 4D block-spin Wick limit and
`m₂ → ∞`. The ratio constant is `c₀ = min (c²/C) 1`. -/
theorem adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_momentSplit
    {m : ℕ} (hm : 4 ≤ m) {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {ηL ηU η' ε η'' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R) (hη'' : ∀ R, 0 ≤ η'' R)
    (hηLt : Tendsto ηL atTop (nhds 0)) (hηUt : Tendsto ηU atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) m j)
      (fun _ j => ivGeoLo m j) (fun _ j => ivGeoHi m j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi m j) (fun _ j => ivGeoOut m j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim m (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut m j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hc₀ : 0 < min (c ^ 2 / C) 1 := lt_min (by positivity) one_pos
  have hsum : Tendsto (fun R => ηL R + ηU R) atTop (nhds 0) := by
    simpa using hηLt.add hηUt
  exact adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_uncondGlue hm hc₀ (min_le_right _ _)
    (fun R => add_nonneg (hηL R) (hηU R)) hη' hε hη'' hsum hη't hεt hη''t
    (wideMomentRatioOn_of_first_second hβ hc hC (min_le_left _ _) hlow hup) hbad hsingle hbuf

/-- **The packet's form, `m = 4`:** #128's `..._uncondGlue_four` with `InfVol4WideMomentRatioOn`
replaced by the two moment Props. -/
theorem adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_momentSplit_four
    {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {ηL ηU η' ε η'' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R) (hε : ∀ R, 0 ≤ ε R) (hη'' : ∀ R, 0 ≤ η'' R)
    (hηLt : Tendsto ηL atTop (nhds 0)) (hηUt : Tendsto ηU atTop (nhds 0))
    (hη't : Tendsto η' atTop (nhds 0)) (hεt : Tendsto ε atTop (nhds 0))
    (hη''t : Tendsto η'' atTop (nhds 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (fun _ j => ivGeoLo 4 j) (fun _ j => ivGeoHi 4 j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) 4 j)
      (fun _ j => ivGeoLo 4 j) (fun _ j => ivGeoHi 4 j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) Good η')
    (hsingle : InfVol4SingleCurrentBoxMixing (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R)))
      (fun _ j => ivGeoHi 4 j) (fun _ j => ivGeoOut 4 j) ε)
    (hbuf : InfVol4SourceBufferWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim 4 (Nat.sqrt (Nat.sqrt R))) (fun _ j => ivGeoOut 4 j) η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_trimmedAnnuli_momentSplit le_rfl hβ hc hC hηL hηU hη' hε
    hη'' hηLt hηUt hη't hεt hη''t hlow hup hbad hsingle hbuf

end InfVol

/-! ## Part 2: the two-pair connection bound on finite graphs -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma expectationJ_nonneg_ws {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) : 0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le

private lemma couplingIn_univ_ws (J : Sym2 V → ℝ) : couplingIn J (univ : Finset V) = J := by
  funext e
  unfold couplingIn
  simp [edgeInside]

private lemma couplingIn_nonneg_ws {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) : ∀ e ∈ G.edgeFinset, 0 ≤ couplingIn J S e := fun e he => by
  unfold couplingIn
  split_ifs
  · exact hJ e he
  · exact le_rfl

/-- Griffiths II against the whole graph: `⟨σ_A⟩_{J|S} ≤ ⟨σ_A⟩_J`. -/
private lemma expectationJ_couplingIn_le_ws {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S A : Finset V) :
    expectationJ G β (couplingIn J S) A ≤ expectationJ G β J A := by
  have h := expectationJ_couplingIn_mono G hβ hJ (Finset.subset_univ S) A
  rwa [couplingIn_univ_ws] at h

private lemma ite_one_nonneg_ws (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

private lemma doubleCurrentSummand_nonneg_ws {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V)
    (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1)
        else 0) *
      (if Sharpness.sources G (ofEdgeFun G pq.2) = B then weight G β J (ofEdgeFun G pq.2)
        else 0) := by
  refine mul_nonneg ?_ ?_ <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

/-- Event monotonicity of `doubleCurrentEventSum` (ferromagnetic). -/
lemma dce_mono_ws {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) {P Q : Current V → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m → Q m) :
    doubleCurrentEventSum G β J A B P ≤ doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  refine (summable_doubleCurrentEvent G β J A B P).tsum_le_tsum (fun pq => ?_)
    (summable_doubleCurrentEvent G β J A B Q)
  refine mul_le_mul_of_nonneg_left ?_ (doubleCurrentSummand_nonneg_ws G hβ hJ A B pq)
  by_cases hp : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  · rw [ite_eq_left hp, ite_eq_left (h _ hp)]
  · rw [ite_eq_right hp]; exact ite_one_nonneg_ws _

/-- Event congruence of `doubleCurrentEventSum`. -/
lemma dce_congr_ws (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) {P Q : Current V → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m ↔ Q m) :
    doubleCurrentEventSum G β J A B P = doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  by_cases hp : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  · rw [ite_eq_left hp, ite_eq_left ((h _).mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt (h _).mpr hp)]

/-- Splitting an event along `X`: `Z[P] = Z[P ∧ X] + Z[P ∧ ¬X]`. -/
lemma dce_split_ws (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P X : Current V → Prop)
    [DecidablePred P] [DecidablePred X] :
    doubleCurrentEventSum G β J A B P =
      doubleCurrentEventSum G β J A B (fun m => P m ∧ X m) +
        doubleCurrentEventSum G β J A B (fun m => P m ∧ ¬ X m) := by
  have h := (summable_doubleCurrentEvent G β J A B (fun m => P m ∧ X m)).tsum_add
    (summable_doubleCurrentEvent G β J A B (fun m => P m ∧ ¬ X m))
  unfold doubleCurrentEventSum
  rw [← h]
  refine tsum_congr fun pq => ?_
  by_cases hp : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) <;>
    by_cases hx : X (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) <;> simp [hp, hx]

/-- The source pair of the left current is connected: `Z^{ab,B}[P] = Z^{ab,B}[P ∧ a ↔ b]`. -/
lemma dce_add_sourceConn_ws (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V) (a b : V)
    (P : Current V → Prop) [DecidablePred P] [∀ m, Decidable (CurrentConnected G m a b)] :
    doubleCurrentEventSum G β J (pairSrc a b) B P =
      doubleCurrentEventSum G β J (pairSrc a b) B (fun m => P m ∧ CurrentConnected G m a b) := by
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  by_cases hs : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc a b
  · have hc := currentConnected_of_sources_pairSrc G pq.1 pq.2 hs
    by_cases hp : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) <;> simp [hp, hc]
  · simp [hs]

/-- `Z^{A,B}[always] = Z(A) Z(B)`. -/
lemma dce_true_ws (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) :
    doubleCurrentEventSum G β J A B (fun _ => True) = currentSum G β J A * currentSum G β J B := by
  rw [← sourcePairSum_eq_mul]
  unfold doubleCurrentEventSum sourcePairSum
  simp

open Classical in
/-- **One connection by switching:** `Z^{B,∅}[a ↔ b] = Z(B ∆ ab) Z(ab)`. -/
lemma dce_conn_eq_ws (β : ℝ) (J : Sym2 V → ℝ) (B : Finset V) (a b : V) :
    doubleCurrentEventSum G β J B ∅ (fun m => CurrentConnected G m a b) =
      currentSum G β J (B ∆ pairSrc a b) * currentSum G β J (pairSrc a b) := by
  rw [← dce_true_ws, doubleCurrentEventSum_switch_pairSrc]
  exact dce_congr_ws G β J B ∅ fun m => by simp

/-- **Cluster decomposition (upper bound):** if `P` forces the set of vertices off the cluster of
`g` into `F`, then `Z^{A,B}[P] ≤ Σ_{S ∈ F} Z^{A,B}[notConnComp g = S]`. -/
lemma dce_le_sum_cluster_ws {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (g : V) (F : Finset (Finset V))
    {P : Current V → Prop} [DecidablePred P] (hP : ∀ m, P m → notConnComp G m g ∈ F) :
    doubleCurrentEventSum G β J A B P ≤
      ∑ S ∈ F, doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) := by
  have h := Summable.tsum_finsetSum (s := F) fun S _ =>
    summable_doubleCurrentEvent G β J A B (fun m => notConnComp G m g = S)
  unfold doubleCurrentEventSum
  rw [← h]
  refine (summable_doubleCurrentEvent G β J A B P).tsum_le_tsum (fun pq => ?_)
    (summable_sum fun S _ =>
      summable_doubleCurrentEvent G β J A B (fun m => notConnComp G m g = S))
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (doubleCurrentSummand_nonneg_ws G hβ hJ A B pq)
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hp : P m
  · rw [ite_eq_left hp, Finset.sum_eq_single (notConnComp G m g)]
    · simp
    · intro S _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro h; exact absurd (hP m hp) h
  · rw [ite_eq_right hp]; exact Finset.sum_nonneg fun S _ => ite_one_nonneg_ws _

/-- **Cluster factorization:** for `g ∉ S` and sources `A, B ⊆ S`,
`Z^{A,B}[notConnComp g = S] = ⟨σ_A⟩_{J|S} ⟨σ_B⟩_{J|S} Z^{∅,∅}[notConnComp g = S]`. -/
lemma dce_cluster_factor_ws (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V) (g : V) (hg : g ∉ S)
    (hA : A ⊆ S) (hB : B ⊆ S) :
    doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) =
      expectationJ G β (couplingIn J S) A * expectationJ G β (couplingIn J S) B *
        doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m g = S) := by
  have H1 : ∀ m, notConnComp G m g = S → NoCrossing G m S :=
    fun m hm => noCrossing_of_event G m S g hg hm
  have H2 : ∀ m m' : Current V, (∀ i ∈ G.edgeFinset, ¬ edgeInside S i → m i = m' i) →
      (notConnComp G m g = S ↔ notConnComp G m' g = S) :=
    fun m m' hagree => ⟨fun hm => notConnComp_congr G m m' S g hg hm hagree,
      fun hm' => notConnComp_congr G m' m S g hg hm' fun i hi hni => (hagree i hi hni).symm⟩
  rw [doubleCurrentEventSum_factor_rightB G β J S A B _ H1 H2 hA,
    doubleCurrentEventSum_swap G β J ∅ B,
    doubleCurrentEventSum_factor_rightB G β J S B ∅ _ H1 H2 hB, mul_assoc]

/-- **Cluster bound:** suppose `P` forces `notConnComp g ∈ F`, every `S ∈ F` avoids `g` and
contains the sources `A, B`, and `notConnComp g ∈ F` forces `Q`. Then
`Z^{A,B}[P] ≤ ⟨σ_A⟩ ⟨σ_B⟩ Z^{∅,∅}[Q]` (Griffiths II on each `S`). -/
theorem dce_le_of_cluster {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (g : V) (F : Finset (Finset V))
    (hF : ∀ S ∈ F, g ∉ S ∧ A ⊆ S ∧ B ⊆ S) {P Q : Current V → Prop} [DecidablePred P]
    [DecidablePred Q] (hP : ∀ m, P m → notConnComp G m g ∈ F)
    (hQ : ∀ m, notConnComp G m g ∈ F → Q m) :
    doubleCurrentEventSum G β J A B P ≤
      expectationJ G β J A * expectationJ G β J B * doubleCurrentEventSum G β J ∅ ∅ Q := by
  refine (dce_le_sum_cluster_ws G hβ hJ A B g F hP).trans ?_
  have hJS := couplingIn_nonneg_ws G hJ
  have hstep : ∀ S ∈ F, doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) ≤
      expectationJ G β J A * expectationJ G β J B *
        doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m g = S) := by
    intro S hS
    obtain ⟨hg, hA, hB⟩ := hF S hS
    rw [dce_cluster_factor_ws G β J S A B g hg hA hB]
    refine mul_le_mul_of_nonneg_right ?_ (doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _)
    exact mul_le_mul (expectationJ_couplingIn_le_ws G hβ hJ S A)
      (expectationJ_couplingIn_le_ws G hβ hJ S B)
      (expectationJ_nonneg_ws G hβ (hJS S) B) (expectationJ_nonneg_ws G hβ hJ A)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (expectationJ_nonneg_ws G hβ hJ A) (expectationJ_nonneg_ws G hβ hJ B))
  have h := Summable.tsum_finsetSum (s := F) fun S _ =>
    summable_doubleCurrentEvent G β J ∅ ∅ (fun m => notConnComp G m g = S)
  unfold doubleCurrentEventSum
  rw [← h]
  refine (summable_sum fun S _ =>
      summable_doubleCurrentEvent G β J ∅ ∅ (fun m => notConnComp G m g = S)).tsum_le_tsum
    (fun pq => ?_) (summable_doubleCurrentEvent G β J ∅ ∅ Q)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (doubleCurrentSummand_nonneg_ws G hβ hJ ∅ ∅ pq)
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hm : notConnComp G m g ∈ F
  · rw [Finset.sum_eq_single (notConnComp G m g), ite_eq_left rfl, ite_eq_left (hQ m hm)]
    · intro S _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun S hS => ite_eq_right fun (h : notConnComp G m g = S) => hm (h ▸ hS)]
    exact ite_one_nonneg_ws _

omit [Fintype V] [DecidableEq V] in
private lemma sy {G : SimpleGraph V} {m : Current V} {x y : V} (h : CurrentConnected G m x y) :
    CurrentConnected G m y x := CurrentConnected.symm G h

omit [Fintype V] [DecidableEq V] in
private lemma tr {G : SimpleGraph V} {m : Current V} {x y z : V} (h : CurrentConnected G m x y)
    (h' : CurrentConnected G m y z) : CurrentConnected G m x z := CurrentConnected.trans G h h'

omit [Fintype V] in
lemma pairSrc_subset_ws {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) :
    pairSrc a b ⊆ S := by
  unfold pairSrc
  refine (symmDiff_le_sup (a := ({a} : Finset V)) (b := {b})).trans ?_
  intro x hx
  rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_singleton.mp h] <;> assumption

omit [Fintype V] in
lemma symmDiff_subset_ws {A B S : Finset V} (hA : A ⊆ S) (hB : B ⊆ S) : A ∆ B ⊆ S :=
  (symmDiff_le_sup (a := A) (b := B)).trans (Finset.union_subset hA hB)

/-- `Z(A) = ⟨σ_A⟩ Z(∅)`. -/
lemma currentSum_eq_expectationJ_mul_ws (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) :
    currentSum G β J A = expectationJ G β J A * currentSum G β J ∅ := by
  rw [current_representation, div_mul_cancel₀ _ (currentSum_empty_pos G β J).ne']

open Classical in
/-- `Z^{∅,∅}[a ↔ b] = Z(∅)² ⟨σ_a σ_b⟩²`. -/
lemma dce_empty_conn_ws (β : ℝ) (J : Sym2 V → ℝ) (a b : V) :
    doubleCurrentEventSum G β J ∅ ∅ (fun m => CurrentConnected G m a b) =
      (currentSum G β J ∅) ^ 2 * twoPt G β J a b ^ 2 := by
  have h0 : (∅ : Finset V) ∆ pairSrc a b = pairSrc a b := by simp
  rw [dce_conn_eq_ws, h0, currentSum_eq_expectationJ_mul_ws G β J (pairSrc a b)]
  unfold twoPt
  ring

/-! ### The three cases -/

open Classical in
/-- **Diagonal `v = v'` (1-target switch):**
`Z^{B,∅}[v ↔ w ∧ v ↔ w'] ≤ Z(∅)² ⟨σ_v σ_w⟩ ⟨σ_{B ∆ vw}⟩`. -/
theorem twoPair_diag_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (B : Finset V) (v w w' : V) :
    doubleCurrentEventSum G β J B ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v w') ≤
      (currentSum G β J ∅) ^ 2 * (twoPt G β J v w * expectationJ G β J (B ∆ pairSrc v w)) := by
  refine (dce_mono_ws G hβ hJ B ∅ (Q := fun m => CurrentConnected G m v w)
    fun m h => h.1).trans (le_of_eq ?_)
  rw [dce_conn_eq_ws, currentSum_eq_expectationJ_mul_ws G β J (B ∆ pairSrc v w),
    currentSum_eq_expectationJ_mul_ws G β J (pairSrc v w)]
  unfold twoPt
  ring

open Classical in
/-- **Disjoint clusters, `u` off the cluster of `v`:**
`Z^{ux₂,∅}[v ↔ w ∧ v' ↔ w' ∧ v ↮ v' ∧ u ↮ v] ≤ Z(∅)² G(v,w)² G(v',w') ⟨σ_{ux₂ ∆ v'w'}⟩`. -/
theorem twoPair_disjoint_out_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w' ∧
          ¬ CurrentConnected G m v v' ∧ ¬ CurrentConnected G m u v) ≤
      (currentSum G β J ∅) ^ 2 * (twoPt G β J v w ^ 2 * twoPt G β J v' w' *
        expectationJ G β J (pairSrc u x₂ ∆ pairSrc v' w')) := by
  set P : Current V → Prop := fun m => CurrentConnected G m v w ∧
    CurrentConnected G m v' w' ∧ ¬ CurrentConnected G m v v' ∧ ¬ CurrentConnected G m u v ∧
    CurrentConnected G m u x₂ with hPdef
  have hswap : doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w' ∧
          ¬ CurrentConnected G m v v' ∧ ¬ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (pairSrc u x₂ ∆ pairSrc v' w') (pairSrc v' w') P := by
    rw [dce_add_sourceConn_ws, doubleCurrentEventSum_switch_pairSrc]
    exact dce_congr_ws G β J _ ∅ fun m => by simp only [hPdef]; tauto
  rw [hswap]
  set F : Finset (Finset V) := univ.filter fun S => v ∉ S ∧ w ∉ S ∧ u ∈ S ∧ x₂ ∈ S ∧ v' ∈ S ∧
    w' ∈ S
  have hF : ∀ S ∈ F, v ∉ S ∧ pairSrc u x₂ ∆ pairSrc v' w' ⊆ S ∧ pairSrc v' w' ⊆ S := by
    intro S hS
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hv, -, hu, hx, hv', hw'⟩ := hS
    exact ⟨hv, symmDiff_subset_ws (pairSrc_subset_ws hu hx) (pairSrc_subset_ws hv' hw'),
      pairSrc_subset_ws hv' hw'⟩
  have hP : ∀ m, P m → notConnComp G m v ∈ F := by
    rintro m ⟨hvw, hv'w', hvv', huv, hux⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp, not_not]
    refine ⟨SimpleGraph.Reachable.refl v, hvw, fun h => huv (sy h),
      fun h => huv (tr hux (sy h)), hvv', fun h => hvv' (tr h (sy hv'w'))⟩
  have hQ : ∀ m, notConnComp G m v ∈ F → CurrentConnected G m v w := by
    intro m hm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp,
      not_not] at hm
    exact hm.2.1
  refine (dce_le_of_cluster G hβ hJ _ _ v F hF hP hQ).trans (le_of_eq ?_)
  rw [dce_empty_conn_ws]
  unfold twoPt
  ring

open Classical in
/-- **Disjoint clusters, `u` in the cluster of `v`:**
`Z^{ux₂,∅}[v ↔ w ∧ v' ↔ w' ∧ v ↮ v' ∧ u ↔ v] ≤ Z(∅)² G(v',w')² G(v,w) ⟨σ_{ux₂ ∆ vw}⟩`. -/
theorem twoPair_disjoint_in_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w' ∧
          ¬ CurrentConnected G m v v' ∧ CurrentConnected G m u v) ≤
      (currentSum G β J ∅) ^ 2 * (twoPt G β J v' w' ^ 2 * twoPt G β J v w *
        expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w)) := by
  set P : Current V → Prop := fun m => CurrentConnected G m v w ∧
    CurrentConnected G m v' w' ∧ ¬ CurrentConnected G m v v' ∧ CurrentConnected G m u v ∧
    CurrentConnected G m u x₂ with hPdef
  have hswap : doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w' ∧
          ¬ CurrentConnected G m v v' ∧ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (pairSrc u x₂ ∆ pairSrc v w) (pairSrc v w) P := by
    rw [dce_add_sourceConn_ws, doubleCurrentEventSum_switch_pairSrc]
    exact dce_congr_ws G β J _ ∅ fun m => by simp only [hPdef]; tauto
  rw [hswap]
  set F : Finset (Finset V) := univ.filter fun S => v' ∉ S ∧ w' ∉ S ∧ u ∈ S ∧ x₂ ∈ S ∧ v ∈ S ∧
    w ∈ S
  have hF : ∀ S ∈ F, v' ∉ S ∧ pairSrc u x₂ ∆ pairSrc v w ⊆ S ∧ pairSrc v w ⊆ S := by
    intro S hS
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hv', -, hu, hx, hv, hw⟩ := hS
    exact ⟨hv', symmDiff_subset_ws (pairSrc_subset_ws hu hx) (pairSrc_subset_ws hv hw),
      pairSrc_subset_ws hv hw⟩
  have hP : ∀ m, P m → notConnComp G m v' ∈ F := by
    rintro m ⟨hvw, hv'w', hvv', huv, hux⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp, not_not]
    refine ⟨SimpleGraph.Reachable.refl v', hv'w', fun h => hvv' (tr (sy huv) (sy h)),
      fun h => hvv' (tr (tr (sy huv) hux) (sy h)), fun h => hvv' (sy h),
      fun h => hvv' (tr hvw (sy h))⟩
  have hQ : ∀ m, notConnComp G m v' ∈ F → CurrentConnected G m v' w' := by
    intro m hm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp,
      not_not] at hm
    exact hm.2.1
  refine (dce_le_of_cluster G hβ hJ _ _ v' F hF hP hQ).trans (le_of_eq ?_)
  rw [dce_empty_conn_ws]
  unfold twoPt
  ring

open Classical in
/-- **Disjoint clusters (P35-C10a part 2):**
`Z^{ux₂,∅}[v ↔ w ∧ v' ↔ w' ∧ v ↮ v'] ≤`
`Z(∅)² (G(v,w)² G(v',w') ⟨σ_{ux₂ ∆ v'w'}⟩ + G(v',w')² G(v,w) ⟨σ_{ux₂ ∆ vw}⟩)`. -/
theorem twoPair_disjoint_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w' ∧
          ¬ CurrentConnected G m v v') ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J v w ^ 2 * twoPt G β J v' w' *
            expectationJ G β J (pairSrc u x₂ ∆ pairSrc v' w') +
          twoPt G β J v' w' ^ 2 * twoPt G β J v w *
            expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w)) := by
  have h1 := (dce_congr_ws G β J (pairSrc u x₂) ∅ (P := fun m => (CurrentConnected G m v w ∧
      CurrentConnected G m v' w' ∧ ¬ CurrentConnected G m v v') ∧ ¬ CurrentConnected G m u v)
      fun m => by tauto).trans_le (twoPair_disjoint_out_le G hβ hJ u x₂ v w v' w')
  have h2 := (dce_congr_ws G β J (pairSrc u x₂) ∅ (P := fun m => (CurrentConnected G m v w ∧
      CurrentConnected G m v' w' ∧ ¬ CurrentConnected G m v v') ∧ CurrentConnected G m u v)
      fun m => by tauto).trans_le (twoPair_disjoint_in_le G hβ hJ u x₂ v w v' w')
  rw [dce_split_ws G β J _ ∅ _ fun m => CurrentConnected G m u v]
  linarith

open Classical in
/-- **Same cluster, `u` off it:**
`Z^{ux₂,∅}[v ↔ w ∧ v ↔ v' ∧ v ↔ w' ∧ u ↮ v] ≤ ⟨σ_u σ_{x₂}⟩ · Z^{∅,∅}[v ↔ w ∧ v ↔ v' ∧ v ↔ w']`. -/
theorem twoPair_sameCluster_out_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
          CurrentConnected G m v w' ∧ ¬ CurrentConnected G m u v) ≤
      twoPt G β J u x₂ * doubleCurrentEventSum G β J ∅ ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
          CurrentConnected G m v w') := by
  rw [dce_add_sourceConn_ws]
  set F : Finset (Finset V) := univ.filter fun S => v ∉ S ∧ w ∉ S ∧ v' ∉ S ∧ w' ∉ S ∧ u ∈ S ∧
    x₂ ∈ S
  have hF : ∀ S ∈ F, v ∉ S ∧ pairSrc u x₂ ⊆ S ∧ (∅ : Finset V) ⊆ S := by
    intro S hS
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨hS.1, pairSrc_subset_ws hS.2.2.2.2.1 hS.2.2.2.2.2, Finset.empty_subset S⟩
  have hP : ∀ m, ((CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
      CurrentConnected G m v w' ∧ ¬ CurrentConnected G m u v) ∧ CurrentConnected G m u x₂) →
      notConnComp G m v ∈ F := by
    rintro m ⟨⟨hvw, hvv', hvw', huv⟩, hux⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp, not_not]
    exact ⟨SimpleGraph.Reachable.refl v, hvw, hvv', hvw', fun h => huv (sy h),
      fun h => huv (tr hux (sy h))⟩
  have hQ : ∀ m, notConnComp G m v ∈ F → (CurrentConnected G m v w ∧
      CurrentConnected G m v v' ∧ CurrentConnected G m v w') := by
    intro m hm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp,
      not_not] at hm
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  refine (dce_le_of_cluster G hβ hJ _ _ v F hF hP hQ).trans (le_of_eq ?_)
  rw [expectationJ_empty, mul_one]
  rfl

open Classical in
/-- **Assembly (P35-C10a part 2):** on every finite ferromagnetic graph,
`Z^{ux₂,∅}[v ↔ w ∧ v' ↔ w'] ≤`
`Z(∅)² (G(v,w)² G(v',w') ⟨σ_{ux₂ ∆ v'w'}⟩ + G(v',w')² G(v,w) ⟨σ_{ux₂ ∆ vw}⟩)`
`+ G(u,x₂) Z^{∅,∅}[v ↔ w, v', w'] + Z^{ux₂,∅}[u ↔ v ∧ v ↔ w, v', w']`. -/
theorem twoPair_le_split {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (u x₂ v w v' w' : V) :
    doubleCurrentEventSum G β J (pairSrc u x₂) ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w') ≤
      (currentSum G β J ∅) ^ 2 *
          (twoPt G β J v w ^ 2 * twoPt G β J v' w' *
              expectationJ G β J (pairSrc u x₂ ∆ pairSrc v' w') +
            twoPt G β J v' w' ^ 2 * twoPt G β J v w *
              expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w)) +
        twoPt G β J u x₂ * doubleCurrentEventSum G β J ∅ ∅
          (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v v' ∧
            CurrentConnected G m v w') +
        doubleCurrentEventSum G β J (pairSrc u x₂) ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m v w ∧
            CurrentConnected G m v v' ∧ CurrentConnected G m v w') := by
  have hdis := (dce_congr_ws G β J (pairSrc u x₂) ∅ (P := fun m => (CurrentConnected G m v w ∧
      CurrentConnected G m v' w') ∧ ¬ CurrentConnected G m v v') fun m => by tauto).trans_le
    (twoPair_disjoint_le G hβ hJ u x₂ v w v' w')
  have hout := (dce_mono_ws G hβ hJ (pairSrc u x₂) ∅ (P := fun m => ((CurrentConnected G m v w ∧
      CurrentConnected G m v' w') ∧ CurrentConnected G m v v') ∧ ¬ CurrentConnected G m u v)
      fun m h => ⟨h.1.1.1, h.1.2, tr h.1.2 h.1.1.2, h.2⟩).trans
    (twoPair_sameCluster_out_le G hβ hJ u x₂ v w v' w')
  have hin := dce_mono_ws G hβ hJ (pairSrc u x₂) ∅ (P := fun m => ((CurrentConnected G m v w ∧
      CurrentConnected G m v' w') ∧ CurrentConnected G m v v') ∧ CurrentConnected G m u v)
      (Q := fun m => CurrentConnected G m u v ∧ CurrentConnected G m v w ∧
        CurrentConnected G m v v' ∧ CurrentConnected G m v w')
      fun m h => ⟨h.2, h.1.1.1, h.1.2, tr h.1.2 h.1.1.2⟩
  have hs1 := dce_split_ws G β J (pairSrc u x₂) ∅
    (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w')
    fun m => CurrentConnected G m v v'
  have hs2 := dce_split_ws G β J (pairSrc u x₂) ∅
    (fun m => (CurrentConnected G m v w ∧ CurrentConnected G m v' w') ∧
      CurrentConnected G m v v') fun m => CurrentConnected G m u v
  linarith

end FiniteGraph

end Triviality
end Ising
end StatMech
