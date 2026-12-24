/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IndefiniteTouchingOuterSupport3D

/-!
# A configuration for the one-signed-region step of the indefinite monotonicity method

Garde and Staboulis (2017, arXiv 1705.07372) prove the monotonicity characterization for an
indefinite inclusion `D = D⁺ ∪ D⁻` under their Def. 2.5(ii): every neighbourhood of a point of
`∂D•` contains a ball that meets `∂D•` and misses `D⁺•` or `D⁻•` (`X•` is the outer support).
In the proof of their Thm 2.7(ii), for a test set `C` (closed, connected complement) with
`D• ⊄ C`, they pick a connected open `U` reaching the outside with `U ∩ C = ∅`, `U ∩ D⁻ = ∅` and
a ball of `D⁺` in `U` (or the same with the signs swapped).

This file gives a configuration where Def. 2.5(ii) holds and no such `U` exists, for either sign.
It is a statement about that step only. It says nothing about whether the characterization
itself holds for this configuration.

* Layers in the cube `[-1, 1]³`, at heights `t = y₁ + 1`: `D⁺` has the slabs `t ∈ (h/2, 3h/4)`,
  `D⁻` the slabs `t ∈ (5h/16, 7h/16)`, for `h = 4⁻ᵏ`, `k ∈ ℕ`, all with `|y₀|, |y₂| < 1`.
  Both accumulate at the bottom face `t = 0`, and the gaps between them reach the side faces.
* `C` (`gapCup`) is the cube's surface without its open bottom face.
* `gsDef25_layers`: the condition of Def. 2.5(ii), with outer supports taken as complements of
  outer regions in `ℝ³` (`outerRegionOf`, seen from `p₀ = (2, 0, 0)`).
* `gapCup_admissible`: `C` is closed with connected complement, and `D ⊄ C`.
* `gs_region_step_fails`: no open preconnected `U` meeting the outside of the cube avoids `C` and
  `D⁻` (resp. `D⁺`) while meeting `D⁺` (resp. `D⁻`). The bottom face lies in the closure of both
  parts, so `U` cannot pass it, and `C` closes the rest of the surface.

## Translation

Garde–Staboulis work in `Ω̄` with `U` relatively open and meeting `∂Ω`; here `Ω` is any domain
containing `[-1, 1]³`, a `U` of theirs gives an open preconnected set meeting the outside of the
cube, and outer supports are computed in `ℝ³`. Everything here is our own.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D

open Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.IndefiniteOuterSupport3D
open MathlibExt.Analysis.Scattering.IndefiniteTouchingOuterSupport3D

/-- Layer heights `h k = 4⁻ᵏ`. -/
noncomputable def hk (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ k

lemma hk_pos (k : ℕ) : 0 < hk k := by unfold hk; positivity

lemma hk_le_one (k : ℕ) : hk k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma hk_succ (k : ℕ) : hk (k + 1) = hk k / 4 := by unfold hk; rw [pow_succ]; ring

lemma hk_lt {j k : ℕ} (h : j < k) : 4 * hk k ≤ hk j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  have : hk (j + m + 1) = hk j * (1 / 4) ^ (m + 1) := by unfold hk; rw [← pow_add]; ring_nf
  rw [this, pow_succ]
  have : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [hk_pos j]

/-- Full-plane slab `lo < y₁ + 1 < hi`. -/
def slab (lo hi : ℝ) : Set R3 := {y | lo < y 1 + 1 ∧ y 1 + 1 < hi}

/-- A layer: `lo < y₁ + 1 < hi`, `|y₀| < 1`, `|y₂| < 1`. -/
def layer (lo hi : ℝ) : Set R3 := {y | |y 0| < 1 ∧ lo < y 1 + 1 ∧ y 1 + 1 < hi ∧ |y 2| < 1}

/-- The positive part: layers `(h/2, 3h/4)`. -/
noncomputable def layP : Set R3 := ⋃ k, layer (hk k / 2) (3 * hk k / 4)
/-- The negative part: layers `(5h/16, 7h/16)`. -/
noncomputable def layN : Set R3 := ⋃ k, layer (5 * hk k / 16) (7 * hk k / 16)

/-- The test set: the surface of `[-1, 1]³` without its open bottom face. -/
def gapCup : Set R3 := bxK 1 \ {y | |y 0| < 1 ∧ y 1 < 1 ∧ |y 2| < 1}

/-- The observation point. -/
noncomputable def p0 : R3 := !₂[2, 0, 0]

lemma layer_subset_slab (lo hi : ℝ) : layer lo hi ⊆ slab lo hi := fun _ h => ⟨h.2.1, h.2.2.1⟩

lemma isOpen_slab (lo hi : ℝ) : IsOpen (slab lo hi) := by
  have hc : Continuous fun y : R3 => y 1 + 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.add continuous_const
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

lemma convex_slab (lo hi : ℝ) : Convex ℝ (slab lo hi) := by
  have hf : IsLinearMap ℝ fun y : R3 => y 1 := (EuclideanSpace.proj (1 : Fin 3)).isLinear
  have heq : slab lo hi = {y : R3 | lo - 1 < y 1} ∩ {y | y 1 < hi - 1} := by
    ext y; simp only [slab, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [heq]; exact (convex_halfSpace_gt hf _).inter (convex_halfSpace_lt hf _)

lemma isOpen_layer (lo hi : ℝ) : IsOpen (layer lo hi) := by
  have hc : ∀ i : Fin 3, Continuous fun y : R3 => y i := fun i => (EuclideanSpace.proj i).continuous
  have h1 : Continuous fun y : R3 => y 1 + 1 := (hc 1).add continuous_const
  exact (isOpen_lt (hc 0).abs continuous_const).inter ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt h1 continuous_const).inter (isOpen_lt (hc 2).abs continuous_const)))

lemma isOpen_layP : IsOpen layP := isOpen_iUnion fun _ => isOpen_layer _ _
lemma isOpen_layN : IsOpen layN := isOpen_iUnion fun _ => isOpen_layer _ _

lemma layer_subset_cube {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 2) : layer lo hi ⊆ bxK 1 := by
  rintro y ⟨h0, h1, h2, h3⟩
  exact ⟨h0.le, abs_le.mpr ⟨by linarith, by linarith⟩, h3.le⟩

lemma layP_subset_cube : layP ⊆ bxK 1 :=
  iUnion_subset fun k => layer_subset_cube (by linarith [hk_pos k]) (by linarith [hk_le_one k])
lemma layN_subset_cube : layN ⊆ bxK 1 :=
  iUnion_subset fun k => layer_subset_cube (by linarith [hk_pos k]) (by linarith [hk_le_one k])

/-! ### Interval bookkeeping -/

/-- `t` in a positive layer `j` and in the wide slab `(7h/16, 5h/4)` of negative-free space around
positive layer `k` is fine; a negative layer never meets that slab. -/
lemma negLayer_disjoint_wideP (j k : ℕ) {t : ℝ} (h1 : 5 * hk j / 16 < t) (h2 : t < 7 * hk j / 16)
    (h3 : 7 * hk k / 16 < t) (h4 : t < 5 * hk k / 4) : False := by
  rcases lt_trichotomy j k with h | rfl | h
  · have := hk_lt h; linarith
  · linarith
  · have := hk_lt h; linarith [hk_pos j]

/-- A positive layer never meets the wide slab `(3h/16, h/2)` around negative layer `k`. -/
lemma posLayer_disjoint_wideN (j k : ℕ) {t : ℝ} (h1 : hk j / 2 < t) (h2 : t < 3 * hk j / 4)
    (h3 : 3 * hk k / 16 < t) (h4 : t < hk k / 2) : False := by
  rcases lt_trichotomy j k with h | rfl | h
  · have := hk_lt h; linarith [hk_pos k]
  · linarith
  · rcases Nat.lt_or_ge (k + 1) j with h' | h'
    · have := hk_lt h'; have := hk_succ k; linarith [hk_pos j]
    · have hj : j = k + 1 := by omega
      subst hj; have := hk_succ k; linarith

/-- Every layer misses the three gap types `(7h/16, h/2)`, `(3h/4, 5h/4)`, `(3h/16, 5h/16)`. -/
lemma layer_disjoint_gaps (j k : ℕ) {t : ℝ}
    (hj : (hk j / 2 < t ∧ t < 3 * hk j / 4) ∨ (5 * hk j / 16 < t ∧ t < 7 * hk j / 16))
    (hg : (7 * hk k / 16 < t ∧ t < hk k / 2) ∨ (3 * hk k / 4 < t ∧ t < 5 * hk k / 4) ∨
      (3 * hk k / 16 < t ∧ t < 5 * hk k / 16)) : False := by
  have hs := hk_succ k
  rcases lt_trichotomy j k with h | rfl | h
  · have := hk_lt h
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hg with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> linarith
  · rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hg with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> linarith
  · rcases Nat.lt_or_ge (k + 1) j with h' | h'
    · have := hk_lt h'
      rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hg with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
        nlinarith [hk_pos j]
    · have hj' : j = k + 1 := by omega
      subst hj'
      rcases hj with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hg with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
        nlinarith [hk_pos k]

/-! ### Outer regions and closures -/

lemma p0_not_mem : p0 ∉ bxK 1 := fun h => by
  have := (abs_le.mp h.1).2; norm_num [p0] at this

/-- An open preconnected set off `X ⊆ [-1, 1]³` that reaches outside the cube lies in the outer
region of `X` seen from `p₀`. -/
lemma subset_outer {X S : Set R3} (hX : X ⊆ bxK 1) (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hSX : ∀ y ∈ S, y ∉ X) (hSE : ∃ y ∈ S, y ∉ bxK 1) : S ⊆ outerRegionOf X p0 := by
  obtain ⟨y, hyS, hyE⟩ := hSE
  have hcl : closure X ⊆ bxK 1 := closure_minimal hX isClosed_bxK
  have hSX' : ∀ z ∈ S, z ∉ closure X := fun z hz hzX => by
    obtain ⟨w, hwS, hwX⟩ := _root_.mem_closure_iff.mp hzX S hSo hz
    exact hSX w hwS hwX
  have hT : IsPreconnected ((bxK 1)ᶜ ∪ S) :=
    (isPreconnected_compl_bxK one_pos).union' ⟨y, hyE, hyS⟩ hSc
  have hTsub : (bxK 1)ᶜ ∪ S ⊆ (closure X)ᶜ := by
    rintro z (hz | hz)
    · exact fun h => hz (hcl h)
    · exact hSX' z hz
  exact subset_union_right.trans (hT.subset_connectedComponentIn (Or.inl p0_not_mem) hTsub)

lemma slab_reaches_out {lo hi : ℝ} (h : lo < hi) : ∃ y ∈ slab lo hi, y ∉ bxK 1 := by
  refine ⟨!₂[5, (lo + hi) / 2 - 1, 0], ⟨by simp; linarith, by simp; linarith⟩, fun hy => ?_⟩
  have := (abs_le.mp hy.1).2; norm_num at this

lemma slab_subset_outer {X : Set R3} (hX : X ⊆ bxK 1) {lo hi : ℝ} (h : lo < hi)
    (hdisj : ∀ y ∈ slab lo hi, y ∉ X) : slab lo hi ⊆ outerRegionOf X p0 :=
  subset_outer hX (isOpen_slab lo hi) (convex_slab lo hi).isPreconnected hdisj
    (slab_reaches_out h)

lemma coord_sq_le_dist_sq (z x : R3) (i : Fin 3) : (z i - x i) ^ 2 ≤ dist z x ^ 2 := by
  rw [dist_sq_R3]; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0 - x 0),
    sq_nonneg (z 1 - x 1), sq_nonneg (z 2 - x 2)]

lemma abs_coord_le_dist (z x : R3) (i : Fin 3) : |z i - x i| ≤ dist z x := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (coord_sq_le_dist_sq z x i)

/-- Unit vector `e₁`. -/
noncomputable def e1 : R3 := !₂[0, 1, 0]

@[simp] lemma add_smul_e1_apply (q : R3) (s : ℝ) :
    (q + s • e1) 0 = q 0 ∧ (q + s • e1) 1 = q 1 + s ∧ (q + s • e1) 2 = q 2 := by
  simp [e1]

/-- Points of the open bottom face lie in the closure of every family of layers accumulating at
`t = 0`. -/
lemma bottom_mem_closure {q : R3} (h0 : |q 0| < 1) (h1 : q 1 = -1) (h2 : |q 2| < 1)
    {a b : ℝ} (hab : a < b) :
    q ∈ closure (⋃ k, layer (a * hk k) (b * hk k)) := by
  set c := (a + b) / 2
  have hlim : Tendsto (fun k : ℕ => q + (c * hk k) • e1) atTop (𝓝 q) := by
    have h0' : Tendsto (fun k : ℕ => hk k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := ((h0'.const_mul c).smul_const e1).const_add q
    simpa using this
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => mem_iUnion.mpr ⟨k, ?_⟩)
  obtain ⟨e0, e1', e2⟩ := add_smul_e1_apply q (c * hk k)
  have hk0 := hk_pos k
  refine ⟨by rw [e0]; exact h0, ?_, ?_, by rw [e2]; exact h2⟩ <;> rw [e1', h1] <;>
    simp only [c] <;> nlinarith

lemma bottom_mem_closure_layP {q : R3} (h0 : |q 0| < 1) (h1 : q 1 = -1) (h2 : |q 2| < 1) :
    q ∈ closure layP := by
  have e : layP = ⋃ k, layer (1 / 2 * hk k) (3 / 4 * hk k) := by unfold layP; congr! 2; ring
  rw [e]; exact bottom_mem_closure h0 h1 h2 (by norm_num)

lemma bottom_mem_closure_layN {q : R3} (h0 : |q 0| < 1) (h1 : q 1 = -1) (h2 : |q 2| < 1) :
    q ∈ closure layN := by
  have e : layN = ⋃ k, layer (5 / 16 * hk k) (7 / 16 * hk k) := by unfold layN; congr! 2; ring
  rw [e]; exact bottom_mem_closure h0 h1 h2 (by norm_num)

/-! ### The test set and the failure of the step -/

/-- The open cube. -/
def openCube : Set R3 := {y | |y 0| < 1 ∧ |y 1| < 1 ∧ |y 2| < 1}

lemma isOpen_openCube : IsOpen openCube := by
  have hc : ∀ i : Fin 3, Continuous fun y : R3 => |y i| := fun i =>
    (EuclideanSpace.proj i).continuous.abs
  exact (isOpen_lt (hc 0) continuous_const).inter ((isOpen_lt (hc 1) continuous_const).inter
    (isOpen_lt (hc 2) continuous_const))

lemma openCube_subset : openCube ⊆ bxK 1 := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

lemma layer_subset_openCube {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 2) :
    layer lo hi ⊆ openCube := by
  rintro y ⟨h0, h1, h2, h3⟩
  exact ⟨h0, abs_lt.mpr ⟨by linarith, by linarith⟩, h3⟩

lemma layP_subset_openCube : layP ⊆ openCube :=
  iUnion_subset fun k => layer_subset_openCube (by linarith [hk_pos k])
    (by linarith [hk_le_one k])
lemma layN_subset_openCube : layN ⊆ openCube :=
  iUnion_subset fun k => layer_subset_openCube (by linarith [hk_pos k])
    (by linarith [hk_le_one k])

/-- The open set the cup leaves: `|y₀| < 1`, `y₁ < 1`, `|y₂| < 1`. -/
def cupHole : Set R3 := {y | |y 0| < 1 ∧ y 1 < 1 ∧ |y 2| < 1}

lemma isOpen_cupHole : IsOpen cupHole := by
  have hc : ∀ i : Fin 3, Continuous fun y : R3 => y i := fun i => (EuclideanSpace.proj i).continuous
  exact (isOpen_lt (hc 0).abs continuous_const).inter ((isOpen_lt (hc 1) continuous_const).inter
    (isOpen_lt (hc 2).abs continuous_const))

/-- **The test set is admissible and does not contain the inclusion**: `C` is closed, `ℝ³ \ C`
is connected, and `D ⊄ C`. -/
theorem gapCup_admissible :
    IsClosed gapCup ∧ IsPreconnected gapCupᶜ ∧ ¬ (layP ∪ layN ⊆ gapCup) := by
  refine ⟨isClosed_bxK.inter isOpen_cupHole.isClosed_compl, ?_, fun h => ?_⟩
  · have heq : gapCupᶜ = (bxK 1)ᶜ ∪ cupHole := by
      ext y; simp only [gapCup, cupHole, mem_compl_iff, Set.mem_sdiff, not_and, not_not, mem_union]
      tauto
    have hconv : Convex ℝ cupHole := by
      have hf : ∀ i : Fin 3, IsLinearMap ℝ fun y : R3 => y i := fun i =>
        (EuclideanSpace.proj i).isLinear
      have heq' : cupHole = ({y : R3 | -1 < y 0} ∩ {y | y 0 < 1}) ∩ ({y | y 1 < 1} ∩
          ({y | -1 < y 2} ∩ {y | y 2 < 1})) := by
        ext y; simp only [cupHole, mem_ofPred_eq, mem_inter_iff, abs_lt]
      rw [heq']
      exact ((convex_halfSpace_gt (hf 0) _).inter (convex_halfSpace_lt (hf 0) _)).inter
        ((convex_halfSpace_lt (hf 1) _).inter
          ((convex_halfSpace_gt (hf 2) _).inter (convex_halfSpace_lt (hf 2) _)))
    rw [heq]
    refine (isPreconnected_compl_bxK one_pos).union' ⟨!₂[0, -2, 0], fun hy => ?_, ?_⟩
      hconv.isPreconnected
    · have := (abs_le.mp hy.2.1).1; norm_num at this
    · refine ⟨by simp, by norm_num, by simp⟩
  · have hmem : (!₂[0, 5 / 8 - 1, 0] : R3) ∈ layP := mem_iUnion.mpr ⟨0, by
      refine ⟨by simp, ?_, ?_, by simp⟩ <;> simp [hk] <;> norm_num⟩
    exact (h (Or.inl hmem)).2 ⟨by simp, by norm_num, by simp⟩

/-- The core separation: an open preconnected `U` reaching outside the cube and meeting a set
inside the open cube must cross `C` or the open bottom face. -/
lemma cross_bottom {U Y : Set R3} (hUc : IsPreconnected U)
    (hout : ∃ z ∈ U, z ∉ bxK 1) (hY : Y ⊆ openCube) (hUY : (U ∩ Y).Nonempty)
    (hUC : ∀ z ∈ U, z ∉ gapCup) :
    ∃ q ∈ U, |q 0| < 1 ∧ q 1 = -1 ∧ |q 2| < 1 := by
  by_contra hno
  push Not at hno
  have hsub : U ⊆ openCube ∪ (bxK 1)ᶜ := by
    intro q hq
    by_contra hq'
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hq'
    obtain ⟨hq1, hqK⟩ := hq'
    have hqH : q ∈ cupHole := by
      by_contra h; exact hUC q hq ⟨hqK, h⟩
    have hq1' : ¬ |q 1| < 1 := fun h => hq1 ⟨hqH.1, h, hqH.2.2⟩
    have := abs_le.mp hqK.2.1
    have hm : q 1 = -1 := by
      rcases le_or_gt 0 (q 1) with h | h
      · rw [abs_of_nonneg h] at hq1'; linarith [hqH.2.1]
      · rw [abs_of_neg h] at hq1'; linarith
    exact absurd hqH.2.2 (not_lt.mpr (hno q hq hqH.1 hm))
  have hdisj : Disjoint openCube (bxK 1)ᶜ :=
    Set.disjoint_left.mpr fun y hy hyc => hyc (openCube_subset hy)
  rcases hUc.subset_or_subset isOpen_openCube isClosed_bxK.isOpen_compl hdisj hsub with h | h
  · obtain ⟨z, hzU, hzK⟩ := hout
    exact hzK (openCube_subset (h hzU))
  · obtain ⟨y, hyU, hyY⟩ := hUY
    exact h hyU (openCube_subset (hY hyY))

/-- **The step fails.** No open preconnected `U` reaching outside the cube avoids `C` and the
negative part while meeting the positive part, or avoids `C` and the positive part while meeting
the negative part. -/
theorem gs_region_step_fails :
    (¬ ∃ U : Set R3, IsOpen U ∧ IsPreconnected U ∧ (∃ z ∈ U, z ∉ bxK 1) ∧
      (∀ z ∈ U, z ∉ gapCup) ∧ (∀ z ∈ U, z ∉ layN) ∧ (U ∩ layP).Nonempty) ∧
    (¬ ∃ U : Set R3, IsOpen U ∧ IsPreconnected U ∧ (∃ z ∈ U, z ∉ bxK 1) ∧
      (∀ z ∈ U, z ∉ gapCup) ∧ (∀ z ∈ U, z ∉ layP) ∧ (U ∩ layN).Nonempty) := by
  constructor
  · rintro ⟨U, hUo, hUc, hout, hUC, hUN, hUP⟩
    obtain ⟨q, hqU, h0, h1, h2⟩ := cross_bottom hUc hout layP_subset_openCube hUP hUC
    obtain ⟨w, hwU, hwN⟩ :=
      _root_.mem_closure_iff.mp (bottom_mem_closure_layN h0 h1 h2) U hUo hqU
    exact hUN w hwU hwN
  · rintro ⟨U, hUo, hUc, hout, hUC, hUP, hUN⟩
    obtain ⟨q, hqU, h0, h1, h2⟩ := cross_bottom hUc hout layN_subset_openCube hUN hUC
    obtain ⟨w, hwU, hwP⟩ :=
      _root_.mem_closure_iff.mp (bottom_mem_closure_layP h0 h1 h2) U hUo hqU
    exact hUP w hwU hwP

/-! ### Definition 2.5(ii) holds -/

/-- **Garde–Staboulis Def. 2.5(ii)**, with `X• = (outerRegionOf X p)ᶜ`: every neighbourhood of a
point of `∂D•` contains a ball that meets `∂D•` and misses `D⁺•` or `D⁻•`. -/
def GSDef25 (Dp Dm : Set R3) (p : R3) : Prop :=
  ∀ x ∈ frontier (outerRegionOf (Dp ∪ Dm) p), ∀ ε > 0, ∃ c : R3, ∃ r > 0,
    ball c r ⊆ ball x ε ∧ (ball c r ∩ frontier (outerRegionOf (Dp ∪ Dm) p)).Nonempty ∧
    (Disjoint (ball c r) (outerRegionOf Dp p)ᶜ ∨ Disjoint (ball c r) (outerRegionOf Dm p)ᶜ)

lemma ball_subset_slab {q : R3} {r lo hi : ℝ} (hlo : lo ≤ q 1 + 1 - r) (hhi : q 1 + 1 + r ≤ hi) :
    ball q r ⊆ slab lo hi := by
  intro z hz
  have := abs_lt.mp ((abs_coord_le_dist z q 1).trans_lt hz)
  exact ⟨by linarith, by linarith⟩

/-- A face point of a layer, with both neighbouring slabs in the outer region `O` and the layer
in `D ⊇ layer`, lies on `∂O`. -/
lemma face_mem_frontier {O D : Set R3} (hO : IsOpen O) (hOD : O ⊆ (closure D)ᶜ)
    {lo hi g : ℝ} (hlay : layer lo hi ⊆ D) {q : R3} (h0 : |q 0| < 1) (h2 : |q 2| < 1)
    (hlh : lo < hi) (hg : 0 < g)
    (hside : (q 1 + 1 = lo ∧ slab (lo - g) lo ⊆ O) ∨ (q 1 + 1 = hi ∧ slab hi (hi + g) ⊆ O)) :
    q ∈ frontier O := by
  rw [hO.frontier_eq]
  -- `q` is a limit of layer points
  have hqD : q ∈ closure D := by
    rcases hside with ⟨hq, -⟩ | ⟨hq, -⟩
    · refine closure_mono hlay (mem_closure_of_tendsto (tendsto_line q e1) ?_)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlh)] with s ⟨hs0, hs1⟩
      obtain ⟨e0, e1', e2⟩ := add_smul_e1_apply q s
      exact ⟨by rw [e0]; exact h0, by rw [e1']; linarith, by rw [e1']; linarith,
        by rw [e2]; exact h2⟩
    · refine closure_mono hlay (mem_closure_of_tendsto (tendsto_line q (-e1)) ?_)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlh)] with s ⟨hs0, hs1⟩
      obtain ⟨e0, e1', e2⟩ := add_smul_e1_apply q (-s)
      rw [smul_neg, ← neg_smul]
      exact ⟨by rw [e0]; exact h0, by rw [e1']; linarith, by rw [e1']; linarith,
        by rw [e2]; exact h2⟩
  refine ⟨?_, fun hqO => hOD hqO hqD⟩
  rcases hside with ⟨hq, hs⟩ | ⟨hq, hs⟩
  · refine closure_mono hs (mem_closure_of_tendsto (tendsto_line q (-e1)) ?_)
    filter_upwards [Ioo_mem_nhdsGT hg] with s ⟨hs0, hs1⟩
    obtain ⟨-, e1', -⟩ := add_smul_e1_apply q (-s)
    rw [smul_neg, ← neg_smul]
    exact ⟨by rw [e1']; linarith, by rw [e1']; linarith⟩
  · refine closure_mono hs (mem_closure_of_tendsto (tendsto_line q e1) ?_)
    filter_upwards [Ioo_mem_nhdsGT hg] with s ⟨hs0, hs1⟩
    obtain ⟨-, e1', -⟩ := add_smul_e1_apply q s
    exact ⟨by rw [e1']; linarith, by rw [e1']; linarith⟩

lemma dist_face_le {d x : R3} {f : ℝ} (hf : (f - 1 - x 1) ^ 2 ≤ (d 1 - x 1) ^ 2) :
    dist (!₂[d 0, f - 1, d 2] : R3) x ≤ dist d x := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp ?_
  rw [dist_sq_R3, dist_sq_R3]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith

/-- **The one-signed ball near a boundary point, from one layer.** -/
lemma gs_ball_of_layer {D O W : Set R3} (hO : IsOpen O) (hOD : O ⊆ (closure D)ᶜ)
    {lo hi g : ℝ} (hg : 0 < g) (hlh : lo < hi) (hlay : layer lo hi ⊆ D)
    (hbelow : slab (lo - g) lo ⊆ O) (habove : slab hi (hi + g) ⊆ O)
    (hW : slab (lo - g) (hi + g) ⊆ W) {x : R3} (hx : x ∈ frontier O) {ε : ℝ} (hε : 0 < ε)
    {d : R3} (hd : d ∈ layer lo hi) (hdx : dist d x < ε / 4) :
    ∃ c : R3, ∃ r > 0, ball c r ⊆ ball x ε ∧ (ball c r ∩ frontier O).Nonempty ∧
      ball c r ⊆ W := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := hd
  -- a ball of radius `r ≤ ε / 2` about a point within `ε / 4` of `x`
  have hsub : ∀ (c : R3) (r : ℝ), dist c x < ε / 4 → r ≤ ε / 2 → ball c r ⊆ ball x ε :=
    fun c r hc hr z hz => by
      have : dist z c < r := hz
      rw [mem_ball]; linarith [dist_triangle z c x]
  rcases le_or_gt (x 1 + 1) lo with hlo | hlo
  · -- below the layer: the bottom face point over `d`
    set q : R3 := !₂[d 0, lo - 1, d 2]
    have hq1 : q 1 = lo - 1 := by simp [q]
    have hqx : dist q x < ε / 4 :=
      (dist_face_le (by nlinarith)).trans_lt hdx
    refine ⟨q, min (g / 2) (ε / 2), by positivity, hsub q _ hqx (min_le_right _ _),
      ⟨q, mem_ball_self (by positivity), face_mem_frontier hO hOD hlay (by simpa [q] using hd0)
        (by simpa [q] using hd3) hlh hg (Or.inl ⟨by rw [hq1]; ring, hbelow⟩)⟩, ?_⟩
    refine (ball_subset_slab ?_ ?_).trans hW <;> rw [hq1] <;>
      linarith [min_le_left (g / 2) (ε / 2), lt_min (half_pos hg) (half_pos hε)]
  rcases le_or_gt hi (x 1 + 1) with hhi | hhi
  · set q : R3 := !₂[d 0, hi - 1, d 2]
    have hq1 : q 1 = hi - 1 := by simp [q]
    have hqx : dist q x < ε / 4 :=
      (dist_face_le (by nlinarith)).trans_lt hdx
    refine ⟨q, min (g / 2) (ε / 2), by positivity, hsub q _ hqx (min_le_right _ _),
      ⟨q, mem_ball_self (by positivity), face_mem_frontier hO hOD hlay (by simpa [q] using hd0)
        (by simpa [q] using hd3) hlh hg (Or.inr ⟨by rw [hq1]; ring, habove⟩)⟩, ?_⟩
    refine (ball_subset_slab ?_ ?_).trans hW <;> rw [hq1] <;>
      linarith [min_le_left (g / 2) (ε / 2), lt_min (half_pos hg) (half_pos hε)]
  · -- inside the layer's height range: `x` is on a side face; a ball about `x` itself
    set r := min (min (x 1 + 1 - lo) (hi - (x 1 + 1))) (ε / 2)
    have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (half_pos hε)
    have hr1 : r ≤ x 1 + 1 - lo := (min_le_left _ _).trans (min_le_left _ _)
    have hr2 : r ≤ hi - (x 1 + 1) := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨x, r, hr, hsub x r (by rw [dist_self]; positivity) (min_le_right _ _),
      ⟨x, mem_ball_self hr, hx⟩, (ball_subset_slab ?_ ?_).trans hW⟩ <;> linarith

/-- Slabs inside a gap miss every layer. -/
lemma slab_disjoint_layers (k : ℕ) {lo hi : ℝ}
    (hgap : ∀ t, lo < t → t < hi → (7 * hk k / 16 < t ∧ t < hk k / 2) ∨
      (3 * hk k / 4 < t ∧ t < 5 * hk k / 4) ∨ (3 * hk k / 16 < t ∧ t < 5 * hk k / 16)) :
    ∀ y ∈ slab lo hi, y ∉ layP ∪ layN := by
  rintro y ⟨h1, h2⟩ (hy | hy) <;> obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  · exact layer_disjoint_gaps j k (Or.inl ⟨hj.2.1, hj.2.2.1⟩) (hgap _ h1 h2)
  · exact layer_disjoint_gaps j k (Or.inr ⟨hj.2.1, hj.2.2.1⟩) (hgap _ h1 h2)

lemma D_subset_cube : layP ∪ layN ⊆ bxK 1 := union_subset layP_subset_cube layN_subset_cube

/-- **Garde–Staboulis Def. 2.5(ii) holds for the layers.** -/
theorem gsDef25_layers : GSDef25 layP layN p0 := by
  intro x hx ε hε
  set O := outerRegionOf (layP ∪ layN) p0
  have hO : IsOpen O := isClosed_closure.isOpen_compl.connectedComponentIn
  have hOD : O ⊆ (closure (layP ∪ layN))ᶜ := outerRegionOf_subset _ _
  obtain ⟨d, hdB, hdD⟩ := _root_.mem_closure_iff.mp (frontier_outerRegionOf_subset _ _ hx)
    (ball x (ε / 4)) isOpen_ball (mem_ball_self (by positivity))
  have hdx : dist d x < ε / 4 := hdB
  rcases hdD with hdP | hdN
  · obtain ⟨k, hk'⟩ := mem_iUnion.mp hdP
    have h := hk_pos k
    obtain ⟨c, r, hr, h1, h2, h3⟩ := gs_ball_of_layer (g := hk k / 16) hO hOD (by positivity)
      (by linarith) ((subset_iUnion (fun j => layer (hk j / 2) (3 * hk j / 4)) k).trans
        subset_union_left)
      (slab_subset_outer D_subset_cube (by linarith) (slab_disjoint_layers k fun t a b =>
        Or.inl ⟨by linarith, b⟩))
      (slab_subset_outer D_subset_cube (by linarith) (slab_disjoint_layers k fun t a b =>
        Or.inr (Or.inl ⟨a, by linarith⟩)))
      (slab_subset_outer layN_subset_cube (by linarith) (fun y hy hyN => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp hyN
        exact negLayer_disjoint_wideP j k hj.2.1 hj.2.2.1 (by linarith [hy.1])
          (by linarith [hy.2])))
      hx hε hk' hdx
    exact ⟨c, r, hr, h1, h2, Or.inr (disjoint_compl_right_iff_subset.mpr h3)⟩
  · obtain ⟨k, hk'⟩ := mem_iUnion.mp hdN
    have h := hk_pos k
    obtain ⟨c, r, hr, h1, h2, h3⟩ := gs_ball_of_layer (g := hk k / 16) hO hOD (by positivity)
      (by linarith) ((subset_iUnion (fun j => layer (5 * hk j / 16) (7 * hk j / 16)) k).trans
        subset_union_right)
      (slab_subset_outer D_subset_cube (by linarith) (slab_disjoint_layers k fun t a b =>
        Or.inr (Or.inr ⟨by linarith, b⟩)))
      (slab_subset_outer D_subset_cube (by linarith) (slab_disjoint_layers k fun t a b =>
        Or.inl ⟨a, by linarith⟩))
      (slab_subset_outer layP_subset_cube (by linarith) (fun y hy hyP => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp hyP
        exact posLayer_disjoint_wideN j k hj.2.1 hj.2.2.1 (by linarith [hy.1])
          (by linarith [hy.2])))
      hx hε hk' hdx
    exact ⟨c, r, hr, h1, h2, Or.inl (disjoint_compl_right_iff_subset.mpr h3)⟩

/-- **Summary.** The layered inclusion satisfies Garde–Staboulis Def. 2.5(ii); the cup `C` is
an admissible test set not containing it; and the one-signed region used in their proof of
Thm 2.7(ii) does not exist for either sign. -/
theorem gs_step_counterexample :
    GSDef25 layP layN p0 ∧ (IsClosed gapCup ∧ IsPreconnected gapCupᶜ ∧ ¬ (layP ∪ layN ⊆ gapCup)) ∧
      (¬ ∃ U : Set R3, IsOpen U ∧ IsPreconnected U ∧ (∃ z ∈ U, z ∉ bxK 1) ∧
        (∀ z ∈ U, z ∉ gapCup) ∧ (∀ z ∈ U, z ∉ layN) ∧ (U ∩ layP).Nonempty) ∧
      (¬ ∃ U : Set R3, IsOpen U ∧ IsPreconnected U ∧ (∃ z ∈ U, z ∉ bxK 1) ∧
        (∀ z ∈ U, z ∉ gapCup) ∧ (∀ z ∈ U, z ∉ layP) ∧ (U ∩ layN).Nonempty) :=
  ⟨gsDef25_layers, gapCup_admissible, gs_region_step_fails⟩

end MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D
