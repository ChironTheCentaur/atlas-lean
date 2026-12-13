/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Minkowski–Carathéodory theorem

We prove the Minkowski–Carathéodory theorem in finite-dimensional real normed spaces:
every point of a compact convex set `s ⊆ E` lies in the convex hull of at most
`Module.finrank ℝ E + 1` extreme points of `s`.

First we prove Minkowski's theorem `s ⊆ convexHull ℝ (s.extremePoints ℝ)` by strong induction on
`Module.finrank ℝ (vectorSpan ℝ s)`:
- If `finrank = 0`, `s` is a subsingleton so every point is extreme.
- If `finrank = d > 0`, translating a point `x ∈ s` to `0` and restricting to the span `W` of
  `s - x` gives a compact convex set `t ⊆ W` with `0 ∈ t`, `span ℝ t = ⊤`, and nonempty interior.
  Intersecting `t` with a line through `0` gives two boundary endpoints `p, q ∈ t \ interior t`
  with `0 ∈ segment ℝ p q`. Each boundary point is supported by a nonzero continuous linear
  functional via `geometric_hahn_banach_open_point`, placing it in an exposed face `F` of strictly
  smaller `vectorSpan` dimension, to which the induction hypothesis applies.
Finally, Carathéodory's theorem (`convexHull_eq_union` + `AffineIndependent.card_le_finrank_succ`)
extracts a `Finset` of at most `Module.finrank ℝ E + 1` extreme points whose convex hull contains
`x`.
-/

namespace MathlibExt.Geometry.MinkowskiCaratheodory

open Set

universe u

private lemma interior_nonempty_of_span_eq_top
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {t : Set W} (htconv : Convex ℝ t) (h0 : (0 : W) ∈ t) (hspan : Submodule.span ℝ t = ⊤) :
    (interior t).Nonempty := by
  classical
  obtain ⟨b, hbt, hbspan, hli⟩ := exists_linearIndependent ℝ t
  have htop : Submodule.span ℝ b = ⊤ := hbspan.trans hspan
  let B : Module.Basis b ℝ W :=
    Module.Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, htop])
  have hfin : b.Finite := hli.finite
  let _ : Fintype b := hfin.fintype
  let m : ℝ := (Fintype.card b : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  let U : Set W := {w : W | ∀ i : b, 0 < B.repr w i ∧ B.repr w i < 1 / m}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : b, (fun w : W => B.repr w i) ⁻¹' Ioo 0 (1 / m) := by
      ext w; simp [U, Ioo]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ?_
    exact ((Finsupp.lapply i).comp B.repr.toLinearMap).continuous_of_finiteDimensional
  have hU_ne : U.Nonempty := by
    refine ⟨∑ i : b, (1 / (2 * m)) • B i, fun i => ?_⟩
    have hrepr : B.repr (∑ j : b, (1 / (2 * m)) • B j) i = 1 / (2 * m) := by
      change (B.coord i) (∑ j : b, (1 / (2 * m)) • B j) = 1 / (2 * m)
      rw [map_sum, Finset.sum_eq_single i]
      · simp [Module.Basis.coord_apply, B.repr_self]
      · intro j _ hji
        simp [Module.Basis.coord_apply, B.repr_self, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hrepr]
    constructor
    · positivity
    · have : 1 / (2 * m) < 1 / m := by
        rw [div_lt_div_iff₀ (by positivity) hm_pos]
        linarith
      exact this
  have hU_sub : U ⊆ t := by
    intro w hw
    let c : b → ℝ := fun i => B.repr w i
    have hc_pos : ∀ i : b, 0 ≤ c i := fun i => (hw i).1.le
    have hsum_lt : ∑ i : b, c i < 1 := by
      calc
        ∑ i : b, c i ≤ ∑ _i : b, (1 / m) := Finset.sum_le_sum fun i _ => (hw i).2.le
        _ = (Fintype.card b : ℝ) / m := by simp [div_eq_mul_inv]
        _ < 1 := by
          rw [div_lt_one hm_pos]
          linarith
    have hw_eq : w = ∑ i : b, c i • (i : W) := by
      have h := B.sum_repr w
      simp only [B, Module.Basis.mk_apply, c] at h ⊢
      exact h.symm
    let pts : Option b → W := Option.elim' 0 (fun i : b => (i : W))
    let wts : Option b → ℝ := Option.elim' (1 - ∑ i : b, c i) c
    have hwts_nonneg : ∀ j ∈ (Finset.univ : Finset (Option b)), 0 ≤ wts j := by
      rintro (_ | i) _
      · dsimp [wts]; linarith
      · exact hc_pos i
    have hwts_sum : ∑ j : Option b, wts j = 1 := by
      rw [Fintype.sum_option]
      dsimp [wts]; ring
    have hpts_mem : ∀ j ∈ (Finset.univ : Finset (Option b)), pts j ∈ t := by
      rintro (_ | i) _
      · exact h0
      · exact hbt i.2
    have hcomb := htconv.sum_mem hwts_nonneg hwts_sum hpts_mem
    have hcomb_eq : ∑ j : Option b, wts j • pts j = w := by
      rw [Fintype.sum_option]
      simp only [wts, pts, Option.elim'_none, Option.elim'_some, smul_zero, zero_add]
      exact hw_eq.symm
    rwa [hcomb_eq] at hcomb
  obtain ⟨u₀, hu₀⟩ := hU_ne
  exact ⟨u₀, interior_maximal hU_sub hU_open hu₀⟩

private lemma mem_convexHull_extremePoints_of_notMem_interior
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {t : Set W} (htcomp : IsCompact t) (htconv : Convex ℝ t)
    (hint : (interior t).Nonempty)
    (ih : ∀ {F : Set W}, IsCompact F → Convex ℝ F →
      Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ W →
      F ⊆ convexHull ℝ (F.extremePoints ℝ))
    {p : W} (hp : p ∈ t) (hp_not : p ∉ interior t) :
    p ∈ convexHull ℝ (t.extremePoints ℝ) := by
  obtain ⟨u₀, hu₀⟩ := hint
  obtain ⟨f, hfr⟩ := geometric_hahn_banach_open_point htconv.interior isOpen_interior hp_not
  have hfy_le : ∀ y ∈ t, f y ≤ f p := by
    intro y hy
    by_contra hgt
    push Not at hgt
    let M : ℝ := |f (u₀ - y)| + 1
    have hM_pos : 0 < M := by positivity
    let θ : ℝ := min 1 ((f y - f p) / (2 * M))
    have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have hθ_le : θ ≤ 1 := min_le_left _ _
    have hmem : y + θ • (u₀ - y) ∈ interior t :=
      htconv.add_smul_sub_mem_interior hy hu₀ ⟨hθ_pos, hθ_le⟩
    have hlt := hfr _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hbound : -(f (u₀ - y)) ≤ M := by
      have := neg_le_abs (f (u₀ - y))
      linarith
    have hθ_bound : θ * M ≤ (f y - f p) / 2 := by
      calc
        θ * M ≤ ((f y - f p) / (2 * M)) * M :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
        _ = (f y - f p) / 2 := by field_simp
    have hθ_neg : θ * (-(f (u₀ - y))) ≤ θ * M :=
      mul_le_mul_of_nonneg_left hbound hθ_pos.le
    linarith
  let F : Set W := {y ∈ t | ∀ z ∈ t, f z ≤ f y}
  have hF_eq : F = {y ∈ t | f y = f p} := by
    ext y
    constructor
    · rintro ⟨hy, hmax⟩
      exact ⟨hy, le_antisymm (hfy_le y hy) (hmax p hp)⟩
    · rintro ⟨hy, hfy⟩
      exact ⟨hy, fun z hz => hfy.symm ▸ hfy_le z hz⟩
  have hF_exp : IsExposed ℝ t F := fun _ => ⟨f, rfl⟩
  have hF_comp : IsCompact F := by
    rw [hF_eq]
    exact htcomp.inter_right (isClosed_singleton.preimage f.continuous)
  have hF_conv : Convex ℝ F := by
    rw [hF_eq]
    exact htconv.inter ((convex_singleton (f p)).linear_preimage f.toLinearMap)
  have hpF : p ∈ F := hF_eq.symm ▸ ⟨hp, rfl⟩
  have hspan_le : vectorSpan ℝ F ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [hF_eq] at hy₁ hy₂
    change f (y₁ - y₂) = 0
    rw [map_sub, hy₁.2, hy₂.2, sub_self]
  have hker_lt : LinearMap.ker f.toLinearMap < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h0 : u₀ - p ∈ LinearMap.ker f.toLinearMap := by rw [htop]; trivial
    change f (u₀ - p) = 0 at h0
    rw [map_sub] at h0
    linarith [hfr u₀ hu₀]
  have hfin_lt : Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ W := by
    calc
      Module.finrank ℝ (vectorSpan ℝ F)
        ≤ Module.finrank ℝ (LinearMap.ker f.toLinearMap) := Submodule.finrank_mono hspan_le
      _ < Module.finrank ℝ (⊤ : Submodule ℝ W) := Submodule.finrank_lt_finrank_of_lt hker_lt
      _ = Module.finrank ℝ W := finrank_top ℝ W
  have hp_hull : p ∈ convexHull ℝ (F.extremePoints ℝ) := ih hF_comp hF_conv hfin_lt hpF
  exact convexHull_mono hF_exp.isExtreme.extremePoints_subset_extremePoints hp_hull

private lemma subset_convexHull_extremePoints_aux :
    ∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {s : Set E}, IsCompact s → Convex ℝ s → Module.finrank ℝ (vectorSpan ℝ s) ≤ d →
      s ⊆ convexHull ℝ (s.extremePoints ℝ) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro E _ _ _ s hscomp hsconv hdim x hx
    by_cases h0 : Module.finrank ℝ (vectorSpan ℝ s) = 0
    · have hbot : vectorSpan ℝ s = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hsub : ∀ y ∈ s, y = x := by
        intro y hy
        have hmem : y - x ∈ vectorSpan ℝ s := vsub_mem_vectorSpan ℝ hy hx
        rw [hbot, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem
      have hx_ext : x ∈ s.extremePoints ℝ := by
        refine ⟨hx, fun y hy z hz hseg => ?_⟩
        rw [hsub y hy, hsub z hz] at *
      exact subset_convexHull ℝ _ hx_ext
    · have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ s) := Nat.pos_of_ne_zero h0
      let s' : Set E := (· - x) '' s
      let W : Submodule ℝ E := Submodule.span ℝ s'
      have hW_eq : W = vectorSpan ℝ s := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨y, hy, rfl⟩
          exact vsub_mem_vectorSpan ℝ hy hx
        · rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨y, hy, z, hz, rfl⟩
          have hy' : y - x ∈ W := Submodule.subset_span ⟨y, hy, rfl⟩
          have hz' : z - x ∈ W := Submodule.subset_span ⟨z, hz, rfl⟩
          change y - z ∈ W
          have hsub : (y - x) - (z - x) = y - z := by abel
          rw [← hsub]
          exact W.sub_mem hy' hz'
      have hW_dim : Module.finrank ℝ W = Module.finrank ℝ (vectorSpan ℝ s) := by rw [hW_eq]
      let t : Set W := ((↑) : W → E) ⁻¹' s'
      have hs'_comp : IsCompact s' := hscomp.image (continuous_id.sub continuous_const)
      have hs'_conv : Convex ℝ s' := by
        have haff : s' = (AffineMap.id ℝ E - AffineMap.const ℝ E x) '' s := by
          ext y; simp [s']
        rw [haff]
        exact hsconv.affine_image _
      have ht_comp : IsCompact t := by
        have hclosed : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
        have hemb : Topology.IsClosedEmbedding ((↑) : W → E) :=
          ⟨Topology.IsEmbedding.subtypeVal, by simpa using hclosed⟩
        exact hemb.isCompact_preimage hs'_comp
      have ht_conv : Convex ℝ t := hs'_conv.linear_preimage W.subtype
      have h0t : (0 : W) ∈ t := ⟨x, hx, sub_self x⟩
      have ht_span : Submodule.span ℝ t = ⊤ := by
        rw [eq_top_iff]
        intro w _
        have hw : (w : E) ∈ Submodule.span ℝ s' := w.2
        have himg : ⇑W.subtype '' t = s' := by
          ext y
          constructor
          · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz
          · intro hy
            exact ⟨⟨y, Submodule.subset_span hy⟩, hy, rfl⟩
        have hmap : Submodule.map W.subtype (Submodule.span ℝ t) = Submodule.span ℝ s' := by
          rw [Submodule.map_span, himg]
        have hmem : (w : E) ∈ Submodule.map W.subtype (Submodule.span ℝ t) := by
          rw [hmap]; exact hw
        rcases hmem with ⟨u, hu, huw⟩
        have : u = w := Subtype.ext huw
        rwa [← this]
      have hint : (interior t).Nonempty := interior_nonempty_of_span_eq_top ht_conv h0t ht_span
      have hW_nontriv : Nontrivial W := by
        have : 0 < Module.finrank ℝ W := by omega
        exact Module.nontrivial_of_finrank_pos this
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      let I : Set ℝ := {c : ℝ | c • v ∈ t}
      have h0I : (0 : ℝ) ∈ I := by simp [I, h0t]
      have hI_closed : IsClosed I :=
        ht_comp.isClosed.preimage (continuous_id.smul continuous_const)
      have hI_bdd : Bornology.IsBounded I := by
        obtain ⟨R, hR⟩ := ht_comp.isBounded.subset_closedBall (0 : W)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
        refine ⟨R / ‖v‖, fun c hc => ?_⟩
        have hcv : ‖c • v‖ ≤ R := by
          have := hR hc
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        rw [norm_smul, Real.norm_eq_abs] at hcv
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hle : |c| ≤ R / ‖v‖ := (le_div_iff₀ hv_pos).mpr hcv
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hle
      have hI_comp : IsCompact I := Metric.isCompact_of_isClosed_isBounded hI_closed hI_bdd
      let a : ℝ := sInf I
      let b₀ : ℝ := sSup I
      have haI : a ∈ I := hI_comp.sInf_mem ⟨0, h0I⟩
      have hbI : b₀ ∈ I := hI_comp.sSup_mem ⟨0, h0I⟩
      have ha_le : a ≤ 0 := csInf_le hI_comp.bddBelow h0I
      have hb_ge : 0 ≤ b₀ := le_csSup hI_comp.bddAbove h0I
      have ha_not : a • v ∉ interior t := by
        intro ha_int
        have hopen : IsOpen ((fun c : ℝ => c • v) ⁻¹' interior t) :=
          isOpen_interior.preimage (continuous_id.smul continuous_const)
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen a ha_int
        have hmem : a - ε / 2 ∈ Metric.ball a ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε_pos)]
          linarith
        have hI_mem : a - ε / 2 ∈ I := interior_subset (s := t) (hball hmem)
        linarith [csInf_le hI_comp.bddBelow hI_mem]
      have hb_not : b₀ • v ∉ interior t := by
        intro hb_int
        have hopen : IsOpen ((fun c : ℝ => c • v) ⁻¹' interior t) :=
          isOpen_interior.preimage (continuous_id.smul continuous_const)
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen b₀ hb_int
        have hmem : b₀ + ε / 2 ∈ Metric.ball b₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          simp only [add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
          linarith
        have hI_mem : b₀ + ε / 2 ∈ I := interior_subset (s := t) (hball hmem)
        linarith [le_csSup hI_comp.bddAbove hI_mem]
      have hih_W : ∀ {F : Set W}, IsCompact F → Convex ℝ F →
          Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ W →
          F ⊆ convexHull ℝ (F.extremePoints ℝ) := fun {F} hFc hFv hFd =>
        ih (Module.finrank ℝ (vectorSpan ℝ F)) (by omega) hFc hFv le_rfl
      have hp_hull : a • v ∈ convexHull ℝ (t.extremePoints ℝ) :=
        mem_convexHull_extremePoints_of_notMem_interior ht_comp ht_conv hint hih_W haI ha_not
      have hq_hull : b₀ • v ∈ convexHull ℝ (t.extremePoints ℝ) :=
        mem_convexHull_extremePoints_of_notMem_interior ht_comp ht_conv hint hih_W hbI hb_not
      have h0_hull : (0 : W) ∈ convexHull ℝ (t.extremePoints ℝ) := by
        by_cases ha0 : a = 0
        · simpa [ha0] using hp_hull
        · have ha_lt : a < 0 := lt_of_le_of_ne ha_le ha0
          have hden : 0 < b₀ - a := by linarith
          have hmem := (convex_convexHull ℝ (t.extremePoints ℝ)) hp_hull hq_hull
            (a := b₀ / (b₀ - a)) (b := -a / (b₀ - a))
            (div_nonneg hb_ge hden.le) (div_nonneg (by linarith) hden.le)
            (by field_simp; ring)
          have hzero : (b₀ / (b₀ - a)) • (a • v) + (-a / (b₀ - a)) • (b₀ • v) = 0 := by
            rw [smul_smul, smul_smul, ← add_smul]
            have hc : b₀ / (b₀ - a) * a + -a / (b₀ - a) * b₀ = 0 := by field_simp; ring
            rw [hc, zero_smul]
          rwa [hzero] at hmem
      let φ : W →ᵃ[ℝ] E :=
        { toFun := fun w => (w : E) + x
          linear := W.subtype
          map_vadd' := fun w₁ w₂ => by simp [vadd_eq_add, add_comm, add_left_comm] }
      have hφ_img : φ '' t = s := by
        ext y
        constructor
        · rintro ⟨w, ⟨z, hz, hzw⟩, rfl⟩
          have hzw' : z - x = (w : E) := hzw
          have hadd : (w : E) + x = z := by rw [← hzw', sub_add_cancel]
          simpa [φ, hadd] using hz
        · intro hy
          have hmem : y - x ∈ W := Submodule.subset_span ⟨y, hy, rfl⟩
          refine ⟨⟨y - x, hmem⟩, ⟨y, hy, rfl⟩, ?_⟩
          simp [φ]
      have hφ_ext : φ '' (t.extremePoints ℝ) ⊆ s.extremePoints ℝ := by
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨hφ_img ▸ mem_image_of_mem φ hw.1, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
        rw [← hφ_img] at hy₁ hy₂
        rcases hy₁ with ⟨w₁, hw₁, rfl⟩
        rcases hy₂ with ⟨w₂, hw₂, rfl⟩
        have hseg' : w ∈ openSegment ℝ w₁ w₂ := by
          rcases hseg with ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩
          refine ⟨c₁, c₂, hc₁, hc₂, hc12, ?_⟩
          apply Subtype.ext
          have hcomb' : c₁ • ((w₁ : E) + x) + c₂ • ((w₂ : E) + x) = (w : E) + x := hcomb
          have hx_comb : c₁ • x + c₂ • x = x := by rw [← add_smul, hc12, one_smul]
          have h1 : c₁ • (w₁ : E) + c₂ • (w₂ : E) + (c₁ • x + c₂ • x) = (w : E) + x := by
            calc
              c₁ • (w₁ : E) + c₂ • (w₂ : E) + (c₁ • x + c₂ • x)
                = c₁ • ((w₁ : E) + x) + c₂ • ((w₂ : E) + x) := by
                  simp only [smul_add]; abel
              _ = (w : E) + x := hcomb'
          rw [hx_comb] at h1
          simpa using add_right_cancel h1
        exact congrArg φ (hw.2 hw₁ hw₂ hseg')
      have hx_img : x ∈ φ '' convexHull ℝ (t.extremePoints ℝ) :=
        ⟨0, h0_hull, by simp [φ]⟩
      rw [φ.image_convexHull] at hx_img
      exact convexHull_mono hφ_ext hx_img

@[expose] public section

/-- **Minkowski–Carathéodory theorem.** Every point `x` of a compact convex subset `s` of a
finite-dimensional real normed space `E` lies in the convex hull of a finite set of at most
`Module.finrank ℝ E + 1` extreme points of `s`. -/
public theorem mem_convexHull_finset_extremePoints_of_mem_compact_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E}
    (hscomp : IsCompact s)
    (hsconv : Convex ℝ s)
    (hx : x ∈ s) :
    ∃ t : Finset E,
      (↑t : Set E) ⊆ s.extremePoints ℝ ∧
      t.card ≤ Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (↑t : Set E) := by
  have hx_hull : x ∈ convexHull ℝ (s.extremePoints ℝ) :=
    subset_convexHull_extremePoints_aux (Module.finrank ℝ (vectorSpan ℝ s)) hscomp hsconv le_rfl hx
  rw [convexHull_eq_union] at hx_hull
  simp only [mem_iUnion, exists_prop] at hx_hull
  obtain ⟨t, hts, hind, hxt⟩ := hx_hull
  have hcard : t.card ≤ Module.finrank ℝ E + 1 := by
    have h1 : t.card ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 := by
      simpa [Fintype.card_coe] using hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    omega
  exact ⟨t, hts, hcard, hxt⟩

end

end MathlibExt.Geometry.MinkowskiCaratheodory
