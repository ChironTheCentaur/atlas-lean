/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

/-!
# Lens data on a sphere extends to a larger sphere where the metrics agree (V7 data lemma)

Let `g₁, g₂` agree, with their derivative fields, on the shell `R ≤ ‖x‖ ≤ R'`, and suppose they
have the same lens data on `S_R` (`SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R`). Then they have the same
lens data on `S_{R'}`, provided the spheres `S_s`, `R < s ≤ R'`, are strictly convex for `g₁`
(`ShellsConvex`).

The proof. A `g₁` geodesic `γ` with both ends on `S_{R'}` meets the closed ball `B_R` in one
interval or not at all: if it left `B_R` and came back, `‖γ‖²` would have an interior maximum
above `R`, where its first derivative vanishes and its second is positive
(`norm_le_of_ends`). If `γ` never enters the open ball, it is a `g₂` geodesic
itself, since the metrics agree where it runs. Otherwise its middle piece runs between two points
of `S_R`; the data on `S_R` give a `g₂` geodesic with the same ends and end velocities, and gluing
it in (`hasDerivWithinAt_glue`) gives a `g₂` geodesic with the ends of `γ`. At the junctions the
accelerations agree, because both solve the same geodesic equation there and `g₁` is
nondegenerate on `S_R`.

## Main results

* `ShellsConvex`: strict convexity of `‖γ‖²` at its critical points in `R < ‖x‖ ≤ R'`.
* `sameShellLensData_extend_of_convex`: the general statement, for any `g₁`.
* `shellsConvex_of_bounds`, `nondeg_of_bounds`: both hypotheses follow from #1579's
  `CollarMetricBounds` and the convexity inequality `3 / (2 c₀) M R' < 1` on the large shell.
* `deriv_eq_of_conformal`: for `g₂ = e^{2f} g₁` with `f` of class `C¹` vanishing on `‖z‖ ≥ R`,
  the derivative fields agree on `R ≤ ‖x‖ ≤ R'`.
* `sameShellLensData_extend : SameShellLensDataExtendStatement`: the form `V7` uses.

The Euclidean instances of the hypotheses are in the test file.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1-95.
-/

@[expose] public section

open Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D convexConst koszul_bound uniqueDiff_ball)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellLensDataExtend3D

/-! ## One-variable facts -/

/-- If `f' = φ`, and `φ` vanishes at `u` with positive derivative, then `f` exceeds `f u` just
after `u`. -/
lemma exists_gt_of_deriv_zero {f φ : ℝ → ℝ} {φ' a b u : ℝ}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (φ t) t) (hfc : ContinuousOn f (Icc a b))
    (hφ : HasDerivAt φ φ' u) (h0 : φ u = 0) (hpos : 0 < φ') (hu : u ∈ Ioo a b) :
    ∃ y ∈ Ioo u b, f u < f y := by
  have ht : Tendsto (slope φ u) (𝓝[>] u) (𝓝 φ') :=
    hφ.tendsto_slope.mono_left (nhdsGT_le_nhdsNE u)
  have hb : ∀ᶠ y in 𝓝[>] u, y < b :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hu.2) fun y hy => hy.2
  have hev : ∀ᶠ y in 𝓝[>] u, 0 < slope φ u y ∧ y < b :=
    (ht.eventually (eventually_gt_nhds hpos)).and hb
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hc' : u < c := hc
  have hy : (u + c) / 2 ∈ Ioo u c := ⟨by linarith, by linarith⟩
  have hyb : (u + c) / 2 < b := (hsub hy).2
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f φ hy.1
    (hfc.mono (Icc_subset_Icc hu.1.le hyb.le))
    (fun x hx => hf x ⟨hu.1.trans hx.1, hx.2.trans hyb⟩)
  have hξpos : 0 < φ ξ := pos_of_slope_pos hξ.1 (hsub ⟨hξ.1, hξ.2.trans hy.2⟩).1 h0
  refine ⟨(u + c) / 2, ⟨hy.1, hyb⟩, ?_⟩
  rw [hξeq] at hξpos
  have := (div_pos_iff_of_pos_right (sub_pos.2 hy.1)).1 hξpos
  linarith

/-- A derivative on a closed piece, from a function that agrees with `F` there. -/
lemma hasDerivWithinAt_piece {F G F' : ℝ → E3} {P : Set ℝ} (hP : IsClosed P) (hEq : EqOn F G P)
    (hD : ∀ t ∈ P, HasDerivWithinAt G (F' t) P t) (t : ℝ) : HasDerivWithinAt F (F' t) P t := by
  by_cases ht : t ∈ P
  · exact (hD t ht).congr_of_mem (fun s hs => hEq hs) ht
  · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hP.closure_eq])

/-- Gluing: `F` equals `v` on `[t₁, t₂]` and `u` off `(t₁, t₂)`, and likewise for the
derivatives; then `F' ` is the derivative of `F` on `[a, b]`. -/
lemma hasDerivWithinAt_glue {a t₁ t₂ b : ℝ} (ha : a ≤ t₁) (h12 : t₁ ≤ t₂) (hb : t₂ ≤ b)
    {u u' v v' F F' : ℝ → E3}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt v (v' t) (Icc t₁ t₂) t)
    (hF : ∀ s ∈ Icc t₁ t₂, F s = v s ∧ F' s = v' s)
    (hFo : ∀ s, s ∉ Ioo t₁ t₂ → F s = u s ∧ F' s = u' s) :
    ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t := by
  intro t _
  have hU : Icc a b = Icc a t₁ ∪ Icc t₁ t₂ ∪ Icc t₂ b := by
    rw [Icc_union_Icc_eq_Icc ha h12, Icc_union_Icc_eq_Icc (ha.trans h12) hb]
  have h1 : HasDerivWithinAt F (F' t) (Icc a t₁) t := by
    have hsb : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (h12.trans hb)
    have hn : ∀ s ∈ Icc a t₁, s ∉ Ioo t₁ t₂ := fun s hs hs' => absurd hs.2 (not_le.2 hs'.1)
    refine hasDerivWithinAt_piece isClosed_Icc (fun s hs => (hFo s (hn s hs)).1)
      (fun s hs => ?_) t
    rw [(hFo s (hn s hs)).2]
    exact (hu s (hsb hs)).mono hsb
  have h2 : HasDerivWithinAt F (F' t) (Icc t₁ t₂) t := by
    refine hasDerivWithinAt_piece isClosed_Icc (fun s hs => (hF s hs).1) (fun s hs => ?_) t
    rw [(hF s hs).2]
    exact hv s hs
  have h3 : HasDerivWithinAt F (F' t) (Icc t₂ b) t := by
    have hsb : Icc t₂ b ⊆ Icc a b := Icc_subset_Icc (ha.trans h12) le_rfl
    have hn : ∀ s ∈ Icc t₂ b, s ∉ Ioo t₁ t₂ := fun s hs hs' => absurd hs.1 (not_le.2 hs'.2)
    refine hasDerivWithinAt_piece isClosed_Icc (fun s hs => (hFo s (hn s hs)).1)
      (fun s hs => ?_) t
    rw [(hFo s (hn s hs)).2]
    exact (hu s (hsb hs)).mono hsb
  rw [hU]
  exact (h1.union h2).union h3

/-- The first and last times at which a continuous function from `R'` at both ends of `[-T, T]`
down to below `R` is `≤ R`. Outside them it is `> R`. -/
lemma exists_entry_exit {φ : ℝ → ℝ} {T R R' t₀ : ℝ} (hc : ContinuousOn φ (Icc (-T) T))
    (hm : φ (-T) = R') (hp : φ T = R') (hRR' : R < R') (ht₀ : t₀ ∈ Icc (-T) T)
    (hlt : φ t₀ < R) :
    ∃ t₁ t₂, -T < t₁ ∧ t₁ < t₂ ∧ t₂ < T ∧ φ t₁ = R ∧ φ t₂ = R ∧
      ∀ t ∈ Icc (-T) T, (t < t₁ ∨ t₂ < t) → R < φ t := by
  set S := Icc (-T) T ∩ φ ⁻¹' Iic R with hS
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSk : IsCompact S := isCompact_Icc.of_isClosed_subset hSc inter_subset_left
  have h₀S : t₀ ∈ S := ⟨ht₀, hlt.le⟩
  have hSne : S.Nonempty := ⟨t₀, h₀S⟩
  have h₁S : sInf S ∈ S := hSk.sInf_mem hSne
  have h₂S : sSup S ∈ S := hSk.sSup_mem hSne
  have h10 : sInf S ≤ t₀ := csInf_le hSk.bddBelow h₀S
  have h02 : t₀ ≤ sSup S := le_csSup hSk.bddAbove h₀S
  have hle₁ : φ (sInf S) ≤ R := h₁S.2
  have hle₂ : φ (sSup S) ≤ R := h₂S.2
  have hT1 : -T < sInf S := by
    rcases h₁S.1.1.eq_or_lt with h' | h'
    · rw [← h', hm] at hle₁; linarith
    · exact h'
  have hT2 : sSup S < T := by
    rcases h₂S.1.2.eq_or_lt with h' | h'
    · rw [h', hp] at hle₂; linarith
    · exact h'
  have hout : ∀ t ∈ Icc (-T) T, (t < sInf S ∨ sSup S < t) → R < φ t := by
    intro t ht h'
    by_contra hcon
    have htS : t ∈ S := ⟨ht, not_lt.1 hcon⟩
    rcases h' with h' | h'
    · exact absurd (csInf_le hSk.bddBelow htS) (not_le.2 h')
    · exact absurd (le_csSup hSk.bddAbove htS) (not_le.2 h')
  have hCl : IsClosed (Icc (-T) T ∩ φ ⁻¹' Ici R) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hge₁ : R ≤ φ (sInf S) := by
    have hsub : Ico (-T) (sInf S) ⊆ Icc (-T) T ∩ φ ⁻¹' Ici R := fun t ht =>
      ⟨⟨ht.1, ht.2.le.trans h₁S.1.2⟩, (hout t ⟨ht.1, ht.2.le.trans h₁S.1.2⟩ (Or.inl ht.2)).le⟩
    have h' := hCl.closure_subset_iff.2 hsub
    rw [closure_Ico hT1.ne] at h'
    exact (h' ⟨hT1.le, le_rfl⟩).2
  have hge₂ : R ≤ φ (sSup S) := by
    have hsub : Ioc (sSup S) T ⊆ Icc (-T) T ∩ φ ⁻¹' Ici R := fun t ht =>
      ⟨⟨h₂S.1.1.trans ht.1.le, ht.2⟩, (hout t ⟨h₂S.1.1.trans ht.1.le, ht.2⟩ (Or.inr ht.1)).le⟩
    have h' := hCl.closure_subset_iff.2 hsub
    rw [closure_Ioc hT2.ne] at h'
    exact (h' ⟨le_rfl, hT2.le⟩).2
  have he₁ : φ (sInf S) = R := le_antisymm hle₁ hge₁
  have he₂ : φ (sSup S) = R := le_antisymm hle₂ hge₂
  have h1lt : sInf S < t₀ := lt_of_le_of_ne h10 fun h' => by rw [h'] at he₁; linarith
  have h2lt : t₀ < sSup S := lt_of_le_of_ne h02 fun h' => by rw [← h'] at he₂; linarith
  exact ⟨sInf S, sSup S, hT1, h1lt.trans h2lt, hT2, he₁, he₂, hout⟩

/-! ## Convexity of the spheres beyond `S_R` -/

/-- The spheres `S_s`, `R < s ≤ R'`, are strictly convex for `g`: at a point of the shell where a
unit `g`-geodesic with velocity `v` and acceleration `a` is tangent to its sphere, the second
derivative `‖v‖² + ⟪x, a⟫` of `‖γ‖² / 2` is positive. -/
def ShellsConvex (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (R R' : ℝ) : Prop :=
  ∀ x : E3, R < ‖x‖ → ‖x‖ ≤ R' → ∀ v a : E3, inner ℝ x v = 0 → g x v v = 1 →
    (∀ w, g x a w + koszulForm Dg x v w = 0) → 0 < ‖v‖ ^ 2 + inner ℝ x a

section Geodesics

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R R' a b : ℝ}

/-- Between two times at which a geodesic of the large shell is in `B_R`, it stays in `B_R`. -/
lemma norm_le_of_ends (hconv : ShellsConvex g Dg R R')
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R' a b) {s₁ s₂ t : ℝ} (hs₁ : a ≤ s₁) (hs₂ : s₂ ≤ b)
    (h₁ : ‖γ s₁‖ ≤ R) (h₂ : ‖γ s₂‖ ≤ R) (ht : t ∈ Icc s₁ s₂) : ‖γ t‖ ≤ R := by
  by_contra hcon
  push Not at hcon
  have hR : 0 ≤ R := (norm_nonneg _).trans h₁
  have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc hs₁ hs₂
  have hcont : ContinuousOn (fun t => ‖γ t‖ ^ 2) (Icc s₁ s₂) :=
    ((HasDerivWithinAt.continuousOn h.hasDeriv_γ).mono hsub).norm.pow 2
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hcont
  have hut : ‖γ t‖ ^ 2 ≤ ‖γ u‖ ^ 2 := hmax ht
  have hRu : R < ‖γ u‖ := by
    by_contra h'
    push Not at h'
    have e1 : ‖γ u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
    have e2 : R ^ 2 < ‖γ t‖ ^ 2 := pow_lt_pow_left₀ hcon hR (by norm_num)
    linarith
  have hu₁ : s₁ < u := by
    rcases hu.1.eq_or_lt with h' | h'
    · rw [← h'] at hRu; linarith
    · exact h'
  have hu₂ : u < s₂ := by
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h'] at hRu; linarith
    · exact h'
  have hab : u ∈ Ioo a b := ⟨hs₁.trans_lt hu₁, hu₂.trans_le hs₂⟩
  have hu' : u ∈ Icc a b := Ioo_subset_Icc_self hab
  have hγd : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s := fun s hs =>
    (h.hasDeriv_γ s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hφ : HasDerivAt (fun s => inner ℝ (γ s) (γ' s))
      (‖γ' u‖ ^ 2 + inner ℝ (γ u) (γ'' u)) u :=
    (h.hasDeriv_inner hu').hasDerivAt (Icc_mem_nhds hab.1 hab.2)
  have hf : ∀ s ∈ Ioo s₁ s₂, HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ s) (γ' s)) s :=
    fun s hs => (hγd s ⟨hs₁.trans_lt hs.1, hs.2.trans_le hs₂⟩).norm_sq
  have h0 : 2 * inner ℝ (γ u) (γ' u) = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hu₁ hu₂)).hasDerivAt_eq_zero (hf u ⟨hu₁, hu₂⟩)
  have hpos := hconv (γ u) hRu (h.in_shell u hu').2 (γ' u) (γ'' u) (by linarith) (h.unit u hu')
    (h.ode u hu')
  obtain ⟨y, hy, hlt⟩ := exists_gt_of_deriv_zero (φ := fun s => 2 * inner ℝ (γ s) (γ' s)) hf
    hcont (hφ.const_mul 2) h0 (by linarith) ⟨hu₁, hu₂⟩
  have hyu : ‖γ y‖ ^ 2 ≤ ‖γ u‖ ^ 2 := hmax ⟨hu₁.le.trans hy.1.le, hy.2.le⟩
  exact absurd hyu (not_le.2 hlt)

end Geodesics

/-! ## The extension -/

/-- **V7 data lemma, general form.** Lens data on `S_R` give lens data on `S_{R'}` when the
metrics and their derivative fields agree on `R ≤ ‖x‖ ≤ R'`, the spheres between are strictly
convex for `g₁`, and `g₁` is nondegenerate on `S_R`. -/
theorem sameShellLensData_extend_of_convex {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' : ℝ} (hRR' : R < R')
    (hg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → g₂ x = g₁ x)
    (hDg : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → Dg₂ x = Dg₁ x)
    (hconv : ShellsConvex g₁ Dg₁ R R')
    (hnd : ∀ x : E3, ‖x‖ = R → ∀ a : E3, (∀ w, g₁ x a w = 0) → a = 0)
    (h : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R' := by
  intro γ γ' γ'' T hγ hm hp
  have hT := hγ.hτ
  have hG := ofUnit hγ
  have hodeT : ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → ∀ v a w : E3,
      g₂ x a w + koszulForm Dg₂ x v w = g₁ x a w + koszulForm Dg₁ x v w := by
    intro x h1 h2 v a w
    simp only [koszulForm, hg x h1 h2, hDg x h1 h2]
  by_cases hin : ∃ t ∈ Icc (-T) T, ‖γ t‖ < R
  swap
  · -- `γ` never enters the open ball: it is a `g₂` geodesic itself
    push Not at hin
    refine ⟨γ, γ', γ'', ⟨hT, hγ.in_shell, hγ.hasDeriv_γ, hγ.hasDeriv_γ', fun t ht w => ?_,
      fun t ht => ?_⟩, rfl, rfl, rfl, rfl⟩
    · rw [hodeT _ (hin t ht) (hγ.in_shell t ht).2]
      exact hγ.ode t ht w
    · rw [hg _ (hin t ht) (hγ.in_shell t ht).2]
      exact hγ.unit t ht
  obtain ⟨t₀, ht₀, hlt₀⟩ := hin
  have hcont : ContinuousOn (fun t => ‖γ t‖) (Icc (-T) T) :=
    (HasDerivWithinAt.continuousOn hγ.hasDeriv_γ).norm
  obtain ⟨t₁, t₂, hT1, h12, hT2, hn1, hn2, hout⟩ :=
    exists_entry_exit hcont hm hp hRR' ht₀ hlt₀
  have hI1 : t₁ ∈ Icc (-T) T := ⟨hT1.le, (h12.trans hT2).le⟩
  have hI2 : t₂ ∈ Icc (-T) T := ⟨(hT1.trans h12).le, hT2.le⟩
  -- the middle piece is a geodesic of the small shell
  have hmid : ∀ t ∈ Icc t₁ t₂, ‖γ t‖ ≤ R := fun t ht =>
    norm_le_of_ends hconv hG hT1.le hT2.le hn1.le hn2.le ht
  have hGm : ShellGeodesicOn g₁ Dg₁ γ γ' γ'' r₀ R t₁ t₂ := by
    have h' := hG.mono hT1.le hT2.le
    exact ⟨fun t ht => ⟨(h'.in_shell t ht).1, hmid t ht⟩, h'.hasDeriv_γ, h'.hasDeriv_γ',
      h'.ode, h'.unit⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (t₁ + t₂) / 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = (t₂ - t₁) / 2 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτd]; linarith
  have hc1 : -τ + c = t₁ := by rw [hτd, hc]; ring
  have hc2 : τ + c = t₂ := by rw [hτd, hc]; ring
  have hs1 : t₁ + -c = -τ := by linarith
  have hs2 : t₂ + -c = τ := by linarith
  have hsh := (hGm.shift c hc1 hc2).toUnit hτ
  obtain ⟨η, η', η'', hη, e1, e1', e2, e2'⟩ :=
    h _ _ _ τ hsh (by simp only [hc1, hn1]) (by simp only [hc2, hn2])
  simp only [hc1, hc2] at e1 e1' e2 e2'
  have hηs := (ofUnit hη).shift (-c) hs1 hs2
  -- the accelerations agree at the junctions
  have hjunc : ∀ s σ, s ∈ Icc (-T) T → ‖γ s‖ = R → σ ∈ Icc (-τ) τ → γ s = η σ →
      γ' s = η' σ → η'' σ = γ'' s := by
    intro s σ hs hsR hσ ex ev
    have hA := hη.ode σ hσ
    have hB := hγ.ode s hs
    rw [← ex, ← ev] at hA
    have key : ∀ w, g₁ (γ s) (η'' σ - γ'' s) w = 0 := by
      intro w
      have h1 := hA w
      rw [hodeT _ hsR.ge (by rw [hsR]; exact hRR'.le)] at h1
      rw [map_sub, sub_apply]
      linarith [hB w]
    exact sub_eq_zero.1 (hnd _ hsR _ key)
  have dd1 := hjunc t₁ (-τ) hI1 hn1 ⟨le_rfl, by linarith⟩ e1 e1'
  have dd2 := hjunc t₂ τ hI2 hn2 ⟨by linarith, le_rfl⟩ e2 e2'
  -- the glued curve
  obtain ⟨F, hF⟩ : ∃ F : ℝ → E3, F = fun t => if t ∈ Icc t₁ t₂ then η (t + -c) else γ t :=
    ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → E3,
      F' = fun t => if t ∈ Icc t₁ t₂ then η' (t + -c) else γ' t := ⟨_, rfl⟩
  obtain ⟨F'', hF''⟩ : ∃ F'' : ℝ → E3,
      F'' = fun t => if t ∈ Icc t₁ t₂ then η'' (t + -c) else γ'' t := ⟨_, rfl⟩
  have hin' : ∀ s ∈ Icc t₁ t₂, (F s = η (s + -c) ∧ F' s = η' (s + -c)) ∧
      F'' s = η'' (s + -c) := fun s hs => by
    simp only [hF, hF', hF'', hs, ↓reduceIte, and_self]
  have hout' : ∀ s, s ∉ Ioo t₁ t₂ → (F s = γ s ∧ F' s = γ' s) ∧ F'' s = γ'' s := by
    intro s hs'
    by_cases hs : s ∈ Icc t₁ t₂
    · have hst : s = t₁ ∨ s = t₂ := by
        by_contra hne
        push Not at hne
        exact hs' ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩
      simp only [hF, hF', hF'', hs, ↓reduceIte]
      rcases hst with rfl | rfl
      · rw [hs1]; exact ⟨⟨e1.symm, e1'.symm⟩, dd1⟩
      · rw [hs2]; exact ⟨⟨e2.symm, e2'.symm⟩, dd2⟩
    · simp only [hF, hF', hF'', hs, ↓reduceIte, and_self]
  have hoff : ∀ t ∈ Icc (-T) T, t ∉ Icc t₁ t₂ → R < ‖γ t‖ := by
    intro t ht hn
    refine hout t ht ?_
    by_contra hcon
    push Not at hcon
    exact hn ⟨hcon.1, hcon.2⟩
  have hnT : -T ∉ Icc t₁ t₂ := fun h' => absurd h'.1 (not_le.2 hT1)
  have hpT : T ∉ Icc t₁ t₂ := fun h' => absurd h'.2 (not_le.2 hT2)
  refine ⟨F, F', F'', ⟨hT, fun t ht => ?_, ?_, ?_, fun t ht w => ?_, fun t ht => ?_⟩, ?_, ?_, ?_,
    ?_⟩
  · by_cases hs : t ∈ Icc t₁ t₂
    · rw [(hin' t hs).1.1]
      exact ⟨(hηs.in_shell t hs).1, (hηs.in_shell t hs).2.trans hRR'.le⟩
    · rw [(hout' t fun h' => hs (Ioo_subset_Icc_self h')).1.1]
      exact hγ.in_shell t ht
  · exact hasDerivWithinAt_glue hT1.le h12.le hT2.le hγ.hasDeriv_γ hηs.hasDeriv_γ
      (fun s hs => (hin' s hs).1) (fun s hs => (hout' s hs).1)
  · exact hasDerivWithinAt_glue hT1.le h12.le hT2.le hγ.hasDeriv_γ' hηs.hasDeriv_γ'
      (fun s hs => ⟨(hin' s hs).1.2, (hin' s hs).2⟩)
      (fun s hs => ⟨(hout' s hs).1.2, (hout' s hs).2⟩)
  · by_cases hs : t ∈ Icc t₁ t₂
    · obtain ⟨⟨e, e'⟩, e''⟩ := hin' t hs
      rw [e, e', e'']
      exact hηs.ode t hs w
    · obtain ⟨⟨e, e'⟩, e''⟩ := hout' t fun h' => hs (Ioo_subset_Icc_self h')
      rw [e, e', e'', hodeT _ (hoff t ht hs).le (hγ.in_shell t ht).2]
      exact hγ.ode t ht w
  · by_cases hs : t ∈ Icc t₁ t₂
    · obtain ⟨⟨e, e'⟩, _⟩ := hin' t hs
      rw [e, e']
      exact hηs.unit t hs
    · obtain ⟨⟨e, e'⟩, _⟩ := hout' t fun h' => hs (Ioo_subset_Icc_self h')
      rw [e, e', hg _ (hoff t ht hs).le (hγ.in_shell t ht).2]
      exact hγ.unit t ht
  · exact ((hout' (-T) fun h' => hnT (Ioo_subset_Icc_self h')).1.1).symm
  · exact ((hout' (-T) fun h' => hnT (Ioo_subset_Icc_self h')).1.2).symm
  · exact ((hout' T fun h' => hpT (Ioo_subset_Icc_self h')).1.1).symm
  · exact ((hout' T fun h' => hpT (Ioo_subset_Icc_self h')).1.2).symm

/-! ## The hypotheses from #1579's bounds -/

section Bounds

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R R' c₀ C M : ℝ}

/-- The first basis vector is a unit vector. -/
lemma norm_single_zero : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp

/-- The unit vector `e₀` scaled to length `r ≥ 0`. -/
lemma norm_smul_single {r : ℝ} (hr : 0 ≤ r) :
    ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = r := by
  rw [norm_smul, norm_single_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

/-- The upper constant of the bounds is at least the lower one. -/
lemma upper_pos_of_bounds (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R' c₀ C M)
    (hr : r₀ ≤ R') (hR' : 0 ≤ R') : 0 < C := by
  set e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hx : R' • e ∈ outerShell3D r₀ R' := ⟨by rw [norm_smul_single hR']; exact hr,
    by rw [norm_smul_single hR']⟩
  have h1 := hg.lower _ hx e
  have h2 := hg.upper _ hx e
  rw [norm_single_zero] at h1 h2
  nlinarith

/-- The derivative bound of the bounds is nonnegative. -/
lemma deriv_nonneg_of_bounds (hg : CollarMetricBounds g Dg r₀ R' c₀ C M)
    (hr : r₀ ≤ R') (hR' : 0 ≤ R') : 0 ≤ M := by
  set e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hx : R' • e ∈ outerShell3D r₀ R' := ⟨by rw [norm_smul_single hR']; exact hr,
    by rw [norm_smul_single hR']⟩
  have h1 := hg.deriv_bd _ hx e e e
  rw [norm_single_zero] at h1
  linarith [abs_nonneg (Dg (R' • e) e e e)]

/-- The pointwise form of #1579's `IsUnitShellGeodesic3D.second_deriv_ge`. -/
lemma convexConst_le_of_bounds (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hg : CollarMetricBounds g Dg r₀ R' c₀ C M) {x v a : E3}
    (hx : x ∈ outerShell3D r₀ R') (hv : g x v v = 1)
    (ha : ∀ w, g x a w + koszulForm Dg x v w = 0) :
    convexConst c₀ C M R' ≤ ‖v‖ ^ 2 + inner ℝ x a := by
  have h1 := hg.lower _ hx a
  have h2 := ha a
  have h3 := koszul_bound (hg.deriv_bd _ hx) v a
  have h4 : ‖a‖ ≤ 3 / (2 * c₀) * M * ‖v‖ ^ 2 := by
    have h5 : c₀ * ‖a‖ ^ 2 ≤ 3 / 2 * M * ‖v‖ ^ 2 * ‖a‖ := by
      linarith [(abs_le.1 h3).1]
    have h6 : 3 / (2 * c₀) * M * ‖v‖ ^ 2 = 3 / 2 * M * ‖v‖ ^ 2 / c₀ := by field_simp
    rw [h6, le_div_iff₀ hc₀]
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · nlinarith
  have h5 : 1 / C ≤ ‖v‖ ^ 2 := by
    have h6 := hg.upper _ hx v
    rw [hv] at h6
    rw [div_le_iff₀ hC]; linarith
  have h6 : ‖x‖ ≤ R' := hx.2
  have h7 : -(R' * (3 / (2 * c₀) * M * ‖v‖ ^ 2)) ≤ inner ℝ x a := by
    refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm x a))
    exact mul_le_mul h6 h4 (norm_nonneg _) ((norm_nonneg _).trans h6)
  calc convexConst c₀ C M R' = (1 - 3 / (2 * c₀) * M * R') * (1 / C) := by
        rw [convexConst]; ring
    _ ≤ (1 - 3 / (2 * c₀) * M * R') * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
    _ ≤ _ := by linarith

/-- #1579's bounds and convexity inequality on the large shell make the spheres convex. -/
lemma shellsConvex_of_bounds (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R) (hRR' : R ≤ R')
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hg : CollarMetricBounds g Dg r₀ R' c₀ C M) :
    ShellsConvex g Dg R R' := by
  have hr : r₀ ≤ R' := hrR.trans hRR'
  have hC := upper_pos_of_bounds hc₀ hg hr (hr₀.trans hr)
  have hM := deriv_nonneg_of_bounds hg hr (hr₀.trans hr)
  intro x h1 h2 v a _ hv ha
  exact (div_pos (by linarith) hC).trans_le
    (convexConst_le_of_bounds hc₀ hC hM hconv hg ⟨hrR.trans h1.le, h2⟩ hv ha)

/-- Coercivity makes `g` nondegenerate on `S_R`. -/
lemma nondeg_of_bounds (hc₀ : 0 < c₀) (hrR : r₀ ≤ R) (hRR' : R ≤ R')
    (hg : CollarMetricBounds g Dg r₀ R' c₀ C M) :
    ∀ x : E3, ‖x‖ = R → ∀ a : E3, (∀ w, g x a w = 0) → a = 0 := by
  intro x hx a ha
  have h1 := hg.lower x ⟨hx ▸ hrR, hx ▸ hRR'⟩ a
  rw [ha a] at h1
  have h2 : ‖a‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖a‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm h2 (sq_nonneg _)))

end Bounds

/-! ## Conformal pairs that agree beyond `S_R` -/

section Conformal

variable {f : E3 → ℝ} {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
  {r₀ R R' c₀ C M c₀' C' M' : ℝ}

/-- A `C¹` function vanishing on `‖z‖ ≥ R > 0` has zero derivative there, the sphere included. -/
lemma fderiv_eq_zero_of_vanish (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0) : ∀ x : E3, R ≤ ‖x‖ → fderiv ℝ f x = 0 := by
  have hcl : IsClosed {x : E3 | fderiv ℝ f x = 0} :=
    isClosed_eq (hf.continuous_fderiv one_ne_zero) continuous_const
  have hopen : ∀ x : E3, R < ‖x‖ → fderiv ℝ f x = 0 := by
    intro x hx
    have he : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hf0 y (le_of_lt hy)
    rw [he.fderiv_eq]
    exact fderiv_const_apply 0
  intro x hx
  rcases hx.eq_or_lt with h | h
  · have ht : Tendsto (fun s : ℝ => s • x) (𝓝[>] 1) (𝓝 x) := by
      have h1 : Tendsto (fun s : ℝ => s • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine hcl.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (1 : ℝ) < s := hs
    apply hopen
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hs'), ← h]
    nlinarith
  · exact hopen x h

/-- Beyond `S_R` the conformal metric is the reference one. -/
lemma conformalChange_eq_of_vanish (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0) :
    ∀ x : E3, R ≤ ‖x‖ → conformalChange f g₁ x = g₁ x := by
  intro x hx
  simp [conformalChange, hf0 x hx]

/-- Beyond `S_R`, up to `S_{R'}`, the derivative fields of `e^{2f} g₁` and `g₁` agree: both are
derivatives within the closed ball, where derivatives are unique, and `f` and its derivative
vanish there. -/
lemma deriv_eq_of_conformal (hR : 0 < R) (hRR' : R ≤ R')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R' c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M')
    (hconf : g₂ = conformalChange f g₁) (hf : ContDiff ℝ 1 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0) :
    ∀ x : E3, R ≤ ‖x‖ → ‖x‖ ≤ R' → Dg₂ x = Dg₁ x := by
  subst hconf
  intro x hx1 hx2
  funext a b
  have hxB : x ∈ Metric.closedBall (0 : E3) R' := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx2
  have hR' : 0 < R' := hR.trans_le hRR'
  refine (uniqueDiff_ball hR' hxB).eq (hg₂.deriv x hxB a b) ?_
  have hd : HasFDerivAt f (0 : E3 →L[ℝ] ℝ) x := by
    have h1 : HasFDerivAt f (fderiv ℝ f x) x :=
      ((hf.differentiable one_ne_zero) x).hasFDerivAt
    rwa [fderiv_eq_zero_of_vanish hR hf hf0 x hx1] at h1
  have hexp : HasFDerivAt (fun y => Real.exp (2 * f y)) (0 : E3 →L[ℝ] ℝ) x := by
    have h2 := (hd.const_mul 2).exp
    simpa using h2
  have hprod := (hexp.hasFDerivWithinAt (s := Metric.closedBall 0 R')).mul (hg₁.deriv x hxB a b)
  have hfx : f x = 0 := hf0 x hx1
  convert hprod using 1
  · funext y
    simp [conformalChange]
  · simp [hfx]

end Conformal

/-! ## The form `V7` uses -/

/-- The V7 data lemma, in the form the V7 wiring consumes: the hypotheses of `V7Statement`, with
the lens data on `S_R`, give the lens data on `S_{R'}`. -/
def SameShellLensDataExtendStatement : Prop :=
  ∀ (f : E3 → ℝ) (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R R' c₀ C M c₀' C' M' : ℝ), 0 < r₀ → r₀ < R → R < R' → 0 < c₀ →
    CollarMetricBounds g₁ Dg₁ r₀ R' c₀ C M → CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M' →
    3 / (2 * c₀) * M * R' < 1 → g₂ = conformalChange f g₁ → ContDiff ℝ 1 f →
    (∀ z, R ≤ ‖z‖ → f z = 0) → SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R →
    SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R'

/-- **V7 data lemma.** -/
theorem sameShellLensData_extend : SameShellLensDataExtendStatement := by
  intro f g₁ g₂ Dg₁ Dg₂ r₀ R R' c₀ C M c₀' C' M' hr₀ hrR hRR' hc₀ hg₁ hg₂ hconv hconf hf hf0 h
  have hR : 0 < R := hr₀.trans hrR
  refine sameShellLensData_extend_of_convex hRR' (fun x hx _ => ?_)
    (deriv_eq_of_conformal hR hRR'.le hg₁ hg₂ hconf hf hf0)
    (shellsConvex_of_bounds hc₀ hr₀.le hrR.le hRR'.le hconv hg₁)
    (nondeg_of_bounds hc₀ hrR.le hRR'.le hg₁) h
  rw [hconf]
  exact conformalChange_eq_of_vanish hf0 x hx

end MathlibExt.Analysis.Scattering.ShellLensDataExtend3D
