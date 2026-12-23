/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PiecewiseConstLocalizedPotentials3D

/-!
# Lipschitz Stability for Several Curved Inclusions (AH68S, rung R3f)

`PiecewiseConstLocalizedPotentials3D` proves Lipschitz stability from finitely many measurements
for one inclusion. Here there are `m` inclusions `D₀, …, D_{m-1}` with independent unknown values,
plus the background.

1. **Connectivity** (`isPreconnected_ball_diff_iUnion_convex`). If the `Dᵢ` are convex, lie in
   `B̄(0, ρ)`, `ρ < R`, and are **separated in the first coordinate** (no plane `x₀ = t` meets two
   of them), then `B(0, R) \ ⋃ Dᵢ` is preconnected. A point `y` outside runs, inside the plane
   `x₀ = y₀`, along a ray from a point of the only inclusion that plane meets (or along `e₁`) out
   to the connected shell `ρ < |x| < R`.
2. **Localizing regions** (`hasLocalizingRegion_background`, `hasLocalizingRegion_inclusion`):
   the background near the boundary of the cube, and each inclusion around a ball inside it, with
   the outer region avoiding the other inclusions.
3. **Stability** (`pc_lipschitz_stability_inclusions_3D_H1`) and the hypothesis-free witness of two
   balls (`twoBalls_lipschitz_stability_3D_H1`).

**Attribution.** B. Harrach, Inverse Problems 35 (2019) 024005, Lemma 2.11; B. Gebauer, Inverse
Probl. Imaging 2 (2008) 251–269 (localized potentials).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstSeveralInclusions3D

open MeasureTheory Filter Topology Real Matrix Set Metric
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D
open MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
open MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D
open MathlibExt.Analysis.Scattering.PiecewiseConstLocalizedPotentials3D

/-! ## Section 1: The exterior of separated convex sets is connected -/

section Connect

/-- The second unit vector. -/
noncomputable def e1 : R3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- **The exterior of separated convex sets in a ball is connected.** -/
theorem isPreconnected_ball_diff_iUnion_convex {ι : Type*} (D : ι → Set R3)
    (hDc : ∀ i, Convex ℝ (D i)) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hDρ : ∀ i, D i ⊆ closedBall 0 ρ)
    (hsep : ∀ i k, i ≠ k → ∀ x ∈ D i, ∀ z ∈ D k, x 0 ≠ z 0) :
    IsPreconnected (ball (0 : R3) R \ ⋃ i, D i) := by
  set m := (ρ + R) / 2 with hm
  set A := ball (0 : R3) R \ closedBall 0 ρ with hA
  have hAc : IsPreconnected A := isPreconnected_shell_at 0 hρ
  have hAs : A ⊆ ball 0 R \ ⋃ i, D i := fun x hx =>
    ⟨hx.1, fun h => by obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact hx.2 (hDρ i hi)⟩
  have hpA : m • e0 ∈ A := by
    have hn : ‖m • e0‖ = m := by
      rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hn]; linarith
    · rw [mem_closedBall, dist_zero_right, hn]; linarith
  refine isPreconnected_of_forall (m • e0) fun y hy => ?_
  by_cases hyρ : y ∈ closedBall (0 : R3) ρ
  swap
  · exact ⟨A, hAs, hpA, ⟨hy.1, hyρ⟩, hAc⟩
  have hyD : ∀ i, y ∉ D i := fun i h => hy.2 (mem_iUnion.2 ⟨i, h⟩)
  -- the base point of the ray: a point of an inclusion in the plane `x₀ = y₀`, or `y - e₁`
  have hbase : ∃ c : R3, c 0 = y 0 ∧ y ≠ c ∧
      ∀ i, ∀ z ∈ D i, z 0 = y 0 → c ∈ D i := by
    by_cases h : ∃ i, ∃ c ∈ D i, c 0 = y 0
    · obtain ⟨i, c, hc, hc0⟩ := h
      refine ⟨c, hc0, fun h => hyD i (h ▸ hc), fun k z hz hz0 => ?_⟩
      by_cases hik : i = k
      · exact hik ▸ hc
      · exact absurd (hc0.trans hz0.symm) (hsep i k hik c hc z hz)
    · push Not at h
      refine ⟨y - e1, by simp [e1], fun h' => ?_, fun k z hz hz0 => absurd hz0 (h k z hz)⟩
      have : (y - e1) 1 = y 1 := by rw [← h']
      simp [e1] at this
  obtain ⟨c, hc0, hyc', hcD⟩ := hbase
  have hyc : y - c ≠ 0 := sub_ne_zero.2 hyc'
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 hyc
  set f : ℝ → R3 := fun s => c + s • (y - c) with hf
  have hfc : Continuous fun s => ‖f s‖ := (continuous_const.add (continuous_id.smul
    continuous_const)).norm
  set S : ℝ := (m + ‖c‖) / ‖y - c‖ + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ (m + ‖c‖) / ‖y - c‖ := div_nonneg (by linarith [norm_nonneg c]) hn.le
    linarith
  have hf1 : f 1 = y := by simp [hf]
  have hyn : ‖y‖ ≤ ρ := by simpa using hyρ
  have hfS : m ≤ ‖f S‖ := by
    have h1 : ‖S • (y - c)‖ ≤ ‖f S‖ + ‖c‖ := by
      have := norm_sub_le (f S) c
      simpa [hf] using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    have h2 : S * ‖y - c‖ = m + ‖c‖ + ‖y - c‖ := by
      rw [hS, add_mul, div_mul_cancel₀ _ hn.ne', one_mul]
    linarith
  obtain ⟨s₁, ⟨hs₁1, -⟩, hs₁⟩ := intermediate_value_Icc hS1 hfc.continuousOn
    ⟨by rw [hf1]; linarith, hfS⟩
  have hs₁' : ‖f s₁‖ = m := hs₁
  set y' := f s₁ with hy'
  have hy'A : y' ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]; change ‖f s₁‖ < R; rw [hs₁']; linarith
    · rw [mem_closedBall, dist_zero_right, not_le]; change ρ < ‖f s₁‖; rw [hs₁']; linarith
  have hseg : segment ℝ y y' ⊆ ball 0 R \ ⋃ i, D i := by
    intro z hz
    refine ⟨(convex_ball _ _).segment_subset hy.1 hy'A.1 hz, fun hzD => ?_⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hzD
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    set t := a + b * s₁ with ht
    have ht1 : 1 ≤ t := by nlinarith
    have htpos : 0 < t := by linarith
    have hz' : a • y + b • y' = c + t • (y - c) := by
      rw [hy', hf, ht]
      have : a = 1 - b := by linarith
      subst this
      module
    have hz0 : (a • y + b • y') 0 = y 0 := by
      rw [hz']; simp [hc0]
    have hci := hcD i _ hzi hz0
    have hmem := hDc i hci hzi (show 0 ≤ 1 - t⁻¹ by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ ht1) (inv_nonneg.2 htpos.le) (by ring)
    have hyeq : (1 - t⁻¹) • c + t⁻¹ • (a • y + b • y') = y := by
      rw [hz', smul_add, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
      module
    rw [hyeq] at hmem
    exact hyD i hmem
  refine ⟨segment ℝ y y' ∪ A, Set.union_subset hseg hAs, Or.inr hpA,
    Or.inl (left_mem_segment ℝ y y'), ?_⟩
  exact IsPreconnected.union y' (right_mem_segment ℝ y y') hy'A
    (convex_segment y y').isPreconnected hAc

end Connect

/-! ## Section 2: Labels and localizing regions -/

section Localize

variable {m : ℕ}

open Classical in
/-- `m` inclusions `Dᵢ` (label `i`) in a background (label `m`). -/
noncomputable def inclsLabel (D : Fin m → Set R3) (x : R3) : Fin (m + 1) :=
  if h : ∃ i, x ∈ D i then (Classical.choose h).castSucc else Fin.last m

theorem inclsLabel_of_mem {D : Fin m → Set R3} (hdisj : ∀ i k, i ≠ k → Disjoint (D i) (D k))
    {x : R3} {i : Fin m} (hx : x ∈ D i) : inclsLabel D x = i.castSucc := by
  classical
  have h : ∃ i, x ∈ D i := ⟨i, hx⟩
  rw [inclsLabel, dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  by_contra hne
  exact Set.disjoint_left.1 (hdisj _ _ hne) (Classical.choose_spec h) hx

theorem inclsLabel_of_notMem {D : Fin m → Set R3} {x : R3} (hx : ∀ i, x ∉ D i) :
    inclsLabel D x = Fin.last m := by
  classical
  have h : ¬ ∃ i, x ∈ D i := fun ⟨i, hi⟩ => hx i hi
  rw [inclsLabel, dite_eq_right_of_eq_false (eq_false h)]

theorem measurable_inclsLabel {D : Fin m → Set R3} (hD : ∀ i, IsClosed (D i))
    (hdisj : ∀ i k, i ≠ k → Disjoint (D i) (D k)) : Measurable (inclsLabel D) := by
  refine measurable_to_countable' fun y => ?_
  induction y using Fin.lastCases with
  | last =>
    have : inclsLabel D ⁻¹' {Fin.last m} = (⋃ i, D i)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      constructor
      · intro h i hi
        rw [inclsLabel_of_mem hdisj hi] at h
        exact (Fin.castSucc_lt_last i).ne h
      · exact inclsLabel_of_notMem
    rw [this]
    exact (MeasurableSet.iUnion fun i => (hD i).measurableSet).compl
  | cast i =>
    have : inclsLabel D ⁻¹' {i.castSucc} = D i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        by_cases hx : ∃ k, x ∈ D k
        · obtain ⟨k, hk⟩ := hx
          rw [inclsLabel_of_mem hdisj hk] at h
          exact Fin.castSucc_injective _ h ▸ hk
        · push Not at hx
          rw [inclsLabel_of_notMem hx] at h
          exact absurd h.symm (Fin.castSucc_lt_last i).ne
      · exact inclsLabel_of_mem hdisj
    rw [this]
    exact (hD i).measurableSet

/-- The background has a localizing region, near a ball of the cube outside every inclusion. -/
theorem hasLocalizingRegion_background {L : ℝ} (hL : 0 < L) {D : Fin m → Set R3}
    (hD : ∀ i, IsClosed (D i)) (hDQ : ∀ i, D i ⊆ openBox3 L)
    (hconn : IsPreconnected (ball 0 (2 * L) \ ⋃ i, D i)) {y₀ : R3} {s : ℝ}
    (hs : 0 < s) (hout : closedBall y₀ (4 * s) ⊆ openBox3 L \ ⋃ i, D i)
    (K : Set (Fin (m + 1))) : HasLocalizingRegion L (inclsLabel D) K (Fin.last m) := by
  set U := ⋃ i, D i with hU
  have hUc : IsClosed U := isClosed_iUnion_of_finite hD
  have hUQ : U ⊆ openBox3 L := Set.iUnion_subset hDQ
  have hlab : ∀ x, x ∉ U → inclsLabel D x = Fin.last m := fun x hx =>
    inclsLabel_of_notMem fun i h => hx (mem_iUnion.2 ⟨i, h⟩)
  have hb4 : ball y₀ (4 * s) ⊆ ball 0 (2 * L) \ U := fun x hx =>
    ⟨openBox3_subset_ball hL (hout (ball_subset_closedBall hx)).1,
      (hout (ball_subset_closedBall hx)).2⟩
  set V := (ball 0 (2 * L) \ U) \ closedBall y₀ s with hVdef
  obtain ⟨hp2, hpo, hpQ⟩ := le0_mem hL
  have hpV : L • e0 ∈ V := ⟨⟨hp2, fun h => hpQ (hUQ h)⟩, fun h =>
    hpQ (hout (closedBall_subset_closedBall (by linarith) h)).1⟩
  have hVo : IsOpen V := (isOpen_ball.sdiff hUc).sdiff isClosed_closedBall
  refine ⟨y₀, s, V, hs, fun x hx => (hout (closedBall_subset_closedBall (by linarith) hx)).1,
    Eventually.of_forall fun x hx =>
      hlab x (hout (closedBall_subset_closedBall (by linarith) hx)).2,
    hVo, Set.disjoint_left.2 fun x hx => hx.2, fun x hx => ⟨hb4 hx.1, hx.2⟩,
    Eventually.of_forall fun x hx _ => hlab x hx.1.2, ?_⟩
  refine ⟨outerSet L ∪ V, PcVChain.step _ PcVChain.base hVo
    (isPreconnected_diff_closedBall (isOpen_ball.sdiff hUc) hconn hs.le (by linarith) hb4)
    (Eventually.of_forall fun x hx => hx) ⟨L • e0, hpV, hpo⟩
    (Eventually.of_forall fun x hx _ => hlab x hx.1.2),
    Eventually.of_forall fun x hx => Or.inr hx⟩

/-- Inclusion `i` has a localizing region against any `K` without the background: a ball inside
`Dᵢ`, the outer region avoiding every other inclusion. -/
theorem hasLocalizingRegion_inclusion {L : ℝ} (hL : 0 < L) {D : Fin m → Set R3}
    (hD : ∀ i, IsClosed (D i)) (hDQ : ∀ i, D i ⊆ openBox3 L)
    (hdisj : ∀ i k, i ≠ k → Disjoint (D i) (D k))
    (hconn : IsPreconnected (ball 0 (2 * L) \ ⋃ k, D k)) (i : Fin m)
    (hconn' : IsPreconnected (ball 0 (2 * L) \ ⋃ k : {k // k ≠ i}, D k))
    {c : R3} {ρ : ℝ} (hρ : 0 < ρ) (hin : closedBall c (4 * ρ) ⊆ D i)
    {K : Set (Fin (m + 1))} (hK : Fin.last m ∉ K) :
    HasLocalizingRegion L (inclsLabel D) K i.castSucc := by
  set W := ⋃ k : {k // k ≠ i}, D k with hW
  have hWc : IsClosed W := isClosed_iUnion_of_finite fun k => hD k
  have h3 : closedBall c (3 * ρ) ⊆ D i := (closedBall_subset_closedBall (by linarith)).trans hin
  have h1 : closedBall c ρ ⊆ D i := (closedBall_subset_closedBall (by linarith)).trans hin
  have hDiW : ∀ x ∈ D i, x ∉ W := fun x hx hxW => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxW
    exact Set.disjoint_left.1 (hdisj _ _ (Ne.symm k.2)) hx hk
  have hb4 : ball c (4 * ρ) ⊆ ball 0 (2 * L) \ W := fun x hx =>
    ⟨openBox3_subset_ball hL (hDQ i (hin (ball_subset_closedBall hx))),
      hDiW x (hin (ball_subset_closedBall hx))⟩
  set V := (ball (0 : R3) (2 * L) \ W) \ closedBall c ρ with hVdef
  set O₁ := ball (0 : R3) (2 * L) \ ⋃ k, D k with hO₁
  obtain ⟨hp2, hpo, hpQ⟩ := le0_mem hL
  have hpU : ∀ k, L • e0 ∉ D k := fun k h => hpQ (hDQ k h)
  have hVo : IsOpen V := (isOpen_ball.sdiff hWc).sdiff isClosed_closedBall
  have hpO₁ : L • e0 ∈ O₁ := ⟨hp2, fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hpU k hk⟩
  have hO₁V : O₁ ⊆ V := fun x hx =>
    ⟨⟨hx.1, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hx.2 (mem_iUnion.2 ⟨k.1, hk⟩)⟩,
      fun h => hx.2 (mem_iUnion.2 ⟨i, h1 h⟩)⟩
  have hstep1 : PcVChain L (inclsLabel D) V (outerSet L ∪ O₁) :=
    PcVChain.step _ PcVChain.base (isOpen_ball.sdiff (isClosed_iUnion_of_finite hD)) hconn
      (Eventually.of_forall fun x hx => hO₁V hx) ⟨L • e0, hpO₁, hpo⟩
      (Eventually.of_forall fun x hx _ =>
        inclsLabel_of_notMem fun k h => hx.2 (mem_iUnion.2 ⟨k, h⟩))
  have hstep2 : PcVChain L (inclsLabel D) V ((outerSet L ∪ O₁) ∪ V) :=
    PcVChain.step i.castSucc hstep1 hVo
      (isPreconnected_diff_closedBall (isOpen_ball.sdiff hWc) hconn' hρ.le (by linarith) hb4)
      (Eventually.of_forall fun x hx => hx) ⟨L • e0, hO₁V hpO₁, Or.inl hpo⟩
      (Eventually.of_forall fun x hx hxZ => by
        have hxU : x ∈ ⋃ k, D k := by
          by_contra h
          exact hxZ (Or.inr ⟨hx.1.1, h⟩)
        obtain ⟨k, hk⟩ := mem_iUnion.1 hxU
        by_cases hki : k = i
        · exact inclsLabel_of_mem hdisj (hki ▸ hk)
        · exact absurd (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩) hx.1.2)
  refine ⟨c, ρ, V, hρ, fun x hx => hDQ i (h3 hx),
    Eventually.of_forall fun x hx => inclsLabel_of_mem hdisj (h3 hx), hVo,
    Set.disjoint_left.2 fun x hx => hx.2, fun x hx => ⟨hb4 hx.1, hx.2⟩,
    Eventually.of_forall fun x hx hxK => ?_, _, hstep2, Eventually.of_forall fun x hx => Or.inr hx⟩
  by_cases hxi : x ∈ D i
  · exact inclsLabel_of_mem hdisj hxi
  · have hnot : ∀ k, x ∉ D k := fun k hk => by
      by_cases hki : k = i
      · exact hxi (hki ▸ hk)
      · exact hx.1.2 (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)
    rw [inclsLabel_of_notMem hnot] at hxK
    exact absurd hxK hK

end Localize

/-! ## Section 3: Stability for several convex inclusions, two balls -/

section Stability

variable {m : ℕ}

theorem disjoint_of_sep {D : Fin m → Set R3}
    (hsep : ∀ i k, i ≠ k → ∀ x ∈ D i, ∀ z ∈ D k, x 0 ≠ z 0) :
    ∀ i k, i ≠ k → Disjoint (D i) (D k) := fun i k hik =>
  Set.disjoint_left.2 fun x hi hk => hsep i k hik x hi x hk rfl

/-- **Lipschitz stability for several convex inclusions (3D, `H¹`).** Closed convex inclusions
`D₀, …, D_{m-1}` in `B̄(0, ρ')`, `ρ' < L/2`, no plane `x₀ = t` meeting two of them, each containing
a ball `B̄(cᵢ, 4ρᵢ)`. With independent unknown values on each inclusion and on the background,
finitely many boundary measurements determine all `m + 1` values Lipschitz-stably. -/
theorem pc_lipschitz_stability_inclusions_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {D : Fin m → Set R3} (hD : ∀ i, IsClosed (D i))
    (hDc : ∀ i, Convex ℝ (D i)) {ρ' : ℝ} (hρ' : 0 ≤ ρ') (hρ'L : ρ' < L / 2)
    (hDρ : ∀ i, D i ⊆ closedBall 0 ρ')
    (hsep : ∀ i k, i ≠ k → ∀ x ∈ D i, ∀ z ∈ D k, x 0 ≠ z 0) {c : Fin m → R3}
    {ρ : Fin m → ℝ} (hρ : ∀ i, 0 < ρ i) (hin : ∀ i, closedBall (c i) (4 * ρ i) ⊆ D i) :
    ∃ G : Finset C2Fun, ∃ C : ℝ, 0 < C ∧ ∀ (σ τ : Fin (m + 1) → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      C * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
            (measurable_inclsLabel hD (disjoint_of_sep hsep)) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
            (measurable_inclsLabel hD (disjoint_of_sep hsep)) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  have hdisj := disjoint_of_sep hsep
  have hDQ : ∀ i, D i ⊆ openBox3 L := fun i x hx => by
    rw [mem_openBox3_iff]
    intro k
    have h1 := abs_apply_le_norm x k
    have h2 : ‖x‖ ≤ ρ' := by simpa using hDρ i hx
    linarith
  have hR : ρ' < 2 * L := by linarith
  have hconn := isPreconnected_ball_diff_iUnion_convex D hDc hρ' hR hDρ hsep
  have hconn' : ∀ i : Fin m, IsPreconnected (ball 0 (2 * L) \ ⋃ k : {k // k ≠ i}, D k) :=
    fun i => isPreconnected_ball_diff_iUnion_convex (fun k : {k // k ≠ i} => D k)
      (fun k => hDc k) hρ' hR (fun k => hDρ k)
      (fun k k' hkk' => hsep k k' fun h => hkk' (Subtype.ext h))
  set d : ℝ := (ρ' + L / 2) / 2 with hd
  set s : ℝ := (L / 2 - ρ') / 10 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set y₀ : R3 := d • e0 with hy₀
  have hny₀ : ‖y₀‖ = d := by
    rw [hy₀, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by rw [hd]; linarith)]
  have hy₀k : ∀ k : Fin 3, |y₀ k| ≤ d := fun k => (abs_apply_le_norm y₀ k).trans hny₀.le
  have hout : closedBall y₀ (4 * s) ⊆ openBox3 L \ ⋃ i, D i := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    refine ⟨mem_openBox3_iff.2 fun k => ?_, fun h => ?_⟩
    · have h1 := abs_apply_le_norm (x - y₀) k
      have h2 : |x k| ≤ |(x - y₀) k| + |y₀ k| := by
        have : x k = (x - y₀) k + y₀ k := by simp
        rw [this]; exact abs_add_le _ _
      linarith [hy₀k k]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have h1 : ‖x‖ ≤ ρ' := by simpa using hDρ i hi
      have : ‖y₀‖ ≤ ‖x‖ + ‖x - y₀‖ := by
        have := norm_sub_le x (x - y₀)
        rwa [sub_sub_cancel] at this
      linarith
  refine pc_lipschitz_stability_of_localizing hL ha hab
    (measurable_inclsLabel hD (disjoint_of_sep hsep)) fun K hK => ?_
  by_cases hlast : Fin.last m ∈ K
  · exact ⟨_, hlast, hasLocalizingRegion_background hL hD hDQ hconn hs0 hout K⟩
  · obtain ⟨k, hk⟩ := hK
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hlast (h ▸ hk)
    exact ⟨_, hk, hasLocalizingRegion_inclusion hL hD hDQ hdisj hconn i (hconn' i) (hρ i)
      (hin i) hlast⟩

/-- Two balls of radius `L/8` centred at `∓(L/4) e₀`. -/
noncomputable def twoBallsD (L : ℝ) : Fin 2 → Set R3 :=
  ![closedBall ((-(L / 4)) • e0) (L / 8), closedBall ((L / 4) • e0) (L / 8)]

lemma coord0_of_mem_closedBall {p : R3} {r : ℝ} {x : R3} (hx : x ∈ closedBall p r) :
    |x 0 - p 0| ≤ r := by
  have h := abs_apply_le_norm (x - p) 0
  rw [mem_closedBall, dist_eq_norm] at hx
  simpa using h.trans hx

/-- **Lipschitz stability for two ball inclusions (3D, `H¹`), no hypotheses.** Three unknown
values: on `B̄(-(L/4) e₀, L/8)`, on `B̄((L/4) e₀, L/8)`, and on the rest of `Q_L`. -/
theorem twoBalls_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) :
    ∃ (hD : ∀ i, IsClosed (twoBallsD L i))
      (hdisj : ∀ i k, i ≠ k → Disjoint (twoBallsD L i) (twoBallsD L k)),
      ∃ G : Finset C2Fun, ∃ C : ℝ, 0 < C ∧ ∀ (σ τ : Fin 3 → ℝ)
        (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
        C * ‖σ - τ‖ ≤ ∑ g ∈ G,
          |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
              (measurable_inclsLabel hD hdisj) hσ) (c2H1 L hL g) (c2H1 L hL g) -
            weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L)
              (measurable_inclsLabel hD hdisj) hτ) (c2H1 L hL g) (c2H1 L hL g)| := by
  have hc0 : ∀ t : ℝ, (t • e0) 0 = t := fun t => by simp [e0]
  have hnc : ∀ t : ℝ, ‖t • e0‖ = |t| := fun t => by
    rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
  have hD : ∀ i, IsClosed (twoBallsD L i) := fun i => by
    fin_cases i <;> exact isClosed_closedBall
  have hDc : ∀ i, Convex ℝ (twoBallsD L i) := fun i => by
    fin_cases i <;> exact convex_closedBall _ _
  -- first coordinates: `≤ -L/8` on the first ball, `≥ L/8` on the second
  have hx0 : ∀ x ∈ twoBallsD L 0, x 0 ≤ -(L / 8) := fun x hx => by
    have := coord0_of_mem_closedBall (p := (-(L / 4)) • e0) hx
    rw [hc0, abs_le] at this; linarith [this.2]
  have hx1 : ∀ x ∈ twoBallsD L 1, L / 8 ≤ x 0 := fun x hx => by
    have := coord0_of_mem_closedBall (p := (L / 4) • e0) hx
    rw [hc0, abs_le] at this; linarith [this.1]
  have hsep : ∀ i k, i ≠ k → ∀ x ∈ twoBallsD L i, ∀ z ∈ twoBallsD L k, x 0 ≠ z 0 := by
    intro i k hik x hx z hz
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · have := hx0 x hx; have := hx1 z hz; intro h; linarith
    · have := hx1 x hx; have := hx0 z hz; intro h; linarith
    · exact absurd rfl hik
  have hDρ : ∀ i, twoBallsD L i ⊆ closedBall 0 (3 * L / 8) := fun i x hx => by
    rw [mem_closedBall, dist_zero_right]
    have key : ∀ t : ℝ, |t| = L / 4 → x ∈ closedBall (t • e0) (L / 8) → ‖x‖ ≤ 3 * L / 8 :=
      fun t ht h => by
        rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_insert' x (t • e0)
        rw [hnc, ht] at this
        linarith
    fin_cases i
    · exact key _ (by rw [abs_neg, abs_of_pos (by positivity)]) hx
    · exact key _ (abs_of_pos (by positivity)) hx
  have hin : ∀ i, closedBall (![(-(L / 4)) • e0, (L / 4) • e0] i) (4 * (L / 32)) ⊆
      twoBallsD L i := fun i => by
    fin_cases i <;> exact closedBall_subset_closedBall (by linarith)
  refine ⟨hD, disjoint_of_sep hsep, ?_⟩
  exact pc_lipschitz_stability_inclusions_3D_H1 hL ha hab hD hDc (by positivity) (by linarith)
    hDρ hsep (ρ := fun _ => L / 32) (fun _ => by positivity) hin

end Stability

end MathlibExt.Analysis.Scattering.PiecewiseConstSeveralInclusions3D
