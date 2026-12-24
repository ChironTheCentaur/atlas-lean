/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IndefiniteOuterSupport3D

/-!
# Outer-support detection when the two contrast signs touch (3D, weak `H¹` DtN)

`IndefiniteOuterSupport3D.twoSidedTest_outer_support` asks for *sign separation*: a one-signed
ball **centred** at each point of the outer boundary of the inclusion. That excludes inclusions
whose positive and negative parts touch on the outer boundary. Here the centred ball is replaced
by balls that only have to lie **near** the boundary point and be reachable from the outside.

* `SignAccessible σ μ D O`: for each `x ∈ ∂O`, each `ε > 0` and each open `G ⊆ O` with `x ∈ Ḡ`,
  some ball `B ⊆ B(x, ε)` meets `G` and `D` and carries one sign of `σ - 1` a.e.
* `signAccessible_of_signSeparated`: sign separation implies it.
* `signAccessible_of_global`: a condition on `D` alone (`SignAccessibleGlobal`, every point of
  `D̄` and every open `G ⊆ ℝ³ \ D̄`) implies it for every outer region of `D`.
* `twoSidedTest_outer_support_touching`, `twoSidedTest_iff_outer_support_touching`: the
  outer-support theorems of `IndefiniteOuterSupport3D` under `SignAccessible`.
* Witness (`qPos`, `qNeg`, `qσ`): two quarter-spaces `{y₀ > 0, y₁ > 0}` (`σ = 2`) and
  `{y₀ < 0, y₁ > 0}` (`σ = 1/2`) touching along `{y₀ = 0}`. `SignAccessibleGlobal` holds
  (`signAccessibleGlobal_quarter`), the outer region is the half-space `{y₁ < 0}`
  (`outerRegion_q`), and sign separation fails there (`not_signSeparated_quarter`).

## Scope and relation to Garde–Staboulis

Garde and Staboulis (2017, arXiv 1705.07372, Def. 2.5(ii)) ask that every neighbourhood of a point
of `∂D•` contain a ball meeting `∂D•` and missing `D⁺•` or `D⁻•`. Their proof of Thm 2.7(ii)
then needs such a ball on the side of the outer region that the test set `C` leaves connected to
the boundary, and does not argue it. `SignAccessible` is exactly what that step uses, stated
without reference to `C`. We do not know whether their Def. 2.5(ii) implies it. The witness is
unbounded (it is a check on the local condition, not an instance of the cube theorem).

## Attribution

Monotonicity for indefinite inclusions: Harrach, Seo and Ullrich; Garde and Staboulis (2017).
The condition `SignAccessible`, the proofs and the witness are our own.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.IndefiniteTouchingOuterSupport3D

open MeasureTheory Filter Topology Real Matrix Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LocalizedPotentials3D
open MathlibExt.Analysis.Scattering.MonotonicityInclusionDetection3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D
open MathlibExt.Analysis.Scattering.OuterSupportMonotonicity3D
open MathlibExt.Analysis.Scattering.IndefiniteOuterSupport3D

/-- `σ - 1` has one sign `μ`-a.e. on `B`. -/
def OneSignedOn (σ : R3 → ℝ) (μ : Measure R3) (B : Set R3) : Prop :=
  (∀ᵐ z ∂μ, z ∈ B → 1 ≤ σ z) ∨ (∀ᵐ z ∂μ, z ∈ B → σ z ≤ 1)

/-- **Sign accessibility from `O`**: near each boundary point `x` of `O`, from every open part
`G` of `O` accumulating at `x`, a one-signed ball meeting `D` can be reached. -/
def SignAccessible (σ : R3 → ℝ) (μ : Measure R3) (D O : Set R3) : Prop :=
  ∀ x ∈ frontier O, ∀ ε > 0, ∀ G : Set R3, IsOpen G → G ⊆ O → x ∈ closure G →
    ∃ c : R3, ∃ r > 0, ball c r ⊆ ball x ε ∧ (ball c r ∩ G).Nonempty ∧
      (ball c r ∩ D).Nonempty ∧ OneSignedOn σ μ (ball c r)

/-- The same condition stated on `D` alone, at every point of `D̄`. -/
def SignAccessibleGlobal (σ : R3 → ℝ) (μ : Measure R3) (D : Set R3) : Prop :=
  ∀ x ∈ closure D, ∀ ε > 0, ∀ G : Set R3, IsOpen G → G ⊆ (closure D)ᶜ → x ∈ closure G →
    ∃ c : R3, ∃ r > 0, ball c r ⊆ ball x ε ∧ (ball c r ∩ G).Nonempty ∧
      (ball c r ∩ D).Nonempty ∧ OneSignedOn σ μ (ball c r)

/-- The outer region `ℝ³ \ D̄`-component lies off `D̄`. -/
lemma outerRegionOf_subset (D : Set R3) (p : R3) : outerRegionOf D p ⊆ (closure D)ᶜ :=
  connectedComponentIn_subset _ _

/-- The boundary of the outer region lies in `D̄`. -/
lemma frontier_outerRegionOf_subset (D : Set R3) (p : R3) :
    frontier (outerRegionOf D p) ⊆ closure D := by
  have hOo : IsOpen (outerRegionOf D p) := isClosed_closure.isOpen_compl.connectedComponentIn
  rw [hOo.frontier_eq]
  rintro x ⟨hxc, hxO⟩
  by_contra hxD
  have hU : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨y, hyC, hyO⟩ := mem_closure_iff.mp hxc _ hU.connectedComponentIn
    (mem_connectedComponentIn hxD)
  have h1 := connectedComponentIn_eq hyC
  have h2 : outerRegionOf D p = connectedComponentIn (closure D)ᶜ y := connectedComponentIn_eq hyO
  exact hxO (by rw [h2, ← h1]; exact mem_connectedComponentIn hxD)

/-- **Sign separation implies sign accessibility** (take the centred ball). -/
theorem signAccessible_of_signSeparated {σ : R3 → ℝ} {μ : Measure R3} {D O : Set R3}
    (hfr : frontier O ⊆ closure D) (hsep : SignSeparated σ μ O) : SignAccessible σ μ D O := by
  intro x hx ε hε G _ _ hxG
  obtain ⟨ε', hε', hs⟩ := hsep x hx
  set r := min ε ε'
  have hr : 0 < r := lt_min hε hε'
  have hsub : ball x r ⊆ ball x ε' := ball_subset_ball (min_le_right _ _)
  obtain ⟨g, hgB, hgG⟩ := mem_closure_iff.mp hxG _ isOpen_ball (mem_ball_self hr)
  obtain ⟨d, hdB, hdD⟩ := mem_closure_iff.mp (hfr hx) _ isOpen_ball (mem_ball_self hr)
  refine ⟨x, r, hr, ball_subset_ball (min_le_left _ _), ⟨g, hgB, hgG⟩, ⟨d, hdB, hdD⟩, ?_⟩
  rcases hs with h | h
  · exact Or.inl (by filter_upwards [h] with z hz hzB using hz (hsub hzB))
  · exact Or.inr (by filter_upwards [h] with z hz hzB using hz (hsub hzB))

/-- **The global condition gives accessibility from every outer region.** -/
theorem signAccessible_of_global {σ : R3 → ℝ} {μ : Measure R3} {D : Set R3}
    (h : SignAccessibleGlobal σ μ D) (p : R3) : SignAccessible σ μ D (outerRegionOf D p) :=
  fun x hx ε hε G hGo hGO hxG =>
    h x (frontier_outerRegionOf_subset D p hx) ε hε G hGo
      (hGO.trans (outerRegionOf_subset D p)) hxG

/-- **Outer-support detection when the signs may touch (3D, weak `H¹` DtN).** As
`twoSidedTest_outer_support`, with sign separation replaced by `SignAccessible`: if the two-sided
test passes for a closed `C ∌ p` (any `α`), then `out(D) ⊆ out(C)`. -/
theorem twoSidedTest_outer_support_touching {L c_min C_max α : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max) {σ : R3 → ℝ} (hσm : Measurable σ)
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {D : Set R3} (hDo : IsOpen D) (hDQ : D ⊆ boxSetND b3 L)
    (hon : ∀ᵐ x ∂(μBox3 L), x ∈ D → σ x ≠ 1) (hoff : ∀ᵐ x ∂(μBox3 L), x ∉ D → σ x = 1)
    {p : R3} (hp : p ∉ closedBox3 L) (hacc : SignAccessible σ (μBox3 L) D (outerRegionOf D p))
    {C : Set R3} (hCc : IsClosed C) (hpC : p ∉ C)
    (htest : TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC) hEσ C α) :
    connectedComponentIn Cᶜ p ⊆ outerRegionOf D p := by
  set W := connectedComponentIn Cᶜ p with hWdef
  have hWo : IsOpen W := hCc.isOpen_compl.connectedComponentIn
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hpW : p ∈ W := mem_connectedComponentIn hpC
  have hDcl : closure D ⊆ closedBox3 L :=
    closure_minimal (hDQ.trans (boxSetND_subset_closedBox3 L)) (isCompact_closedBox3 L).isClosed
  have hpD : p ∉ closure D := fun h => hp (hDcl h)
  have hWD : ∀ z ∈ W, z ∉ D := by
    intro z hzW hzD
    obtain ⟨x, hxW, -, hxfr, hxV⟩ := exists_outer_boundary_point hWo hWc hpW hpD hzW hzD
    set V := connectedComponentIn ((closure D)ᶜ ∩ W) p
    obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.mp hWo x hxW
    have hVo : IsOpen V := (isClosed_closure.isOpen_compl.inter hWo).connectedComponentIn
    have hVsub : V ⊆ (closure D)ᶜ ∩ W := connectedComponentIn_subset _ _
    have hpV : p ∈ V := mem_connectedComponentIn ⟨hpD, hpW⟩
    have hVO : V ⊆ outerRegionOf D p :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hpV
        (fun y hy => (hVsub hy).1)
    -- the part of `V` near `x`, and a one-signed ball reached from it
    set G := V ∩ ball x η
    have hGo : IsOpen G := hVo.inter isOpen_ball
    have hxG : x ∈ closure G := by
      refine _root_.mem_closure_iff.mpr fun o ho hxo => ?_
      obtain ⟨y, hyo, hyV⟩ := mem_closure_iff.mp hxV _ (ho.inter isOpen_ball)
        ⟨hxo, mem_ball_self hη⟩
      exact ⟨y, hyo.1, hyV, hyo.2⟩
    obtain ⟨c, r, hr, hBsub, ⟨y, hyB, hyG⟩, ⟨d, hdB, hdD⟩, hsign⟩ :=
      hacc x hxfr η hη G hGo (inter_subset_left.trans hVO) hxG
    set B := ball c r
    have hBW : B ⊆ W := hBsub.trans hηW
    set O := V ∪ B
    have hOo : IsOpen O := hVo.union isOpen_ball
    have hOc : IsPreconnected O :=
      isPreconnected_connectedComponentIn.union' ⟨y, hyG.1, hyB⟩ (convex_ball c r).isPreconnected
    have hOout : (O \ closedBox3 L).Nonempty := ⟨p, Or.inl hpV, hp⟩
    have hCO : ∀ c ∈ C, c ∉ O := by
      intro c hc hcO
      have hcW : c ∈ W := hcO.elim (fun h => (hVsub h).2) (fun h => hBW h)
      exact (connectedComponentIn_subset _ _ hcW : c ∈ Cᶜ) hc
    have hVone : ∀ᵐ z ∂(μBox3 L), z ∈ V → σ z = 1 := by
      filter_upwards [hoff] with z hz hzV
      exact hz fun hzD => (hVsub hzV).1 (subset_closure hzD)
    have hOsign : (∀ᵐ z ∂(μBox3 L), z ∈ O → 1 ≤ σ z) ∨
        (∀ᵐ z ∂(μBox3 L), z ∈ O → σ z ≤ 1) := by
      rcases hsign with hs | hs
      · refine Or.inl ?_
        filter_upwards [hs, hVone] with z h1 h2 hzO
        rcases hzO with hz | hz
        · rw [h2 hz]
        · exact h1 hz
      · refine Or.inr ?_
        filter_upwards [hs, hVone] with z h1 h2 hzO
        rcases hzO with hz | hz
        · rw [h2 hz]
        · exact h1 hz
    have hnull := twoSidedTest_null_of_signed hL hc_min hc hC hσm hσb hEσ hCc.measurableSet
      htest hOo hOc hOout hCO hOsign
    -- but `D ∩ B` is a nonempty open set where `σ ≠ 1`
    have hpos : 0 < μBox3 L (D ∩ B) := by
      rw [Measure.restrict_apply (hDo.inter isOpen_ball).measurableSet,
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans hDQ)]
      exact (hDo.inter isOpen_ball).measure_pos volume ⟨d, hdD, hdB⟩
    have hzero : μBox3 L (D ∩ B) = 0 := by
      have hbad : μBox3 L {z | ¬(z ∈ D → σ z ≠ 1)} = 0 := ae_iff.mp hon
      refine measure_mono_null (fun z hz => ?_) (measure_union_null hnull hbad)
      by_cases hσz : σ z = 1
      · exact Or.inr fun h => h hz.1 hσz
      · exact Or.inl ⟨hσz, Or.inr hz.2⟩
    exact hpos.ne' hzero
  refine hWc.subset_connectedComponentIn hpW fun z hzW hzD => ?_
  obtain ⟨d, hdW, hdD⟩ := mem_closure_iff.mp hzD W hWo hzW
  exact hWD d hdW hdD

/-- **Shape characterization when the signs may touch.** Under the hypotheses of
`twoSidedTest_outer_support_touching`, for a closed `C ∌ p` with connected complement: the
two-sided test passes for some `α` iff `C` contains the outer support `(outerRegionOf D p)ᶜ`. -/
theorem twoSidedTest_iff_outer_support_touching {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hc : c_min ≤ 1) (hC : 1 ≤ C_max) {σ : R3 → ℝ} (hσm : Measurable σ)
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hEσ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 σ))
    {D : Set R3} (hDo : IsOpen D) (hDQ : D ⊆ boxSetND b3 L)
    (hon : ∀ᵐ x ∂(μBox3 L), x ∈ D → σ x ≠ 1) (hoff : ∀ᵐ x ∂(μBox3 L), x ∉ D → σ x = 1)
    {p : R3} (hp : p ∉ closedBox3 L) (hacc : SignAccessible σ (μBox3 L) D (outerRegionOf D p))
    {C : Set R3} (hCc : IsClosed C) (hpC : p ∉ C) (hCconn : IsPreconnected Cᶜ) :
    (∃ α, TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC) hEσ C α) ↔
      (outerRegionOf D p)ᶜ ⊆ C := by
  constructor
  · rintro ⟨α, htest⟩ x hx
    by_contra hxC
    have hW : connectedComponentIn Cᶜ p = Cᶜ :=
      (connectedComponentIn_subset _ _).antisymm
        (hCconn.subset_connectedComponentIn hpC subset_rfl)
    have := twoSidedTest_outer_support_touching hL hc_min hc hC hσm hσb hEσ hDo hDQ hon hoff hp
      hacc hCc hpC htest
    rw [hW] at this
    exact hx (this hxC)
  · intro hsub
    refine ⟨_, twoSidedTest_passes_of_subset hL hc_min hc hC hσm.aestronglyMeasurable hσb hEσ
      hCc.measurableSet ?_⟩
    filter_upwards [hoff] with x hx hxC
    refine hx fun hxD => hxC (hsub fun hxO => ?_)
    exact (connectedComponentIn_subset _ _ hxO : x ∈ (closure D)ᶜ) (subset_closure hxD)

/-! ## Witness: two quarter-spaces touching along a half-plane -/

def qPos : Set R3 := {y | 0 < y 0 ∧ 0 < y 1}
def qNeg : Set R3 := {y | y 0 < 0 ∧ 0 < y 1}
noncomputable def qσ (y : R3) : ℝ := 1 + qPos.indicator 1 y - (1 / 2) * qNeg.indicator 1 y

lemma dist_sq_R3 (a b : R3) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- Shift by `a` in coordinate `0` and `b` in coordinate `1`. -/
noncomputable def sh (g : R3) (a b : ℝ) : R3 :=
  g + EuclideanSpace.single 0 a + EuclideanSpace.single 1 b

@[simp] lemma sh0 (g : R3) (a b : ℝ) : sh g a b 0 = g 0 + a := by simp [sh]
@[simp] lemma sh1 (g : R3) (a b : ℝ) : sh g a b 1 = g 1 + b := by simp [sh]
@[simp] lemma sh2 (g : R3) (a b : ℝ) : sh g a b 2 = g 2 := by simp [sh]

lemma dist_sh (g : R3) (a b : ℝ) : dist (sh g a b) g = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_R3]; simp

lemma closure_q_subset : closure (qPos ∪ qNeg) ⊆ {y : R3 | 0 ≤ y 1} := by
  refine closure_minimal ?_
    (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 3)).continuous)
  rintro y (h | h) <;> exact le_of_lt h.2

lemma qσ_ge_of_not_neg {y : R3} (h : y ∉ qNeg) : 1 ≤ qσ y := by
  unfold qσ; rw [indicator_of_notMem h]; have := Set.indicator_nonneg (s := qPos)
    (f := (1 : R3 → ℝ)) (fun _ _ => zero_le_one) y
  linarith

lemma qσ_le_of_not_pos {y : R3} (h : y ∉ qPos) : qσ y ≤ 1 := by
  unfold qσ; rw [indicator_of_notMem h]; have := Set.indicator_nonneg (s := qNeg)
    (f := (1 : R3 → ℝ)) (fun _ _ => zero_le_one) y
  linarith

theorem signAccessibleGlobal_quarter (μ : Measure R3) :
    SignAccessibleGlobal qσ μ (qPos ∪ qNeg) := by
  intro x hx ε hε G hGo hGD hxG
  have hx1 : 0 ≤ x 1 := closure_q_subset hx
  obtain ⟨g, hgB, hgG⟩ := mem_closure_iff.mp hxG (ball x (ε / 10)) isOpen_ball
    (mem_ball_self (by positivity))
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.mp hGo g hgG
  -- `g` lies strictly below the plane `y₁ = 0`
  have hg1 : g 1 < 0 := by
    by_contra hge; push Not at hge
    set a : ℝ := if 0 ≤ g 0 then s / 4 else -(s / 4)
    have ha : a ^ 2 = (s / 4) ^ 2 := by unfold a; split_ifs <;> ring
    have hmem : sh g a (s / 2) ∈ ball g s := by
      rw [mem_ball, dist_sh, ha]
      rw [Real.sqrt_lt' hs]; nlinarith
    have hD : sh g a (s / 2) ∈ qPos ∪ qNeg := by
      unfold a; split_ifs with h0
      · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
      · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
    exact hGD (hsG hmem) (subset_closure hD)
  set h : ℝ := - g 1 with hh
  have hh0 : 0 < h := by linarith
  have hgx : dist g x < ε / 10 := hgB
  have hhx : h < ε / 10 := by
    have : |g 1 - x 1| ≤ dist g x := by
      have := dist_sq_R3 g x
      rw [← Real.sqrt_sq dist_nonneg, this, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (g 0 - x 0), sq_nonneg (g 2 - x 2)])
    have := (abs_le.mp this).1; linarith
  -- the ball: radius `6h/5`, centre `g` moved by `±h` along `e₀`
  have key : ∀ t : ℝ, |t| = h → ball (sh g t 0) (6 * h / 5) ⊆ ball x ε ∧
      g ∈ ball (sh g t 0) (6 * h / 5) := by
    intro t ht
    have hdc : dist (sh g t 0) g = h := by
      rw [dist_sh]; simp [← ht, Real.sqrt_sq_eq_abs]
    refine ⟨ball_subset_ball' ?_, ?_⟩
    · linarith [dist_triangle (sh g t 0) g x]
    · rw [mem_ball, dist_comm, hdc]; linarith
  by_cases h0 : 0 ≤ g 0
  · obtain ⟨hsub, hgin⟩ := key h (abs_of_pos hh0)
    refine ⟨sh g h 0, 6 * h / 5, by positivity, hsub, ⟨g, hgin, hgG⟩,
      ⟨sh g h (11 * h / 10), ?_, Or.inl ⟨?_, ?_⟩⟩, Or.inl (ae_of_all _ fun z hz => ?_)⟩
    · rw [mem_ball, ← Real.sqrt_sq dist_nonneg, dist_sq_R3]
      simp only [Fin.isValue, sh0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sh1, add_zero, add_sub_cancel_left, zero_add, sh2]
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    · simp; linarith
    · simp; linarith
    · refine qσ_ge_of_not_neg fun hz' => ?_
      have hz2 := dist_sq_R3 z (sh g h 0)
      have hzl : dist z (sh g h 0) < 6 * h / 5 := hz
      simp at hz2
      obtain ⟨hz0, hz1⟩ := hz'
      nlinarith [sq_nonneg (z 2 - g 2), dist_nonneg (x := z) (y := sh g h 0)]
  · push Not at h0
    obtain ⟨hsub, hgin⟩ := key (-h) (by rw [abs_neg, abs_of_pos hh0])
    refine ⟨sh g (-h) 0, 6 * h / 5, by positivity, hsub, ⟨g, hgin, hgG⟩,
      ⟨sh g (-h) (11 * h / 10), ?_, Or.inr ⟨?_, ?_⟩⟩, Or.inr (ae_of_all _ fun z hz => ?_)⟩
    · rw [mem_ball, ← Real.sqrt_sq dist_nonneg, dist_sq_R3]
      simp only [Fin.isValue, sh0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sh1, add_zero, add_sub_cancel_left, zero_add, sh2]
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    · simp; linarith
    · simp; linarith
    · refine qσ_le_of_not_pos fun hz' => ?_
      have hz2 := dist_sq_R3 z (sh g (-h) 0)
      have hzl : dist z (sh g (-h) 0) < 6 * h / 5 := hz
      simp at hz2
      obtain ⟨hz0, hz1⟩ := hz'
      nlinarith [sq_nonneg (z 2 - g 2), dist_nonneg (x := z) (y := sh g (-h) 0)]

def lowerHalf : Set R3 := {y | y 1 < 0}

lemma isOpen_lowerHalf : IsOpen lowerHalf :=
  isOpen_lt (EuclideanSpace.proj (1 : Fin 3)).continuous continuous_const

lemma tendsto_line (y v : R3) : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
  have hc : Continuous (fun t : ℝ => y + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have := hc.tendsto 0
  simp only [zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma mem_closure_q {y : R3} (hy : 0 ≤ y 1) : y ∈ closure (qPos ∪ qNeg) := by
  set e : ℝ := if 0 ≤ y 0 then 1 else -1
  refine mem_closure_of_tendsto (tendsto_line y (sh 0 e 1)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  unfold e; split_ifs with h0
  · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
  · exact Or.inr ⟨by simp; push Not at h0; linarith, by simp; linarith⟩

lemma compl_closure_q : (closure (qPos ∪ qNeg))ᶜ = lowerHalf := by
  ext y; constructor
  · intro hy; by_contra h; exact hy (mem_closure_q (not_lt.mp h))
  · intro hy hcl; exact absurd (show (0:ℝ) ≤ y 1 from closure_q_subset hcl) (not_le.mpr hy)

lemma outerRegion_q {p : R3} (hp : p 1 < 0) : outerRegionOf (qPos ∪ qNeg) p = lowerHalf := by
  unfold outerRegionOf; rw [compl_closure_q]
  refine (connectedComponentIn_subset _ _).antisymm ?_
  have hconv : Convex ℝ lowerHalf := convex_halfSpace_lt
    (f := EuclideanSpace.proj (1 : Fin 3)) (EuclideanSpace.proj (1 : Fin 3)).isLinear 0
  exact hconv.isPreconnected.subset_connectedComponentIn hp subset_rfl

lemma zero_mem_frontier_lowerHalf : (0 : R3) ∈ frontier lowerHalf := by
  rw [isOpen_lowerHalf.frontier_eq]
  refine ⟨?_, by simp [lowerHalf]⟩
  refine mem_closure_of_tendsto (tendsto_line 0 (sh 0 0 (-1))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change (0 + t • sh 0 0 (-1) : R3) 1 < 0; simp; linarith

/-- The old condition fails: every ball about `0` holds both signs on sets of positive measure -/
theorem not_signSeparated_quarter : ¬ SignSeparated qσ volume lowerHalf := by
  intro hs
  obtain ⟨ε, hε, hsg⟩ := hs 0 zero_mem_frontier_lowerHalf
  have hpos : ∀ S : Set R3, IsOpen S → S ⊆ ball 0 ε → S.Nonempty →
      ¬ (∀ᵐ z ∂volume, z ∈ S → False) := by
    intro S hSo _ hne hae
    exact (hSo.measure_pos volume hne).ne' (by
      rw [ae_iff] at hae; simpa using hae)
  obtain ⟨r, hr4⟩ : ∃ r : ℝ, r = ε / 4 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr4]; positivity
  have hrd : dist (sh 0 r r) 0 < ε := by rw [dist_sh]; rw [Real.sqrt_lt' hε]; rw [hr4]; nlinarith
  have hrd' : dist (sh 0 (-r) r) 0 < ε := by
    rw [dist_sh]; rw [Real.sqrt_lt' hε]; rw [hr4]; nlinarith
  rcases hsg with h | h
  · -- a small ball inside `qNeg ∩ B(0,ε)` where `σ = 1/2`
    obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous
        (continuous_const (y := (0 : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ)))
        (EuclideanSpace.proj (1 : Fin 3)).continuous)))
      (sh 0 (-r) r) ⟨hrd', by simp; linarith, by simp; linarith⟩
    refine hpos (ball (sh 0 (-r) r) η) isOpen_ball (fun z hz => (hηB hz).1)
      ⟨_, mem_ball_self hη⟩ ?_
    filter_upwards [h] with z hz hzS
    have hzq : z ∈ qNeg := (hηB hzS).2
    have hzp : z ∉ qPos := fun hp => by have := hp.1; have := hzq.1; linarith
    have := hz (hηB hzS).1
    have e : qσ z = 1 + 0 - 1 / 2 * 1 := by
      unfold qσ; rw [indicator_of_mem hzq, indicator_of_notMem hzp]; rfl
    linarith
  · obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ)))
        (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ)))
        (EuclideanSpace.proj (1 : Fin 3)).continuous)))
      (sh 0 r r) ⟨hrd, by simp; linarith, by simp; linarith⟩
    refine hpos (ball (sh 0 r r) η) isOpen_ball (fun z hz => (hηB hz).1)
      ⟨_, mem_ball_self hη⟩ ?_
    filter_upwards [h] with z hz hzS
    have hzq : z ∈ qPos := (hηB hzS).2
    have hzp : z ∉ qNeg := fun hp => by have := hp.1; have := hzq.1; linarith
    have := hz (hηB hzS).1
    have e : qσ z = 1 + 1 - 1 / 2 * 0 := by
      unfold qσ; rw [indicator_of_mem hzq, indicator_of_notMem hzp]; rfl
    linarith

/-- **Touching-signs witness.** For the two quarter-spaces seen from any `p` with `p₁ < 0`, the
new condition holds on the outer region and sign separation fails there. -/
theorem quarter_touching_witness {p : R3} (hp : p 1 < 0) :
    SignAccessible qσ volume (qPos ∪ qNeg) (outerRegionOf (qPos ∪ qNeg) p) ∧
      ¬ SignSeparated qσ volume (outerRegionOf (qPos ∪ qNeg) p) := by
  refine ⟨signAccessible_of_global (signAccessibleGlobal_quarter volume) p, ?_⟩
  rw [outerRegion_q hp]; exact not_signSeparated_quarter

end MathlibExt.Analysis.Scattering.IndefiniteTouchingOuterSupport3D
