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
* Bounded witness inside `Q_L` (`bxP`, `bxN`, `bxσ`): two boxes `(0, a) × (-a, a)²` and
  `(-a, 0) × (-a, a)²`, `a = L/4`, touching along a square that reaches the outer boundary.
  `touching_boxes_witness` (any admissible `σ > 1` on `bxP`, `< 1` on `bxN`) and
  `touching_boxes_concrete` (`σ = 2, 1/2`): sign separation fails, `SignAccessible` holds, and
  through `twoSidedTest_iff_outer_support_touching` the test passes iff `C ⊇ [-a, a]³`.

## Scope and relation to Garde–Staboulis

Garde and Staboulis (2017, arXiv 1705.07372, Def. 2.5(ii)) ask that every neighbourhood of a point
of `∂D•` contain a ball meeting `∂D•` and missing `D⁺•` or `D⁻•`. Their proof of Thm 2.7(ii)
uses a ball of one sign inside a connected region that avoids the test set `C` and reaches the
boundary. We could not justify that step from Def. 2.5(ii), and `SignAccessible` is what we need
for it, stated without reference to `C`. We do not know whether Def. 2.5(ii) implies it.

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

/-! ## Bounded witness: two boxes touching along a square, inside the cube -/

section TouchingBoxes

variable (a : ℝ)

/-- The positive half `(0, a) × (-a, a)²`. -/
def bxP : Set R3 := {y | 0 < y 0 ∧ y 0 < a ∧ |y 1| < a ∧ |y 2| < a}
/-- The negative half `(-a, 0) × (-a, a)²`; it touches `bxP` along the square `{0} × [-a, a]²`. -/
def bxN : Set R3 := {y | -a < y 0 ∧ y 0 < 0 ∧ |y 1| < a ∧ |y 2| < a}
/-- The closed cube `[-a, a]³`. -/
def bxK : Set R3 := {y | |y 0| ≤ a ∧ |y 1| ≤ a ∧ |y 2| ≤ a}

/-- Clamp to `[-a, a]`. -/
noncomputable def clampA (t : ℝ) : ℝ := max (-a) (min t a)

variable {a}

lemma abs_clampA_le (ha : 0 ≤ a) (t : ℝ) : |clampA a t| ≤ a := by
  unfold clampA; rw [abs_le]; constructor <;>
    [exact le_max_left _ _; exact max_le (by linarith) (min_le_right _ _)]

lemma sq_sub_clampA_le (t y : ℝ) (hy : |y| ≤ a) : (t - clampA a t) ^ 2 ≤ (t - y) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  unfold clampA
  rcases le_total t a with h | h
  · rw [min_eq_left h]
    rcases le_total (-a) t with h' | h'
    · rw [max_eq_right h']
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [max_eq_left h']; nlinarith
  · rw [min_eq_right h, max_eq_right (by linarith)]; nlinarith

/-- Off the other half the clamped point is strictly nearer: `(t - clamp t)² < t² ≤ (t - z)²`
whenever `t ≠ 0` and `z t ≤ 0`. -/
lemma sq_sub_clampA_lt (ha : 0 < a) {t z : ℝ} (ht : t ≠ 0) (hz : z * t ≤ 0) :
    (t - clampA a t) ^ 2 < t ^ 2 ∧ t ^ 2 ≤ (t - z) ^ 2 := by
  refine ⟨?_, by nlinarith⟩
  unfold clampA
  rcases lt_or_gt_of_ne ht with h | h
  · rw [min_eq_left (by linarith)]
    rcases le_total (-a) t with h' | h'
    · rw [max_eq_right h']
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [max_eq_left h']; nlinarith
  · rw [max_eq_right (le_min (by linarith) (by linarith))]
    rcases le_total t a with h' | h'
    · rw [min_eq_left h']
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [min_eq_right h']; nlinarith

/-- The nearest point of the cube. -/
noncomputable def nearK (a : ℝ) (g : R3) : R3 :=
  !₂[clampA a (g 0), clampA a (g 1), clampA a (g 2)]

lemma dist_sq_eq_sum (g y : R3) :
    dist g y ^ 2 = (g 0 - y 0) ^ 2 + (g 1 - y 1) ^ 2 + (g 2 - y 2) ^ 2 := dist_sq_R3 g y

lemma nearK_mem (ha : 0 ≤ a) (g : R3) : nearK a g ∈ bxK a := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [nearK, abs_clampA_le ha]

lemma dist_nearK_le (g : R3) {y : R3} (hy : y ∈ bxK a) : dist g (nearK a g) ≤ dist g y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp ?_
  rw [dist_sq_eq_sum, dist_sq_eq_sum]
  simp only [nearK, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith [sq_sub_clampA_le (g 0) (y 0) hy.1, sq_sub_clampA_le (g 1) (y 1) hy.2.1,
    sq_sub_clampA_le (g 2) (y 2) hy.2.2]

lemma dist_nearK_lt (ha : 0 < a) (g : R3) (hg : g 0 ≠ 0) {z : R3} (hz : z ∈ bxK a)
    (hz0 : z 0 * g 0 ≤ 0) :
    dist g (nearK a g) ^ 2 + (g 0 ^ 2 - (g 0 - clampA a (g 0)) ^ 2) ≤ dist g z ^ 2 ∧
      0 < g 0 ^ 2 - (g 0 - clampA a (g 0)) ^ 2 := by
  obtain ⟨h1, h2⟩ := sq_sub_clampA_lt ha hg hz0
  refine ⟨?_, by linarith⟩
  rw [dist_sq_eq_sum, dist_sq_eq_sum]
  simp only [nearK, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith [sq_sub_clampA_le (g 1) (z 1) hz.2.1, sq_sub_clampA_le (g 2) (z 2) hz.2.2]

lemma bxP_union_subset : bxP a ∪ bxN a ⊆ bxK a := by
  rintro y (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
  · exact ⟨abs_le.mpr ⟨by linarith, h1.le⟩, h2.le, h3.le⟩
  · exact ⟨abs_le.mpr ⟨h0.le, by linarith⟩, h2.le, h3.le⟩

lemma isClosed_bxK : IsClosed (bxK a) := by
  have hc : ∀ i : Fin 3, Continuous fun y : R3 => |y i| := fun i =>
    (EuclideanSpace.proj i).continuous.abs
  have heq : bxK a = {y : R3 | |y 0| ≤ a} ∩ {y | |y 1| ≤ a} ∩ {y | |y 2| ≤ a} := by
    ext; simp [bxK, and_assoc]
  rw [heq]
  exact ((isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 1) continuous_const)).inter
    (isClosed_le (hc 2) continuous_const)

lemma bxK_subset_closure (ha : 0 < a) : bxK a ⊆ closure (bxP a ∪ bxN a) := by
  intro y hy
  set c : R3 := !₂[(if 0 ≤ y 0 then a / 2 else -(a / 2)), 0, 0]
  have hlim : Tendsto (fun t : ℝ => y + t • (c - y)) (𝓝[>] 0) (𝓝 y) := tendsto_line y (c - y)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
  have hcoord : ∀ i : Fin 3, (y + t • (c - y)) i = (1 - t) * y i + t * c i := by
    intro i; simp; ring
  have hi : ∀ i : Fin 3, i ≠ 0 → |(y + t • (c - y)) i| < a := by
    intro i hi0
    have hc0 : c i = 0 := by fin_cases i <;> simp [c] at hi0 ⊢
    rw [hcoord, hc0, mul_zero, add_zero, abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
    have : |y i| ≤ a := by fin_cases i <;> simp_all [bxK]
    nlinarith
  have hy0 := abs_le.mp hy.1
  by_cases h0 : 0 ≤ y 0
  · have hc : c 0 = a / 2 := by simp [c, h0]
    refine Or.inl ⟨?_, ?_, hi 1 (by decide), hi 2 (by decide)⟩ <;> rw [hcoord, hc] <;> nlinarith
  · have hc : c 0 = -(a / 2) := by simp [c, h0]
    push Not at h0
    refine Or.inr ⟨?_, ?_, hi 1 (by decide), hi 2 (by decide)⟩ <;> rw [hcoord, hc] <;> nlinarith

lemma closure_bx (ha : 0 < a) : closure (bxP a ∪ bxN a) = bxK a :=
  (closure_minimal (bxP_union_subset) isClosed_bxK).antisymm (bxK_subset_closure ha)

/-- Sign accessibility of the touching boxes, for any `σ` with `σ ≥ 1` a.e. off `bxN` and
`σ ≤ 1` a.e. off `bxP`. -/
theorem signAccessibleGlobal_bx (ha : 0 < a) {σ : R3 → ℝ} {μ : Measure R3}
    (hp : ∀ᵐ z ∂μ, z ∉ bxN a → 1 ≤ σ z) (hm : ∀ᵐ z ∂μ, z ∉ bxP a → σ z ≤ 1) :
    SignAccessibleGlobal σ μ (bxP a ∪ bxN a) := by
  intro x hx ε hε G hGo _ hxG
  rw [closure_bx ha] at hx
  -- a point `g ∈ G` near `x` off the plane `y₀ = 0`
  obtain ⟨g', hg'B, hg'G⟩ := _root_.mem_closure_iff.mp hxG (ball x (ε / 3)) isOpen_ball
    (mem_ball_self (by positivity))
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.mp (hGo.inter isOpen_ball) g' ⟨hg'G, hg'B⟩
  obtain ⟨g, ⟨hgG, hgB⟩, hg0⟩ : ∃ g ∈ G ∩ ball x (ε / 3), g 0 ≠ 0 := by
    by_cases h : g' 0 = 0
    · refine ⟨sh g' (s / 2) 0, hsG ?_, by rw [sh0, h, zero_add]; positivity⟩
      rw [mem_ball, dist_sh, show (s / 2) ^ 2 + (0 : ℝ) ^ 2 = (s / 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]; linarith
    · exact ⟨g', ⟨hg'G, hg'B⟩, h⟩
  have hgx : dist g x < ε / 3 := hgB
  set d := dist g (nearK a g)
  set Δ := g 0 ^ 2 - (g 0 - clampA a (g 0)) ^ 2
  have hd0 : 0 ≤ d := dist_nonneg
  have hdx : d ≤ dist g x := dist_nearK_le g hx
  have hΔ : 0 < Δ := by
    have := (sq_sub_clampA_lt ha hg0 (z := 0) (by simp)).1; simp only [Δ]; linarith
  set r := min (Real.sqrt (d ^ 2 + Δ / 2)) (d + ε / 3)
  have hdr : d < r := lt_min ((Real.lt_sqrt hd0).mpr (by linarith)) (by linarith)
  have hr0 : 0 < r := hd0.trans_lt hdr
  have hfar : ∀ z ∈ bxK a, z 0 * g 0 ≤ 0 → z ∉ ball g r := by
    intro z hz hz0 hzB
    have h1 := (dist_nearK_lt ha g hg0 hz hz0).1
    have h2 : dist z g < Real.sqrt (d ^ 2 + Δ / 2) := lt_of_lt_of_le hzB (min_le_left _ _)
    rw [dist_comm] at h2
    have h3 := (Real.lt_sqrt dist_nonneg).mp h2
    linarith
  obtain ⟨e, heB, heD⟩ := _root_.mem_closure_iff.mp
    (bxK_subset_closure ha (nearK_mem ha.le g)) (ball g r) isOpen_ball
    (by rw [mem_ball, dist_comm]; exact hdr)
  refine ⟨g, r, hr0, fun z hz => ?_, ⟨g, mem_ball_self hr0, hgG⟩, ⟨e, heB, heD⟩, ?_⟩
  · have hzr : dist z g < r := hz
    have : r ≤ d + ε / 3 := min_le_right _ _
    rw [mem_ball]; linarith [dist_triangle z g x]
  rcases lt_or_gt_of_ne hg0 with h | h
  · refine Or.inr ?_
    filter_upwards [hm] with z hz hzB
    refine hz fun hzP => hfar z (bxP_union_subset (Or.inl hzP)) ?_ hzB
    nlinarith [hzP.1]
  · refine Or.inl ?_
    filter_upwards [hp] with z hz hzB
    refine hz fun hzN => hfar z (bxP_union_subset (Or.inr hzN)) ?_ hzB
    nlinarith [hzN.2.1]

/-- Open half-space `{y_i > c}` or `{y_i < -c}`. -/
lemma isPreconnected_halfGt (i : Fin 3) (c : ℝ) : IsPreconnected {y : R3 | c < y i} :=
  (convex_halfSpace_gt (EuclideanSpace.proj i).isLinear c).isPreconnected

lemma isPreconnected_halfLt (i : Fin 3) (c : ℝ) : IsPreconnected {y : R3 | y i < c} :=
  (convex_halfSpace_lt (EuclideanSpace.proj i).isLinear c).isPreconnected

/-- The complement of the cube is preconnected (a chain of six half-spaces). -/
theorem isPreconnected_compl_bxK (ha : 0 < a) : IsPreconnected (bxK a)ᶜ := by
  have heq : (bxK a)ᶜ = (((({y : R3 | a < y 0} ∪ {y | a < y 1}) ∪ {y | y 1 < -a}) ∪
      {y | a < y 2}) ∪ {y | y 2 < -a}) ∪ {y | y 0 < -a} := by
    ext y
    simp only [bxK, mem_compl_iff, mem_ofPred_eq, mem_union, abs_le, not_and_or, not_le]
    constructor
    · rintro ((h | h) | (h | h) | (h | h)) <;> simp_all
    · rintro (((((h | h) | h) | h) | h) | h) <;> simp_all
  rw [heq]
  refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_ (IsPreconnected.union' ?_
    (IsPreconnected.union' ?_ (IsPreconnected.union' ?_ (isPreconnected_halfGt 0 a)
      (isPreconnected_halfGt 1 a)) (isPreconnected_halfLt 1 (-a))) (isPreconnected_halfGt 2 a))
      (isPreconnected_halfLt 2 (-a))) (isPreconnected_halfLt 0 (-a))
  · exact ⟨!₂[-(2 * a), 2 * a, 0], Or.inl (Or.inl (Or.inl (Or.inr (by simp; linarith)))),
      by simp; linarith⟩
  · exact ⟨!₂[2 * a, 0, -(2 * a)], Or.inl (Or.inl (Or.inl (by simp; linarith))),
      by simp; linarith⟩
  · exact ⟨!₂[2 * a, 0, 2 * a], Or.inl (Or.inl (by simp; linarith)),
      by simp; linarith⟩
  · exact ⟨!₂[2 * a, -(2 * a), 0], Or.inl (by simp; linarith), by simp; linarith⟩
  · exact ⟨!₂[2 * a, 2 * a, 0], by simp; linarith, by simp; linarith⟩

/-- Seen from any point off the cube, the outer region of the two boxes is the complement of the
cube. -/
theorem outerRegion_bx (ha : 0 < a) {p : R3} (hp : p ∉ bxK a) :
    outerRegionOf (bxP a ∪ bxN a) p = (bxK a)ᶜ := by
  unfold outerRegionOf; rw [closure_bx ha]
  exact (connectedComponentIn_subset _ _).antisymm
    ((isPreconnected_compl_bxK ha).subset_connectedComponentIn hp subset_rfl)

/-- The midpoint `(0, a, 0)` of an edge of the touching square is on the outer boundary. -/
lemma edge_mem_frontier (ha : 0 < a) : (!₂[0, a, 0] : R3) ∈ frontier (bxK a)ᶜ := by
  rw [isClosed_bxK.isOpen_compl.frontier_eq]
  refine ⟨?_, fun h => h ⟨by simp; linarith, by simp [abs_of_pos ha], by simp; linarith⟩⟩
  refine mem_closure_of_tendsto (tendsto_line _ !₂[0, 1, 0]) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  intro h
  have := (abs_le.mp h.2.1).2
  simp at this; linarith

lemma isOpen_bxP : IsOpen (bxP a) := by
  have hc : ∀ i : Fin 3, Continuous fun y : R3 => y i := fun i => (EuclideanSpace.proj i).continuous
  exact (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const)))

lemma isOpen_bxN : IsOpen (bxN a) := by
  have hc : ∀ i : Fin 3, Continuous fun y : R3 => y i := fun i => (EuclideanSpace.proj i).continuous
  exact (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const)))

/-- The cube `[-L/4, L/4]³` lies in `Q_L`. -/
lemma bxK_subset_box {L : ℝ} (hL : 0 < L) : bxK (L / 4) ⊆ boxSetND b3 L := by
  intro y hy j
  rw [EuclideanSpace.basisFun_inner]
  have : |y j| ≤ L / 4 := by fin_cases j <;> simp_all [bxK]
  obtain ⟨h1, h2⟩ := abs_le.mp this
  exact ⟨by linarith, by linarith⟩

lemma not_ae_false_of_open {L : ℝ} {S : Set R3} (hSo : IsOpen S)
    (hS : S ⊆ boxSetND b3 L) (hne : S.Nonempty) : ¬ (∀ᵐ z ∂(μBox3 L), z ∈ S → False) := by
  intro hae
  have h0 : μBox3 L S = 0 := by rw [ae_iff] at hae; simpa using hae
  rw [Measure.restrict_apply hSo.measurableSet,
    Set.inter_eq_left.mpr hS] at h0
  exact (hSo.measure_pos volume hne).ne' h0

/-- **Sign separation fails for the touching boxes** at the edge midpoint `(0, a, 0)`, for every
`σ` that is `> 1` on `bxP` and `< 1` on `bxN` a.e. -/
theorem not_signSeparated_bx {L : ℝ} (ha : 0 < a) (hbox : bxK a ⊆ boxSetND b3 L)
    {σ : R3 → ℝ} (hP : ∀ᵐ z ∂(μBox3 L), z ∈ bxP a → 1 < σ z)
    (hN : ∀ᵐ z ∂(μBox3 L), z ∈ bxN a → σ z < 1) :
    ¬ SignSeparated σ (μBox3 L) (bxK a)ᶜ := by
  intro hs
  obtain ⟨ε, hε, hsg⟩ := hs _ (edge_mem_frontier ha)
  obtain ⟨r, hr4⟩ : ∃ r : ℝ, r = min ε a / 4 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr4]; positivity
  have hrε : r ≤ ε / 4 := by rw [hr4]; linarith [min_le_left ε a]
  have hra : r ≤ a / 4 := by rw [hr4]; linarith [min_le_right ε a]
  -- the points `(±r, a - r, 0)`
  have hdist : ∀ u : ℝ, |u| = r → dist (!₂[u, a - r, 0] : R3) !₂[0, a, 0] < ε := by
    intro u hu
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_R3, Real.sqrt_lt' hε]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have : u ^ 2 = r ^ 2 := by rw [← sq_abs, hu]
    nlinarith
  have hmem : ∀ u : ℝ, |u| = r → |(!₂[u, a - r, 0] : R3) 1| < a ∧
      |(!₂[u, a - r, 0] : R3) 2| < a := by
    intro u _; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, abs_zero]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, ha⟩
  have hu : |r| = r := abs_of_pos hr
  have hu' : |-r| = r := by rw [abs_neg, hu]
  rcases hsg with h | h
  · obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_bxN) _
      ⟨hdist (-r) hu', by simp; linarith, by simpa using hr, hmem (-r) hu'⟩
    refine not_ae_false_of_open isOpen_ball
      (fun z hz => hbox <| bxP_union_subset (Or.inr (hηB hz).2)) ⟨_, mem_ball_self hη⟩ ?_
    filter_upwards [h, hN] with z h1 h2 hz
    linarith [h1 (hηB hz).1, h2 (hηB hz).2]
  · obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_bxP) _
      ⟨hdist r hu, by simp; linarith, by simp; linarith, hmem r hu⟩
    refine not_ae_false_of_open isOpen_ball
      (fun z hz => hbox <| bxP_union_subset (Or.inl (hηB hz).2)) ⟨_, mem_ball_self hη⟩ ?_
    filter_upwards [h, hP] with z h1 h2 hz
    linarith [h1 (hηB hz).1, h2 (hηB hz).2]

/-- **Bounded touching-signs witness, through the full theorem.** Two boxes `bxP`, `bxN` of side
`L/4`-scale inside `Q_L`, touching along a square that reaches the outer boundary. For every
measurable `σ` bounded in `[c_min, C_max]` with `σ > 1` on `bxP`, `σ < 1` on `bxN` and `σ = 1`
elsewhere (a.e.), and every `p` outside the closed cube: sign separation fails on the outer
region, sign accessibility holds, and for every closed `C ∌ p` with connected complement the
two-sided test passes for some `α` iff `C ⊇ [-L/4, L/4]³`. -/
theorem touching_boxes_witness {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc : c_min ≤ 1) (hC : 1 ≤ C_max) {σ : R3 → ℝ} (hσm : Measurable σ)
    (hσb : ∀ᵐ x ∂(μBox3 L), c_min ≤ σ x ∧ σ x ≤ C_max)
    (hP : ∀ᵐ z ∂(μBox3 L), z ∈ bxP (L / 4) → 1 < σ z)
    (hN : ∀ᵐ z ∂(μBox3 L), z ∈ bxN (L / 4) → σ z < 1)
    (hoff : ∀ᵐ z ∂(μBox3 L), z ∉ bxP (L / 4) ∪ bxN (L / 4) → σ z = 1)
    {p : R3} (hp : p ∉ closedBox3 L) :
    ¬ SignSeparated σ (μBox3 L) (outerRegionOf (bxP (L / 4) ∪ bxN (L / 4)) p) ∧
      SignAccessible σ (μBox3 L) (bxP (L / 4) ∪ bxN (L / 4))
        (outerRegionOf (bxP (L / 4) ∪ bxN (L / 4)) p) ∧
      ∀ C : Set R3, IsClosed C → p ∉ C → IsPreconnected Cᶜ →
        ((∃ α, TwoSidedTestPasses hL hc_min (isMeasurableAnisoElliptic_one hc hC)
            (isMeasurableAnisoElliptic_isoMat3 hσm.aestronglyMeasurable hσb) C α) ↔
          bxK (L / 4) ⊆ C) := by
  set a := L / 4
  have ha : 0 < a := by positivity
  have hpK : p ∉ bxK a := fun h =>
    hp (boxSetND_subset_closedBox3 L (bxK_subset_box hL h))
  have hO := outerRegion_bx ha hpK
  have hdisj : ∀ z, z ∈ bxP a → z ∉ bxN a := fun z hz hz' => by linarith [hz.1, hz'.2.1]
  have hge : ∀ᵐ z ∂(μBox3 L), z ∉ bxN a → 1 ≤ σ z := by
    filter_upwards [hP, hoff] with z h1 h2 hz
    by_cases hzP : z ∈ bxP a
    · exact (h1 hzP).le
    · exact (h2 (by rintro (h | h) <;> contradiction)).ge
  have hle : ∀ᵐ z ∂(μBox3 L), z ∉ bxP a → σ z ≤ 1 := by
    filter_upwards [hN, hoff] with z h1 h2 hz
    by_cases hzN : z ∈ bxN a
    · exact (h1 hzN).le
    · exact (h2 (by rintro (h | h) <;> contradiction)).le
  have hacc := signAccessible_of_global (signAccessibleGlobal_bx ha hge hle) p
  refine ⟨by rw [hO]; exact not_signSeparated_bx ha (bxK_subset_box hL) hP hN, hacc,
    fun C hCc hpC hCconn => ?_⟩
  have hon : ∀ᵐ z ∂(μBox3 L), z ∈ bxP a ∪ bxN a → σ z ≠ 1 := by
    filter_upwards [hP, hN] with z h1 h2 hz
    rcases hz with hz | hz
    · exact (h1 hz).ne'
    · exact (h2 hz).ne
  have key := twoSidedTest_iff_outer_support_touching hL hc_min hc hC hσm hσb
    (isMeasurableAnisoElliptic_isoMat3 hσm.aestronglyMeasurable hσb)
    (isOpen_bxP.union isOpen_bxN) ((bxP_union_subset).trans (bxK_subset_box hL)) hon hoff hp
    hacc hCc hpC hCconn
  rwa [hO, compl_compl] at key

/-- The concrete conductivity `2` on `bxP`, `1/2` on `bxN`, `1` elsewhere. -/
noncomputable def bxσ (a : ℝ) (y : R3) : ℝ :=
  1 + (bxP a).indicator 1 y - (1 / 2) * (bxN a).indicator 1 y

lemma bxσ_cases (a : ℝ) (y : R3) :
    (y ∈ bxP a → bxσ a y = 2) ∧ (y ∈ bxN a → bxσ a y = 1 / 2) ∧
      (y ∉ bxP a ∪ bxN a → bxσ a y = 1) := by
  have hdisj : y ∈ bxP a → y ∉ bxN a := fun hz hz' => by linarith [hz.1, hz'.2.1]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [bxσ, indicator_of_mem h, indicator_of_notMem (hdisj h)]; norm_num
  · rw [bxσ, indicator_of_mem h, indicator_of_notMem (fun h' => hdisj h' h)]; norm_num
  · rw [bxσ, indicator_of_notMem (fun h' => h (Or.inl h')),
      indicator_of_notMem (fun h' => h (Or.inr h'))]; norm_num

lemma measurable_bxσ (a : ℝ) : Measurable (bxσ a) :=
  (measurable_const.add (measurable_one.indicator isOpen_bxP.measurableSet)).sub
    (measurable_const.mul (measurable_one.indicator isOpen_bxN.measurableSet))

lemma bxσ_bounds (a : ℝ) (y : R3) : 1 / 2 ≤ bxσ a y ∧ bxσ a y ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := bxσ_cases a y
  by_cases hP : y ∈ bxP a
  · rw [h1 hP]; norm_num
  · by_cases hN : y ∈ bxN a
    · rw [h2 hN]; norm_num
    · rw [h3 (by rintro (h | h) <;> contradiction)]; norm_num

/-- **Concrete instance**: `σ = 2` on `bxP`, `1/2` on `bxN`, `1` elsewhere in `Q_L`. -/
theorem touching_boxes_concrete {L : ℝ} (hL : 0 < L) {p : R3} (hp : p ∉ closedBox3 L) :
    ¬ SignSeparated (bxσ (L / 4)) (μBox3 L) (outerRegionOf (bxP (L / 4) ∪ bxN (L / 4)) p) ∧
      SignAccessible (bxσ (L / 4)) (μBox3 L) (bxP (L / 4) ∪ bxN (L / 4))
        (outerRegionOf (bxP (L / 4) ∪ bxN (L / 4)) p) ∧
      ∀ C : Set R3, IsClosed C → p ∉ C → IsPreconnected Cᶜ →
        ((∃ α, TwoSidedTestPasses hL (by norm_num : (0 : ℝ) < 1 / 2)
            (isMeasurableAnisoElliptic_one (by norm_num) (by norm_num))
            (isMeasurableAnisoElliptic_isoMat3 (measurable_bxσ (L / 4)).aestronglyMeasurable
              (ae_of_all _ (bxσ_bounds (L / 4)))) C α) ↔
          bxK (L / 4) ⊆ C) :=
  touching_boxes_witness hL (by norm_num) (by norm_num) (by norm_num) (measurable_bxσ _)
    (ae_of_all _ (bxσ_bounds _))
    (ae_of_all _ fun z hz => by rw [(bxσ_cases _ z).1 hz]; norm_num)
    (ae_of_all _ fun z hz => by rw [(bxσ_cases _ z).2.1 hz]; norm_num)
    (ae_of_all _ fun z hz => (bxσ_cases _ z).2.2 hz) hp

end TouchingBoxes

end MathlibExt.Analysis.Scattering.IndefiniteTouchingOuterSupport3D
