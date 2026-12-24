/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepAssemble
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepLine
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqOneQuarter
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularFinal

/-!
# `hdata` and eq. `(one)` for the pinned odd function `oddQ`

The pinned odd-order configuration (`OddConfig`, `AngularPinned`) with smooth outer tests, rotated
by a real angle `x` with `|x| ≤ a₀`, `a₀ + π/128 < π/2`, over the coordinate mirror `x_i = 0`:

* `oddL`, `oddR`: the outer base tests (left group rotated and reflected, right group rotated);
* `exists_oddMargin`: they keep a height `η > 0` over the mirror, uniformly in the angle;
* `exists_oddBox`: hence, for scales `h ≤ 1/4`, `7h/2 ≤ η`, they satisfy `OffsetBox` with boxes
  uniform in the angle and the scale;
* `oddQ_eq`: `oddQ` is the planar integral of the separated kernel with Qiu's profile
  `lineProfile`;
* `exists_hdata_odd`: **the `hdata` of `eq_one_qiuAt_quarter` for `oddQ`**, from the values of the
  strip vectors at real angles only;
* `OddStripInputs`, `eqOne_of_stripInputs`: **eq. `(one)` for `oddQ`** in the shape of
  `PinnedEq.eqOne`, from the strip vectors.

The smoothness of the outer tests is a hypothesis: `GroupData` asks only for continuous tests, for
which the offset vectors have no offset derivatives.

Credit: Qiu, arXiv:2612.26587 (`sec:odd`, eq.(one)).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set
open StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.AngularInduction (OddConfig GroupData negSector posSector tanδ rotTests
  oddQ perOdd_holds ContourGrowth qiuμ)
open scoped ENNReal ContDiff Real

variable {d : ℕ} {i j : Fin d}

/-! ## Separation of finitely many compactly supported tests -/

/-- Continuous compactly supported tests with pairwise disjoint closed supports are
`δ`-separated for some `δ > 0`. -/
theorem exists_sepProdTest {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ} (hc : ∀ l, Continuous (g l))
    (hg : ∀ l, HasCompactSupport (g l))
    (hs : Pairwise fun a b => Disjoint (tsupport (g a)) (tsupport (g b))) :
    ∃ δ : ℝ, 0 < δ ∧ SepProdTest δ g := by
  have h : ∀ a b, a ≠ b → ∃ δ : ℝ, 0 < δ ∧ ∀ y y', g a y ≠ 0 → g b y' ≠ 0 → δ ≤ dist y y' := by
    intro a b hab
    obtain ⟨δ, hδ, hd⟩ := (hs hab).exists_cthickenings (hg a).isCompact (isClosed_tsupport _)
    refine ⟨δ, hδ, fun y y' hy hy' => ?_⟩
    by_contra hlt
    have h1 : y ∈ Metric.cthickening δ (tsupport (g a)) :=
      Metric.self_subset_cthickening _ (subset_tsupport _ hy)
    have h2 : y ∈ Metric.cthickening δ (tsupport (g b)) :=
      Metric.mem_cthickening_of_dist_le _ y' _ _ (subset_tsupport _ hy') (not_le.1 hlt).le
    exact Set.disjoint_left.1 hd h1 h2
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ a b, a ≠ b → ∀ y y', g a y ≠ 0 → g b y' ≠ 0 →
      δ ≤ dist y y' := by
    refine (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Ioi (0 : ℝ)) => (hr : 0 < r)).and
      (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_)
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => absurd hab h
    · obtain ⟨δ, hδ, hd⟩ := h a b hab
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr _ y y' hy hy'
      exact hr.2.le.trans (hd y y' hy hy')
  obtain ⟨δ, hδ, hd⟩ := hev.exists
  exact ⟨δ, hδ, hc, hd⟩

/-! ## Rotated tests -/

section Rot

variable (hij : i ≠ j)

/-- The rotation as a homeomorphism. -/
noncomputable def planeRotHomeo (hij : i ≠ j) (s : ℝ) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := planeRot i j s
  invFun := planeRot i j (-s)
  left_inv z := by rw [planeRot_add hij, neg_add_cancel, planeRot_zero]
  right_inv z := by rw [planeRot_add hij, add_neg_cancel, planeRot_zero]
  continuous_toFun := contDiff_planeRot.continuous.comp (Continuous.prodMk_right s)
  continuous_invFun := contDiff_planeRot.continuous.comp (Continuous.prodMk_right (-s))

include hij in
/-- A point of the closed support of a rotated test is the rotation of a support point. -/
theorem mem_tsupport_rotTests {m : ℕ} {g : Fin m → (Fin d → ℝ) → ℝ} {x : ℝ} {l : Fin m}
    {y : Fin d → ℝ} (hy : y ∈ tsupport (rotTests i j g x l)) :
    planeRot i j (-x) y ∈ tsupport (g l) :=
  tsupport_comp_subset_preimage (g l) (planeRotHomeo hij (-x)).continuous hy

include hij in
theorem hasCompactSupport_rotTests {m : ℕ} {g : Fin m → (Fin d → ℝ) → ℝ} {l : Fin m}
    (hg : HasCompactSupport (g l)) (x : ℝ) : HasCompactSupport (rotTests i j g x l) :=
  hg.comp_homeomorph (planeRotHomeo hij (-x))

theorem contDiff_rotTests {m : ℕ} {g : Fin m → (Fin d → ℝ) → ℝ} {l : Fin m}
    (hg : ContDiff ℝ ∞ (g l)) (x : ℝ) : ContDiff ℝ ∞ (rotTests i j g x l) := by
  have h : ContDiff ℝ ∞ fun z : Fin d → ℝ => ((-x, z) : ℝ × (Fin d → ℝ)) :=
    contDiff_const.prodMk contDiff_id
  have h2 := (contDiff_planeRot (i := i) (j := j)).comp h
  exact hg.comp h2

include hij in
theorem disjoint_rotTests {m m' : ℕ} {g : Fin m → (Fin d → ℝ) → ℝ}
    {g' : Fin m' → (Fin d → ℝ) → ℝ} {l : Fin m} {l' : Fin m'}
    (h : Disjoint (tsupport (g l)) (tsupport (g' l'))) (x : ℝ) :
    Disjoint (tsupport (rotTests i j g x l)) (tsupport (rotTests i j g' x l')) :=
  Set.disjoint_left.2 fun _ h1 h2 =>
    Set.disjoint_left.1 h (mem_tsupport_rotTests hij h1) (mem_tsupport_rotTests hij h2)

/-- The rotated height of a sector point is positive for `|x| + π/128 < π/2`. -/
theorem planeRot_height_pos {x : ℝ} (hx : |x| + π / 128 < π / 2) {z : Fin d → ℝ}
    (hz : 0 < z i) (hzj : |z j| < tanδ * z i) : 0 < planeRot i j x z i := by
  rw [planeRot_i]
  have hπ := Real.pi_pos
  have hcδ : 0 < Real.cos (π / 128) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsum : 0 < Real.cos (|x| + π / 128) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x], hx⟩
  have hs0 : 0 ≤ Real.sin |x| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) (by linarith)
  have hsx : |Real.sin x| = Real.sin |x| := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hs0 ⊢
    · exact abs_of_nonneg hs0
    · rw [Real.sin_neg] at hs0 ⊢; exact abs_of_nonpos (by linarith)
  have hkey : 0 < Real.cos x - tanδ * Real.sin |x| := by
    have : (Real.cos x - tanδ * Real.sin |x|) * Real.cos (π / 128) =
        Real.cos (|x| + π / 128) := by
      rw [Real.cos_add, Real.cos_abs, tanδ, Real.tan_eq_sin_div_cos]
      field_simp
    exact pos_of_mul_pos_left (by rw [this]; exact hsum) hcδ.le
  have h1 : Real.sin x * z j ≤ Real.sin |x| * (tanδ * z i) := by
    calc Real.sin x * z j ≤ |Real.sin x| * |z j| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ Real.sin |x| * (tanδ * z i) := by rw [hsx]; exact mul_le_mul_of_nonneg_left hzj.le hs0
  nlinarith

end Rot

/-! ## The outer base tests of the odd configuration -/

section Odd

variable {m : ℕ} (c : OddConfig d m i j)

/-- **The left base tests**: the left group rotated by `x`, reflected into the positive half. -/
noncomputable def oddL (x : ℝ) : Fin m → (Fin d → ℝ) → ℝ :=
  fun l y => rotTests i j c.gm.g x l ((ChartMirror.coord i).real.τ y)

/-- **The right base tests**: the right group rotated by `x`. -/
noncomputable def oddR (x : ℝ) : Fin m → (Fin d → ℝ) → ℝ := rotTests i j c.gp.g x

theorem coord_tau_i (z : Fin d → ℝ) : (ChartMirror.coord i).real.τ z i = -z i := by
  simp [ChartMirror.real, coordReal]

theorem abs_coord_tau (z : Fin d → ℝ) (l : Fin d) :
    |(ChartMirror.coord i).real.τ z l| = |z l| := by
  simp only [ChartMirror.real, coordReal]
  split_ifs <;> simp

theorem contDiff_coord_tau : ContDiff ℝ ∞ (ChartMirror.coord i : ChartMirror d).real.τ := by
  refine contDiff_pi.2 fun l => ?_
  simp only [ChartMirror.real, coordReal]
  split_ifs <;> fun_prop

/-- The reflection as a homeomorphism. -/
noncomputable def tauHomeo (c : ChartMirror d) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
  ⟨⟨c.real.τ, c.real.τ, c.tau_tau, c.tau_tau⟩, c.real.cont, c.real.cont⟩

theorem oddL_tau (x : ℝ) :
    (fun l y => oddL c x l ((ChartMirror.coord i).real.τ y)) = rotTests i j c.gm.g x := by
  funext l y; rw [oddL, ChartMirror.tau_tau]

variable (hij : i ≠ j)

include hij in
theorem hasCompactSupport_oddL (x : ℝ) (l : Fin m) : HasCompactSupport (oddL c x l) :=
  (hasCompactSupport_rotTests hij (c.gm.cpt l) x).comp_homeomorph (tauHomeo (.coord i))

include hij in
theorem hasCompactSupport_oddR (x : ℝ) (l : Fin m) : HasCompactSupport (oddR c x l) :=
  hasCompactSupport_rotTests hij (c.gp.cpt l) x

theorem contDiff_oddL (hs : ∀ l, ContDiff ℝ ∞ (c.gm.g l)) (x : ℝ) (l : Fin m) :
    ContDiff ℝ ∞ (oddL c x l) := (contDiff_rotTests (hs l) x).comp contDiff_coord_tau

theorem contDiff_oddR (hs : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) (x : ℝ) (l : Fin m) :
    ContDiff ℝ ∞ (oddR c x l) := contDiff_rotTests (hs l) x

include hij in
/-- A point of the closed support of `oddL` is the reflected rotation of a support point. -/
theorem mem_tsupport_oddL {x : ℝ} {l : Fin m} {y : Fin d → ℝ} (hy : y ∈ tsupport (oddL c x l)) :
    planeRot i j (-x) ((ChartMirror.coord i).real.τ y) ∈ tsupport (c.gm.g l) :=
  mem_tsupport_rotTests hij
    (tsupport_comp_subset_preimage (rotTests i j c.gm.g x l) (tauHomeo (.coord i)).continuous hy)

/-- Rotated heights of finitely many compact sets keep a uniform margin if they are positive. -/
theorem exists_margin {K : Fin m → Set (Fin d → ℝ)} (hK : ∀ l, IsCompact (K l)) {a₀ s : ℝ}
    (hpos : ∀ x, |x| ≤ a₀ → ∀ l, ∀ z ∈ K l, 0 < s * planeRot i j x z i) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, |x| ≤ a₀ → ∀ l, ∀ z ∈ K l, η ≤ s * planeRot i j x z i := by
  have hcont : Continuous fun p : ℝ × (Fin d → ℝ) => s * planeRot i j p.1 p.2 i :=
    continuous_const.mul ((continuous_apply i).comp contDiff_planeRot.continuous)
  have h : ∀ l, ∃ η : ℝ, 0 < η ∧ ∀ x, |x| ≤ a₀ → ∀ z ∈ K l, η ≤ s * planeRot i j x z i := by
    intro l
    rcases (Icc (-a₀) a₀ ×ˢ K l).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx z hz => ?_⟩
      have : (x, z) ∈ Icc (-a₀) a₀ ×ˢ K l := ⟨abs_le.1 hx, hz⟩
      rw [he] at this; exact absurd this (notMem_empty _)
    · obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod (hK l)).exists_isMinOn hne hcont.continuousOn
      exact ⟨_, hpos p.1 (abs_le.2 hp.1) l p.2 hp.2,
        fun x hx z hz => hmin (a := (x, z)) ⟨abs_le.1 hx, hz⟩⟩
  choose η hη0 hη using h
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact ⟨1, one_pos, fun _ _ l => isEmptyElim l⟩
  · obtain ⟨l₀, hl₀⟩ := Finite.exists_min η
    exact ⟨η l₀, hη0 l₀, fun x hx l z hz => (hl₀ l).trans (hη l x hx z hz)⟩

include hij in
/-- **The uniform margin of the rotated outer supports** over the mirror. -/
theorem exists_oddMargin {a₀ : ℝ} (ha : a₀ + π / 128 < π / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, |x| ≤ a₀ → ∀ l,
      (∀ y ∈ tsupport (oddL c x l), η ≤ y i) ∧ ∀ y ∈ tsupport (oddR c x l), η ≤ y i := by
  obtain ⟨η₁, h1, hm⟩ := exists_margin (i := i) (j := j) (K := fun l => tsupport (c.gm.g l))
    (fun l => (c.gm.cpt l).isCompact) (a₀ := a₀) (s := -1) (fun x hx l z hz => by
      obtain ⟨hz1, hz2⟩ := c.gm.sub l hz
      have := planeRot_height_pos (i := i) (j := j) (x := x) (z := -z) (by linarith)
        (by simpa using hz1) (by simpa using hz2)
      rw [planeRot_i] at this ⊢
      simp only [Pi.neg_apply] at this; linarith)
  obtain ⟨η₂, h2, hp⟩ := exists_margin (i := i) (j := j) (K := fun l => tsupport (c.gp.g l))
    (fun l => (c.gp.cpt l).isCompact) (a₀ := a₀) (s := 1) (fun x hx l z hz => by
      obtain ⟨hz1, hz2⟩ := c.gp.sub l hz
      rw [one_mul]
      exact planeRot_height_pos (by linarith) hz1 hz2)
  have hback : ∀ (x : ℝ) (y : Fin d → ℝ),
      planeRot i j x (planeRot i j (-x) y) = y := fun x y => by
    rw [planeRot_add hij, add_neg_cancel, planeRot_zero]
  refine ⟨min η₁ η₂, lt_min h1 h2, fun x hx l => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · have := hm x hx l _ (mem_tsupport_oddL c hij hy)
    rw [hback, coord_tau_i] at this
    exact (min_le_left _ _).trans (by linarith)
  · have := hp x hx l _ (mem_tsupport_rotTests hij hy)
    rw [hback] at this
    exact (min_le_right _ _).trans (by linarith)

include hij in
/-- The rotated outer supports stay in one cube at every angle. -/
theorem exists_oddCube : ∃ B : ℝ, 0 ≤ B ∧ ∀ x l,
    (∀ y ∈ tsupport (oddL c x l), ∀ k, |y k| ≤ B) ∧
      ∀ y ∈ tsupport (oddR c x l), ∀ k, |y k| ≤ B := by
  have h : ∀ g : Fin m → (Fin d → ℝ) → ℝ, (∀ l, HasCompactSupport (g l)) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ l, ∀ z ∈ tsupport (g l), ∀ k, |z k| ≤ B := fun g hg => by
    choose R hR using fun l => (hg l).isCompact.isBounded.exists_norm_le
    refine ⟨∑ l, |R l|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun l z hz k => ?_⟩
    have h1 := norm_le_pi_norm z k
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((hR l z hz).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |R l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))))
  obtain ⟨B₁, h1, hB₁⟩ := h _ c.gm.cpt
  obtain ⟨B₂, h2, hB₂⟩ := h _ c.gp.cpt
  refine ⟨2 * (B₁ + B₂), by positivity, fun x l => ⟨fun y hy k => ?_, fun y hy k => ?_⟩⟩
  · have := planeRot_bound hij (-x) ((ChartMirror.coord i).real.τ y) B₁
      (hB₁ l _ (mem_tsupport_oddL c hij hy)) k
    rw [abs_coord_tau] at this; linarith
  · have := planeRot_bound hij (-x) y B₂ (hB₂ l _ (mem_tsupport_rotTests hij hy)) k
    linarith

/-- The offset shift of the coordinate frame at scale `h`, `|A₁|, |A₂| ≤ 3/2`, `s = ±1`. -/
theorem offsetPt_coord_bounds {h s : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) (hs : |s| = 1) {A : ℝ × ℝ}
    (h1 : |A.1| ≤ 3 / 2) (h2 : |A.2| ≤ 3 / 2) :
    offsetPt ((2 * h) • (AngularInduction.coordFrame hij).e)
        ((h * s) • (AngularInduction.coordFrame hij).e)
        (-(h • (AngularInduction.coordFrame hij).u)) A i ≤ 7 / 2 * h ∧
      ∀ k, |offsetPt ((2 * h) • (AngularInduction.coordFrame hij).e)
        ((h * s) • (AngularInduction.coordFrame hij).e)
        (-(h • (AngularInduction.coordFrame hij).u)) A k| ≤ 2 := by
  have hsA : |s * A.1| ≤ 3 / 2 := by rw [abs_mul, hs, one_mul]; exact h1
  have a1 := abs_le.1 hsA
  have a2 := abs_le.1 h2
  have e : ∀ k, offsetPt ((2 * h) • (AngularInduction.coordFrame hij).e)
        ((h * s) • (AngularInduction.coordFrame hij).e)
        (-(h • (AngularInduction.coordFrame hij).u)) A k =
      h * ((2 + s * A.1) * (Pi.single i 1 : Fin d → ℝ) k - A.2 * (Pi.single j 1 : Fin d → ℝ) k) :=
    fun k => by
      simp only [offsetPt, AngularInduction.coordFrame, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      ring
  refine ⟨?_, fun k => ?_⟩
  · rw [e, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    nlinarith
  · rw [e, abs_mul, abs_of_pos hh]
    have hb : |(2 + s * A.1) * (Pi.single i 1 : Fin d → ℝ) k -
        A.2 * (Pi.single j 1 : Fin d → ℝ) k| ≤ 8 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have b1 : |(Pi.single i 1 : Fin d → ℝ) k| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      have b2 : |(Pi.single j 1 : Fin d → ℝ) k| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      have b3 : |2 + s * A.1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (2 + s * A.1), abs_nonneg A.2,
        abs_nonneg ((Pi.single i 1 : Fin d → ℝ) k), abs_nonneg ((Pi.single j 1 : Fin d → ℝ) k)]
    nlinarith

/-- **The box condition of the rotated outer tests**, with one threshold `η` for the scale and one
box `R`, uniform in the angle `|x| ≤ a₀`. -/
theorem exists_oddBox {a₀ : ℝ} (ha : a₀ + π / 128 < π / 2) :
    ∃ (η : ℝ) (R : ℕ), 0 < η ∧ 1 ≤ R ∧ ∀ x, |x| ≤ a₀ → ∀ h : ℝ, 0 < h → h ≤ 1 / 4 →
      7 / 2 * h ≤ η →
      OffsetBox (ChartMirror.coord i).real (oddL c x)
          ((2 * h) • (AngularInduction.coordFrame hij).e)
          ((h * 1) • (AngularInduction.coordFrame hij).e)
          (-(h • (AngularInduction.coordFrame hij).u)) (fun _ => R) ∧
        OffsetBox (ChartMirror.coord i).real (oddR c x)
          ((2 * h) • (AngularInduction.coordFrame hij).e)
          ((h * -1) • (AngularInduction.coordFrame hij).e)
          (-(h • (AngularInduction.coordFrame hij).u)) (fun _ => R) := by
  obtain ⟨η, hη, hm⟩ := exists_oddMargin c hij ha
  obtain ⟨B, hB0, hB⟩ := exists_oddCube c hij
  have key : ∀ {g : Fin m → (Fin d → ℝ) → ℝ} {h s : ℝ}, 0 < h → h ≤ 1 / 4 → 7 / 2 * h ≤ η →
      |s| = 1 → (∀ l, ∀ y ∈ tsupport (g l), η ≤ y i) →
      (∀ l, ∀ y ∈ tsupport (g l), ∀ k, |y k| ≤ B) →
      OffsetBox (ChartMirror.coord i).real g ((2 * h) • (AngularInduction.coordFrame hij).e)
        ((h * s) • (AngularInduction.coordFrame hij).e)
        (-(h • (AngularInduction.coordFrame hij).u)) (fun _ => ⌈B + 2⌉₊) := by
    intro g h s hh hh4 hhη hs hg1 hg2 A h1 h2 l z hz
    obtain ⟨o1, o2⟩ := offsetPt_coord_bounds hij hh hh4 hs h1 h2
    refine ⟨?_, fun k => ?_⟩
    · have := hg1 l _ hz
      rw [Pi.add_apply] at this
      change 0 ≤ z i
      linarith
    · have h3 := hg2 l _ hz k
      rw [Pi.add_apply] at h3
      have h4 := abs_sub_abs_le_abs_sub (z k) (-(offsetPt
        ((2 * h) • (AngularInduction.coordFrame hij).e)
        ((h * s) • (AngularInduction.coordFrame hij).e)
        (-(h • (AngularInduction.coordFrame hij).u)) A k))
      rw [sub_neg_eq_add, abs_neg] at h4
      have h5 := o2 k
      have h6 := Nat.le_ceil (B + 2)
      linarith
  refine ⟨η, ⌈B + 2⌉₊, hη, Nat.ceil_pos.2 (by linarith), fun x hx h hh hh4 hhη => ⟨?_, ?_⟩⟩
  · exact key hh hh4 hhη (by norm_num) (fun l => (hm x hx l).1) fun l => (hB x l).1
  · exact key hh hh4 hhη (by norm_num) (fun l => (hm x hx l).2) fun l => (hB x l).2

/-! ## The value -/

/-- The support condition of the centre profile. -/
theorem oddConfig_ρ_supp {p : ℝ × ℝ} (hp : c.ρ p ≠ 0) : |p.1| < 1 ∧ |p.2| < 1 := by
  obtain ⟨h1, h2⟩ := c.ρ_sub (subset_tsupport _ hp)
  exact ⟨abs_lt.2 h1, abs_lt.2 h2⟩

/-- **Qiu's profile of an odd configuration.** -/
noncomputable def oddProfile : QiuProfile d :=
  lineProfile (AngularInduction.coordFrame hij) c.ρ_cont c.ρ_cpt (fun _ h => oddConfig_ρ_supp c h)
    c.f_cont c.f_cpt

/-- **`oddQ` in the form of `hQ`** at every angle `|x| ≤ a₀`. -/
theorem oddQ_eq {a₀ : ℝ} (ha : a₀ + π / 128 < π / 2) {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ}
    (hS : ContinuousOn (S (m + (1 + m))) (sepSet d _)) {x : ℝ} (hx : |x| ≤ a₀) :
    oddQ hij S m c x = ∫ w, (((oddProfile c hij).ρ ((AngularInduction.coordFrame hij).L w,
        (AngularInduction.coordFrame hij).Y w) * (oddProfile c hij).f w : ℝ) : ℂ) *
      (sepKernel (S (m + (1 + m))) (fun l y => oddL c x l ((ChartMirror.coord i).real.τ y))
        (oddR c x) (fun _ => (AngularInduction.coordFrame hij).perp w) : ℂ) := by
  obtain ⟨η, hη, hm⟩ := exists_oddMargin c hij ha
  have hmL : ∀ l, ∀ z ∈ tsupport (rotTests i j c.gm.g x l), z i ≤ -η := fun l z hz => by
    have h1 : (ChartMirror.coord i).real.τ z ∈ tsupport (oddL c x l) := by
      have e : oddL c x l ∘ (tauHomeo (.coord i)) = rotTests i j c.gm.g x l :=
        congrFun (oddL_tau c x) l
      rw [← e] at hz
      exact tsupport_comp_subset_preimage (oddL c x l) (tauHomeo (.coord i)).continuous hz
    have := (hm x hx l).1 _ h1
    rw [coord_tau_i] at this; linarith
  have hint := integrable_lineMoment (AngularInduction.coordFrame hij)
    (gm := rotTests i j c.gm.g x) (gp := rotTests i j c.gp.g x) (ρ := c.ρ) (f := c.f) hS
    (fun l => (c.gm.cont l).comp (planeRotHomeo hij (-x)).continuous)
    (fun l => (c.gp.cont l).comp (planeRotHomeo hij (-x)).continuous)
    (fun l => hasCompactSupport_rotTests hij (c.gm.cpt l) x)
    (fun l => hasCompactSupport_rotTests hij (c.gp.cpt l) x) c.ρ_cont c.f_cont c.f_cpt
    (fun a b hab => disjoint_rotTests hij (c.gm.sep hab) x)
    (fun a b hab => disjoint_rotTests hij (c.gp.sep hab) x)
    (fun a b => Set.disjoint_left.2 fun z h1 h2 => by
      have := hmL a z h1
      have := (hm x hx b).2 z h2
      linarith)
    (fun a z hz h0 => by have := hmL a z hz; change z i = 0 at h0; linarith)
    (fun a z hz h0 => by have := (hm x hx a).2 z hz; change z i = 0 at h0; linarith)
  obtain ⟨h1, h2⟩ := lineMoment_eq_sepKernel (AngularInduction.coordFrame hij) hint
  have h3 := integral_lineTest (AngularInduction.coordFrame hij)
    (K := fun v => sepKernel (S (m + (1 + m))) (rotTests i j c.gm.g x) (rotTests i j c.gp.g x)
      (fun _ => v)) h1
  rw [oddL_tau]
  unfold oddQ lineQ
  rw [h2, h3, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Complex.ofReal_mul]
  rfl

/-! ## The data and eq. `(one)` -/

section Tower

variable [hd' : Fact (2 < d)] {B₀ : Type*} [Countable B₀]

/-- Qiu's profile of the configuration at every height. -/
noncomputable abbrev oddProfileAt {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) : ℕ → QiuProfile d :=
  qiuProfileAt (oddProfile c hij) hμ hcs hcs8 hY

/-- The rational normal `e_i`. -/
noncomputable def ratE (i : Fin d) : Fin d → ℚ := Pi.single i 1

omit hd' in
theorem coordNormal_rat (i : Fin d) : (coordNormal i).e = realVec (ratE i) := by
  funext k
  simp only [coordNormal, ratE, realVec, Pi.single_apply]
  split_ifs <;> simp

omit hd' in
/-- The profiles of the odd tower at height `k` have scale `h_k = qiuH`. -/
theorem oddProfileAt_h {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (k : ℕ) :
    (oddProfileAt c hij hμ hcs hcs8 hY k).h = qiuH μc cs Y₀ k := rfl

/-- The base tests of the odd tower: the polynomial supported base and Qiu's block tests. -/
noncomputable abbrev oddBase {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) :=
  sumBase (qiuTowerBase (suppPolyBase (d := d)) (oddProfileAt c hij hμ hcs hcs8 hY)
    (coordNormal i))

/-- The reflection family of the odd tower, over the coordinate mirror `x_i = 0`. -/
noncomputable abbrev oddF {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) :=
  suppRefl (oddBase c hij hμ hcs hcs8 hY) (ChartMirror.coord i)

/-- The half-space vectors of the odd tower. -/
noncomputable abbrev OddOSVec [MomentScales d]
    {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
    {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) :=
  OSVec (reflL2 (lawRefl (oddF c hij hμ hcs hcs8 hY).θ)
      (measurePreserving_lawRefl hd'.out (oddF c hij hμ hcs hcs8 hY)))
    (halfV (T := suppFamily (oddBase c hij hμ hcs hcs8 hY))
      (posIdx (suppFamily (oddBase c hij hμ hcs hcs8 hY)) (ChartMirror.coord i).real) hd'.out)

/-- **The strip-vector inputs of eq. `(one)` for one odd configuration**: moved vectors `WL k A z`
(left group), `WR k A z` (right group), at height `k` and offset `A`, such that
* `hm`, `hp`: their offset Fourier coefficients with the cutoff `pχ` are holomorphic on the
  rectangle `|Re z| < π/(2μ)`, `|Im z| < Y₀ k`, with Fourier-weight bounds uniform in `k`;
* `hrep`: at real points the right coefficients have half-space `L⁴` representatives, bounded
  uniformly in `k`;
* `valL`, `valR`: **at real angles `|x| < a₀` and offsets with `pχ A ≠ 0` they are the model offset
  vectors `offW` of the rotated base tests** `oddL c x`, `oddR c x` at scale `h_k`. -/
structure OddStripInputs [MomentScales d] (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (a₀ Cm C₀ C₁ : ℝ)
    (WL WR : ℕ → ℝ × ℝ → ℂ → lawE (oddF c hij hμ hcs hcs8 hY)) : Prop where
  hm : ∀ k p, DiffContOnCl ℂ (offsetCoeff pχ (WL k) p) (rect (π / (2 * μc)) (Y₀ k)) ∧
    ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k →
      ‖offsetCoeff pχ (WL k) p z‖ ≤ Cm * fourierWeight p
  hp : ∀ k p, DiffContOnCl ℂ (offsetCoeff pχ (WR k) p) (rect (π / (2 * μc)) (Y₀ k)) ∧
    ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k →
      ‖offsetCoeff pχ (WR k) p z‖ ≤ C₀ * fourierWeight p
  hrep : ∀ k q, ∀ x : ℝ, |x| ≤ π / (2 * μc) → ∃ W : OddOSVec c hij hμ hcs hcs8 hY,
    (W : lawE (oddF c hij hμ hcs hcs8 hY)) = offsetCoeff pχ (WR k) q x ∧
      MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
        (isingLaw (suppFamily (oddBase c hij hμ hcs hcs8 hY)) hd'.out : Measure (ℕ → ℝ)) ∧
      eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
        (isingLaw (suppFamily (oddBase c hij hμ hcs hcs8 hY)) hd'.out : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (C₁ * fourierWeight q)
  valL : ∀ k, ∀ x ∈ Ioo (-a₀) a₀, ∀ (R : Fin m → ℕ)
    (hB : OffsetBox (ChartMirror.coord i).real (oddL c x)
      ((2 * (qiuH μc cs Y₀ k : ℝ)) • (AngularInduction.coordFrame hij).e)
      (((qiuH μc cs Y₀ k : ℝ) * 1) • (AngularInduction.coordFrame hij).e)
      (-((qiuH μc cs Y₀ k : ℝ) • (AngularInduction.coordFrame hij).u)) R) (A : ℝ × ℝ),
    pχ A ≠ 0 → WL k A x = offW (oddF c hij hμ hcs hcs8 hY)
      (isSuppDense_qiuTower (oddProfileAt c hij hμ hcs hcs8 hY) (coordNormal i))
      (contDiff_oddL c hsm x) hB A
  valR : ∀ k, ∀ x ∈ Ioo (-a₀) a₀, ∀ (R : Fin m → ℕ)
    (hB : OffsetBox (ChartMirror.coord i).real (oddR c x)
      ((2 * (qiuH μc cs Y₀ k : ℝ)) • (AngularInduction.coordFrame hij).e)
      (((qiuH μc cs Y₀ k : ℝ) * -1) • (AngularInduction.coordFrame hij).e)
      (-((qiuH μc cs Y₀ k : ℝ) • (AngularInduction.coordFrame hij).u)) R) (A : ℝ × ℝ),
    pχ A ≠ 0 → WR k A x = offW (oddF c hij hμ hcs hcs8 hY)
      (isSuppDense_qiuTower (oddProfileAt c hij hμ hcs hcs8 hY) (coordNormal i))
      (contDiff_oddR c hsp x) hB A

/-- **`hdata` of eq. `(one)` for `oddQ`**, at every height and every real angle `|x| < a₀`, from
the values of the strip vectors: there is a threshold `cs₀ > 0`, depending only on the configuration
and `a₀`, such that for every scale constant `cs ≤ cs₀` the block data exist. -/
theorem exists_hdata_odd [MomentScales d] (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) {a₀ : ℝ} (ha : a₀ + π / 128 < π / 2)
    {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd'.out _ (S (m + (1 + m))))
    (hSc : ContDiffOn ℝ 8 (S (m + (1 + m))) (sepSet d _)) :
    ∃ cs₀ : ℝ, 0 < cs₀ ∧ ∀ {μc cs : ℝ} (hμ : 0 < μc) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8)
      {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k), cs ≤ cs₀ → ∀ {Cm C₀ C₁ : ℝ}
      {WL WR : ℕ → ℝ × ℝ → ℂ → lawE (oddF c hij hμ hcs hcs8 hY)},
      OddStripInputs c hij hsm hsp hμ hcs hcs8 hY a₀ Cm C₀ C₁ WL WR →
      ∀ k, ∀ x ∈ Ioo (-a₀) a₀, ∃ (A C' : ℤ × ℤ → OddOSVec c hij hμ hcs hcs8 hY) (Cm' C₁' : ℝ),
        0 ≤ Cm' ∧ 0 ≤ C₁' ∧
        (∀ p, (A p : lawE (oddF c hij hμ hcs hcs8 hY)) = offsetCoeff pχ (WL k) p x) ∧
        (∀ q, (C' q : lawE (oddF c hij hμ hcs hcs8 hY)) = offsetCoeff pχ (WR k) q x) ∧
        (∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (oddBase c hij hμ hcs hcs8 hY)) hd'.out : Measure (ℕ → ℝ)) ≤
            ENNReal.ofReal (Cm' * fourierWeight p)) ∧
        (∀ q, eLpNorm ((C' q).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (oddBase c hij hμ hcs hcs8 hY)) hd'.out : Measure (ℕ → ℝ)) ≤
            ENNReal.ofReal (C₁' * fourierWeight q)) ∧
        SepBlockIdentity (oddF c hij hμ hcs hcs8 hY) (oddQ hij S m c) 0 x
          (qiuTowerData suppPolyBase (oddProfileAt c hij hμ hcs hcs8 hY) (coordNormal i)
            (qiuShiftAt μc cs Y₀ (ratE i))
            (fun k => realVec_qiuShift (coordNormal i) (ratE i) (coordNormal_rat i)
              (qiuH μc cs Y₀ k)) k).toContBlocks A C' := by
  obtain ⟨η, R, hη, hR, hbox⟩ := exists_oddBox c hij ha
  refine ⟨η / 7, by positivity, ?_⟩
  intro μc cs hμ hcs hcs8 Y₀ hY hcsη Cm C₀ C₁ WL WR H k x hx
  have hx' : |x| ≤ a₀ := (abs_lt.2 hx).le
  have hh := (oddProfileAt c hij hμ hcs hcs8 hY k).h_pos
  have hh4 := (oddProfileAt c hij hμ hcs hcs8 hY k).h_le
  have hhη : 7 / 2 * (oddProfileAt c hij hμ hcs hcs8 hY k).h ≤ η := by
    have h1 := (qiuH_spec (μ := μc) hcs Y₀ k).2
    have h2 : Real.exp (-(μc * Y₀ k)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := mul_nonneg hμ.le (hY k); linarith
    have h3 : cs * Real.exp (-(μc * Y₀ k)) ≤ cs := mul_le_of_le_one_right hcs.le h2
    rw [oddProfileAt_h]; linarith
  obtain ⟨hBL, hBR⟩ := hbox x hx' _ hh hh4 hhη
  obtain ⟨δ₁, hδ₁, hs1⟩ := exists_sepProdTest
    (fun l => (contDiff_rotTests (i := i) (j := j) (hsm l) x).continuous)
    (fun l => hasCompactSupport_rotTests hij (c.gm.cpt l) x)
    (fun a b hab => disjoint_rotTests hij (c.gm.sep hab) x)
  obtain ⟨δ₂, hδ₂, hs2⟩ := exists_sepProdTest
    (fun l => (contDiff_oddR c hsp x l).continuous) (hasCompactSupport_oddR c hij x)
    (fun a b hab => disjoint_rotTests hij (c.gp.sep hab) x)
  refine exists_hdata_point suppPolyBase (oddProfileAt c hij hμ hcs hcs8 hY) (coordNormal i)
    (qiuShiftAt μc cs Y₀ (ratE i)) (fun k => realVec_qiuShift (coordNormal i) (ratE i)
      (coordNormal_rat i) (qiuH μc cs Y₀ k)) k (isSuppDense_qiuTower _ _)
    (AngularInduction.coordFrame hij) (fun _ => rfl) rfl ?_ ?_ (fun _ => rfl)
    (fun p hp => ?_) (fun z h1 h2 => lineTest_plane _ z h1 h2) (fun p hp => pχ_one_of_cρ hp)
    (fun _ => hR) (fun _ => hR) (contDiff_oddL c hsm x) (contDiff_oddR c hsp x)
    (hasCompactSupport_oddL c hij x) (hasCompactSupport_oddR c hij x) hBL hBR
    (lt_min hδ₁ hδ₂) (by rw [oddL_tau]; exact hs1.mono' (min_le_left _ _))
    (hs2.mono' (min_le_right _ _)) (H.valL k x hx _ hBL) (H.valR k x hx _ hBR) hS hSc ?_
  · funext l
    simp only [ChartMirror.real, coordReal, AngularInduction.coordFrame, Pi.neg_apply,
      Pi.single_apply]
    split_ifs <;> simp
  · funext l
    simp only [ChartMirror.real, coordReal, AngularInduction.coordFrame, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    all_goals simp
  · obtain ⟨h1, h2⟩ := cρ_supp hp
    exact ⟨by linarith, by linarith⟩
  · rw [zero_add]
    exact oddQ_eq c hij ha hS.1 hx'

/-- **Eq. `(one)` for `oddQ` from strip vectors**: for a smooth odd configuration, if strip-vector
inputs exist for arbitrarily small scale constants `cs`, at heights `Y₀` that may depend on `cs`,
then `oddQ` extends to an entire function
with contour growth of rate `2μ`. The frames are covered by the chart at `0`
(`eq_one_qiuAt_quarter`, `perOdd_holds`). -/
theorem eq_one_oddQ [MomentScales d]
    (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l)) (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l))
    {S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ} (hS : ∀ n, IsSepDensity hd'.out n (S n))
    (hSc : ContDiffOn ℝ 8 (S (m + (1 + m))) (sepSet d _)) {μc a₀ : ℝ} (hμ : 0 < μc)
    (ha₀ : π / 4 < a₀) (ha₀μ : a₀ < π / (2 * μc)) (ha : a₀ + π / 128 < π / 2)
    (hstrip : ∀ cs₀ : ℝ, 0 < cs₀ → ∃ (cs : ℝ) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (Y₀ : ℕ → ℝ)
      (hY : ∀ k, 0 ≤ Y₀ k) (Cm C₀ C₁ : ℝ)
      (WL WR : ℕ → ℝ × ℝ → ℂ → lawE (oddF c hij hμ hcs hcs8 hY)), cs ≤ cs₀ ∧
        (∀ k, 4 ≤ Y₀ k) ∧ Tendsto Y₀ atTop atTop ∧ 0 < Cm ∧ 0 ≤ C₁ ∧
        OddStripInputs c hij hsm hsp hμ hcs hcs8 hY a₀ Cm C₀ C₁ WL WR) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = oddQ hij S m c x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (2 * μc) Y := by
  obtain ⟨cs₀, hcs₀, hdata⟩ := exists_hdata_odd c hij hsm hsp ha (hS _) hSc
  obtain ⟨cs, hcs, hcs8, Y₀, hY, Cm, C₀, C₁, WL, WR, hle, hY₀4, hY₀, hCm, hC₁, H⟩ := hstrip cs₀ hcs₀
  have hπ := Real.pi_pos
  have hcos : 0 < Real.cos (μc * a₀) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < μc * a₀ := mul_pos hμ (by linarith)
      linarith
    · have := mul_lt_mul_of_pos_left ha₀μ hμ
      rwa [show μc * (π / (2 * μc)) = π / 2 by field_simp] at this
  have hexp : 0 < 1 - Real.exp (-(2 * μc)) := by
    have : Real.exp (-(2 * μc)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hK : 1 ≤ (Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))))⁻¹ * Real.cos (μc * a₀) *
      (1 - Real.exp (-(2 * μc))) := by
    rw [mul_assoc, inv_mul_cancel₀ (mul_pos hcos hexp).ne']
  exact eq_one_qiuAt_quarter (perOdd_holds hij hd'.out hS m c) hμ ha₀ ha₀μ.le hK hY₀4 hY₀ hY hcs
    hcs8 hCm hC₁ suppPolyBase (oddProfile c hij) (coordNormal i) (ratE i) (coordNormal_rat i)
    (fun k p => offsetCoeff pχ (WL k) p) (fun k p => offsetCoeff pχ (WR k) p) H.hm H.hp H.hrep
    (hdata hμ hcs hcs8 hY hle H)

end Tower

end Odd

/-! ## The three-dimensional Ising limit -/

/-- The angle radius used for `μ = 6/5`: `π/4 < 3π/8 < π/(2μ) = 5π/12`. -/
noncomputable def oddAngle : ℝ := 3 * π / 8

/-- **`PinnedEq.eqOne` for smooth configurations from strip vectors** (`d = 3`, `μ = 6/5`):
nothing is assumed on the density, the block identity or the outer bounds. -/
theorem eqOne_of_stripInputs [MomentScales 3] {i j : Fin 3} (hij : i ≠ j) {m : ℕ}
    (c : OddConfig 3 m i j) (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) (hμ : 0 < qiuμ)
    (hstrip : ∀ cs₀ : ℝ, 0 < cs₀ → ∃ (cs : ℝ) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) (Y₀ : ℕ → ℝ)
      (hY : ∀ k, 0 ≤ Y₀ k) (Cm C₀ C₁ : ℝ)
      (WL WR : ℕ → ℝ × ℝ → ℂ → lawE (oddF c hij hμ hcs hcs8 hY)), cs ≤ cs₀ ∧
        (∀ k, 4 ≤ Y₀ k) ∧ Tendsto Y₀ atTop atTop ∧ 0 < Cm ∧ 0 ≤ C₁ ∧
        OddStripInputs c hij hsm hsp hμ hcs hcs8 hY oddAngle Cm C₀ C₁ WL WR) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ x : ℝ, F x = oddQ hij AngularInduction.isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (2 * qiuμ) Y := by
  have hπ := Real.pi_pos
  have hS := AngularInduction.isSepDensity_isingSepDensity
  refine eq_one_oddQ c hij hsm hsp hS (contDiffOn_of_isSepDensity (hS _)) hμ ?_ ?_ ?_ hstrip
  · unfold oddAngle; linarith
  · unfold oddAngle qiuμ; rw [lt_div_iff₀ (by norm_num)]; linarith
  · unfold oddAngle; linarith

end StatMech.Ising.Scaling.Law.SepBlock
