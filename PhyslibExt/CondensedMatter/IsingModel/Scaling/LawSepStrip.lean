/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepOdd
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripInputs
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularClosed

/-!
# Eq. `(one)` for smooth odd configurations

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`. The strip-vector inputs `OddStripInputs` of `LawSepOdd` are supplied by the
moved chart vectors of `LawStripInputs` (`exists_vectorInputs_heights`): the outer coefficients of
the reflected left tests `g ∘ τ` and of the right tests, over the coordinate mirror `x_i = 0`.

* `rotTest_oddRight`, `rotTest_oddLeft`: the outer groups are rotated chart tests, with one margin
  and one box for all angles below `π/2 - π/128`.
* `offW_congr`: the model offset vector depends only on the tests and the offset directions.
* `exists_oddStripInputs`: `OddStripInputs` for every scale constant, at heights above a threshold.
* `eqOne_smooth`: **the conclusion of `PinnedEq.eqOne` for every odd configuration with smooth
  outer tests**, from rotation invariance at order `m + m` only.

* `oddConfig_smooth_nonzero`: smooth configurations with nonzero tests exist at every order.

`OddConfig` assumes only continuity of the outer tests; the smoothness hypotheses here are extra.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set
open StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.WeightedStrip
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OffsetDerivsMove
open StatMech.Ising.Scaling.LawStripRep
open StatMech.Ising.Scaling.AngularInduction (GroupData OddConfig rotTests oddQ ContourGrowth qiuμ
  two_lt_three oddConfig_nonzero)
open scoped ENNReal ContDiff Real

variable {d : ℕ} {i j : Fin d}

/-- The model offset vector depends only on the tests and the offset directions, not on the
boxes. -/
theorem offW_congr [hd : Fact (2 < d)] {T : TestFamily d} {c : ChartMirror d}
    (F : FamilyReflection T c.real) (hT : IsSuppDense T c.real) {k : ℕ}
    {G G' : Fin k → (Fin d → ℝ) → ℝ} {e₀ a b e₀' a' b' : Fin d → ℝ} {R R' : Fin k → ℕ}
    (hG : ∀ l, ContDiff ℝ ∞ (G l)) (hG' : ∀ l, ContDiff ℝ ∞ (G' l))
    (hB : OffsetBox c.real G e₀ a b R) (hB' : OffsetBox c.real G' e₀' a' b' R')
    (h : G = G') (h0 : e₀ = e₀') (ha : a = a') (hb : b = b') (A : ℝ × ℝ) :
    offW F hT hG hB A = offW F hT hG' hB' A := by
  subst h h0 ha hb
  rfl

section Odd

variable {m : ℕ} (c : OddConfig d m i j) (hij : i ≠ j)

/-- The left group reflected into the positive half: `oddL` at angle `0`. -/
noncomputable def oddLeft : Fin m → (Fin d → ℝ) → ℝ :=
  fun l y => c.gm.g l ((ChartMirror.coord i).real.τ y)

/-- `f ∘ R_{-x}` for the reflected left group is the reflected group rotated by `x`. -/
theorem oddLeft_rot (x : ℝ) :
    (fun l => oddLeft c l ∘ (coordRot hij).rot (-x)) = oddL c x := by
  funext l y
  simp only [Function.comp_apply, oddLeft, oddL, rotTests]
  congr 1
  exact ((coordRot hij).conj x y).symm

theorem oddRight_rot (x : ℝ) : (fun l => c.gp.g l ∘ (coordRot hij).rot x) = oddR c x := rfl

theorem oddL_zero : oddL c 0 = oddLeft c := by
  funext l y
  simp only [oddL, oddLeft, rotTests, neg_zero, planeRot_zero]

theorem oddR_zero : oddR c 0 = c.gp.g := by
  funext l y
  simp only [oddR, rotTests, neg_zero, planeRot_zero]

/-- **Both outer groups are rotated chart tests** at every radius `r < π/2 - π/128`. -/
theorem exists_rotTest_odd (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) {r : ℝ} (hr : r + π / 128 < π / 2) :
    ∃ (B : ℕ) (ε : ℝ), 0 < ε ∧ RotTest (coordRot hij) B ε r (oddLeft c) ∧
      RotTest (coordRot hij) B ε r c.gp.g := by
  obtain ⟨η, hη, hm⟩ := exists_oddMargin c hij hr
  obtain ⟨B, -, hB⟩ := exists_oddCube c hij
  refine ⟨⌈B⌉₊, η, hη, ⟨fun l => (hsm l).comp contDiff_coord_tau, fun l z hz k => ?_,
    fun a b hab => ?_, fun l s hs z hz => ?_⟩, ⟨hsp, fun l z hz k => ?_, c.gp.sep,
    fun l s hs z hz => ?_⟩⟩
  · have h := (hB 0 l).1 z (subset_tsupport _ (by rw [oddL_zero]; exact hz)) k
    exact h.trans (Nat.le_ceil B)
  · refine Set.disjoint_left.2 fun z h1 h2 => ?_
    exact Set.disjoint_left.1 (c.gm.sep hab)
      (tsupport_comp_subset_preimage (c.gm.g a) (tauHomeo (.coord i)).continuous h1)
      (tsupport_comp_subset_preimage (c.gm.g b) (tauHomeo (.coord i)).continuous h2)
  · have h1 := congrFun (oddLeft_rot c hij (-s)) l
    rw [neg_neg] at h1
    refine (hm (-s) (by rw [abs_neg]; exact hs.le) l).1 z (subset_tsupport _ ?_)
    rw [← h1]; exact hz
  · have h := (hB 0 l).2 z (subset_tsupport _ (by rw [oddR_zero]; exact hz)) k
    exact h.trans (Nat.le_ceil B)
  · exact (hm s hs.le l).2 z (subset_tsupport _ hz)

variable [hd' : Fact (2 < d)]

/-- **The strip-vector inputs hold** for every smooth odd configuration, scale constant
`cs ≤ 1/8` and rate `μ ≥ 1` with `π/(2μ) < π/2 - π/128`, at the heights `k + Y'` for some
threshold `Y' ≥ 4`. The only hypothesis is rotation invariance at order `m + m`. -/
theorem exists_oddStripInputs (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l))
    (hrot : RotInvariantSep (isingMoment hd'.out) (coordRot hij).rot (m + m))
    {μc cs a₀ : ℝ} (hμ : 0 < μc) (hμ1 : 1 ≤ μc) (hμr : π / (2 * μc) + π / 128 < π / 2)
    (ha₀ : a₀ ≤ π / (2 * μc)) (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) :
    ∃ (Y₀ : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y₀ k) (D : ℝ)
      (WL WR : ℕ → ℝ × ℝ → ℂ → lawE (oddF c hij hμ hcs hcs8 hY)),
      (∀ k, 4 ≤ Y₀ k) ∧ Tendsto Y₀ atTop atTop ∧ 0 < D ∧
        OddStripInputs c hij hsm hsp hμ hcs hcs8 hY a₀ D D D WL WR := by
  obtain ⟨aV, haV, haV'⟩ := exists_between (show π / (2 * μc) < π / 2 - π / 128 by linarith)
  obtain ⟨r, hr, hr'⟩ := exists_between haV'
  obtain ⟨B, ε, hε, hL, hR⟩ := exists_rotTest_odd c hij hsm hsp (r := r) (by linarith)
  obtain ⟨K, hK0, hK⟩ := exists_bumpDerivs_bound
  obtain ⟨Ym, D, hD, hin⟩ := exists_vectorInputs_heights (coordSetup hij) (ι := Unit) hε
    (fL := fun _ => oddLeft c) (fR := fun _ => c.gp.g) (fun _ => hL) (fun _ => hR)
    (fun _ => hrot) (fun _ => hrot) cutoff1_bumpDerivs cutoff1_bumpDerivs hK0 hK hK hμ1 haV hr
    hcs hcs8
  obtain ⟨Ys, hYs⟩ : ∃ Ys : ℝ, ∀ Y, Ys ≤ Y → 4 * (2 * (cs * Real.exp (-(μc * Y)))) ≤ ε := by
    obtain ⟨Ys, h⟩ := exists_height_threshold (δ := 1) hμ hcs one_pos haV hr hε
    exact ⟨Ys, fun Y hY => (h Y hY).2⟩
  have hY4 : ∀ k : ℕ, 4 ≤ (k : ℝ) + max 4 (max Ym Ys) := fun k =>
    (le_max_left 4 _).trans (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hY : ∀ k : ℕ, 0 ≤ (k : ℝ) + max 4 (max Ym Ys) := fun k => by linarith [hY4 k]
  have hT := isSuppDense_qiuTower (oddProfileAt c hij hμ hcs hcs8 hY) (coordNormal i)
  have hW := hin (oddF c hij hμ hcs hcs8 hY) hT
    (fun k => ((le_max_left _ _).trans (le_max_right 4 _)).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg k))) hY ()
  rw [← pχ_eq_cutoff] at hW
  have hℓ : ∀ k, (qiuH μc cs (fun k : ℕ => (k : ℝ) + max 4 (max Ym Ys)) k : ℝ) /
      (coordSetup hij).ℓ =
        qiuH μc cs (fun k : ℕ => (k : ℝ) + max 4 (max Ym Ys)) k := fun k => div_one _
  have hs1 : ∀ k, (qiuH μc cs (fun k : ℕ => (k : ℝ) + max 4 (max Ym Ys)) k : ℝ) ≤ 1 := fun k =>
    (oddProfileAt c hij hμ hcs hcs8 hY k).h_le.trans (by norm_num)
  have hsε : ∀ k, 4 * ((qiuH μc cs (fun k : ℕ => (k : ℝ) + max 4 (max Ym Ys)) k : ℝ) /
      (coordSetup hij).ℓ) * 1 ≤ ε := fun k => by
    rw [mul_one, hℓ]
    exact (mul_le_mul_of_nonneg_left (qiuH_spec hcs _ k).2.le (by norm_num)).trans
      (hYs _ (((le_max_right _ _).trans (le_max_right 4 _)).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg k))))
  have haVr : ∀ {x : ℝ}, x ∈ Ioo (-a₀) a₀ → |x| < r := fun hx =>
    (abs_lt.2 hx).trans_le (ha₀.trans (haV.trans hr).le)
  refine ⟨fun k => (k : ℝ) + max 4 (max Ym Ys), hY, D,
    fun k A z => chartToLawEₗᵢ _ hT (moveL (isingS (coordSetup hij).F) (isingU (coordSetup hij).F)
      (chartV (isingMoment hd'.out) aV hε hL)
      (qiuH μc cs (fun k : ℕ => (k : ℝ) + max 4 (max Ym Ys)) k / (coordSetup hij).ℓ) A z),
    fun k A z => chartToLawEₗᵢ _ hT (moveR (isingS (coordSetup hij).F) (isingU (coordSetup hij).F)
      (chartV (isingMoment hd'.out) aV hε hR)
      (qiuH μc cs (fun k : ℕ => (k : ℝ) + max 4 (max Ym Ys)) k / (coordSetup hij).ℓ) A z),
    hY4, tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop, hD,
    ⟨fun k p => ⟨(hW k).1.hol p, (hW k).1.bound p⟩, fun k p => ⟨(hW k).2.hol p, (hW k).2.bound p⟩,
      fun k q x hx => ?_, fun k x hx R hB A hA => ?_, fun k x hx R hB A hA => ?_⟩⟩
  · obtain ⟨W, h1, -, h3, h4⟩ := (hW k).2.rep q x hx
    exact ⟨W, h1, h3, h4⟩
  · obtain ⟨hA1, hA2⟩ := pχ_supp hA
    refine (chartToLaw_moveL (coordSetup hij).F _ hT (coordSetup hij).rate one_pos hε hL
      (by rw [abs_neg]; exact haVr hx) (by rw [hℓ]; exact qiuH_pos hcs _ k)
      (by rw [hℓ]; exact hs1 k) (hsε k) hA1.le hA2.le).trans ?_
    refine offW_congr _ hT _ _ _ _ (oddLeft_rot c hij x) ?_ ?_ ?_ A <;> rw [hℓ] <;> rfl
  · obtain ⟨hA1, hA2⟩ := pχ_supp hA
    refine (chartToLaw_moveR (coordSetup hij).F _ hT (coordSetup hij).rate one_pos hε hR
      (haVr hx) (by rw [hℓ]; exact qiuH_pos hcs _ k)
      (by rw [hℓ]; exact hs1 k) (hsε k) hA1.le hA2.le).trans ?_
    refine offW_congr _ hT _ _ _ _ (oddRight_rot c hij x) ?_ ?_ ?_ A <;> rw [hℓ] <;> rfl

end Odd

/-! ## The three-dimensional Ising limit -/

/-- **Eq. `(one)` for smooth configurations, in the exact form of `PinnedEq.eqOne`** (`d = 3`,
`μ = 6/5`): the only hypotheses are smoothness of the outer tests and rotation invariance at order
`m + m`. -/
theorem eqOne_smooth {i j : Fin 3} (hij : i ≠ j) (m : ℕ)
    (hrot : RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (m + m))
    (c : OddConfig 3 m i j) (hsm : ∀ l, ContDiff ℝ ∞ (c.gm.g l))
    (hsp : ∀ l, ContDiff ℝ ∞ (c.gp.g l)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ x : ℝ, F x = oddQ hij AngularInduction.isingSepDensity m c x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (2 * qiuμ) Y := by
  have hπ := Real.pi_pos
  have hμ : 0 < qiuμ := by unfold qiuμ; norm_num
  have e : π / (2 * qiuμ) = 5 * π / 12 := by unfold qiuμ; ring
  refine eqOne_of_stripInputs hij c hsm hsp hμ fun cs₀ hcs₀ => ?_
  have hcs : 0 < min cs₀ (1 / 8) := lt_min hcs₀ (by norm_num)
  obtain ⟨Y₀, hY, D, WL, WR, h4, ht, hD, H⟩ := exists_oddStripInputs c hij hsm hsp hrot
    (a₀ := oddAngle) hμ (by unfold qiuμ; norm_num) (by rw [e]; linarith)
    (by rw [e]; unfold oddAngle; linarith) hcs (min_le_right _ _)
  exact ⟨_, hcs, min_le_right _ _, Y₀, hY, D, D, D, WL, WR, min_le_left _ _, h4, ht, hD, hD.le, H⟩

/-! ## Non-vacuity -/

/-- Every group of nonzero tests contains a group of nonzero smooth tests. -/
theorem exists_smooth_group {m : ℕ} {U : Set (Fin d → ℝ)} (G : GroupData d m U)
    (h : ∀ l, G.g l ≠ 0) :
    ∃ G' : GroupData d m U, (∀ l, ContDiff ℝ ∞ (G'.g l)) ∧ ∀ l, G'.g l ≠ 0 := by
  have key : ∀ l, ∃ f : (Fin d → ℝ) → ℝ, tsupport f ⊆ tsupport (G.g l) ∧ HasCompactSupport f ∧
      ContDiff ℝ ∞ f ∧ f ≠ 0 := fun l => by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (h l)
    obtain ⟨f, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      ((G.cont l).isOpen_support.mem_nhds hz)
    refine ⟨f, h1.trans (subset_tsupport _), h2, h3, fun h0 => ?_⟩
    rw [h0] at h5
    exact zero_ne_one h5
  choose f h1 h2 h3 h4 using key
  exact ⟨⟨f, fun l => (h3 l).continuous, h2, fun l => (h1 l).trans (G.sub l),
    fun a b hab => (G.sep hab).mono (h1 a) (h1 b)⟩, h3, h4⟩

/-- **The smoothness hypotheses are not vacuous**: at every order there is an odd configuration
with smooth nonzero outer tests and a nonzero effective centre test. -/
theorem oddConfig_smooth_nonzero (hij : i ≠ j) (m : ℕ) :
    ∃ c : OddConfig d m i j, (∀ l, ContDiff ℝ ∞ (c.gm.g l)) ∧ (∀ l, ContDiff ℝ ∞ (c.gp.g l)) ∧
      (∀ l, c.gm.g l ≠ 0) ∧ (∀ l, c.gp.g l ≠ 0) ∧ (fun z => c.ρ (z i, z j) * c.f z) ≠ 0 := by
  obtain ⟨c, h1, h2, h3⟩ := oddConfig_nonzero (d := d) hij m
  obtain ⟨Gm, a1, a2⟩ := exists_smooth_group c.gm h1
  obtain ⟨Gp, b1, b2⟩ := exists_smooth_group c.gp h2
  exact ⟨{ c with gm := Gm, gp := Gp }, a1, b1, a2, b2, h3⟩

end StatMech.Ising.Scaling.Law.SepBlock
