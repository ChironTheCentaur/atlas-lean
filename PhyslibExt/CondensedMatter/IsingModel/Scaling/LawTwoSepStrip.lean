/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqTwoFrame
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripInputs

/-!
# The strip vectors of eq. `(two)` and eq. `(two)` for smooth outer tests

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`. `LawEqTwoFrame` proves eq. `(two)` for `Q_g` from the outer vectors on the
strip, `EvenStrips`. This file constructs them: they are the moved chart vectors `moveR`, `moveL`
of eq. `(move)` for the outer tests read in the frame of the mirror.

* `diagUnitSetup`: the diagonal mirror with the unit frame `(e_i ∓ e_j)/√2`;
* `rate_eq_κ`: the rate of the chart is the scale ratio `κ` of the mirror;
* `exists_rotTest`: outer tests in the sector of half-angle `π/128` satisfy the test conditions
  `RotTest` on `|x| < r₀` whenever `r₀ + π/128 < π/2`;
* `offW_congr`: the chart vector `offW` depends on the tests and the offsets only, not on the box;
* `exists_step_small`: for small `c_*` the slab scales of all heights and all dyadic scales satisfy
  the step conditions of the strip vectors, with no lower bound on the heights;
* `exists_hasStripInput_right`, `exists_hasStripInput_left`: **the strip vectors of the two sides**;
* `evenStrips_holds`: **`EvenStrips` from rotation invariance at order `n + n`**;
* `eqTwo_smooth`: **eq. `(two)` for a configuration with smooth outer tests**, in the form of the
  field `eqTwo` of `AngularInduction.PinnedOpen`. The only rotation invariance used is that of order
  `n + n`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Function
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.OffsetDerivsMove StatMech.Ising.Scaling.LawStripRep
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.BlockInputs StatMech.Ising.Scaling.WeightedStrip
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.TruncatedEvenLawReal
open scoped ContDiff Real

/-! ## The diagonal mirror with the unit frame -/

section Setup

variable {d : ℕ}

/-- The diagonal mirror `z_i = z_j` with the unit frame `(e_i ∓ e_j)/√2` and the rotation of the
`(i, j)` plane; the rate is `√2`. -/
noncomputable def diagUnitSetup {i j : Fin d} (hij : i ≠ j) :
    ChartSetup (.diag i j hij : ChartMirror d) where
  F := (diagFrame hij).rescale (a := √2 / 2) (by positivity) (√2 / 2)
  C := diagRot hij
  i := i
  j := j
  hij := hij
  rot_eq _ _ := rfl
  m' := (√2 / 2) • (Pi.single i 1 - Pi.single j 1)
  tangent s := by
    have h := diagRot_tangent hij s
    change planeRot i j (-s) ((√2 / 2) • (diagFrame hij).m) = Real.cos s • (√2 / 2) •
      (diagFrame hij).m + _
    rw [planeRot_smul', show planeRot i j (-s) (diagFrame hij).m = _ from h]
    module
  ℓ := √2
  rate z t := by
    have h := normalRate_diagFrame hij z (t * (√2 / 2))
    rw [mul_smul] at h
    refine h.trans (congrArg (_ + ·) ?_)
    ring
  one_le := by rw [Real.one_le_sqrt]; norm_num
  norm_n := by
    change ‖(√2 / 2) • (diagFrame hij).n‖ ≤ 1
    have h1 : √2 / 2 ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul h1 (diagSetup hij).norm_n (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  norm_m := by
    change ‖(√2 / 2) • (diagFrame hij).m‖ ≤ 1
    have h1 : √2 / 2 ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul h1 (diagSetup hij).norm_m (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

variable {i j : Fin d} {hij : i ≠ j} {c : ChartMirror d}

/-- The rate of the chart is the scale ratio of the mirror frame. -/
theorem rate_eq_κ (S : ChartSetup c) (M : MirrorFrame c hij S.F) : S.ℓ = M.κ := by
  have h := S.rate 0 1
  rw [zero_add, one_smul, one_mul, M.L_n, ← M.L_eq, map_zero, zero_add] at h
  exact h.symm

/-! ## The outer tests in the frame of the mirror -/

/-- The outer tests in the frame of the mirror, read through `σ`. -/
noncomputable def frameTests (i j : Fin d) (α : ℝ) (σ : (Fin d → ℝ) → Fin d → ℝ) {k : ℕ}
    (g : Fin k → (Fin d → ℝ) → ℝ) (l : Fin k) (z : Fin d → ℝ) : ℝ := g l (planeRot i j (-α) (σ z))

/-- **The chart conditions of the outer tests**: tests with compact, pairwise disjoint supports in
the sector of sign `s` and half-angle `π/128`, read through `σ` (the reflection for `s = -1`, the
identity for `s = 1`), satisfy `RotTest` on `|x| < r₀` when `r₀ + π/128 < π/2`. -/
theorem exists_rotTest (S : ChartSetup c) (M : MirrorFrame c hij S.F)
    (hrot : ∀ s z, S.C.rot s z = planeRot i j (-s) z) {r₀ : ℝ} (hr0 : 0 ≤ r₀)
    (hr : r₀ + π / 128 < π / 2) (s : ℤˣ) {σ : (Fin d → ℝ) → Fin d → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσL : ∀ w, c.real.L w = ((s : ℤ) : ℝ) * c.real.L (σ w))
    (hσb : ∀ (B : ℝ) w, (∀ l, |σ w l| ≤ B) → ∀ l, |w l| ≤ B)
    (hσr : ∀ x z, ∃ x', |x'| = |x| ∧ σ (planeRot i j (-x) z) = planeRot i j (-x') (σ z)) {k : ℕ}
    {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ l, ContDiff ℝ ∞ (g l))
    (hgc : ∀ l, HasCompactSupport (g l))
    (hgs : Pairwise fun l l' => Disjoint (tsupport (g l)) (tsupport (g l')))
    (hsec : ∀ l, ∀ z ∈ tsupport (g l), 0 < ((s : ℤ) : ℝ) * z i ∧
      |z j| < tanδ * (((s : ℤ) : ℝ) * z i)) :
    ∃ (B : ℕ) (ε : ℝ), 0 < ε ∧ RotTest S.C B ε r₀ (frameTests i j M.α σ g) := by
  have hη : ∀ l, ∃ η > 0, ∀ z ∈ tsupport (g l), η ≤ ((s : ℤ) : ℝ) * z i := fun l => by
    rcases (tsupport (g l)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := (hgc l).isCompact.exists_isMinOn hne
        (continuous_const.mul (continuous_apply i) :
          Continuous fun z : Fin d → ℝ => ((s : ℤ) : ℝ) * z i).continuousOn
      exact ⟨_, (hsec l z₀ hz₀).1, fun z hz => hmin hz⟩
  choose η hη0 hη using hη
  choose C hC using fun l => (hgc l).isCompact.isBounded.exists_norm_le
  obtain ⟨η₀, hη₀, hηle⟩ : ∃ η₀ > 0, ∀ l, η₀ ≤ η l := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun l => hk.elim l⟩
    · obtain ⟨l₀, hl₀⟩ := Finite.exists_min η
      exact ⟨η l₀, hη0 l₀, hl₀⟩
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  set m₀ := Real.cos r₀ - tanδ * Real.sin r₀
  have hm₀ : 0 < m₀ := sector_const_pos hr0 hr
  have hs1 : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hF : ContDiff ℝ ∞ fun z => planeRot i j (-M.α) (σ z) :=
    ((contDiff_planeRot (i := i) (j := j)).comp (contDiff_const.prodMk contDiff_id)).comp hσ
  refine ⟨⌈2 * C₀⌉₊, M.κ * (η₀ * m₀), mul_pos M.κ_pos (mul_pos hη₀ hm₀),
    ⟨fun l => (hg l).comp hF, fun l z hz => ?_, fun l l' hll => ?_, fun l x hx z hz => ?_⟩⟩
  · have h1 := hC l _ (subset_tsupport _ hz)
    intro l'
    exact (hσb (2 * C₀) z (planeRot_bound hij _ _ C₀ fun q =>
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ q)).trans (h1.trans (hC₀ l))) l').trans
        (Nat.le_ceil _)
  · exact ((hgs hll).preimage _).mono (tsupport_comp_subset_preimage (g l) hF.continuous)
      (tsupport_comp_subset_preimage (g l') hF.continuous)
  · rw [hrot] at hz
    obtain ⟨x', hx', e⟩ := hσr x z
    set y := planeRot i j (-(M.α + x')) (σ z)
    have hy : planeRot i j (-M.α) (σ (planeRot i j (-x) z)) = y := by
      rw [e, planeRot_add hij, ← neg_add]
    have hyz : σ z = planeRot i j (M.α + x') y := by
      rw [planeRot_add hij, add_neg_cancel, planeRot_zero]
    have hyt : y ∈ tsupport (g l) := by
      rw [← hy]; exact subset_tsupport _ hz
    obtain ⟨h1, h2⟩ := hsec l y hyt
    have hxI : |x'| ∈ Icc 0 r₀ := ⟨abs_nonneg _, (hx'.trans_lt hx).le⟩
    have key : ∀ t : ℝ, |t| = |y j| → ((s : ℤ) : ℝ) * y i * m₀ ≤
        Real.cos |x'| * (((s : ℤ) : ℝ) * y i) - Real.sin |x'| * t := fun t ht =>
      sector_height hr hxI h1 (by rwa [ht])
    have h4 : η₀ * m₀ ≤ (((s : ℤ) : ℝ) * y i) * m₀ :=
      mul_le_mul_of_nonneg_right ((hηle l).trans (hη l y hyt)) hm₀.le
    have h5 : (((s : ℤ) : ℝ) * y i) * m₀ ≤
        ((s : ℤ) : ℝ) * (Real.cos x' * y i - Real.sin x' * y j) := by
      rcases abs_choice x' with h | h
      · refine (key (((s : ℤ) : ℝ) * y j) (by rw [abs_mul, hs1, one_mul])).trans (le_of_eq ?_)
        rw [h]; ring
      · refine (key (-(((s : ℤ) : ℝ) * y j)) (by rw [abs_neg, abs_mul, hs1, one_mul])).trans
          (le_of_eq ?_)
        rw [h, Real.cos_neg, Real.sin_neg]; ring
    rw [hσL, hyz, M.L_planeRot]
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) M.κ_pos.le
    linarith

end Setup

/-! ## The chart vector does not depend on the box -/

section Congr

variable {d : ℕ} [hd : Fact (2 < d)] {c : ChartMirror d} {T : TestFamily d}

/-- **`offW` depends only on the tests and the offsets.** -/
theorem offW_congr [MomentScales d]
    (FT : FamilyReflection T c.real) (hT : IsSuppDense T c.real) {k : ℕ}
    {G G' : Fin k → (Fin d → ℝ) → ℝ} {e e' a a' b b' : Fin d → ℝ} {R R' : Fin k → ℕ}
    (hG : ∀ l, ContDiff ℝ ∞ (G l)) (hG' : ∀ l, ContDiff ℝ ∞ (G' l))
    (hB : OffsetBox c.real G e a b R) (hB' : OffsetBox c.real G' e' a' b' R') (h : G = G')
    (he : e = e') (ha : a = a') (hb : b = b') (A : ℝ × ℝ) :
    offW FT hT hG hB A = offW FT hT hG' hB' A := by
  subst h he ha hb
  rfl

end Congr

/-! ## The step conditions at all heights -/

/-- **The step conditions hold at all heights for small `c_*`**: since `a > π/(2μ)`, the scale
`e^{-μY}` is smaller than the rate `e^{-πY/(2a)}` for every `Y ≥ 0`. -/
theorem exists_step_small {μ a a₁ δ ε : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (ha₁ : π / (2 * μ) < a₁)
    (ha₁a : a₁ < a) (hε : 0 < ε) :
    ∃ c₁ > 0, ∀ cs ≤ c₁, ∀ Y ≥ 0, 8 * (2 * (cs * Real.exp (-(μ * Y)))) ≤ rectRate a a₁ δ (Y + 1) ∧
      8 * cs ≤ ε := by
  have hπ := Real.pi_pos
  have ha0 : 0 < a₁ := lt_trans (by positivity) ha₁
  have ha : 0 < a := ha0.trans ha₁a
  set lam := π / (2 * a) with hlam
  have hlam0 : 0 < lam := by positivity
  have hcos : 0 < Real.cos (lam * a₁) := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hlam0 ha0], ?_⟩
    calc lam * a₁ < lam * a := mul_lt_mul_of_pos_left ha₁a hlam0
      _ = π / 2 := by rw [hlam]; field_simp
  have hlμ : lam ≤ μ := by
    rw [hlam, div_le_iff₀ (by positivity)]
    have := ha₁.trans ha₁a
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  set q := δ * Real.cos (lam * a₁) * Real.exp (-lam) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨min (q / 16) (ε / 8), by positivity, fun cs hcs Y hY => ⟨?_, ?_⟩⟩
  · have h1 : 16 * cs ≤ q := by linarith [hcs.trans (min_le_left _ _)]
    have h2 : Real.exp (-(μ * Y)) ≤ Real.exp (-(lam * Y)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hlμ hY))
    have h3 : rectRate a a₁ δ (Y + 1) = q * Real.exp (-(lam * Y)) := by
      rw [rectRate, hq, mul_assoc (δ * Real.cos (lam * a₁)), ← Real.exp_add]; congr 2; ring
    rw [h3]
    calc 8 * (2 * (cs * Real.exp (-(μ * Y)))) = 16 * cs * Real.exp (-(μ * Y)) := by ring
      _ ≤ q * Real.exp (-(μ * Y)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ q * Real.exp (-(lam * Y)) := mul_le_mul_of_nonneg_left h2 hq0.le
  · linarith [hcs.trans (min_le_right _ _)]

/-! ## The strip vectors -/

section Strip

variable {n : ℕ} {i j : Fin 3} {c : ChartMirror 3} {hij : i ≠ j}

/-- The decay and the `L⁴` representatives of `IsStripInput` are part of `VectorInput`. -/
theorem coeffDecay_realL4_of_vectorInput [MomentScales 3]
    {B : Type*} [Countable B] {base : B → SuppBase 3}
    {W : ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)} {a Y D : ℝ}
    {P : ℝ → ℤ × ℤ → ((ℕ → ℝ) → ℂ) → Prop}
    (h : VectorInput (suppRefl (sumBase base) c) W a Y D P) :
    CoeffDecay W a Y D ∧ RealL4 W a D := by
  have H : ∀ q (x : ℝ), ∃ Wq : OSVec (reflL2 (lawRefl (suppRefl (sumBase base) c).θ)
      (measurePreserving_lawRefl (by norm_num : 2 < 3) (suppRefl (sumBase base) c)))
      (halfV (T := suppFamily (sumBase base)) (posIdx (suppFamily (sumBase base)) c.real)
        (by norm_num : 2 < 3)), |x| ≤ a →
      W q x = (Wq : UniformSpace.Completion (OSVec _ _)) ∧
      MemLp (Wq.vec : (ℕ → ℝ) → ℂ) 4 (isingLaw (suppFamily (sumBase base)) (by norm_num) :
        Measure (ℕ → ℝ)) ∧
      eLpNorm (Wq.vec : (ℕ → ℝ) → ℂ) 4 (isingLaw (suppFamily (sumBase base)) (by norm_num) :
        Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (D * AngleCharts.fourierWeight q) := fun q x => by
    by_cases hx : |x| ≤ a
    · obtain ⟨Wq, h1, -, h3, h4⟩ := h.rep q x hx
      exact ⟨Wq, fun _ => ⟨h1.symm, h3, h4⟩⟩
    · exact ⟨0, fun hx' => absurd hx' hx⟩
  choose Wl hWl using H
  exact ⟨fun q => ⟨h.hol q, h.bound q⟩, Wl, fun q x hx => (hWl q x hx).1,
    fun q x hx => (hWl q x hx).2⟩

/-- The slab scales satisfy the step conditions of the strip vectors. -/
theorem step_conditions (S : ChartSetup c) (M : MirrorFrame c hij S.F) (G : EvenScales)
    {a a₁ δ ε : ℝ} (H : ∀ Y ≥ 0, 8 * (2 * (G.cs * Real.exp (-(G.μ * Y)))) ≤
      rectRate a a₁ δ (Y + 1) ∧ 8 * G.cs ≤ ε) (k : ℕ) (j' : ℤ) :
    8 * G.h M k j' ≤ rectRate a a₁ δ (G.Y₀ k + 1) ∧ G.h M k j' * Real.exp (G.Y₀ k + 1) ≤ 1 ∧
      4 * G.h M k j' * S.ℓ ≤ ε ∧ G.h M k j' ≤ 1 := by
  have hY : 0 ≤ G.Y₀ k := zero_le_two.trans (G.two_le k)
  have hκ : 1 ≤ M.κ := rate_eq_κ S M ▸ S.one_le
  have h1 : G.h M k j' ≤ 2 * (G.cs * Real.exp (-(G.μ * G.Y₀ k))) :=
    (div_le_self (G.t_pos k j').le hκ).trans ((G.t_le k j').trans
      (mul_le_mul_of_nonneg_left (G.x_le_exp k j') zero_le_two))
  have h2 := step_mul_exp_le_one G.one_le_μ G.cs_le hY h1
  refine ⟨(mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (H _ hY).1, h2, ?_, ?_⟩
  · rw [rate_eq_κ S M, mul_assoc, mul_comm (G.h M k j'), G.κ_mul_h]
    linarith [G.t_le k j', G.x_le k j', (H _ hY).2]
  · nlinarith [Real.add_one_le_exp (G.Y₀ k + 1), G.h_pos M k j']

variable (S : ChartSetup c) (M : MirrorFrame c hij S.F)
  (hrot : ∀ s z, S.C.rot s z = planeRot i j (-s) z)

include hrot

theorem frameTests_rot_right (g : Fin n → (Fin 3 → ℝ) → ℝ) (x : ℝ) :
    (fun l => frameTests i j M.α id g l ∘ S.C.rot x) =
      fun l => rotTests i j g (M.α + x) l ∘ id := by
  funext l z
  simp only [comp_apply, frameTests, rotTests, id_eq]
  rw [hrot, planeRot_add hij, ← neg_add]

theorem frameTests_rot_left (g : Fin n → (Fin 3 → ℝ) → ℝ) (x : ℝ) :
    (fun l => frameTests i j M.α c.real.τ g l ∘ S.C.rot (-x)) =
      fun l => rotTests i j g (M.α + x) l ∘ c.real.τ := by
  funext l z
  simp only [comp_apply, frameTests, rotTests]
  rw [← S.C.conj, hrot, planeRot_add hij, ← neg_add]

/-- **The strip vectors of the right side**, for tests in the positive sector: for small `c_*` and
all blocks, from rotation invariance at order `n + n`. -/
theorem exists_hasStripInput_right [MomentScales 3]
    {g : Fin n → (Fin 3 → ℝ) → ℝ} (hg : ∀ l, ContDiff ℝ ∞ (g l))
    (hgc : ∀ l, HasCompactSupport (g l))
    (hgs : Pairwise fun l l' => Disjoint (tsupport (g l)) (tsupport (g l')))
    (hsec : ∀ l, tsupport (g l) ⊆ posSector i j) {r : ℝ} (X : OffsetCut r) {b a₀ μ : ℝ}
    (hb : 0 ≤ b) (hμ : 0 < μ) (ha₀ : a₀ ≤ π / (2 * μ)) (hμ₁ : π / (2 * μ) + π / 128 < π / 2)
    (hinv : RotInvariantSep (isingMoment (by norm_num : 2 < 3)) S.C.rot (n + n)) :
    ∃ c₁ > 0, ∀ G : EvenScales, G.μ = μ → G.cs ≤ c₁ → ∀ {B : Type*} [Countable B]
      {base : B → SuppBase 3} (hT : IsSuppDense (suppFamily (sumBase base)) c.real),
      HasStripInput hT M G X b a₀ 1 contDiff_id hg := by
  have hμV : 0 < π / (2 * μ) := by positivity
  obtain ⟨a₁, h1, h1'⟩ := exists_between (show π / (2 * μ) < π / 2 - π / 128 by linarith)
  obtain ⟨a, h2, h2'⟩ := exists_between h1'
  obtain ⟨aV, h3, h3'⟩ := exists_between h2'
  obtain ⟨r₀, h4, h4'⟩ := exists_between h3'
  obtain ⟨N, ε, hε, hR⟩ := exists_rotTest S M hrot (by linarith : 0 ≤ r₀) (by linarith) 1
    contDiff_id (fun w => by simp) (fun _ _ h => h) (fun x z => ⟨x, rfl, rfl⟩) hg hgc hgs
    fun l z hz => by simpa [posSector] using hsec l hz
  have hℓ0 : 0 < S.ℓ := zero_lt_one.trans_le S.one_le
  obtain ⟨D, hD0, hD⟩ := exists_vectorInput S hε hR hinv (δ := ε / S.ℓ) (div_pos hε hℓ0)
    (div_mul_cancel₀ _ hℓ0.ne').le (by linarith) h3 h4 X.cut X.cut X.K_nonneg X.bound X.bound
  obtain ⟨c₁, hc₁, H⟩ := exists_step_small hμ (div_pos hε hℓ0) h1 h2 hε
  refine ⟨c₁, hc₁, fun G hGμ hG B _ base hT => ?_⟩
  subst hGμ
  have st := fun k j' => step_conditions S M G (H _ hG) k j'
  have V := fun k j' => (hD (suppRefl (sumBase base) c) hT (G.h M k j') (G.Y₀ k + 1) a₁
    (π / (2 * G.μ)) (G.Y₀ k) (by linarith) h2.le (by linarith [G.two_le k]) (G.h_pos M k j')
    (st k j').1 (st k j').2.1 (st k j').2.2.1 h1 (lt_add_one _)).1.mono (le_max_left D 1)
  have hxr : ∀ x ∈ Icc b a₀, |x| < r₀ := fun x hx => by
    rw [abs_of_nonneg (hb.trans hx.1)]; linarith [hx.2]
  refine ⟨fun _ => stripBox S.F N, fun k j' A z => chartToLawEₗᵢ (suppRefl (sumBase base) c) hT
      (moveR (isingS S.F) (isingU S.F) (chartV (isingMoment _) aV hε hR) (G.h M k j') A z),
    max D 1, max D 1, fun _ => one_le_stripBox S.F N, fun k j' x hx => ?_,
    fun k j' x hx hB A hA => ?_, by positivity,
    fun k j' => (coeffDecay_realL4_of_vectorInput (V k j')).1, by positivity,
    fun k j' => (coeffDecay_realL4_of_vectorInput (V k j')).2⟩
  · have h := offsetBox_rot S.F S.rate hℓ0 hR (hxr x hx) (G.h_pos M k j').le (st k j').2.2.2
      (st k j').2.2.1 (σ := -1) (by simp)
    rw [frameTests_rot_right S M hrot] at h
    simpa using h
  · obtain ⟨hA1, hA2⟩ := abs_le_of_cut2_ne X.cut hA
    refine (chartToLaw_moveR S.F _ hT S.rate hℓ0 hε hR (hxr x hx) (G.h_pos M k j') (st k j').2.2.2
      (st k j').2.2.1 hA1 hA2).trans ?_
    exact offW_congr _ hT _ _ _ _ (frameTests_rot_right S M hrot g x) rfl (by simp) rfl A

/-- **The strip vectors of the left side**, for tests in the negative sector read through the
reflection of the mirror. -/
theorem exists_hasStripInput_left [MomentScales 3]
    {g : Fin n → (Fin 3 → ℝ) → ℝ} (hg : ∀ l, ContDiff ℝ ∞ (g l))
    (hgc : ∀ l, HasCompactSupport (g l))
    (hgs : Pairwise fun l l' => Disjoint (tsupport (g l)) (tsupport (g l')))
    (hsec : ∀ l, tsupport (g l) ⊆ negSector i j) {r : ℝ} (X : OffsetCut r) {b a₀ μ : ℝ}
    (hb : 0 ≤ b) (hμ : 0 < μ) (ha₀ : a₀ ≤ π / (2 * μ)) (hμ₁ : π / (2 * μ) + π / 128 < π / 2)
    (hinv : RotInvariantSep (isingMoment (by norm_num : 2 < 3)) S.C.rot (n + n)) :
    ∃ c₁ > 0, ∀ G : EvenScales, G.μ = μ → G.cs ≤ c₁ → ∀ {B : Type*} [Countable B]
      {base : B → SuppBase 3} (hT : IsSuppDense (suppFamily (sumBase base)) c.real),
      HasStripInput hT M G X b a₀ (-1) M.contDiff_τ hg := by
  have hμV : 0 < π / (2 * μ) := by positivity
  obtain ⟨a₁, h1, h1'⟩ := exists_between (show π / (2 * μ) < π / 2 - π / 128 by linarith)
  obtain ⟨a, h2, h2'⟩ := exists_between h1'
  obtain ⟨aV, h3, h3'⟩ := exists_between h2'
  obtain ⟨r₀, h4, h4'⟩ := exists_between h3'
  obtain ⟨N, ε, hε, hR⟩ := exists_rotTest S M hrot (by linarith : 0 ≤ r₀) (by linarith) (-1)
    M.contDiff_τ (fun w => by rw [M.L_τ]; simp) (abs_le_of_τ S.F)
    (fun x z => ⟨-x, abs_neg x, by
      have h := S.C.conj (-x) z
      rw [hrot, hrot, neg_neg] at h
      rw [neg_neg, h]⟩) hg hgc hgs
    fun l z hz => by simpa [negSector] using hsec l hz
  have hℓ0 : 0 < S.ℓ := zero_lt_one.trans_le S.one_le
  obtain ⟨D, hD0, hD⟩ := exists_vectorInput S hε hR hinv (δ := ε / S.ℓ) (div_pos hε hℓ0)
    (div_mul_cancel₀ _ hℓ0.ne').le (by linarith) h3 h4 X.cut X.cut X.K_nonneg X.bound X.bound
  obtain ⟨c₁, hc₁, H⟩ := exists_step_small hμ (div_pos hε hℓ0) h1 h2 hε
  refine ⟨c₁, hc₁, fun G hGμ hG B _ base hT => ?_⟩
  subst hGμ
  have st := fun k j' => step_conditions S M G (H _ hG) k j'
  have V := fun k j' => (hD (suppRefl (sumBase base) c) hT (G.h M k j') (G.Y₀ k + 1) a₁
    (π / (2 * G.μ)) (G.Y₀ k) (by linarith) h2.le (by linarith [G.two_le k]) (G.h_pos M k j')
    (st k j').1 (st k j').2.1 (st k j').2.2.1 h1 (lt_add_one _)).2.mono (le_max_left D 1)
  have hxr : ∀ x ∈ Icc b a₀, |-x| < r₀ := fun x hx => by
    rw [abs_neg, abs_of_nonneg (hb.trans hx.1)]; linarith [hx.2]
  refine ⟨fun _ => stripBox S.F N, fun k j' A z => chartToLawEₗᵢ (suppRefl (sumBase base) c) hT
      (moveL (isingS S.F) (isingU S.F) (chartV (isingMoment _) aV hε hR) (G.h M k j') A z),
    max D 1, max D 1, fun _ => one_le_stripBox S.F N, fun k j' x hx => ?_,
    fun k j' x hx hB A hA => ?_, by positivity,
    fun k j' => (coeffDecay_realL4_of_vectorInput (V k j')).1, by positivity,
    fun k j' => (coeffDecay_realL4_of_vectorInput (V k j')).2⟩
  · have h := offsetBox_rot S.F S.rate hℓ0 hR (hxr x hx) (G.h_pos M k j').le (st k j').2.2.2
      (st k j').2.2.1 (σ := 1) (by simp)
    rw [frameTests_rot_left S M hrot] at h
    simpa using h
  · obtain ⟨hA1, hA2⟩ := abs_le_of_cut2_ne X.cut hA
    refine (chartToLaw_moveL S.F _ hT S.rate hℓ0 hε hR (hxr x hx) (G.h_pos M k j') (st k j').2.2.2
      (st k j').2.2.1 hA1 hA2).trans ?_
    exact offW_congr _ hT _ _ _ _ (frameTests_rot_left S M hrot g x) rfl (by simp) rfl A

end Strip

/-! ## Eq. `(two)` -/

section Two

variable {n : ℕ} {i j : Fin 3}

/-- **`EvenStrips` holds for small `c_*`**: the strip vectors of both sides at the coordinate and at
the diagonal mirror, from rotation invariance at order `n + n`. -/
theorem evenStrips_holds [MomentScales 3] (hij : i ≠ j) (cfg : TwoConfig 3 n i j)
    (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l)) (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)) {r : ℝ}
    (hr : r < 1) (P : PlanarDensity r) (X : OffsetCut r) {b a₀ μ : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ)
    (ha₀ : a₀ ≤ π / (2 * μ)) (hμ₁ : π / (2 * μ) + π / 128 < π / 2)
    (hinv : RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (n + n)) :
    ∃ c₁ > 0, ∀ G : EvenScales, G.μ = μ → G.cs ≤ c₁ →
      EvenStrips (hij := hij) cfg hgm hgp hr P X b a₀ G := by
  obtain ⟨s₁, p₁, H₁⟩ := exists_hasStripInput_left (coordSetup hij) (mirrorCoord hij)
    (fun _ _ => rfl) hgm cfg.gm.cpt cfg.gm.sep cfg.gm.sub X hb hμ ha₀ hμ₁ hinv
  obtain ⟨s₂, p₂, H₂⟩ := exists_hasStripInput_right (coordSetup hij) (mirrorCoord hij)
    (fun _ _ => rfl) hgp cfg.gp.cpt cfg.gp.sep cfg.gp.sub X hb hμ ha₀ hμ₁ hinv
  obtain ⟨s₃, p₃, H₃⟩ := exists_hasStripInput_left (diagUnitSetup hij) (mirrorDiag hij)
    (fun _ _ => rfl) hgm cfg.gm.cpt cfg.gm.sep cfg.gm.sub X hb hμ ha₀ hμ₁ hinv
  obtain ⟨s₄, p₄, H₄⟩ := exists_hasStripInput_right (diagUnitSetup hij) (mirrorDiag hij)
    (fun _ _ => rfl) hgp cfg.gp.cpt cfg.gp.sep cfg.gp.sub X hb hμ ha₀ hμ₁ hinv
  refine ⟨min (min s₁ s₂) (min s₃ s₄), lt_min (lt_min p₁ p₂) (lt_min p₃ p₄), fun G hG hc => ?_⟩
  exact ⟨H₁ G hG (hc.trans ((min_le_left _ _).trans (min_le_left _ _))) _,
    H₂ G hG (hc.trans ((min_le_left _ _).trans (min_le_right _ _))) _,
    H₃ G hG (hc.trans ((min_le_right _ _).trans (min_le_left _ _))) _,
    H₄ G hG (hc.trans ((min_le_right _ _).trans (min_le_right _ _))) _⟩

/-- **Eq. `(two)` for smooth outer tests** (Qiu, `sec:two`, dimension 3): rotation invariance of the
limit moments at order `n + n` gives an entire extension of `Q_g` of growth `exp((4μ + o(1)) Y)`,
`μ = 6/5`. This is the field `eqTwo` of `AngularInduction.PinnedOpen` for the configurations whose
outer tests are smooth. -/
theorem eqTwo_smooth [MomentScales 3] (hij : i ≠ j)
    (hinv : RotInvariantSep (isingMoment two_lt_three) (coordRot hij).rot (n + n))
    (cfg : TwoConfig 3 n i j) (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l))
    (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = evenQ hij isingSepDensity n cfg x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧ ContourGrowth F (4 * qiuμ) Y := by
  have hπ := Real.pi_pos
  obtain ⟨P⟩ := exists_planarDensity (r := 1 / 2) (by norm_num)
  obtain ⟨X⟩ := exists_offsetCut (r := 1 / 2) (by norm_num) (by norm_num)
  have e : π / (2 * qiuμ) = 5 * π / 12 := by
    change π / (2 * (6 / 5)) = _
    ring
  obtain ⟨c₀, h0, H⟩ := eqTwo_of_strip_pinned hij cfg hgm hgp (by norm_num) P X
  obtain ⟨c₁, h1, H'⟩ := evenStrips_holds hij cfg hgm hgp (by norm_num) P X (b := π / 24)
    (a₀ := 3 * π / 8) (by positivity) (zero_lt_one.trans_le one_le_qiuμ) (by rw [e]; linarith)
    (by rw [e]; linarith) hinv
  have hpos : 0 < min (1 / 8) (min c₀ c₁) := by positivity
  exact H hpos (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    (H' _ rfl ((min_le_right _ _).trans (min_le_right _ _)))

end Two

end StatMech.Ising.Scaling.Law.TwoSep
