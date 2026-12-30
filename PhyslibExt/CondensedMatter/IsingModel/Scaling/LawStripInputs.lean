/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripMove

/-!
# The Vector Inputs of Eq. `(one)` for Rotated Chart Tests

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`. `eq_one_qiuAt` asks for outer vectors `W^∓` with holomorphic coefficients
of quadratic decay on the rectangles of height `Y_k` (`hm`, `hp`), for `L⁴` representatives on the
real axis (`hrep`), and for the block identity with left and right representatives (`hdata`). This
file proves everything except the block identity.

* `ChartSetup c`: a mirror with its frame, chart rotation, plane and normal rate; the two mirror
  classes `coordSetup`, `diagSetup` (rates `1` and `2`).
* `outR`, `outL`: the offset coefficients of the two moved vectors, mapped into the law.
* `VectorInput`: the holomorphic bound and the `L⁴` representative of a family of coefficients, the
  representative being the coefficient of the smeared products (`IsOffRep`).
* `exists_vectorInput`: for one tuple of tests there is one constant for all steps and heights in
  the window, for every test family, both sides.
* `exists_height_threshold`: for `μ ≥ 1` the window holds for all heights above one threshold.
* `exists_vectorInputs_heights`: the vector inputs at Qiu's heights `h_k`, one constant, both sides,
  finitely many tuples, any test family and any rate `μ ≥ 1`, `π / (2μ) < r`.
* `eq_one_of_chart_tests`: eq. `(one)` from rotated chart tests, rotation invariance at the orders
  `2k` of the two sides, heights above the threshold, and the block identity.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawStripRep

open Filter Topology MeasureTheory Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.LawPairing StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.AngleCharts
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.WeightedStrip
open StatMech.Ising.Scaling.OffsetFourierDecay StatMech.Ising.Scaling.OffsetDerivsMove
open StatMech.Ising.Scaling.ShiftOrbitTests
open scoped ENNReal ContDiff NNReal Real

variable {d : ℕ}

/-! ## Mirrors with their rotation -/

/-- A mirror with a tangential frame `F`, the rotation `C` of the `(i, j)` plane containing the
normal, the second tangent vector `m'` and the rate `ℓ` of the normal. -/
structure ChartSetup (c : ChartMirror d) where
  /-- The frame. -/
  F : ShiftFrame c.real
  /-- The chart rotation. -/
  C : ChartRot c.real
  /-- First axis of the plane. -/
  i : Fin d
  /-- Second axis of the plane. -/
  j : Fin d
  hij : i ≠ j
  rot_eq : ∀ s z, C.rot s z = planeRot i j (-s) z
  /-- The derivative direction of the rotated tangent. -/
  m' : Fin d → ℝ
  tangent : ∀ s, C.rot s F.m = Real.cos s • F.m + Real.sin s • m'
  /-- The growth of the height functional along the normal. -/
  ℓ : ℝ
  rate : NormalRate F ℓ
  one_le : 1 ≤ ℓ
  norm_n : ‖F.n‖ ≤ 1
  norm_m : ‖F.m‖ ≤ 1

/-- The coordinate mirror `z_i = 0` with the rotation of the `(i, j)` plane. -/
noncomputable def coordSetup {i j : Fin d} (hij : i ≠ j) :
    ChartSetup (.coord i : ChartMirror d) where
  F := coordFrame hij
  C := coordRot hij
  i := i
  j := j
  hij := hij
  rot_eq _ _ := rfl
  m' := Pi.single i 1
  tangent := coordRot_tangent hij
  ℓ := 1
  rate := normalRate_coordFrame hij
  one_le := le_rfl
  norm_n := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by
    change ‖(Pi.single i 1 : Fin d → ℝ) l‖ ≤ 1
    by_cases h : l = i <;> simp [h]
  norm_m := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by
    change ‖(Pi.single j 1 : Fin d → ℝ) l‖ ≤ 1
    by_cases h : l = j <;> simp [h]

/-- The diagonal mirror `z_i = z_j` with the rotation of the `(i, j)` plane. -/
noncomputable def diagSetup {i j : Fin d} (hij : i ≠ j) :
    ChartSetup (.diag i j hij : ChartMirror d) where
  F := diagFrame hij
  C := diagRot hij
  i := i
  j := j
  hij := hij
  rot_eq _ _ := rfl
  m' := Pi.single i 1 - Pi.single j 1
  tangent := diagRot_tangent hij
  ℓ := 2
  rate := normalRate_diagFrame hij
  one_le := one_le_two
  norm_n := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by
    change ‖(Pi.single i 1 - Pi.single j 1 : Fin d → ℝ) l‖ ≤ 1
    by_cases h : l = i
    · subst h; simp [hij]
    · by_cases h' : l = j
      · subst h'; simp [h]
      · simp [h, h']
  norm_m := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by
    change ‖(Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) l‖ ≤ 1
    by_cases h : l = i
    · subst h; simp [hij]
    · by_cases h' : l = j
      · subst h'; simp [h]
      · simp [h, h']

/-! ## The outer coefficients and their inputs -/

section Vec

variable [hd : Fact (2 < d)] {T : TestFamily d} {c : ChartMirror d}

/-- `w` is the offset coefficient `q` of the products of smeared fields of the offset tests. -/
def IsOffRep [MomentScales d]
    (T : TestFamily d) (c : ChartMirror d) {k : ℕ} (G0 : Fin k → (Fin d → ℝ) → ℝ)
    (e₀ a b : Fin d → ℝ) (R : Fin k → ℕ) (χ : ℝ × ℝ → ℝ) (q : ℤ × ℤ) (w : (ℕ → ℝ) → ℂ) : Prop :=
  ∃ (hT : IsSuppDense T c.real) (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i))
    (hB : OffsetBox c.real G0 e₀ a b R),
    w =ᵐ[(isingLaw T hd.out : Measure (ℕ → ℝ))]
      ((coeffE χ (offU (hd := hd.out) hT hR hG hB) q :
        Lp ℂ 4 (isingLaw T hd.out : Measure (ℕ → ℝ))) : (ℕ → ℝ) → ℂ)

/-- The representative property of the rotated tests `f ∘ R_x` with step `s` and sign `σ`. -/
def IsRotRep [MomentScales d]
    (T : TestFamily d) (S : ChartSetup c) (B : ℕ) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ)
    (s σ : ℝ) (χ : ℝ × ℝ → ℝ) (x : ℝ) (q : ℤ × ℤ) (w : (ℕ → ℝ) → ℂ) : Prop :=
  IsOffRep T c (fun i => f i ∘ S.C.rot x) ((2 * s) • S.F.n) ((s * σ) • S.F.n) (-(s • S.F.m))
    (fun _ => stripBox S.F B) χ q w

/-- **The vector inputs of eq. `(one)`** for a family of coefficients `W` on `|Re z| ≤ a`,
`|Im z| ≤ Y`, with constant `D`: holomorphy, quadratic decay, and `L⁴` half-space representatives
on the real axis satisfying `P`. -/
structure VectorInput [MomentScales d]
    (FT : FamilyReflection T c.real) (W : ℤ × ℤ → ℂ → lawE FT) (a Y D : ℝ)
    (P : ℝ → ℤ × ℤ → ((ℕ → ℝ) → ℂ) → Prop) : Prop where
  hol : ∀ q, DiffContOnCl ℂ (W q) (rect a Y)
  bound : ∀ q, ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ Y → ‖W q z‖ ≤ D * fourierWeight q
  rep : ∀ q, ∀ x : ℝ, |x| ≤ a →
    ∃ Wq : OSVec (reflL2 (lawRefl FT.θ) (measurePreserving_lawRefl hd.out FT))
        (halfV (T := T) (posIdx T c.real) hd.out),
      (Wq : lawE FT) = W q x ∧ P x q (Wq.vec : (ℕ → ℝ) → ℂ) ∧
      MemLp (Wq.vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd.out : Measure (ℕ → ℝ)) ∧
      eLpNorm (Wq.vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd.out : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (D * fourierWeight q)

theorem fourierWeight_nonneg' (q : ℤ × ℤ) : 0 ≤ fourierWeight q := by
  unfold fourierWeight; positivity

theorem VectorInput.mono [MomentScales d]
    {FT : FamilyReflection T c.real} {W : ℤ × ℤ → ℂ → lawE FT} {a Y D D' : ℝ}
    {P : ℝ → ℤ × ℤ → ((ℕ → ℝ) → ℂ) → Prop} (h : VectorInput FT W a Y D P) (hD : D ≤ D') :
    VectorInput FT W a Y D' P where
  hol := h.hol
  bound q z h1 h2 := (h.bound q z h1 h2).trans
    (mul_le_mul_of_nonneg_right hD (fourierWeight_nonneg' q))
  rep q x hx := by
    obtain ⟨Wq, h1, h2, h3, h4⟩ := h.rep q x hx
    exact ⟨Wq, h1, h2, h3, h4.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD (fourierWeight_nonneg' q)))⟩

variable (FT : FamilyReflection T c.real) (hT : IsSuppDense T c.real) (S : ChartSetup c)
  {B : ℕ} {ε r : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}

/-- **The right outer coefficients** of eq. `(one)`: offset coefficients of `moveR`, in the law. -/
noncomputable def outR [MomentScales d]
    (aV : ℝ) (hε : 0 < ε) (h : RotTest S.C B ε r f) (χ : ℝ × ℝ → ℝ)
    (s : ℝ) (q : ℤ × ℤ) (z : ℂ) : lawE FT :=
  offsetCoeff χ (fun A z => chartToLawEₗᵢ FT hT
    (moveR (isingS S.F) (isingU S.F) (chartV (isingMoment hd.out) aV hε h) s A z)) q z

/-- **The left outer coefficients** of eq. `(one)`: offset coefficients of `moveL`, in the law. -/
noncomputable def outL [MomentScales d]
    (aV : ℝ) (hε : 0 < ε) (h : RotTest S.C B ε r f) (χ : ℝ × ℝ → ℝ)
    (s : ℝ) (q : ℤ × ℤ) (z : ℂ) : lawE FT :=
  offsetCoeff χ (fun A z => chartToLawEₗᵢ FT hT
    (moveL (isingS S.F) (isingU S.F) (chartV (isingMoment hd.out) aV hε h) s A z)) q z

end Vec

/-! ## One constant for all heights -/

/-- The rotated tests have compact support. -/
theorem hasCompactSupport_rot {c : ChartMirror d} (S : ChartSetup c) {B : ℕ} {ε r : ℝ} {k : ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (h : RotTest S.C B ε r f) (x : ℝ) (q : Fin k) :
    HasCompactSupport (f q ∘ S.C.rot x) := by
  refine hasCompactSupport_of_supportedIn (A := 2 * B) fun z hz => S.C.bound x z B ?_
  exact h.supp q _ hz

/-- One bound for the derivatives of order `≤ 4` of all rotated tests of a tuple. -/
theorem exists_bound_rotTest {c : ChartMirror d} (S : ChartSetup c) {B : ℕ} {ε r : ℝ} {k : ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (h : RotTest S.C B ε r f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x q, ∀ n ≤ 4, ∀ z, ‖iteratedFDeriv ℝ n (f q ∘ S.C.rot x) z‖ ≤ D := by
  choose D hD0 hD using fun q => exists_bound_iteratedFDeriv_rot S.hij (h.smooth q)
    (hasCompactSupport_of_supportedIn (h.supp q))
  refine ⟨∑ q, D q, Finset.sum_nonneg fun q _ => hD0 q, fun x q n hn z => ?_⟩
  have e : S.C.rot x = planeRot S.i S.j (-x) := funext (S.rot_eq x)
  rw [e]
  exact (hD q n hn _ z).trans
    (Finset.single_le_sum (f := D) (fun q _ => hD0 q) (Finset.mem_univ q))

section Exists

variable [hd : Fact (2 < d)] {c : ChartMirror d} (S : ChartSetup c)
  {B : ℕ} {ε r : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}

/-- **The vector inputs of eq. `(one)` for one tuple of rotated chart tests.** There is one constant
`D` such that for every test family, step `s` and height `Y` in the window
(`8 s ≤ rectRate a a₁ δ Y`, `s e^Y ≤ 1`, `4 s ℓ ≤ ε`) both outer families satisfy `VectorInput`.
Hypotheses: the test conditions `RotTest` and rotation invariance at order `2k`. -/
theorem exists_vectorInput [MomentScales d] (hε : 0 < ε) (h : RotTest S.C B ε r f)
    (hrot : RotInvariantSep (isingMoment hd.out) S.C.rot (k + k)) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ * S.ℓ ≤ ε) {a aV : ℝ} (ha : 0 < a) (har : a < aV) (haV : aV < r)
    {c₁ c₂ : ℕ → ℝ → ℝ}
    (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 ≤ K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K) :
    ∃ D, 0 ≤ D ∧ ∀ {T : TestFamily d} (FT : FamilyReflection T c.real)
      (hT : IsSuppDense T c.real) (s Y a₁ a' Y' : ℝ), 0 ≤ a₁ → a₁ ≤ a → 0 ≤ Y → 0 < s →
      8 * s ≤ rectRate a a₁ δ Y → s * Real.exp Y ≤ 1 → 4 * s * S.ℓ ≤ ε → a' < a₁ → Y' < Y →
      VectorInput FT (outR FT hT S aV hε h (fun A => c₁ 0 A.1 * c₂ 0 A.2) s) a' Y' D
          (IsRotRep T S B f s (-1) fun A => c₁ 0 A.1 * c₂ 0 A.2) ∧
        VectorInput FT (outL FT hT S aV hε h (fun A => c₁ 0 A.1 * c₂ 0 A.2) s) a' Y' D
          (fun x => IsRotRep T S B f s 1 (fun A => c₁ 0 A.1 * c₂ 0 A.2) (-x)) := by
  have hℓ0 : 0 < S.ℓ := zero_lt_one.trans_le S.one_le
  obtain ⟨Cw, -, hCw⟩ := exists_offsetFourierDecay_chart S.F hd.out (tendsto_isingSubseq _)
    (isMomentLimit_isingMoment _) hrot hε S.rot_eq S.tangent h S.rate hδ hδε ha har haV
  obtain ⟨E, hE0, hE⟩ := exists_bound_rotTest S h
  have hc0 := stripRepConst_nonneg (d := d) (fun _ : Fin k => stripBox S.F B) K hE0
  refine ⟨max (weightedConst K Cw δ) (stripRepConst d (fun _ : Fin k => stripBox S.F B) K E),
    hc0.trans (le_max_right _ _), ?_⟩
  intro T FT hT s Y a₁ a' Y' ha₁ ha₁a hY hs h8 hsY hsε ha' hY'
  obtain ⟨hR, hL⟩ := hCw s Y a₁ a' Y' K c₁ c₂ ha₁ ha₁a hY hs h8 hsY hc₁ hc₂ hK0 hK₁ hK₂ ha' hY'
  have hR' := offsetFourierDecay_map (chartToLawEₗᵢ FT hT) hR
  have hL' := offsetFourierDecay_map (chartToLawEₗᵢ FT hT) hL
  have hs1 : s ≤ 1 := by nlinarith [Real.add_one_le_exp Y]
  have hle : ∀ q, weightedConst K Cw δ * fourierWeight q ≤ max (weightedConst K Cw δ)
      (stripRepConst d (fun _ : Fin k => stripBox S.F B) K E) * fourierWeight q := fun q =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (fourierWeight_nonneg' q)
  have hle' : ∀ q, ENNReal.ofReal
      (stripRepConst d (fun _ : Fin k => stripBox S.F B) K E * fourierWeight q) ≤
      ENNReal.ofReal (max (weightedConst K Cw δ)
        (stripRepConst d (fun _ : Fin k => stripBox S.F B) K E) * fourierWeight q) := fun q =>
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (fourierWeight_nonneg' q))
  have hna : ∀ σ : ℝ, |σ| ≤ 1 → ‖(s * σ) • S.F.n‖ ≤ 1 := fun σ hσ => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    have h1 : s * |σ| ≤ 1 := (mul_le_mul hs1 hσ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h1 S.norm_n (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hnb : ‖-(s • S.F.m)‖ ≤ 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul hs1 S.norm_m (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hχ : ∀ A : ℝ × ℝ, c₁ 0 A.1 * c₂ 0 A.2 ≠ 0 → |A.1| ≤ 1 ∧ |A.2| ≤ 1 := fun A hA =>
    ⟨not_lt.1 fun h1 => hA (by rw [hc₁.supp _ h1, zero_mul]),
      not_lt.1 fun h1 => hA (by rw [hc₂.supp _ h1, mul_zero])⟩
  refine ⟨⟨fun q => (hR' q).1, fun q z h1 h2 => ((hR' q).2 z h1 h2).trans (hle q),
    fun q x hx => ?_⟩, ⟨fun q => (hL' q).1, fun q z h1 h2 => ((hL' q).2 z h1 h2).trans (hle q),
    fun q x hx => ?_⟩⟩
  · have hxr : |x| < r := by linarith [abs_nonneg x]
    have hσ : |(-1 : ℝ)| ≤ 1 := by simp
    have hB := offsetBox_rot S.F S.rate hℓ0 h hxr hs.le hs1 hsε hσ
    obtain ⟨Wq, h1, h2, h3, h4⟩ := exists_rep_offsetCoeff_offU FT hT
      (fun _ => one_le_stripBox S.F B) (contDiff_comp_rot h x) (hasCompactSupport_rot S h x) hB
      hc₁ hc₂ hK0 hK₁ hK₂ hE0 (fun p hp p' hp' i z => abs_iterD_le_of_norm_le
        (contDiff_comp_rot h x i) (hna _ hσ) hnb (hE x i) hp hp' z)
      (W := fun A z => chartToLawEₗᵢ FT hT
        (moveR (isingS S.F) (isingU S.F) (chartV (isingMoment hd.out) aV hε h) s A z)) (x := x)
      (fun A hA => chartToLaw_moveR S.F FT hT S.rate hℓ0 hε h hxr hs hs1 hsε (hχ A hA).1
        (hχ A hA).2) q
    exact ⟨Wq, h1, ⟨hT, _, _, _, h2⟩, h3, h4.trans (hle' q)⟩
  · have hxr : |-x| < r := by rw [abs_neg]; linarith [abs_nonneg x]
    have hσ : |(1 : ℝ)| ≤ 1 := by simp
    have hB := offsetBox_rot S.F S.rate hℓ0 h hxr hs.le hs1 hsε hσ
    obtain ⟨Wq, h1, h2, h3, h4⟩ := exists_rep_offsetCoeff_offU FT hT
      (fun _ => one_le_stripBox S.F B) (contDiff_comp_rot h (-x)) (hasCompactSupport_rot S h (-x))
      hB hc₁ hc₂ hK0 hK₁ hK₂ hE0 (fun p hp p' hp' i z => abs_iterD_le_of_norm_le
        (contDiff_comp_rot h (-x) i) (hna _ hσ) hnb (hE (-x) i) hp hp' z)
      (W := fun A z => chartToLawEₗᵢ FT hT
        (moveL (isingS S.F) (isingU S.F) (chartV (isingMoment hd.out) aV hε h) s A z)) (x := x)
      (fun A hA => chartToLaw_moveL S.F FT hT S.rate hℓ0 hε h hxr hs hs1 hsε (hχ A hA).1
        (hχ A hA).2) q
    exact ⟨Wq, h1, ⟨hT, _, _, _, h2⟩, h3, h4.trans (hle' q)⟩

end Exists

/-! ## The heights -/

/-- **The window holds above one height**: for `a₁ > π/(2μ)` and every `Y` above a threshold,
`16 c_s e^{-μY} ≤ rectRate a a₁ δ (Y + 1)` and `8 c_s e^{-μY} ≤ ε`. -/
theorem exists_height_threshold {μ cs a a₁ δ ε : ℝ} (hμ : 0 < μ) (hcs : 0 < cs) (hδ : 0 < δ)
    (ha₁ : π / (2 * μ) < a₁) (ha₁a : a₁ < a) (hε : 0 < ε) :
    ∃ Ym : ℝ, ∀ Y, Ym ≤ Y → 8 * (2 * (cs * Real.exp (-(μ * Y)))) ≤ rectRate a a₁ δ (Y + 1) ∧
      4 * (2 * (cs * Real.exp (-(μ * Y)))) ≤ ε := by
  have h1 : ∀ᶠ Y in (atTop : Filter ℝ),
      8 * (2 * (cs * Real.exp (-(μ * Y)))) ≤ rectRate a a₁ δ (Y + 1) := by
    rw [Filter.eventually_iff_seq_eventually]
    intro Y₀ hY₀
    filter_upwards [eventually_eight_mul_le_rectRate (cs := 2 * cs) (by positivity) hδ ha₁ ha₁a hμ
      hY₀] with k hk
    linarith
  have h2 : ∀ᶠ Y in (atTop : Filter ℝ), 4 * (2 * (cs * Real.exp (-(μ * Y)))) ≤ ε := by
    have ht : Tendsto (fun Y : ℝ => 4 * (2 * (cs * Real.exp (-(μ * Y))))) atTop
        (𝓝 (4 * (2 * (cs * 0)))) :=
      (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hμ)).const_mul cs).const_mul 2).const_mul 4
    exact ht.eventually_le_const (by simpa using hε)
  exact eventually_atTop.1 (h1.and h2)

/-! ## Eq. `(one)` -/

section One

variable [hd : Fact (2 < d)] {c : ChartMirror d}

/-- **The vector inputs at Qiu's heights, both sides, finitely many tuples.** For left tests `fL i`,
right tests `fR i`, a rate `μ ≥ 1` with `π / (2μ) < aV < r` and steps `s_k = h_k / ℓ`,
`h_k = qiuH μ cs Y₀ k`, there are a threshold `Ym` and one constant `D` such that for every
test family and all heights `Y₀ k ≥ Ym` both outer families satisfy `VectorInput` on
`|Re z| ≤ π/(2μ)`, `|Im z| ≤ Y₀ k`. The left tests are rotated by `-x` and the right tests by
`x`. -/
theorem exists_vectorInputs_heights [MomentScales d]
    (S : ChartSetup c) {ι : Type*} [Finite ι] {B : ℕ}
    {ε r aV : ℝ} (hε : 0 < ε) {kL kR : ι → ℕ} {fL : ∀ i, Fin (kL i) → (Fin d → ℝ) → ℝ}
    {fR : ∀ i, Fin (kR i) → (Fin d → ℝ) → ℝ} (hL : ∀ i, RotTest S.C B ε r (fL i))
    (hR : ∀ i, RotTest S.C B ε r (fR i))
    (hrotL : ∀ i, RotInvariantSep (isingMoment hd.out) S.C.rot (kL i + kL i))
    (hrotR : ∀ i, RotInvariantSep (isingMoment hd.out) S.C.rot (kR i + kR i))
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 ≤ K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {μ cs : ℝ} (hμ1 : 1 ≤ μ) (hμV : π / (2 * μ) < aV) (haV : aV < r) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) :
    ∃ Ym D : ℝ, 0 < D ∧ ∀ {T : TestFamily d} (FT : FamilyReflection T c.real)
      (hT : IsSuppDense T c.real) {Y₀ : ℕ → ℝ}, (∀ k, Ym ≤ Y₀ k) → (∀ k, 0 ≤ Y₀ k) →
      ∀ (i : ι) (k : ℕ),
        VectorInput FT
            (outL FT hT S aV hε (hL i) (fun A => c₁ 0 A.1 * c₂ 0 A.2) (qiuH μ cs Y₀ k / S.ℓ))
            (π / (2 * μ)) (Y₀ k) D
            (fun x => IsRotRep T S B (fL i) (qiuH μ cs Y₀ k / S.ℓ) 1
              (fun A => c₁ 0 A.1 * c₂ 0 A.2) (-x)) ∧
          VectorInput FT
            (outR FT hT S aV hε (hR i) (fun A => c₁ 0 A.1 * c₂ 0 A.2) (qiuH μ cs Y₀ k / S.ℓ))
            (π / (2 * μ)) (Y₀ k) D
            (IsRotRep T S B (fR i) (qiuH μ cs Y₀ k / S.ℓ) (-1)
              fun A => c₁ 0 A.1 * c₂ 0 A.2) := by
  have hμ : 0 < μ := zero_lt_one.trans_le hμ1
  have hℓ0 : 0 < S.ℓ := zero_lt_one.trans_le S.one_le
  obtain ⟨a₁, ha₁, ha₁r⟩ := exists_between hμV
  obtain ⟨a, ha₁a, har⟩ := exists_between ha₁r
  have ha₁0 : 0 < a₁ := lt_trans (by positivity) ha₁
  have hδ : 0 < ε / S.ℓ := div_pos hε hℓ0
  have hδε : ε / S.ℓ * S.ℓ ≤ ε := (div_mul_cancel₀ _ hℓ0.ne').le
  choose DL hDL0 hDL using fun i => exists_vectorInput S hε (hL i) (hrotL i) hδ hδε
    (ha₁0.trans ha₁a) har haV hc₁ hc₂ hK0 hK₁ hK₂
  choose DR hDR0 hDR using fun i => exists_vectorInput S hε (hR i) (hrotR i) hδ hδε
    (ha₁0.trans ha₁a) har haV hc₁ hc₂ hK0 hK₁ hK₂
  obtain ⟨D₁, hD₁⟩ := Finite.exists_le DL
  obtain ⟨D₂, hD₂⟩ := Finite.exists_le DR
  obtain ⟨Ym, hYm⟩ := exists_height_threshold (a := a) (a₁ := a₁) (δ := ε / S.ℓ) hμ hcs hδ ha₁
    ha₁a hε
  refine ⟨Ym, max D₁ (max D₂ 1),
    zero_lt_one.trans_le ((le_max_right D₂ 1).trans (le_max_right _ _)), ?_⟩
  intro T FT hT Y₀ hYmin hY i k
  have hs : 0 < (qiuH μ cs Y₀ k : ℝ) / S.ℓ := div_pos (qiuH_pos hcs Y₀ k) hℓ0
  have hsle : (qiuH μ cs Y₀ k : ℝ) / S.ℓ ≤ 2 * (cs * Real.exp (-(μ * Y₀ k))) :=
    (div_le_self (qiuH_pos hcs Y₀ k).le S.one_le).trans (qiuH_spec hcs Y₀ k).2.le
  have h4 : 4 * ((qiuH μ cs Y₀ k : ℝ) / S.ℓ) * S.ℓ ≤ ε := by
    rw [mul_assoc, div_mul_cancel₀ _ hℓ0.ne']
    exact (mul_le_mul_of_nonneg_left (qiuH_spec hcs Y₀ k).2.le (by norm_num)).trans
      (hYm _ (hYmin k)).2
  have h8 := (mul_le_mul_of_nonneg_left hsle (by norm_num : (0 : ℝ) ≤ 8)).trans
    (hYm _ (hYmin k)).1
  have h1 := step_mul_exp_le_one hμ1 hcs8 (hY k) hsle
  have hY1 : 0 ≤ Y₀ k + 1 := by linarith [hY k]
  exact ⟨(hDL i FT hT _ (Y₀ k + 1) a₁ (π / (2 * μ)) (Y₀ k) ha₁0.le ha₁a.le hY1 hs h8 h1 h4 ha₁
      (lt_add_one _)).2.mono ((hD₁ i).trans (le_max_left _ _)),
    (hDR i FT hT _ (Y₀ k + 1) a₁ (π / (2 * μ)) (Y₀ k) ha₁0.le ha₁a.le hY1 hs h8 h1 h4 ha₁
      (lt_add_one _)).1.mono ((hD₂ i).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩

/-- **Eq. `(one)` from rotated chart tests and the block identity.** The outer vectors of
`eq_one_qiuAt` are the offset coefficients of the moved chart vectors: left tests `fL i`, right
tests `fR i` for the finitely many classes `i = cl α` of frames, step `s_k = h_k / ℓ`. The
inputs `hm`, `hp`, `hrep` and the representatives of `hdata` are proved. Hypotheses left:
the tests (`RotTest`), rotation invariance at the orders `2 kL`, `2 kR`, heights above the
threshold `Ym`, and the block identity for the representatives `IsRotRep`. -/
theorem eq_one_of_chart_tests [MomentScales d]
    (S : ChartSetup c) {ι : Type*} [Finite ι] (cl : ℝ → ι) {B : ℕ}
    {ε r aV : ℝ} (hε : 0 < ε) {kL kR : ι → ℕ} {fL : ∀ i, Fin (kL i) → (Fin d → ℝ) → ℝ}
    {fR : ∀ i, Fin (kR i) → (Fin d → ℝ) → ℝ} (hL : ∀ i, RotTest S.C B ε r (fL i))
    (hR : ∀ i, RotTest S.C B ε r (fR i))
    (hrotL : ∀ i, RotInvariantSep (isingMoment hd.out) S.C.rot (kL i + kL i))
    (hrotR : ∀ i, RotInvariantSep (isingMoment hd.out) S.C.rot (kR i + kR i))
    {c₁ c₂ : ℕ → ℝ → ℝ} (hc₁ : Cutoff1 c₁) (hc₂ : Cutoff1 c₂) {K : ℝ} (hK0 : 0 ≤ K)
    (hK₁ : ∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) (hK₂ : ∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K)
    {μc a₀ K₀ : ℝ} (hμ : 0 < μc) (hμ1 : 1 ≤ μc) (hμV : π / (2 * μc) < aV)
    (haV : aV < r) (ha₀ : π / 8 < a₀)
    (ha₀μ : a₀ ≤ π / (2 * μc)) (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))))
    {cs : ℝ} (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) :
    ∃ Ym : ℝ, ∀ {Y₀ : ℕ → ℝ} (_ : ∀ k, 2 ≤ Y₀ k) (_ : ∀ k, Ym ≤ Y₀ k)
      (_ : Tendsto Y₀ atTop atTop) (hY : ∀ k, 0 ≤ Y₀ k) (P₀ : QiuProfile d) (E : QiuNormal c)
      (e₀ : Fin d → ℚ) (he : E.e = realVec e₀) {Q : ℝ → ℂ}
      (_ : ∀ α ∈ frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
        ∀ A C' : ℤ × ℤ → OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase suppPolyBase
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c).θ)
            (measurePreserving_lawRefl hd.out (suppRefl (sumBase (qiuTowerBase suppPolyBase
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)))
            (halfV (T := suppFamily (sumBase (qiuTowerBase suppPolyBase
                (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
              (posIdx (suppFamily (sumBase (qiuTowerBase suppPolyBase
                (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real) hd.out),
          (∀ p, IsRotRep (suppFamily (sumBase (qiuTowerBase suppPolyBase
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            S B (fL (cl α)) (qiuH μc cs Y₀ k / S.ℓ) 1
            (fun A => c₁ 0 A.1 * c₂ 0 A.2) (-x) p ((A p).vec : (ℕ → ℝ) → ℂ)) →
          (∀ q, IsRotRep (suppFamily (sumBase (qiuTowerBase suppPolyBase
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            S B (fR (cl α)) (qiuH μc cs Y₀ k / S.ℓ) (-1)
            (fun A => c₁ 0 A.1 * c₂ 0 A.2) x q ((C' q).vec : (ℕ → ℝ) → ℂ)) →
          SepBlockIdentity (suppRefl (sumBase (qiuTowerBase suppPolyBase
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c) Q α x
            (qiuTowerData suppPolyBase (qiuProfileAt P₀ hμ hcs hcs8 hY) E
              (qiuShiftAt μc cs Y₀ e₀)
              (fun k => realVec_qiuShift E e₀ he (qiuH μc cs Y₀ k)) k).toContBlocks A C'),
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
          ‖F θ‖ ≤ Real.exp ((2 * μc + ε k) * (Y₀ k - 2)) := by
  obtain ⟨Ym, D, hD, hin⟩ := exists_vectorInputs_heights S hε hL hR hrotL hrotR hc₁ hc₂ hK0 hK₁ hK₂
    hμ1 hμV haV hcs hcs8
  refine ⟨Ym, ?_⟩
  intro Y₀ hY₀2 hYmin hY₀ hY P₀ E e₀ he Q hblock
  have hT := isSuppDense_qiuTower (qiuProfileAt P₀ hμ hcs hcs8 hY) E
  have hW := hin (suppRefl (sumBase (qiuTowerBase suppPolyBase
    (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c) hT hYmin hY
  refine eq_one_qiuAt hμ ha₀ ha₀μ hK hY₀2 hY₀ hY hcs hcs8 hD hD.le suppPolyBase P₀ E e₀ he
    (fun α k => outL _ hT S aV hε (hL (cl α)) (fun A => c₁ 0 A.1 * c₂ 0 A.2)
      (qiuH μc cs Y₀ k / S.ℓ))
    (fun α k => outR _ hT S aV hε (hR (cl α)) (fun A => c₁ 0 A.1 * c₂ 0 A.2)
      (qiuH μc cs Y₀ k / S.ℓ))
    (fun α k i => ⟨(hW (cl α) k).1.hol i, (hW (cl α) k).1.bound i⟩)
    (fun α k i => ⟨(hW (cl α) k).2.hol i, (hW (cl α) k).2.bound i⟩)
    (fun α k q x hx => ?_) (fun α hα k x hx => ?_)
  · obtain ⟨W, h1, -, h3, h4⟩ := (hW (cl α) k).2.rep q x hx
    exact ⟨W, h1, h3, h4⟩
  · have hx' : |x| ≤ π / (2 * μc) := (abs_lt.2 hx).le.trans ha₀μ
    choose A hA1 hA2 _ hA4 using fun p => (hW (cl α) k).1.rep p x hx'
    choose C' hC1 hC2 _ hC4 using fun q => (hW (cl α) k).2.rep q x hx'
    exact ⟨A, C', _, _, hD.le, hD.le, hA1, hC1, hA4, hC4, hblock α hα k x hx A C' hA2 hC2⟩

end One

end StatMech.Ising.Scaling.LawStripRep
