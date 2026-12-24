/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotStrip
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStripRep

/-!
# The Moved Vectors of Eq. `(move)` on the Real Axis

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, eq. `(move)` and `sec:odd` steps (i), (ii). The outer vectors of eq. `(one)` are
defined off the real axis by the inverse semigroup, `W⁺(A, z) = e^{(2-A_t)hH} U(hA_y) V(z)`. At a
real angle they are products of smeared fields of the lowered and shifted tests. This file proves
that, in the model space and in the law.

* `invSemi_tanU_hvec`: `e^{bH} U(y) [g] = [g(· + b n - y m)]` for tests at height above `b ℓ`.
* `chartToLaw_invSemi`: at a real angle `x`, the image in the law of `e^{bH} U(y) V(x)` is the model
  vector `offW` of the rotated tests `f ∘ R_x`, for `b = (2 + σA₁)s`, `y = sA₂`, `A ∈ [-1, 1]²`.
* `offsetBox_rot`: the rotated tests satisfy the box hypothesis `OffsetBox` when `4 s ℓ ≤ ε`.
* `chartToLaw_moveR`, `chartToLaw_moveL`: the two moved vectors of eq. `(move)` at a real angle.
* `exists_bound_iteratedFDeriv_rot`: derivatives of the rotated tests are bounded uniformly in the
  angle.

The vector inputs of `eq_one_qiuAt` are put together in `LawStripInputs`.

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

/-! ## The inverse semigroup lowers the tests -/

section Lower

variable {R : SiteReflection d} {ρ : RealReflection R}
variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}
variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- A vector `S^t w` has spectral decay at the rate `t`. -/
theorem cutDecay_hol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →L[ℂ] H} (hS : 0 ≤ S) (hS1 : ‖S‖ ≤ 1) {t : ℝ} (ht : 0 < t) (w : H) :
    CutDecay S ‖w‖ t (hol S (t : ℂ) w) := by
  refine ⟨?_, fun L _ => norm_cut_hol_apply_le hS hS1 ht L w⟩
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_hol_le hS hS1 (by simpa using ht)))

/-- **`e^{bH} U(y) [g] = [g(· + b n - y m)]`** for `b > 0` and tests at height `≥ κ ℓ`, `κ > b`. -/
theorem invSemi_tanU_hvec (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {ℓ : ℝ} (hℓ : NormalRate F ℓ)
    (hℓ0 : 0 < ℓ) {b κ : ℝ} (hb : 0 < b) (hbκ : b < κ) (y : ℝ) {k B : ℕ}
    {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ q, GoodT ρ B (g q))
    (hh : ∀ q z, g q z ≠ 0 → κ * ℓ ≤ ρ.L z)
    (hg' : GoodTests ρ fun q z => g q (z + (b • F.n - y • F.m))) :
    invSemi (transferS M (osSemigroup' F M hd hφ hM)) b
        (tanU F M hd hφ hM y (hvec (CMono.of g (GoodT.tests hg)))) =
      hvec (CMono.of _ hg') := by
  obtain ⟨hS, hS1, hSU⟩ := transferS_spec F M hd hφ hM
  have hU := shiftCommutes_of_commute hS fun y => (hSU y).1
  have hT := tangentialShift_of_commute hS (fun y => (hSU y).1) fun y => (hSU y).2
  have hg1 : ∀ q, GoodT ρ _ (fun z => g q (z + b • F.n)) := fun q =>
    (hg q).lower hℓ fun z hz => (mul_le_mul_of_nonneg_right hbκ.le hℓ0.le).trans (hh q z hz)
  have hh1 : ∀ q z, g q (z + b • F.n) ≠ 0 → (κ - b) * ℓ ≤ ρ.L z := fun q z hz => by
    have := hh q _ hz
    rw [hℓ] at this
    linarith
  have hg2 := fun q => (hg1 q).lower hℓ (hh1 q)
  obtain ⟨D, hdec⟩ : ∃ D, CutDecay (transferS M (osSemigroup' F M hd hφ hM)) D (κ - b)
      (hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests hg1))) := by
    rw [hvec_eq_hol F hd hφ hM (sub_pos.2 hbκ) (GoodT.tests hg1) (GoodT.tests hg2)]
    exact ⟨_, cutDecay_hol hS hS1 (sub_pos.2 hbκ) _⟩
  rw [hvec_eq_hol F hd hφ hM hb (GoodT.tests hg) (GoodT.tests hg1), hU.apply_hol,
    invSemi_hol hS hS1 hb (sub_pos.2 hbκ) (CutDecay.apply (hT.contr y) (hT.comm y) hdec),
    tanU_hvec]
  congr 1
  refine CMono.ext rfl (heq_of_eq (funext fun q => funext fun z => ?_))
  change g q (z - y • F.m + b • F.n) = g q (z + (b • F.n - y • F.m))
  congr 1
  abel

end Lower

/-! ## The box of the rotated tests -/

section Box

variable {R : SiteReflection d} {ρ : RealReflection R} {C : ChartRot ρ} {B : ℕ} {ε r : ℝ} {k : ℕ}
  {f : Fin k → (Fin d → ℝ) → ℝ}

/-- The box radius of the rotated tests after a shift by at most `4n`, `4m`. -/
noncomputable def stripBox (F : ShiftFrame ρ) (B : ℕ) : ℕ := 2 * B + ⌈4 * (‖F.n‖ + ‖F.m‖)⌉₊ + 1

theorem one_le_stripBox (F : ShiftFrame ρ) (B : ℕ) : 1 ≤ stripBox F B := Nat.le_add_left 1 _

/-- The offset point of the eq. `(move)` vectors: `s(2 + σA₁) n - s A₂ m`. -/
theorem offsetPt_frame (F : ShiftFrame ρ) (s σ : ℝ) (A : ℝ × ℝ) :
    offsetPt ((2 * s) • F.n) ((s * σ) • F.n) (-(s • F.m)) A =
      ((2 + σ * A.1) * s) • F.n - (s * A.2) • F.m := by
  simp only [offsetPt]
  module

/-- **The box hypothesis for rotated tests**: `4 s ℓ ≤ ε`, `s ≤ 1`, `|σ| ≤ 1`. -/
theorem offsetBox_rot (F : ShiftFrame ρ) {ℓ : ℝ} (hℓ : NormalRate F ℓ) (hℓ0 : 0 < ℓ)
    (h : RotTest C B ε r f) {x : ℝ} (hx : |x| < r) {s σ : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hsε : 4 * s * ℓ ≤ ε) (hσ : |σ| ≤ 1) :
    OffsetBox ρ (fun q => f q ∘ C.rot x) ((2 * s) • F.n) ((s * σ) • F.n) (-(s • F.m))
      (fun _ => stripBox F B) := by
  intro A h1 h2 q z hz
  have hσA : |σ * A.1| ≤ 3 / 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg σ, abs_nonneg A.1]
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσA
  rw [offsetPt_frame, C.tsupport_comp] at hz
  set u := (2 + σ * A.1) * s with hu
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) hs
  have hu4 : u ≤ 4 * s := by rw [hu]; gcongr; linarith
  have hv : |s * A.2| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hs]; nlinarith [abs_nonneg A.2]
  constructor
  · have hL := h.cone_tsupport hx q hz
    rw [show z + (u • F.n - (s * A.2) • F.m) = (z + u • F.n) + (-(s * A.2)) • F.m by module,
      F.Lm, hℓ] at hL
    nlinarith
  · intro j
    have hb := C.bound x _ (B : ℝ) (mem_cube_of_mem_tsupport (h.supp q) hz) j
    have hn : |F.n j| ≤ ‖F.n‖ := by simpa using norm_le_pi_norm F.n j
    have hm : |F.m j| ≤ ‖F.m‖ := by simpa using norm_le_pi_norm F.m j
    have h3 : |u * F.n j| ≤ 4 * ‖F.n‖ := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_mul (by linarith) hn (abs_nonneg _) (by norm_num)
    have h4 : |s * A.2 * F.m j| ≤ 4 * ‖F.m‖ := by
      rw [abs_mul]
      exact mul_le_mul hv hm (abs_nonneg _) (by norm_num)
    have hc := Nat.le_ceil (4 * (‖F.n‖ + ‖F.m‖))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hb
    simp only [stripBox]
    push_cast
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    obtain ⟨n1, n2⟩ := abs_le.1 h3
    obtain ⟨m1, m2⟩ := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩

end Box

/-! ## Derivatives of the rotated tests -/

/-- The rotated tests are smooth. -/
theorem contDiff_comp_rot {R : SiteReflection d} {ρ : RealReflection R} {C : ChartRot ρ} {B : ℕ}
    {ε r : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (h : RotTest C B ε r f) (x : ℝ) (q : Fin k) :
    ContDiff ℝ ∞ (f q ∘ C.rot x) :=
  (h.smooth q).comp (C.smooth.comp (contDiff_const.prodMk contDiff_id))

theorem hasCompactSupport_of_supportedIn {g : (Fin d → ℝ) → ℝ} {A : ℝ} (hg : SupportedIn A g) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_Icc (a := -A) (b := A))
    fun z hz => by
      by_contra hne
      exact hz fun l _ => abs_le.1 (hg z hne l)

/-- `planeRot` as a continuous linear map. -/
noncomputable def planeRotL (i j : Fin d) (s : ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := planeRot i j s
      map_add' := fun z m => by simpa using planeRot_add_smul i j s z m 1
      map_smul' := fun t z => by
        funext l
        simp only [planeRot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

theorem norm_planeRotL_le {i j : Fin d} (hij : i ≠ j) (s : ℝ) : ‖planeRotL i j s‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  exact abs_planeRot_le hij s z ‖z‖ (fun l => by simpa using norm_le_pi_norm z l) l

/-- **Uniform derivative bounds**: the derivatives of order `≤ 4` of `g ∘ R_x` are bounded by one
constant for all angles `x`. -/
theorem exists_bound_iteratedFDeriv_rot {i j : Fin d} (hij : i ≠ j) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≤ 4, ∀ s z, ‖iteratedFDeriv ℝ n (g ∘ planeRot i j s) z‖ ≤ D := by
  choose E hE using fun n : ℕ => (hgc.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top))
  have hE0 : ∀ n, 0 ≤ E n := fun n => (norm_nonneg _).trans (hE n 0)
  refine ⟨∑ n ∈ Finset.range 5, E n * 2 ^ n,
    Finset.sum_nonneg fun n _ => mul_nonneg (hE0 n) (by positivity), fun n hn s z => ?_⟩
  have e : g ∘ planeRot i j s = g ∘ planeRotL i j s := rfl
  rw [e, (planeRotL i j s).iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans ?_ (Finset.single_le_sum (f := fun n => E n * 2 ^ n)
    (fun n _ => mul_nonneg (hE0 n) (by positivity)) (Finset.mem_range.2 (by omega : n < 5)))
  exact mul_le_mul (hE n _) (pow_le_pow_left₀ (norm_nonneg _) (norm_planeRotL_le hij s) n)
    (by positivity) (hE0 n)

/-! ## The moved vectors in the law -/

section Law

variable [hd : Fact (2 < d)] {c : ChartMirror d} {C : ChartRot c.real} {B : ℕ} {ε r aV : ℝ}
  {k : ℕ}
  {f : Fin k → (Fin d → ℝ) → ℝ} (F : ShiftFrame c.real)

variable {T : TestFamily d} (FT : FamilyReflection T c.real) (hT : IsSuppDense T c.real)

/-- **The moved vector at a real angle is the model vector of the rotated tests**: with
`b = (2 + σA₁)s`, `y = sA₂`, the image in the law of `e^{bH} U(y) V(x)` is `offW` of the tests
`f ∘ R_x` with offset directions `s σ n`, `-s m` and base point `2 s n`. -/
theorem chartToLaw_invSemi [MomentScales d] {ℓ : ℝ} (hℓ : NormalRate F ℓ) (hℓ0 : 0 < ℓ) (hε : 0 < ε)
    (h : RotTest C B ε r f) {x : ℝ} (hx : |x| < r) {s σ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsε : 4 * s * ℓ ≤ ε) (hσ : |σ| ≤ 1) {A : ℝ × ℝ} (hA1 : |A.1| ≤ 1) (hA2 : |A.2| ≤ 1) :
    chartToLawEₗᵢ FT hT (invSemi (isingS F) ((2 + σ * A.1) * s)
        (isingU F (s * A.2) (chartV (isingMoment hd.out) aV hε h x))) =
      offW FT hT (contDiff_comp_rot h x) (offsetBox_rot F hℓ hℓ0 h hx hs.le hs1 hsε hσ) A := by
  have hσA : |σ * A.1| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul hσ hA1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨h1, h2⟩ := abs_le.1 hσA
  have hG := contDiff_comp_rot h x
  have hB := offsetBox_rot F hℓ hℓ0 h hx hs.le hs1 hsε hσ
  have e : (fun q => (offTest hG hB 0 0 q A).f) =
      fun q z => (f q ∘ C.rot x) (z + (((2 + σ * A.1) * s) • F.n - (s * A.2) • F.m)) := by
    funext q z
    rw [offTest_f, clampBox_of_le (by linarith) (by linarith), offsetPt_frame, iterD_zero_zero]
  have hgood := goodTests_offTest hG hB A
  have hgood' : GoodTests c.real fun q z =>
      (f q ∘ C.rot x) (z + (((2 + σ * A.1) * s) • F.n - (s * A.2) • F.m)) := e ▸ hgood
  rw [offW, chartV_ofReal hε h hx]
  congr 1
  refine (invSemi_tanU_hvec F hd.out _ _ hℓ hℓ0 (κ := ε / ℓ)
    (mul_pos (by linarith) hs) ?_ (s * A.2) (h.adm hε.le hx).goodT ?_ hgood').trans
    (hvec_of_congr e.symm _ _)
  · rw [lt_div_iff₀ hℓ0]
    have : (2 + σ * A.1) * s * ℓ ≤ 3 * s * ℓ := by gcongr; linarith
    nlinarith [mul_pos hs hℓ0]
  · intro q z hz
    rw [div_mul_cancel₀ _ hℓ0.ne']
    exact h.cone q x hx z hz

/-- **`W⁺` at a real angle** is the model vector of `f ∘ R_x`, sign `σ = -1`. -/
theorem chartToLaw_moveR [MomentScales d] {ℓ : ℝ} (hℓ : NormalRate F ℓ) (hℓ0 : 0 < ℓ) (hε : 0 < ε)
    (h : RotTest C B ε r f) {x : ℝ} (hx : |x| < r) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsε : 4 * s * ℓ ≤ ε) {A : ℝ × ℝ} (hA1 : |A.1| ≤ 1) (hA2 : |A.2| ≤ 1) :
    chartToLawEₗᵢ FT hT (moveR (isingS F) (isingU F)
        (chartV (isingMoment hd.out) aV hε h) s A x) =
      offW FT hT (contDiff_comp_rot h x)
        (offsetBox_rot F hℓ hℓ0 h hx hs.le hs1 hsε (σ := -1) (by simp)) A := by
  rw [← chartToLaw_invSemi F FT hT hℓ hℓ0 hε h hx hs hs1 hsε (by simp) hA1 hA2, moveR]
  congr 3
  ring

/-- **`W⁻` at a real angle** is the model vector of `f ∘ R_{-x}`, sign `σ = 1`. -/
theorem chartToLaw_moveL [MomentScales d] {ℓ : ℝ} (hℓ : NormalRate F ℓ) (hℓ0 : 0 < ℓ) (hε : 0 < ε)
    (h : RotTest C B ε r f) {x : ℝ} (hx : |-x| < r) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsε : 4 * s * ℓ ≤ ε) {A : ℝ × ℝ} (hA1 : |A.1| ≤ 1) (hA2 : |A.2| ≤ 1) :
    chartToLawEₗᵢ FT hT (moveL (isingS F) (isingU F)
        (chartV (isingMoment hd.out) aV hε h) s A x) =
      offW FT hT (contDiff_comp_rot h (-x))
        (offsetBox_rot F hℓ hℓ0 h hx hs.le hs1 hsε (σ := 1) (by simp)) A := by
  rw [← chartToLaw_invSemi F FT hT hℓ hℓ0 hε h hx hs hs1 hsε (by simp) hA1 hA2, moveL,
    ← Complex.ofReal_neg]
  congr 3
  ring

end Law

end StatMech.Ising.Scaling.LawStripRep
