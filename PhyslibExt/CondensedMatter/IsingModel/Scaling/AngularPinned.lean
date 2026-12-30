/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotationBridgeIsing
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The pinned angular inputs (Qiu `sec:odd`, `sec:two`)

`AngularInputs M C ιo ιe Qo Qe` takes its configuration families as parameters. Here they are
fixed, for `M = isingMoment hd`, the coordinate plane `(i, j)` and a separated density `S`
(`IsSepDensity`, which pins `S` on `sepSet`):

* `OddConfig d m i j` (order `2m+1`): an outer group of `m` tests in the negative narrow sector
  and one of `m` tests in the positive narrow sector (`|arg| < π/128`, Qiu `sec:ang`), each
  internally separated, a centre profile `ρ` in `(-1,1)²` and a centre test `f`. Every condition
  is `tsupport ⊆ U` with `U` open, continuity, or compact support.
* `oddQ hij S m c θ = lineQ (coordFrame hij) S gm gp ρ f θ` (#1195), the outer tests rotated by
  `θ` in the plane `(i, j)`: Qiu's `Q(θ)`.
* `TwoConfig d m i j` (order `2m+2`): the two outer groups, centre tests `f₋`, `f₊` with
  disjoint supports, a centre profile `ρ`, and a log-Gaussian weight (`mean`, `var ≠ 0`).
* `twoLineMoment`: the two centres read on the axis at `0` and at the displacement `w`, the
  positive group relative to the second centre. `evenQ … θ = ∫_{r>0} Q_r(θ) g(log r) dr/r`
  (Qiu eq.`qg`), `Q_r(θ)` with the jointly rotated configuration (`w = r R_θ e`).
* `oddConfig_nonzero`, `twoConfig_nonzero`: at every order there is a configuration all of whose
  outer tests and EFFECTIVE centre tests `ρ (x i, x j) · f x` are nonzero, so the hypotheses of
  `extConst` / `extBand` are not vacuous (even order needs a third axis `k ∉ {i, j}`).
* `thm_sep_pinned`, `momentRotInv_all_pinned`: the headline, from `PinnedInputs` for every
  coordinate plane, to `MomentRotInvSep (isingMoment hd)` and `LatticeDefect.MomentRotInv`.
* `EvenQBounded`: the uniform-in-`r` bound on `Q_r` that the even-order extension needs for the
  `r`-integral (Qiu's diameter-independent density bound, `reflection.tex`); not used here.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open Matrix Filter Topology MeasureTheory Set
open scoped Real ContDiff
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock

variable {d : ℕ}

/-! ## The coordinate frame and the narrow sectors -/

/-- The planar frame of the coordinate plane `(i, j)`: `L = x i`, `Y = x j`. -/
noncomputable def coordFrame {i j : Fin d} (hij : i ≠ j) : PlanarFrame d where
  L := LinearMap.proj i
  Y := LinearMap.proj j
  e := Pi.single i 1
  u := Pi.single j 1
  L_e := by simp
  L_u := by simp [hij]
  Y_e := by simp [hij.symm]
  Y_u := by simp

/-- Qiu's sector half-angle `δ = π/128`, as `tan δ`. -/
noncomputable def tanδ : ℝ := Real.tan (π / 128)

theorem tanδ_gt : 1 / 50 < tanδ := by
  have h1 : π / 128 < Real.tan (π / 128) :=
    Real.lt_tan (by positivity) (by linarith [Real.pi_pos])
  have h2 : 3 / 128 < π / 128 := by linarith [Real.pi_gt_three]
  unfold tanδ; linarith

/-- The positive narrow sector `{x i > 0, |x j| < tan δ · x i}`. -/
def posSector (i j : Fin d) : Set (Fin d → ℝ) := {z | 0 < z i ∧ |z j| < tanδ * z i}

/-- The negative narrow sector `{x i < 0, |x j| < tan δ · (-x i)}`. -/
def negSector (i j : Fin d) : Set (Fin d → ℝ) := {z | z i < 0 ∧ |z j| < tanδ * (-z i)}

theorem isOpen_posSector (i j : Fin d) : IsOpen (posSector i j) :=
  (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply j).abs (continuous_const.mul (continuous_apply i)))

theorem isOpen_negSector (i j : Fin d) : IsOpen (negSector i j) :=
  (isOpen_lt (continuous_apply i) continuous_const).inter
    (isOpen_lt (continuous_apply j).abs (continuous_const.mul (continuous_apply i).neg))

/-- The projection onto the axis `{x i = x j = 0}` (the coordinates `S` reads at a centre). -/
def axisPart (i j : Fin d) (z : Fin d → ℝ) : Fin d → ℝ := fun l => if l = i ∨ l = j then 0 else z l

theorem coordFrame_perp {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) :
    (coordFrame hij).perp z = axisPart i j z := by
  funext l
  simp only [PlanarFrame.perp, coordFrame, axisPart, LinearMap.coe_proj, Function.eval,
    Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hi : l = i
  · subst hi; simp [hij]
  · by_cases hj : l = j
    · subst hj; simp [Ne.symm hij]
    · simp [hi, hj]

/-! ## Smooth tents -/

/-- A smooth bump at `p` of radius `r` (a `ContDiffBump` with inner radius `r / 2`): nonnegative,
nonzero exactly on the open ball, and `0` when `r ≤ 0`. The smooth counterpart of `tent`. -/
noncomputable def stent (p : Fin d → ℝ) (r : ℝ) : (Fin d → ℝ) → ℝ :=
  if h : 0 < r then ⇑(⟨r / 2, r, half_pos h, half_lt_self h⟩ : ContDiffBump p) else 0

theorem contDiff_stent (p : Fin d → ℝ) (r : ℝ) : ContDiff ℝ ∞ (stent p r) := by
  unfold stent; split_ifs
  · exact ContDiffBump.contDiff _
  · exact contDiff_const

theorem continuous_stent (p : Fin d → ℝ) (r : ℝ) : Continuous (stent p r) :=
  (contDiff_stent p r).continuous

theorem stent_nonneg (p : Fin d → ℝ) (r : ℝ) (y : Fin d → ℝ) : 0 ≤ stent p r y := by
  unfold stent; split_ifs
  · exact ContDiffBump.nonneg _
  · exact le_rfl

theorem stent_ne_zero_iff {p : Fin d → ℝ} {r : ℝ} {y : Fin d → ℝ} :
    stent p r y ≠ 0 ↔ dist y p < r := by
  unfold stent; split_ifs with h
  · rw [← Function.mem_support, ContDiffBump.support_eq, Metric.mem_ball]
  · simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_iff, not_lt]
    exact (not_lt.1 h).trans dist_nonneg

theorem tsupport_stent_subset (p : Fin d → ℝ) (r : ℝ) :
    tsupport (stent p r) ⊆ Metric.closedBall p r :=
  closure_minimal (fun _ hy => le_of_lt (stent_ne_zero_iff.1 hy)) Metric.isClosed_closedBall

theorem hasCompactSupport_stent (p : Fin d → ℝ) (r : ℝ) : HasCompactSupport (stent p r) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_stent_subset p r)

theorem stent_self_pos (p : Fin d → ℝ) {r : ℝ} (hr : 0 < r) : 0 < stent p r p :=
  lt_of_le_of_ne (stent_nonneg p r p)
    (Ne.symm (stent_ne_zero_iff.2 (by rw [dist_self]; exact hr)))

/-! ## Configurations -/

/-- An outer group of `m` tests in the open set `U`: smooth (`C^∞`, which Qiu's estimates need:
the strip-vector decay comes from derivatives of the outer tests), compactly supported, closed
supports in `U`, pairwise disjoint closed supports. -/
structure GroupData (d m : ℕ) (U : Set (Fin d → ℝ)) where
  /-- The tests. -/
  g : Fin m → (Fin d → ℝ) → ℝ
  smooth : ∀ l, ContDiff ℝ ∞ (g l)
  cont : ∀ l, Continuous (g l)
  cpt : ∀ l, HasCompactSupport (g l)
  sub : ∀ l, tsupport (g l) ⊆ U
  sep : Pairwise fun l l' => Disjoint (tsupport (g l)) (tsupport (g l'))

/-- **Qiu's odd-order line configuration** (`sec:odd`), centre at planar position zero. -/
structure OddConfig (d m : ℕ) (i j : Fin d) where
  /-- The outer group in the negative sector. -/
  gm : GroupData d m (negSector i j)
  /-- The outer group in the positive sector. -/
  gp : GroupData d m (posSector i j)
  /-- The planar centre profile. -/
  ρ : ℝ × ℝ → ℝ
  ρ_cont : Continuous ρ
  ρ_cpt : HasCompactSupport ρ
  ρ_sub : tsupport ρ ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1
  /-- The centre test (for `d = 3`, a test in the third coordinate). -/
  f : (Fin d → ℝ) → ℝ
  f_cont : Continuous f
  f_cpt : HasCompactSupport f

/-- **Qiu's even-order two-centre configuration** (`sec:two`). -/
structure TwoConfig (d m : ℕ) (i j : Fin d) where
  /-- The outer group of the first centre, in the negative sector. -/
  gm : GroupData d m (negSector i j)
  /-- The outer group of the second centre, in the positive sector relative to it. -/
  gp : GroupData d m (posSector i j)
  /-- The planar centre profile. -/
  ρ : ℝ × ℝ → ℝ
  ρ_cont : Continuous ρ
  ρ_cpt : HasCompactSupport ρ
  ρ_sub : tsupport ρ ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1
  /-- The centre tests. -/
  fm : (Fin d → ℝ) → ℝ
  fp : (Fin d → ℝ) → ℝ
  fm_cont : Continuous fm
  fp_cont : Continuous fp
  fm_cpt : HasCompactSupport fm
  fp_cpt : HasCompactSupport fp
  /-- Disjoint supports in the axis coordinates (Qiu: "disjoint compact supports in the third
  coordinate"), so the two centres stay apart as `r → 0`. -/
  f_perp : Disjoint (axisPart i j '' tsupport fm) (axisPart i j '' tsupport fp)
  /-- The log-Gaussian weight `g = N(mean, var)`. -/
  mean : ℝ
  var : NNReal
  var_ne : var ≠ 0

/-! ## The angular functions -/

/-- Tests rotated by `θ` in the plane `(i, j)` (supports moved by `R_θ`). -/
noncomputable def rotTests (i j : Fin d) {n : ℕ} (g : Fin n → (Fin d → ℝ) → ℝ) (θ : ℝ) :
    Fin n → (Fin d → ℝ) → ℝ :=
  fun l z => g l (planeRot i j (-θ) z)

/-- **Qiu's `Q(θ)` in odd order**: `lineQ` (#1195) of the configuration rotated by `θ`. -/
noncomputable def oddQ {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (m : ℕ) (c : OddConfig d m i j) (θ : ℝ) : ℂ :=
  lineQ (coordFrame hij) (S (m + (1 + m))) (rotTests i j c.gm.g) (rotTests i j c.gp.g) c.ρ c.f θ

/-- The first centre slot of `Fin (m + (2 + m))`. -/
def centreIdx₁ (m : ℕ) : Fin (m + (2 + m)) := Fin.natAdd m (Fin.castAdd m 0)

/-- The second centre slot of `Fin (m + (2 + m))`. -/
def centreIdx₂ (m : ℕ) : Fin (m + (2 + m)) := Fin.natAdd m (Fin.castAdd m 1)

/-- The test list of a two-centre configuration with centre displacement `w`: `gm`, the two
centre profiles, and `gp` relative to the second centre. -/
noncomputable def twoTests (P : PlanarFrame d) {m : ℕ} (gm gp : Fin m → (Fin d → ℝ) → ℝ)
    (ρ : ℝ × ℝ → ℝ) (fm fp : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) :
    Fin (m + (2 + m)) → (Fin d → ℝ) → ℝ :=
  Fin.append gm (Fin.append ![fun z => ρ (P.L z, P.Y z) * fm z, fun z => ρ (P.L z, P.Y z) * fp z]
    fun l z => gp l (z - w))

/-- **The two-centre moment**: the centre slots of `S` are read on the axis at `0` and at `w`,
and integrated against the planar profile; the outer slots carry `gm` and `gp`. -/
noncomputable def twoLineMoment (P : PlanarFrame d) {m : ℕ}
    (S : (Fin (m + (2 + m)) → Fin d → ℝ) → ℝ) (gm gp : Fin m → (Fin d → ℝ) → ℝ)
    (ρ : ℝ × ℝ → ℝ) (fm fp : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∫ x, S (Function.update (Function.update x (centreIdx₁ m) (P.perp (x (centreIdx₁ m))))
      (centreIdx₂ m) (P.perp (x (centreIdx₂ m)) + w)) * ∏ l, twoTests P gm gp ρ fm fp w l (x l)

/-- **Qiu's `Q_r(θ)`**: centres at `0` and `r e`, the configuration jointly rotated by `θ`. -/
noncomputable def evenQr {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (m : ℕ) (c : TwoConfig d m i j) (r θ : ℝ) : ℝ :=
  twoLineMoment (coordFrame hij) (S (m + (2 + m))) (rotTests i j c.gm.g θ) (rotTests i j c.gp.g θ)
    c.ρ c.fm c.fp (r • planeRot i j θ (coordFrame hij).e)

/-- **Qiu's `Q_g(θ) = ∫_0^∞ Q_r(θ) g(log r) dr/r`** (eq.`qg`). -/
noncomputable def evenQ {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (m : ℕ) (c : TwoConfig d m i j) (θ : ℝ) : ℂ :=
  ((∫ r in Ioi (0 : ℝ),
    evenQr hij S m c r θ * ProbabilityTheory.gaussianPDFReal c.mean c.var (Real.log r) / r : ℝ) : ℂ)

/-- The uniform bound on `Q_r` in `r` that the even-order extension uses for the `r`-integral
(Qiu's diameter-independent density bound). A named Prop, not used by the assembly. -/
def EvenQBounded {i j : Fin d} (hij : i ≠ j) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) : Prop :=
  ∀ m (c : TwoConfig d m i j) (θ : ℝ), ∃ C : ℝ, ∀ r > 0, ‖evenQr hij S m c r θ‖ ≤ C

/-! ## Non-vacuity: configurations with nonzero tests exist at every order -/

/-- The smooth tent of radius `1` at `c • e_i`. -/
noncomputable def axisTent (i : Fin d) (c : ℝ) : (Fin d → ℝ) → ℝ :=
  stent (c • Pi.single i 1) 1

theorem tsupport_axisTent (i : Fin d) (c : ℝ) :
    tsupport (axisTent i c) ⊆ Metric.closedBall (c • Pi.single i 1) 1 := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  exact le_of_lt (stent_ne_zero_iff.1 hy)

theorem hasCompactSupport_axisTent (i : Fin d) (c : ℝ) : HasCompactSupport (axisTent i c) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_axisTent i c)

theorem axisTent_ne_zero (i : Fin d) (c : ℝ) : axisTent i c ≠ 0 := by
  intro h
  have := congrFun h (c • Pi.single i 1)
  exact (stent_self_pos (c • Pi.single i 1) one_pos).ne' this

theorem coord_of_mem_ball {i j : Fin d} (hij : i ≠ j) {c : ℝ} {z : Fin d → ℝ}
    (hz : z ∈ Metric.closedBall (c • Pi.single i 1 : Fin d → ℝ) 1) :
    |z i - c| ≤ 1 ∧ |z j| ≤ 1 := by
  rw [Metric.mem_closedBall] at hz
  have hi := (dist_le_pi_dist z (c • Pi.single i 1) i).trans hz
  have hj := (dist_le_pi_dist z (c • Pi.single i 1) j).trans hz
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Real.dist_eq] at hi hj
  simp only [↓reduceIte, mul_one, hij.symm, mul_zero, sub_zero] at hi hj
  exact ⟨hi, hj⟩

/-- A group of `m` nonzero tents along `s • e_i` (`s = ±1`), in the matching sector. -/
noncomputable def axisGroup {i j : Fin d} (hij : i ≠ j) (m : ℕ) (s : ℝ) (U : Set (Fin d → ℝ))
    (hU : ∀ l : Fin m,
      Metric.closedBall ((s * (100 * ((l : ℝ) + 1))) • Pi.single i 1 : Fin d → ℝ) 1 ⊆ U)
    (hs : s = 1 ∨ s = -1) : GroupData d m U where
  g l := axisTent i (s * (100 * ((l : ℝ) + 1)))
  smooth l := contDiff_stent _ _
  cont l := continuous_stent _ _
  cpt l := hasCompactSupport_axisTent _ _
  sub l := (tsupport_axisTent _ _).trans (hU l)
  sep l l' hll' := by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 := (coord_of_mem_ball hij (tsupport_axisTent _ _ hz)).1
    have h2 := (coord_of_mem_ball hij (tsupport_axisTent _ _ hz')).1
    have hne : (l : ℝ) ≠ l' := by exact_mod_cast Fin.val_injective.ne hll'
    have hd1 : (1 : ℝ) ≤ |(l : ℝ) - l'| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (l : ℕ) + 1 ≤ l' := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        have : ((l : ℕ) : ℝ) + 1 ≤ (l' : ℕ) := by exact_mod_cast this
        linarith
      · have : (l' : ℕ) + 1 ≤ l := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        have : ((l' : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast this
        linarith
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have : |s * (100 * ((l : ℝ) + 1)) - s * (100 * ((l' : ℝ) + 1))| ≤ 2 := by
      calc _ = |(z i - s * (100 * ((l' : ℝ) + 1))) - (z i - s * (100 * ((l : ℝ) + 1)))| := by
              congr 1; ring
        _ ≤ |z i - s * (100 * ((l' : ℝ) + 1))| + |z i - s * (100 * ((l : ℝ) + 1))| :=
              abs_sub _ _
        _ ≤ 2 := by linarith
    have e : s * (100 * ((l : ℝ) + 1)) - s * (100 * ((l' : ℝ) + 1)) = 100 * s * (l - l') := by ring
    rw [e, abs_mul, abs_mul, hs1] at this
    norm_num at this
    linarith

theorem ball_sub_posSector {i j : Fin d} (hij : i ≠ j) (l : ℕ) :
    Metric.closedBall ((1 * (100 * ((l : ℝ) + 1))) • Pi.single i 1 : Fin d → ℝ) 1 ⊆
      posSector i j := by
  intro z hz
  obtain ⟨h1, h2⟩ := coord_of_mem_ball hij hz
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hzi : 99 ≤ z i := by
    have := (abs_le.1 h1).1; linarith
  have ht := tanδ_gt
  refine ⟨by linarith, ?_⟩
  have : 1 / 50 * z i ≤ tanδ * z i := by nlinarith
  linarith

theorem ball_sub_negSector {i j : Fin d} (hij : i ≠ j) (l : ℕ) :
    Metric.closedBall ((-1 * (100 * ((l : ℝ) + 1))) • Pi.single i 1 : Fin d → ℝ) 1 ⊆
      negSector i j := by
  intro z hz
  obtain ⟨h1, h2⟩ := coord_of_mem_ball hij hz
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hzi : z i ≤ -99 := by
    have := (abs_le.1 h1).2; linarith
  have ht := tanδ_gt
  refine ⟨by linarith, ?_⟩
  have : 1 / 50 * (-z i) ≤ tanδ * (-z i) := by nlinarith
  linarith

/-- A nonzero planar profile supported in `(-1,1)²`. -/
noncomputable def boxProfile : ℝ × ℝ → ℝ := fun q => max 0 (1 / 2 - dist q 0)

theorem boxProfile_props : Continuous boxProfile ∧ HasCompactSupport boxProfile ∧
    tsupport boxProfile ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∧ boxProfile ≠ 0 := by
  have hsub : tsupport boxProfile ⊆ Metric.closedBall 0 (1 / 2) := by
    refine closure_minimal (fun q hq => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall]
    by_contra h
    exact hq (max_eq_left (by linarith [not_le.1 h]))
  refine ⟨continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans fun q hq => ?_, fun h => ?_⟩
  · rw [Metric.mem_closedBall, Prod.dist_eq] at hq
    have h1 := (le_max_left _ _).trans hq
    have h2 := (le_max_right _ _).trans hq
    rw [Real.dist_eq, Prod.fst_zero] at h1
    rw [Real.dist_eq, Prod.snd_zero] at h2
    rw [sub_zero] at h1 h2
    exact ⟨⟨by linarith [neg_abs_le q.1], by linarith [le_abs_self q.1]⟩,
      ⟨by linarith [neg_abs_le q.2], by linarith [le_abs_self q.2]⟩⟩
  · have := congrFun h 0
    simp [boxProfile] at this

theorem tsupport_tent_sub (p : Fin d → ℝ) (r : ℝ) :
    tsupport (tent p r) ⊆ Metric.closedBall p r :=
  closure_minimal (fun _ hy => le_of_lt (tent_ne_zero_iff.1 hy)) Metric.isClosed_closedBall

theorem hasCompactSupport_tent (p : Fin d → ℝ) (r : ℝ) : HasCompactSupport (tent p r) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_tent_sub p r)

/-- A centre profile times a centre test is nonzero at an axis point `p` (`p i = p j = 0`). -/
theorem centre_ne_zero {i j : Fin d} {p : Fin d → ℝ} (hpi : p i = 0) (hpj : p j = 0) :
    (fun z => boxProfile (z i, z j) * tent p (1 / 2) z) ≠ 0 := by
  intro h
  have := congrFun h p
  simp [boxProfile, tent, hpi, hpj] at this

/-- **Odd order is not vacuous**: a configuration whose outer tests and effective centre test
`ρ (x i, x j) · f x` are nonzero. -/
theorem oddConfig_nonzero {i j : Fin d} (hij : i ≠ j) (m : ℕ) :
    ∃ c : OddConfig d m i j, (∀ l, c.gm.g l ≠ 0) ∧ (∀ l, c.gp.g l ≠ 0) ∧
      (fun z => c.ρ (z i, z j) * c.f z) ≠ 0 := by
  obtain ⟨h1, h2, h3, _⟩ := boxProfile_props
  exact ⟨{ gm := axisGroup hij m (-1) _ (fun l => ball_sub_negSector hij l) (Or.inr rfl)
           gp := axisGroup hij m 1 _ (fun l => ball_sub_posSector hij l) (Or.inl rfl)
           ρ := boxProfile, ρ_cont := h1, ρ_cpt := h2, ρ_sub := h3
           f := tent 0 (1 / 2), f_cont := continuous_tent _ _
           f_cpt := hasCompactSupport_tent _ _ },
    fun l => axisTent_ne_zero _ _, fun l => axisTent_ne_zero _ _,
    centre_ne_zero (p := 0) rfl rfl⟩

/-- **Even order is not vacuous** (given a third axis `k`): a configuration whose outer tests
and both effective centre tests are nonzero, the centres at heights `0` and `10` along `k`. -/
theorem twoConfig_nonzero {i j k : Fin d} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (m : ℕ) :
    ∃ c : TwoConfig d m i j, (∀ l, c.gm.g l ≠ 0) ∧ (∀ l, c.gp.g l ≠ 0) ∧
      (fun z => c.ρ (z i, z j) * c.fm z) ≠ 0 ∧ (fun z => c.ρ (z i, z j) * c.fp z) ≠ 0 := by
  obtain ⟨h1, h2, h3, _⟩ := boxProfile_props
  have hk : ∀ {z : Fin d → ℝ} {c : ℝ},
      z ∈ Metric.closedBall ((c • Pi.single k 1 : Fin d → ℝ)) (1 / 2) → |z k - c| ≤ 1 / 2 :=
    fun {z c} hz => by
      have := (dist_le_pi_dist z (c • Pi.single k 1) k).trans (Metric.mem_closedBall.1 hz)
      simpa [Real.dist_eq] using this
  have hdisj : Disjoint (axisPart i j '' tsupport (tent ((0 : ℝ) • Pi.single k 1) (1 / 2)))
      (axisPart i j '' tsupport (tent ((10 : ℝ) • Pi.single k 1) (1 / 2))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have a := hk (tsupport_tent_sub _ _ hz)
    have b := hk (tsupport_tent_sub _ _ hw)
    have e := congrFun he k
    simp only [axisPart, hki, hkj, or_self, ite_false] at e
    rw [← e] at a
    rw [abs_le] at a b
    linarith [a.1, b.1]
  exact ⟨{ gm := axisGroup hij m (-1) _ (fun l => ball_sub_negSector hij l) (Or.inr rfl)
           gp := axisGroup hij m 1 _ (fun l => ball_sub_posSector hij l) (Or.inl rfl)
           ρ := boxProfile, ρ_cont := h1, ρ_cpt := h2, ρ_sub := h3
           fm := tent ((0 : ℝ) • Pi.single k 1) (1 / 2)
           fp := tent ((10 : ℝ) • Pi.single k 1) (1 / 2)
           fm_cont := continuous_tent _ _, fp_cont := continuous_tent _ _
           fm_cpt := hasCompactSupport_tent _ _, fp_cpt := hasCompactSupport_tent _ _
           f_perp := hdisj, mean := 0, var := 1, var_ne := one_ne_zero },
    fun l => axisTent_ne_zero _ _, fun l => axisTent_ne_zero _ _,
    centre_ne_zero (by simp [hki.symm]) (by simp [hkj.symm]),
    centre_ne_zero (by simp [hki.symm]) (by simp [hkj.symm])⟩

/-! ## The pinned inputs and the headline -/

/-- **The pinned angular inputs** for the plane `(i, j)`: `AngularInputs` for the Ising limit
with Qiu's configurations and angular functions of the separated density `S`. -/
abbrev PinnedInputs [MomentScales d]
    (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ) {i j : Fin d}
    (hij : i ≠ j) : Prop :=
  AngularInputs (isingMoment hd) (coordRot hij) (fun m => OddConfig d m i j)
    (fun m => TwoConfig d m i j) (oddQ hij S) (evenQ hij S)

/-- A moment limit is box independent. -/
theorem boxIndep_of_isMomentLimit {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M) :
    BoxIndep M :=
  fun _ _ _ hAA h1 _ hf hs => hM.box_indep hφ hAA h1 hf hs

/-- **Qiu's Theorem `thm:sep`** for the Ising limit, from the pinned inputs in every coordinate
plane, for a separated density `S` of the limit at every order. -/
theorem thm_sep_pinned [MomentScales d] (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (_hS : ∀ n, IsSepDensity hd n (S n))
    (A : ∀ (i j : Fin d) (hij : i ≠ j), PinnedInputs hd S hij) :
    ∀ k, MomentRotInvSep (isingMoment hd) k :=
  thm_sep_of_rot (tendsto_isingSubseq hd) (isMomentLimit_isingMoment hd)
    fun i j hij => rotInvariantSep_all _ (boxIndep_of_isMomentLimit (tendsto_isingSubseq hd)
      (isMomentLimit_isingMoment hd)) (A i j hij)

/-- **Rotation invariance of the Ising limit** in the form of `LatticeDefect.MomentRotInv`
(#1172), from the pinned inputs. -/
theorem momentRotInv_all_pinned [MomentScales d]
    (hd : 2 < d) (S : (n : ℕ) → (Fin n → Fin d → ℝ) → ℝ)
    (hS : ∀ n, IsSepDensity hd n (S n))
    (A : ∀ (i j : Fin d) (hij : i ≠ j), PinnedInputs hd S hij) :
    ∀ k, MomentRotInv hd k :=
  momentRotInv_all hd (thm_sep_pinned hd S hS A)

end StatMech.Ising.Scaling.AngularInduction
