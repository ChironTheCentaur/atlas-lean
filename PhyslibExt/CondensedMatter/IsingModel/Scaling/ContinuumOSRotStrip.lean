/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCharts
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotDeriv
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSTangent
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedStrip

/-!
# Strip Continuation of the Tangential Derivatives of a Rotated Chart Vector

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `lem:wide` and `sec:odd` step (ii). For a tuple `f` of smooth separated tests that
stays at height `≥ ε` for all angles `|s| < r`, the chart vector `V₀(s) = [(f_q ∘ R_s)_q]`
continues to the strip `|Re z| < aV`. This file continues its tangential derivatives `V₁`, `V₂`
(`ContinuumOSRotDeriv`), bounds them, and proves input (ii) of eq. `(one)` for the vectors of
eq. `(move)`.

* `hol_transferS_hvec`: the time semigroup moves the tests, `S^t [f] = [f(· - t n)]`;
  `hvec_eq_hol`: tests at height `≥ δ ℓ` (`ℓ = L(n)`) give `[f] = S^δ [f(· + δ n)]`.
* `RotTest C B ε r f`: smooth tests, supported in the cube `B`, pairwise disjoint closed supports,
  height `≥ ε` for `|s| < r`; stable under replacing a test by a directional derivative
  (`RotTest.dir`).
* `stripData_of_gram_wide`, `exists_stripData_chartV`: strip data on `|x| < aV` for every `aV < r`
  (`stripData_rotTower` stops at `r/2`, too narrow for tests rotated by more than `π/4`).
* `chartV`: the continuation of `V₀` to `|Re z| < aV`;
  `exists_stripVector_chartV`: it is a `StripVector` at the
  rate `δ` (Qiu's free time).
* `chartV1`, `chartV2`: `V₁(z) = -∑_l (cos z • V₀[D_m f_l](z) + sin z • V₀[D_{m'} f_l](z))` and
  the same one order up, where `R_s m = cos s • m + sin s • m'`. `chartV1_ofReal`: on the real
  axis this is `rotVec1`. They have weight `1` and `2` (`exists_wStripVector_chartV1`, `2`); they
  are not bounded on the strip (`WeightedStrip.not_stripVector_cos_smul`).
* `derivPair_chartV`, `derivPair_chartV1`: the derivative law at every `z`, `|Re z| < aV`.
* `exists_offsetFourierDecay_chart`: input (ii) for `moveR` and `moveL` with one constant for all
  heights.

The rotation-invariance input is `RotInvariantSep` at order `2k`, as in `inner_rotTower`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology Set UniformSpace
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.WideStrip
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.WeightedStrip
open StatMech.Ising.Scaling.OffsetDerivsMove StatMech.Ising.Scaling.ShiftOrbitTests
open StatMech.Ising.Scaling.LawL4 (dirD contDiff_dirD tsupport_dirD_subset)
open scoped ContDiff NNReal

variable {d : ℕ} {R : SiteReflection d} {ρ : RealReflection R}
variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}

/-! ## Strip data up to the full Gram interval -/

/-- **Strip data from a smooth Gram realization, on `|x| < a` for every `a < r`**:
`stripData_of_gram` (which gives `a = r/2`) applied to the translates `t ↦ v (x + t)`, whose Gram
kernel is `g (2x + s + t)` on `(-(r - a), r - a)`. -/
theorem stripData_of_gram_wide {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {v : ℝ → H} (hv : ContDiff ℝ ∞ v) {r a : ℝ} (har : a < r) {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → @inner ℂ _ _ (v x) (v y) = g (x + y)) {Cb : ℝ}
    (hB : ∀ t, |t| < r → ‖v t‖ ≤ Cb) :
    StripData Cb ((r - a) / 4) a (fun x k => iteratedDeriv k v x) := by
  have hb : 0 < r - a := sub_pos.2 har
  have hadd : ∀ {x t : ℝ}, |x| < a → |t| < r - a → |x + t| < r := fun {x t} hx ht =>
    (abs_add_le x t).trans_lt (by linarith)
  have key : ∀ x, |x| < a → StripData Cb ((r - a) / 4) ((r - a) / 2)
      (fun t k => iteratedDeriv k (fun t => v (x + t)) t) := fun x hx =>
    stripData_of_gram (v := fun t => v (x + t)) (hv.comp (contDiff_const.add contDiff_id)) hb
      (g := fun u => g (2 * x + u))
      (fun s t hs ht => by
        rw [hG _ _ (hadd hx hs) (hadd hx ht)]; congr 1; ring)
      (fun t ht => hB _ (hadd hx ht))
  have hder : ∀ x t k, iteratedDeriv k (fun t => v (x + t)) t = iteratedDeriv k v (x + t) :=
    fun x t k => by rw [iteratedDeriv_comp_const_add]
  have h0 : |(0 : ℝ)| < (r - a) / 2 := by rw [abs_zero]; linarith
  refine ⟨by linarith, fun x hx => ?_, fun x x' hx _ hxx => ?_⟩
  · have := (key x hx).good 0 h0
    simpa only [hder, add_zero] using this
  · have := (key x hx).coh 0 (x' - x) h0 (by linarith) (by rwa [sub_zero])
    simpa only [hder, add_zero, sub_zero, add_sub_cancel] using this

/-! ## The time semigroup on chart vectors -/

section Time

variable (F : ShiftFrame ρ)

theorem timeShift_kvec (t : ℝ≥0) (a : CMono ρ) :
    timeShift F M t (KernelSpace.kvec a) =
      KernelSpace.kvec (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) a) :=
  Finsupp.mapDomain_single

variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- **The time semigroup moves the tests**: `S^t [F] = [F(· - t n)]` for `t > 0`. -/
theorem hol_transferS_hvec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) {t : ℝ≥0} (ht : 0 < t) (a : CMono ρ) :
    hol (transferS M (osSemigroup' F M hd hφ hM)) (((t : ℝ≥0) : ℝ) : ℂ) (hvec a) =
      hvec (CMono.shift ((t : ℝ) • F.n) (F.time_ok t) a) := by
  have h := (osSemigroup' F M hd hφ hM).Q_eq_Qc t ht
  rw [RPSemigroup.Qc] at h
  change hol ((osSemigroup' F M hd hφ hM).Q 1) _ _ = _
  rw [← h, hvec, RPSemigroup.Q_coe, osSemigroup'_P, timeShift_kvec]
  rfl

/-- The normal coordinate grows at the constant rate `ℓ` along `n` (`ℓ = 1` for the coordinate
frame, `2` for the diagonal frame). -/
def NormalRate (F : ShiftFrame ρ) (ℓ : ℝ) : Prop :=
  ∀ z (t : ℝ), ρ.L (z + t • F.n) = ρ.L z + t * ℓ

omit [Fact (IsPSDKernel (cKernel M ρ))] in
/-- Tests at height `≥ δ ℓ` can be lowered by `δ n`. -/
theorem GoodT.lower {F : ShiftFrame ρ} {ℓ : ℝ} (hℓ : NormalRate F ℓ) {B : ℕ}
    {w : (Fin d → ℝ) → ℝ} (hw : GoodT ρ B w) {δ : ℝ} (hδ : ∀ z, w z ≠ 0 → δ * ℓ ≤ ρ.L z) :
    GoodT ρ (B + ⌈∑ j, |(δ • F.n) j|⌉₊) (fun z => w (z + δ • F.n)) where
  cont := hw.cont.comp (continuous_id.add continuous_const)
  supp z hz j := by
    have h := hw.supp _ hz j
    have hv' : |(δ • F.n) j| ≤ ∑ j, |(δ • F.n) j| :=
      Finset.single_le_sum (f := fun j => |(δ • F.n) j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have hc := Nat.le_ceil (∑ j, |(δ • F.n) j|)
    simp only [Pi.add_apply] at h
    push_cast
    calc |z j| = |(z j + (δ • F.n) j) - (δ • F.n) j| := by ring_nf
      _ ≤ |z j + (δ • F.n) j| + |(δ • F.n) j| := abs_sub _ _
      _ ≤ _ := by linarith
  pos z hz := by
    have := hδ _ hz
    rw [hℓ] at this
    linarith

/-- **Free time**: tests at height `≥ δ ℓ` give `[f] = S^δ [f(· + δ n)]`. -/
theorem hvec_eq_hol (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : GoodTests ρ f)
    (hf' : GoodTests ρ fun q z => f q (z + δ • F.n)) :
    hvec (K := cKernel M ρ) (CMono.of f hf) =
      hol (transferS M (osSemigroup' F M hd hφ hM)) (δ : ℂ)
        (hvec (CMono.of (fun q z => f q (z + δ • F.n)) hf')) := by
  have h := hol_transferS_hvec F hd hφ hM (t := ⟨δ, hδ.le⟩) hδ
    (CMono.of (fun q z => f q (z + δ • F.n)) hf')
  refine Eq.trans ?_ h.symm
  congr 1
  refine CMono.ext rfl (heq_of_eq (funext fun q => funext fun z => ?_))
  simp only [CMono.of, CMono.shift]
  change f q z = f q (z - δ • F.n + δ • F.n)
  rw [sub_add_cancel]

end Time

/-! ## Separated rotated tuples -/

/-- **Rotated tests**: smooth, supported in the cube `B`, with pairwise disjoint closed supports,
at height `≥ ε` after every rotation by `|s| < r`. -/
structure RotTest (C : ChartRot ρ) (B : ℕ) (ε r : ℝ) {k : ℕ}
    (f : Fin k → (Fin d → ℝ) → ℝ) : Prop where
  smooth : ∀ q, ContDiff ℝ ∞ (f q)
  supp : ∀ q, SupportedIn (B : ℝ) (f q)
  sep : Pairwise fun p q => Disjoint (tsupport (f p)) (tsupport (f q))
  cone : ConeCond C ε r f

namespace RotTest

variable {C : ChartRot ρ} {B : ℕ} {ε r : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}

/-- The cone condition holds on the closed supports. -/
theorem cone_tsupport (h : RotTest C B ε r f) {s : ℝ} (hs : |s| < r) (q : Fin k)
    {z : Fin d → ℝ} (hz : C.rot s z ∈ tsupport (f q)) : ε ≤ ρ.L z := by
  have h1 : z ∈ tsupport (f q ∘ C.rot s) := by rw [C.tsupport_comp]; exact hz
  exact tsupport_subset_of_supp (isClosed_le continuous_const C.Lcont)
    (fun z hz => h.cone q s hs z hz) h1

/-- Admissibility at each angle. -/
theorem adm (h : RotTest C B ε r f) (hε : 0 ≤ ε) {s : ℝ} (hs : |s| < r) : RotAdm C B s f where
  smooth := h.smooth
  supp := h.supp
  pos q _ hz := hε.trans (h.cone_tsupport hs q hz)

/-- **Directional derivatives stay rotated tests.** -/
theorem dir (h : RotTest C B ε r f) (v : Fin d → ℝ) (l : Fin k) :
    RotTest C B ε r (Function.update f l (dirD v (f l))) where
  smooth q := by
    rcases eq_or_ne q l with rfl | hq
    · simpa using contDiff_dirD (h.smooth q) v
    · rw [Function.update_of_ne hq]; exact h.smooth q
  supp q := by
    rcases eq_or_ne q l with rfl | hq
    · simpa using RotAdm.supportedIn_dirD (h.supp q) v
    · rw [Function.update_of_ne hq]; exact h.supp q
  sep := by
    have hsub : ∀ q, tsupport (Function.update f l (dirD v (f l)) q) ⊆ tsupport (f q) := by
      intro q
      rcases eq_or_ne q l with rfl | hq
      · simpa using tsupport_dirD_subset (f q) v
      · rw [Function.update_of_ne hq]
    exact fun p q hpq => (h.sep hpq).mono (hsub p) (hsub q)
  cone q s hs z hz := by
    refine h.cone_tsupport hs q ?_
    rcases eq_or_ne q l with rfl | hq
    · simp only [Function.update_self] at hz
      exact tsupport_dirD_subset _ v (subset_tsupport _ hz)
    · rw [Function.update_of_ne hq] at hz; exact subset_tsupport _ hz

end RotTest

/-! ## The continuations -/

variable [Fact (IsPSDKernel (cKernel M ρ))]
variable {C : ChartRot ρ} {B : ℕ} {ε r aV : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}

variable (M) in
/-- The strip continuation of `V₀(s) = [(f_q ∘ R_s)_q]`. -/
noncomputable def chartV (aV : ℝ) (hε : 0 < ε) (h : RotTest C B ε r f) :
    ℂ → KernelHilbert (cKernel M ρ) :=
  stripExt ((r - aV) / 4) fun x n =>
    iteratedDeriv n (towerVec M (rotTower C hε f h.smooth h.supp) 0) x

variable (M) in
/-- The strip continuation of `V₁`: `-∑_l (cos z • V₀[D_m f_l](z) + sin z • V₀[D_{m'} f_l](z))`. -/
noncomputable def chartV1 (aV : ℝ) (hε : 0 < ε) (m m' : Fin d → ℝ)
    (h : RotTest C B ε r f) (z : ℂ) :
    KernelHilbert (cKernel M ρ) :=
  -∑ l, (Complex.cos z • chartV M aV hε (h.dir m l) z +
    Complex.sin z • chartV M aV hε (h.dir m' l) z)

variable (M) in
/-- The strip continuation of `V₂`. -/
noncomputable def chartV2 (aV : ℝ) (hε : 0 < ε) (m m' : Fin d → ℝ)
    (h : RotTest C B ε r f) (z : ℂ) :
    KernelHilbert (cKernel M ρ) :=
  -∑ l, (Complex.cos z • chartV1 M aV hε m m' (h.dir m l) z +
    Complex.sin z • chartV1 M aV hε m m' (h.dir m' l) z)

variable (M) in
/-- The three continuations `V₀`, `V₁`, `V₂`, indexed by the order. -/
noncomputable def chartVs (aV : ℝ) (hε : 0 < ε) (m m' : Fin d → ℝ) (h : RotTest C B ε r f) :
    ℕ → ℂ → KernelHilbert (cKernel M ρ)
  | 0 => chartV M aV hε h
  | 1 => chartV1 M aV hε m m' h
  | _ => chartV2 M aV hε m m' h

/-- **Real-axis value of `V₀`.** -/
theorem chartV_ofReal (hε : 0 < ε) (h : RotTest C B ε r f) {x : ℝ} (hx : |x| < r) :
    chartV M aV hε h x = rotVec M (h.adm hε.le hx) := by
  rw [chartV, stripExt_ofReal, iteratedDeriv_zero,
    towerVec_rotTower_zero C hε h.smooth h.supp h.cone hx]
  rfl

/-- **The split of a derivative slot along two directions.** -/
theorem rotVec_dir_split' {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {s : ℝ} (h : RotAdm C B s f) (l : Fin k) {α β : ℝ} {w u v : Fin d → ℝ}
    (hw : w = α • u + β • v) :
    rotVec M (h.dir w l) = (α : ℂ) • rotVec M (h.dir u l) + (β : ℂ) • rotVec M (h.dir v l) := by
  have hu := (h.dir u l).goodT l
  have hv := (h.dir v l).goodT l
  simp only [Function.update_self] at hu hv
  have hsum := hvec_update_add hφ hM F h.goodT l (hu.smul α) (hv.smul β) (M := M)
  rw [hvec_update_smul hφ hM F h.goodT l hu, hvec_update_smul hφ hM F h.goodT l hv] at hsum
  have e1 : (fun q => Function.update f l (dirD w (f l)) q ∘ C.rot s) =
      Function.update (fun q => f q ∘ C.rot s) l
        (α • (dirD u (f l) ∘ C.rot s) + β • (dirD v (f l) ∘ C.rot s)) := by
    rw [update_comp_rot]
    congr 1
    funext z
    simp only [Function.comp_apply, hw, dirD_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold rotVec
  rw [hvec_of_congr e1 _ (GoodT.tests (GoodT.update h.goodT l
      ((hu.smul α).add (hv.smul β)))), hsum,
    hvec_of_congr (update_comp_rot f l (dirD u (f l))) _ (GoodT.tests (GoodT.update h.goodT l hu)),
    hvec_of_congr (update_comp_rot f l (dirD v (f l))) _ (GoodT.tests (GoodT.update h.goodT l hv))]

/-- **Real-axis value of `V₁`.** -/
theorem chartV1_ofReal {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) (hε : 0 < ε) {m m' : Fin d → ℝ}
    (hm : ∀ s, C.rot s m = Real.cos s • m + Real.sin s • m') (h : RotTest C B ε r f) {x : ℝ}
    (hx : |x| < r) : chartV1 M aV hε m m' h x = rotVec1 M m (h.adm hε.le hx) := by
  rw [chartV1, rotVec1]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [chartV_ofReal hε _ hx, chartV_ofReal hε _ hx,
    rotVec_dir_split' hφ hM F (h.adm hε.le hx) l (hm x), Complex.ofReal_cos, Complex.ofReal_sin]

section Strip

variable (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
  (hM : IsMomentLimit d φ M) (hrot : RotInvariantSep M C.rot (k + k))

include hd hφ hM F hrot in
/-- **Strip data of the rotated tuple up to the full cone angle**: `StripData` on `|x| < aV` for
every `aV < r` (`stripData_rotTower` has `aV = r/2`). -/
theorem exists_stripData_chartV (hε : 0 < ε) (h : RotTest C B ε r f) (haV : aV < r) :
    ∃ Cs, StripData Cs ((r - aV) / 4) aV
      (fun x n => iteratedDeriv n (towerVec M (rotTower C hε f h.smooth h.supp) 0) x) := by
  obtain ⟨Cs, hCs⟩ := exists_norm_towerVec_le hd hφ hM F (rotTower C hε f h.smooth h.supp) 0 r
  exact ⟨Cs, stripData_of_gram_wide (contDiff_towerVec hd hφ hM F _ 0) haV
    (fun x y hx hy => inner_rotTower hφ hM F C hε h.smooth h.supp h.sep h.cone hrot hx hy) hCs⟩

include hd hφ hM F hrot in
/-- **`V₀` is a strip vector** (Qiu `lem:wide` with the free time `δ`): for `a ≤ aV` and
`δ ℓ ≤ ε`. -/
theorem exists_stripVector_chartV (hε : 0 < ε) (h : RotTest C B ε r f) {ℓ : ℝ}
    (hℓ : NormalRate F ℓ) {δ : ℝ} (hδ : 0 < δ) (hδε : δ * ℓ ≤ ε) {a : ℝ} (ha : 0 < a)
    (har : a < aV) (haV : aV < r) :
    ∃ Cs, 0 ≤ Cs ∧
      StripVector (transferS M (osSemigroup' F M hd hφ hM)) a Cs δ (chartV M aV hε h) := by
  obtain ⟨Cs, hD⟩ := exists_stripData_chartV F hd hφ hM hrot hε h haV
  obtain ⟨hS, hS1, -⟩ := transferS_spec F M hd hφ hM
  have hlow : ∀ x : ℝ, |x| < r → ∀ q, GoodT ρ (2 * B + ⌈∑ j, |(δ • F.n) j|⌉₊)
      (fun z => (f q ∘ C.rot x) (z + δ • F.n)) := fun x hx q =>
    ((h.adm hε.le hx).goodT q).lower hℓ fun z hz => hδε.trans (h.cone q x hx z hz)
  -- the lowered vectors are bounded uniformly in the angle
  obtain ⟨Cl, hCl⟩ : ∃ Cl, ∀ (x : ℝ) (hx : |x| < r),
      ‖hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (hlow x hx)))‖ ≤ Cl := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h0 : |(0 : ℝ)| < r := by rw [abs_zero]; linarith
      exact ⟨_, fun x hx => (congrArg _ (hvec_of_congr (Subsingleton.elim _ _) _
        (GoodT.tests (hlow 0 h0)))).le⟩
    · have hcs : ∀ q, HasCompactSupport (f q) := fun q =>
        HasCompactSupport.intro (isCompact_cube (d := d) B) fun z hz => by
          by_contra hne
          exact hz fun l _ => abs_le.1 (h.supp q z hne l)
      choose Mb hMb using fun q => (hcs q).exists_bound_of_continuous (h.smooth q).continuous
      set Mt : ℝ := 1 + ∑ q, |Mb q| with hMt
      have hMt0 : 0 < Mt := by
        have : 0 ≤ ∑ q, |Mb q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hle : ∀ q z, |f q z| ≤ Mt := fun q z => by
        have h1 := hMb q z
        rw [Real.norm_eq_abs] at h1
        have h2 : |Mb q| ≤ ∑ q, |Mb q| :=
          Finset.single_le_sum (f := fun q => |Mb q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
        linarith [le_abs_self (Mb q)]
      exact ⟨_, fun x hx => norm_hvec_le hd hφ hM F (hlow x hx) ⟨0, hk⟩ hMt0 hMt0.le
        (fun q z => hle q _) (fun z => hle _ _)⟩
  set C' := max Cs (max Cl 0) with hC'
  have hD' : StripData C' ((r - aV) / 4) aV
      (fun x n => iteratedDeriv n (towerVec M (rotTower C hε f h.smooth h.supp) 0) x) :=
    ⟨hD.pos, fun x hx =>
      ⟨TaylorBound.mono (hD.good x hx).1 (le_max_left _ _) hD.pos, (hD.good x hx).2⟩,
      hD.coh⟩
  refine ⟨C', (le_max_right _ _).trans (le_max_right _ _),
    StripData.stripVector hD' har fun x hx L hL => ?_⟩
  have hxr : |x| < r := lt_of_le_of_lt (abs_le.2 hx) (by linarith)
  have e : iteratedDeriv 0 (towerVec M (rotTower C hε f h.smooth h.supp) 0) x =
      hvec (K := cKernel M ρ) (CMono.of _ (GoodT.tests (h.adm hε.le hxr).goodT)) := by
    rw [iteratedDeriv_zero, towerVec_rotTower_zero C hε h.smooth h.supp h.cone hxr]
  rw [e, hvec_eq_hol F hd hφ hM hδ _ (GoodT.tests (hlow x hxr))]
  refine (norm_cut_hol_apply_le hS hS1 hδ L _).trans ?_
  gcongr
  exact (hCl x hxr).trans ((le_max_left _ _).trans (le_max_right _ _))

include hd hφ hM F hrot in
/-- **`V₁` has weight one.** -/
theorem exists_wStripVector_chartV1 (hε : 0 < ε) (m m' : Fin d → ℝ) (h : RotTest C B ε r f)
    {ℓ : ℝ} (hℓ : NormalRate F ℓ) {δ : ℝ} (hδ : 0 < δ) (hδε : δ * ℓ ≤ ε) {a : ℝ} (ha : 0 < a)
    (har : a < aV) (haV : aV < r) :
    ∃ Cs, WStripVector (transferS M (osSemigroup' F M hd hφ hM)) a δ 1 Cs
      (chartV1 M aV hε m m' h) := by
  choose C1 _ h1 using fun l =>
    exists_stripVector_chartV F hd hφ hM hrot hε (h.dir m l) hℓ hδ hδε ha har haV
  choose C2 _ h2 using fun l =>
    exists_stripVector_chartV F hd hφ hM hrot hε (h.dir m' l) hℓ hδ hδε ha har haV
  exact ⟨_, (WStripVector.sum Finset.univ fun l _ =>
    (((h1 l).weighted ha hδ.le).cos_smul).add (((h2 l).weighted ha hδ.le).sin_smul)).neg⟩

include hd hφ hM F hrot in
/-- **`V₂` has weight two.** -/
theorem exists_wStripVector_chartV2 (hε : 0 < ε) (m m' : Fin d → ℝ) (h : RotTest C B ε r f)
    {ℓ : ℝ} (hℓ : NormalRate F ℓ) {δ : ℝ} (hδ : 0 < δ) (hδε : δ * ℓ ≤ ε) {a : ℝ} (ha : 0 < a)
    (har : a < aV) (haV : aV < r) :
    ∃ Cs, WStripVector (transferS M (osSemigroup' F M hd hφ hM)) a δ 2 Cs
      (chartV2 M aV hε m m' h) := by
  choose C1 h1 using fun l =>
    exists_wStripVector_chartV1 F hd hφ hM hrot hε m m' (h.dir m l) hℓ hδ hδε ha har haV
  choose C2 h2 using fun l =>
    exists_wStripVector_chartV1 F hd hφ hM hrot hε m m' (h.dir m' l) hℓ hδ hδε ha har haV
  exact ⟨_, (WStripVector.sum Finset.univ fun l _ =>
    ((h1 l).cos_smul).add ((h2 l).sin_smul)).neg⟩

include hd hφ hM F hrot in
/-- `V₀` is holomorphic on `|Re z| < a` for `a ≤ aV`. -/
theorem differentiableOn_chartV (hε : 0 < ε) (h : RotTest C B ε r f) {a : ℝ}
    (har : a ≤ aV) (haV : aV < r) :
    DifferentiableOn ℂ (chartV M aV hε h) (Ioo (-a) a ×ℂ univ) := by
  obtain ⟨Cs, hD⟩ := exists_stripData_chartV F hd hφ hM hrot hε h haV
  refine hD.differentiableOn_stripExt.mono fun z hz => ?_
  have h1 : z.re ∈ Ioo (-a) a := (Complex.mem_reProdIm.1 hz).1
  change |z.re| < aV
  exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩

include hrot in
/-- **The derivative law for `V₀`, `V₁` at every point of the strip.** -/
theorem derivPair_chartV (hε : 0 < ε) {i j : Fin d}
    (hC : ∀ s z, C.rot s z = planeRot i j (-s) z) {m' : Fin d → ℝ}
    (hm : ∀ s, C.rot s F.m = Real.cos s • F.m + Real.sin s • m') (h : RotTest C B ε r f)
    (haV : aV < r) {z : ℂ} (hz : |z.re| < aV) :
    DerivPair (tanU F M hd hφ hM) (chartV M aV hε h z) (chartV1 M aV hε F.m m' h z) := by
  have hdiff : ∀ {f' : Fin k → (Fin d → ℝ) → ℝ} (h' : RotTest C B ε r f'),
      DifferentiableOn ℂ (chartV M aV hε h') (Ioo (-aV) aV ×ℂ univ) := fun h' =>
    differentiableOn_chartV F hd hφ hM hrot hε h' le_rfl haV
  refine derivPair_of_real (continuous_tanU_apply (F := F) (M := M) hd hφ hM)
    (norm_tanU_apply_le F M hd hφ hM) (hdiff h) ?_ (fun x hx => ?_) hz
  · refine DifferentiableOn.neg (DifferentiableOn.fun_sum fun l _ => ?_)
    exact (Complex.differentiable_cos.differentiableOn.smul (hdiff _)).add
      (Complex.differentiable_sin.differentiableOn.smul (hdiff _))
  · have hx' : |x| < r := by linarith
    rw [chartV_ofReal hε h hx', chartV1_ofReal hφ hM F hε hm h hx']
    exact derivPair_rotVec F hd hφ hM hC (h.adm hε.le hx')

include hrot in
/-- **The derivative law for `V₁`, `V₂` at every point of the strip.** -/
theorem derivPair_chartV1 (hε : 0 < ε) {i j : Fin d}
    (hC : ∀ s z, C.rot s z = planeRot i j (-s) z) {m' : Fin d → ℝ}
    (hm : ∀ s, C.rot s F.m = Real.cos s • F.m + Real.sin s • m') (h : RotTest C B ε r f)
    (haV : aV < r) {z : ℂ} (hz : |z.re| < aV) :
    DerivPair (tanU F M hd hφ hM) (chartV1 M aV hε F.m m' h z) (chartV2 M aV hε F.m m' h z) := by
  have hs := DerivPair.sum (U := tanU F M hd hφ hM) Finset.univ
    (v := fun l => Complex.cos z • chartV M aV hε (h.dir F.m l) z +
      Complex.sin z • chartV M aV hε (h.dir m' l) z)
    (w := fun l => Complex.cos z • chartV1 M aV hε F.m m' (h.dir F.m l) z +
      Complex.sin z • chartV1 M aV hε F.m m' (h.dir m' l) z)
    (fun l _ => ((derivPair_chartV F hd hφ hM hrot hε hC hm (h.dir F.m l) haV hz).smul _).add
      ((derivPair_chartV F hd hφ hM hrot hε hC hm (h.dir m' l) haV hz).smul _))
  have := hs.smul (-1)
  rw [neg_one_smul, neg_one_smul] at this
  exact this

include hrot in
/-- **Input (ii) of eq. `(one)` for rotated chart tests**: with `S = e^{-H}`, `U` the tangential
shift and `V₀` the continuation of the rotated tuple, there is one constant `Cw` such that for
every step `h` and height `Y` with `8h ≤ rectRate a a₁ δ Y` and `h e^Y ≤ 1` the offset
coefficients of both moved vectors decay with the constant `weightedConst K Cw δ`. The hypotheses
on the tests are the rotated test conditions `RotTest` and rotation invariance at order `2k`. -/
theorem exists_offsetFourierDecay_chart (hε : 0 < ε) {i j : Fin d}
    (hC : ∀ s z, C.rot s z = planeRot i j (-s) z) {m' : Fin d → ℝ}
    (hm : ∀ s, C.rot s F.m = Real.cos s • F.m + Real.sin s • m') (h : RotTest C B ε r f)
    {ℓ : ℝ} (hℓ : NormalRate F ℓ) {δ : ℝ} (hδ : 0 < δ) (hδε : δ * ℓ ≤ ε) {a : ℝ} (ha : 0 < a)
    (har : a < aV) (haV : aV < r) :
    ∃ Cw, 0 ≤ Cw ∧ ∀ (h' Y a₁ a' Y' K : ℝ) (c₁ c₂ : ℕ → ℝ → ℝ), 0 ≤ a₁ → a₁ ≤ a → 0 ≤ Y →
      0 < h' → 8 * h' ≤ rectRate a a₁ δ Y → h' * Real.exp Y ≤ 1 → Cutoff1 c₁ → Cutoff1 c₂ →
      0 ≤ K → (∀ i ≤ 2, ∀ x, |c₁ i x| ≤ K) → (∀ i ≤ 2, ∀ x, |c₂ i x| ≤ K) → a' < a₁ → Y' < Y →
      OffsetFourierDecay (fun A => c₁ 0 A.1 * c₂ 0 A.2)
          (moveR (transferS M (osSemigroup' F M hd hφ hM)) (tanU F M hd hφ hM)
            (chartV M aV hε h) h')
          a' Y' (weightedConst K Cw δ) ∧
        OffsetFourierDecay (fun A => c₁ 0 A.1 * c₂ 0 A.2)
          (moveL (transferS M (osSemigroup' F M hd hφ hM)) (tanU F M hd hφ hM)
            (chartV M aV hε h) h')
          a' Y' (weightedConst K Cw δ) := by
  obtain ⟨hS, hS1, hSU⟩ := transferS_spec F M hd hφ hM
  have hU := shiftCommutes_of_commute hS fun y => (hSU y).1
  have hT := tangentialShift_of_commute hS (fun y => (hSU y).1) fun y => (hSU y).2
  obtain ⟨C0, hC0, h0⟩ := exists_stripVector_chartV F hd hφ hM hrot hε h hℓ hδ hδε ha har haV
  obtain ⟨C1, h1⟩ := exists_wStripVector_chartV1 F hd hφ hM hrot hε F.m m' h hℓ hδ hδε ha har haV
  obtain ⟨C2, h2⟩ := exists_wStripVector_chartV2 F hd hφ hM hrot hε F.m m' h hℓ hδ hδε ha har haV
  set Cw := max C0 (max C1 C2)
  have hV : ∀ n ≤ 2, WStripVector (transferS M (osSemigroup' F M hd hφ hM)) a δ n Cw
      (chartVs M aV hε F.m m' h n) := by
    intro n hn
    interval_cases n
    · exact (h0.weighted ha hδ.le).mono (le_max_left _ _)
    · exact h1.mono ((le_max_left _ _).trans (le_max_right _ _))
    · exact h2.mono ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Cw, hC0.trans (le_max_left _ _), ?_⟩
  intro h' Y a₁ a' Y' K c₁ c₂ ha₁ ha₁a hY hh h8 hhY hc₁ hc₂ hK0 hK₁ hK₂ ha' hY'
  have hdV : ∀ n < 2, ∀ z : ℂ, |z.re| < a₁ → DerivPair (tanU F M hd hφ hM)
      (chartVs M aV hε F.m m' h n z) (chartVs M aV hε F.m m' h (n + 1) z) := by
    intro n hn z hz
    interval_cases n
    · exact derivPair_chartV F hd hφ hM hrot hε hC hm h haV (by linarith)
    · exact derivPair_chartV1 F hd hφ hM hrot hε hC hm h haV (by linarith)
  have hUc := continuous_tanU_apply (F := F) (M := M) hd hφ hM
  exact ⟨offsetFourierDecay_moveR_of_weighted (V := chartVs M aV hε F.m m' h) hS hS1 hT hU hUc h0 hV
      (hC0.trans (le_max_left _ _)) hdV ha hδ.le ha₁ ha₁a hY hh h8 hhY hc₁ hc₂ hK0 hK₁ hK₂ ha' hY',
    offsetFourierDecay_moveL_of_weighted (V := chartVs M aV hε F.m m' h) hS hS1 hT hU hUc h0 hV
      (hC0.trans (le_max_left _ _)) hdV ha hδ.le ha₁ ha₁a hY hh h8 hhY hc₁ hc₂ hK0 hK₁ hK₂ ha' hY'⟩

end Strip

/-! ## The two frames -/

/-- `R_s e_j = cos s • e_j + sin s • e_i`: the tangent of the coordinate frame. -/
theorem coordRot_tangent {i j : Fin d} (hij : i ≠ j) (s : ℝ) :
    (coordRot hij).rot s (coordFrame hij).m =
      Real.cos s • (coordFrame hij).m + Real.sin s • Pi.single i 1 := by
  change planeRot i j (-s) (Pi.single j 1) = _
  rw [planeRot_single_j hij s, add_comm]; rfl

/-- `R_s (e_i + e_j) = cos s • (e_i + e_j) + sin s • (e_i - e_j)`: the diagonal frame. -/
theorem diagRot_tangent {i j : Fin d} (hij : i ≠ j) (s : ℝ) :
    (diagRot hij).rot s (diagFrame hij).m =
      Real.cos s • (diagFrame hij).m + Real.sin s • (Pi.single i 1 - Pi.single j 1) := by
  change planeRot i j (-s) (Pi.single i 1 + Pi.single j 1) =
    Real.cos s • (Pi.single i 1 + Pi.single j 1) + _
  funext l
  by_cases hli : l = i
  · subst hli; simp [planeRot, hij, hij.symm]
  by_cases hlj : l = j
  · subst hlj; simp [planeRot, hli, hij]; ring
  · simp [planeRot, hli, hlj]

theorem normalRate_coordFrame {i j : Fin d} (hij : i ≠ j) : NormalRate (coordFrame hij) 1 := by
  intro z t
  change (z + t • Pi.single i 1 : Fin d → ℝ) i = z i + t * 1
  simp

theorem normalRate_diagFrame {i j : Fin d} (hij : i ≠ j) : NormalRate (diagFrame hij) 2 := by
  intro z t
  change (z + t • (Pi.single i 1 - Pi.single j 1) : Fin d → ℝ) i -
    (z + t • (Pi.single i 1 - Pi.single j 1) : Fin d → ℝ) j = z i - z j + t * 2
  simp [hij, hij.symm]
  ring

end StatMech.Ising.Scaling.Transfer
