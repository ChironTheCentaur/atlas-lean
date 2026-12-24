/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSFamily

/-!
# Rotated Chart Vectors and their Gram Kernel (rung M4c, parts b2-inst and b3)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models*, arXiv:2612.26587,
`angle.tex`, `lem:wide`: for a group `F` of `m` smooth tests in the positive half space, the chart
vectors `V_F(x) = [R_x F]` have the Gram kernel `⟪V_F(x), V_F(x')⟫ = g(x + x')`.

**Where the rotation input comes from.** Qiu proves `thm:sep` (`reflection.tex`) by strong
induction on the total moment order `k` (`angle.tex`, opening of `sec:ang`), with two outer groups
of the *same* size `m` and one or two central labels (`k = 2m + 1` or `2m + 2`). The Gram kernel
uses the induction hypothesis at order `2m < k` only (`lem:wide`, proof, first lines). Here that
hypothesis is the explicit input `RotInvariantSep M rot (m + m)`: invariance of the order-`2m`
limit moments under a common rotation, for test tuples with pairwise disjoint closed supports.

* `ChartRot ρ`: a smooth one-parameter rotation group `rot s` compatible with the mirror
  (`rot s ∘ τ = τ ∘ rot (-s)`, `L ∘ τ = -L`); instances `coordRot` (mirror `x_i = 0`) and
  `diagRot` (mirror `x_i = x_j`), both rotating the `(i, j)` plane (`planeRot`).
* `angDer`: iterated angular derivatives (`∂_s` of `(s, z) ↦ f (rot s z)`), all smooth and
  supported in the doubled cube.
* `rotTower`: the **rotated test tower** of a smooth tuple, cut off by `cutoff ε (L z)` so that
  every order and every angle stays in the positive half space; `rotTower_zero_eq`: for
  `|s| < r` under the cone condition the cutoff is invisible, and `towerVec_rotTower_zero`: the
  tower vector is exactly `[(f_j ∘ rot s)_j]`.
* `inner_rotTower`: **the Gram form** `⟪V(x), V(y)⟫ = g(x + y)` from `RotInvariantSep`.
* `stripData_rotTower`: hence `StripData` for the rotated chart vectors (via
  `stripData_towerVec`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped ContDiff

variable {d : ℕ} {R : SiteReflection d}

/-! ## Rotations compatible with a mirror -/

/-- A smooth one-parameter rotation group compatible with the mirror of `ρ`. The rotated test at
angle `s` is `f ∘ rot s`. -/
structure ChartRot (ρ : RealReflection R) where
  /-- The rotation acting on test arguments. -/
  rot : ℝ → (Fin d → ℝ) → (Fin d → ℝ)
  smooth : ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => rot p.1 p.2)
  add : ∀ s t z, rot s (rot t z) = rot (s + t) z
  zero : ∀ z, rot 0 z = z
  bound : ∀ s z (B : ℝ), (∀ l, |rot s z l| ≤ B) → ∀ l, |z l| ≤ 2 * B
  conj : ∀ s z, rot s (ρ.τ z) = ρ.τ (rot (-s) z)
  Lcont : Continuous ρ.L
  Lτ : ∀ z, ρ.L (ρ.τ z) = -ρ.L z

namespace ChartRot

variable {ρ : RealReflection R}

theorem continuous_rot (C : ChartRot ρ) (s : ℝ) : Continuous (C.rot s) :=
  C.smooth.continuous.comp (continuous_const.prodMk continuous_id)

/-- `rot s` as a homeomorphism. -/
noncomputable def homeo (C : ChartRot ρ) (s : ℝ) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := C.rot s
  invFun := C.rot (-s)
  left_inv z := by simp only [C.add, neg_add_cancel, C.zero]
  right_inv z := by simp only [C.add, add_neg_cancel, C.zero]
  continuous_toFun := C.continuous_rot s
  continuous_invFun := C.continuous_rot (-s)

theorem tsupport_comp (C : ChartRot ρ) (s : ℝ) (f : (Fin d → ℝ) → ℝ) :
    tsupport (f ∘ C.rot s) = C.rot s ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (C.homeo s)

end ChartRot

/-- The reflection of a frame as a homeomorphism. -/
noncomputable def ShiftFrame.homeoτ {ρ : RealReflection R} (F : ShiftFrame ρ) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := ρ.τ
  invFun := ρ.τ
  left_inv := F.τinv
  right_inv := F.τinv
  continuous_toFun := ρ.cont
  continuous_invFun := ρ.cont

/-- Rotation of the `(i, j)` coordinate plane by the angle `s`. -/
noncomputable def planeRot (i j : Fin d) (s : ℝ) (z : Fin d → ℝ) : Fin d → ℝ := fun l =>
  if l = i then Real.cos s * z i - Real.sin s * z j
  else if l = j then Real.sin s * z i + Real.cos s * z j else z l

section planeRot

variable {i j : Fin d}

theorem planeRot_i (s : ℝ) (z : Fin d → ℝ) :
    planeRot i j s z i = Real.cos s * z i - Real.sin s * z j := by simp [planeRot]

theorem planeRot_j (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    planeRot i j s z j = Real.sin s * z i + Real.cos s * z j := by
  simp [planeRot, hij.symm]

theorem planeRot_other {l : Fin d} (hli : l ≠ i) (hlj : l ≠ j) (s : ℝ) (z : Fin d → ℝ) :
    planeRot i j s z l = z l := by simp [planeRot, hli, hlj]

theorem planeRot_add (hij : i ≠ j) (s t : ℝ) (z : Fin d → ℝ) :
    planeRot i j s (planeRot i j t z) = planeRot i j (s + t) z := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp only [planeRot_i, planeRot_j hij, Real.cos_add, Real.sin_add]; ring
  by_cases hlj : l = j
  · subst hlj
    simp only [planeRot_i, planeRot_j hij, Real.cos_add, Real.sin_add]; ring
  simp only [planeRot_other hli hlj]

theorem planeRot_zero (z : Fin d → ℝ) : planeRot i j 0 z = z := by
  funext l; by_cases hli : l = i
  · subst hli; simp [planeRot]
  by_cases hlj : l = j
  · subst hlj; simp [planeRot, hli]
  simp [planeRot, hli, hlj]

theorem contDiff_planeRot :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => planeRot i j p.1 p.2) := by
  refine contDiff_pi.2 fun l => ?_
  have hc : ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  have hz : ∀ k : Fin d, ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => p.2 k) := fun k => by
    fun_prop
  simp only [planeRot]
  split_ifs
  · exact (hc.mul (hz i)).sub (hs.mul (hz j))
  · exact (hs.mul (hz i)).add (hc.mul (hz j))
  · exact hz l

theorem abs_planeRot_le (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) (B : ℝ) (hz : ∀ l, |z l| ≤ B)
    (l : Fin d) : |planeRot i j s z l| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hz l)
  have hcs : ∀ a b : ℝ, |Real.cos s * a - Real.sin s * b| ≤ |a| + |b| := fun a b => by
    calc |Real.cos s * a - Real.sin s * b| ≤ |Real.cos s * a| + |Real.sin s * b| := abs_sub _ _
      _ ≤ |a| + |b| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one s))
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one s))
  by_cases hli : l = i
  · rw [hli, planeRot_i]; linarith [hcs (z i) (z j), hz i, hz j]
  by_cases hlj : l = j
  · rw [hlj, planeRot_j hij]
    have := hcs (z j) (-(z i))
    rw [abs_neg] at this
    have e : Real.cos s * z j - Real.sin s * -z i = Real.sin s * z i + Real.cos s * z j := by ring
    rw [e] at this; linarith [hz i, hz j]
  rw [planeRot_other hli hlj]; linarith [hz l]

theorem planeRot_bound (hij : i ≠ j) (s : ℝ) (z : Fin d → ℝ) (B : ℝ)
    (hz : ∀ l, |planeRot i j s z l| ≤ B) (l : Fin d) : |z l| ≤ 2 * B := by
  have e : z = planeRot i j (-s) (planeRot i j s z) := by
    rw [planeRot_add hij, neg_add_cancel, planeRot_zero]
  rw [e]; exact abs_planeRot_le hij _ _ B hz l

end planeRot

/-- The chart rotation for the coordinate mirror `x_i = 0`: rotation of the `(i, j)` plane,
with the convention `rot s = planeRot (-s)`, so `f ∘ rot s` is Qiu's `R_s f`. -/
noncomputable def coordRot {i j : Fin d} (hij : i ≠ j) : ChartRot (coordReal i) where
  rot s := planeRot i j (-s)
  smooth := by
    have := (contDiff_planeRot (i := i) (j := j)).comp
      ((contDiff_fst.neg).prodMk contDiff_snd)
    exact this
  add s t z := by rw [planeRot_add hij, neg_add]
  zero z := by rw [neg_zero, planeRot_zero]
  bound s z B hz := planeRot_bound hij _ z B hz
  conj s z := by
    funext l
    by_cases hli : l = i
    · simp only [planeRot, coordReal, ↓reduceIte, hli, hij.symm, Real.cos_neg, Real.sin_neg,
        neg_neg]; ring
    by_cases hlj : l = j
    · simp only [planeRot, coordReal, ↓reduceIte, hlj, hij.symm, Real.cos_neg, Real.sin_neg,
        neg_neg]; ring
    · simp only [planeRot, coordReal, ↓reduceIte, hli, hlj]
  Lcont := continuous_apply i
  Lτ z := by simp [coordReal]

/-- The chart rotation for the diagonal mirror `x_i = x_j`: rotation of the `(i, j)` plane. -/
noncomputable def diagRot {i j : Fin d} (hij : i ≠ j) : ChartRot (diagReal hij) where
  rot s := planeRot i j (-s)
  smooth := by
    have := (contDiff_planeRot (i := i) (j := j)).comp
      ((contDiff_fst.neg).prodMk contDiff_snd)
    exact this
  add s t z := by rw [planeRot_add hij, neg_add]
  zero z := by rw [neg_zero, planeRot_zero]
  bound s z B hz := planeRot_bound hij _ z B hz
  conj s z := by
    funext l
    by_cases hli : l = i
    · simp only [planeRot, diagReal, ↓reduceIte, Function.comp_apply, hli, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hij.symm, Real.cos_neg, Real.sin_neg, neg_neg]; ring
    by_cases hlj : l = j
    · simp only [planeRot, diagReal, ↓reduceIte, Function.comp_apply, hlj, Equiv.swap_apply_right,
        Equiv.swap_apply_left, hij.symm, Real.cos_neg, Real.sin_neg, neg_neg]; ring
    · simp only [planeRot, diagReal, ↓reduceIte, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]
  Lcont := (continuous_apply i).sub (continuous_apply j)
  Lτ z := by simp [diagReal, Function.comp_def]

/-! ## Angular derivatives -/

/-- Iterated derivatives in the first variable: `angDer H 0 = H`,
`angDer H (n+1) p = ∂H_n/∂s (p)`. -/
noncomputable def angDer (H : ℝ × (Fin d → ℝ) → ℝ) : ℕ → ℝ × (Fin d → ℝ) → ℝ
  | 0 => H
  | n + 1 => fun p => fderiv ℝ (angDer H n) p (1, 0)

theorem contDiff_angDer {H : ℝ × (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (n : ℕ) :
    ContDiff ℝ ∞ (angDer H n) := by
  induction n with
  | zero => exact hH
  | succ n ih =>
    exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem hasDerivAt_angDer {H : ℝ × (Fin d → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (n : ℕ)
    (z : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s => angDer H n (s, z)) (angDer H (n + 1) (s, z)) s := by
  have hd : HasFDerivAt (angDer H n) (fderiv ℝ (angDer H n) (s, z)) (s, z) :=
    ((contDiff_angDer hH n).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × (Fin d → ℝ))) ((1, 0) : ℝ × _) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  exact hd.comp_hasDerivAt s hp

/-- Angular derivatives vanish wherever `H` vanishes near every angle. -/
theorem angDer_eq_zero {H : ℝ × (Fin d → ℝ) → ℝ} {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U)
    (h0 : ∀ p ∈ U, H p = 0) (n : ℕ) : ∀ p ∈ U, angDer H n p = 0 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro p hp
    have hev : angDer H n =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) ih
    change fderiv ℝ (angDer H n) p (1, 0) = 0
    rw [hev.fderiv_eq, fderiv_const_apply]; rfl

/-! ## The rotated test tower -/

/-- A continuous cutoff in the height: `0` for `t ≤ 0`, `1` for `t ≥ ε`. -/
noncomputable def cutoff (ε t : ℝ) : ℝ := min 1 (max 0 (t / ε))

theorem continuous_cutoff (ε : ℝ) : Continuous (cutoff ε) :=
  continuous_const.min (continuous_const.max (continuous_id.div_const ε))

theorem cutoff_of_nonpos {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) : cutoff ε t = 0 := by
  have : t / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hε.le
  simp [cutoff, max_eq_left this]

theorem cutoff_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) : cutoff ε t = 1 := by
  have : 1 ≤ t / ε := (one_le_div hε).2 ht
  simp only [cutoff]
  rw [max_eq_right (zero_le_one.trans this), min_eq_left this]

variable {ρ : RealReflection R}

/-- The angular family of a test: `(s, z) ↦ f (rot s z)`. -/
def rotH (C : ChartRot ρ) (f : (Fin d → ℝ) → ℝ) : ℝ × (Fin d → ℝ) → ℝ :=
  fun p => f (C.rot p.1 p.2)

theorem contDiff_rotH (C : ChartRot ρ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rotH C f) :=
  hf.comp C.smooth

/-- Angular derivatives of a test supported in the cube of radius `B` are supported in the cube
of radius `2B`, at every angle. -/
theorem angDer_rotH_supp (C : ChartRot ρ) {f : (Fin d → ℝ) → ℝ} {B : ℝ}
    (hB : SupportedIn B f) (n : ℕ) (s : ℝ) :
    SupportedIn (2 * B) (fun z => angDer (rotH C f) n (s, z)) := by
  intro z hz
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl⟩ := hcon
  set U : Set (ℝ × (Fin d → ℝ)) := ⋃ l : Fin d, {p | 2 * B < |p.2 l|}
  have hU : IsOpen U := isOpen_iUnion fun l =>
    isOpen_lt continuous_const ((continuous_apply l).comp continuous_snd).abs
  have h0 : ∀ p ∈ U, rotH C f p = 0 := by
    intro p hp
    by_contra hne
    obtain ⟨l', hl'⟩ := mem_iUnion.1 hp
    exact absurd (C.bound p.1 p.2 B (hB _ hne) l') (not_le.2 hl')
  exact hz (angDer_eq_zero hU h0 n (s, z) (mem_iUnion.2 ⟨l, hl⟩))

/-- **The rotated test tower** of a tuple of smooth tests supported in the cube of radius `B`:
`f j n s z = cutoff ε (L z) · ∂_s^n (f_j ∘ rot s) z`. -/
noncomputable def rotTower (C : ChartRot ρ) {ε : ℝ} (hε : 0 < ε) {k B : ℕ}
    (f : Fin k → (Fin d → ℝ) → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hB : ∀ j, SupportedIn (B : ℝ) (f j)) : TestTower ρ (2 * B) k where
  f j n s z := cutoff ε (ρ.L z) * angDer (rotH C (f j)) n (s, z)
  good j n s :=
    { cont := ((continuous_cutoff ε).comp C.Lcont).mul
        ((contDiff_angDer (contDiff_rotH C (hf j)) n).continuous.comp
          (continuous_const.prodMk continuous_id))
      supp := by
        intro z hz l
        have h := angDer_rotH_supp C (hB j) n s z (fun h0 => hz (by simp [h0])) l
        push_cast; exact h
      pos := by
        intro z hz
        by_contra hneg
        exact hz (by rw [cutoff_of_nonpos hε (not_le.1 hneg).le, zero_mul]) }
  cont j n := ((continuous_cutoff ε).comp (C.Lcont.comp continuous_snd)).mul
    (contDiff_angDer (contDiff_rotH C (hf j)) n).continuous
  deriv j n z s := (hasDerivAt_angDer (contDiff_rotH C (hf j)) n z s).const_mul _

/-- The **cone condition**: on `|s| < r` the rotated tests stay at height `≥ ε`. -/
def ConeCond (C : ChartRot ρ) (ε r : ℝ) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ j (s : ℝ), |s| < r → ∀ z, f j (C.rot s z) ≠ 0 → ε ≤ ρ.L z

/-- Under the cone condition the cutoff is invisible at order `0`: the tower is the rotated
tuple. -/
theorem rotTower_zero_eq (C : ChartRot ρ) {ε : ℝ} (hε : 0 < ε) {k B : ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hB : ∀ j, SupportedIn (B : ℝ) (f j)) {r : ℝ} (hc : ConeCond C ε r f) {s : ℝ}
    (hs : |s| < r) (j : Fin k) : (rotTower C hε f hf hB).f j 0 s = f j ∘ C.rot s := by
  funext z
  change cutoff ε (ρ.L z) * f j (C.rot s z) = f j (C.rot s z)
  by_cases h : f j (C.rot s z) = 0
  · rw [h, mul_zero]
  · rw [cutoff_of_le hε (hc j s hs z h), one_mul]

/-- Admissibility of the rotated tuple on `|s| < r`. -/
theorem goodT_rot (C : ChartRot ρ) {ε : ℝ} (hε : 0 < ε) {k B : ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hB : ∀ j, SupportedIn (B : ℝ) (f j)) {r : ℝ} (hc : ConeCond C ε r f) {s : ℝ}
    (hs : |s| < r) (j : Fin k) : GoodT ρ (2 * B) (f j ∘ C.rot s) := by
  rw [← rotTower_zero_eq C hε hf hB hc hs j]; exact (rotTower C hε f hf hB).good j 0 s

variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}
variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- **Real-axis value**: on `|s| < r` the rotated tower vector is the class of the rotated tests,
`[(f_j ∘ rot s)_j]` (Qiu's `V_F(s) = [R_s F]`). -/
theorem towerVec_rotTower_zero (C : ChartRot ρ) {ε : ℝ} (hε : 0 < ε) {k B : ℕ}
    {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hB : ∀ j, SupportedIn (B : ℝ) (f j)) {r : ℝ} (hc : ConeCond C ε r f) {s : ℝ}
    (hs : |s| < r) :
    towerVec M (rotTower C hε f hf hB) 0 s =
      hvec (K := cKernel M ρ) (CMono.of (fun j => f j ∘ C.rot s)
        (GoodT.tests fun j => goodT_rot C hε hf hB hc hs j)) :=
  hvec_of_congr (funext fun j => rotTower_zero_eq C hε hf hB hc hs j) _ _

/-! ## The Gram kernel from rotation invariance at order `2m` -/

/-- **The inductive rotation hypothesis at order `k`** (Qiu, `thm:sep` below the current
order): the order-`k` limit moments are invariant under a common rotation `rot θ` of test tuples
with pairwise disjoint closed supports. -/
def RotInvariantSep (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (rot : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : ℕ) : Prop :=
  ∀ (N : ℕ) (h : Fin k → (Fin d → ℝ) → ℝ) (θ : ℝ), 1 ≤ N → (∀ i, Continuous (h i)) →
    (∀ i, SupportedIn (N : ℝ) (h i)) → (∀ i, SupportedIn (N : ℝ) (h i ∘ rot θ)) →
    Pairwise (fun i j => Disjoint (tsupport (h i ∘ rot θ)) (tsupport (h j ∘ rot θ))) →
    M k (fun _ => N) (fun i => h i ∘ rot θ) = M k (fun _ => N) h

/-- The Gram function of a group: `g(u) = M(Θ F · R_u F)` at the common box `2B + 1`. -/
noncomputable def rotGram (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (C : ChartRot ρ) {k : ℕ} (B : ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) (u : ℝ) : ℂ :=
  (M (k + k) (fun _ => 2 * B + 1) (Fin.append (fun i => f i ∘ ρ.τ) (fun i => f i ∘ C.rot u)) : ℝ)

theorem tsupport_subset_of_supp {f : (Fin d → ℝ) → ℝ} {P : Set (Fin d → ℝ)} (hP : IsClosed P)
    (h : ∀ z, f z ≠ 0 → z ∈ P) : tsupport f ⊆ P :=
  closure_minimal (fun z hz => h z hz) hP

/-- **The Gram form** `⟪V(x), V(y)⟫ = g(x + y)` (Qiu `lem:wide`, proof, first lines), from the
rotation hypothesis at order `k + k` (twice the group size). -/
theorem inner_rotTower {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) (C : ChartRot ρ) {ε : ℝ} (hε : 0 < ε)
    {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hB : ∀ j, SupportedIn (B : ℝ) (f j))
    (hsep : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j)))
    {r : ℝ} (hc : ConeCond C ε r f) (hrot : RotInvariantSep M C.rot (k + k))
    {x y : ℝ} (hx : |x| < r) (hy : |y| < r) :
    @inner ℂ _ _ (towerVec M (rotTower C hε f hf hB) 0 x) (towerVec M (rotTower C hε f hf hB) 0 y)
      = rotGram M C B f (x + y) := by
  rw [towerVec_rotTower_zero C hε hf hB hc hx, towerVec_rotTower_zero C hε hf hB hc hy,
    inner_hvec]
  have hgx := fun j => goodT_rot C hε hf hB hc hx j
  have hgy := fun j => goodT_rot C hε hf hB hc hy j
  rw [cKernel_eq_box hφ hM F _ _ (GoodT.box_le hgx) (GoodT.box_le hgy)]
  simp only [CMono.of]
  set h : Fin (k + k) → (Fin d → ℝ) → ℝ :=
    Fin.append (fun i => f i ∘ ρ.τ) (fun i => f i ∘ C.rot (x + y)) with hh
  have hcomp : Fin.append (fun i => (f i ∘ C.rot x) ∘ ρ.τ) (fun i => f i ∘ C.rot y) =
      fun l => h l ∘ C.rot (-x) := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [Fin.append_left, hh, Fin.append_left]
      funext z; simp only [Function.comp_apply, C.conj]
    · rw [Fin.append_right, hh, Fin.append_right]
      funext z; simp only [Function.comp_apply, C.add]; ring_nf
  rw [hcomp]
  unfold rotGram
  congr 1
  -- supports
  have hBτ : ∀ i, SupportedIn ((2 * B + 1 : ℕ) : ℝ) (f i ∘ ρ.τ) := fun i z hz l => by
    have := F.τbox _ _ (hB i) z hz l; push_cast; linarith
  have hBr : ∀ (u : ℝ) i, SupportedIn ((2 * B + 1 : ℕ) : ℝ) (f i ∘ C.rot u) := fun u i z hz l => by
    have := C.bound u z B (hB i _ hz) l; push_cast; linarith
  have hcont : ∀ i, Continuous (f i) := fun i => (hf i).continuous
  refine hrot (2 * B + 1) h (-x) (by omega) (fun l => ?_) (fun l => ?_) (fun l => ?_) ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [hh, Fin.append_left]; exact (hcont i).comp ρ.cont
    · rw [hh, Fin.append_right]; exact (hcont i).comp (C.continuous_rot _)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [hh, Fin.append_left]; exact hBτ i
    · rw [hh, Fin.append_right]; exact hBr _ i
  · rw [← congrFun hcomp l]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [Fin.append_left]
      intro z hz m
      have h1 := hBr x i (ρ.τ z) hz
      have := F.τbox _ _ (hBr x i) z hz m
      exact this
    · rw [Fin.append_right]; exact hBr y i
  · -- separation of the original configuration
    have hLc := C.Lcont
    have hright : ∀ i, tsupport (f i ∘ C.rot y) ⊆ {z | ε ≤ ρ.L z} := fun i =>
      tsupport_subset_of_supp (isClosed_le continuous_const hLc) fun z hz => hc i y hy z hz
    have hleft : ∀ i, tsupport ((f i ∘ C.rot x) ∘ ρ.τ) ⊆ {z | ρ.L z ≤ -ε} := fun i => by
      refine tsupport_subset_of_supp (isClosed_le hLc continuous_const) fun z hz => ?_
      have := hc i x hx (ρ.τ z) hz
      rw [C.Lτ] at this
      change ρ.L z ≤ -ε; linarith
    have hdis : Disjoint {z : Fin d → ℝ | ρ.L z ≤ -ε} {z | ε ≤ ρ.L z} :=
      Set.disjoint_left.2 fun z h1 h2 => by
        change ρ.L z ≤ -ε at h1; change ε ≤ ρ.L z at h2; linarith
    have hinR : ∀ (u : ℝ) i j, i ≠ j →
        Disjoint (tsupport (f i ∘ C.rot u)) (tsupport (f j ∘ C.rot u)) := fun u i j hij => by
      rw [C.tsupport_comp, C.tsupport_comp]; exact (hsep hij).preimage _
    have hinL : ∀ i j, i ≠ j → Disjoint (tsupport ((f i ∘ C.rot x) ∘ ρ.τ))
        (tsupport ((f j ∘ C.rot x) ∘ ρ.τ)) := fun i j hij => by
      have e : ∀ i, tsupport ((f i ∘ C.rot x) ∘ ρ.τ) = ρ.τ ⁻¹' tsupport (f i ∘ C.rot x) :=
        fun i => tsupport_comp_eq_preimage _ F.homeoτ
      rw [e, e]; exact (hinR x i j hij).preimage _
    intro a b hab
    rw [← congrFun hcomp a, ← congrFun hcomp b]
    revert hab
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> intro hab
    · simp only [Fin.append_left]
      exact hinL i j fun e => hab (by rw [e])
    · simp only [Fin.append_left, Fin.append_right]
      exact hdis.mono (hleft i) (hright j)
    · simp only [Fin.append_left, Fin.append_right]
      exact (hdis.mono (hleft j) (hright i)).symm
    · simp only [Fin.append_right]
      exact hinR y i j fun e => hab (by rw [e])

/-- **Strip data for the rotated chart vectors** (Qiu `lem:wide`, Taylor part): under the
inductive rotation hypothesis at order `2k`, the angular derivatives of `V(s) = [R_s F]` are
`StripData` on `|x| < r/2` with radius `r/4`. -/
theorem stripData_rotTower (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (F : ShiftFrame ρ) (C : ChartRot ρ) {ε : ℝ} (hε : 0 < ε)
    {k B : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hB : ∀ j, SupportedIn (B : ℝ) (f j))
    (hsep : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j)))
    {r : ℝ} (hr : 0 < r) (hc : ConeCond C ε r f) (hrot : RotInvariantSep M C.rot (k + k)) :
    ∃ Cs, WideStrip.StripData Cs (r / 4) (r / 2)
      (fun x n => iteratedDeriv n (towerVec M (rotTower C hε f hf hB) 0) x) :=
  stripData_towerVec hd hφ hM F _ hr fun _ _ hx hy =>
    inner_rotTower hφ hM F C hε hf hB hsep hc hrot hx hy

end StatMech.Ising.Scaling.Transfer
