/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCont
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MirrorSum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WideStrip

/-!
# Chart Vectors of the OS Space and One Operator Pair for All Frames (rung M4a)

Rung M4a of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`,
`sec:odd` and Lemma `lem:wide`).

* `tanU_hvec`: the tangential shift moves the tests of a chart test vector,
  `U(y) [F] = [F(· - y m)]`; `tanU_add`, `tanU_zero`: `U` is a group on the OS Hilbert space.
* `StripData.stripVector`: the vector-valued continuation `stripExt` of `lem:wide`
  (`WideStrip`, data `D x k = V_F^{(k)}(x)` Hankel with a uniform Taylor bound and real
  coherence) is a `StripVector` of `eq_one_of_tests` on any closed strip `|Re z| ≤ a` inside its
  strip of holomorphy, once its real values have the free-time spectral decay. The bound is the
  Taylor constant `C` (norm conservation `‖V(x+iY)‖ = ‖V(x)‖`).
* `isingSum`: for `d = 3`, the direct sum of the coordinate-mirror (`x₀ = 0`) and the
  diagonal-mirror (`x₀ = x₁`) OS spaces of the critical Ising continuum limit, with
  `isingSumS`, `isingSumU y` the diagonal transfer operator and tangential shifts, and
  `isingSum_spec`: `0 ≤ S`, `‖S‖ ≤ 1`, `Commute S (U y)`, `‖U y w‖ ≤ ‖w‖`, with no hypotheses.
  `frameClass α` sends the odd multiples of `π/4` (diagonal frames) to the diagonal summand.

Open (rungs M4b, M4c): the derivative law `∂_y U(y) V_j = U(y) V_{j+1}` for chart test vectors
(difference quotients of tests, slot linearity of the limit moments), its passage through
`stripExt`, and the `StripData` of `V_F` from the Gram kernel `g(x + x')` (the rotation input of
`lem:wide`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology UniformSpace Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.WideStrip
open StatMech.Ising.Scaling.TwoMirrors StatMech.Ising.Scaling.MirrorSum
open scoped ComplexConjugate NNReal

variable {d : ℕ} {R : SiteReflection d} {ρ : RealReflection R}

/-! ## Chart test vectors and the tangential group -/

section Charts

open KernelSpace

variable (F : ShiftFrame ρ) (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)

theorem tanShift_kvec (y : ℝ) (a : CMono ρ) :
    tanShift F M y (kvec a) = kvec (CMono.shift (y • F.m) (F.tan_ok y) a) :=
  Finsupp.mapDomain_single

variable [Fact (IsPSDKernel (cKernel M ρ))] in
/-- **The tangential shift moves the tests of a chart test vector**: `U(y) [F] = [F(· - y m)]`. -/
theorem tanU_hvec (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (y : ℝ) (a : CMono ρ) :
    tanU F M hd hφ hM y (hvec a) = hvec (CMono.shift (y • F.m) (F.tan_ok y) a) := by
  rw [tanU, hvec, extend_coe, tanShift_kvec]
  rfl

theorem tanShift_add (y y' : ℝ) :
    tanShift F M (y + y') = tanShift F M y * tanShift F M y' := by
  have : CMono.shift ((y + y') • F.m) (F.tan_ok (y + y')) =
      CMono.shift (y • F.m) (F.tan_ok y) ∘ CMono.shift (y' • F.m) (F.tan_ok y') := by
    funext a
    rw [Function.comp_apply, CMono.shift_shift _ _ (fun z hz => by
      have := F.tan_ok (y + y') z hz; rw [add_smul] at this
      convert this using 3; abel)]
    exact CMono.shift_congr (by rw [add_smul, add_comm]) _ _ _
  rw [tanShift, this, reindex_comp]; rfl

theorem tanShift_zero : tanShift F M 0 = 1 := by
  have : CMono.shift ((0 : ℝ) • F.m) (F.tan_ok 0) = id := by
    funext a
    rw [CMono.shift_congr (w := 0) (by simp) _ (fun z hz => by simpa using hz), CMono.shift_zero]
    rfl
  rw [tanShift, this, reindex_id]

variable [Fact (IsPSDKernel (cKernel M ρ))]

/-- **`U` is a group**: `U(y + y') = U(y) U(y')`. -/
theorem tanU_add (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) (y y' : ℝ) :
    tanU F M hd hφ hM (y + y') = tanU F M hd hφ hM y * tanU F M hd hφ hM y' := by
  have hU : ∀ y x, ‖tanShift F M y x‖ ≤ ‖x‖ := fun y x => (norm_tanShift F M hd hφ hM y x).le
  have hUU : ∀ x, ‖(tanShift F M y * tanShift F M y') x‖ ≤ ‖x‖ := fun x =>
    (hU _ _).trans (hU _ _)
  change extend _ (hU (y + y')) = extend _ (hU y) * extend _ (hU y')
  rw [← extend_mul (hU y) (hU y') hUU]
  simp only [tanShift_add]

theorem tanU_zero (hd : 2 < d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hM : IsMomentLimit d φ M) : tanU F M hd hφ hM 0 = 1 := by
  have hU : ∀ x, ‖tanShift F M 0 x‖ ≤ ‖x‖ := fun x => (norm_tanShift F M hd hφ hM 0 x).le
  change extend _ hU = 1
  have h1 : ∀ x : KernelSpace (cKernel M ρ), ‖(1 : Module.End ℂ _) x‖ ≤ ‖x‖ := fun x => le_rfl
  rw [← extend_one h1]
  simp only [tanShift_zero]

end Charts

/-! ## Strip vectors from the continuation of `lem:wide` -/

section Strip

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The continuation of `lem:wide` is a strip vector.** If the derivative data `D` satisfies
`StripData C ρ r` (Hankel, Taylor bound `C k!/ρ^k`, real coherence) on `|x| < r`, `a < r`, and the
real values `D x 0` have the free-time spectral decay `‖ψ_L(S) D x 0‖ ≤ C e^{-cL}` on `[-a, a]`,
then `stripExt ρ D` is a `StripVector S a C c`. -/
theorem StripData.stripVector {S : H →L[ℂ] H} {C ρ r a c : ℝ} {D : ℝ → ℕ → H}
    (hD : StripData C ρ r D) (har : a < r)
    (hreal : ∀ x ∈ Icc (-a) a, ∀ L : ℝ, 0 ≤ L →
      ‖cfc (cut L) S (D x 0)‖ ≤ C * Real.exp (-(c * L))) :
    StripVector S a C c (stripExt ρ D) where
  hd := hD.differentiableOn_stripExt.mono fun z hz => by
    have h1 : z.re ∈ Ioo (-a) a := (Complex.mem_reProdIm.1 hz).1
    change |z.re| < r
    exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  hcont := hD.differentiableOn_stripExt.continuousOn.mono fun z hz => by
    have h1 : z.re ∈ Icc (-a) a := (Complex.mem_reProdIm.1 hz).1
    change |z.re| < r
    exact abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  hbd z hz := by
    have h1 : z.re ∈ Icc (-a) a := (Complex.mem_reProdIm.1 hz).1
    have hz' : |z.re| < r := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [hD.norm_stripExt hz']
    have := (hD.good z.re hz').1 0
    simpa using this
  hreal x hx L hL := by
    rw [stripExt_ofReal]
    exact hreal x hx L hL

end Strip

/-! ## One operator pair for all frames (`d = 3`) -/

section Sum

instance : Fact (2 < 3) := ⟨by norm_num⟩

/-- The two chart mirrors of the `(x₀, x₁)` chart plane. -/
theorem zero_ne_one_fin3 : (0 : Fin 3) ≠ 1 := by decide

/-- The coordinate-mirror frame `x₀ = 0` (normal `e₀`, tangent `e₁`). -/
noncomputable abbrev coordF3 : ShiftFrame (coordReal (0 : Fin 3)) := coordFrame zero_ne_one_fin3

/-- The diagonal-mirror frame `x₀ = x₁` (normal `e₀ - e₁`, tangent `e₀ + e₁`). -/
noncomputable abbrev diagF3 : ShiftFrame (diagReal zero_ne_one_fin3) := diagFrame zero_ne_one_fin3

/-- **The summands**: `false` the coordinate-mirror OS space, `true` the diagonal-mirror one. -/
abbrev isingSum [MomentScales 3] (b : Bool) : Type :=
  match b with
  | false => KernelHilbert (cKernel (isingMoment (d := 3) Fact.out) (coordReal (0 : Fin 3)))
  | true => KernelHilbert (cKernel (isingMoment (d := 3) Fact.out) (diagReal zero_ne_one_fin3))

noncomputable instance [MomentScales 3] (b : Bool) : NormedAddCommGroup (isingSum b) :=
  match b with
  | false => inferInstanceAs (NormedAddCommGroup (KernelHilbert _))
  | true => inferInstanceAs (NormedAddCommGroup (KernelHilbert _))

noncomputable instance [MomentScales 3] (b : Bool) : InnerProductSpace ℂ (isingSum b) :=
  match b with
  | false => inferInstanceAs (InnerProductSpace ℂ (KernelHilbert _))
  | true => inferInstanceAs (InnerProductSpace ℂ (KernelHilbert _))

instance [MomentScales 3] (b : Bool) : CompleteSpace (isingSum b) :=
  match b with
  | false => inferInstanceAs (CompleteSpace (KernelHilbert _))
  | true => inferInstanceAs (CompleteSpace (KernelHilbert _))

/-- The transfer operators of the two summands. -/
noncomputable def isingSumSi [MomentScales 3] : (b : Bool) → isingSum b →L[ℂ] isingSum b
  | false => isingS coordF3
  | true => isingS diagF3

/-- The tangential shifts of the two summands. -/
noncomputable def isingSumUi [MomentScales 3] (y : ℝ) : (b : Bool) → isingSum b →L[ℂ] isingSum b
  | false => isingU coordF3 y
  | true => isingU diagF3 y

/-- **The transfer operator on the direct sum** over the two mirror classes. -/
noncomputable def isingSumS [MomentScales 3]
    : PiLp 2 isingSum →L[ℂ] PiLp 2 isingSum := diag isingSumSi

/-- **The tangential shifts on the direct sum.** -/
noncomputable def isingSumU [MomentScales 3] (y : ℝ) : PiLp 2 isingSum →L[ℂ] PiLp 2 isingSum :=
  diag (isingSumUi y)

theorem isingSumi_spec [MomentScales 3] (b : Bool) :
    0 ≤ isingSumSi b ∧ ‖isingSumSi b‖ ≤ 1 ∧ (∀ y, Commute (isingSumSi b) (isingSumUi y b)) ∧
      ∀ y w, ‖isingSumUi y b w‖ ≤ ‖w‖ :=
  match b with
  | false => isingS_isingU_spec coordF3
  | true => isingS_isingU_spec diagF3

/-- **One operator pair for all frames**: on the direct sum of the coordinate-mirror and
diagonal-mirror OS spaces of the critical 3D Ising continuum limit, `0 ≤ S`, `‖S‖ ≤ 1`,
`S` commutes with every `U(y)`, and every `U(y)` is a contraction. No hypotheses. -/
theorem isingSum_spec [MomentScales 3] :
    0 ≤ isingSumS ∧ ‖isingSumS‖ ≤ 1 ∧ (∀ y, Commute isingSumS (isingSumU y)) ∧
      ∀ y w, ‖isingSumU y w‖ ≤ ‖w‖ :=
  diag_spec isingSumi_spec

open Classical in
/-- **The mirror class of a frame** `α ∈ (π/4)ℤ`: odd multiples of `π/4` reflect in a diagonal
mirror (`true`), even ones in a coordinate mirror (`false`). -/
noncomputable def frameClass (α : ℝ) : Bool :=
  decide (∃ n : ℤ, α = (2 * n + 1) * (Real.pi / 4))

/-- **The vector inputs of `eq_one_of_tests` on the Ising direct sum**: per-frame strip vectors
and derivative laws in the summand of the frame's mirror class give them on `PiLp 2 isingSum`
for `isingSumS`, `isingSumU`. -/
theorem isingSum_inputs [MomentScales 3]
    {W : ∀ α : ℝ, ℕ → ℂ → isingSum (frameClass α)} {aV CV cV : ℝ}
    (hW : ∀ α, ∀ j ≤ 2, StripVector (isingSumSi (frameClass α)) aV CV cV (W α j))
    (hdW : ∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => isingSumUi y (frameClass α) (W α j z))
      (isingSumUi y (frameClass α) (W α (j + 1) z)) y)
    (hcW : ∀ α z, Continuous fun y => isingSumUi y (frameClass α) (W α 2 z)) :
    (∀ α, ∀ j ≤ 2, StripVector isingSumS aV CV cV (fun z => inj (frameClass α) (W α j z))) ∧
    (∀ α, ∀ j < 2, ∀ z y, HasDerivAt (fun y => isingSumU y (inj (frameClass α) (W α j z)))
      (isingSumU y (inj (frameClass α) (W α (j + 1) z))) y) ∧
    (∀ α z, Continuous fun y => isingSumU y (inj (frameClass α) (W α 2 z))) :=
  (sum_inputs isingSumi_spec frameClass hW hdW hcW).2

end Sum

end StatMech.Ising.Scaling.Transfer
