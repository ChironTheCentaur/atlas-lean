/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorKernel
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularFinal
public import MathlibExt.Analysis.InnerProductSpace.SmoothGramRealization

/-!
# The two-mirror conclusion at a pair of lists (mirror input, rung R4)

Fourth rung of the `mirror` input of `AngularInduction.AngularInputs` (Qiu `lem:two-mirrors`,
`angle.tex`): for two lists `A, B` of `p` distinct points of the open half-space `{x_i > 0}`, and
a band representation `S(R_θ (Θ A, B)) = c₀ + c₄ e^{4iθ} + c₋₄ e^{-4iθ}` of the separated density
at the configuration `(Θ A, B)`, a `TwoMirrorWitness c₄ c₋₄` exists, so `c₄ = c₋₄ = 0`.

Construction (Qiu): the kernels `K_0`, `K_{π/4}` of rung R2 (`mirrorK_zero_nonneg`,
`mirrorK_quarter_nonneg`) are Gram kernels (`SmoothGram.exists_gram`, rung R3) of `v₀`, `v₁` in
spaces `E₀`, `E₁`; in `E = E₀ ⊕ E₁` (`exists_diag_space`) the vectors
`V(A, x) = 2^{-1/2} (v₀(A, x), v₁(A, x))` have Gram kernel the half-sum `mirrorG A B (x + y)`
(`mirrorK_add_quarter`, band form), and with `S = diag(I, -I)` the mixed term at `x = -u`, `y = u`
is the half-difference `c₄ e^{4iu} + c₋₄ e^{-4iu}` (`mirrorK_sub_quarter`). `mirrorG` is smooth when
the density is smooth on separated configurations (`contDiffOn_mirrorG`), so `V` is smooth on
`(-r, r)` (`SmoothGram.contDiffOn_of_gram`); a smooth retraction makes it smooth on `ℝ`.

* `twoMirrorWitness_of_band`: any `d > 2`, smoothness of `S` on `sepSet` as a hypothesis.
* `twoMirrorWitness_ising`, `fourthHarmonics_eq_zero_ising`: `d = 3`, `S = isingSepDensity`,
  smoothness from `SepAnalytic.analyticOnNhd_S`.

Remaining for `PinnedOpen.mirror` (rungs R5, R6 of `MIRROR_SCOPE.md`): every separated
configuration from `(Θ A, B)` ones (translation, permutation, density), and back to tests.
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.AngularInduction

open MeasureTheory Set Filter Metric Topology
open scoped Real ComplexConjugate ComplexOrder ContDiff _root_.InnerProductSpace
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.SepDensity
open MathlibExt.Analysis.InnerProductSpace.SmoothGram

variable {d p : ℕ} {i j : Fin d}

/-! ## Smoothness of the half-sum kernel -/

theorem contDiff_planeRot (z : Fin d → ℝ) : ContDiff ℝ ∞ fun s : ℝ => planeRot i j s z := by
  refine contDiff_pi.2 fun l => ?_
  unfold planeRot
  split_ifs <;> fun_prop

theorem contDiff_rotPair (hij : i ≠ j) (A B : Fin p → Fin d → ℝ) :
    ContDiff ℝ ∞ fun b : ℝ => rotPair i j A B b := by
  refine contDiff_pi.2 fun m => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) m
  · simp only [rotPair, mirrorConf, Fin.append_left, coordReal_planeRot hij]
    exact (contDiff_planeRot _).comp contDiff_neg
  · simp only [rotPair, mirrorConf, Fin.append_right]
    exact contDiff_planeRot _

/-- **The half-sum kernel is smooth** in `s ∈ (-2r, 2r)` when the density is smooth on the
separated configurations. -/
theorem contDiffOn_mirrorG (hij : i ≠ j) {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hsm : ContDiffOn ℝ ∞ S (sepSet d (p + p))) {r : ℝ} {A B : Fin p → Fin d → ℝ}
    (hA : A ∈ RotConf i j r p) (hB : B ∈ RotConf i j r p) :
    ContDiffOn ℝ ∞ (mirrorG i j S A B) (Ioo (-2 * r) (2 * r)) := by
  have hmem : ∀ s ∈ Ioo (-2 * r) (2 * r), rotPair i j A B (s / 2) ∈ sepSet d (p + p) := by
    intro s hs
    refine rotPair_mem hij hA hB (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [hs.1, hs.2]
  have hf : ContDiff ℝ ∞ fun s : ℝ => rotPair i j A B (s / 2) :=
    (contDiff_rotPair hij A B).comp (contDiff_id.div_const 2)
  have hq : ContDiff ℝ ∞ fun s : ℝ => fun m =>
      planeRot i j (π / 4) (rotPair i j A B (s / 2) m) := by
    have hrot : ContDiff ℝ ∞ fun w : Fin (p + p) → Fin d → ℝ => fun m =>
        planeRot i j (π / 4) (w m) := by
      refine contDiff_pi.2 fun m => contDiff_pi.2 fun l => ?_
      unfold planeRot
      split_ifs <;> fun_prop
    exact hrot.comp hf
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => S (rotPair i j A B (s / 2))) (Ioo (-2 * r) (2 * r)) :=
    hsm.comp hf.contDiffOn fun s hs => hmem s hs
  have h2 : ContDiffOn ℝ ∞
      (fun s : ℝ => S fun m => planeRot i j (π / 4) (rotPair i j A B (s / 2) m))
      (Ioo (-2 * r) (2 * r)) :=
    hsm.comp hq.contDiffOn fun s hs => planeRot_mem_sepSet hij _ (hmem s hs)
  have h3 := (h1.add h2).div_const (2 : ℝ)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h3

/-! ## The witness -/

theorem inv_sqrt_two_mul_self : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- **The two-mirror conclusion at a pair `(A, B)`** (Qiu `lem:two-mirrors`, any `d > 2`): for a
separated density `S` of order `p + p`, smooth on the separated configurations, under the band
form at order `p + p`, every band representation `(c₀, c₄, c₋₄)` of `S` at `(Θ A, B)` with `A, B`
lists of distinct points of `{x_i > 0}` has a `TwoMirrorWitness c₄ c₋₄`. -/
theorem twoMirrorWitness_of_band [MomentScales d]
    (hd : 2 < d) (hij : i ≠ j) {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd (p + p) S) (hsm : ContDiffOn ℝ ∞ S (sepSet d (p + p)))
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) {A B : Fin p → Fin d → ℝ}
    (hA : A ∈ HalfConf (coordReal i) p) (hB : B ∈ HalfConf (coordReal i) p) {c0 c4 cm4 : ℂ}
    (h : ∀ θ : ℝ, ((S fun m => planeRot i j θ (mirrorConf (coordReal i) A B m) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ)) :
    TwoMirrorWitness c4 cm4 := by
  classical
  obtain ⟨r, hr, hAr, hBr⟩ := exists_rotConf (j := j) hA hB
  -- the two Gram realizations (R2 kernels are R3 kernels)
  have hK0 : IsPSDKernel (X := RotConf i j r p × Ioo (-r) r)
      fun a b => ((mirrorK i j S 0 a.1 a.2 b.1 b.2 : ℝ) : ℂ) :=
    fun n g c => mirrorK_zero_nonneg hd hij hS n g c
  have hK1 : IsPSDKernel (X := RotConf i j r p × Ioo (-r) r)
      fun a b => ((mirrorK i j S (π / 4) a.1 a.2 b.1 b.2 : ℝ) : ℂ) :=
    fun n g c => mirrorK_quarter_nonneg hd hij hS n g c
  obtain ⟨E₀, i01, i02, i03, u₀, hu₀⟩ := exists_gram hK0
  obtain ⟨E₁, i11, i12, i13, u₁, hu₁⟩ := exists_gram hK1
  obtain ⟨E, e1, e2, e3, j₀, j₁, T, hj0, hj1, h01, h10, hT0, hT1⟩ := exists_diag_space E₀ E₁
  let κ : ℂ := (((√2)⁻¹ : ℝ) : ℂ)
  have hκ : conj κ * κ = 1 / 2 := by
    simp only [κ, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, inv_sqrt_two_mul_self]
    norm_num
  let W : ↥(RotConf i j r p) → ℝ → E := fun a x =>
    if hx : x ∈ Ioo (-r) r then κ • (j₀ (u₀ (a, ⟨x, hx⟩)) + j₁ (u₁ (a, ⟨x, hx⟩))) else 0
  have hWin : ∀ a x (hx : x ∈ Ioo (-r) r),
      W a x = κ • (j₀ (u₀ (a, ⟨x, hx⟩)) + j₁ (u₁ (a, ⟨x, hx⟩))) := fun a x hx => by
    simp only [W, hx, ↓reduceDIte]
  -- Gram identity: the half-sum
  have hgram : ∀ a b x y, x ∈ Ioo (-r) r → y ∈ Ioo (-r) r →
      ⟪W a x, W b y⟫_ℂ = mirrorG i j S a.1 b.1 (x + y) := by
    intro a b x y hx hy
    rw [hWin a x hx, hWin b y hy, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, inner_add_right, hj0, hj1, h01, h10, hu₀, hu₁, ← mul_assoc, hκ,
      ← mirrorK_add_quarter hd hij hS hb a.2 b.2 (abs_lt.2 hx) (abs_lt.2 hy)]
    push_cast
    ring
  -- the mixed term: the half-difference
  have hmix : ∀ u, u ∈ Ioo (-r) r → -u ∈ Ioo (-r) r →
      ⟪W ⟨A, hAr⟩ (-u), T (W ⟨B, hBr⟩ u)⟫_ℂ =
        c4 * Complex.exp (4 * Complex.I * u) + cm4 * Complex.exp (-4 * Complex.I * u) := by
    intro u hu hu'
    rw [hWin _ _ hu', hWin _ _ hu, map_smul, map_add, hT0, hT1, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, inner_add_right, inner_neg_right,
      inner_neg_right, hj0, hj1, h01, h10, hu₀, hu₁, ← mul_assoc, hκ,
      ← mirrorK_sub_quarter hij S A B h u]
    push_cast
    ring
  -- smoothness on `(-r, r)`, then on `ℝ`
  have hsmooth : ∀ a, ContDiffOn ℝ ∞ (W a) (Ioo (-r) r) :=
    contDiffOn_of_gram (G := fun a b => mirrorG i j S a.1 b.1)
      (fun a b => contDiffOn_mirrorG hij hsm a.2 b.2) hgram
  obtain ⟨φ, hφ, hφI, hφid⟩ := exists_smooth_retract (half_pos hr) (half_lt_self hr)
  have hhalf : ∀ {x : ℝ}, |x| < r / 2 → x ∈ Ioo (-r) r := fun hx =>
    abs_lt.1 (hx.trans (half_lt_self hr))
  refine ⟨E, e1, e2, e3, W ⟨A, hAr⟩ ∘ φ, W ⟨B, hBr⟩ ∘ φ, r / 2,
    mirrorG i j S A A, mirrorG i j S B B, T,
    (hsmooth _).comp_contDiff hφ hφI, (hsmooth _).comp_contDiff hφ hφI, half_pos hr,
    fun x y hx hy => ?_, fun x y hx hy => ?_, fun u hu => ?_⟩
  · simp only [Function.comp, hφid x hx.le, hφid y hy.le]
    exact hgram _ _ x y (hhalf hx) (hhalf hy)
  · simp only [Function.comp, hφid x hx.le, hφid y hy.le]
    exact hgram _ _ x y (hhalf hx) (hhalf hy)
  · have hu' : |-u| < r / 2 := by rwa [abs_neg]
    simp only [Function.comp, hφid u hu.le, hφid (-u) hu'.le]
    exact hmix u (hhalf hu) (hhalf hu')

/-- The fourth harmonics vanish at `(Θ A, B)` (any `d > 2`, `S` smooth on `sepSet`). -/
theorem fourthHarmonics_eq_zero_of_band [MomentScales d] (hd : 2 < d) (hij : i ≠ j)
    {S : (Fin (p + p) → Fin d → ℝ) → ℝ}
    (hS : IsSepDensity hd (p + p) S) (hsm : ContDiffOn ℝ ∞ S (sepSet d (p + p)))
    (hb : BandSep (isingMoment hd) (coordRot hij) (p + p)) {A B : Fin p → Fin d → ℝ}
    (hA : A ∈ HalfConf (coordReal i) p) (hB : B ∈ HalfConf (coordReal i) p) {c0 c4 cm4 : ℂ}
    (h : ∀ θ : ℝ, ((S fun m => planeRot i j θ (mirrorConf (coordReal i) A B m) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ)) :
    c4 = 0 ∧ cm4 = 0 :=
  (twoMirrorWitness_of_band hd hij hS hsm hb hA hB h).eq_zero

/-! ## The 3D Ising density -/

/-- The 3D Ising separated density is smooth on the separated configurations
(`SepAnalytic.analyticOnNhd_S`). -/
theorem contDiffOn_isingSepDensity [MomentScales 3] (n : ℕ) :
    ContDiffOn ℝ ∞ (isingSepDensity n) (sepSet 3 n) :=
  (SepAnalytic.analyticOnNhd_S n).contDiffOn_of_completeSpace

/-- **The two-mirror conclusion for the 3D Ising limit** at a pair `(A, B)`: no smoothness
hypothesis. -/
theorem twoMirrorWitness_ising [MomentScales 3] {i j : Fin 3} (hij : i ≠ j)
    (hb : BandSep (isingMoment two_lt_three) (coordRot hij) (p + p))
    {A B : Fin p → Fin 3 → ℝ} (hA : A ∈ HalfConf (coordReal i) p)
    (hB : B ∈ HalfConf (coordReal i) p) {c0 c4 cm4 : ℂ}
    (h : ∀ θ : ℝ, ((isingSepDensity (p + p) fun m =>
        planeRot i j θ (mirrorConf (coordReal i) A B m) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ)) :
    TwoMirrorWitness c4 cm4 :=
  twoMirrorWitness_of_band two_lt_three hij (isSepDensity_isingSepDensity _)
    (contDiffOn_isingSepDensity _) hb hA hB h

/-- The fourth harmonics of the 3D Ising density vanish at `(Θ A, B)`. -/
theorem fourthHarmonics_eq_zero_ising [MomentScales 3] {i j : Fin 3} (hij : i ≠ j)
    (hb : BandSep (isingMoment two_lt_three) (coordRot hij) (p + p))
    {A B : Fin p → Fin 3 → ℝ} (hA : A ∈ HalfConf (coordReal i) p)
    (hB : B ∈ HalfConf (coordReal i) p) {c0 c4 cm4 : ℂ}
    (h : ∀ θ : ℝ, ((isingSepDensity (p + p) fun m =>
        planeRot i j θ (mirrorConf (coordReal i) A B m) : ℝ) : ℂ) =
      c0 + c4 * Complex.exp (4 * Complex.I * θ) + cm4 * Complex.exp (-4 * Complex.I * θ)) :
    c4 = 0 ∧ cm4 = 0 :=
  (twoMirrorWitness_ising hij hb hA hB h).eq_zero

end StatMech.Ising.Scaling.AngularInduction
