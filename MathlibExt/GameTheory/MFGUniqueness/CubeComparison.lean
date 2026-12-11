/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.CylinderMaxPrinciple
public import MathlibExt.GameTheory.MFGUniqueness.Reflection

/-!
# Comparison on a cube: a subsolution lies below the face potentials plus an initial term

Rung V3d (c). Let `Q = ball 0 R` (a cube: the norm on `Fin (n+1) → ℝ` is the sup norm) and
`D = Q × (0, t₁]` with `t₁ ≤ T`. Let `z ≥ 0` be continuous on `ℝᵈ × [0, T]`, pointwise regular in
`D` and a pointwise subsolution of the heat equation there, `∂ₜz ≤ Δz`, and integrable on each of
the `2d` face hyperplanes. Let `I` be any nonnegative solution of the heat equation on `D` that
attains `z(·, 0)` from below at the bottom of the cylinder. Then
`z ≤ I + ∑_{faces} H` on `D`, where `H` runs over `hypPot i R T z` (face `xᵢ = R`) and
`hypPotNeg i R T z` (face `xᵢ = -R`) (`le_initial_add_faces`).

The initial term is abstract here: the intended instance is the whole-space heat convolution of
`z(·, 0)` (rung V3d, next part), which needs only its own initial-value lemma.

The proof applies `nonneg_of_forward_super` to `w = I + ∑ H - z`: inside, `Δw ≤ ∂ₜw` by linearity;
at a lateral boundary point with `xᵢ = ±R` the face term of that face is `≥ z - ε/2`
(`hypPot_face_lower`, `hypPotNeg_face_lower`) and every other term is `≥ 0`; at the bottom `I` does
the same job.
-/

@[expose] public section

open Real Set Filter Topology Metric
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Linearity of `Δ` for pointwise-regular functions -/

/-- `f` is differentiable near `x` and its first partials are differentiable at `x`. -/
def Reg2 (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ ∀ k, DifferentiableAt ℝ (pderiv k f) x

theorem pderiv_add' {f g : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} (k : Fin d)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    pderiv k (fun y => f y + g y) y = pderiv k f y + pderiv k g y := by
  simp [pderiv, fderiv_fun_add hf hg]

theorem pderiv_sum' {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (k : Fin d) (h : ∀ j ∈ s, DifferentiableAt ℝ (f j) y) :
    pderiv k (fun y => ∑ j ∈ s, f j y) y = ∑ j ∈ s, pderiv k (f j) y := by
  simp [pderiv, fderiv_fun_sum h]

/-- The partial `∂ₖ` of an eventually-equal function. -/
lemma pderiv_congr_ev {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (k : Fin d)
    (h : f =ᶠ[𝓝 x] g) : pderiv k f x = pderiv k g x :=
  congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) h.fderiv_eq

theorem Reg2.add {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hf : Reg2 f x) (hg : Reg2 g x) :
    Reg2 (fun y => f y + g y) x ∧
      divergence (grad fun y => f y + g y) x =
        divergence (grad f) x + divergence (grad g) x := by
  have hev : ∀ k, (pderiv k fun y => f y + g y) =ᶠ[𝓝 x]
      fun y => pderiv k f y + pderiv k g y := fun k => by
    filter_upwards [hf.1, hg.1] with y h1 h2 using pderiv_add' k h1 h2
  refine ⟨⟨by filter_upwards [hf.1, hg.1] with y h1 h2 using h1.fun_add h2,
    fun k => ((hf.2 k).fun_add (hg.2 k)).congr_of_eventuallyEq (hev k)⟩, ?_⟩
  unfold divergence grad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_congr_ev k (hev k)]
  exact pderiv_add' k (hf.2 k) (hg.2 k)

theorem Reg2.sub {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hf : Reg2 f x) (hg : Reg2 g x) :
    Reg2 (fun y => f y - g y) x ∧
      divergence (grad fun y => f y - g y) x =
        divergence (grad f) x - divergence (grad g) x := by
  have hev : ∀ k, (pderiv k fun y => f y - g y) =ᶠ[𝓝 x]
      fun y => pderiv k f y - pderiv k g y := fun k => by
    filter_upwards [hf.1, hg.1] with y h1 h2 using pderiv_sub' k h1 h2
  refine ⟨⟨by filter_upwards [hf.1, hg.1] with y h1 h2 using h1.fun_sub h2,
    fun k => ((hf.2 k).fun_sub (hg.2 k)).congr_of_eventuallyEq (hev k)⟩, ?_⟩
  unfold divergence grad
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_congr_ev k (hev k)]
  exact pderiv_sub' k (hf.2 k) (hg.2 k)

theorem Reg2.sum {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (h : ∀ j ∈ s, Reg2 (f j) x) :
    Reg2 (fun y => ∑ j ∈ s, f j y) x ∧
      divergence (grad fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, divergence (grad (f j)) x := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, DifferentiableAt ℝ (f j) y :=
    (eventually_all_finset s).2 fun j hj => (h j hj).1
  have hev : ∀ k, (pderiv k fun y => ∑ j ∈ s, f j y) =ᶠ[𝓝 x]
      fun y => ∑ j ∈ s, pderiv k (f j) y := fun k => by
    filter_upwards [h1] with y hy using pderiv_sum' s k hy
  refine ⟨⟨by filter_upwards [h1] with y hy using DifferentiableAt.fun_sum hy,
    fun k => (DifferentiableAt.fun_sum fun j hj => (h j hj).2 k).congr_of_eventuallyEq
      (hev k)⟩, ?_⟩
  unfold divergence grad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_congr_ev k (hev k)]
  exact pderiv_sum' s k fun j hj => (h j hj).2 k

/-! ### The face terms on the cube -/

variable {n : ℕ}

/-- The `2d` face potentials, indexed by `(i, true)` for the face `xᵢ = R` and `(i, false)` for
`xᵢ = -R`. -/
noncomputable def faceTerm (R T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ) :
    Fin (n + 1) × Bool → (Fin (n + 1) → ℝ) → ℝ → ℝ
  | (i, true) => hypPot i R T z
  | (i, false) => hypPotNeg i R T z

variable {R T : ℝ} {z : (Fin (n + 1) → ℝ) → ℝ → ℝ}

lemma abs_lt_of_mem_ball {x : Fin (n + 1) → ℝ} (hx : x ∈ ball (0 : Fin (n + 1) → ℝ) R)
    (i : Fin (n + 1)) : |x i| < R := by
  rw [mem_ball_zero_iff] at hx
  have := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at this
  linarith

/-- The face integrability hypotheses, all `2d` of them. -/
def AllFacesIntegrable (R T : ℝ) (z : (Fin (n + 1) → ℝ) → ℝ → ℝ) : Prop :=
  ∀ i, FaceIntegrable i R T z ∧ FaceIntegrableNeg i R T z

section FaceTerm

variable (hz : AllFacesIntegrable R T z) {x : Fin (n + 1) → ℝ}
include hz

lemma faceTerm_reg2 (hx : x ∈ ball (0 : Fin (n + 1) → ℝ) R) (t : ℝ) (j : Fin (n + 1) × Bool) :
    Reg2 (fun y => faceTerm R T z j y t) x := by
  have hopen : IsOpen (ball (0 : Fin (n + 1) → ℝ) R) := isOpen_ball
  rcases j with ⟨i, _ | _⟩
  · refine ⟨?_, fun k => hypPotNeg_pderiv_differentiableAt (hz i).2
      (abs_lt.mp (abs_lt_of_mem_ball hx i)).1 t k⟩
    filter_upwards [hopen.mem_nhds hx] with y hy using
      hypPotNeg_differentiableAt (hz i).2 (abs_lt.mp (abs_lt_of_mem_ball hy i)).1 t
  · refine ⟨?_, fun k => hypPot_pderiv_differentiableAt (hz i).1
      (abs_lt.mp (abs_lt_of_mem_ball hx i)).2 t k⟩
    filter_upwards [hopen.mem_nhds hx] with y hy using
      hypPot_differentiableAt (hz i).1 (abs_lt.mp (abs_lt_of_mem_ball hy i)).2 t

lemma faceTerm_hasDerivAt_time (hx : x ∈ ball (0 : Fin (n + 1) → ℝ) R) (t : ℝ)
    (j : Fin (n + 1) × Bool) :
    HasDerivAt (fun t => faceTerm R T z j x t)
      (divergence (grad fun y => faceTerm R T z j y t) x) t := by
  rcases j with ⟨i, _ | _⟩
  · have h := hypPotNeg_differentiableAt_time (hz i).2 (abs_lt.mp (abs_lt_of_mem_ball hx i)).1 t
    show HasDerivAt (fun t => hypPotNeg i R T z x t)
      (divergence (grad fun y => hypPotNeg i R T z y t) x) t
    rw [← hypPotNeg_heat_eq (hz i).2 (abs_lt.mp (abs_lt_of_mem_ball hx i)).1 t]
    exact h.hasDerivAt
  · have h := hypPot_differentiableAt_time (hz i).1 (abs_lt.mp (abs_lt_of_mem_ball hx i)).2 t
    show HasDerivAt (fun t => hypPot i R T z x t)
      (divergence (grad fun y => hypPot i R T z y t) x) t
    rw [← hypPot_heat_eq (hz i).1 (abs_lt.mp (abs_lt_of_mem_ball hx i)).2 t]
    exact h.hasDerivAt

lemma faceTerm_nonneg (hz0 : ∀ y s, 0 ≤ z y s) (hx : x ∈ ball (0 : Fin (n + 1) → ℝ) R) (t : ℝ)
    (j : Fin (n + 1) × Bool) : 0 ≤ faceTerm R T z j x t := by
  rcases j with ⟨i, _ | _⟩
  · exact hypPotNeg_nonneg (hz i).2 (fun y s _ => hz0 y s)
      (abs_lt.mp (abs_lt_of_mem_ball hx i)).1.le t
  · exact hypPot_nonneg (hz i).1 (fun y s _ => hz0 y s)
      (abs_lt.mp (abs_lt_of_mem_ball hx i)).2.le t

lemma faceTerm_continuousOn (j : Fin (n + 1) × Bool) :
    ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => faceTerm R T z j q.1 q.2)
      (ball (0 : Fin (n + 1) → ℝ) R ×ˢ univ) := by
  rcases j with ⟨i, _ | _⟩
  · exact (hypPotNeg_continuousOn (hz i).2).mono fun q hq =>
      (abs_lt.mp (abs_lt_of_mem_ball hq.1 i)).1
  · exact (hypPot_continuousOn (hz i).1).mono fun q hq =>
      (abs_lt.mp (abs_lt_of_mem_ball hq.1 i)).2

end FaceTerm

/-- **Comparison on a cube.** A nonnegative pointwise subsolution `z` of the heat equation lies
below `I + ∑_{faces} H` on `ball 0 R × (0, t₁]`, for any nonnegative heat solution `I` that attains
`z(·, 0)` from below at the bottom. -/
theorem le_initial_add_faces {t₁ : ℝ} {I : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    (hR : 0 < R) (ht1T : t₁ ≤ T)
    (hz0 : ∀ y s, 0 ≤ z y s)
    (hzc : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) (univ ×ˢ Icc 0 T))
    (hzx : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, Reg2 (fun y => z y t) x)
    (hzt : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, DifferentiableAt ℝ (z x) t)
    (hzsub : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁,
      deriv (z x) t ≤ divergence (grad fun y => z y t) x)
    (hz : AllFacesIntegrable R T z)
    (hIc : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => I q.1 q.2)
      (ball (0 : Fin (n + 1) → ℝ) R ×ˢ Ioc 0 t₁))
    (hIx : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, Reg2 (fun y => I y t) x)
    (hIt : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, DifferentiableAt ℝ (I x) t)
    (hIheat : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁,
      deriv (I x) t = divergence (grad fun y => I y t) x)
    (hI0 : ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁, 0 ≤ I x t)
    (hIbot : ∀ x0 ∈ closedBall (0 : Fin (n + 1) → ℝ) R, ∀ ε > 0,
      ∀ᶠ q in 𝓝 (x0, 0), q ∈ ball (0 : Fin (n + 1) → ℝ) R ×ˢ Ioc 0 t₁ →
        z x0 0 - ε ≤ I q.1 q.2) :
    ∀ x ∈ ball (0 : Fin (n + 1) → ℝ) R, ∀ t ∈ Ioc 0 t₁,
      z x t ≤ I x t + ∑ j, faceTerm R T z j x t := by
  set Ω := ball (0 : Fin (n + 1) → ℝ) R with hΩ
  set D := Ω ×ˢ Ioc (0 : ℝ) t₁ with hD
  set w : (Fin (n + 1) → ℝ) → ℝ → ℝ := fun x t => I x t + ∑ j, faceTerm R T z j x t - z x t
    with hw
  have hDsub : ∀ q ∈ D, q ∈ univ ×ˢ Icc 0 T := fun q hq =>
    ⟨mem_univ _, hq.2.1.le, hq.2.2.trans ht1T⟩
  -- regularity and the supersolution inequality for `w`
  have hreg : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, Reg2 (fun y => w y t) x ∧
      divergence (grad fun y => w y t) x =
        divergence (grad fun y => I y t) x +
          ∑ j, divergence (grad fun y => faceTerm R T z j y t) x -
          divergence (grad fun y => z y t) x := by
    intro x hx t ht
    have hS := Reg2.sum Finset.univ (f := fun j y => faceTerm R T z j y t) (x := x)
      fun j _ => faceTerm_reg2 hz hx t j
    have hA := Reg2.add (hIx x hx t ht) hS.1
    have hB := Reg2.sub hA.1 (hzx x hx t ht)
    refine ⟨hB.1, ?_⟩
    rw [hB.2, hA.2, hS.2]
  have htime : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 t₁, HasDerivAt (w x)
      (deriv (I x) t + ∑ j, divergence (grad fun y => faceTerm R T z j y t) x -
        deriv (z x) t) t := by
    intro x hx t ht
    have hS : HasDerivAt (fun t => ∑ j, faceTerm R T z j x t)
        (∑ j, divergence (grad fun y => faceTerm R T z j y t) x) t :=
      HasDerivAt.fun_sum fun j _ => faceTerm_hasDerivAt_time hz hx t j
    exact ((hIt x hx t ht).hasDerivAt.fun_add hS).fun_sub (hzt x hx t ht).hasDerivAt
  -- continuity of `w` on `D`
  have hcont : ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => w q.1 q.2) D := by
    intro q hq
    have h1 : ContinuousWithinAt (fun q : (Fin (n + 1) → ℝ) × ℝ => I q.1 q.2) D q := hIc q hq
    have h2 : ContinuousWithinAt
        (fun q : (Fin (n + 1) → ℝ) × ℝ => ∑ j, faceTerm R T z j q.1 q.2) D q := by
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ((faceTerm_continuousOn hz j) q ⟨hq.1, mem_univ _⟩).mono
        fun p hp => ⟨hp.1, mem_univ _⟩
    have h3 : ContinuousWithinAt (fun q : (Fin (n + 1) → ℝ) × ℝ => z q.1 q.2) D q :=
      (hzc q (hDsub q hq)).mono hDsub
    exact (h1.add h2).sub h3
  -- the boundary condition
  have hzlim : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) T, ∀ ε > 0,
      ∀ᶠ q in 𝓝 p, q ∈ D → z q.1 q.2 < z p.1 p.2 + ε := by
    intro p hp ε hε
    have := (hzc p hp).eventually (Iio_mem_nhds (by linarith : z p.1 p.2 < z p.1 p.2 + ε))
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with q hq hqD using hq (hDsub q hqD)
  have hSnn : ∀ q ∈ D, 0 ≤ ∑ j, faceTerm R T z j q.1 q.2 := fun q hq =>
    Finset.sum_nonneg fun j _ => faceTerm_nonneg hz hz0 hq.1 q.2 j
  have hbdry : ∀ p ∈ closure Ω ×ˢ Icc 0 t₁, p ∉ D → ∀ ε > 0,
      ∀ᶠ q in 𝓝 p, q ∈ D → -ε ≤ w q.1 q.2 := by
    rintro ⟨x0, t0⟩ ⟨hx0, ht0⟩ hpD ε hε
    have hx0c : x0 ∈ closedBall (0 : Fin (n + 1) → ℝ) R := closure_ball_subset_closedBall hx0
    have hpS : ((x0, t0) : (Fin (n + 1) → ℝ) × ℝ) ∈ univ ×ˢ Icc 0 T :=
      ⟨mem_univ _, ht0.1, ht0.2.trans ht1T⟩
    have hz' := hzlim _ hpS (ε / 2) (by positivity)
    rcases eq_or_lt_of_le ht0.1 with h0 | hpos
    · -- bottom
      subst h0
      filter_upwards [hIbot x0 hx0c (ε / 2) (by positivity), hz'] with q hI hzq hqD
      have := hSnn q hqD
      simp only [hw]
      linarith [hI hqD, hzq hqD]
    · -- lateral: some coordinate of `x0` is `±R`
      have hx0nb : x0 ∉ Ω := fun h => hpD ⟨h, hpos, ht0.2⟩
      have hle : ∀ j, |x0 j| ≤ R := fun j => by
        rw [mem_closedBall_zero_iff] at hx0c
        have := norm_le_pi_norm x0 j
        rw [Real.norm_eq_abs] at this
        linarith
      obtain ⟨i, hi⟩ : ∃ i, R ≤ |x0 i| := by
        by_contra hcon
        push Not at hcon
        apply hx0nb
        rw [hΩ, mem_ball_zero_iff, pi_norm_lt_iff hR]
        exact fun j => by rw [Real.norm_eq_abs]; exact hcon j
      have hiR : |x0 i| = R := le_antisymm (hle i) hi
      set p0 : (Fin n → ℝ) × ℝ := (Fin.removeNth i x0, t0) with hp0
      have hφ : Continuous fun p : (Fin n → ℝ) × ℝ => (faceY i R p, p.2) :=
        ((continuous_faceY i R).prodMk continuous_snd)
      rcases abs_eq (hR.le) |>.mp hiR with hpl | hmi
      · -- face `xᵢ = R`
        have hY : faceY i R p0 = x0 := by
          rw [hp0, faceY, ← hpl, Fin.insertNth_self_removeNth]
        have hcf : ContinuousWithinAt (fun p => z (faceY i R p) p.2) (univ ×ˢ Icc 0 T) p0 := by
          have := (ContinuousOn.comp (s := univ ×ˢ Icc (0 : ℝ) T) hzc hφ.continuousOn fun p hp => ⟨mem_univ _, hp.2⟩) p0
            ⟨mem_univ _, ht0.1, ht0.2.trans ht1T⟩
          exact this
        have hF := hypPot_face_lower (hz i).1 (fun y s _ => hz0 y s) hpos hcf
          (by positivity : 0 < ε / 2)
        rw [hY] at hF
        have hF' : ∀ᶠ q in 𝓝 ((x0, t0) : (Fin (n + 1) → ℝ) × ℝ), q.1 i < R → q.2 ≤ T →
            z x0 t0 - ε / 2 ≤ hypPot i R T z q.1 q.2 := hF
        have hz'' : ∀ᶠ q in 𝓝 ((x0, t0) : (Fin (n + 1) → ℝ) × ℝ), q ∈ D →
            z q.1 q.2 < z x0 t0 + ε / 2 := hz'
        filter_upwards [hF', hz''] with q hFq hzq hqD
        have hqi : q.1 i < R := (abs_lt.mp (abs_lt_of_mem_ball hqD.1 i)).2
        have hF1 := hFq hqi (hqD.2.2.trans ht1T)
        have hsingle : faceTerm R T z (i, true) q.1 q.2 ≤ ∑ j, faceTerm R T z j q.1 q.2 :=
          Finset.single_le_sum (fun j _ => faceTerm_nonneg hz hz0 hqD.1 q.2 j)
            (Finset.mem_univ _)
        have hI := hI0 q.1 hqD.1 q.2 hqD.2
        have hft : faceTerm R T z (i, true) q.1 q.2 = hypPot i R T z q.1 q.2 := rfl
        simp only [hw]
        linarith [hzq hqD]
      · -- face `xᵢ = -R`
        have hY : faceY i (-R) p0 = x0 := by
          rw [hp0, faceY, ← hmi, Fin.insertNth_self_removeNth]
        have hφ' : Continuous fun p : (Fin n → ℝ) × ℝ => (faceY i (-R) p, p.2) :=
          ((continuous_faceY i (-R)).prodMk continuous_snd)
        have hcf : ContinuousWithinAt (fun p => z (faceY i (-R) p) p.2)
            (univ ×ˢ Icc 0 T) p0 := by
          have := (ContinuousOn.comp (s := univ ×ˢ Icc (0 : ℝ) T) hzc hφ'.continuousOn fun p hp => ⟨mem_univ _, hp.2⟩) p0
            ⟨mem_univ _, ht0.1, ht0.2.trans ht1T⟩
          exact this
        have hF := hypPotNeg_face_lower (hz i).2 (fun y s _ => hz0 y s) hpos hcf
          (by positivity : 0 < ε / 2)
        rw [hY] at hF
        have hF' : ∀ᶠ q in 𝓝 ((x0, t0) : (Fin (n + 1) → ℝ) × ℝ), -R < q.1 i → q.2 ≤ T →
            z x0 t0 - ε / 2 ≤ hypPotNeg i R T z q.1 q.2 := hF
        have hz'' : ∀ᶠ q in 𝓝 ((x0, t0) : (Fin (n + 1) → ℝ) × ℝ), q ∈ D →
            z q.1 q.2 < z x0 t0 + ε / 2 := hz'
        filter_upwards [hF', hz''] with q hFq hzq hqD
        have hqi : -R < q.1 i := (abs_lt.mp (abs_lt_of_mem_ball hqD.1 i)).1
        have hF1 := hFq hqi (hqD.2.2.trans ht1T)
        have hsingle : faceTerm R T z (i, false) q.1 q.2 ≤ ∑ j, faceTerm R T z j q.1 q.2 :=
          Finset.single_le_sum (fun j _ => faceTerm_nonneg hz hz0 hqD.1 q.2 j)
            (Finset.mem_univ _)
        have hI := hI0 q.1 hqD.1 q.2 hqD.2
        have hft : faceTerm R T z (i, false) q.1 q.2 = hypPotNeg i R T z q.1 q.2 := rfl
        simp only [hw]
        linarith [hzq hqD]
  have hmain := nonneg_of_forward_super (w := w) (t₁ := t₁) isOpen_ball isBounded_ball hcont
    (fun x hx t ht => (hreg x hx t ht).1.1.self_of_nhds)
    (fun x hx t ht k => (hreg x hx t ht).1.2 k)
    (fun x hx t ht => (htime x hx t ht).differentiableAt)
    (fun x hx t ht => by
      rw [(htime x hx t ht).deriv, (hreg x hx t ht).2, hIheat x hx t ht]
      linarith [hzsub x hx t ht])
    hbdry
  intro x hx t ht
  have := hmain x hx t ht
  simp only [hw] at this
  linarith

end MathlibExt.GameTheory.MFGUniqueness
