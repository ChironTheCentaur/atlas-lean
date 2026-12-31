/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Data.Set.Piecewise
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Gluing smooth maps whose jets agree on a frontier

Let `s` be any set in a real normed space. If `F` is `C^∞` on an open set containing the closure
of `s`, `H` is `C^∞` on an open set containing the closure of `sᶜ`, and every iterated derivative
of `F` equals that of `H` at every point of `frontier s`, then `s.piecewise F H` is `C^∞`.

The special case used for boundary determination is `s = closedBall c R`, whose frontier is the
sphere `sphere c R`: two smooth maps whose full jets agree on the sphere glue to a smooth map.

Agreement of the jets to every order is needed: `0` on `x ≤ 0` and `x ^ (N + 1)` on `x > 0`
have equal jets to order `N` at `0` and glue to a map that is not `C^(N+1)`.

Proof: on a neighbourhood of a frontier point the glued map is `H + s.indicator (F - H)`, and
`F - H` is flat on the frontier. The indicator of a flat smooth map is differentiable with
derivative the indicator of the derivative (at a frontier point both sides vanish to first
order); induction on the order gives `C^n` for every `n`.
-/

public section

open Set Filter Asymptotics
open scoped Topology ContDiff

namespace MathlibExt.Analysis.Calculus.FlatGlue

universe u v

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem eq_zero_of_iteratedFDeriv_zero {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {φ : E → G'} {x : E} (h : iteratedFDeriv ℝ 0 φ x = 0) : φ x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), h, norm_zero]

/-- At a point where `φ` and its derivative vanish, the indicator of `φ` has derivative `0`. -/
theorem hasFDerivAt_indicator_zero {s : Set E} {φ : E → G} {x : E}
    (hφ : HasFDerivAt φ (0 : E →L[ℝ] G) x) (h0 : φ x = 0) :
    HasFDerivAt (s.indicator φ) (0 : E →L[ℝ] G) x := by
  have hlo := hφ.isLittleO
  have hbig : (fun y => s.indicator φ y - s.indicator φ x - (0 : E →L[ℝ] G) (y - x)) =O[𝓝 x]
      (fun y => φ y - φ x - (0 : E →L[ℝ] G) (y - x)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    have hx : s.indicator φ x = 0 := by
      by_cases hxs : x ∈ s
      · simp [indicator_of_mem hxs, h0]
      · simp [indicator_of_notMem hxs]
    simpa [hx, h0] using norm_indicator_le_norm_self (s := s) (f := φ) (a := y)
  exact .of_isLittleO (hbig.trans_isLittleO hlo)

/-- The indicator of a map that is differentiable on an open set `W` and vanishes to first order
on `frontier s ∩ W` is differentiable on `W`, with derivative the indicator of the derivative. -/
theorem hasFDerivAt_indicator {s W : Set E} {φ : E → G} (hW : IsOpen W)
    (hφ : DifferentiableOn ℝ φ W) (h0 : ∀ x ∈ frontier s ∩ W, φ x = 0)
    (h1 : ∀ x ∈ frontier s ∩ W, fderiv ℝ φ x = 0) {x : E} (hx : x ∈ W) :
    HasFDerivAt (s.indicator φ) (s.indicator (fderiv ℝ φ) x) x := by
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiableAt (hW.mem_nhds hx)).hasFDerivAt
  by_cases hint : x ∈ interior s
  · have hxs : x ∈ s := interior_subset hint
    rw [indicator_of_mem hxs]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hint] with y hy
    exact indicator_of_mem (interior_subset hy) φ
  by_cases hcl : x ∈ closure s
  · have hfr : x ∈ frontier s ∩ W := ⟨⟨hcl, hint⟩, hx⟩
    have hval : s.indicator (fderiv ℝ φ) x = 0 := by
      by_cases hxs : x ∈ s
      · simp [indicator_of_mem hxs, h1 x hfr]
      · simp [indicator_of_notMem hxs]
    rw [hval]
    exact hasFDerivAt_indicator_zero (h1 x hfr ▸ hd) (h0 x hfr)
  · have hxs : x ∉ s := fun h => hcl (subset_closure h)
    rw [indicator_of_notMem hxs]
    refine (hasFDerivAt_const (0 : G) x).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) φ

/-- A map that is `C^∞` on an open set `W` and flat (all iterated derivatives vanish) on
`frontier s ∩ W` has a `C^n` indicator on `W`, for every finite `n`. The codomain lives in
`Type (max u v)` so that the induction can pass to `fderiv`; see `contDiffOn_indicator_of_flat`
for any universe. -/
theorem contDiffOn_indicator_nat {s W : Set E} (hW : IsOpen W) (n : ℕ) :
    ∀ {G' : Type (max u v)} [NormedAddCommGroup G'] [NormedSpace ℝ G'] (φ : E → G'),
      ContDiffOn ℝ ∞ φ W →
      (∀ m : ℕ, ∀ x ∈ frontier s ∩ W, iteratedFDeriv ℝ m φ x = 0) →
      ContDiffOn ℝ n (s.indicator φ) W := by
  induction n with
  | zero =>
    intro G' _ _ φ hφ hflat
    refine contDiffOn_zero.2 fun x hx => ?_
    have hdiff := hφ.differentiableOn (by simp)
    refine ((hasFDerivAt_indicator hW hdiff (fun y hy => ?_) (fun y hy => ?_)
      hx).continuousAt).continuousWithinAt
    · exact eq_zero_of_iteratedFDeriv_zero (hflat 0 y hy)
    · have h := hflat 1 y hy
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv (n := 0), norm_eq_zero] at h
      exact eq_zero_of_iteratedFDeriv_zero h
  | succ n ih =>
    intro G' _ _ φ hφ hflat
    have hdiff := hφ.differentiableOn (by simp)
    have hval : ∀ y ∈ frontier s ∩ W, φ y = 0 := fun y hy =>
      eq_zero_of_iteratedFDeriv_zero (hflat 0 y hy)
    have hflat' : ∀ m : ℕ, ∀ y ∈ frontier s ∩ W, iteratedFDeriv ℝ m (fderiv ℝ φ) y = 0 := by
      intro m y hy
      rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, norm_eq_zero]
      exact hflat (m + 1) y hy
    have hder : ∀ y ∈ frontier s ∩ W, fderiv ℝ φ y = 0 := fun y hy =>
      eq_zero_of_iteratedFDeriv_zero (hflat' 0 y hy)
    have hD : ∀ y ∈ W, HasFDerivAt (s.indicator φ) (s.indicator (fderiv ℝ φ) y) y :=
      fun y hy => hasFDerivAt_indicator hW hdiff hval hder hy
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hW]
    refine ⟨fun y hy => (hD y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hφ' : ContDiffOn ℝ ∞ (fderiv ℝ φ) W := hφ.fderiv_of_isOpen hW (by simp)
    exact (ih (fderiv ℝ φ) hφ' hflat').congr fun y hy => (hD y hy).fderiv

/-- The indicator of a flat `C^∞` map is `C^∞` on the open set where it is smooth. -/
theorem contDiffOn_indicator_of_flat {s W : Set E} {φ : E → G} (hW : IsOpen W)
    (hφ : ContDiffOn ℝ ∞ φ W)
    (hflat : ∀ m : ℕ, ∀ x ∈ frontier s ∩ W, iteratedFDeriv ℝ m φ x = 0) :
    ContDiffOn ℝ ∞ (s.indicator φ) W := by
  -- Lift the codomain to `Type (max u v)`, where the induction runs.
  let e : ULift.{u} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  have hψ : ContDiffOn ℝ ∞ (e.symm ∘ φ) W :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hφ
  have hflatψ : ∀ m : ℕ, ∀ x ∈ frontier s ∩ W, iteratedFDeriv ℝ m (e.symm ∘ φ) x = 0 := by
    intro m x hx
    rw [← norm_eq_zero, e.symm.norm_iteratedFDeriv_comp_left, hflat m x hx, norm_zero]
  have hind : ContDiffOn ℝ ∞ (s.indicator (e.symm ∘ φ)) W :=
    contDiffOn_infty.2 fun n => contDiffOn_indicator_nat hW n _ hψ hflatψ
  have heq : s.indicator φ = e ∘ s.indicator (e.symm ∘ φ) := by
    funext x
    by_cases hx : x ∈ s
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [heq]
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hind

/-- **Gluing across a frontier.** If `F` is `C^∞` on an open `U ⊇ closure s`, `H` is `C^∞` on an
open `V ⊇ closure sᶜ`, and all iterated derivatives of `F` and `H` agree at every point of
`frontier s`, then the piecewise map `s.piecewise F H` (equal to `F` on `s`, to `H` off `s`) is
`C^∞` on the whole space. -/
theorem contDiff_piecewise_of_jets_eq_on_frontier {s U V : Set E} [DecidablePred (· ∈ s)]
    {F H : E → G}
    (hU : IsOpen U) (hV : IsOpen V) (hsU : closure s ⊆ U) (hsV : closure sᶜ ⊆ V)
    (hF : ContDiffOn ℝ ∞ F U) (hH : ContDiffOn ℝ ∞ H V)
    (hjet : ∀ n : ℕ, ∀ x ∈ frontier s, iteratedFDeriv ℝ n F x = iteratedFDeriv ℝ n H x) :
    ContDiff ℝ ∞ (s.piecewise F H) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hint : x ∈ interior s
  · refine (hF.contDiffAt (hU.mem_nhds (hsU (interior_subset_closure hint)))).congr_of_eventuallyEq
      ?_
    filter_upwards [isOpen_interior.mem_nhds hint] with y hy
    exact piecewise_eq_of_mem s F H (interior_subset hy)
  by_cases hcl : x ∈ closure s
  · -- `x` is a frontier point: near it, the glued map is `H + s.indicator (F - H)`.
    have hfr : x ∈ frontier s := ⟨hcl, hint⟩
    have hxV : x ∈ V := hsV (by rw [closure_compl]; exact hint)
    set W := U ∩ V
    have hW : IsOpen W := hU.inter hV
    have hxW : x ∈ W := ⟨hsU hcl, hxV⟩
    have hD : ContDiffOn ℝ ∞ (F - H) W :=
      ContDiffOn.sub (hF.mono inter_subset_left) (hH.mono inter_subset_right)
    have hflat : ∀ m : ℕ, ∀ y ∈ frontier s ∩ W, iteratedFDeriv ℝ m (F - H) y = 0 := by
      intro m y hy
      have hFy : ContDiffAt ℝ ∞ F y := hF.contDiffAt (hU.mem_nhds hy.2.1)
      have hHy : ContDiffAt ℝ ∞ H y := hH.contDiffAt (hV.mem_nhds hy.2.2)
      rw [iteratedFDeriv_sub_apply (hFy.of_le (by exact_mod_cast le_top))
          (hHy.of_le (by exact_mod_cast le_top)), hjet m y hy.1, sub_self]
    have hsum : ContDiffAt ℝ ∞ (fun y => H y + s.indicator (F - H) y) x :=
      ContDiffAt.add (hH.contDiffAt (hV.mem_nhds hxV))
        ((contDiffOn_indicator_of_flat hW hD hflat).contDiffAt (hW.mem_nhds hxW))
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    by_cases hys : y ∈ s
    · dsimp only
      rw [piecewise_eq_of_mem s F H hys, indicator_of_mem hys, Pi.sub_apply, add_sub_cancel]
    · dsimp only
      rw [piecewise_eq_of_notMem s F H hys, indicator_of_notMem hys, add_zero]
  · have hxV : x ∈ V := hsV (subset_closure fun h => hcl (subset_closure h))
    refine (hH.contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    exact piecewise_eq_of_notMem s F H (fun h => hy (subset_closure h))

/-- **Gluing across a sphere.** Two maps, `F` smooth on an open set containing the closed ball
`closedBall c R` and `H` smooth on an open set containing the complement of the open ball
`ball c R`, whose iterated derivatives of every order agree at every point of `sphere c R`,
glue to a `C^∞` map: `F` on the closed ball, `H` outside it. -/
theorem contDiff_glue_closedBall {c : E} {R : ℝ} (hR : R ≠ 0) {U V : Set E} {F H : E → G}
    (hU : IsOpen U) (hV : IsOpen V) (hBU : Metric.closedBall c R ⊆ U)
    (hBV : (Metric.ball c R)ᶜ ⊆ V) (hF : ContDiffOn ℝ ∞ F U) (hH : ContDiffOn ℝ ∞ H V)
    (hjet : ∀ n : ℕ, ∀ x ∈ Metric.sphere c R,
      iteratedFDeriv ℝ n F x = iteratedFDeriv ℝ n H x) :
    ContDiff ℝ ∞ (fun x => if dist x c ≤ R then F x else H x) := by
  classical
  have hpw : (fun x => if dist x c ≤ R then F x else H x) =
      (Metric.closedBall c R).piecewise F H := by
    funext x; simp [Set.piecewise, Metric.mem_closedBall]
  rw [hpw]
  refine contDiff_piecewise_of_jets_eq_on_frontier hU hV ?_ ?_ hF hH ?_
  · rw [Metric.closure_closedBall]; exact hBU
  · rw [closure_compl, interior_closedBall c hR]; exact hBV
  · rw [frontier_closedBall c hR]; exact hjet

/-- **Gluing across the sphere `‖z‖ = R`**, in the shape used by boundary determination:
`f` smooth on an open set containing `closedBall 0 R`, `h` smooth everywhere, equal jets on
`‖z‖ = R`. No sign condition on `R` is needed. -/
theorem contDiff_glue_norm_le {R : ℝ} {U : Set E} {f h : E → G} (hU : IsOpen U)
    (hBU : Metric.closedBall (0 : E) R ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiff ℝ ∞ h)
    (hjet : ∀ k : ℕ, ∀ z : E, ‖z‖ = R → iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k h z) :
    ContDiff ℝ ∞ (fun z => if ‖z‖ ≤ R then f z else h z) := by
  classical
  have hpw : (fun z => if ‖z‖ ≤ R then f z else h z) =
      (Metric.closedBall (0 : E) R).piecewise f h := by
    funext z; simp [Set.piecewise, Metric.mem_closedBall]
  rw [hpw]
  refine contDiff_piecewise_of_jets_eq_on_frontier hU isOpen_univ ?_ (subset_univ _) hf
    hh.contDiffOn fun k z hz => hjet k z ?_
  · rw [Metric.isClosed_closedBall.closure_eq]; exact hBU
  · obtain ⟨hcl, hint⟩ := hz
    rw [Metric.isClosed_closedBall.closure_eq, Metric.mem_closedBall, dist_zero_right] at hcl
    have hnb : ¬ ‖z‖ < R := fun hlt => hint <|
      Metric.isOpen_ball.subset_interior_iff.2 Metric.ball_subset_closedBall (by simpa using hlt)
    exact le_antisymm hcl (not_lt.1 hnb)

end MathlibExt.Analysis.Calculus.FlatGlue
