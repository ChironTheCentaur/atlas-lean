/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvJoin
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedMoment

/-!
# Rotation Invariance of the 3D Ising Moments along Every Sequence of Scales

`fieldMoment 3 n k A t = ⟨∏_{i<k} Φ_n^{A i}(t i)⟩_{β_c}` is the lattice test moment at scale `n` of
the critical nearest-neighbour Ising model on `ℤ³`. For an orthogonal matrix `O` and continuous
box-supported tests `t i` whose supports are pairwise at positive distance:

* `tendsto_fieldMoment_rot_sub`: **the rotation defect tends to `0` as `n → ∞`, along all scales**,
  with no subsequence and no convergence assumption;
* `tendsto_fieldMoment_rot_of_tendsto`: **along every `φ → ∞` for which the moment of `t` converges,
  the moment of the rotated tests converges to the same limit**;
* `frequently_fieldMoment_separated_ge`: the first statement is not `0 - 0 → 0`: for two explicit
  separated tests the moment is at least `8^{-3}` at infinitely many scales.

The proof applies `momentRotInv_ising3_holds` inside an arbitrary sequence of scales
(`exists_momentScales_comp`). Not proved: that the moments converge along all scales, that different
sequences have the same limit, and the lower bound `8^{-3}` at every large scale. The condition on
the supports is removed in `ContactRotInv`.

Following Qiu's proof (credit: Z. Qiu, arXiv:2612.26587).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open Filter Topology
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.AngularInduction

/-- **The rotation defect of the critical 3D Ising moments vanishes along all scales.** -/
theorem tendsto_fieldMoment_rot_sub {k : ℕ} {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O)
    {A A' : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) (hA' : ∀ i, 1 ≤ A' i)
    {t : Fin k → (Fin 3 → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    (hsep : ∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y')
    (hs : ∀ i, SupportedIn (A i : ℝ) (t i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) :
    Tendsto (fun n => fieldMoment 3 n k A' (fun i z => t i (O.transpose.mulVec z)) -
      fieldMoment 3 n k A t) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  obtain ⟨s, θ, -, hθ⟩ := exists_momentScales_comp two_lt_three hψ
  let := s
  have hc : ∀ i, Continuous fun z => t i (O.transpose.mulVec z) := fun i =>
    (ht i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have h := (tendsto_isingMoment two_lt_three hc hA').sub (tendsto_isingMoment two_lt_three ht hA)
  rw [momentRotInv_ising3_holds k O hO A A' hA hA' t ht hsep hs hs', sub_self] at h
  exact ⟨θ, h.congr fun n => by rw [← hθ n]; rfl⟩

/-- **Rotation invariance along every sequence of scales on which the moment converges.** Let
`φ → ∞` be any sequence of scales, `O` orthogonal, and `t` continuous tests supported in boxes, with
supports pairwise at positive distance. If the moments of `t` along `φ` converge to `L`, so do the
moments of the rotated tests. -/
theorem tendsto_fieldMoment_rot_of_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {k : ℕ}
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O)
    {A A' : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) (hA' : ∀ i, 1 ≤ A' i)
    {t : Fin k → (Fin 3 → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    (hsep : ∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y')
    (hs : ∀ i, SupportedIn (A i : ℝ) (t i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) {L : ℝ}
    (hL : Tendsto (fun n => fieldMoment 3 (φ n) k A t) atTop (𝓝 L)) :
    Tendsto (fun n => fieldMoment 3 (φ n) k A' fun i z => t i (O.transpose.mulVec z)) atTop
      (𝓝 L) := by
  have h := ((tendsto_fieldMoment_rot_sub hO hA hA' ht hsep hs hs').comp hφ).add hL
  rw [zero_add] at h
  exact h.congr fun n => sub_add_cancel _ _

/-- **The moments do not tend to zero on separated tests**: for the continuous tests `innerTest` and
`annulusTest`, with supports at distance at least `1/4`, the two-point moment is at least `8^{-3}`
at infinitely many scales. -/
theorem frequently_fieldMoment_separated_ge :
    ∃ᶠ n in atTop,
      (1 / 8 : ℝ) ^ 3 ≤ fieldMoment 3 n 2 (fun _ => 6) ![innerTest 3, annulusTest 3] :=
  frequently_atTop.mpr fun N => by
    obtain ⟨n, hn, hs⟩ := exists_spreadScale (d := 3) (by norm_num) N
    exact ⟨n, hn.le, fieldMoment_separated_ge two_lt_three (by omega) hs (by norm_num)
      (by norm_num)⟩

end StatMech.Ising.Scaling.Law.TwoSep
