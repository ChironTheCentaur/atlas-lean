/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContactLimit
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSShift
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RotInvAllScales

/-!
# Rotation Invariance of the 3D Ising Moments for All Tests

`fieldMoment 3 n k A t = ⟨∏_{i<k} Φ_n^{A i}(t i)⟩_{β_c}` is the lattice test moment at scale `n` of
the critical nearest-neighbour Ising model on `ℤ³`. For an orthogonal matrix `O`, with **no
condition on the supports** of the tests (they may touch, overlap or coincide):

* `tendsto_fieldMoment_rot_sub_all`: the rotation defect tends to `0` along all scales;
* `tendsto_fieldMoment_rot_all_of_tendsto`: along every `φ → ∞` for which the moment of `t`
  converges, the moment of the rotated tests converges to the same limit;
* `tendsto_confSum_rot_sub`: the same for the `k`-point function paired with any continuous
  compactly supported function of the `k` points jointly;
* `isingMoment_rot_all`: the limit moments along any `MomentScales 3` are rotation invariant.

The separated case is `tendsto_fieldMoment_rot_sub`. The step to all tests is `asympInv_of_sep`: any
mass of the limit moment measures on coinciding points factorizes, by the inequalities of Newman and
Griffiths, into a translation invariant pair part, hence a multiple of Lebesgue measure, and a
moment measure of lower order.

Rotation invariance for touching supports is part of Qiu's theorem (credit: Z. Qiu,
arXiv:2612.26587), proved there by a different contact argument. For the separated case Qiu credits
the induction over even orders, with two labels in the middle of a time ordering, to C.-M. Chang,
R. Liu, W.-J. Ma and F. Xu (Hexagon preprint 2612.02172, Sec. 3.2).
-/

@[expose] public section

-- `[MomentScales 3]` is a parameter; a global instance would fix one sequence of scales.
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Contact

open MeasureTheory Filter Topology
open StatMech.Lattice StatMech.Ising
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law.TwoSep
open StatMech.Ising.Scaling.AngularInduction (two_lt_three)

variable {d : ℕ}

/-! ## Smeared moments as lattice moments -/

lemma fieldMoment_eq_critE (n k : ℕ) (A : Fin k → ℕ) (t : Fin k → (Fin d → ℝ) → ℝ) :
    fieldMoment d n k A t = critE d (∏ i, fld (A i) n (t i)) := by
  rw [critE_apply, fieldMoment]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ContinuousMap.prod_apply, fld_apply]

/-- The product test paired with the `k`-point function is the lattice test moment. -/
theorem confSum_eq_fieldMoment {n k : ℕ} (hn : 1 ≤ n) {A : Fin k → ℕ}
    {t : Fin k → (Fin d → ℝ) → ℝ} (hs : ∀ i, SupportedIn (A i : ℝ) (t i)) :
    confSum n (fun z => ∏ i, t i (z i)) = fieldMoment d n k A t := by
  have hA : ∀ i, A i ≤ ∑ j, A j := fun i =>
    Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [fieldMoment_box_indep hn hA hs, fieldMoment_eq_critE,
    confSum_prod (A := ∑ j, A j) hn fun i => (hs i).mono (by exact_mod_cast hA i)]

/-- Relabelling the points. -/
lemma confSum_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {n A : ℕ} (hn : 1 ≤ n) (e : κ ≃ ι)
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ c, SupportedIn (A : ℝ) (g c)) :
    confSum n (fun z => ∏ c, g c (z c)) = confSum n fun z => ∏ i, g (e i) (z i) := by
  rw [confSum_prod hn hg, confSum_prod (f := fun i => g (e i)) hn fun i => hg (e i)]
  exact congrArg _ (Equiv.prod_comp e fun c => fld A n (g c)).symm

/-! ## Translations -/

/-- **Translations leave all smeared moments asymptotically invariant.** -/
theorem asympInv_translate (hd : 2 < d) {k : ℕ} (y : Fin d → ℝ)
    {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ c, IsBump (g c)) :
    AsympInv (Homeomorph.addLeft y) g := by
  obtain ⟨A, hA1, hA⟩ := exists_supportedIn fun c => (hg c).supp
  obtain ⟨A', hA1', hA'⟩ := exists_supportedIn fun c =>
    ((hg c).comp_homeo (Homeomorph.addLeft y)).supp
  have e : ∀ c, (fun z => g c (Homeomorph.addLeft y z)) = fun z => g c (z - -y) := fun c => by
    funext z; rw [Homeomorph.coe_addLeft, sub_neg_eq_add, add_comm]
  have key : Tendsto (fun n => fieldMoment d n k (fun _ => A') (fun c z => g c (z - -y)) -
      fieldMoment d n k (fun _ => A) g) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
    obtain ⟨s, θ, -, hθ⟩ := exists_momentScales_comp hd hψ
    let := s
    have hc : ∀ c, Continuous fun z => g c (z - -y) := fun c =>
      (hg c).cont.comp (continuous_id.sub continuous_const)
    have h := (tendsto_isingMoment hd hc fun _ => hA1').sub
      (tendsto_isingMoment hd (fun c => (hg c).cont) fun _ => hA1)
    rw [(isMomentLimit_isingMoment hd).translate_box hd (tendsto_isingSubseq hd) (fun _ => A)
      (fun _ => A') (fun _ => hA1) (fun _ => hA1') g (fun c => (hg c).cont) hA (-y)
      (fun c => by rw [← e c]; exact hA' c), sub_self] at h
    exact ⟨θ, h.congr fun n => by rw [← hθ n]; rfl⟩
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e' : (fun c z => g c (z - -y)) = fun c z => g c (Homeomorph.addLeft y z) :=
    funext fun c => (e c).symm
  rw [e', ← confSum_eq_fieldMoment (A := fun _ => A') hn hA',
    ← confSum_eq_fieldMoment (A := fun _ => A) hn hA]

/-! ## Rotations -/

/-- `y ↦ Oᵀ y` as a homeomorphism. -/
noncomputable def rotHomeo {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := O.transpose.mulVec
  invFun := O.mulVec
  left_inv := hO.mulVec_mulVec_transpose
  right_inv := hO.mulVec_transpose_mulVec
  continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
  continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id

lemma rotHomeo_apply {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (y : Fin d → ℝ) :
    rotHomeo hO y = O.transpose.mulVec y := rfl

/-- The separated theorem, for any finite set of slots. -/
theorem asympInv_rot_of_separated {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) {ι : Type}
    [Fintype ι] {g : ι → (Fin 3 → ℝ) → ℝ} (hg : ∀ c, IsBump (g c))
    (hsep : ∃ δ > 0, ∀ c c', c ≠ c' → ∀ y y', g c y ≠ 0 → g c' y' ≠ 0 → δ ≤ dist y y') :
    AsympInv (rotHomeo hO) g := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨A, hA1, hA⟩ := exists_supportedIn fun c => (hg c).supp
  obtain ⟨A', hA1', hA'⟩ := exists_supportedIn fun c => ((hg c).comp_homeo (rotHomeo hO)).supp
  obtain ⟨δ, hδ, hsep⟩ := hsep
  have key := tendsto_fieldMoment_rot_sub hO (A := fun _ => A) (A' := fun _ => A')
    (fun _ => hA1) (fun _ => hA1') (t := fun i => g (e i)) (fun i => (hg _).cont)
    ⟨δ, hδ, fun i i' hi => hsep _ _ (e.injective.ne hi)⟩ (fun i => hA _) fun i => hA' _
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [confSum_reindex hn e hA, confSum_reindex (g := fun c y => g c (rotHomeo hO y)) hn e hA',
    confSum_eq_fieldMoment (A := fun _ => A) hn fun i => hA _,
    confSum_eq_fieldMoment (A := fun _ => A') (t := fun i y => g (e i) (rotHomeo hO y)) hn
      fun i => hA' _]
  rfl

/-- **Rotation invariance of the `k`-point functions, coinciding points included.** For every
continuous compactly supported function `F` of `k` points of `ℝ³`, the pairing of the critical
`k`-point function at scale `n` with `F ∘ Oᵀ` and with `F` have the same limits: their difference
tends to `0` along all scales. -/
theorem tendsto_confSum_rot_sub {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) {k : ℕ}
    {F : (Fin k → Fin 3 → ℝ) → ℝ} (hF : Continuous F) (hs : HasCompactSupport F) :
    Tendsto (fun n => confSum n (fun z => F fun i => O.transpose.mulVec (z i)) - confSum n F)
      atTop (𝓝 0) :=
  asympInv_of_sep two_lt_three (r := rotHomeo hO) hO.transpose.measurePreserving_mulVec
    (fun y _ hg => asympInv_translate two_lt_three y hg)
    (fun _ _ _ hg hsep => asympInv_rot_of_separated hO hg hsep) hF hs

lemma hasCompactSupport_of_supportedIn {A : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : SupportedIn A f) :
    HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := -A)
    (b := A)) fun y hy => ?_
  by_contra h
  exact hy fun i _ => abs_le.mp (hf y h i)

/-- **The rotation defect of the critical 3D Ising moments vanishes along all scales, for all
tests.** The tests are continuous and supported in the boxes; their supports may overlap. -/
theorem tendsto_fieldMoment_rot_sub_all {k : ℕ} {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O)
    {A A' : Fin k → ℕ} {t : Fin k → (Fin 3 → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    (hs : ∀ i, SupportedIn (A i : ℝ) (t i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) :
    Tendsto (fun n => fieldMoment 3 n k A' (fun i z => t i (O.transpose.mulVec z)) -
      fieldMoment 3 n k A t) atTop (𝓝 0) := by
  refine (tendsto_confSum_rot_sub hO (continuous_prodTest ht)
    (hasCompactSupport_prod fun i => hasCompactSupport_of_supportedIn (hs i))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← confSum_eq_fieldMoment hn hs, ← confSum_eq_fieldMoment hn hs']

/-- **Rotation invariance of every limit of the moments, for all tests.** Let `φ → ∞` be any
sequence of scales along which the moments of the continuous, box-supported tests `t` converge to
`L`. Then so do the moments of the rotated tests. No condition on the supports. -/
theorem tendsto_fieldMoment_rot_all_of_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {k : ℕ}
    {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : IsOrth O) {A A' : Fin k → ℕ}
    {t : Fin k → (Fin 3 → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    (hs : ∀ i, SupportedIn (A i : ℝ) (t i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) {L : ℝ}
    (hL : Tendsto (fun n => fieldMoment 3 (φ n) k A t) atTop (𝓝 L)) :
    Tendsto (fun n => fieldMoment 3 (φ n) k A' fun i z => t i (O.transpose.mulVec z)) atTop
      (𝓝 L) := by
  have h := ((tendsto_fieldMoment_rot_sub_all hO ht hs hs').comp hφ).add hL
  rw [zero_add] at h
  exact h.congr fun n => sub_add_cancel _ _

/-- The limit moments along any convergent sequence of scales are rotation invariant, for all
continuous box-supported tests. -/
theorem isingMoment_rot_all [MomentScales 3] {k : ℕ} {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : IsOrth O) {A A' : Fin k → ℕ} (hA : ∀ i, 1 ≤ A i) (hA' : ∀ i, 1 ≤ A' i)
    {t : Fin k → (Fin 3 → ℝ) → ℝ} (ht : ∀ i, Continuous (t i))
    (hs : ∀ i, SupportedIn (A i : ℝ) (t i))
    (hs' : ∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) :
    isingMoment two_lt_three k A' (fun i z => t i (O.transpose.mulVec z)) =
      isingMoment two_lt_three k A t :=
  tendsto_nhds_unique
    (tendsto_isingMoment two_lt_three
      (fun i => (ht i).comp (Continuous.matrix_mulVec continuous_const continuous_id)) hA')
    (tendsto_fieldMoment_rot_all_of_tendsto (tendsto_isingSubseq two_lt_three) hO ht hs hs'
      (tendsto_isingMoment two_lt_three ht hA))

end StatMech.Ising.Scaling.Contact
