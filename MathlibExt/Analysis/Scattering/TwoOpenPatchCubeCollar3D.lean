/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DisjointPatchAnyFace3D
public import MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D

/-!
# Two open boundary patches determine the full DtN map, cube collar (`AH105b`, step 1)

`Q_L = (-L/2, L/2]³`. Sources vanish on `∂Q_L` outside an open set `U_D`, receivers vanish on
`∂Q_L` outside an open set `U_N`. Both sets may be arbitrarily small and may be disjoint; each
only has to contain one point of `∂Q_L` (any face, edges and corners included).

If two measurable uniformly elliptic tensors equal `1` a.e. in `Q_L` outside a centred cube
`{x | ∀ k, |x k| ≤ R}` with `2 R < L`, then equal pairings for these sources and receivers give
equal pairings for ALL `C²` sources and receivers
(`hasEqualWeakH1MeasurableAnisoDtN_of_two_open_patch_cube_collar`).

## What is new over `AH88` (#1043) and `AH90b` (#1046)

* `AH88` has open patches, the same one for sources and receivers, on the front face; `AH90b` has
  two rectangles on any two faces. Here: two open sets, any two faces.
* The collar is the complement of a centred CUBE, not of a ball. This is what a set compactly
  contained in the open cube gives (`exists_centredCube3_of_closure_subset`); a ball with
  `2 R < L` does not contain such a set near an edge or a corner.

The unique-continuation argument is that of `AH65`/`AH90b` (the slab propagation lemmas of
`DisjointPatchAnyFace3D` are used as they are; the one-sided step repeats the `AH90b` proof with
the cube in place of the ball).

## Scope

The collar is an ASSUMPTION. With nothing known near `∂Q_L`, uniqueness from small or disjoint
patches is open in 3D and is not claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.DisjointPatchAnyFace3D

/-! ## Section 1: cubes, boundary points and the data predicate -/

section Definitions

/-- The closed centred cube `[-R, R]³`. -/
def centredCube3 (R : ℝ) : Set R3 := {x : R3 | ∀ k : Fin 3, |x k| ≤ R}

/-- The boundary of the cube `[-L/2, L/2]³`: all coordinates at most `L/2` in absolute value and
one of them equal to `L/2` in absolute value. -/
def bdryCube3 (L : ℝ) : Set R3 := {x : R3 | (∀ k : Fin 3, |x k| ≤ L / 2) ∧ ∃ j, |x j| = L / 2}

/-- **Source/receiver data on two open patches.** The weak `H¹(Q_L)` DtN pairings of `A₁` and
`A₂` agree for all `C²` sources `g` vanishing on `∂Q_L` outside `UD` and all `C²` receivers `h`
vanishing on `∂Q_L` outside `UN`. -/
def HasEqualWeakH1TwoOpenPatchMeasurableDtN {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (UD UN : Set R3) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOnBdryOutside3D L UD g →
    VanishesOnBdryOutside3D L UN h →
    weakAnisoDtNPairingMeas hL hc_min hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairingMeas hL hc_min hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- With one patch for both, this is the `AH88` data. -/
theorem hasEqualWeakH1TwoOpenPatchMeasurableDtN_self_iff {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (U : Set R3) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) :
    HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min U U hE₁ hE₂ ↔
      HasEqualWeakH1OpenPatchMeasurableDtN hL hc_min U hE₁ hE₂ := Iff.rfl

end Definitions

/-! ## Section 2: geometry -/

section Geometry

/-- Coordinates of the boundary points used in `VanishesOnBdryOutside3D`. -/
theorem boxPoint_mem_bdryCube3 {L : ℝ} (i : Fin 3) {r : ℝ} (hr : |r| = L / 2)
    {y : Fin 2 → ℝ} (hy : y ∈ boxCube 2 L) : boxPoint b3 i r y ∈ bdryCube3 L := by
  have hsame : boxPoint b3 i r y i = r := by
    have h := boxPoint_inner_same b3 i r y
    rwa [show ⟪b3 i, boxPoint b3 i r y⟫ = boxPoint b3 i r y i by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  refine ⟨fun k => ?_, i, by rw [hsame, hr]⟩
  by_cases hk : k = i
  · subst hk; rw [hsame, hr]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
    have h := boxPoint_inner_succAbove b3 i r y a
    rw [show ⟪b3 (i.succAbove a), boxPoint b3 i r y⟫ = boxPoint b3 i r y (i.succAbove a) by
      simp [b3, EuclideanSpace.inner_single_left]] at h
    have ha := hy a trivial
    rw [h, abs_le]
    exact ⟨by linarith [ha.1], ha.2⟩

/-- A function vanishing at every point of `∂Q_L \ U` satisfies `VanishesOnBdryOutside3D`. -/
theorem vanishesOnBdryOutside3D_of_forall {L : ℝ} (hL : 0 < L) {U : Set R3} {φ : R3 → ℝ}
    (h : ∀ x ∈ bdryCube3 L, x ∉ U → φ x = 0) : VanishesOnBdryOutside3D L U φ :=
  fun i _ hy =>
    ⟨h _ (boxPoint_mem_bdryCube3 i (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) hy),
      h _ (boxPoint_mem_bdryCube3 i (abs_of_pos (by linarith)) hy)⟩

/-- The closed cube is invariant under the cube symmetries. -/
theorem abs_faceIso_symm_le {M : ℝ} (j : Fin 3) (σ : Bool) {z : R3} (hz : ∀ k, |z k| ≤ M)
    (k : Fin 3) : |(faceIso j σ).symm z k| ≤ M := by
  rw [faceIso_symm_apply, abs_mul]
  have h1 : |if k = 0 ∧ !σ then (-1 : ℝ) else 1| = 1 := by split_ifs <;> simp
  rw [h1, one_mul]
  exact hz _

/-- A separable test supported over the rectangle `(a₁, b₁) × (a₂, b₂)` of the front face, moved
to face `(j, σ)`, is nonzero on `∂Q_L` only at points of `U`. -/
theorem mem_of_separable_ne_zero {L R a₁ b₁ a₂ b₂ : ℝ} (hR : 0 ≤ R)
    (ha₁ : -L / 2 ≤ a₁) (hb₁ : b₁ ≤ L / 2) (ha₂ : -L / 2 ≤ a₂) (hb₂ : b₂ ≤ L / 2)
    (j : Fin 3) (σ : Bool) {U : Set R3}
    (hrect : ∀ x : R3, x 0 = L / 2 → x 1 ∈ Set.Ioo a₁ b₁ → x 2 ∈ Set.Ioo a₂ b₂ →
      faceIso j σ x ∈ U)
    {χ η₁ η₂ : ℝ → ℝ} (hχ0 : ∀ t, t ≤ (R + L / 2) / 2 → χ t = 0)
    (hη₁0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0)
    {z : R3} (hz : z ∈ bdryCube3 L)
    (hne : ¬ ((fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2)) ∘ (faceIso j σ).symm) z = 0) :
    z ∈ U := by
  set x : R3 := (faceIso j σ).symm z with hx
  have hne' : ¬ χ (x 0) * η₁ (x 1) * η₂ (x 2) = 0 := hne
  have h0 : (R + L / 2) / 2 < x 0 := by
    by_contra h; exact hne' (by rw [hχ0 _ (not_lt.mp h), zero_mul, zero_mul])
  have h1 : x 1 ∈ Set.Ioo a₁ b₁ := by
    by_contra h
    refine hne' ?_
    rw [hη₁0 _ (by rwa [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h), mul_zero, zero_mul]
  have h2 : x 2 ∈ Set.Ioo a₂ b₂ := by
    by_contra h
    refine hne' ?_
    rw [hη₂0 _ (by rwa [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h), mul_zero]
  have hle := abs_faceIso_symm_le j σ hz.1
  obtain ⟨m, hm⟩ := hz.2
  have hL0 : 0 ≤ L / 2 := hm ▸ abs_nonneg _
  have hxm : |x (Equiv.swap 0 j m)| = L / 2 := by
    rw [hx, faceIso_symm_apply, abs_mul, Equiv.swap_apply_self, hm]
    split_ifs <;> simp
  have hx0 : x 0 = L / 2 := by
    generalize Equiv.swap 0 j m = q at hxm
    fin_cases q
    · have hxm' : |x 0| = L / 2 := hxm
      rwa [abs_of_pos (by linarith)] at hxm'
    · have hxm' : |x 1| = L / 2 := hxm
      have : |x 1| < L / 2 := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      linarith
    · have hxm' : |x 2| = L / 2 := hxm
      have : |x 2| < L / 2 := abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
      linarith
  have := hrect x hx0 h1 h2
  rwa [hx, LinearIsometryEquiv.apply_symm_apply] at this

/-- **Every open set containing a point of `∂Q_L` contains a rectangle of some face.** -/
theorem exists_face_rect_of_isOpen {L : ℝ} (hL : 0 < L) {U : Set R3} (hU : IsOpen U)
    (hUb : (U ∩ bdryCube3 L).Nonempty) :
    ∃ (j : Fin 3) (σ : Bool) (a₁ b₁ a₂ b₂ : ℝ), -L / 2 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ L / 2 ∧
      -L / 2 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ L / 2 ∧
      ∀ x : R3, x 0 = L / 2 → x 1 ∈ Set.Ioo a₁ b₁ → x 2 ∈ Set.Ioo a₂ b₂ →
        faceIso j σ x ∈ U := by
  obtain ⟨p, hpU, hple, j, hj⟩ := hUb
  obtain ⟨σ, hσ⟩ : ∃ σ : Bool, (if !σ then (-1 : ℝ) else 1) * p j = L / 2 := by
    rcases le_total 0 (p j) with h | h
    · exact ⟨true, by simpa [abs_of_nonneg h] using hj⟩
    · exact ⟨false, by simpa [abs_of_nonpos h] using hj⟩
  set q : R3 := (faceIso j σ).symm p with hq
  have hq0 : q 0 = L / 2 := by
    rw [hq, faceIso_symm_apply]
    simpa [Equiv.swap_apply_left] using hσ
  have hqle := abs_faceIso_symm_le j σ hple
  have hq1 := abs_le.mp (hqle 1)
  have hq2 := abs_le.mp (hqle 2)
  rw [← hq] at hq1 hq2
  have hpre : IsOpen (faceIso j σ ⁻¹' U) := hU.preimage (faceIso j σ).continuous
  have hqU : q ∈ faceIso j σ ⁻¹' U := by
    change faceIso j σ q ∈ U
    rwa [hq, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre q hqU
  refine ⟨j, σ, max (q 1 - ε / 2) (-L / 2), min (q 1 + ε / 2) (L / 2),
    max (q 2 - ε / 2) (-L / 2), min (q 2 + ε / 2) (L / 2), le_max_right _ _,
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
    min_le_right _ _, le_max_right _ _,
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
    min_le_right _ _, fun x h0 h1 h2 => hball ?_⟩
  have h1a := (max_lt_iff.mp h1.1).1
  have h1b := (lt_min_iff.mp h1.2).1
  have h2a := (max_lt_iff.mp h2.1).1
  have h2b := (lt_min_iff.mp h2.2).1
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_lt' hε, h0, hq0,
    dist_self, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  nlinarith

/-- A set whose closure lies in the open cube lies in a smaller centred closed cube. -/
theorem exists_centredCube3_of_closure_subset {L : ℝ} (hL : 0 < L) {D : Set R3}
    (hD : closure D ⊆ {x : R3 | ∀ k : Fin 3, |x k| < L / 2}) :
    ∃ R : ℝ, 0 ≤ R ∧ 2 * R < L ∧ D ⊆ centredCube3 R := by
  rcases (closure D).eq_empty_or_nonempty with he | hne
  · exact ⟨0, le_rfl, by linarith, fun x hx => absurd (subset_closure hx) (by simp [he])⟩
  have hbd : Bornology.IsBounded (closure D) := by
    refine (Metric.isBounded_closedBall (x := (0 : R3)) (r := 3 * (L / 2))).subset
      fun x hx => ?_
    have h := hD hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs]
    have hs : ∀ k : Fin 3, |x k| ^ 2 ≤ (L / 2) ^ 2 := fun k =>
      pow_le_pow_left₀ (abs_nonneg _) (h k).le 2
    nlinarith [hs 0, hs 1, hs 2, sq_nonneg (L / 2)]
  have hK : IsCompact (closure D) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => |x k| := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
  choose y hy hmax using fun k : Fin 3 => hK.exists_isMaxOn hne (hc k).continuousOn
  refine ⟨max |y 0 0| (max |y 1 1| |y 2 2|), le_max_of_le_left (abs_nonneg _), ?_, fun x hx k => ?_⟩
  · have := max_lt (hD (hy 0) 0) (max_lt (hD (hy 1) 1) (hD (hy 2) 2))
    linarith
  · have hxc := subset_closure hx
    fin_cases k
    · exact le_max_of_le_left (hmax 0 hxc)
    · exact le_max_of_le_right (le_max_of_le_left (hmax 1 hxc))
    · exact le_max_of_le_right (le_max_of_le_right (hmax 2 hxc))

end Geometry

/-! ## Section 3: the one-sided upgrade with a cube collar -/

section Upgrade

/-- If `A = 1` a.e. off `S` and `∇φ = 0` a.e. on `S`, the energy pairing against `φ` is the
identity one (`h1AnisoBilin_eq_id_of_collar` for a general set `S`). -/
theorem h1AnisoBilin_eq_id_of_eq_one_off {L : ℝ} (hL : 0 < L) {S : Set R3} {A : AnisoMatR 3}
    (hA : ∀ᵐ x ∂(μBox3 L), x ∉ S → A x = 1)
    (u : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hgrad0 : ∀ᵐ x ∂(μBox3 L), x ∈ S → gradVec φ x = 0) :
    h1AnisoBilin L A u (embH1 L hL φ hφ) =
      h1AnisoBilin L (fun _ => 1) u (embH1 L hL φ hφ) := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  have hcoe := (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp
  filter_upwards [hA, hgrad0, hcoe] with x hAx hgx hcx
  have hvec : (fun j : Fin 3 =>
      ((embH1 L hL φ hφ).1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = gradVec φ x := by
    funext j
    change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ) x) j.succ = _
    rw [hcx]; simp [jet4]
  rw [hvec]
  by_cases hmem : x ∈ S
  · rw [hgx hmem, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [hAx hmem]

/-- **One-sided upgrade from an open receiver patch, cube collar.** Fix `g ∈ C²(ℝ³)` and tensors
equal to `1` a.e. in `Q_L` outside `[-R, R]³`, `2 R < L`. If the pairings of `g` agree for every
`C²` receiver vanishing on `∂Q_L` outside `U`, and `U` contains the rectangle
`faceIso j σ ({L/2} × (a₁, b₁) × (a₂, b₂))`, then they agree for every `C²` receiver. -/
theorem weakAnisoDtNPairingMeas_eq_all_right_of_open_patch_cube_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (j : Fin 3) (σ : Bool) {U : Set R3}
    (hrect : ∀ x : R3, x 0 = L / 2 → x 1 ∈ Set.Ioo a₁ b₁ → x 2 ∈ Set.Ioo a₂ b₂ →
      faceIso j σ x ∈ U)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ centredCube3 R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ centredCube3 R → A₂ x = 1)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hpatch_eq : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesOnBdryOutside3D L U φ →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num)))) :
    ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let eg : H1Box3 L := embH1 L hL g hg1
  let u₁ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₁ eg
  let u₂ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₂ eg
  let w : H1Box3 L := u₁ - u₂
  have hw_H10 : w ∈ H10Box3 L hL := by
    have h1_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ eg
    have h2_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ eg
    have hsub := (H10Box3 L hL).sub_mem h1_mem h2_mem
    have heq : (u₁ - eg) - (u₂ - eg) = w := by dsimp only [w]; abel
    rwa [heq] at hsub
  have hR_lo : -L / 2 ≤ R := by linarith
  have hR_hi : R < L / 2 := by linarith
  have hEid := isMeasurableAnisoElliptic_id (L := L)
  -- Helper: if `gradVec φ = 0` a.e. on `centredCube3 R`, then
  -- `h1AnisoBilin 1 w (embH1 φ) = Λ_{A₁}(g, φ) - Λ_{A₂}(g, φ)`.
  have hbilin_diff : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ),
      (∀ᵐ x ∂(μBox3 L), x ∈ centredCube3 R → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ hφ) =
        weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL φ hφ) -
          weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL φ hφ) := fun φ hφ hgr => by
    have hsub := h1AnisoBilin_sub_left_meas hL zero_lt_one hEid u₁ u₂ (embH1 L hL φ hφ)
    have h1e := h1AnisoBilin_eq_id_of_eq_one_off hL hA₁_collar u₁ hφ hgr
    have h2e := h1AnisoBilin_eq_id_of_eq_one_off hL hA₂_collar u₂ hφ hgr
    rw [hsub, ← h1e, ← h2e]
    rfl
  -- Helper: for any half-space `{s * x j ≤ R}` (`s = ±1`), any `φ ∈ C²` vanishing on `∂Q_L` and
  -- on `{s * x j ≤ R}` gives `h1AnisoBilin 1 w (embH1 φ) = 0`.
  have hharm_half : ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs φ hφ hbdry hzero => by
      have hgr : ∀ᵐ x ∂(μBox3 L), x ∈ centredCube3 R → gradVec φ x = 0 := by
        filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hzero] with x hx hball
        refine hx ?_
        have hxj : |x j| ≤ R := hball j
        rcases hs with rfl | rfl
        · linarith [(abs_le.mp hxj).2]
        · linarith [(abs_le.mp hxj).1]
      rw [hbilin_diff φ (hφ.of_le (by norm_num)) hgr]
      have hmem : embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL :=
        embH1_mem_H10Box3 hL hφ hbdry
      have hz1 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg
          (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ eg _ hmem
      have hz2 : weakAnisoDtNPairingMeas hL hc_min hE₂ eg
          (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ eg _ hmem
      rw [hz1, hz2, sub_self]
  -- Step 1': pull `w` back through `faceIso j σ`; the pullback has zero flux on the FRONT
  -- rectangle, so it vanishes on the front slab.
  have hw'_H10 := (pullbackH1Face_props hL j σ hw_H10).1
  have hharm' := pullback_halfspace_harm hL j σ hw_H10 hharm_half
  have hvan_front' : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 0})),
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    refine front_slab_vanish_of_patch_normal_zero hL hR_lo hR_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw'_H10
      (fun φ hφ hbdry hzero => hharm' 0 1 (Or.inl rfl) φ hφ hbdry
        (fun x hx => hzero x (by linarith)))
      (fun χ η₁ η₂ hχ hη₁ hη₂ hχ0 hη₁0 hη₂0 => ?_)
    let φ : R3 → ℝ := fun x => χ (x 0) * η₁ (x 1) * η₂ (x 2)
    have hφ2 : ContDiff ℝ 2 φ :=
      ((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hψ2 : ContDiff ℝ 2 (φ ∘ (faceIso j σ).symm) :=
      hφ2.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hs : (if !σ then (-1 : ℝ) else 1) = 1 ∨ (if !σ then (-1 : ℝ) else 1) = -1 := by
      split_ifs <;> simp
    have hT0 : ∀ y : R3, (faceIso j σ).symm y 0 = (if !σ then (-1 : ℝ) else 1) * y j :=
      fun y => by
        rw [faceIso_symm_apply]
        simp [Equiv.swap_apply_left]
    have hψ_half : ∀ y : R3, (if !σ then (-1 : ℝ) else 1) * y j ≤ R →
        (φ ∘ (faceIso j σ).symm) y = 0 := fun y hy => by
      change χ ((faceIso j σ).symm y 0) * η₁ ((faceIso j σ).symm y 1) *
        η₂ ((faceIso j σ).symm y 2) = 0
      rw [hT0, hχ0 _ (by linarith), zero_mul, zero_mul]
    have hgr : ∀ᵐ x ∂(μBox3 L), x ∈ centredCube3 R →
        gradVec (φ ∘ (faceIso j σ).symm) x = 0 := by
      filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hψ_half] with x hx hball
      refine hx ?_
      have hxj : |x j| ≤ R := hball j
      rcases hs with hs | hs <;> rw [hs]
      · linarith [(abs_le.mp hxj).2]
      · linarith [(abs_le.mp hxj).1]
    have hψ_patch : VanishesOnBdryOutside3D L U (φ ∘ (faceIso j σ).symm) := by
      refine vanishesOnBdryOutside3D_of_forall hL fun z hz hzU => ?_
      by_contra hne
      exact hzU (mem_of_separable_ne_zero hR ha₁ hb₁ ha₂ hb₂ j σ hrect hχ0 hη₁0 hη₂0 hz hne)
    have key : h1AnisoBilin L (fun _ => 1) w
        (embH1 L hL (φ ∘ (faceIso j σ).symm) (hψ2.of_le (by norm_num))) = 0 := by
      rw [hbilin_diff _ (hψ2.of_le (by norm_num)) hgr]
      have := hpatch_eq _ hψ2 hψ_patch
      rw [this, sub_self]
    rw [(pullbackH1Face_props hL j σ hw_H10).2.2 φ (hφ2.of_le (by norm_num))]
    exact key
  -- Steps 2–3 for the pullback, then back to `w` through the symmetry.
  have hcol' := collar_vanish_of_front_slab hL hR hRL hw'_H10 hharm' hvan_front'
  have hcol'' : ∀ᵐ x ∂(μBox3 L), (∃ k : Fin 3, R < |x k|) →
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hcol'] with x hx hk
    exact hx ((six_slabs_iff_exists_abs R x).mpr hk)
  have hvan_collar0 := collar_vanish_of_pullback hL j σ hw_H10 hcol''
  have hvan_collar : ∀ᵐ x ∂(μBox3 L),
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hvan_collar0] with x hx hor
    exact hx ((six_slabs_iff_exists_abs R x).mp hor)
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  -- Step 4: Smooth interior cutoff `ψ_int` (`= 1` on `[-R', R']³`, `= 0` outside `(-R₁, R₁)³`)
  -- + `h10_green_laplacian_free_test` proves `Λ_{A₁}(g, h) = Λ_{A₂}(g, h)` for ALL `h ∈ C²(ℝ³)`!
  intro h hh
  let R' : ℝ := (R + R₁) / 2
  have hR'_pos : 0 < R' := by dsimp only [R', R₁]; linarith
  have hR'_lt : R' < R₁ := by dsimp only [R', R₁]; linarith
  let B : ContDiffBump (0 : ℝ) := ⟨R', R₁, hR'_pos, hR'_lt⟩
  let ψ_int : R3 → ℝ := fun x => B (x 0) * B (x 1) * B (x 2)
  have hψ_c2 : ContDiff ℝ 2 ψ_int :=
    (((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      ((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      ((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  let h_col : R3 → ℝ := fun x => (1 - ψ_int x) * h x
  have hhcol_c2 : ContDiff ℝ 2 h_col := (contDiff_const.sub hψ_c2).mul hh
  have hhcol_c1 : ContDiff ℝ 1 h_col := hhcol_c2.of_le (by norm_num)
  have hdiff_c2 : ContDiff ℝ 2 (fun x => h x - h_col x) := hh.sub hhcol_c2
  have hdiff_bdry : VanishesBoxBdryR L (fun x => h x - h_col x) := fun m y hy => by
    have hzero_pt : ∀ (r : ℝ), (r = L / 2 ∨ r = -L / 2) →
        ψ_int (boxPoint b3 m r y) = 0 := fun r hr => by
      have hm : boxPoint b3 m r y m = r := by
        have h' := boxPoint_inner_same b3 m r y
        rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
          simp [b3, EuclideanSpace.inner_single_left]] at h'
      have hBm : B (boxPoint b3 m r y m) = 0 := by
        refine B.zero_of_le_dist ?_
        rw [hm, Real.dist_eq, sub_zero]
        dsimp only [B]
        rcases hr with rfl | rfl
        · rw [abs_of_pos (by linarith)]; exact hR₁_lt.le
        · rw [abs_of_neg (by linarith)]; linarith
      dsimp only [ψ_int]
      fin_cases m
      · have h0 : B (boxPoint b3 0 r y 0) = 0 := hBm
        change B (boxPoint b3 0 r y 0) * _ * _ = 0
        rw [h0, zero_mul, zero_mul]
      · have h1 : B (boxPoint b3 1 r y 1) = 0 := hBm
        change _ * B (boxPoint b3 1 r y 1) * _ = 0
        rw [h1, mul_zero, zero_mul]
      · have h2 : B (boxPoint b3 2 r y 2) = 0 := hBm
        change _ * _ * B (boxPoint b3 2 r y 2) = 0
        rw [h2, mul_zero]
    constructor
    · dsimp only [h_col]; rw [hzero_pt (L / 2) (Or.inl rfl)]; ring
    · dsimp only [h_col]; rw [hzero_pt (-L / 2) (Or.inr rfl)]; ring
  have htrace_mem : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 ∈
      H10Box3 L hL := by
    have heq : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 =
        embH1 L hL (fun x => h x - h_col x) (hdiff_c2.of_le (by norm_num)) := by
      rw [← embH1_sub hL (hh.of_le (by norm_num)) hhcol_c1]; rfl
    rw [heq]
    exact embH1_mem_H10Box3 hL hdiff_c2 hdiff_bdry
  have hcongr1 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₁
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  have hcongr2 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₂
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  rw [hcongr1, hcongr2]
  -- On the open cube `(-R', R')³ ⊇ centredCube3 R`, `h_col = 0` identically, hence its gradient
  -- and Laplacian vanish everywhere on `(-R', R')³`!
  let openCube : Set R3 := {x : R3 | ∀ k : Fin 3, |x k| < R'}
  have hcube_open : IsOpen openCube := by
    have heq : openCube = ⋂ k : Fin 3, {x : R3 | |x k| < R'} := by ext x; simp [openCube]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs) continuous_const
  have hhcol_cube : ∀ x ∈ openCube, h_col x = 0 := fun x hx => by
    have hBk : ∀ k : Fin 3, B (x k) = 1 := fun k => B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hx k).le)
    dsimp only [h_col, ψ_int]
    rw [hBk 0, hBk 1, hBk 2]; ring
  have hgrad_cube : ∀ x ∈ openCube, gradVec h_col x = 0 := fun x hx => by
    have hev : h_col =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hcube_open.mem_nhds hx) hhcol_cube
    have hfd : fderiv ℝ h_col x = 0 := by rw [hev.fderiv_eq]; simp
    funext m; unfold gradVec; rw [hfd]; simp
  have hlap_cube : ∀ x ∈ openCube,
      ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hev : (fun z => gradVec h_col z j) =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hcube_open.mem_nhds hx) fun z hz => by
        dsimp only; rw [hgrad_cube z hz]; rfl
    have hfd : fderiv ℝ (fun z => gradVec h_col z j) x = 0 := by rw [hev.fderiv_eq]; simp
    change fderiv ℝ (fun z => gradVec h_col z j) x (EuclideanSpace.single j (1 : ℝ)) = 0
    rw [hfd]; simp
  have hball_sub_cube : centredCube3 R ⊆ openCube := fun x hx k => by
    have hxk : |x k| ≤ R := hx k
    dsimp only [R', R₁]; linarith
  have hgrad_ball : ∀ᵐ x ∂(μBox3 L), x ∈ centredCube3 R → gradVec h_col x = 0 :=
    Eventually.of_forall fun x hx => hgrad_cube x (hball_sub_cube hx)
  have hdiff0 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL h_col hhcol_c1) -
      weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL h_col hhcol_c1) = 0 := by
    rw [← hbilin_diff h_col hhcol_c1 hgrad_ball,
      h10_green_laplacian_free_test hL hw_H10 hhcol_c2]
    suffices hint0 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 by
      rw [hint0, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvan_collar] with x hx
    simp only [Pi.zero_apply]
    by_cases hxc : x ∈ openCube
    · rw [hlap_cube x hxc, mul_zero]
    · simp only [openCube, Set.mem_ofPred_eq, not_forall, not_lt] at hxc
      obtain ⟨k, hk⟩ := hxc
      have hR_lt_R' : R < R' := by dsimp only [R', R₁]; linarith
      have habs : R < |x k| := lt_of_lt_of_le hR_lt_R' hk
      have hor : R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2 := by
        fin_cases k <;> rcases lt_or_ge (x _) 0 with hn | hp
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inl habs)
        · rw [abs_of_nonneg hp] at habs; exact Or.inl habs
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inr (Or.inr (Or.inl habs)))
        · rw [abs_of_nonneg hp] at habs; exact Or.inr (Or.inr (Or.inl habs))
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr habs))))
        · rw [abs_of_nonneg hp] at habs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl habs))))
      rw [hx hor, zero_mul]
  exact sub_eq_zero.mp hdiff0

end Upgrade

/-! ## Section 4: two open patches -/

section TwoPatch

/-- **Two open patches determine the full weak DtN map, cube collar.** `UD`, `UN` open, each
containing a point of `∂Q_L`; they may be arbitrarily small and disjoint. -/
theorem hasEqualWeakH1MeasurableAnisoDtN_of_two_open_patch_cube_collar
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    (hUDb : (UD ∩ bdryCube3 L).Nonempty) (hUNb : (UN ∩ bdryCube3 L).Nonempty)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ centredCube3 R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ centredCube3 R → A₂ x = 1)
    (hloc : HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  obtain ⟨jD, σD, a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrD⟩ :=
    exists_face_rect_of_isOpen hL hUD hUDb
  obtain ⟨jN, σN, c₁, d₁, c₂, d₂, hc₁, h3, hd₁, hc₂, h4, hd₂, hrN⟩ :=
    exists_face_rect_of_isOpen hL hUN hUNb
  intro g h hg hh
  refine weakAnisoDtNPairingMeas_eq_all_right_of_open_patch_cube_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ jD σD hrD hE₁ hE₂ hA₁_collar hA₂_collar hg (fun φ hφ hφD => ?_) h hh
  rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₁, weakAnisoDtNPairingMeas_symm hL hc_min hE₂]
  exact weakAnisoDtNPairingMeas_eq_all_right_of_open_patch_cube_collar hL hR hRL hc_min
    hc₁ h3 hd₁ hc₂ h4 hd₂ jN σN hrN hE₁ hE₂ hA₁_collar hA₂_collar hφ
    (fun ψ hψ hψN => hloc φ ψ hφ hψ hφD hψN) g hg

/-- With the cube collar, two-patch data and full data are the same thing. -/
theorem hasEqualWeakH1TwoOpenPatch_iff_full {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {UD UN : Set R3} (hUD : IsOpen UD) (hUN : IsOpen UN)
    (hUDb : (UD ∩ bdryCube3 L).Nonempty) (hUNb : (UN ∩ bdryCube3 L).Nonempty)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ centredCube3 R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ centredCube3 R → A₂ x = 1) :
    HasEqualWeakH1TwoOpenPatchMeasurableDtN hL hc_min UD UN hE₁ hE₂ ↔
      HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ :=
  ⟨hasEqualWeakH1MeasurableAnisoDtN_of_two_open_patch_cube_collar hL hR hRL hc_min hUD hUN
    hUDb hUNb hE₁ hE₂ hA₁_collar hA₂_collar, fun h g k hg hk _ _ => h g k hg hk⟩

/-- **The source and receiver classes are not trivial.** For `U` open and `p ∈ U ∩ ∂Q_L` some
`C²` function vanishing on `∂Q_L` outside `U` is `1` at the boundary point `p`. -/
theorem exists_vanishesOnBdryOutside3D_eq_one {L : ℝ} {U : Set R3} (hU : IsOpen U)
    {p : R3} (hpU : p ∈ U) :
    ∃ g : R3 → ℝ, ContDiff ℝ 2 g ∧ VanishesOnBdryOutside3D L U g ∧ g p = 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  let b : ContDiffBump p := ⟨ε / 2, ε, by linarith, by linarith⟩
  have h0 : ∀ x, x ∉ U → b x = 0 := fun x hx =>
    b.zero_of_le_dist (not_lt.mp fun h => hx (hball h))
  exact ⟨b, b.contDiff, fun i y _ => ⟨h0 _, h0 _⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))⟩

end TwoPatch

end MathlibExt.Analysis.Scattering.TwoOpenPatchCubeCollar3D
