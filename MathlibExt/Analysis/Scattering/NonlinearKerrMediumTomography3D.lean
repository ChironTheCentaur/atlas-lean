/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-!
# Nonlinear Kerr-Medium 3D Helmholtz Tomography

Track H, rung H3. The Kerr (intensity-dependent) Helmholtz equation
`(Δ + k² (1 + η + χ |u|²)) u = 0`, illuminated by a plane wave of amplitude `A ≥ 0`, is written in
its Lippmann–Schwinger volume-integral form

$$u(x) = A e^{i k \langle x, \theta \rangle} +
  k^2 \int_X \frac{e^{i k \|x - y\|}}{4\pi \|x - y\|}
    \bigl(\eta(y) + \chi(y) |u(y)|^2\bigr) u(y)\,dy, \qquad x \in X.$$

## Main results

1. **Abstract Kerr system (`KerrSystem`)**: a bilinear Green coupling `G`, a bilinear measurement
   `M`, an incident field `u₀`, and an intensity multiplier `u ↦ (χ ↦ χ |u|²)` with the cubic
   bounds `‖kerr u‖ ≤ ‖u‖²`, `‖kerr u - kerr v‖ ≤ (‖u‖ + ‖v‖) ‖u - v‖`, real homogeneity of
   degree 2, and `kerr u₀ = id` (unit-modulus illumination).
2. **Small-amplitude contraction (`exists_unique_kerrField`,
   `exists_unique_kerrField_of_norm_u₀_le_one`)**: on the ball `‖u‖ ≤ ρ` the Kerr map is
   Lipschitz with constant `‖G‖ (‖η‖ + 3 ρ² ‖χ‖)`; if this is `< 1` and the ball is mapped into
   itself, the Kerr field exists and is unique there. With `‖u₀‖ ≤ 1` and `ρ = 2A` the single
   explicit condition `‖G‖ (‖η‖ + 12 A² ‖χ‖) ≤ 1/2` suffices: small linear contrast, and small
   `A² χ` (weak illumination or weak nonlinearity).
3. **Born expansion in the amplitude (`norm_data_sub_bornData_le`)**: the exact nonlinear data
   differ from `A K η + A³ K χ` (`K q = M q u₀`) by an explicit remainder `bornFloor`, which is
   homogeneous of degree 2 in the contrasts (`bornFloor_mul`): a multiple-scattering floor.
4. **Intensity separation (`sepLin_bornData`, `sepKerr_bornData`,
   `bornData_single_intensity_ambiguity`, `bornData_two_intensity_injective`)**: one intensity
   cannot separate the pair even at Born level (`(η, χ)` and `(η + A² χ, 0)` give the same Born
   data), while two intensities `A₁² ≠ A₂²` determine `(K η, K χ)` by an exact closed formula.
5. **Joint inversion with stability (`joint_inversion_stability`)**: given a left inverse `L` of
   `K` and noisy data at two intensities, `L (sepLin d₁ d₂)` and `L (sepKerr d₁ d₂)` recover `η`
   and `χ` up to `‖L‖` times the separated noise-plus-floor.
6. **Concrete 3D instance (`kerrMul`, `kerr3DSystem`, `kerr3D_lippmannSchwinger_ae`,
   `kerr3D_joint_recovery`)**: on `X ⊆ closedBall 0 R ⊂ ℝ³` with `η, χ ∈ L²_X`, `u ∈ L^∞(X)`, the
   Kerr multiplier `χ ↦ 1_X χ |u|²` satisfies every axiom; fixed points solve the literal Kerr
   Lippmann–Schwinger equation a.e. on `X`; with unmasked data (`Y = ∅`) the spatial cutoff is
   a norm-one left inverse and the joint recovery holds with physical constants
   `‖G‖ ≤ k² √(R / (2π))`, `‖M‖ ≤ 1`.
7. **Nonvacuity (`kerr3D_joint_recovery_nonvacuous`)**: on every bounded `X` of positive volume
   there are nonzero `η, χ ∈ L²_X` meeting the smallness hypotheses at any two amplitudes.

## Scope

The recovery is stable up to the second-order multiple-scattering floor `bornFloor`, not exact.
The left inverse is taken for unmasked Fourier data (`Y = ∅`); masked data need a left inverse of
`P_{Yᶜ}` on `L²_X`, which the abstract theorem accepts as a parameter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped ENNReal NNReal

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

/-! ### Section 1: Abstract Kerr Lippmann–Schwinger system -/

/-- **Abstract Kerr Lippmann–Schwinger system**: `u = A u₀ + G (η + kerr u χ) u`, data
`M (η + kerr u χ) u`, where `kerr u χ` models the intensity-dependent contrast `χ |u|²`. -/
structure KerrSystem (E U F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- Green coupling `q ↦ (u ↦ G₀ (q u))`. -/
  G : E →L[ℂ] U →L[ℂ] U
  /-- Measurement `q ↦ (u ↦ M_q u)`. -/
  M : E →L[ℂ] U →L[ℂ] F
  /-- Unit-amplitude incident field. -/
  u₀ : U
  /-- Kerr intensity multiplier `u ↦ (χ ↦ χ |u|²)`. -/
  kerr : U → E →L[ℂ] E
  norm_kerr_le : ∀ u, ‖kerr u‖ ≤ ‖u‖ ^ 2
  norm_kerr_sub_le : ∀ u v, ‖kerr u - kerr v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖
  kerr_smul : ∀ (a : ℝ) (u : U), kerr ((a : ℂ) • u) = ((a ^ 2 : ℝ) : ℂ) • kerr u
  kerr_u₀ : kerr u₀ = ContinuousLinearMap.id ℂ E

namespace KerrSystem

variable {E U F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F]
  (S : KerrSystem E U F)

/-- Effective (field-dependent) contrast `η + χ |u|²`. -/
def effContrast (η χ : E) (u : U) : E := η + S.kerr u χ

/-- Kerr Lippmann–Schwinger map at incident amplitude `A`. -/
def lsMap (A : ℝ) (η χ : E) (u : U) : U := (A : ℂ) • S.u₀ + S.G (S.effContrast η χ u) u

/-- `u` is a Kerr total field at amplitude `A`. -/
def IsKerrField (A : ℝ) (η χ : E) (u : U) : Prop := u = S.lsMap A η χ u

/-- Exact nonlinear Kerr scattering data of the total field `u`. -/
def data (η χ : E) (u : U) : F := S.M (S.effContrast η χ u) u

/-- First-Born (linearized) operator `K q = M q u₀`. -/
def bornOp (q : E) : F := S.M q S.u₀

/-- Born-level Kerr data in the amplitude: `A K η + A³ K χ`. -/
def bornData (A : ℝ) (η χ : E) : F := (A : ℂ) • S.bornOp η + ((A ^ 3 : ℝ) : ℂ) • S.bornOp χ

theorem norm_kerr_apply_le {ρ : ℝ} {u : U} (hu : ‖u‖ ≤ ρ) (χ : E) :
    ‖S.kerr u χ‖ ≤ ρ ^ 2 * ‖χ‖ :=
  calc ‖S.kerr u χ‖ ≤ ‖S.kerr u‖ * ‖χ‖ := (S.kerr u).le_opNorm χ
    _ ≤ ‖u‖ ^ 2 * ‖χ‖ := by gcongr; exact S.norm_kerr_le u
    _ ≤ ρ ^ 2 * ‖χ‖ := by gcongr

theorem norm_effContrast_le {ρ : ℝ} (η χ : E) {u : U} (hu : ‖u‖ ≤ ρ) :
    ‖S.effContrast η χ u‖ ≤ ‖η‖ + ρ ^ 2 * ‖χ‖ :=
  (norm_add_le _ _).trans (add_le_add le_rfl (S.norm_kerr_apply_le hu χ))

theorem norm_effContrast_sub_le (η χ : E) (u v : U) :
    ‖S.effContrast η χ u - S.effContrast η χ v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ * ‖χ‖ := by
  have h : S.effContrast η χ u - S.effContrast η χ v = (S.kerr u - S.kerr v) χ := by
    simp only [effContrast, sub_apply]; abel
  rw [h]
  calc ‖(S.kerr u - S.kerr v) χ‖ ≤ ‖S.kerr u - S.kerr v‖ * ‖χ‖ := le_opNorm _ χ
    _ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ * ‖χ‖ := by gcongr; exact S.norm_kerr_sub_le u v

/-- **Local Lipschitz bound of the Kerr map** on the ball `‖u‖, ‖v‖ ≤ ρ`. -/
theorem norm_lsMap_sub_le (A : ℝ) (η χ : E) {ρ : ℝ} {u v : U} (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖S.lsMap A η χ u - S.lsMap A η χ v‖ ≤ ‖S.G‖ * (‖η‖ + 3 * ρ ^ 2 * ‖χ‖) * ‖u - v‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hu
  have h : S.lsMap A η χ u - S.lsMap A η χ v =
      S.G (S.effContrast η χ u) (u - v) +
        S.G (S.effContrast η χ u - S.effContrast η χ v) v := by
    simp only [lsMap, map_sub, sub_apply]; abel
  have h1 := S.G.le_opNorm₂ (S.effContrast η χ u) (u - v)
  have h2 := S.G.le_opNorm₂ (S.effContrast η χ u - S.effContrast η χ v) v
  have h3 := S.norm_effContrast_le η χ hu
  have h4 := S.norm_effContrast_sub_le η χ u v
  have hG := norm_nonneg S.G
  have huv := norm_nonneg (u - v)
  have hχ := norm_nonneg χ
  have hq := norm_nonneg (S.effContrast η χ u - S.effContrast η χ v)
  have h5 : ‖S.effContrast η χ u - S.effContrast η χ v‖ ≤ (ρ + ρ) * ‖u - v‖ * ‖χ‖ :=
    h4.trans (by gcongr)
  rw [h]
  calc _ ≤ ‖S.G (S.effContrast η χ u) (u - v)‖ +
        ‖S.G (S.effContrast η χ u - S.effContrast η χ v) v‖ := norm_add_le _ _
    _ ≤ ‖S.G‖ * (‖η‖ + ρ ^ 2 * ‖χ‖) * ‖u - v‖ +
        ‖S.G‖ * ((ρ + ρ) * ‖u - v‖ * ‖χ‖) * ρ := by
      gcongr
      · exact h1.trans (by gcongr)
      · exact h2.trans (by gcongr)
    _ = ‖S.G‖ * (‖η‖ + 3 * ρ ^ 2 * ‖χ‖) * ‖u - v‖ := by ring

theorem norm_lsMap_le (A : ℝ) (hA : 0 ≤ A) (η χ : E) {ρ : ℝ} {u : U} (hu : ‖u‖ ≤ ρ) :
    ‖S.lsMap A η χ u‖ ≤ A * ‖S.u₀‖ + ‖S.G‖ * (‖η‖ + ρ ^ 2 * ‖χ‖) * ρ := by
  have h3 := S.norm_effContrast_le η χ hu
  calc ‖S.lsMap A η χ u‖ ≤ ‖(A : ℂ) • S.u₀‖ + ‖S.G (S.effContrast η χ u) u‖ := norm_add_le _ _
    _ ≤ A * ‖S.u₀‖ + ‖S.G‖ * (‖η‖ + ρ ^ 2 * ‖χ‖) * ρ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hA]
      gcongr
      exact (S.G.le_opNorm₂ _ _).trans (by gcongr)

/-- **Uniqueness of the Kerr field** in any ball on which the Kerr map is a strict contraction. -/
theorem kerrField_unique {A : ℝ} {η χ : E} {ρ : ℝ}
    (hL : ‖S.G‖ * (‖η‖ + 3 * ρ ^ 2 * ‖χ‖) < 1) {u v : U} (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ)
    (hfu : S.IsKerrField A η χ u) (hfv : S.IsKerrField A η χ v) : u = v := by
  have h := S.norm_lsMap_sub_le A η χ hu hv
  rw [← hfu, ← hfv] at h
  have h0 : ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **Small-amplitude contraction: existence and uniqueness of the Kerr field.** -/
theorem exists_unique_kerrField [CompleteSpace U] {A : ℝ} (hA : 0 ≤ A) (η χ : E) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hmaps : A * ‖S.u₀‖ + ‖S.G‖ * (‖η‖ + ρ ^ 2 * ‖χ‖) * ρ ≤ ρ)
    (hL : ‖S.G‖ * (‖η‖ + 3 * ρ ^ 2 * ‖χ‖) < 1) :
    ∃! u : U, ‖u‖ ≤ ρ ∧ S.IsKerrField A η χ u := by
  have hmapsTo : MapsTo (S.lsMap A η χ) (closedBall (0 : U) ρ) (closedBall (0 : U) ρ) :=
    fun u hu => by
      rw [mem_closedBall_zero_iff] at hu ⊢
      exact (S.norm_lsMap_le A hA η χ hu).trans hmaps
  set T := hmapsTo.restrict (S.lsMap A η χ) _ _ with hT
  have hL0 : 0 ≤ ‖S.G‖ * (‖η‖ + 3 * ρ ^ 2 * ‖χ‖) := by positivity
  have hcon : ContractingWith ⟨_, hL0⟩ T := by
    refine ⟨by exact_mod_cast hL, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact S.norm_lsMap_sub_le A η χ (mem_closedBall_zero_iff.mp x.2)
      (mem_closedBall_zero_iff.mp y.2)
  have : CompleteSpace (closedBall (0 : U) ρ) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall (0 : U) ρ) := ⟨⟨0, mem_closedBall_self hρ⟩⟩
  set p := ContractingWith.fixedPoint T hcon
  have hp : T p = p := ContractingWith.fixedPoint_isFixedPt hcon
  refine ⟨(p : U), ⟨mem_closedBall_zero_iff.mp p.2, ?_⟩, fun v hv => ?_⟩
  · exact (congrArg Subtype.val hp).symm
  · exact S.kerrField_unique hL hv.1 (mem_closedBall_zero_iff.mp p.2) hv.2
      (congrArg Subtype.val hp).symm

/-- **Explicit small-data Kerr well-posedness**: for `‖u₀‖ ≤ 1`, the condition
`‖G‖ (‖η‖ + 12 A² ‖χ‖) ≤ 1/2` gives a unique Kerr field in the ball of radius `2A`. -/
theorem exists_unique_kerrField_of_norm_u₀_le_one [CompleteSpace U] {A : ℝ} (hA : 0 ≤ A)
    (hu₀ : ‖S.u₀‖ ≤ 1) (η χ : E) (hsmall : ‖S.G‖ * (‖η‖ + 12 * A ^ 2 * ‖χ‖) ≤ 1 / 2) :
    ∃! u : U, ‖u‖ ≤ 2 * A ∧ S.IsKerrField A η χ u := by
  have hG := norm_nonneg S.G
  have hχ := norm_nonneg χ
  have hη := norm_nonneg η
  have hle : ‖S.G‖ * (‖η‖ + (2 * A) ^ 2 * ‖χ‖) ≤ 1 / 2 :=
    le_trans (by gcongr; nlinarith [sq_nonneg A]) hsmall
  refine S.exists_unique_kerrField hA η χ (by positivity) ?_ ?_
  · calc A * ‖S.u₀‖ + ‖S.G‖ * (‖η‖ + (2 * A) ^ 2 * ‖χ‖) * (2 * A)
        ≤ A * 1 + 1 / 2 * (2 * A) := by gcongr
      _ = 2 * A := by ring
  · calc ‖S.G‖ * (‖η‖ + 3 * (2 * A) ^ 2 * ‖χ‖) = ‖S.G‖ * (‖η‖ + 12 * A ^ 2 * ‖χ‖) := by ring
      _ < 1 := by linarith

/-! ### Section 2: Born expansion in the amplitude -/

/-- Field deviation scale `‖G‖ (‖η‖ + ρ² ‖χ‖) ρ` (for real arguments). -/
def fieldDev (g e c ρ : ℝ) : ℝ := g * (e + ρ ^ 2 * c) * ρ

/-- **Second-order multiple-scattering floor** of the amplitude Born expansion. -/
def bornFloor (m g e c ρ a : ℝ) : ℝ :=
  m * (e + ρ ^ 2 * c) * fieldDev g e c ρ + m * ((ρ + a) * fieldDev g e c ρ * c) * a

/-- The floor is homogeneous of degree 2 in the contrasts. -/
theorem bornFloor_mul (m g e c ρ a t : ℝ) :
    bornFloor m g (t * e) (t * c) ρ a = t ^ 2 * bornFloor m g e c ρ a := by
  unfold bornFloor fieldDev; ring

theorem bornFloor_mono {m m' g g' e c ρ a a' : ℝ} (hm : 0 ≤ m) (hmm : m ≤ m') (hg : 0 ≤ g)
    (hgg : g ≤ g') (he : 0 ≤ e) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (haa : a ≤ a') :
    bornFloor m g e c ρ a ≤ bornFloor m' g' e c ρ a' := by
  unfold bornFloor fieldDev
  have hm' : 0 ≤ m' := hm.trans hmm
  have hg' : 0 ≤ g' := hg.trans hgg
  have ha' : 0 ≤ a' := ha.trans haa
  gcongr

theorem norm_kerrField_sub_incident_le {A : ℝ} {η χ : E} {ρ : ℝ} {u : U} (hu : ‖u‖ ≤ ρ)
    (hf : S.IsKerrField A η χ u) :
    ‖u - (A : ℂ) • S.u₀‖ ≤ fieldDev ‖S.G‖ ‖η‖ ‖χ‖ ρ := by
  have h : u - (A : ℂ) • S.u₀ = S.G (S.effContrast η χ u) u := by
    conv_lhs => rw [hf]
    simp only [lsMap, add_sub_cancel_left]
  rw [h, fieldDev]
  exact (S.G.le_opNorm₂ _ _).trans (by gcongr; exact S.norm_effContrast_le η χ hu)

theorem bornData_eq (A : ℝ) (η χ : E) :
    S.bornData A η χ = S.M (S.effContrast η χ ((A : ℂ) • S.u₀)) ((A : ℂ) • S.u₀) := by
  simp only [bornData, bornOp, effContrast, kerr_smul, kerr_u₀, map_add, map_smul,
    add_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [smul_add, smul_smul]
  congr 2
  push_cast; ring

/-- **Amplitude Born expansion**: `‖data − (A K η + A³ K χ)‖ ≤ bornFloor`. -/
theorem norm_data_sub_bornData_le {A : ℝ} (hA : 0 ≤ A) {η χ : E} {ρ : ℝ} {u : U}
    (hu : ‖u‖ ≤ ρ) (hf : S.IsKerrField A η χ u) :
    ‖S.data η χ u - S.bornData A η χ‖ ≤
      bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ ρ (A * ‖S.u₀‖) := by
  set w : U := (A : ℂ) • S.u₀
  have hw : ‖w‖ = A * ‖S.u₀‖ := by
    simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hA]
  have hdev := S.norm_kerrField_sub_incident_le hu hf
  have h : S.data η χ u - S.bornData A η χ =
      S.M (S.effContrast η χ u) (u - w) +
        S.M (S.effContrast η χ u - S.effContrast η χ w) w := by
    rw [bornData_eq]
    simp only [data, map_sub, sub_apply]; abel
  have h1 := S.M.le_opNorm₂ (S.effContrast η χ u) (u - w)
  have h2 := S.M.le_opNorm₂ (S.effContrast η χ u - S.effContrast η χ w) w
  have h3 := S.norm_effContrast_le η χ hu
  have h4 := S.norm_effContrast_sub_le η χ u w
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hu
  have hM := norm_nonneg S.M
  have h5 : ‖S.effContrast η χ u - S.effContrast η χ w‖ ≤
      (ρ + A * ‖S.u₀‖) * fieldDev ‖S.G‖ ‖η‖ ‖χ‖ ρ * ‖χ‖ := by
    refine h4.trans ?_
    rw [hw]; gcongr
  rw [h, bornFloor]
  calc _ ≤ ‖S.M (S.effContrast η χ u) (u - w)‖ +
        ‖S.M (S.effContrast η χ u - S.effContrast η χ w) w‖ := norm_add_le _ _
    _ ≤ _ := by
      gcongr
      · exact h1.trans (by gcongr)
      · exact h2.trans (by rw [hw]; gcongr)

/-! ### Section 3: Intensity separation -/

/-- Two-intensity separation of the linear part: `≈ K η`. -/
def sepLin (A₁ A₂ : ℝ) (d₁ d₂ : F) : F :=
  (((A₂ ^ 2 - A₁ ^ 2)⁻¹ : ℝ) : ℂ) •
    ((((A₂ ^ 2 / A₁) : ℝ) : ℂ) • d₁ - (((A₁ ^ 2 / A₂) : ℝ) : ℂ) • d₂)

/-- Two-intensity separation of the Kerr part: `≈ K χ`. -/
def sepKerr (A₁ A₂ : ℝ) (d₁ d₂ : F) : F :=
  (((A₂ ^ 2 - A₁ ^ 2)⁻¹ : ℝ) : ℂ) • (((A₂⁻¹ : ℝ) : ℂ) • d₂ - ((A₁⁻¹ : ℝ) : ℂ) • d₁)

theorem sepLin_add (A₁ A₂ : ℝ) (x₁ x₂ y₁ y₂ : F) :
    sepLin A₁ A₂ (x₁ + y₁) (x₂ + y₂) = sepLin A₁ A₂ x₁ x₂ + sepLin A₁ A₂ y₁ y₂ := by
  unfold sepLin; module

theorem sepKerr_add (A₁ A₂ : ℝ) (x₁ x₂ y₁ y₂ : F) :
    sepKerr A₁ A₂ (x₁ + y₁) (x₂ + y₂) = sepKerr A₁ A₂ x₁ x₂ + sepKerr A₁ A₂ y₁ y₂ := by
  unfold sepKerr; module

/-- **Exact closed-form separation of the linear part** from two intensities `A₁² ≠ A₂²`. -/
theorem sepLin_born {A₁ A₂ : ℝ} (h1 : A₁ ≠ 0) (h2 : A₂ ≠ 0) (h : A₁ ^ 2 ≠ A₂ ^ 2) (a b : F) :
    sepLin A₁ A₂ ((A₁ : ℂ) • a + ((A₁ ^ 3 : ℝ) : ℂ) • b) ((A₂ : ℂ) • a + ((A₂ ^ 3 : ℝ) : ℂ) • b) =
      a := by
  have h1' : (A₁ : ℂ) ≠ 0 := by exact_mod_cast h1
  have h2' : (A₂ : ℂ) ≠ 0 := by exact_mod_cast h2
  have h' : (A₂ : ℂ) ^ 2 - (A₁ : ℂ) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (Ne.symm h)
  unfold sepLin
  match_scalars
  all_goals field_simp
  ring

/-- **Exact closed-form separation of the Kerr part** from two intensities `A₁² ≠ A₂²`. -/
theorem sepKerr_born {A₁ A₂ : ℝ} (h1 : A₁ ≠ 0) (h2 : A₂ ≠ 0) (h : A₁ ^ 2 ≠ A₂ ^ 2) (a b : F) :
    sepKerr A₁ A₂ ((A₁ : ℂ) • a + ((A₁ ^ 3 : ℝ) : ℂ) • b)
      ((A₂ : ℂ) • a + ((A₂ ^ 3 : ℝ) : ℂ) • b) = b := by
  have h1' : (A₁ : ℂ) ≠ 0 := by exact_mod_cast h1
  have h2' : (A₂ : ℂ) ≠ 0 := by exact_mod_cast h2
  have h' : (A₂ : ℂ) ^ 2 - (A₁ : ℂ) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (Ne.symm h)
  unfold sepKerr
  match_scalars
  all_goals field_simp
  ring

theorem sepLin_bornData {A₁ A₂ : ℝ} (h1 : A₁ ≠ 0) (h2 : A₂ ≠ 0) (h : A₁ ^ 2 ≠ A₂ ^ 2)
    (η χ : E) : sepLin A₁ A₂ (S.bornData A₁ η χ) (S.bornData A₂ η χ) = S.bornOp η :=
  sepLin_born h1 h2 h _ _

theorem sepKerr_bornData {A₁ A₂ : ℝ} (h1 : A₁ ≠ 0) (h2 : A₂ ≠ 0) (h : A₁ ^ 2 ≠ A₂ ^ 2)
    (η χ : E) : sepKerr A₁ A₂ (S.bornData A₁ η χ) (S.bornData A₂ η χ) = S.bornOp χ :=
  sepKerr_born h1 h2 h _ _

/-- **One intensity cannot separate `(η, χ)`** even at Born level: `(η, χ)` and
`(η + A² χ, 0)` produce identical Born data, and they differ whenever `χ ≠ 0`. -/
theorem bornData_single_intensity_ambiguity (A : ℝ) (η χ : E) :
    S.bornData A η χ = S.bornData A (η + ((A ^ 2 : ℝ) : ℂ) • χ) 0 ∧
      (χ ≠ 0 → (η, χ) ≠ (η + ((A ^ 2 : ℝ) : ℂ) • χ, (0 : E))) := by
  refine ⟨?_, fun hχ hEq => hχ (congrArg Prod.snd hEq)⟩
  simp only [bornData, bornOp, map_add, map_smul, map_zero, add_apply,
    smul_apply, zero_apply, smul_zero, add_zero,
    smul_add, smul_smul]
  congr 2
  push_cast; ring

/-- **Two intensities identify `(η, χ)` at Born level** whenever `K` is injective. -/
theorem bornData_two_intensity_injective {A₁ A₂ : ℝ} (h1 : A₁ ≠ 0) (h2 : A₂ ≠ 0)
    (h : A₁ ^ 2 ≠ A₂ ^ 2) (hK : Injective S.bornOp) {η χ η' χ' : E}
    (hd₁ : S.bornData A₁ η χ = S.bornData A₁ η' χ')
    (hd₂ : S.bornData A₂ η χ = S.bornData A₂ η' χ') : η = η' ∧ χ = χ' := by
  refine ⟨hK ?_, hK ?_⟩
  · rw [← S.sepLin_bornData h1 h2 h η χ, ← S.sepLin_bornData h1 h2 h η' χ', hd₁, hd₂]
  · rw [← S.sepKerr_bornData h1 h2 h η χ, ← S.sepKerr_bornData h1 h2 h η' χ', hd₁, hd₂]

theorem norm_sepLin_le {A₁ A₂ : ℝ} (h1 : 0 < A₁) (h2 : 0 < A₂) (r₁ r₂ : F) :
    ‖sepLin A₁ A₂ r₁ r₂‖ ≤ (A₂ ^ 2 / A₁ * ‖r₁‖ + A₁ ^ 2 / A₂ * ‖r₂‖) / |A₂ ^ 2 - A₁ ^ 2| := by
  unfold sepLin
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
  gcongr
  calc _ ≤ ‖(((A₂ ^ 2 / A₁) : ℝ) : ℂ) • r₁‖ + ‖(((A₁ ^ 2 / A₂) : ℝ) : ℂ) • r₂‖ :=
        norm_sub_le _ _
    _ = A₂ ^ 2 / A₁ * ‖r₁‖ + A₁ ^ 2 / A₂ * ‖r₂‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

theorem norm_sepKerr_le {A₁ A₂ : ℝ} (h1 : 0 < A₁) (h2 : 0 < A₂) (r₁ r₂ : F) :
    ‖sepKerr A₁ A₂ r₁ r₂‖ ≤ (A₁⁻¹ * ‖r₁‖ + A₂⁻¹ * ‖r₂‖) / |A₂ ^ 2 - A₁ ^ 2| := by
  unfold sepKerr
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
  gcongr
  calc _ ≤ ‖((A₂⁻¹ : ℝ) : ℂ) • r₂‖ + ‖((A₁⁻¹ : ℝ) : ℂ) • r₁‖ := norm_sub_le _ _
    _ = A₁⁻¹ * ‖r₁‖ + A₂⁻¹ * ‖r₂‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; ring

/-! ### Section 4: Joint inversion with stability -/

/-- **Joint two-intensity Kerr inversion with stability.** Let `uᵢ` be Kerr fields at
amplitudes `0 < A₁, A₂` with `A₁² ≠ A₂²`, let `dᵢ` be data within `δ` of the exact nonlinear
data, and let `L` be a left inverse of `K`. Then `L (sepLin d₁ d₂)` and `L (sepKerr d₁ d₂)`
recover `η` and `χ` up to `‖L‖` times the separated noise-plus-floor. -/
theorem joint_inversion_stability {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hne : A₁ ^ 2 ≠ A₂ ^ 2) (L : F →L[ℂ] E) (hL : ∀ q, L (S.bornOp q) = q)
    {η χ : E} {ρ₁ ρ₂ : ℝ} {u₁ u₂ : U} (hu₁ : ‖u₁‖ ≤ ρ₁) (hu₂ : ‖u₂‖ ≤ ρ₂)
    (hf₁ : S.IsKerrField A₁ η χ u₁) (hf₂ : S.IsKerrField A₂ η χ u₂) {δ : ℝ} {d₁ d₂ : F}
    (hd₁ : ‖d₁ - S.data η χ u₁‖ ≤ δ) (hd₂ : ‖d₂ - S.data η χ u₂‖ ≤ δ) :
    ‖L (sepLin A₁ A₂ d₁ d₂) - η‖ ≤ ‖L‖ *
        ((A₂ ^ 2 / A₁ * (δ + bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ ρ₁ (A₁ * ‖S.u₀‖)) +
          A₁ ^ 2 / A₂ * (δ + bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ ρ₂ (A₂ * ‖S.u₀‖))) /
            |A₂ ^ 2 - A₁ ^ 2|) ∧
      ‖L (sepKerr A₁ A₂ d₁ d₂) - χ‖ ≤ ‖L‖ *
        ((A₁⁻¹ * (δ + bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ ρ₁ (A₁ * ‖S.u₀‖)) +
          A₂⁻¹ * (δ + bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ ρ₂ (A₂ * ‖S.u₀‖))) /
            |A₂ ^ 2 - A₁ ^ 2|) := by
  set r₁ := d₁ - S.bornData A₁ η χ
  set r₂ := d₂ - S.bornData A₂ η χ
  have hr (A : ℝ) (hA : 0 ≤ A) (ρ : ℝ) (u : U) (hu : ‖u‖ ≤ ρ) (hf : S.IsKerrField A η χ u)
      (d : F) (hd : ‖d - S.data η χ u‖ ≤ δ) :
      ‖d - S.bornData A η χ‖ ≤ δ + bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ ρ (A * ‖S.u₀‖) := by
    calc ‖d - S.bornData A η χ‖ =
          ‖(d - S.data η χ u) + (S.data η χ u - S.bornData A η χ)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hd (S.norm_data_sub_bornData_le hA hu hf))
  have hr₁ := hr A₁ hA₁.le ρ₁ u₁ hu₁ hf₁ d₁ hd₁
  have hr₂ := hr A₂ hA₂.le ρ₂ u₂ hu₂ hf₂ d₂ hd₂
  have hd₁' : d₁ = S.bornData A₁ η χ + r₁ := by simp [r₁]
  have hd₂' : d₂ = S.bornData A₂ η χ + r₂ := by simp [r₂]
  have hsep : 0 < |A₂ ^ 2 - A₁ ^ 2| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  constructor
  · have heq : L (sepLin A₁ A₂ d₁ d₂) - η = L (sepLin A₁ A₂ r₁ r₂) := by
      rw [hd₁', hd₂', sepLin_add, S.sepLin_bornData hA₁.ne' hA₂.ne' hne, map_add, hL]
      abel
    rw [heq]
    refine (L.le_opNorm _).trans ?_
    gcongr
    refine (norm_sepLin_le hA₁ hA₂ r₁ r₂).trans ?_
    gcongr
  · have heq : L (sepKerr A₁ A₂ d₁ d₂) - χ = L (sepKerr A₁ A₂ r₁ r₂) := by
      rw [hd₁', hd₂', sepKerr_add, S.sepKerr_bornData hA₁.ne' hA₂.ne' hne, map_add, hL]
      abel
    rw [heq]
    refine (L.le_opNorm _).trans ?_
    gcongr
    refine (norm_sepKerr_le hA₁ hA₂ r₁ r₂).trans ?_
    gcongr

theorem bornFloor_nonneg {m g e c ρ a : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) : 0 ≤ bornFloor m g e c ρ a := by
  unfold bornFloor fieldDev; positivity

/-- **Two-intensity well-posedness and joint recovery from explicit norm bounds**: the abstract
form of the 3D headline, for any Kerr system with `‖G‖ ≤ g`, `‖M‖ ≤ 1`, `‖u₀‖ ≤ 1` and a left
inverse `L` of `K` with `‖L‖ ≤ 1`. -/
theorem joint_recovery_of_bounds [CompleteSpace U] {g : ℝ} (hG : ‖S.G‖ ≤ g) (hM : ‖S.M‖ ≤ 1)
    (hu₀ : ‖S.u₀‖ ≤ 1) (L : F →L[ℂ] E) (hL : ∀ q, L (S.bornOp q) = q) (hL1 : ‖L‖ ≤ 1)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hne : A₁ ^ 2 ≠ A₂ ^ 2) (η χ : E)
    (hsmall₁ : g * (‖η‖ + 12 * A₁ ^ 2 * ‖χ‖) ≤ 1 / 2)
    (hsmall₂ : g * (‖η‖ + 12 * A₂ ^ 2 * ‖χ‖) ≤ 1 / 2) :
    ∃ u₁ u₂ : U,
      (‖u₁‖ ≤ 2 * A₁ ∧ S.IsKerrField A₁ η χ u₁ ∧
        ∀ v : U, ‖v‖ ≤ 2 * A₁ → S.IsKerrField A₁ η χ v → v = u₁) ∧
      (‖u₂‖ ≤ 2 * A₂ ∧ S.IsKerrField A₂ η χ u₂ ∧
        ∀ v : U, ‖v‖ ≤ 2 * A₂ → S.IsKerrField A₂ η χ v → v = u₂) ∧
      ∀ (δ : ℝ) (d₁ d₂ : F), ‖d₁ - S.data η χ u₁‖ ≤ δ → ‖d₂ - S.data η χ u₂‖ ≤ δ →
        ‖L (sepLin A₁ A₂ d₁ d₂) - η‖ ≤
            (A₂ ^ 2 / A₁ * (δ + bornFloor 1 g ‖η‖ ‖χ‖ (2 * A₁) A₁) +
              A₁ ^ 2 / A₂ * (δ + bornFloor 1 g ‖η‖ ‖χ‖ (2 * A₂) A₂)) / |A₂ ^ 2 - A₁ ^ 2| ∧
        ‖L (sepKerr A₁ A₂ d₁ d₂) - χ‖ ≤
            (A₁⁻¹ * (δ + bornFloor 1 g ‖η‖ ‖χ‖ (2 * A₁) A₁) +
              A₂⁻¹ * (δ + bornFloor 1 g ‖η‖ ‖χ‖ (2 * A₂) A₂)) / |A₂ ^ 2 - A₁ ^ 2| := by
  have hη := norm_nonneg η
  have hχ := norm_nonneg χ
  have hs (A : ℝ) (h : g * (‖η‖ + 12 * A ^ 2 * ‖χ‖) ≤ 1 / 2) :
      ‖S.G‖ * (‖η‖ + 12 * A ^ 2 * ‖χ‖) ≤ 1 / 2 :=
    le_trans (by gcongr) h
  obtain ⟨u₁, ⟨hu₁, hf₁⟩, huniq₁⟩ :=
    S.exists_unique_kerrField_of_norm_u₀_le_one hA₁.le hu₀ η χ (hs A₁ hsmall₁)
  obtain ⟨u₂, ⟨hu₂, hf₂⟩, huniq₂⟩ :=
    S.exists_unique_kerrField_of_norm_u₀_le_one hA₂.le hu₀ η χ (hs A₂ hsmall₂)
  refine ⟨u₁, u₂, ⟨hu₁, hf₁, fun v hv hfv => huniq₁ v ⟨hv, hfv⟩⟩,
    ⟨hu₂, hf₂, fun v hv hfv => huniq₂ v ⟨hv, hfv⟩⟩, fun δ d₁ d₂ hd₁ hd₂ => ?_⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hd₁
  have hJ := S.joint_inversion_stability hA₁ hA₂ hne L hL hu₁ hu₂ hf₁ hf₂ hd₁ hd₂
  have hb (A : ℝ) (hA : 0 < A) :
      bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ (2 * A) (A * ‖S.u₀‖) ≤ bornFloor 1 g ‖η‖ ‖χ‖ (2 * A) A :=
    bornFloor_mono (by positivity) hM (by positivity) hG hη hχ (by positivity)
      (by positivity) (by nlinarith [norm_nonneg S.u₀])
  have hb0 (A : ℝ) (hA : 0 < A) : 0 ≤ bornFloor ‖S.M‖ ‖S.G‖ ‖η‖ ‖χ‖ (2 * A) (A * ‖S.u₀‖) :=
    bornFloor_nonneg (by positivity) (by positivity) hη hχ (by positivity) (by positivity)
  have hb₁ := hb A₁ hA₁
  have hb₂ := hb A₂ hA₂
  have hb0₁ := hb0 A₁ hA₁
  have hb0₂ := hb0 A₂ hA₂
  constructor
  · refine hJ.1.trans ?_
    refine (mul_le_of_le_one_left (div_nonneg (add_nonneg
      (mul_nonneg (by positivity) (add_nonneg hδ hb0₁))
      (mul_nonneg (by positivity) (add_nonneg hδ hb0₂))) (abs_nonneg _)) hL1).trans ?_
    gcongr
  · refine hJ.2.trans ?_
    refine (mul_le_of_le_one_left (div_nonneg (add_nonneg
      (mul_nonneg (by positivity) (add_nonneg hδ hb0₁))
      (mul_nonneg (by positivity) (add_nonneg hδ hb0₂))) (abs_nonneg _)) hL1).trans ?_
    gcongr

/-- **Satisfiability of the smallness hypothesis**: any pair of contrast profiles, scaled by a
small enough `t > 0`, meets `g (t ‖η₀‖ + 12 A² t ‖χ₀‖) ≤ 1/2` at every amplitude `A ≤ A_max`. -/
theorem exists_small_scaling {g e c Amax : ℝ} (hg : 0 ≤ g) (he : 0 ≤ e) (hc : 0 ≤ c) :
    ∃ t : ℝ, 0 < t ∧ ∀ A : ℝ, A ^ 2 ≤ Amax ^ 2 → g * (t * e + 12 * A ^ 2 * (t * c)) ≤ 1 / 2 := by
  set C := g * (e + 12 * Amax ^ 2 * c) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨1 / (2 * C + 1), by positivity, fun A hA => ?_⟩
  have h1 : g * (1 / (2 * C + 1) * e + 12 * A ^ 2 * (1 / (2 * C + 1) * c)) ≤
      1 / (2 * C + 1) * C := by
    rw [hC]
    have : 0 ≤ 1 / (2 * C + 1) := by positivity
    have h12 : 12 * A ^ 2 * c ≤ 12 * Amax ^ 2 * c := by gcongr
    nlinarith [mul_nonneg hg this, mul_le_mul_of_nonneg_left h12 (mul_nonneg hg this)]
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end KerrSystem

/-! ### Section 5: Concrete 3D Kerr Helmholtz instance -/

section Concrete

theorem ae_norm_lInfR3_le {X : Set R3} (u : LInfR3 X) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(u : R3 → ℂ) x‖ ≤ ‖u‖ := by
  have hess : eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X) =
      ENNReal.ofReal ‖u‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (u : R3 → ℂ))
    (μ := (volume : Measure R3).restrict X)] with x hx
  rw [hess, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).mp hx

variable {X : Set R3} (hX : MeasurableSet X)

/-- Pointwise Kerr density `1_X(x) χ(x) |u(x)|²` on `ℝ³`. -/
def kerrRaw (χ : SupportedL2 X hX) (u : LInfR3 X) : R3 → ℂ :=
  X.indicator fun x => (χ : L2R 3) x * ((‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)

theorem kerrRaw_ae_le (χ : SupportedL2 X hX) (u : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3), ‖kerrRaw hX χ u x‖ ≤ ‖u‖ ^ 2 * ‖(χ : L2R 3) x‖ := by
  have h := (ae_restrict_iff' hX).mp (ae_norm_lInfR3_le u)
  filter_upwards [h] with x hx
  by_cases hxX : x ∈ X
  · rw [kerrRaw, indicator_of_mem hxX, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
    exact hx hxX
  · rw [kerrRaw, indicator_of_notMem hxX, norm_zero]; positivity

theorem aestronglyMeasurable_kerrRaw (χ : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (kerrRaw hX χ u) (volume : Measure R3) := by
  have hu : Measurable (u : R3 → ℂ) := (Lp.stronglyMeasurable u).measurable
  have hm : Measurable fun x => ((‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  exact ((Lp.aestronglyMeasurable (χ : L2R 3)).mul hm.aestronglyMeasurable).indicator hX

theorem memLp_kerrRaw (χ : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (kerrRaw hX χ u) 2 (volume : Measure R3) :=
  MemLp.of_le_mul (Lp.memLp (χ : L2R 3)) (aestronglyMeasurable_kerrRaw hX χ u)
    (kerrRaw_ae_le hX χ u)

theorem toLp_kerrRaw_mem (χ : SupportedL2 X hX) (u : LInfR3 X) :
    (memLp_kerrRaw hX χ u).toLp (kerrRaw hX χ u) ∈ SupportedL2 X hX := by
  rw [mem_supportedL2_iff]
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX ((memLp_kerrRaw hX χ u).toLp (kerrRaw hX χ u)),
    (memLp_kerrRaw hX χ u).coeFn_toLp] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, h2, kerrRaw, indicator_of_notMem hx]

/-- **Concrete Kerr intensity multiplier** `χ ↦ 1_X χ |u|²` on `L²_X(ℝ³)`, for `u ∈ L^∞(X)`. -/
def kerrMul (u : LInfR3 X) : SupportedL2 X hX →L[ℂ] SupportedL2 X hX :=
  LinearMap.mkContinuous
    { toFun := fun χ => ⟨(memLp_kerrRaw hX χ u).toLp (kerrRaw hX χ u), toLp_kerrRaw_mem hX χ u⟩
      map_add' := fun χ₁ χ₂ => by
        apply Subtype.ext
        simp only [Submodule.coe_add]
        apply Lp.ext
        filter_upwards [(memLp_kerrRaw hX (χ₁ + χ₂) u).coeFn_toLp,
          Lp.coeFn_add ((memLp_kerrRaw hX χ₁ u).toLp (kerrRaw hX χ₁ u))
            ((memLp_kerrRaw hX χ₂ u).toLp (kerrRaw hX χ₂ u)),
          (memLp_kerrRaw hX χ₁ u).coeFn_toLp, (memLp_kerrRaw hX χ₂ u).coeFn_toLp,
          Lp.coeFn_add (χ₁ : L2R 3) (χ₂ : L2R 3)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ X
        · simp only [kerrRaw, indicator_of_mem hx]
          change ((χ₁ : L2R 3) + (χ₂ : L2R 3)) x * _ = _
          rw [h5, Pi.add_apply]; ring
        · simp [kerrRaw, indicator_of_notMem hx]
      map_smul' := fun c χ => by
        apply Subtype.ext
        simp only [Submodule.coe_smul, RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(memLp_kerrRaw hX (c • χ) u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_kerrRaw hX χ u).toLp (kerrRaw hX χ u)),
          (memLp_kerrRaw hX χ u).coeFn_toLp, Lp.coeFn_smul c (χ : L2R 3)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hx : x ∈ X
        · simp only [kerrRaw, indicator_of_mem hx]
          change (c • (χ : L2R 3)) x * _ = _
          rw [h4, Pi.smul_apply, smul_eq_mul]; ring
        · simp [kerrRaw, indicator_of_notMem hx] }
    (‖u‖ ^ 2)
    fun χ => by
      change ‖(memLp_kerrRaw hX χ u).toLp (kerrRaw hX χ u)‖ ≤ ‖u‖ ^ 2 * ‖(χ : L2R 3)‖
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_kerrRaw hX χ u).coeFn_toLp, kerrRaw_ae_le hX χ u] with x h1 h2
      rw [h1]; exact h2

theorem kerrMul_coeFn (u : LInfR3 X) (χ : SupportedL2 X hX) :
    ((kerrMul hX u χ : SupportedL2 X hX) : R3 → ℂ) =ᵐ[volume] kerrRaw hX χ u := by
  simp only [kerrMul, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_kerrRaw hX χ u).coeFn_toLp

theorem norm_kerrMul_le (u : LInfR3 X) : ‖kerrMul hX u‖ ≤ ‖u‖ ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_kerrMul_sub_le (u v : LInfR3 X) :
    ‖kerrMul hX u - kerrMul hX v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun χ => ?_
  change ‖(kerrMul hX u χ : L2R 3) - (kerrMul hX v χ : L2R 3)‖ ≤
    (‖u‖ + ‖v‖) * ‖u - v‖ * ‖(χ : L2R 3)‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have hu := (ae_restrict_iff' hX).mp (ae_norm_lInfR3_le u)
  have hv := (ae_restrict_iff' hX).mp (ae_norm_lInfR3_le v)
  have huv := (ae_restrict_iff' hX).mp (ae_norm_lInfR3_le (u - v))
  have hsub := (ae_restrict_iff' hX).mp (Lp.coeFn_sub u v)
  filter_upwards [Lp.coeFn_sub (kerrMul hX u χ : L2R 3) (kerrMul hX v χ : L2R 3),
    kerrMul_coeFn hX u χ, kerrMul_coeFn hX v χ, hu, hv, huv, hsub] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.sub_apply, h2, h3]
  by_cases hx : x ∈ X
  · simp only [kerrRaw, indicator_of_mem hx]
    rw [← mul_sub, norm_mul, mul_comm]
    gcongr
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have key : |‖(u : R3 → ℂ) x‖ ^ 2 - ‖(v : R3 → ℂ) x‖ ^ 2| ≤
        (‖(u : R3 → ℂ) x‖ + ‖(v : R3 → ℂ) x‖) * ‖(u : R3 → ℂ) x - (v : R3 → ℂ) x‖ := by
      rw [show ‖(u : R3 → ℂ) x‖ ^ 2 - ‖(v : R3 → ℂ) x‖ ^ 2 =
          (‖(u : R3 → ℂ) x‖ + ‖(v : R3 → ℂ) x‖) * (‖(u : R3 → ℂ) x‖ - ‖(v : R3 → ℂ) x‖) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      exact abs_norm_sub_norm_le _ _
    refine key.trans ?_
    have h8 : ‖(u : R3 → ℂ) x - (v : R3 → ℂ) x‖ ≤ ‖u - v‖ := by
      rw [← Pi.sub_apply, ← h7 hx]; exact h6 hx
    gcongr
    · exact h4 hx
    · exact h5 hx
  · simp only [kerrRaw, indicator_of_notMem hx, sub_zero, norm_zero]; positivity

theorem kerrMul_smul (a : ℝ) (u : LInfR3 X) :
    kerrMul hX ((a : ℂ) • u) = ((a ^ 2 : ℝ) : ℂ) • kerrMul hX u := by
  apply ContinuousLinearMap.ext
  intro χ
  apply Subtype.ext
  rw [smul_apply, Submodule.coe_smul]
  apply Lp.ext
  have hs := (ae_restrict_iff' hX).mp (Lp.coeFn_smul (a : ℂ) u)
  filter_upwards [kerrMul_coeFn hX ((a : ℂ) • u) χ,
    Lp.coeFn_smul ((a ^ 2 : ℝ) : ℂ) (kerrMul hX u χ : L2R 3), kerrMul_coeFn hX u χ, hs]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  by_cases hx : x ∈ X
  · simp only [kerrRaw, indicator_of_mem hx]
    rw [h4 hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    push_cast; ring
  · simp [kerrRaw, indicator_of_notMem hx]

theorem supportedL2_ae_eq_indicator (χ : SupportedL2 X hX) :
    ((χ : L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator ((χ : L2R 3) : R3 → ℂ) := by
  have h := spatialProj_coeFn X hX (χ : L2R 3)
  rwa [spatialProj_apply_of_mem_supportedL2 X hX χ] at h

theorem kerrMul_incidentPlaneWave (k : ℝ) (θ : R3) :
    kerrMul hX (incidentPlaneWave k θ X) = ContinuousLinearMap.id ℂ (SupportedL2 X hX) := by
  apply ContinuousLinearMap.ext
  intro χ
  apply Subtype.ext
  rw [ContinuousLinearMap.id_apply]
  apply Lp.ext
  have hw := (ae_restrict_iff' hX).mp (incidentPlaneWave_coeFn k θ X)
  filter_upwards [kerrMul_coeFn hX (incidentPlaneWave k θ X) χ, hw,
    supportedL2_ae_eq_indicator hX χ] with x h1 h2 h3
  rw [h1]
  by_cases hx : x ∈ X
  · simp only [kerrRaw, indicator_of_mem hx]
    rw [h2 hx, norm_planeWaveFun]; simp
  · rw [kerrRaw, indicator_of_notMem hx, h3, indicator_of_notMem hx]

/-- **Concrete 3D Kerr Helmholtz Lippmann–Schwinger system** on `X ⊆ closedBall 0 R`, with plane
wave `e^{i k ⟨x, θ⟩}`, frequency mask `Y`, and Kerr multiplier `χ ↦ 1_X χ |u|²`. -/
def kerr3DSystem (k : ℝ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    KerrSystem (SupportedL2 X hX) (LInfR3 X) (L2R 3) where
  G := helmholtzVolumeBilin k hX hR hXsub
  M := helmholtzMaskedMeasBilin k θ hX hY
  u₀ := incidentPlaneWave k θ X
  kerr := kerrMul hX
  norm_kerr_le := norm_kerrMul_le hX
  norm_kerr_sub_le := norm_kerrMul_sub_le hX
  kerr_smul := kerrMul_smul hX
  kerr_u₀ := kerrMul_incidentPlaneWave hX k θ

/-- **The Kerr field solves the literal 3D Kerr Lippmann–Schwinger equation** a.e. on `X`:
`u(x) = A e^{i k ⟨x, θ⟩} + k² ∫_X G_k(x - y) (η(y) + χ(y) |u(y)|²) u(y) dy`. -/
theorem kerr3D_lippmannSchwinger_ae (k : ℝ) (θ : R3) {Y : Set R3} (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {A : ℝ}
    {η χ : SupportedL2 X hX} {u : LInfR3 X}
    (hf : (kerr3DSystem k θ hX hY hR hXsub).IsKerrField A η χ u) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X),
      (u : R3 → ℂ) x = (A : ℂ) * planeWaveFun k θ x + ((k ^ 2 : ℝ) : ℂ) *
        ∫ y in X, helmholtzGreen3D k (x - y) *
          (((η : L2R 3) y + (χ : L2R 3) y * ((‖(u : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ)) * u y) := by
  set S := kerr3DSystem k θ hX hY hR hXsub
  set q := S.effContrast η χ u
  have hq : ((q : L2R 3) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun y => (η : L2R 3) y + (χ : L2R 3) y * ((‖(u : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η : L2R 3) (kerrMul hX u χ : L2R 3)),
      ae_restrict_of_ae (kerrMul_coeFn hX u χ), ae_restrict_mem hX] with y h1 h2 hy
    change ((η : L2R 3) + (kerrMul hX u χ : L2R 3)) y = _
    rw [h1, Pi.add_apply, h2, kerrRaw, indicator_of_mem hy]
  filter_upwards [Lp.coeFn_add ((A : ℂ) • incidentPlaneWave k θ X)
      (helmholtzVolumeBilin k hX hR hXsub q u),
    Lp.coeFn_smul (A : ℂ) (incidentPlaneWave k θ X), incidentPlaneWave_coeFn k θ X,
    helmholtzVolumeOp_coeFn k hX hR hXsub q u] with x h1 h2 h3 h4
  have hx : (u : R3 → ℂ) x = (S.lsMap A η χ u : R3 → ℂ) x :=
    congrFun (congrArg (fun w : LInfR3 X => (w : R3 → ℂ)) hf) x
  have hint : (∫ y in X, helmholtzGreen3D k (x - y) * ((q : L2R 3) y * u y)) =
      ∫ y in X, helmholtzGreen3D k (x - y) *
        (((η : L2R 3) y + (χ : L2R 3) y * ((‖(u : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ)) * u y) := by
    refine integral_congr_ae ?_
    filter_upwards [hq] with y hy
    rw [hy]
  rw [hx]
  change (((A : ℂ) • incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub q u :
    LInfR3 X) : R3 → ℂ) x = _
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul, helmholtzVolumeBilin_apply, h4,
    helmholtzVolumeRaw, hint]

/-- Spatial cutoff `f ↦ 1_X f` as a map `L²(ℝ³) →L[ℂ] L²_X`. -/
def spatialRetract : L2R 3 →L[ℂ] SupportedL2 X hX :=
  (spatialProj X hX).codRestrict (SupportedL2 X hX) fun f =>
    (mem_supportedL2_iff X hX _).mpr (congrArg (fun T : L2R 3 →L[ℂ] L2R 3 => T f)
      (spatialProj_mul_self X hX))

theorem spatialRetract_apply (η : SupportedL2 X hX) : spatialRetract hX (η : L2R 3) = η :=
  Subtype.ext (spatialProj_apply_of_mem_supportedL2 X hX η)

theorem norm_spatialRetract_le : ‖spatialRetract hX‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    change ‖spatialProj X hX f‖ ≤ 1 * ‖f‖
    exact ((spatialProj X hX).le_opNorm f).trans (by gcongr; exact norm_spatialProj_le_one X hX)

theorem spatialProj_empty : spatialProj (∅ : Set R3) MeasurableSet.empty = 0 := by
  ext1 f
  rw [zero_apply]
  apply Lp.ext
  filter_upwards [spatialProj_coeFn (∅ : Set R3) MeasurableSet.empty f,
    Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x h1 h2
  rw [h1, h2]; simp

/-- Unmasked data: `P_{∅ᶜ} = id` on `L²(ℝ³)`. -/
theorem spectralProj_compl_empty (f : L2R 3) :
    spectralProj (∅ : Set R3)ᶜ MeasurableSet.empty.compl f = f := by
  have h0 : spectralProj (∅ : Set R3) MeasurableSet.empty = 0 := by
    unfold spectralProj; rw [spatialProj_empty]; simp
  have h := congrArg (fun T : L2R 3 →L[ℂ] L2R 3 => T f)
    (spectralProj_add_compl (∅ : Set R3) MeasurableSet.empty)
  simpa [h0] using h

/-- With unmasked data the spatial cutoff is a norm-one left inverse of the first-Born map. -/
theorem spatialRetract_bornOp (k : ℝ) (θ : R3) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (q : SupportedL2 X hX) :
    spatialRetract hX ((kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).bornOp q) = q := by
  simp only [KerrSystem.bornOp, kerr3DSystem]
  rw [helmholtzMaskedMeasBilin_incidentPlaneWave, spectralProj_compl_empty, spatialRetract_apply]

/-- **Headline: well-posed nonlinear Kerr scattering and two-intensity joint recovery of
`(η, χ)` in 3D.** For a bounded scatterer `X ⊆ closedBall 0 R`, amplitudes `0 < A₁, A₂` with
`A₁² ≠ A₂²`, and contrasts with `k² √(R/(2π)) (‖η‖ + 12 Aᵢ² ‖χ‖) ≤ 1/2`: at each amplitude the
Kerr field exists and is unique in the ball of radius `2 Aᵢ` of `L^∞(X)`, and for any unmasked data
`dᵢ` within `δ` of the exact nonlinear data, the closed-form two-intensity reconstruction recovers
`η` and `χ` up to the separated noise-plus-floor, with floors `bornFloor 1 g ‖η‖ ‖χ‖ (2 Aᵢ) Aᵢ`,
`g = k² √(R/(2π))`, quadratic in the contrasts. -/
theorem kerr3D_joint_recovery (k : ℝ) (θ : R3) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hne : A₁ ^ 2 ≠ A₂ ^ 2) (η χ : SupportedL2 X hX)
    (hsmall₁ : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * (‖η‖ + 12 * A₁ ^ 2 * ‖χ‖) ≤ 1 / 2)
    (hsmall₂ : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * (‖η‖ + 12 * A₂ ^ 2 * ‖χ‖) ≤ 1 / 2) :
    ∃ u₁ u₂ : LInfR3 X,
      (‖u₁‖ ≤ 2 * A₁ ∧
        (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).IsKerrField A₁ η χ u₁ ∧
        ∀ v : LInfR3 X, ‖v‖ ≤ 2 * A₁ →
          (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).IsKerrField A₁ η χ v → v = u₁) ∧
      (‖u₂‖ ≤ 2 * A₂ ∧
        (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).IsKerrField A₂ η χ u₂ ∧
        ∀ v : LInfR3 X, ‖v‖ ≤ 2 * A₂ →
          (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).IsKerrField A₂ η χ v → v = u₂) ∧
      ∀ (δ : ℝ) (d₁ d₂ : L2R 3),
        ‖d₁ - (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).data η χ u₁‖ ≤ δ →
        ‖d₂ - (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).data η χ u₂‖ ≤ δ →
        ‖spatialRetract hX (KerrSystem.sepLin A₁ A₂ d₁ d₂) - η‖ ≤
            (A₂ ^ 2 / A₁ * (δ + KerrSystem.bornFloor 1 (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
                ‖η‖ ‖χ‖ (2 * A₁) A₁) +
              A₁ ^ 2 / A₂ * (δ + KerrSystem.bornFloor 1 (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
                ‖η‖ ‖χ‖ (2 * A₂) A₂)) / |A₂ ^ 2 - A₁ ^ 2| ∧
        ‖spatialRetract hX (KerrSystem.sepKerr A₁ A₂ d₁ d₂) - χ‖ ≤
            (A₁⁻¹ * (δ + KerrSystem.bornFloor 1 (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
                ‖η‖ ‖χ‖ (2 * A₁) A₁) +
              A₂⁻¹ * (δ + KerrSystem.bornFloor 1 (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
                ‖η‖ ‖χ‖ (2 * A₂) A₂)) / |A₂ ^ 2 - A₁ ^ 2| := by
  exact (kerr3DSystem k θ hX MeasurableSet.empty hR hXsub).joint_recovery_of_bounds
    (norm_helmholtzVolumeBilin_le k hX hR hXsub)
    (norm_helmholtzMaskedMeasBilin_le_one k θ hX MeasurableSet.empty)
    (norm_incidentPlaneWave_le_one k θ X) (spatialRetract hX)
    (spatialRetract_bornOp hX k θ hR hXsub) (norm_spatialRetract_le hX) hA₁ hA₂ hne η χ
    hsmall₁ hsmall₂

theorem exists_ne_zero_lInfR3 (hX0 : (volume : Measure R3) X ≠ 0) : ∃ η : LInfR3 X, η ≠ 0 := by
  refine ⟨(memLp_top_const (μ := (volume : Measure R3).restrict X) (1 : ℂ)).toLp _, fun h => ?_⟩
  have h1 := (memLp_top_const (μ := (volume : Measure R3).restrict X) (1 : ℂ)).coeFn_toLp
  rw [h] at h1
  have h3 : ∀ᵐ x ∂((volume : Measure R3).restrict X), False := by
    filter_upwards [h1, Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with x a b
    rw [b] at a
    simp at a
  rw [ae_iff] at h3
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h3
  exact hX0 h3

/-- **Nonvacuity**: on any bounded scatterer of positive volume there are nonzero contrasts
`η, χ ∈ L²_X` meeting the smallness hypotheses of `kerr3D_joint_recovery` at both amplitudes. -/
theorem kerr3D_joint_recovery_nonvacuous (k : ℝ) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hX0 : (volume : Measure R3) X ≠ 0) (A₁ A₂ : ℝ) :
    ∃ η χ : SupportedL2 X hX, η ≠ 0 ∧ χ ≠ 0 ∧
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * (‖η‖ + 12 * A₁ ^ 2 * ‖χ‖) ≤ 1 / 2 ∧
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * (‖η‖ + 12 * A₂ ^ 2 * ‖χ‖) ≤ 1 / 2 := by
  obtain ⟨η₀, hη₀⟩ := exists_ne_zero_lInfR3 hX0
  set p := lInfToSupportedL2 hX hR hXsub η₀
  have hp : p ≠ 0 := fun h =>
    hη₀ (lInfToSupportedL2_injective hX hR hXsub (h.trans (map_zero _).symm))
  obtain ⟨t, ht, hsmall⟩ := KerrSystem.exists_small_scaling
    (g := k ^ 2 * Real.sqrt (R / (2 * Real.pi))) (Amax := |A₁| + |A₂|) (by positivity)
    (norm_nonneg p) (norm_nonneg p)
  have hnorm : ‖((t : ℝ) : ℂ) • p‖ = t * ‖p‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hne : ((t : ℝ) : ℂ) • p ≠ 0 := smul_ne_zero (by exact_mod_cast ht.ne') hp
  refine ⟨((t : ℝ) : ℂ) • p, ((t : ℝ) : ℂ) • p, hne, hne, ?_, ?_⟩
  · rw [hnorm]
    exact hsmall A₁ (by nlinarith [abs_nonneg A₁, abs_nonneg A₂, sq_abs A₁])
  · rw [hnorm]
    exact hsmall A₂ (by nlinarith [abs_nonneg A₁, abs_nonneg A₂, sq_abs A₂])

end Concrete

end MathlibExt.Analysis.Scattering.NonlinearKerrMediumTomography3D
