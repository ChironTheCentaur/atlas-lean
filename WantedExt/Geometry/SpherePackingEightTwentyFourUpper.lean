/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicApproximationAnyDim
public import MathlibExt.Analysis.Fourier.ViazovskaDimEightEigenfuncs
public import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourEigenfuncs
public import WantedExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted

/-!
# Upper bounds `Δ 8 ≤ π⁴/384` and `Δ 24 ≤ π¹²/12!` for the Kepler-file packing density

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Theorem 3.1 and Appendix A;
M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
991--1015, arXiv:1603.04246, Theorem 3; H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and
M. Viazovska, *The sphere packing problem in dimension 24*, Ann. of Math. (2) 185 (2017),
1017--1033, arXiv:1603.06518, Section 4.

`Δ d` here is the density of `KeplerConjectureWanted`: the supremum over sets of centres with
pairwise disjoint open unit balls of the limsup, as `R → ∞`, of the covered fraction of
`B_R(0)`. This file:

* `density_le_of_upperDensity_le`: the Kepler density of a unit packing `X` is at most the
  upper density (`MathlibExt.Geometry.PackingDensityAnyDim`) of the packing of closed unit balls
  about `X`, whose observation centre ranges over all of `ℝ^d`;
* `kepler_Δ_le_of_cohnElkies`: CE2003 Theorem 3.1 for the Kepler `Δ d`, any `d ≥ 1`: a Schwartz
  `f` with `Re f ≤ 0` outside the ball of radius `r`, `Re 𝓕 f ≥ 0`, `Re 𝓕 f(0) > 0` and
  `Re f(0) ≥ 0` gives `Δ d ≤ vol(B_{r/2}) · Re f(0) / Re 𝓕 f(0)`;
* `Δ_eight_le`, `Δ_twentyFour_le`: the upper halves of
  `spherePackingDensityEightTwentyFour`, from Viazovska's function (`r = √2`) and the
  Cohn–Kumar–Miller–Radchenko–Viazovska function (`r = 2`) of the CKMRV development;
* `spherePackingDensityEightTwentyFour_of_lowerBounds`: the AIM statement from the two lower
  bounds `π⁴/384 ≤ Δ 8` (`E₈` attains) and `π¹²/12! ≤ Δ 24` (Leech attains), which are not
  proved here.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem
open MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted

noncomputable section

namespace WantedExt.Geometry.SpherePackingEightTwentyFourUpper

open MathlibExt.Geometry.PackingDensityAnyDim (Packing upperDensity finiteRadiusDensity
  centeredRadiusDensity packingRegion packedBall PositiveRadius spherePackingDensity
  spherePackingDensity_le_of_cohnElkies centeredRadiusDensity_le_one)

variable {d : ℕ}

/-- A Kepler packing `X` as a packing of closed unit balls with disjoint interiors. -/
def toPacking {X : Set (E d)} (hX : IsPacking X) : Packing d :=
  ⟨1, one_pos, X, hX⟩

theorem coveredFraction_nonneg (X : Set (E d)) (R : ℝ) : 0 ≤ coveredFraction X R :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- At a positive radius the covered fraction of `B_R(0)` (open unit balls) is at most the
real value of the fraction covered by the closed unit balls of `toPacking hX`. -/
theorem coveredFraction_le {X : Set (E d)} (hX : IsPacking X) (R : PositiveRadius) :
    coveredFraction X R ≤ (centeredRadiusDensity (toPacking hX) R).toReal := by
  have hball : volume (ball (0 : E d) (R : ℝ)) ≠ ⊤ := measure_ball_ne_top
  have hsub : (⋃ x ∈ X, ball x 1) ∩ ball (0 : E d) R ⊆
      packingRegion (toPacking hX) ∩ ball (0 : E d) R := by
    refine Set.inter_subset_inter_left _ (Set.iUnion₂_subset fun x hx => ?_)
    exact (ball_subset_closedBall).trans
      (Set.subset_biUnion_of_mem (u := packedBall (toPacking hX)) hx)
  have hfin : finiteRadiusDensity (toPacking hX) 0 R ≤ centeredRadiusDensity (toPacking hX) R :=
    le_iSup (fun p => finiteRadiusDensity (toPacking hX) p R) 0
  have htop : centeredRadiusDensity (toPacking hX) R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (centeredRadiusDensity_le_one _ R)
  refine le_trans ?_ (ENNReal.toReal_mono htop hfin)
  rw [finiteRadiusDensity, ENNReal.toReal_div, coveredFraction]
  gcongr
  exact ne_top_of_le_ne_top hball (measure_mono Set.inter_subset_right)

/-- **Kepler density from the upper density.** If the packing of closed unit balls about `X` has
upper density at most `B ≥ 0`, then the Kepler density of `X` is at most `B`. -/
theorem density_le_of_upperDensity_le {X : Set (E d)} (hX : IsPacking X) {B : ℝ} (hB : 0 ≤ B)
    (h : upperDensity (toPacking hX) ≤ ENNReal.ofReal B) : density X ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : upperDensity (toPacking hX) < ENNReal.ofReal (B + ε) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hev : ∀ᶠ R : PositiveRadius in atTop,
      centeredRadiusDensity (toPacking hX) R < ENNReal.ofReal (B + ε) :=
    eventually_lt_of_limsup_lt hlt
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hev
  have hev' : ∀ᶠ R : ℝ in atTop, coveredFraction X R ≤ B + ε := by
    filter_upwards [eventually_ge_atTop (R₀ : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le R₀.2 hR
    have h1 := hR₀ ⟨R, hRpos⟩ hR
    exact (coveredFraction_le hX ⟨R, hRpos⟩).trans
      (ENNReal.toReal_le_of_le_ofReal (by linarith) h1.le)
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop (coveredFraction_nonneg X)) hev'

/-- The empty packing has Kepler density `0`, so the set defining `Δ d` is nonempty. -/
theorem density_empty : density (∅ : Set (E d)) = 0 := by
  have h : coveredFraction (∅ : Set (E d)) = fun _ => 0 := by
    funext R; simp [coveredFraction]
  rw [density, h, limsup_const]

/-- **Bounding `Δ d` packing by packing.** If every Kepler packing has density at most `B`, then
`Δ d ≤ B`. -/
theorem Δ_le {B : ℝ} (h : ∀ X : Set (E d), IsPacking X → density X ≤ B) : Δ d ≤ B := by
  refine csSup_le ⟨0, ∅, fun _ hx => absurd hx (Set.notMem_empty _), density_empty⟩ ?_
  rintro δ ⟨X, hX, rfl⟩
  exact h X hX

/-- **Cohn–Elkies bound for the Kepler `Δ d`** (CE2003 Theorem 3.1 with Appendix A), every
`d ≥ 1`. If a Schwartz `f : ℝ^d → ℂ` has `Re f(y) ≤ 0` for `‖y‖ ≥ r > 0`, `Re 𝓕 f ≥ 0`
everywhere, `Re 𝓕 f(0) > 0` and `Re f(0) ≥ 0`, then
`Δ d ≤ vol(B_{r/2}) · Re f(0) / Re 𝓕 f(0)`. -/
theorem kepler_Δ_le_of_cohnElkies [NeZero d] {r : ℝ} (hr : 0 < r) (f : 𝓢(E d, ℂ))
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) (hf0 : 0 ≤ (f 0).re) :
    Δ d ≤ (volume (ball (0 : E d) (r / 2))).toReal * (f 0).re / (𝓕 (⇑f) 0).re := by
  refine Δ_le fun X hX => density_le_of_upperDensity_le hX (by positivity) ?_
  exact (le_iSup (fun P : Packing d => upperDensity P) (toPacking hX)).trans
    (spherePackingDensity_le_of_cohnElkies hr f hf hFf hF0)

/-- A real Schwartz function as a complex one. -/
def toComplex (f : 𝓢(E d, ℝ)) : 𝓢(E d, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM f

theorem toComplex_apply (f : 𝓢(E d, ℝ)) (x : E d) : toComplex f x = (f x : ℂ) := rfl

/-- **Cohn–Elkies bound from a normalized real auxiliary function.** A real Schwartz `f` on
`ℝ^d` with `f(0) = 𝓕 f(0) = 1`, `f ≤ 0` outside the ball of radius `r` and `Re 𝓕 f ≥ 0`
gives `Δ d ≤ vol(B_{r/2})`. -/
theorem kepler_Δ_le_volume_ball [NeZero d] {r : ℝ} (hr : 0 < r) (f : 𝓢(E d, ℝ))
    (hf0 : f 0 = 1) (hF0 : 𝓕 (fun x => (f x : ℂ)) 0 = 1) (hf : ∀ x, r ≤ ‖x‖ → f x ≤ 0)
    (hFf : ∀ ξ, 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re) :
    Δ d ≤ (volume (ball (0 : E d) (r / 2))).toReal := by
  have hF : (⇑(toComplex f)) = fun x => (f x : ℂ) := rfl
  have h := kepler_Δ_le_of_cohnElkies hr (toComplex f)
    (fun y hy => by rw [toComplex_apply, Complex.ofReal_re]; exact hf y hy)
    (by rw [hF]; exact hFf) (by rw [hF, hF0]; norm_num)
    (by rw [toComplex_apply, hf0]; norm_num)
  simpa [hF, hF0, hf0] using h

/-- **Viazovska's upper bound:** `Δ 8 ≤ π⁴/384`. -/
theorem Δ_eight_le : Δ 8 ≤ Real.pi ^ 4 / 384 := by
  obtain ⟨f, -, hf0, hF0, hf, hFf⟩ :=
    MathlibExt.Analysis.Fourier.ViazovskaDimEight.exists_cohnElkiesFunction_dimEight
  refine (kepler_Δ_le_volume_ball (Real.sqrt_pos.2 two_pos) f hf0 hF0 hf
    fun ξ => (hFf ξ).2).trans (le_of_eq ?_)
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp)]
  have hs : Real.sqrt 2 / 2 ≥ 0 := by positivity
  have h8 : Real.sqrt 2 ^ 8 = 16 := by
    rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_pow, h8]
  norm_num [Nat.factorial]
  ring

/-- **Cohn–Kumar–Miller–Radchenko–Viazovska upper bound:** `Δ 24 ≤ π¹²/12!`. -/
theorem Δ_twentyFour_le : Δ 24 ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  obtain ⟨f, -, hf0, hF0, hf, hFf⟩ :=
    MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour.exists_cohnElkiesFunction_dimTwentyFour
  refine (kepler_Δ_le_volume_ball two_pos f hf0 hF0 hf fun ξ => (hFf ξ).2).trans (le_of_eq ?_)
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 12) (by simp)]
  norm_num [ENNReal.toReal_ofReal, Real.pi_pos.le]
  positivity

/-- **The AIM statement from the two lower bounds.** If the `E₈` packing shows
`π⁴/384 ≤ Δ 8` and the Leech packing shows `π¹²/12! ≤ Δ 24`, then
`spherePackingDensityEightTwentyFour` holds. -/
theorem spherePackingDensityEightTwentyFour_of_lowerBounds (h8 : Real.pi ^ 4 / 384 ≤ Δ 8)
    (h24 : Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ≤ Δ 24) :
    spherePackingDensityEightTwentyFour :=
  ⟨le_antisymm Δ_eight_le h8, le_antisymm Δ_twentyFour_le h24⟩

end WantedExt.Geometry.SpherePackingEightTwentyFourUpper
