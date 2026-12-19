/-
Copyright (c) 2024 Sidharth Hariharan, Gareth Ma (the definitions of sphere packings and their
density, transcribed from Sphere-Packing-Lean); Copyright (c) 2026 Manvir Jaswal (the statements of
Theorems 1.1, 1.2 and Corollary 1.3 and the hypotheses of the dimension-four package).
Released under Apache 2.0 license; see the NOTICE section of the module docstring.
-/

module

public import MathlibExt.Geometry.PeriodicApproximation
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import WantedExt.Geometry.SpherePackingDensityFourWanted
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.CheckDefs
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.TriChecks
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.LineCertDefs
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTest
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassACheck
public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.Defs
public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.BoxData
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.FileCheck
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Files
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.CaptureDataOrbit
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Theorem612
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.FromCertificates
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Pair2624Explicit

/-!
# Sphere packing in dimension four (Jaswal 2026): definitions bridge and Wanted capstone

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026),
doi:10.5281/zenodo.25255648; Lean and certificate packages doi:10.5281/zenodo.25255650
(Apache-2.0), files `D4Packing/Basic/Defs.lean`, `D4Packing/Basic/DensityStatement.lean`,
`D4Packing/Main.lean`, `D4Packing/Hypotheses/*.lean`, `D4Packing/Engine/Radial/Tammes.lean` and
`HYPOTHESES.md`. See also K. Li, arXiv:2612.02146 (2026).

The package is not a `module` and is pinned to Lean 4.35, so it cannot be imported here. This
file restates what is needed of it and joins it to `SpherePackingDensityFourWanted`.

* **(a) Definitions bridge.** `SpherePacking`, `PeriodicSpherePacking`, `SpherePacking.density`,
  `SpherePackingConstant` and `D4set` are the package's definitions, restated. The package's
  density is centred at `0` with open balls; the ATLAS `upperDensity` takes the supremum over
  all observation centres with closed balls, so the two differ packing by packing. What is proved:
  `toPacking` / `ofPacking` identify the two kinds of packing; `density_le_upperDensity` (every
  packing); `upperDensity_le_density_of_isPeriodic` (periodic packings, by moving the observation
  centre into a fundamental cell); and, with `periodicApproximation_wanted`, the constants agree:
  `spherePackingConstant_four_eq : SpherePackingConstant 4 = spherePackingDensity4`.
* **(b) Wanted targets.** `Theorem11`, `SpherePackingConstantFour`, `Theorem12` and
  `Corollary13` are the statements of `D4Packing/Main.lean`, as `Prop` definitions (not proved
  here). `spherePackingDensity4_eq_of` turns `SpherePackingConstantFour` into
  `spherePackingDensity4 = π²/16`, which implies the Wanted bounds of
  `SpherePackingDensityFourWanted` (`upperBound_dLOV2014_of`).
* **(c) Hypotheses and capstone, statement only.** `JaswalHypotheses C` has one field per field
  of the package's `Hypotheses.CertificateChecks` (34) and the two `Radial.TammesValues` facts.
  The two Tammes facts are restated verbatim (`Tammes7`, `Tammes8`). All 34 checks are restated
  with the package's own definitions, ported token for token into `MathlibExt`: the four reduction
  checks `D4Packing.Reduction.NearCheck`, `MixedACheck`, `MixedBCheck`, `ThirtyThreeCheck`
  (`…/Reduction/CheckDefs.lean`), the three grid tests `D4Packing.Bridge.TriM9Check`,
  `TriM10Check`, `TriM11Check` (`…/Stability/TriChecks.lean`), `D4Packing.Bridge.LineRowsCheck`,
  `ExclChecks` (`…/Stability/LineCertDefs.lean`), the scalar sign test
  `D4Packing.Scalar.Ineq25Check` (`…/WeightedFlags/IntegralTest.lean`), the class A capture check
  `SpherePackingDimensionFour.Capture.CapADataCheck` (`…/Capture/ClassACheck.lean`), the two
  rounding-search covers `C26CoverCheck`, `C18CoverCheck` (`…/RoundingSearch/Defs.lean`), the box
  check `D4Packing.Bridge.BoxesCheck` (`…/Stability/BoxData.lean`), the three slice-file checks
  `lo`, `hi`, `top` (`Capture.Files.SliceFileCoeff` on the package's `data/slices` files,
  `…/Capture/FileCheck.lean`, `…/Capture/Files.lean`), the 16 case certificates
  (`CasePairsData.Cert2302F` … `Cert2624F2`, `CasePairs.RadCert3121`, `LevelCert2920`,
  `…/Cases/Pairs/`) and the class B capture check `Capture.Files.CapBDataCheck`
  (`…/Capture/CaptureData.lean`). By Sky's directive of 2026-12-18 the field `captureB` is the
  disjunction `CapBDataCheck ∨ C.capBOrbit`: Jaswal's literal check, or another certificate
  `C.capBOrbit` of the class B rows (to be `CapBOrbitDataCheck`), which counts only through the
  explicit open contract `JaswalCapBContract C` (`Capture.Files.CapBOrbitSound C.capBOrbit`); with
  `C.capBOrbit = False` the field is the package's. `JaswalCapstone C` is
  `JaswalHypotheses C → Theorem11 ∧ Theorem12`; it is the package's conditional theorem when
  `C.capBOrbit` is `False` (and follows from it whenever `JaswalCapBContract C` holds), and for
  every `C` it follows from the unconditional `Theorem11 ∧ Theorem12`. `JaswalOpen C` lists what
  is not yet proved in ATLAS: `captureB`, the 22 restated checks `mixedA`, `mixedB`, `scalar`,
  `captureA`, `cover26`, `lo`, `hi`, `top` and 14 of the 16 case certificates, and `Tammes7`. The
  other eleven restated checks (`tri9`, `tri10`, `tri11`, `lines`, `exclusions`, `boxes`,
  `cover18`, `near`, `thirtyThree`, `radial`, `level`) and `Tammes8` are proved, and
  `SpherePackingDimensionFourJaswalChecks` reduces `JaswalHypotheses C` to `JaswalOpen C`.

NOTICE: the definitions of part (a) are those of Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, commit 9cc76ab7, file
`SpherePacking/Basic/SpherePacking.lean`), by S. Hariharan and G. Ma, as transcribed in the
package by M. Jaswal; the statements of parts (b) and (c) are M. Jaswal's. Both under the
Apache License 2.0. Changes: names are put in this file's namespace, `LinearMap.intCast` and
`Submodule.evenLatticeInt` / `evenLattice` become `intCastLinearMap`, `evenLatticeInt`,
`evenLattice`, and docstrings are ours.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

namespace WantedExt.Geometry.SpherePackingDimensionFourJaswal

/-! ## (a) The package's definitions -/

section Definitions

/-- **Sphere packing (package definition).** A set of centres in `ℝ^d` at mutual distances at
least `separation > 0`; its balls have radius `separation / 2`.

Source: Jaswal package `D4Packing/Basic/Defs.lean`, from Sphere-Packing-Lean. -/
structure SpherePacking (d : ℕ) where
  centers : Set (EuclideanSpace ℝ (Fin d))
  separation : ℝ
  separation_pos : 0 < separation := by positivity
  centers_dist : Pairwise (separation ≤ dist · · : centers → centers → Prop)

/-- **Periodic sphere packing (package definition).** A sphere packing whose set of centres is
invariant under translation by a lattice of `ℝ^d` (a discrete subgroup of full rank).

Source: Jaswal package `D4Packing/Basic/Defs.lean`, from Sphere-Packing-Lean. -/
structure PeriodicSpherePacking (d : ℕ) extends SpherePacking d where
  lattice : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  lattice_action : ∀ ⦃x y⦄, x ∈ lattice → y ∈ centers → x + y ∈ centers
  lattice_discrete : DiscreteTopology lattice := by infer_instance
  lattice_isZLattice : IsZLattice ℝ lattice := by infer_instance

variable {d : ℕ}

/-- The union of the open balls of radius `separation / 2` about the centres. -/
abbrev SpherePacking.balls (S : SpherePacking d) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ x : S.centers, ball (x : EuclideanSpace ℝ (Fin d)) (S.separation / 2)

/-- The fraction of the open ball `B(0, R)` covered by the balls of the packing. -/
def SpherePacking.finiteDensity (S : SpherePacking d) (R : ℝ) : ℝ≥0∞ :=
  volume (S.balls ∩ ball 0 R) / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R))

/-- **Density (package definition).** `limsup_{R → ∞}` of the finite density, observation ball
centred at `0`: the upper density of the paper. -/
def SpherePacking.density (S : SpherePacking d) : ℝ≥0∞ :=
  limsup S.finiteDensity atTop

/-- The supremum of the densities of all periodic packings in `ℝ^d`. -/
def PeriodicSpherePackingConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : PeriodicSpherePacking d, S.density

/-- **Sphere packing constant (package definition).** The supremum of the densities of all
packings in `ℝ^d`. -/
def SpherePackingConstant (d : ℕ) : ℝ≥0∞ :=
  ⨆ S : SpherePacking d, S.density

/-- The coordinatewise cast `(ι → ℤ) → (ι → R)` as a `ℤ`-linear map (package
`LinearMap.intCast`). -/
@[simps]
def intCastLinearMap {ι : Type*} (R : Type*) [Ring R] : (ι → ℤ) →ₗ[ℤ] (ι → R) where
  toFun f := fun i ↦ Int.cast (f i)
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

/-- `evenLatticeInt n = {v ∈ ℤⁿ : Σ vᵢ even}` (package `Submodule.evenLatticeInt`). -/
def evenLatticeInt (n : ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∑ i, v i ≡ 0 [PMOD 2]}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    simpa using ha.add hb
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    have := (ha.zsmul (z := c)).of_zsmul
    simpa [Finset.mul_sum] using this

/-- The vectors of `ℤⁿ` with even coordinate sum, as vectors with entries in `R` (package
`Submodule.evenLattice`). -/
def evenLattice (R : Type*) (n : ℕ) [Ring R] : Submodule ℤ (Fin n → R) :=
  (evenLatticeInt n).map (intCastLinearMap R)

/-- **The point set `√2 D₄`** `= {√2 v : v ∈ ℤ⁴, v₁ + v₂ + v₃ + v₄ even}` (package
`D4set`). -/
def D4set : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ v ∈ evenLattice ℝ 4, x = √2 • (WithLp.equiv 2 (Fin 4 → ℝ)).symm v}

end Definitions

/-! ## (a) The bridge to `SpherePackingDensityFourWanted` -/

section Bridge

/-- The ATLAS packing with the same centres and radius `separation / 2`. -/
def toPacking (S : SpherePacking 4) : Packing where
  radius := S.separation / 2
  radius_pos := half_pos S.separation_pos
  centers := S.centers
  interior_disjoint := by
    intro x hx y hy hne
    refine Set.disjoint_left.2 fun v hvx hvy => ?_
    have h := S.centers_dist (i := ⟨x, hx⟩) (j := ⟨y, hy⟩)
      (fun h => hne (congrArg Subtype.val h))
    rw [mem_ball] at hvx hvy
    have : dist x y < S.separation := by
      calc dist x y ≤ dist v x + dist v y := dist_triangle_left x y v
        _ < S.separation / 2 + S.separation / 2 := add_lt_add hvx hvy
        _ = S.separation := by ring
    exact absurd h (not_le.2 this)

/-- Distinct centres of an ATLAS packing are at distance at least twice the radius. -/
theorem two_mul_radius_le_dist (P : Packing) {x y : Space} (hx : x ∈ P.centers)
    (hy : y ∈ P.centers) (hne : x ≠ y) : 2 * P.radius ≤ dist x y := by
  by_contra h
  push Not at h
  have hd := P.interior_disjoint hx hy hne
  set m : Space := midpoint ℝ x y
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm, dist_left_midpoint]; simp; ring
  have hmy : dist m y = dist x y / 2 := by
    rw [dist_comm, dist_right_midpoint]; simp; ring
  have h1 : m ∈ ball x P.radius := by rw [mem_ball, hmx]; linarith
  have h2 : m ∈ ball y P.radius := by rw [mem_ball, hmy]; linarith
  exact Set.disjoint_left.1 hd h1 h2

/-- The package packing with the same centres and separation `2 · radius`. -/
def ofPacking (P : Packing) : SpherePacking 4 where
  centers := P.centers
  separation := 2 * P.radius
  separation_pos := by have := P.radius_pos; positivity
  centers_dist := fun i j hij =>
    two_mul_radius_le_dist P i.2 j.2 (fun h => hij (Subtype.ext h))

@[simp] theorem toPacking_centers (S : SpherePacking 4) : (toPacking S).centers = S.centers := rfl

@[simp] theorem toPacking_radius (S : SpherePacking 4) :
    (toPacking S).radius = S.separation / 2 := rfl

@[simp] theorem ofPacking_centers (P : Packing) : (ofPacking P).centers = P.centers := rfl

@[simp] theorem ofPacking_separation (P : Packing) :
    (ofPacking P).separation = 2 * P.radius := rfl

/-- The open balls of the package packing lie in the closed balls of the ATLAS packing. -/
theorem balls_subset_packingRegion (S : SpherePacking 4) :
    S.balls ⊆ packingRegion (toPacking S) := by
  intro v hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨c, hc⟩ := hv
  exact Set.mem_biUnion c.2 (ball_subset_closedBall hc)

/-- The closed balls of an ATLAS packing differ from the open balls of the package packing by
a null set, inside any set `A`. -/
theorem volume_packingRegion_inter_le (P : Packing) (A : Set Space) :
    volume (packingRegion P ∩ A) ≤ volume ((ofPacking P).balls ∩ A) := by
  have hsub : packingRegion P ∩ A ⊆
      ((ofPacking P).balls ∩ A) ∪ ⋃ c ∈ P.centers, sphere c P.radius := by
    rintro v ⟨hv, hA⟩
    obtain ⟨c, hc, hvc⟩ := Set.mem_iUnion₂.1 hv
    rcases (mem_closedBall.1 hvc).lt_or_eq with hlt | heq
    · refine Or.inl ⟨?_, hA⟩
      refine Set.mem_iUnion.2 ⟨⟨c, hc⟩, ?_⟩
      change v ∈ ball c (2 * P.radius / 2)
      rw [mem_ball]; linarith
    · exact Or.inr (Set.mem_biUnion hc (mem_sphere.2 heq))
  have hnull : volume (⋃ c ∈ P.centers, sphere c P.radius) = 0 :=
    (measure_biUnion_null_iff (centers_countable P)).2 fun c _ => Measure.addHaar_sphere _ c _
  calc volume (packingRegion P ∩ A)
      ≤ volume (((ofPacking P).balls ∩ A) ∪ ⋃ c ∈ P.centers, sphere c P.radius) :=
        measure_mono hsub
    _ ≤ volume ((ofPacking P).balls ∩ A) + volume (⋃ c ∈ P.centers, sphere c P.radius) :=
        measure_union_le _ _
    _ = volume ((ofPacking P).balls ∩ A) := by rw [hnull, add_zero]

/-- Positive radii tend to infinity with their values. -/
theorem tendsto_val_atTop : Tendsto (fun R : PositiveRadius => (R : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.2 fun x => ⟨⟨max x 1, by positivity⟩, fun R hR =>
    (le_max_left x 1).trans (Subtype.coe_le_coe.2 hR)⟩

/-- `atTop` on `ℝ` is the image of `atTop` on the positive radii. -/
theorem atTop_le_map_val :
    (atTop : Filter ℝ) ≤ map (fun R : PositiveRadius => (R : ℝ)) atTop := by
  intro s hs
  rw [mem_map, mem_atTop_sets] at hs
  obtain ⟨R₀, h⟩ := hs
  exact mem_atTop_sets.2 ⟨R₀.1, fun x hx => h ⟨x, R₀.2.trans_le hx⟩ hx⟩

/-- **Package density ≤ ATLAS upper density.** The package's density (observation ball centred at
`0`) is at most the ATLAS upper density (supremum over all observation centres). -/
theorem density_le_upperDensity (S : SpherePacking 4) :
    S.density ≤ upperDensity (toPacking S) := by
  have hpt : ∀ R : PositiveRadius,
      S.finiteDensity R ≤ centeredRadiusDensity (toPacking S) R := fun R =>
    calc S.finiteDensity R
        ≤ finiteRadiusDensity (toPacking S) 0 R :=
          ENNReal.div_le_div_right
            (measure_mono (Set.inter_subset_inter_left _ (balls_subset_packingRegion S))) _
      _ ≤ centeredRadiusDensity (toPacking S) R :=
          le_iSup (fun p => finiteRadiusDensity (toPacking S) p R) 0
  calc S.density = limsup S.finiteDensity atTop := rfl
    _ ≤ limsup S.finiteDensity (map (fun R : PositiveRadius => (R : ℝ)) atTop) :=
        limsup_le_limsup_of_le atTop_le_map_val
    _ = limsup (fun R : PositiveRadius => S.finiteDensity R) atTop :=
        (limsup_comp S.finiteDensity (fun R : PositiveRadius => (R : ℝ)) atTop).symm
    _ ≤ limsup (centeredRadiusDensity (toPacking S)) atTop :=
        limsup_le_limsup (Eventually.of_forall hpt)
    _ = upperDensity (toPacking S) := rfl

/-- The package's sphere packing constant in `ℝ⁴` is at most `Δ₄`. -/
theorem spherePackingConstant_four_le : SpherePackingConstant 4 ≤ spherePackingDensity4 :=
  iSup_le fun S => (density_le_upperDensity S).trans (le_iSup upperDensity (toPacking S))

section Periodic

variable (P : Packing) (b : Module.Basis (Fin 4) ℝ Space) (offsets : Finset Space)
  (hP : P.centers = ⋃ c ∈ offsets,
    (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space))
include hP

/-- The centres of a periodic packing are invariant under its lattice. -/
theorem add_mem_centers {x w : Space} (hx : x ∈ P.centers)
    (hw : w ∈ Submodule.span ℤ (Set.range b)) : x + w ∈ P.centers := by
  rw [hP] at hx ⊢
  obtain ⟨c, hc, v, hv, rfl⟩ := Set.mem_iUnion₂.1 hx |>.imp fun c => Exists.imp fun _ h => h
  · exact Set.mem_iUnion₂.2 ⟨c, hc, v + w, Submodule.add_mem _ hv hw, by simp [add_assoc]⟩

/-- The region of a periodic packing is invariant under its lattice. -/
theorem preimage_add_packingRegion {w : Space} (hw : w ∈ Submodule.span ℤ (Set.range b)) :
    (fun y => y + w) ⁻¹' packingRegion P = packingRegion P := by
  ext y
  simp only [Set.mem_preimage, packingRegion, packedBall, Set.mem_iUnion, mem_closedBall,
    exists_prop]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c + -w, add_mem_centers P b offsets hP hc (Submodule.neg_mem _ hw), ?_⟩
    rwa [show y = (y + w) + -w by abel, dist_add_right]
  · rintro ⟨c, hc, h⟩
    exact ⟨c + w, add_mem_centers P b offsets hP hc hw, by rwa [dist_add_right]⟩

/-- **Moving the observation centre into a fundamental cell.** There is `D ≥ 0` with
`vol(U ∩ B(p, R)) ≤ vol(U ∩ B(0, R + D))` for every `p` and `R`. -/
theorem exists_volume_inter_ball_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : Space) (R : ℝ),
      volume (packingRegion P ∩ ball p R) ≤ volume (packingRegion P ∩ ball 0 (R + D)) := by
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.1 (ZSpan.fundamentalDomain_isBounded b)
  refine ⟨max D 0, le_max_right _ _, fun p R => ?_⟩
  set w : Space := (ZSpan.floor b p : Space)
  have hw : w ∈ Submodule.span ℤ (Set.range b) := (ZSpan.floor b p).2
  have hpw : ‖p - w‖ ≤ max D 0 :=
    (hD _ (ZSpan.fract_mem_fundamentalDomain b p)).trans (le_max_left _ _)
  have hpre : (fun y => y + w) ⁻¹' (packingRegion P ∩ ball p R) =
      packingRegion P ∩ ball (p - w) R := by
    rw [Set.preimage_inter, preimage_add_packingRegion P b offsets hP hw]
    congr 1
    ext y
    simp only [Set.mem_preimage, mem_ball]
    rw [show p = (p - w) + w by abel, dist_add_right]
    simp
  calc volume (packingRegion P ∩ ball p R)
      = volume ((fun y => y + w) ⁻¹' (packingRegion P ∩ ball p R)) :=
        (measure_preimage_add_right _ _ _).symm
    _ = volume (packingRegion P ∩ ball (p - w) R) := by rw [hpre]
    _ ≤ volume (packingRegion P ∩ ball 0 (R + max D 0)) := by
        refine measure_mono (Set.inter_subset_inter_right _ fun y hy => ?_)
        rw [mem_ball] at hy ⊢
        calc dist y 0 ≤ dist y (p - w) + dist (p - w) 0 := dist_triangle _ _ _
          _ < R + max D 0 := by rw [dist_zero_right]; linarith

end Periodic

/-- The volume ratio `vol B(0, R + D) / vol B(0, R) = ((R + D) / R)⁴`. -/
theorem volume_ball_div_volume_ball {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    volume (ball (0 : Space) (R + D)) / volume (ball (0 : Space) R) =
      ENNReal.ofReal (((R + D) / R) ^ 4) := by
  have hV : 0 < (volume (ball (0 : Space) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_ne_top
  rw [MathlibExt.Geometry.PeriodicApproximation.volume_ball_eq 0 (by linarith),
    MathlibExt.Geometry.PeriodicApproximation.volume_ball_eq 0 hR.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- **ATLAS upper density ≤ package density, for periodic packings.** For a periodic packing the
supremum over observation centres costs nothing in the limit: every centre can be moved into a
bounded fundamental cell, and `((R + D) / R)⁴ → 1`. -/
theorem upperDensity_le_density_of_isPeriodic (P : Packing) (hP : P.IsPeriodic) :
    upperDensity P ≤ (ofPacking P).density := by
  obtain ⟨b, offsets, hPc⟩ := hP
  obtain ⟨D, hD, hvol⟩ := exists_volume_inter_ball_le P b offsets hPc
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  set F : PositiveRadius → ℝ≥0∞ := fun R => finiteRadiusDensity P 0 R
  set s : PositiveRadius → PositiveRadius := fun R => ⟨R + D, by have := R.2; linarith⟩
  set c : PositiveRadius → ℝ≥0∞ := fun R => ENNReal.ofReal (((R + D) / R) ^ 4)
  have hpt : ∀ R : PositiveRadius, centeredRadiusDensity P R ≤ (F ∘ s) R * c R := by
    intro R
    refine iSup_le fun p => ?_
    have hR := R.2
    have hb0 : volume (ball (0 : Space) (R + D)) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 (by linarith)).ne'
    have hbt : volume (ball (0 : Space) (R + D)) ≠ ⊤ := measure_ball_ne_top
    calc finiteRadiusDensity P p R
        = volume (packingRegion P ∩ ball p R) / volume (ball (0 : Space) R) := by
          rw [finiteRadiusDensity, Measure.addHaar_ball_center]
      _ ≤ volume (packingRegion P ∩ ball 0 (R + D)) / volume (ball (0 : Space) R) :=
          ENNReal.div_le_div_right (hvol p R) _
      _ = (volume (packingRegion P ∩ ball 0 (R + D)) / volume (ball (0 : Space) (R + D))) *
            (volume (ball (0 : Space) (R + D)) / volume (ball (0 : Space) R)) := by
          simp only [div_eq_mul_inv, mul_assoc]
          rw [← mul_assoc (volume (ball (0 : Space) (R + D)))⁻¹,
            ENNReal.inv_mul_cancel hb0 hbt, one_mul]
      _ = (F ∘ s) R * c R := by
          rw [volume_ball_div_volume_ball hR hD]; rfl
  have hc : Tendsto c atTop (nhds 1) := by
    have h : Tendsto (fun R : PositiveRadius => ((R + D) / R : ℝ) ^ 4) atTop (nhds 1) := by
      have h1 : Tendsto (fun R : PositiveRadius => (1 + D / R : ℝ) ^ 4) atTop (nhds 1) := by
        simpa using (((tendsto_const_nhds (x := D)).div_atTop tendsto_val_atTop).const_add
          1).pow 4
      refine h1.congr fun R => ?_
      have := R.2
      congr 1
      field_simp
    simpa using ENNReal.tendsto_ofReal h
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_atTop.2 fun R₀ => ⟨R₀, fun R hR => Subtype.coe_le_coe.1 (by
      change (R₀ : ℝ) ≤ R + D
      have := Subtype.coe_le_coe.2 hR
      linarith)⟩
  have hFs : limsup (F ∘ s) atTop ≤ limsup F atTop := by
    rw [limsup_comp]; exact limsup_le_limsup_of_le hs
  have hF : limsup F atTop ≤ (ofPacking P).density := by
    calc limsup F atTop
        ≤ limsup (fun R : PositiveRadius => (ofPacking P).finiteDensity R) atTop :=
          limsup_le_limsup (Eventually.of_forall fun R =>
            ENNReal.div_le_div_right (volume_packingRegion_inter_le P _) _)
      _ = limsup (ofPacking P).finiteDensity (map (fun R : PositiveRadius => (R : ℝ)) atTop) :=
          limsup_comp (ofPacking P).finiteDensity (fun R : PositiveRadius => (R : ℝ)) atTop
      _ ≤ limsup (ofPacking P).finiteDensity atTop := limsup_le_limsup_of_le tendsto_val_atTop
      _ = (ofPacking P).density := rfl
  calc upperDensity P = limsup (centeredRadiusDensity P) atTop := rfl
    _ ≤ limsup ((F ∘ s) * c) atTop := limsup_le_limsup (Eventually.of_forall hpt)
    _ ≤ limsup (F ∘ s) atTop * limsup c atTop :=
        ENNReal.limsup_mul_le' (Or.inr (by rw [hc.limsup_eq]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hc.limsup_eq]; exact one_ne_zero))
    _ = limsup (F ∘ s) atTop := by rw [hc.limsup_eq, mul_one]
    _ ≤ (ofPacking P).density := hFs.trans hF

/-- **The two sphere packing constants of `ℝ⁴` agree.** The package's `SpherePackingConstant 4`
(densities centred at `0`) equals the ATLAS `Δ₄` (densities with the supremum over observation
centres). Uses `periodicApproximation_wanted` (CE2003 Appendix A, proved in ATLAS). -/
theorem spherePackingConstant_four_eq : SpherePackingConstant 4 = spherePackingDensity4 := by
  refine le_antisymm spherePackingConstant_four_le (ENNReal.le_of_forall_pos_le_add ?_)
  intro ε hε _
  obtain ⟨P, hPer, hP⟩ := periodicApproximation_wanted (ε : ℝ) (by exact_mod_cast hε)
  calc spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε := hP
    _ ≤ (ofPacking P).density + ε := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact add_le_add_left (upperDensity_le_density_of_isPeriodic P hPer) _
    _ ≤ SpherePackingConstant 4 + ε :=
        add_le_add_left (le_iSup (fun S : SpherePacking 4 => S.density) (ofPacking P)) _

end Bridge

/-! ## (b) The statements of the paper, as Wanted targets -/

section Statements

/-- `ℝ⁴`, the package's `E4`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- **Statement of Theorem 1.1 (Jaswal 2026).** Every packing of unit balls in `ℝ⁴` has upper
density at most `π²/16`, and the lattice packing `√2 D₄` attains this bound.

Source: Jaswal package `D4Packing/Main.lean`, `theorem_1_1`, written out as there. -/
def Theorem11 : Prop :=
  (∀ S : SpherePacking 4, S.separation = 2 →
      S.density ≤ ENNReal.ofReal (Real.pi ^ 2 / 16)) ∧
    ∃ S : SpherePacking 4, S.centers = D4set ∧ S.separation = 2 ∧
      S.density = ENNReal.ofReal (Real.pi ^ 2 / 16)

/-- **Statement of Theorem 1.1 for balls of any radius (Jaswal 2026).** The sphere packing
constant of `ℝ⁴` is `π²/16`.

Source: Jaswal package `D4Packing/Main.lean`, `spherePackingConstant_four`. -/
def SpherePackingConstantFour : Prop :=
  SpherePackingConstant 4 = ENNReal.ofReal (Real.pi ^ 2 / 16)

/-- **Statement of Theorem 1.2 (Jaswal 2026).** A periodic packing of unit balls in `ℝ⁴` with
density exactly `π²/16` is a translate of `T(√2 D₄)` for a rotation `T` of `ℝ⁴`.

Source: Jaswal package `D4Packing/Main.lean`, `theorem_1_2`. -/
def Theorem12 : Prop :=
  ∀ S : PeriodicSpherePacking 4, S.separation = 2 →
    S.density = ENNReal.ofReal (Real.pi ^ 2 / 16) →
    ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
      S.centers = (fun v => C + T v) '' D4set

/-- **Statement of Corollary 1.3 (Jaswal 2026).** A nonempty packing of unit balls in `ℝ⁴` in
which every ball touches exactly `24` others is a translate of `T(√2 D₄)` for a rotation `T`.

Source: Jaswal package `D4Packing/Main.lean`, `corollary_1_3`. -/
def Corollary13 : Prop :=
  ∀ X : Set E4, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2 ≤ dist x y) →
    (∀ p ∈ X, {y ∈ X | dist p y = 2}.ncard = 24) →
    ∃ (C : E4) (T : E4 ≃ₗᵢ[ℝ] E4), LinearMap.det T.toLinearEquiv.toLinearMap = 1 ∧
      X = (fun v => C + T v) '' D4set

/-- **The package's constant statement is the ATLAS exact value.** -/
theorem spherePackingConstantFour_iff :
    SpherePackingConstantFour ↔ spherePackingDensity4 = ENNReal.ofReal (Real.pi ^ 2 / 16) := by
  rw [SpherePackingConstantFour, spherePackingConstant_four_eq]

/-- From the package's constant statement, `Δ₄ = π²/16` in ATLAS terms. -/
theorem spherePackingDensity4_eq_of (h : SpherePackingConstantFour) :
    spherePackingDensity4 = ENNReal.ofReal (Real.pi ^ 2 / 16) :=
  spherePackingConstantFour_iff.1 h

/-- From the package's constant statement, the de Laat–Oliveira–Vallentin bound of
`SpherePackingDensityFourWanted` (`π²/16 ≤ (π²/2) · 0.130587`). -/
theorem upperBound_dLOV2014_of (h : SpherePackingConstantFour) : upperBound_dLOV2014 := by
  rw [upperBound_dLOV2014, spherePackingDensity4_eq_of h]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])

end Statements

/-! ## (c) The hypotheses of the package and the conditional capstone (statement only) -/

section Hypotheses

/-- **Tammes value for 7 points (`b.1`).** Among any 7 points of `S²`, two have cosine at least
`0.210`.

Source: Jaswal package `D4Packing/Engine/Radial/Tammes.lean` (`TammesValues`, first conjunct);
`HYPOTHESES.md`, row `b.1`; K. Schütte and B. L. van der Waerden, Math. Ann. 123 (1951), 96–124,
§§7–8, 11. -/
def Tammes7 : Prop :=
  ∀ p : Fin 7 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
    ∃ i j, i ≠ j ∧ (0.210 : ℝ) ≤ inner ℝ (p i) (p j)

/-- **Tammes value for 8 points (`b.2`).** Among any 8 points of `S²`, two have cosine at least
`0.2612`.

Source: Jaswal package `D4Packing/Engine/Radial/Tammes.lean` (`TammesValues`, second conjunct);
`HYPOTHESES.md`, row `b.2`; Schütte–van der Waerden 1951. -/
def Tammes8 : Prop :=
  ∀ p : Fin 8 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖p i‖ = 1) →
    ∃ i j, i ≠ j ∧ (0.2612 : ℝ) ≤ inner ℝ (p i) (p j)

/-- **The second branch of `captureB`.** By Sky's directive of 2026-12-18, the class B capture
check may be met by Jaswal's literal `CapBDataCheck` or by another certificate of the class B
rows; `capBOrbit` is that other certificate (to be the `CapBOrbitDataCheck` of
`Capture/MidRangeOrbit.lean`). It enters only through the open contract `JaswalCapBContract`. -/
structure JaswalCheckProps where
  /-- The other class B certificate (Sky's directive; not a field of the package). -/
  capBOrbit : Prop

/-- **The hypotheses of the package's main theorems.** The 34 certificate checks (the package's
`a : Hypotheses.CertificateChecks`), restated with the package's definitions, `captureB` as
`CapBDataCheck ∨ C.capBOrbit` (Sky's directive); and the two Tammes values (the package's
`b : Radial.TammesValues`, restated verbatim). -/
structure JaswalHypotheses (C : JaswalCheckProps) : Prop where
  /-- `HYPOTHESES.md` row `scalar`, restated verbatim (`Ineq25Check`). -/
  scalar : D4Packing.Scalar.Ineq25Check
  /-- `HYPOTHESES.md` row `reduction.near`, restated verbatim (`NearCheck`). -/
  near : D4Packing.Reduction.NearCheck
  /-- `HYPOTHESES.md` row `reduction.mixedA`, restated verbatim (`MixedACheck`). -/
  mixedA : D4Packing.Reduction.MixedACheck
  /-- `HYPOTHESES.md` row `reduction.mixedB`, restated verbatim (`MixedBCheck`). -/
  mixedB : D4Packing.Reduction.MixedBCheck
  /-- `HYPOTHESES.md` row `reduction.thirtyThree`, restated verbatim (`ThirtyThreeCheck`). -/
  thirtyThree : D4Packing.Reduction.ThirtyThreeCheck
  /-- `HYPOTHESES.md` row `captureA`, restated verbatim (`CapADataCheck`). -/
  captureA : SpherePackingDimensionFour.Capture.CapADataCheck
  /-- `HYPOTHESES.md` row `captureB`: Jaswal's `CapBDataCheck`, or the other certificate
  `C.capBOrbit` (Sky's directive; it counts through `JaswalCapBContract C`). -/
  captureB : D4Packing.Capture.Files.CapBDataCheck ∨ C.capBOrbit
  /-- `HYPOTHESES.md` row `cover26`, restated verbatim (`C26CoverCheck`). -/
  cover26 : MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26CoverCheck
  /-- `HYPOTHESES.md` row `cover18`, restated verbatim (`C18CoverCheck`). -/
  cover18 : MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C18CoverCheck
  /-- `HYPOTHESES.md` row `tri9`, restated verbatim (`TriM9Check`). -/
  tri9 : D4Packing.Bridge.TriM9Check
  /-- `HYPOTHESES.md` row `tri10`, restated verbatim (`TriM10Check`). -/
  tri10 : D4Packing.Bridge.TriM10Check
  /-- `HYPOTHESES.md` row `tri11`, restated verbatim (`TriM11Check`). -/
  tri11 : D4Packing.Bridge.TriM11Check
  /-- `HYPOTHESES.md` row `boxes`, restated verbatim (`BoxesCheck`). -/
  boxes : D4Packing.Bridge.BoxesCheck
  /-- `HYPOTHESES.md` row `lines`, restated verbatim (`LineRowsCheck`). -/
  lines : D4Packing.Bridge.LineRowsCheck
  /-- `HYPOTHESES.md` row `exclusions`, restated verbatim (`ExclChecks`). -/
  exclusions : D4Packing.Bridge.ExclChecks
  /-- `HYPOTHESES.md` row `lo`, restated verbatim (`SliceFileCoeff`). -/
  lo :
    D4Packing.Capture.Files.SliceFileCoeff D4Packing.Capture.Files.fileProg
      D4Packing.Capture.Files.fileCertLo (17 / 5) 2
  /-- `HYPOTHESES.md` row `hi`, restated verbatim (`SliceFileCoeff`). -/
  hi :
    D4Packing.Capture.Files.SliceFileCoeff D4Packing.Capture.Files.fileProg
      D4Packing.Capture.Files.fileCertHi (89 / 10) (25 / 2)
  /-- `HYPOTHESES.md` row `top`, restated verbatim (`SliceFileCoeff`). -/
  top :
    D4Packing.Capture.Files.SliceFileCoeff D4Packing.Capture.Files.fileProg
      D4Packing.Capture.Files.fileCertTop (154 / 5) 150
  /-- `HYPOTHESES.md` row `c2302`, restated verbatim (`Cert2302F`). -/
  c2302 : D4Packing.CasePairsData.Cert2302F
  /-- `HYPOTHESES.md` row `c241`, restated verbatim (`Cert241F`). -/
  c241 : D4Packing.CasePairsData.Cert241F
  /-- `HYPOTHESES.md` row `c25i`, restated verbatim (`Cert25iF`). -/
  c25i : D4Packing.CasePairsData.Cert25iF
  /-- `HYPOTHESES.md` row `c2725`, restated verbatim (`Cert2725F`). -/
  c2725 : D4Packing.CasePairsData.Cert2725F
  /-- `HYPOTHESES.md` row `c2724`, restated verbatim (`Cert2724F`). -/
  c2724 : D4Packing.CasePairsData.Cert2724F
  /-- `HYPOTHESES.md` row `ladder21`, restated verbatim (`CertLadder21F`). -/
  ladder21 : D4Packing.CasePairsData.CertLadder21F
  /-- `HYPOTHESES.md` row `ladder22`, restated verbatim (`CertLadder22F`). -/
  ladder22 : D4Packing.CasePairsData.CertLadder22F
  /-- `HYPOTHESES.md` row `c22`, restated verbatim (`Cert22F`). -/
  c22 : D4Packing.CasePairsData.Cert22F
  /-- `HYPOTHESES.md` row `steps23`, restated verbatim (`Cert23StepsF`). -/
  steps23 : D4Packing.CasePairsData.Cert23StepsF
  /-- `HYPOTHESES.md` row `ordinary`, restated verbatim (`CertStdF`). -/
  ordinary : ∀ n N, (n, N) ∈ D4Packing.CasePairs.stdPairs → D4Packing.CasePairsData.CertStdF n N
  /-- `HYPOTHESES.md` row `c2824`, restated verbatim (`Cert2824F`). -/
  c2824 : D4Packing.CasePairsData.Cert2824F
  /-- `HYPOTHESES.md` row `c2720`, restated verbatim (`Cert2720F`). -/
  c2720 : D4Packing.CasePairsData.Cert2720F
  /-- `HYPOTHESES.md` row `c2820`, restated verbatim (`Cert2820F`). -/
  c2820 : D4Packing.CasePairsData.Cert2820F
  /-- `HYPOTHESES.md` row `radial`, restated verbatim (`RadCert3121`). -/
  radial : D4Packing.CasePairs.RadCert3121
  /-- `HYPOTHESES.md` row `level`, restated verbatim (`LevelCert2920`). -/
  level : D4Packing.CasePairs.LevelCert2920
  /-- `HYPOTHESES.md` row `c2624`, restated verbatim (`Cert2624F2`). -/
  c2624 : D4Packing.CasePairsData.Cert2624F2
  /-- `HYPOTHESES.md` row `b.1`, restated verbatim. -/
  tammes7 : Tammes7
  /-- `HYPOTHESES.md` row `b.2`, restated verbatim. -/
  tammes8 : Tammes8

/-- **Statement of the conditional capstone (Jaswal 2026), not proved here.** The hypotheses of
the package imply Theorems 1.1 and 1.2. With `C.capBOrbit = False` this is the package's
`theorem_1_1` and `theorem_1_2`; for every `C` it follows from the unconditional
`Theorem11 ∧ Theorem12`.

Source: Jaswal package `D4Packing/Main.lean`, `theorem_1_1` and `theorem_1_2`. -/
def JaswalCapstone (C : JaswalCheckProps) : Prop :=
  JaswalHypotheses C → Theorem11 ∧ Theorem12

/-- **The open contract of the second `captureB` branch (Sky's directive of 2026-12-18), not
proved here.** The other class B certificate `C.capBOrbit` gives data passing Jaswal's own check
`CheckB` on `[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]`
(`Capture.Files.CapBOrbitSound`). It stays a visible hypothesis until the module defining
`CapBOrbitDataCheck` proves it; it holds trivially when `C.capBOrbit` is `False`. -/
def JaswalCapBContract (C : JaswalCheckProps) : Prop :=
  D4Packing.Capture.Files.CapBOrbitSound C.capBOrbit

/-- **What of the hypotheses is still open in ATLAS.** The fields of `JaswalHypotheses C` that
are not proved: `captureB`, 22 restated checks and `Tammes7`. The eleven proved checks (`tri9`,
`tri10`, `tri11`, `lines`, `exclusions`, `boxes`, `cover18`, `near`, `thirtyThree`, `radial`,
`level`) and `Tammes8` are left out;
`SpherePackingDimensionFourJaswalChecks.jaswalHypotheses_iff_open` shows
`JaswalHypotheses C ↔ JaswalOpen C`. -/
structure JaswalOpen (C : JaswalCheckProps) : Prop where
  /-- `HYPOTHESES.md` row `scalar`, restated verbatim (`Ineq25Check`). -/
  scalar : D4Packing.Scalar.Ineq25Check
  /-- `HYPOTHESES.md` row `reduction.mixedA`, restated verbatim (`MixedACheck`). -/
  mixedA : D4Packing.Reduction.MixedACheck
  /-- `HYPOTHESES.md` row `reduction.mixedB`, restated verbatim (`MixedBCheck`). -/
  mixedB : D4Packing.Reduction.MixedBCheck
  /-- `HYPOTHESES.md` row `captureA`, restated verbatim (`CapADataCheck`). -/
  captureA : SpherePackingDimensionFour.Capture.CapADataCheck
  /-- `HYPOTHESES.md` row `captureB`: Jaswal's `CapBDataCheck`, or the other certificate
  `C.capBOrbit` (Sky's directive; it counts through `JaswalCapBContract C`). -/
  captureB : D4Packing.Capture.Files.CapBDataCheck ∨ C.capBOrbit
  /-- `HYPOTHESES.md` row `cover26`, restated verbatim (`C26CoverCheck`). -/
  cover26 : MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26CoverCheck
  /-- `HYPOTHESES.md` row `lo`, restated verbatim (`SliceFileCoeff`). -/
  lo :
    D4Packing.Capture.Files.SliceFileCoeff D4Packing.Capture.Files.fileProg
      D4Packing.Capture.Files.fileCertLo (17 / 5) 2
  /-- `HYPOTHESES.md` row `hi`, restated verbatim (`SliceFileCoeff`). -/
  hi :
    D4Packing.Capture.Files.SliceFileCoeff D4Packing.Capture.Files.fileProg
      D4Packing.Capture.Files.fileCertHi (89 / 10) (25 / 2)
  /-- `HYPOTHESES.md` row `top`, restated verbatim (`SliceFileCoeff`). -/
  top :
    D4Packing.Capture.Files.SliceFileCoeff D4Packing.Capture.Files.fileProg
      D4Packing.Capture.Files.fileCertTop (154 / 5) 150
  /-- `HYPOTHESES.md` row `c2302`, restated verbatim (`Cert2302F`). -/
  c2302 : D4Packing.CasePairsData.Cert2302F
  /-- `HYPOTHESES.md` row `c241`, restated verbatim (`Cert241F`). -/
  c241 : D4Packing.CasePairsData.Cert241F
  /-- `HYPOTHESES.md` row `c25i`, restated verbatim (`Cert25iF`). -/
  c25i : D4Packing.CasePairsData.Cert25iF
  /-- `HYPOTHESES.md` row `c2725`, restated verbatim (`Cert2725F`). -/
  c2725 : D4Packing.CasePairsData.Cert2725F
  /-- `HYPOTHESES.md` row `c2724`, restated verbatim (`Cert2724F`). -/
  c2724 : D4Packing.CasePairsData.Cert2724F
  /-- `HYPOTHESES.md` row `ladder21`, restated verbatim (`CertLadder21F`). -/
  ladder21 : D4Packing.CasePairsData.CertLadder21F
  /-- `HYPOTHESES.md` row `ladder22`, restated verbatim (`CertLadder22F`). -/
  ladder22 : D4Packing.CasePairsData.CertLadder22F
  /-- `HYPOTHESES.md` row `c22`, restated verbatim (`Cert22F`). -/
  c22 : D4Packing.CasePairsData.Cert22F
  /-- `HYPOTHESES.md` row `steps23`, restated verbatim (`Cert23StepsF`). -/
  steps23 : D4Packing.CasePairsData.Cert23StepsF
  /-- `HYPOTHESES.md` row `ordinary`, restated verbatim (`CertStdF`). -/
  ordinary : ∀ n N, (n, N) ∈ D4Packing.CasePairs.stdPairs → D4Packing.CasePairsData.CertStdF n N
  /-- `HYPOTHESES.md` row `c2824`, restated verbatim (`Cert2824F`). -/
  c2824 : D4Packing.CasePairsData.Cert2824F
  /-- `HYPOTHESES.md` row `c2720`, restated verbatim (`Cert2720F`). -/
  c2720 : D4Packing.CasePairsData.Cert2720F
  /-- `HYPOTHESES.md` row `c2820`, restated verbatim (`Cert2820F`). -/
  c2820 : D4Packing.CasePairsData.Cert2820F
  /-- `HYPOTHESES.md` row `c2624`, restated verbatim (`Cert2624F2`). -/
  c2624 : D4Packing.CasePairsData.Cert2624F2
  /-- `HYPOTHESES.md` row `b.1`, restated verbatim. -/
  tammes7 : Tammes7

end Hypotheses

end WantedExt.Geometry.SpherePackingDimensionFourJaswal
