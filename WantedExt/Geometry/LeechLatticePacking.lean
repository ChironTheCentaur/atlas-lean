/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LeechLattice
public import WantedExt.Geometry.E8LatticePacking

/-!
# The Leech lattice packing has density `π¹²/12!`

Source: J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
Chapter 4, Section 11 (the Leech lattice `Λ₂₄`: minimal norm `2`, determinant `1`); H. Cohn,
A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, *The sphere packing problem in dimension
24*, Ann. of Math. (2) 185 (2017), 1017--1033, Theorem 1.1 (the Leech packing has density
`π¹²/12!`).

Densities are those of `WantedExt.Geometry.KeplerConjectureWanted`. The Leech lattice
`MathlibExt.Geometry.LeechLattice.leechBasis` (built from the binary Golay code) has minimal
norm `2` and covolume `1`, so its open unit balls are disjoint. Any lattice basis gives a
fundamental cell (`isFundamentalCell_fundamentalDomain`, from `ZSpan.fundamentalDomain`), and
the general cell count `density_eq_of_isFundamentalCell` of `E8LatticePacking` gives the
density `vol(B₁)/1 = π¹²/12!`.

* `isFundamentalCell_fundamentalDomain`: for any basis `b` of `ℝᵈ`, the parallelepiped
  `ZSpan.fundamentalDomain b` is a fundamental cell of `span ℤ (range b)`.
* `leechPacking`, `isPacking_leechPacking`, `density_leechPacking : density leechPacking =
  π¹²/12!`, `pi_pow_twelve_div_factorial_le_Δ_twentyFour : π¹²/12! ≤ Δ 24`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem
open WantedExt.Geometry.E8LatticePacking

noncomputable section

namespace WantedExt.Geometry.LeechLatticePacking

section General

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d))

/-- Two lattice translates of the parallelepiped of `b` that contain the same point coincide. -/
theorem eq_of_sub_mem_fundamentalDomain {c c' y : E d}
    (hc : c ∈ Submodule.span ℤ (Set.range b)) (hc' : c' ∈ Submodule.span ℤ (Set.range b))
    (h : y - c ∈ ZSpan.fundamentalDomain b) (h' : y - c' ∈ ZSpan.fundamentalDomain b) :
    c = c' := by
  obtain ⟨v, -, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (y - c')
  have h0 := huniq 0 (by simpa using h')
  have h1 := huniq ⟨c' - c, Submodule.sub_mem _ hc' hc⟩ (by
    simp only [Submodule.vadd_def, vadd_eq_add]
    convert h using 1
    abel)
  have := congrArg Subtype.val (h1.trans h0.symm)
  simp only [ZeroMemClass.coe_zero] at this
  exact (sub_eq_zero.1 this).symm

/-- Every point lies in a lattice translate of the parallelepiped of `b`. -/
theorem exists_sub_mem_fundamentalDomain (y : E d) :
    ∃ c ∈ Submodule.span ℤ (Set.range b), y - c ∈ ZSpan.fundamentalDomain b := by
  obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b y
  refine ⟨-(v : E d), Submodule.neg_mem _ v.2, ?_⟩
  rw [Submodule.vadd_def, vadd_eq_add] at hv
  simpa [sub_eq_add_neg, add_comm] using hv

/-- **The parallelepiped of a basis is a fundamental cell of its lattice.** -/
theorem isFundamentalCell_fundamentalDomain :
    ∃ D, IsFundamentalCell (Submodule.span ℤ (Set.range b) : Set (E d))
      (ZSpan.fundamentalDomain b) D := by
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.1 (ZSpan.fundamentalDomain_isBounded b)
  exact ⟨D, ⟨ZSpan.fundamentalDomain_measurableSet b, hD, exists_sub_mem_fundamentalDomain b,
    fun _ hc _ hc' _ h h' => eq_of_sub_mem_fundamentalDomain b hc hc' h h'⟩⟩

/-- A lattice whose nonzero vectors have length at least `2` is a unit-ball packing. -/
theorem isPacking_of_two_le_norm {L : Submodule ℤ (E d)}
    (h : ∀ v ∈ L, v ≠ 0 → 2 ≤ ‖v‖) : IsPacking (L : Set (E d)) := by
  intro x hx y hy hne
  refine Set.disjoint_left.2 fun z hzx hzy => ?_
  rw [mem_ball] at hzx hzy
  have h2 := h (x - y) (L.sub_mem hx hy) (sub_ne_zero.2 hne)
  have : ‖x - y‖ < 2 := by
    rw [← dist_eq_norm]
    calc dist x y ≤ dist z x + dist z y := dist_triangle_left x y z
      _ < 1 + 1 := add_lt_add hzx hzy
      _ = 2 := by norm_num
  linarith

end General

open MathlibExt.Geometry.LeechLattice

/-- **The Leech lattice packing.** The centres are the points of the Leech lattice `Λ₂₄`
(minimal norm `2`, covolume `1`), so the open unit balls about them are disjoint. -/
def leechPacking : Set (E 24) := (Submodule.span ℤ (Set.range leechBasis) : Set (E 24))

/-- The open unit balls about the Leech lattice points are pairwise disjoint. -/
theorem isPacking_leechPacking : IsPacking leechPacking :=
  isPacking_of_two_le_norm fun v hv h0 =>
    two_le_norm_of_mem_span (by rwa [leechBasis_coe] at hv) h0

/-- The unit ball of `ℝ²⁴` has volume `π¹²/12!`. -/
theorem volume_ball_twentyFour :
    (volume (ball (0 : E 24) 1)).toReal = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hπ : Real.sqrt Real.pi ^ 24 = Real.pi ^ 12 := by
    rw [show (24 : ℕ) = 2 * 12 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hΓ : Real.Gamma ((24 : ℕ) / 2 + 1) = (Nat.factorial 12 : ℝ) := by
    rw [show ((24 : ℕ) : ℝ) / 2 + 1 = ((12 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [hπ, hΓ]

/-- **Density of the Leech lattice packing.** It is `π¹²/12!`, the value in
Cohn–Kumar–Miller–Radchenko–Viazovska, Theorem 1.1. -/
theorem density_leechPacking :
    density leechPacking = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  obtain ⟨D, hD⟩ := isFundamentalCell_fundamentalDomain leechBasis
  rw [density_eq_of_isFundamentalCell isPacking_leechPacking hD one_pos
    (by rw [volume_fundamentalDomain_leech, ENNReal.ofReal_one]), div_one, volume_ball_twentyFour]

/-- **Lower bound for sphere packing in dimension 24.** `π¹²/12! ≤ Δ 24`, witnessed by the
Leech lattice. -/
theorem pi_pow_twelve_div_factorial_le_Δ_twentyFour :
    Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ≤ Δ 24 :=
  density_leechPacking ▸ density_le_Δ isPacking_leechPacking

end WantedExt.Geometry.LeechLatticePacking
