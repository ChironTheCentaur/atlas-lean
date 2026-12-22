/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Group

/-!
# Can one hear the shape of a drum? Sunada, Gordon–Webb–Wolpert and box heat-trace rigidity

Both sides of Kac's inverse spectral question, in a finite-dimensional / explicit form.

## Negative side

1. **Sunada's permutation-character theorem.** For a finite group `G` and subgroups
   `H₁, H₂ ≤ G` that are *almost conjugate* (every conjugacy class meets `H₁` and `H₂` in the
   same number of elements), `sunada_card_fixedBy_eq` proves that every `g : G` has the same
   number of fixed points on `G ⧸ H₁` and on `G ⧸ H₂`: the permutation representations
   `ℂ[G ⧸ H₁]` and `ℂ[G ⧸ H₂]` have equal characters. The proof is the double count
   `#{c | c⁻¹ g c ∈ H} = #([g] ∩ H) · #C_G(g) = #Fix(g, G ⧸ H) · #H`
   (`conjInCount_eq`, `conjInCount_eq_card_fixedBy_mul`), plus `#H₁ = #H₂`
   (`AlmostConjugate.card_eq`).
2. **Gordon–Webb–Wolpert 7 × 7 transplantation.** `GL₃(𝔽₂)` (order 168) acts on the 7 points
   and on the 7 lines of the Fano plane; point and line stabilisers are almost conjugate but not
   conjugate. Three involutions of `GL₃(𝔽₂)` give the tile-reflection data `gwwPt`, `gwwLn` of
   the two GWW drums (7 tiles each, the `k`-th reflection gluing tiles across edges of type `k`,
   a fixed tile meaning a boundary edge). The explicit integer transplantation matrices
   `gwwN` (the line–point incidence matrix) and `gwwD` intertwine all three reflections
   (`gwwN_intertwine`, `gwwD_intertwine`), so the Neumann and Dirichlet tile Laplacians are
   similar over `ℚ` and have **equal characteristic polynomials** (eigenvalues with
   multiplicity): `gww_neumann_isospectral`, `gww_dirichlet_isospectral`. The two drums are
   nevertheless **not equivalent**: `gww_not_equivalent` shows no relabelling of tiles carries
   one gluing pattern to the other.
3. **Flat tori.** The spectrum of `ℝⁿ / L` is `4π² m` with multiplicity the number of dual
   lattice vectors of norm `m`; `torusMult` records these multiplicities for an integral Gram
   matrix, and `torusMult_congr` shows that integrally equivalent Gram matrices (isometric
   tori) are isospectral.

## Positive side

4. **Exact heat trace of an interval.** Using Poisson summation for the Gaussian
   (`Real.tsum_exp_neg_mul_int_sq`), `intervalHeatTrace_weyl` gives the exact identity
   `∑_{k ≥ 1} e^{-t π² k² / a²} = a / (2 √(π t)) - 1/2 + (a / √(π t)) · θ⁺(a² / (π t))`
   with an explicitly exponentially small remainder (`thetaPlus_le`). For a `d`-dimensional
   box, `boxHeatTrace_tendsto_volume` recovers the volume
   `(4π t)^{d/2} Z(t) → ∏ aᵢ`, so heat-isospectral boxes have equal volume
   (`boxHeatTrace_volume_eq`).
5. **Spectral rigidity of rectangles with explicit stability.** `rect_spectral_rigidity`:
   two rectangles with the same Dirichlet eigenvalue *set* are congruent (the ground state and
   the first gap determine both sides). `rect_inverse_stability` makes this quantitative, and
   `boxEig_lipschitz` gives the forward eigenvalue perturbation bound in any dimension.
6. **Capstone:** `kac_drum_capstone`.

## Honest scope

* Isospectrality in part 2 is proved for the GWW tile Laplacians (the finite-dimensional
  transplantation model of the planar drums): the intertwining matrices are exactly the
  GWW transplantation coefficients. The passage to the planar Laplace operator on the
  7-triangle domains (transplanting eigenfunctions tile by tile) is not formalized.
* Part 1 proves equality of permutation characters; the step "equal characters ⇒ isomorphic
  representations ⇒ isospectral quotients" for general manifolds is not formalized (it is done
  concretely in part 2).
* Part 3 does not formalize an explicit non-isometric isospectral lattice pair (the
  Milnor / Conway–Sloane examples require modular forms to certify equality of all theta
  coefficients).
* The box heat trace is defined as the product of interval heat traces (separation of
  variables).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality

open Filter Topology

/-! ## Part 1: Sunada's permutation-character theorem -/

section Sunada

variable {G : Type*} [Group G] [Fintype G]

open Classical in
/-- `#{c ∈ G | c⁻¹ g c ∈ H}`. -/
def conjInCount (H : Subgroup G) (g : G) : ℕ :=
  (Finset.univ.filter fun c : G => c⁻¹ * g * c ∈ H).card

open Classical in
/-- `#([g] ∩ H)`: the number of elements of `H` conjugate to `g`. -/
def classMeetCount (H : Subgroup G) (g : G) : ℕ :=
  (Finset.univ.filter fun x : G => x ∈ H ∧ ∃ c : G, c⁻¹ * g * c = x).card

open Classical in
/-- `#C_G(g)`: the order of the centralizer of `g`. -/
def centCount (g : G) : ℕ :=
  (Finset.univ.filter fun d : G => d⁻¹ * g * d = g).card

open Classical in
/-- Two subgroups are *almost conjugate* if every conjugacy class meets them in the same number
of elements (Sunada's condition). -/
def AlmostConjugate (H₁ H₂ : Subgroup G) : Prop :=
  ∀ g : G, classMeetCount H₁ g = classMeetCount H₂ g

open Classical in
theorem card_conj_fiber (g x : G) (h : ∃ c : G, c⁻¹ * g * c = x) :
    (Finset.univ.filter fun c : G => c⁻¹ * g * c = x).card = centCount g := by
  obtain ⟨c₀, rfl⟩ := h
  unfold centCount
  refine Finset.card_bij (fun c _ => c * c₀⁻¹) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    calc (c * c₀⁻¹)⁻¹ * g * (c * c₀⁻¹) = c₀ * (c⁻¹ * g * c) * c₀⁻¹ := by group
      _ = g := by rw [hc]; group
  · intro a _ b _ hab
    exact mul_right_cancel hab
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨d * c₀, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc (d * c₀)⁻¹ * g * (d * c₀) = c₀⁻¹ * (d⁻¹ * g * d) * c₀ := by group
      _ = c₀⁻¹ * g * c₀ := by rw [hd]

open Classical in
/-- `#{c | c⁻¹ g c ∈ H} = #([g] ∩ H) · #C_G(g)`. -/
theorem conjInCount_eq (H : Subgroup G) (g : G) :
    conjInCount H g = classMeetCount H g * centCount g := by
  unfold conjInCount classMeetCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : G => c⁻¹ * g * c)
    (t := Finset.univ.filter fun x : G => x ∈ H)
    (fun c hc => by simpa using hc)]
  have hinner : ∀ b ∈ (Finset.univ.filter fun x : G => x ∈ H),
      ((Finset.univ.filter fun c : G => c⁻¹ * g * c ∈ H).filter
        fun a => a⁻¹ * g * a = b).card =
      if ∃ c : G, c⁻¹ * g * c = b then centCount g else 0 := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Finset.filter_filter]
    have hset : (Finset.univ.filter fun a : G => a⁻¹ * g * a ∈ H ∧ a⁻¹ * g * a = b) =
        Finset.univ.filter fun a : G => a⁻¹ * g * a = b := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
    rw [hset]
    split_ifs with hex
    · exact card_conj_fiber g b hex
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ha
      exact hex ⟨a, ha⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, Finset.filter_filter]

open Classical in
theorem card_filter_conj_mem (H : Subgroup G) (c : G) :
    (Finset.univ.filter fun g : G => c⁻¹ * g * c ∈ H).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun g hg => ⟨c⁻¹ * g * c, by simpa using hg⟩) ?_ ?_ ?_
  · intro g _
    exact Finset.mem_univ _
  · intro a _ b _ hab
    have h : c⁻¹ * a * c = c⁻¹ * b * c := congrArg Subtype.val hab
    simpa using h
  · intro h _
    refine ⟨c * h * c⁻¹, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show c⁻¹ * (c * (h : G) * c⁻¹) * c = h by group]
      exact h.2
    · ext
      simp only
      group

open Classical in
/-- Double count: `∑_g #{c | c⁻¹ g c ∈ H} = #G · #H`. -/
theorem sum_conjInCount (H : Subgroup G) :
    ∑ g : G, conjInCount H g = Fintype.card G * Nat.card H := by
  unfold conjInCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ c : G, (∑ g : G, if c⁻¹ * g * c ∈ H then 1 else 0) = Nat.card H := by
    intro c
    rw [← Finset.card_filter]
    exact card_filter_conj_mem H c
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, Finset.card_univ, smul_eq_mul]

open Classical in
/-- Almost conjugate subgroups have the same order. -/
theorem AlmostConjugate.card_eq {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂) :
    Nat.card H₁ = Nat.card H₂ := by
  have h1 := sum_conjInCount H₁
  have h2 := sum_conjInCount H₂
  have hs : ∑ g : G, conjInCount H₁ g = ∑ g : G, conjInCount H₂ g :=
    Finset.sum_congr rfl fun g _ => by rw [conjInCount_eq, conjInCount_eq, h g]
  have hG : 0 < Fintype.card G := Fintype.card_pos
  exact Nat.eq_of_mul_eq_mul_left hG (h1.symm.trans (hs.trans h2))

omit [Fintype G] in
theorem conj_mem_iff_smul_coe (H : Subgroup G) (g c : G) :
    c⁻¹ * g * c ∈ H ↔ g • (c : G ⧸ H) = c := by
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
  constructor
  · intro h
    have : (c⁻¹ * g * c)⁻¹ ∈ H := H.inv_mem h
    simpa [mul_assoc] using this
  · intro h
    have : ((g * c)⁻¹ * c)⁻¹ ∈ H := H.inv_mem h
    simpa [mul_assoc] using this

open Classical in
theorem card_coe_fiber (H : Subgroup G) (q : G ⧸ H) :
    (Finset.univ.filter fun c : G => (c : G ⧸ H) = q).card = Nat.card H := by
  obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun c hc => ⟨c₀⁻¹ * c, ?_⟩) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have := QuotientGroup.eq.mp hc.symm
    exact this
  · intro c _
    exact Finset.mem_univ _
  · intro a _ b _ hab
    have h : c₀⁻¹ * a = c₀⁻¹ * b := congrArg Subtype.val hab
    exact mul_left_cancel h
  · intro h _
    refine ⟨c₀ * h, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (QuotientGroup.eq.mpr (by simp)).symm
    · ext
      simp

open Classical in
/-- `#{c | c⁻¹ g c ∈ H} = #Fix(g, G ⧸ H) · #H`. -/
theorem conjInCount_eq_card_fixedBy_mul (H : Subgroup G) (g : G) :
    conjInCount H g = Nat.card (MulAction.fixedBy (G ⧸ H) g) * Nat.card H := by
  unfold conjInCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : G => (c : G ⧸ H))
    (t := Finset.univ.filter fun q : G ⧸ H => g • q = q)
    (fun c hc => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (conj_mem_iff_smul_coe H g c).mp hc)]
  have hinner : ∀ q ∈ (Finset.univ.filter fun q : G ⧸ H => g • q = q),
      ((Finset.univ.filter fun c : G => c⁻¹ * g * c ∈ H).filter
        fun c : G => (c : G ⧸ H) = q).card = Nat.card H := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [Finset.filter_filter]
    have hset : (Finset.univ.filter fun c : G => c⁻¹ * g * c ∈ H ∧ (c : G ⧸ H) = q) =
        Finset.univ.filter fun c : G => (c : G ⧸ H) = q := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨(conj_mem_iff_smul_coe H g c).mpr ?_, h⟩⟩
      rw [h]
      exact hq
    rw [hset]
    exact card_coe_fiber H q
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => by simp [MulAction.mem_fixedBy])

open Classical in
/-- **Sunada's theorem (permutation characters).** If `H₁, H₂` are almost conjugate, then every
`g : G` has the same number of fixed points on `G ⧸ H₁` and `G ⧸ H₂`, i.e. the permutation
representations `ℂ[G ⧸ H₁]` and `ℂ[G ⧸ H₂]` have equal characters. -/
theorem sunada_card_fixedBy_eq {H₁ H₂ : Subgroup G} (h : AlmostConjugate H₁ H₂) (g : G) :
    Nat.card (MulAction.fixedBy (G ⧸ H₁) g) = Nat.card (MulAction.fixedBy (G ⧸ H₂) g) := by
  have h1 := conjInCount_eq_card_fixedBy_mul H₁ g
  have h2 := conjInCount_eq_card_fixedBy_mul H₂ g
  have hc : conjInCount H₁ g = conjInCount H₂ g := by
    rw [conjInCount_eq, conjInCount_eq, h g]
  have hH := h.card_eq
  have hpos : 0 < Nat.card H₂ := Nat.card_pos
  rw [h1, h2, hH] at hc
  exact Nat.eq_of_mul_eq_mul_right hpos hc

end Sunada

/-! ## Part 2: the Gordon–Webb–Wolpert 7 × 7 transplantation -/

section GWW

/-- Similar matrices have equal characteristic polynomials: if `T S = c • 1` with `c ≠ 0` and
`T A = B T`, then `A` and `B` have the same eigenvalues with multiplicity. -/
theorem charpoly_eq_of_intertwine {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    {A B T S : Matrix n n K} {c : K} (hc : c ≠ 0) (hTS : T * S = c • 1)
    (hA : T * A = B * T) : A.charpoly = B.charpoly := by
  have h1 : T * (c⁻¹ • S) = 1 := by
    rw [Matrix.mul_smul, hTS, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 : (c⁻¹ • S) * T = 1 := mul_eq_one_comm.mp h1
  have hB : B = T * A * (c⁻¹ • S) := by
    calc B = B * (T * (c⁻¹ • S)) := by rw [h1, Matrix.mul_one]
      _ = T * A * (c⁻¹ • S) := by rw [← Matrix.mul_assoc, ← hA]
  rw [hB, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- Tile-reflection data of the first GWW drum: the action of three involutions of `GL₃(𝔽₂)` on
the 7 points of the Fano plane. -/
def gwwPt : Fin 3 → Fin 7 → Fin 7 :=
  ![![3, 1, 5, 0, 4, 2, 6], ![0, 3, 4, 1, 2, 5, 6], ![0, 2, 1, 3, 4, 6, 5]]

/-- Tile-reflection data of the second GWW drum: the same involutions acting on the 7 lines. -/
def gwwLn : Fin 3 → Fin 7 → Fin 7 :=
  ![![3, 1, 5, 0, 4, 2, 6], ![0, 3, 4, 1, 2, 5, 6], ![2, 1, 0, 3, 6, 5, 4]]

/-- Neumann reflection matrix: `(P f)(i) = f (s i)`. -/
def permMat (s : Fin 7 → Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => if s i = j then 1 else 0

/-- Dirichlet reflection matrix: a fixed tile (boundary edge) reflects with sign `-1`. -/
def dirMat (s : Fin 7 → Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => if s i = j then (if s i = i then -1 else 1) else 0

/-- GWW Neumann transplantation: the line–point incidence matrix of the Fano plane. -/
def gwwN : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, 0, 1, 0, 1, 0; 1, 0, 0, 1, 1, 0, 0; 0, 0, 1, 1, 0, 0, 1; 1, 1, 1, 0, 0, 0, 0;
    0, 1, 0, 0, 1, 0, 1; 1, 0, 0, 0, 0, 1, 1; 0, 0, 1, 0, 1, 1, 0]

/-- `6 · gwwN⁻¹`. -/
def gwwNinv6 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, 2, -1, 2, -1, 2, -1; 2, -1, -1, 2, 2, -1, -1; -1, -1, 2, 2, -1, -1, 2;
    2, 2, 2, -1, -1, -1, -1; -1, 2, -1, -1, 2, -1, 2; 2, -1, -1, -1, -1, 2, 2;
    -1, -1, 2, -1, 2, 2, -1]

/-- GWW Dirichlet transplantation matrix. -/
def gwwD : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, -1, 0, 1, 0, -1; 0, 1, -1, 0, 0, 1, -1; -1, -1, 0, 0, -1, -1, 0;
    0, 0, 0, 1, -1, -1, 1; 1, 0, -1, -1, 0, 1, 0; 0, 1, -1, -1, 1, 0, 0;
    -1, -1, 0, 1, 0, 0, 1]

/-- `4 · gwwD⁻¹`. -/
def gwwDinv4 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, -1, -1, 1, 1, -1, -1; -1, 1, -1, 1, -1, 1, -1; -1, -1, -1, -1, -1, -1, -1;
    1, 1, -1, 1, -1, -1, 1; 1, -1, -1, -1, -1, 1, 1; -1, 1, -1, -1, 1, -1, 1;
    -1, -1, -1, 1, 1, 1, 1]

theorem gwwN_mul_inv : gwwN * gwwNinv6 = (6 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  decide +kernel

theorem gwwD_mul_inv : gwwD * gwwDinv4 = (4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  decide +kernel

/-- The Neumann transplantation intertwines all three tile reflections. -/
theorem gwwN_intertwine (k : Fin 3) :
    gwwN * permMat (gwwPt k) = permMat (gwwLn k) * gwwN := by
  fin_cases k <;> decide +kernel

/-- The Dirichlet transplantation intertwines all three signed tile reflections. -/
theorem gwwD_intertwine (k : Fin 3) :
    gwwD * dirMat (gwwPt k) = dirMat (gwwLn k) * gwwD := by
  fin_cases k <;> decide +kernel

/-- Rational cast of an integer matrix. -/
abbrev castQ : Matrix (Fin 7) (Fin 7) ℤ →+* Matrix (Fin 7) (Fin 7) ℚ :=
  (Int.castRingHom ℚ).mapMatrix

/-- Neumann tile Laplacian `3 - ∑ₖ Pₖ` of a drum with reflection data `s`. -/
def neumannLap (s : Fin 3 → Fin 7 → Fin 7) : Matrix (Fin 7) (Fin 7) ℚ :=
  (3 : ℚ) • 1 - ∑ k, castQ (permMat (s k))

/-- Dirichlet tile Laplacian `3 - ∑ₖ Pₖ^D` of a drum with reflection data `s`. -/
def dirichletLap (s : Fin 3 → Fin 7 → Fin 7) : Matrix (Fin 7) (Fin 7) ℚ :=
  (3 : ℚ) • 1 - ∑ k, castQ (dirMat (s k))

theorem castQ_smul_one (c : ℤ) :
    castQ (c • (1 : Matrix (Fin 7) (Fin 7) ℤ)) = (c : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) := by
  rw [map_zsmul, map_one, Int.cast_smul_eq_zsmul]

theorem lap_intertwine {T : Matrix (Fin 7) (Fin 7) ℚ} {A B : Fin 3 → Matrix (Fin 7) (Fin 7) ℚ}
    (h : ∀ k, T * A k = B k * T) :
    T * ((3 : ℚ) • 1 - ∑ k, A k) = ((3 : ℚ) • 1 - ∑ k, B k) * T := by
  rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => h k

/-- **GWW Neumann isospectrality:** the two drums' Neumann tile Laplacians have equal
characteristic polynomials (same eigenvalues with multiplicity). -/
theorem gww_neumann_isospectral : (neumannLap gwwPt).charpoly = (neumannLap gwwLn).charpoly := by
  refine charpoly_eq_of_intertwine (T := castQ gwwN) (S := castQ gwwNinv6) (c := 6)
    (by norm_num) ?_ ?_
  · rw [← map_mul, gwwN_mul_inv, castQ_smul_one]
    norm_num
  · exact lap_intertwine fun k => by rw [← map_mul, ← map_mul, gwwN_intertwine]

/-- **GWW Dirichlet isospectrality.** -/
theorem gww_dirichlet_isospectral :
    (dirichletLap gwwPt).charpoly = (dirichletLap gwwLn).charpoly := by
  refine charpoly_eq_of_intertwine (T := castQ gwwD) (S := castQ gwwDinv4) (c := 4)
    (by norm_num) ?_ ?_
  · rw [← map_mul, gwwD_mul_inv, castQ_smul_one]
    norm_num
  · exact lap_intertwine fun k => by rw [← map_mul, ← map_mul, gwwD_intertwine]

/-- Both drums have three boundary edges of each type (equal numbers of fixed tiles). -/
theorem gww_boundary_counts (k : Fin 3) :
    (Finset.univ.filter fun i => gwwPt k i = i).card = 3 ∧
      (Finset.univ.filter fun i => gwwLn k i = i).card = 3 := by
  fin_cases k <;> decide

theorem gwwPt_common_fix (y : Fin 7) (h0 : gwwPt 0 y = y)
    (hw : gwwPt 2 (gwwPt 0 (gwwPt 2 y)) = y) : y = 4 := by
  revert h0 hw
  fin_cases y <;> decide

/-- **The GWW drums are not equivalent:** no relabelling of the tiles carries the gluing pattern
of the first drum to that of the second. -/
theorem gww_not_equivalent :
    ¬ ∃ σ : Fin 7 ≃ Fin 7, ∀ k i, σ (gwwPt k i) = gwwLn k (σ i) := by
  rintro ⟨σ, hσ⟩
  have key : ∀ x : Fin 7, gwwLn 0 x = x → gwwLn 2 (gwwLn 0 (gwwLn 2 x)) = x →
      σ.symm x = 4 := by
    intro x h0 hw
    apply gwwPt_common_fix
    · apply σ.injective
      rw [hσ, Equiv.apply_symm_apply, h0]
    · apply σ.injective
      rw [hσ, hσ, hσ, Equiv.apply_symm_apply, hw]
  have h1 := key 1 (by decide) (by decide)
  have h4 := key 4 (by decide) (by decide)
  have : (1 : Fin 7) = 4 := σ.symm.injective (h1.trans h4.symm)
  exact absurd this (by decide)

end GWW

/-! ## Part 3: flat tori -/

section FlatTorus

open Matrix

variable {n : ℕ}

/-- Dual lattice vectors of norm `m` for an integral Gram matrix `Q`. -/
def reprSet (Q : Matrix (Fin n) (Fin n) ℤ) (m : ℤ) : Set (Fin n → ℤ) :=
  {v | v ⬝ᵥ (Q *ᵥ v) = m}

/-- Multiplicity of the flat-torus eigenvalue `4π² m` (number of dual vectors of norm `m`). -/
def torusMult (Q : Matrix (Fin n) (Fin n) ℤ) (m : ℤ) : ℕ :=
  (reprSet Q m).ncard

/-- Two flat tori are isospectral when all eigenvalue multiplicities agree. -/
def TorusIsospectral (Q Q' : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ m, torusMult Q m = torusMult Q' m

theorem quad_congr (Q U : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    v ⬝ᵥ ((Uᵀ * Q * U) *ᵥ v) = (U *ᵥ v) ⬝ᵥ (Q *ᵥ (U *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **Isometric flat tori are isospectral:** integrally equivalent Gram matrices have the same
eigenvalue multiplicities. -/
theorem torusMult_congr (Q U V : Matrix (Fin n) (Fin n) ℤ) (hUV : U * V = 1)
    (hVU : V * U = 1) (m : ℤ) : torusMult (Uᵀ * Q * U) m = torusMult Q m := by
  unfold torusMult reprSet
  refine Set.ncard_congr (fun v _ => U *ᵥ v) ?_ ?_ ?_
  · intro v hv
    simpa [Set.mem_ofPred_eq, quad_congr] using hv
  · intro a b _ _ hab
    have := congrArg (V *ᵥ ·) hab
    simpa [Matrix.mulVec_mulVec, hVU] using this
  · intro w hw
    refine ⟨V *ᵥ w, ?_, by simp [Matrix.mulVec_mulVec, hUV]⟩
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [quad_congr, Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
    exact hw

theorem torusIsospectral_of_isometric (Q U V : Matrix (Fin n) (Fin n) ℤ) (hUV : U * V = 1)
    (hVU : V * U = 1) : TorusIsospectral (Uᵀ * Q * U) Q :=
  fun m => torusMult_congr Q U V hUV hVU m

end FlatTorus

/-! ## Part 4: exact heat trace of an interval and the Weyl volume term of a box -/

section HeatTrace

open Real

/-- `θ⁺(x) = ∑_{k ≥ 1} e^{-π x k²}`. -/
def thetaPlus (x : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-π * x * ((k : ℝ) + 1) ^ 2)

theorem thetaPlus_term_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-π * x * ((k : ℝ) + 1) ^ 2) ≤ Real.exp (-π * x) * Real.exp (-π * x) ^ k := by
  rw [← pow_succ', ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hpx : 0 < π * x := mul_pos Real.pi_pos hx
  push_cast
  nlinarith

theorem exp_neg_pi_mul_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-π * x) < 1 := by
  calc Real.exp (-π * x) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
    _ = 1 := Real.exp_zero

theorem summable_thetaPlus {x : ℝ} (hx : 0 < x) :
    Summable fun k : ℕ => Real.exp (-π * x * ((k : ℝ) + 1) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (thetaPlus_term_le hx)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_pi_mul_lt_one hx)).mul_left _)

theorem thetaPlus_nonneg (x : ℝ) : 0 ≤ thetaPlus x :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

/-- Explicit exponential smallness: `θ⁺(y) ≤ e^{-π y} / (1 - e^{-π y})`. -/
theorem thetaPlus_le {y : ℝ} (hy : 0 < y) :
    thetaPlus y ≤ Real.exp (-π * y) / (1 - Real.exp (-π * y)) := by
  have hr := exp_neg_pi_mul_lt_one hy
  have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-π * y)).le hr
  calc thetaPlus y ≤ ∑' k : ℕ, Real.exp (-π * y) * Real.exp (-π * y) ^ k :=
        (summable_thetaPlus hy).tsum_le_tsum (thetaPlus_term_le hy) (hgeo.mul_left _)
    _ = Real.exp (-π * y) / (1 - Real.exp (-π * y)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr, div_eq_mul_inv]

theorem tsum_int_eq_thetaPlus {x : ℝ} (hx : 0 < x) :
    ∑' n : ℤ, Real.exp (-π * x * (n : ℝ) ^ 2) = 1 + 2 * thetaPlus x := by
  have hs := summable_thetaPlus hx
  have hs' : Summable fun k : ℕ => Real.exp (-π * x * (((-((k : ℤ) + 1) : ℤ) : ℝ)) ^ 2) := by
    refine hs.congr fun k => ?_
    push_cast
    ring_nf
  rw [tsum_of_add_one_of_neg_add_one (by simpa using hs) hs']
  have h2 : ∑' k : ℕ, Real.exp (-π * x * (((-((k : ℤ) + 1) : ℤ) : ℝ)) ^ 2) = thetaPlus x := by
    unfold thetaPlus
    congr 1
    ext k
    push_cast
    ring_nf
  have h1 : ∑' k : ℕ, Real.exp (-π * x * ((((k : ℤ) + 1 : ℤ) : ℝ)) ^ 2) = thetaPlus x := by
    unfold thetaPlus
    congr 1
    ext k
    push_cast
    ring_nf
  rw [h1, h2]
  simp
  ring

/-- **Jacobi's identity** `1 + 2θ⁺(x) = x^{-1/2} (1 + 2θ⁺(1/x))` from Poisson summation. -/
theorem jacobi_thetaPlus {x : ℝ} (hx : 0 < x) :
    1 + 2 * thetaPlus x = 1 / x ^ (1 / 2 : ℝ) * (1 + 2 * thetaPlus x⁻¹) := by
  rw [← tsum_int_eq_thetaPlus hx, ← tsum_int_eq_thetaPlus (inv_pos.mpr hx),
    Real.tsum_exp_neg_mul_int_sq hx]
  congr 2

/-- `√x · θ⁺(x) = (1 - √x) / 2 + θ⁺(1/x)` (exact). -/
theorem sqrt_mul_thetaPlus {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * thetaPlus x = (1 - Real.sqrt x) / 2 + thetaPlus x⁻¹ := by
  have hJ := jacobi_thetaPlus hx
  rw [← Real.sqrt_eq_rpow] at hJ
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  field_simp at hJ
  rw [one_div] at hJ
  linarith

/-- Dirichlet heat trace of the interval `[0, a]`: `∑_{k ≥ 1} e^{-t π² k² / a²}`. -/
def intervalHeatTrace (a t : ℝ) : ℝ :=
  thetaPlus (π * t / a ^ 2)

theorem intervalHeatTrace_eq_tsum (a t : ℝ) :
    intervalHeatTrace a t = ∑' k : ℕ, Real.exp (-t * (π * ((k : ℝ) + 1) / a) ^ 2) := by
  unfold intervalHeatTrace thetaPlus
  congr 1
  ext k
  ring_nf

/-- **Exact Weyl expansion of the interval heat trace:** volume term `a / (2√(πt))`, boundary
term `-1/2`, and an exponentially small remainder. -/
theorem intervalHeatTrace_weyl {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    intervalHeatTrace a t =
      a / (2 * Real.sqrt (π * t)) - 1 / 2 +
        a / Real.sqrt (π * t) * thetaPlus (a ^ 2 / (π * t)) := by
  unfold intervalHeatTrace
  have hx : 0 < π * t / a ^ 2 := by positivity
  have h := sqrt_mul_thetaPlus hx
  have hsq : Real.sqrt (π * t / a ^ 2) = Real.sqrt (π * t) / a := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le]
  have hinv : (π * t / a ^ 2)⁻¹ = a ^ 2 / (π * t) := by rw [inv_div]
  rw [hsq, hinv] at h
  have hs : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  field_simp at h
  linarith

/-- Explicit bound on the Weyl remainder. -/
theorem intervalHeatTrace_remainder_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 ≤ a / Real.sqrt (π * t) * thetaPlus (a ^ 2 / (π * t)) ∧
      a / Real.sqrt (π * t) * thetaPlus (a ^ 2 / (π * t)) ≤
        a / Real.sqrt (π * t) *
          (Real.exp (-(a ^ 2 / t)) / (1 - Real.exp (-(a ^ 2 / t)))) := by
  have hy : 0 < a ^ 2 / (π * t) := by positivity
  have hc : 0 ≤ a / Real.sqrt (π * t) := by positivity
  refine ⟨mul_nonneg hc (thetaPlus_nonneg _), mul_le_mul_of_nonneg_left ?_ hc⟩
  have h := thetaPlus_le hy
  have he : -π * (a ^ 2 / (π * t)) = -(a ^ 2 / t) := by
    field_simp
  rwa [he] at h

theorem tendsto_thetaPlus_inv_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => thetaPlus (a ^ 2 / (π * t))) (𝓝[>] 0) (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(a ^ 2 / t))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => a ^ 2 / t) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact (tendsto_inv_nhdsGT_zero).const_mul_atTop (by positivity)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have hg : Tendsto (fun t : ℝ => Real.exp (-(a ^ 2 / t)) / (1 - Real.exp (-(a ^ 2 / t))))
      (𝓝[>] 0) (𝓝 0) := by
    have := hexp.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num)
    simp only [sub_zero, div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Eventually.of_forall fun t => thetaPlus_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    have hy : 0 < a ^ 2 / (π * t) := by positivity
    have h := thetaPlus_le hy
    have he : -π * (a ^ 2 / (π * t)) = -(a ^ 2 / t) := by field_simp
    rwa [he] at h

theorem sqrt_mul_intervalHeatTrace {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.sqrt (4 * π * t) * intervalHeatTrace a t =
      a - Real.sqrt (π * t) + 2 * a * thetaPlus (a ^ 2 / (π * t)) := by
  rw [intervalHeatTrace_weyl ha ht]
  have h4 : Real.sqrt (4 * π * t) = 2 * Real.sqrt (π * t) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr (by positivity)
  rw [h4]
  field_simp

theorem tendsto_sqrt_mul_intervalHeatTrace {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.sqrt (4 * π * t) * intervalHeatTrace a t) (𝓝[>] 0) (𝓝 a) := by
  have hsq : Tendsto (fun t : ℝ => Real.sqrt (π * t)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.sqrt (π * t)) (𝓝 0) (𝓝 (Real.sqrt (π * 0))) :=
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => a - Real.sqrt (π * t) + 2 * a * thetaPlus (a ^ 2 / (π * t)))
      (𝓝[>] 0) (𝓝 (a - 0 + 2 * a * 0)) :=
    (tendsto_const_nhds.sub hsq).add (tendsto_const_nhds.mul (tendsto_thetaPlus_inv_zero ha))
  rw [show a - 0 + 2 * a * 0 = a by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sqrt_mul_intervalHeatTrace ha ht).symm

/-- Dirichlet heat trace of the box `∏ᵢ [0, aᵢ]` (separation of variables). -/
def boxHeatTrace {d : ℕ} (a : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∏ i, intervalHeatTrace (a i) t

/-- **Weyl volume term:** `(4π t)^{d/2} Z(t) → ∏ aᵢ` as `t → 0⁺`. -/
theorem boxHeatTrace_tendsto_volume {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun t => Real.sqrt (4 * π * t) ^ d * boxHeatTrace a t) (𝓝[>] 0)
      (𝓝 (∏ i, a i)) := by
  have h : ∀ t, Real.sqrt (4 * π * t) ^ d * boxHeatTrace a t =
      ∏ i, (Real.sqrt (4 * π * t) * intervalHeatTrace (a i) t) := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  simp_rw [h]
  exact tendsto_finsetProd _ fun i _ => tendsto_sqrt_mul_intervalHeatTrace (ha i)

/-- **Heat-isospectral boxes have equal volume.** -/
theorem boxHeatTrace_volume_eq {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (h : ∀ t, 0 < t → boxHeatTrace a t = boxHeatTrace b t) :
    ∏ i, a i = ∏ i, b i := by
  refine tendsto_nhds_unique (boxHeatTrace_tendsto_volume ha) ?_
  refine (boxHeatTrace_tendsto_volume hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h t ht]

end HeatTrace

/-! ## Part 5: spectral rigidity of rectangles and eigenvalue stability -/

section Rectangles

open Real

/-- Dirichlet eigenvalue `π² ((m+1)²/a² + (n+1)²/b²)` of the rectangle `[0,a] × [0,b]`. -/
def rectEig (a b : ℝ) (m n : ℕ) : ℝ :=
  π ^ 2 * (((m : ℝ) + 1) ^ 2 / a ^ 2 + ((n : ℝ) + 1) ^ 2 / b ^ 2)

/-- Dirichlet eigenvalue set of the rectangle. -/
def rectSpec (a b : ℝ) : Set ℝ :=
  Set.range fun p : ℕ × ℕ => rectEig a b p.1 p.2

/-- Ground state energy. -/
def rectGround (a b : ℝ) : ℝ := rectEig a b 0 0

/-- First spectral gap `3π² min(a⁻², b⁻²)`. -/
def rectGap (a b : ℝ) : ℝ := 3 * π ^ 2 * min (1 / a ^ 2) (1 / b ^ 2)

theorem rectEig_eq (a b : ℝ) (m n : ℕ) :
    rectEig a b m n =
      π ^ 2 * (((m : ℝ) + 1) ^ 2 * (1 / a ^ 2) + ((n : ℝ) + 1) ^ 2 * (1 / b ^ 2)) := by
  unfold rectEig
  ring

theorem rectGround_eq (a b : ℝ) : rectGround a b = π ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) := by
  unfold rectGround rectEig
  push_cast
  ring

theorem rectGround_le {a b : ℝ} (m n : ℕ) : rectGround a b ≤ rectEig a b m n := by
  unfold rectGround
  rw [rectEig_eq, rectEig_eq]
  have hu : 0 ≤ 1 / a ^ 2 := by positivity
  have hv : 0 ≤ 1 / b ^ 2 := by positivity
  have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  push_cast
  have := mul_le_mul_of_nonneg_right hm hu
  have := mul_le_mul_of_nonneg_right hn hv
  nlinarith [sq_nonneg π]

theorem rectGround_add_gap_le {a b : ℝ} (m n : ℕ) (h : rectEig a b m n ≠ rectGround a b) :
    rectGround a b + rectGap a b ≤ rectEig a b m n := by
  have hne : ¬ (m = 0 ∧ n = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h rfl
  unfold rectGround rectGap
  rw [rectEig_eq, rectEig_eq] at *
  set u := 1 / a ^ 2
  set v := 1 / b ^ 2
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hpi : 0 ≤ π ^ 2 := sq_nonneg π
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · exact absurd ⟨hm, hn⟩ hne
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h4 : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hmin : min u v ≤ v := min_le_right _ _
      subst hm
      push_cast
      have := mul_le_mul_of_nonneg_right h4 hv
      nlinarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h4 : (4 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmin : min u v ≤ u := min_le_left _ _
    push_cast
    have := mul_le_mul_of_nonneg_right h4 hu
    have := mul_le_mul_of_nonneg_right hn1 hv
    nlinarith

theorem rectGround_add_gap_mem (a b : ℝ) : rectGround a b + rectGap a b ∈ rectSpec a b := by
  unfold rectGround rectGap rectSpec
  rcases le_total (1 / a ^ 2) (1 / b ^ 2) with h | h
  · refine ⟨(1, 0), ?_⟩
    simp only [rectEig_eq, min_eq_left h]
    push_cast
    ring
  · refine ⟨(0, 1), ?_⟩
    simp only [rectEig_eq, min_eq_right h]
    push_cast
    ring

theorem rectGap_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < rectGap a b := by
  unfold rectGap
  have : 0 < min (1 / a ^ 2) (1 / b ^ 2) := lt_min (by positivity) (by positivity)
  have hpi : 0 < π ^ 2 := by positivity
  positivity

theorem rectGround_mem (a b : ℝ) : rectGround a b ∈ rectSpec a b := ⟨(0, 0), rfl⟩

theorem spec_ground_eq {a b a' b' : ℝ} (h : rectSpec a b = rectSpec a' b') :
    rectGround a b = rectGround a' b' := by
  have h1 : rectGround a b ∈ rectSpec a' b' := h ▸ rectGround_mem a b
  have h2 : rectGround a' b' ∈ rectSpec a b := h.symm ▸ rectGround_mem a' b'
  obtain ⟨⟨m, n⟩, hmn⟩ := h1
  obtain ⟨⟨m', n'⟩, hmn'⟩ := h2
  have e1 := rectGround_le (a := a') (b := b') m n
  have e2 := rectGround_le (a := a) (b := b) m' n'
  simp only at hmn hmn'
  linarith

theorem spec_gap_eq {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : rectSpec a b = rectSpec a' b') : rectGap a b = rectGap a' b' := by
  have hg := spec_ground_eq h
  have side : ∀ {p q p' q' : ℝ}, 0 < p → 0 < q → rectSpec p' q' = rectSpec p q →
      rectGround p q = rectGround p' q' → rectGap p' q' ≤ rectGap p q := by
    intro p q p' q' hp hq hs hgr
    have hmem : rectGround p q + rectGap p q ∈ rectSpec p' q' :=
      hs ▸ rectGround_add_gap_mem p q
    obtain ⟨⟨m, n⟩, hmn⟩ := hmem
    simp only at hmn
    have hne : rectEig p' q' m n ≠ rectGround p' q' := by
      rw [hmn, ← hgr]
      linarith [rectGap_pos hp hq]
    have := rectGround_add_gap_le m n hne
    linarith
  exact le_antisymm (side ha' hb' h hg.symm) (side ha hb h.symm hg)

theorem inv_sq_inj {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (h : 1 / a ^ 2 = 1 / a' ^ 2) :
    a = a' := by
  have h2 : a ^ 2 = a' ^ 2 := by
    have := congrArg (fun x => 1 / x) h
    simpa using this
  exact (sq_eq_sq₀ ha.le ha'.le).mp h2

/-- **Spectral rigidity of rectangles:** rectangles with the same Dirichlet eigenvalue set are
congruent. -/
theorem rect_spectral_rigidity {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (h : rectSpec a b = rectSpec a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have hg := spec_ground_eq h
  have hgap := spec_gap_eq ha hb ha' hb' h
  rw [rectGround_eq, rectGround_eq] at hg
  unfold rectGap at hgap
  set u := 1 / a ^ 2 with hu_def
  set v := 1 / b ^ 2 with hv_def
  set u' := 1 / a' ^ 2 with hu'_def
  set v' := 1 / b' ^ 2 with hv'_def
  have hpi : 0 < π ^ 2 := by positivity
  have hsum : u + v = u' + v' := by
    have : π ^ 2 * (u + v) = π ^ 2 * (u' + v') := hg
    exact mul_left_cancel₀ hpi.ne' this
  have hmin : min u v = min u' v' := by
    have : (3 * π ^ 2) * min u v = (3 * π ^ 2) * min u' v' := hgap
    exact mul_left_cancel₀ (by positivity) this
  have huv : (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    rcases le_total u v with h1 | h1 <;> rcases le_total u' v' with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at hmin
      exact Or.inl ⟨hmin, by linarith⟩
    · rw [min_eq_left h1, min_eq_right h2] at hmin
      exact Or.inr ⟨hmin, by linarith⟩
    · rw [min_eq_right h1, min_eq_left h2] at hmin
      exact Or.inr ⟨by linarith, hmin⟩
    · rw [min_eq_right h1, min_eq_right h2] at hmin
      exact Or.inl ⟨by linarith, hmin⟩
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨inv_sq_inj ha ha' h1, inv_sq_inj hb hb' h2⟩
  · exact Or.inr ⟨inv_sq_inj ha hb' h1, inv_sq_inj hb ha' h2⟩

/-- **Quantitative inverse stability for rectangles:** if the ground states and the second
eigenvalues agree to within `ε`, then `min(a⁻², b⁻²)` and `max(a⁻², b⁻²)` agree to within
explicit multiples of `ε`. -/
theorem rect_inverse_stability {a b a' b' ε : ℝ}
    (h1 : |rectGround a b - rectGround a' b'| ≤ ε)
    (h2 : |(rectGround a b + rectGap a b) - (rectGround a' b' + rectGap a' b')| ≤ ε) :
    |min (1 / a ^ 2) (1 / b ^ 2) - min (1 / a' ^ 2) (1 / b' ^ 2)| ≤ 2 * ε / (3 * π ^ 2) ∧
      |max (1 / a ^ 2) (1 / b ^ 2) - max (1 / a' ^ 2) (1 / b' ^ 2)| ≤
        5 * ε / (3 * π ^ 2) := by
  rw [rectGround_eq, rectGround_eq] at h1 h2
  unfold rectGap at h2
  set u := 1 / a ^ 2
  set v := 1 / b ^ 2
  set u' := 1 / a' ^ 2
  set v' := 1 / b' ^ 2
  have hpi : 0 < π ^ 2 := by positivity
  have hgap : |3 * π ^ 2 * (min u v - min u' v')| ≤ 2 * ε := by
    have e : 3 * π ^ 2 * (min u v - min u' v') =
        (π ^ 2 * (u + v) + 3 * π ^ 2 * min u v -
          (π ^ 2 * (u' + v') + 3 * π ^ 2 * min u' v')) -
        (π ^ 2 * (u + v) - π ^ 2 * (u' + v')) := by ring
    rw [e]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ ε + ε := add_le_add h2 h1
      _ = 2 * ε := by ring
  have hmin : |min u v - min u' v'| ≤ 2 * ε / (3 * π ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π ^ 2)] at hgap
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsum : |(u + v) - (u' + v')| ≤ ε / π ^ 2 := by
    have e : π ^ 2 * ((u + v) - (u' + v')) =
        π ^ 2 * (u + v) - π ^ 2 * (u' + v') := by ring
    rw [le_div_iff₀ hpi, ← abs_of_pos hpi, ← abs_mul, mul_comm, e]
    exact h1
  refine ⟨hmin, ?_⟩
  have hmax : max u v - max u' v' = ((u + v) - (u' + v')) - (min u v - min u' v') := by
    have := min_add_max u v
    have := min_add_max u' v'
    linarith
  rw [hmax]
  calc _ ≤ |(u + v) - (u' + v')| + |min u v - min u' v'| := abs_sub _ _
    _ ≤ ε / π ^ 2 + 2 * ε / (3 * π ^ 2) := add_le_add hsum hmin
    _ = 5 * ε / (3 * π ^ 2) := by field_simp; ring

/-- Dirichlet eigenvalue `π² ∑ᵢ (kᵢ + 1)² / aᵢ²` of the box `∏ᵢ [0, aᵢ]`. -/
def boxEig {d : ℕ} (a : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  π ^ 2 * ∑ i, ((k i : ℝ) + 1) ^ 2 / a i ^ 2

/-- **Forward eigenvalue stability:** `|λₖ(a) - λₖ(a')| ≤ π² ∑ᵢ (kᵢ+1)² |aᵢ⁻² - a'ᵢ⁻²|`. -/
theorem boxEig_lipschitz {d : ℕ} (a a' : Fin d → ℝ) (k : Fin d → ℕ) :
    |boxEig a k - boxEig a' k| ≤
      π ^ 2 * ∑ i, ((k i : ℝ) + 1) ^ 2 * |1 / a i ^ 2 - 1 / a' i ^ 2| := by
  unfold boxEig
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (sq_nonneg π)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show ((k i : ℝ) + 1) ^ 2 / a i ^ 2 - ((k i : ℝ) + 1) ^ 2 / a' i ^ 2 =
      ((k i : ℝ) + 1) ^ 2 * (1 / a i ^ 2 - 1 / a' i ^ 2) by ring, abs_mul,
    abs_of_nonneg (sq_nonneg _)]

end Rectangles

/-! ## Capstone -/

/-- **Kac drum capstone.** Negative side: Sunada's permutation-character theorem for almost
conjugate subgroups, and the explicit GWW transplantation giving Neumann and Dirichlet
isospectral but inequivalent drums. Positive side: rectangles are determined by their Dirichlet
eigenvalue set, and heat-isospectral boxes have equal volume. -/
theorem kac_drum_capstone :
    (∀ {G : Type} [Group G] [Fintype G] {H₁ H₂ : Subgroup G}, AlmostConjugate H₁ H₂ →
      ∀ g : G, Nat.card (MulAction.fixedBy (G ⧸ H₁) g) =
        Nat.card (MulAction.fixedBy (G ⧸ H₂) g)) ∧
    (neumannLap gwwPt).charpoly = (neumannLap gwwLn).charpoly ∧
    (dirichletLap gwwPt).charpoly = (dirichletLap gwwLn).charpoly ∧
    (¬ ∃ σ : Fin 7 ≃ Fin 7, ∀ k i, σ (gwwPt k i) = gwwLn k (σ i)) ∧
    (∀ {a b a' b' : ℝ}, 0 < a → 0 < b → 0 < a' → 0 < b' → rectSpec a b = rectSpec a' b' →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧
    (∀ {d : ℕ} {a b : Fin d → ℝ}, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ t, 0 < t → boxHeatTrace a t = boxHeatTrace b t) → ∏ i, a i = ∏ i, b i) :=
  ⟨fun h g => sunada_card_fixedBy_eq h g, gww_neumann_isospectral, gww_dirichlet_isospectral,
    gww_not_equivalent, fun ha hb ha' hb' h => rect_spectral_rigidity ha hb ha' hb' h,
    fun ha hb h => boxHeatTrace_volume_eq ha hb h⟩

end MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality
