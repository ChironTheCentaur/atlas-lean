/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitPoly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitGroup

@[expose] public section

set_option autoImplicit false

/-!
# Orbit certificates with a remainder on orbit representatives

`CheckBOrbit` (in `MidRangeOrbit`) asks for the remainder `ν − 𝓠` as `mᵗRm` in the deposit
monomials, so `R` is the full matrix of an orbit-averaged polynomial. Here the remainder is kept
in its averaged form instead: a polynomial `ρ` in the equivariant coordinates `Yq`, given on a
few monomials (the orbit representatives), with

  `ν − 𝓠(x) = (1/1152) Σ_k ρ(famW k (Yq x))`

at the stationary points of `V`. Every monomial of degree at most `4` is bounded by
`1 + M + M²` (`abs_evalM_le_poly`, with `M = Σ_c z_c²`), and the 1152 signed permutations keep
`M = MB x` (`sumSq_famW`), so `ν − 𝓠 ≥ −L (1 + M + M²)` once the coefficients of `ρ` have
absolute sum at most `L`. That is Jaswal's `CheckB` with `β₀ = β₁ = β₂ = L` (`checkB_of_orbitY`).
No matrix and no row test is needed.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

open OrbitSum

/-- The value of a remainder given on monomials: `ρ(z) = Σ c · Π_{c ∈ m} z_c`. -/
noncomputable def evalRho (rho : List (List (Fin 96) × ℚ)) (z : Fin 96 → ℝ) : ℝ :=
  (rho.map fun p => (p.2 : ℝ) * evalM p.1 z).sum

/-- The check of an orbit certificate with a remainder on orbit representatives. -/
structure CheckBOrbitY (T0 T1 : ℝ) (OD : OrbitBData) (rho : List (List (Fin 96) × ℚ)) (L : ℚ) :
    Prop where
  /-- The orbit weights are nonnegative. -/
  orb_nn : ∀ p ∈ OD.orb, 0 ≤ p.2
  /-- The sum of squares is nonnegative. -/
  S_nn : ∀ x, 0 ≤ OD.S x
  /-- The sums of squares in the Gram terms are nonnegative. -/
  grams_nn : ∀ g ∈ OD.grams, ∀ x, 0 ≤ g.2 x
  /-- The forms in the Gram terms satisfy their side conditions. -/
  grams_ok : ∀ g ∈ OD.grams, BOK g.1
  /-- The weights are nonnegative. -/
  wts_nn : ∀ w ∈ OD.wts, 0 ≤ w.2.2.2.2
  /-- The weight terms are on adjacent roots. -/
  wts_ok : ∀ w ∈ OD.wts, Adj w.1 w.2.1 ∧ Adj w.2.2.1 w.2.2.2.1
  /-- The multipliers of the products are nonnegative. -/
  prods_nn : ∀ p ∈ OD.prods, 0 ≤ p.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ p ∈ OD.prods, BOK p.1 ∧ BOK p.2.1
  /-- The identity `ν − 𝓠 = (1/1152) Σ_k ρ(famW k (Yq x))` at each stationary point of `V`. -/
  rem : ∀ x, OnV x → StatB x →
    OD.nu - PhiOrb T0 T1 OD x = (1 / 1152) * ∑ k : Fin 1152, evalRho rho (famW k (Yq x))
  /-- The monomials of `ρ` have degree at most `4`. -/
  deg : ∀ p ∈ rho, p.1.length ≤ 4
  /-- The coefficients of `ρ` have absolute sum at most `L`. -/
  l1 : (rho.map fun p => |p.2|).sum ≤ L
  /-- The final inequality `ν + L (1 + T₁ + T₁²) < 0`. -/
  empty : OD.nu + (L : ℝ) * (1 + T1 + T1 ^ 2) < 0

/-! ### Bounds on monomials -/

lemma sq_le_sumSq (z : Fin 96 → ℝ) (c : Fin 96) : z c ^ 2 ≤ ∑ d, z d ^ 2 :=
  Finset.single_le_sum (f := fun d => z d ^ 2) (fun d _ => sq_nonneg (z d)) (Finset.mem_univ c)

lemma abs_le_sqrt_sumSq (z : Fin 96 → ℝ) (c : Fin 96) : |z c| ≤ Real.sqrt (∑ d, z d ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_sumSq z c)

/-- `|Π_{c ∈ m} z_c| ≤ √M ^ |m|`. -/
lemma abs_evalM_le (m : List (Fin 96)) (z : Fin 96 → ℝ) :
    |evalM m z| ≤ Real.sqrt (∑ d, z d ^ 2) ^ m.length := by
  induction m with
  | nil => simp [evalM]
  | cons c m ih =>
    rw [evalM_cons, abs_mul, List.length_cons, pow_succ, mul_comm (Real.sqrt _ ^ _)]
    exact mul_le_mul (abs_le_sqrt_sumSq z c) ih (abs_nonneg _) (Real.sqrt_nonneg _)

lemma pow_le_one_add (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : k ≤ 4) : t ^ k ≤ 1 + t ^ 2 + t ^ 4 := by
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h4 : 0 ≤ t ^ 4 := by positivity
  rcases le_total t 1 with h | h
  · have : t ^ k ≤ 1 := pow_le_one₀ ht h
    linarith
  · have : t ^ k ≤ t ^ 4 := pow_le_pow_right₀ h hk
    linarith

/-- A monomial of degree at most `4` is bounded by `1 + M + M²`, `M = Σ_c z_c²`. -/
lemma abs_evalM_le_poly (m : List (Fin 96)) (hm : m.length ≤ 4) (z : Fin 96 → ℝ) :
    |evalM m z| ≤ 1 + (∑ d, z d ^ 2) + (∑ d, z d ^ 2) ^ 2 := by
  have hM : 0 ≤ ∑ d, z d ^ 2 := Finset.sum_nonneg fun d _ => sq_nonneg (z d)
  have hs := Real.sq_sqrt hM
  have h := pow_le_one_add (Real.sqrt (∑ d, z d ^ 2)) (Real.sqrt_nonneg _) m.length hm
  have h4 : Real.sqrt (∑ d, z d ^ 2) ^ 4 = (∑ d, z d ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]
  rw [hs, h4] at h
  exact (abs_evalM_le m z).trans h

lemma l1_nonneg (rho : List (List (Fin 96) × ℚ)) : 0 ≤ (rho.map fun p => |p.2|).sum :=
  List.sum_nonneg fun t ht => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
    exact abs_nonneg _

/-- `|ρ(z)| ≤ (Σ|c|) (1 + M + M²)`. -/
lemma abs_evalRho_le (rho : List (List (Fin 96) × ℚ)) (hdeg : ∀ p ∈ rho, p.1.length ≤ 4)
    (z : Fin 96 → ℝ) :
    |evalRho rho z| ≤
      (((rho.map fun p => |p.2|).sum : ℚ) : ℝ) * (1 + (∑ d, z d ^ 2) + (∑ d, z d ^ 2) ^ 2) := by
  induction rho with
  | nil => simp [evalRho]
  | cons p rho ih =>
    have hp := abs_evalM_le_poly p.1 (hdeg p (List.mem_cons_self ..)) z
    have ih' := ih fun q hq => hdeg q (List.mem_cons_of_mem _ hq)
    simp only [evalRho, List.map_cons, List.sum_cons] at ih' ⊢
    push_cast
    calc |(p.2 : ℝ) * evalM p.1 z + (rho.map fun p => (p.2 : ℝ) * evalM p.1 z).sum|
        ≤ |(p.2 : ℝ)| * |evalM p.1 z| + |(rho.map fun p => (p.2 : ℝ) * evalM p.1 z).sum| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(p.2 : ℝ)| * (1 + (∑ d, z d ^ 2) + (∑ d, z d ^ 2) ^ 2) +
            (((rho.map fun p => |p.2|).sum : ℚ) : ℝ) *
              (1 + (∑ d, z d ^ 2) + (∑ d, z d ^ 2) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) ih'
      _ = _ := by push_cast; ring

/-! ### The 1152 signed permutations keep `M` -/

lemma cI_eq_finProd (i : Fin 24) (a : Fin 4) : cI i a = finProdFinEquiv (i, a) := by
  ext; simp only [cI, finProdFinEquiv_apply_val]; omega

lemma sumSq_Yq (x : XB) : ∑ c, Yq x c ^ 2 = MB x := by
  rw [MB_eq_Yq, ← Fintype.sum_equiv finProdFinEquiv (fun p => Yq x (cI p.1 p.2) ^ 2)
    (fun c => Yq x c ^ 2) (fun p => by rw [cI_eq_finProd]), Fintype.sum_prod_type]

/-- `|famW k (Yq x)|² = M(x)`. -/
lemma sumSq_famW (k : Fin 1152) (x : XB) : ∑ c, famW k (Yq x) c ^ 2 = MB x := by
  rw [← Yq_symW, sumSq_Yq, XBSym.MB_act]

/-! ### Soundness -/

/-- An orbit certificate with a remainder on orbit representatives gives data that passes
Jaswal's `CheckB` (with `β₀ = β₁ = β₂ = L`). -/
theorem checkB_of_orbitY {T0 T1 : ℝ} {OD : OrbitBData} {rho : List (List (Fin 96) × ℚ)} {L : ℚ}
    (h : CheckBOrbitY T0 T1 OD rho L) : ∃ D, CheckB T0 T1 D := by
  have hL : (0 : ℝ) ≤ L := by exact_mod_cast (l1_nonneg rho).trans h.l1
  refine ⟨{ OD.toBData with β0 := L, β1 := L, β2 := L }, ?_⟩
  exact {
    S_nn := fun x => List.sum_nonneg fun t ht => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (h.orb_nn p hp) (h.S_nn _)
    grams_nn := by
      intro g hg x
      obtain ⟨p, hp, hg'⟩ := List.mem_flatMap.1 hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
      exact mul_nonneg (h.orb_nn p hp) (h.grams_nn g0 hg0 _)
    grams_ok := by
      intro g hg
      obtain ⟨p, hp, hg'⟩ := List.mem_flatMap.1 hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
      exact p.1.bok_pullF (h.grams_ok g0 hg0)
    wts_nn := by
      intro w hw
      obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.1 hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw'
      exact mul_nonneg (h.orb_nn p hp) (h.wts_nn w0 hw0)
    wts_ok := by
      intro w hw
      obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.1 hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw'
      exact ⟨(p.1.adj_symm_iff _ _).2 (h.wts_ok w0 hw0).1,
        (p.1.adj_symm_iff _ _).2 (h.wts_ok w0 hw0).2⟩
    prods_nn := by
      intro q hq
      obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.1 hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
      exact mul_nonneg (h.orb_nn p hp) (h.prods_nn q0 hq0)
    prods_ok := by
      intro q hq
      obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.1 hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
      exact ⟨p.1.bok_pullF (h.prods_ok q0 hq0).1, p.1.bok_pullF (h.prods_ok q0 hq0).2⟩
    β1_nn := hL
    β2_nn := hL
    main := by
      intro x hV hS
      have hr := h.rem x hV hS
      change -((L : ℝ) + L * MB x + L * MB x ^ 2) ≤ OD.nu - PhiB T0 T1 OD.toBData x
      rw [phiB_toBData, hr]
      have hk : ∀ k : Fin 1152, -((L : ℝ) * (1 + MB x + MB x ^ 2)) ≤
          evalRho rho (famW k (Yq x)) := by
        intro k
        have hb := abs_evalRho_le rho h.deg (famW k (Yq x))
        rw [sumSq_famW] at hb
        have hl : (((rho.map fun p => |p.2|).sum : ℚ) : ℝ) ≤ L := by exact_mod_cast h.l1
        have hM : 0 ≤ 1 + MB x + MB x ^ 2 := by
          have : 0 ≤ MB x := by rw [← sumSq_Yq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          positivity
        have := neg_abs_le (evalRho rho (famW k (Yq x)))
        nlinarith [mul_le_mul_of_nonneg_right hl hM]
      have hs := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 1152))) => hk k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      push_cast at hs
      linarith
    empty := by
      change OD.nu + (L : ℝ) + L * T1 + L * T1 ^ 2 < 0
      linarith [h.empty] }

/-- The orbit certificates of the three class B rows, with remainders on orbit representatives. -/
def CapBOrbitYDataCheck : Prop :=
  (∃ OD rho L, CheckBOrbitY (49 / 100) (1521 / 2500) OD rho L) ∧
  (∃ OD rho L, CheckBOrbitY (1521 / 2500) (289 / 400) OD rho L) ∧
  (∃ OD rho L, CheckBOrbitY (289 / 400) (3 / 4) OD rho L)

/-- These certificates meet the contract of `CaptureDataOrbit`. -/
theorem capB_orbitY_sound : CapBOrbitSound CapBOrbitYDataCheck := by
  rintro ⟨⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩, ⟨_, _, _, h3⟩⟩
  exact ⟨checkB_of_orbitY h1, checkB_of_orbitY h2, checkB_of_orbitY h3⟩

/-- **Proposition 5.3**, from the class A data and these orbit certificates of the class B rows. -/
theorem prop_capture_of_orbitY (hA : CapADataCheck) (hB : CapBOrbitYDataCheck) : PropCapture :=
  prop_capture_of_data_or capB_orbitY_sound hA (Or.inr hB)

end D4Packing.Capture.Files
