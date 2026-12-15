/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Optimal Experimental Design & Sensor Placement for Linearised Tomography in `ℝ^d`

Track T, rung T4. A linearised (Born-level) tomography experiment measures the unknown contrast
coefficients `η ∈ ℝ^n` (`d = card n`) through a family of sensors `A j : Matrix m n ℝ`, each read
with weight (dwell time / repetition count) `w j ≥ 0` and unit Gaussian noise. The Fisher
information matrix of the design is

  `F(w) = ∑ⱼ wⱼ Aⱼᵀ Aⱼ`  (`fisher`).

Classical optimality criteria score a design through the spectrum of `F`:
* **A-optimality** minimises `trace F⁻¹` (mean squared error of the least-squares estimator);
* **D-optimality** maximises `det F` (volume of the confidence ellipsoid);
* **E-optimality** maximises `λ_min(F)` (worst-direction variance), and the condition number
  `κ(F) = λ_max / λ_min` measures the stability of the inversion.

## Main results

* `posSemidef_fisher`, `trace_fisher`: `F(w) ⪰ 0` and `trace F(w) = ∑ⱼ wⱼ ‖Aⱼ‖_F²` (the
  measurement budget).
* `sq_trace_le_card_mul_frobSq`, `sq_trace_eq_card_mul_frobSq_iff`: `(trace F)² ≤ d ‖F‖_F²`, with
  equality iff `F = (trace F / d) • 1`, through the exact identity
  `d ‖F‖_F² - (trace F)² = d ‖F - (trace F / d) • 1‖_F²` (`card_mul_frobSq_sub_sq_trace`).
* **A-criterion**: `card_sq_le_trace_mul_trace_inv`: for `F ≻ 0`, `d² ≤ trace F · trace F⁻¹`, with
  equality iff `F` is tight (`card_sq_eq_trace_mul_trace_inv_iff`). So for a fixed budget
  `trace F = B`, `trace F⁻¹ ≥ d² / B` and tight designs are exactly the A-optimal ones.
* **D-criterion**: `det_le_trace_div_card_pow`: for `F ⪰ 0`, `det F ≤ (trace F / d)^d`, with
  equality iff `F` is tight (`det_eq_trace_div_card_pow_iff`).
* **E-criterion and conditioning**: `minEig_le_trace_div_card`, `minEig_eq_trace_div_card_iff`,
  `one_le_condNum`, `condNum_eq_one_iff`: `λ_min ≤ trace F / d` with equality iff tight, and
  `κ(F) = 1` iff tight.
* **Frames and the Welch bounds**: `frameOp v = ∑ⱼ vⱼ vⱼᵀ` is the Fisher matrix of rank-one
  sensors (`frameOp_eq_fisher`); `frobSq_frameOp` gives `‖S‖_F² = ∑ⱼₖ ⟨vⱼ, vₖ⟩²` (frame potential);
  `welch_frame_potential` / `welch_frame_potential_eq_iff`: `(∑ⱼ ‖vⱼ‖²)² ≤ d ∑ⱼₖ ⟨vⱼ, vₖ⟩²`,
  equality iff the frame is tight; `welch_coherence`: for `N` unit vectors with all `⟨vⱼ, vₖ⟩² ≤ μ`
  (`j ≠ k`), `N - d ≤ d (N - 1) μ`.
* **Witnesses**: `frameOp_stdBasis` (orthonormal basis frame, `S = 1`, all `d`) and the 3D
  icosahedral equiangular tight frame `icosaFrame` (`frameOp_icosaFrame`:
  `S = 2(φ + 2) • 1`; `icosaFrame_equiangular`: `5 ⟨vⱼ, vₖ⟩² = ‖vⱼ‖² ‖vₖ‖²`, which is equality in
  the Welch coherence bound `(N - d)/(d (N - 1)) = 1/5` for `N = 6`, `d = 3`).
* `optimalExperimentalDesignSensorPlacementTomographyND`: capstone bundling the three criteria and
  their common equality case for an arbitrary positive-definite sensor design.

Everything is finite-dimensional and exact; there is no hypothesis beyond the stated ones.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND

open Matrix Finset

variable {n ι m : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype m]

/-! ## Section 1: Fisher information of a sensor design -/

/-- Fisher information matrix `∑ⱼ wⱼ Aⱼᵀ Aⱼ` of the weighted sensor design `(A, w)`. -/
def fisher (A : ι → Matrix m n ℝ) (w : ι → ℝ) : Matrix n n ℝ :=
  ∑ j, w j • ((A j)ᵀ * A j)

/-- Squared Frobenius norm `∑ₐ ∑_b M a b ^ 2`. -/
def frobSq {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) : ℝ :=
  ∑ a, ∑ b, M a b ^ 2

/-- A design (or any square matrix) is *tight* when it is a scalar multiple of the identity. -/
def IsTight (F : Matrix n n ℝ) : Prop :=
  ∃ c : ℝ, F = c • (1 : Matrix n n ℝ)

omit [Fintype n] [DecidableEq n] in
theorem posSemidef_fisher (A : ι → Matrix m n ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (fisher A w).PosSemidef := by
  unfold fisher
  refine posSemidef_sum _ fun j _ => ?_
  have h := posSemidef_conjTranspose_mul_self (A j)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (hw j)

omit [DecidableEq n] in
theorem trace_transpose_mul_self (B : Matrix m n ℝ) : (Bᵀ * B).trace = frobSq B := by
  simp only [trace, Matrix.diag, frobSq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (sq _).symm

omit [DecidableEq n] in
theorem trace_fisher (A : ι → Matrix m n ℝ) (w : ι → ℝ) :
    (fisher A w).trace = ∑ j, w j * frobSq (A j) := by
  simp [fisher, trace_sum, trace_smul, trace_transpose_mul_self]

/-! ## Section 2: the Frobenius identity behind tightness -/

theorem frobSq_nonneg {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) :
    0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_eq_zero_iff {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) :
    frobSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg (M a b)).1 h a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (M a b)).1 h1 b
      (Finset.mem_univ b)
    simpa using h2
  · rintro rfl
    simp [frobSq]

/-- `‖F - c • 1‖_F² = ‖F‖_F² - 2 c trace F + c² d`. -/
theorem frobSq_sub_smul_one (F : Matrix n n ℝ) (c : ℝ) :
    frobSq (F - c • (1 : Matrix n n ℝ)) =
      frobSq F - 2 * c * F.trace + c ^ 2 * Fintype.card n := by
  have key : ∀ a b, (F - c • (1 : Matrix n n ℝ)) a b ^ 2 =
      F a b ^ 2 - 2 * c * (if a = b then F a b else 0) + c ^ 2 * (if a = b then 1 else 0) := by
    intro a b
    by_cases h : a = b
    · subst h; simp; ring
    · simp [h, one_apply_ne h]
  simp only [frobSq, key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace, Matrix.diag]
  simp

/-- Exact identity `d ‖F‖_F² - (trace F)² = d ‖F - (trace F / d) • 1‖_F²`. -/
theorem card_mul_frobSq_sub_sq_trace [Nonempty n] (F : Matrix n n ℝ) :
    (Fintype.card n : ℝ) * frobSq F - F.trace ^ 2 =
      (Fintype.card n : ℝ) *
        frobSq (F - (F.trace / Fintype.card n) • (1 : Matrix n n ℝ)) := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by positivity
  rw [frobSq_sub_smul_one]
  field_simp
  ring

omit [DecidableEq n] in
theorem sq_trace_le_card_mul_frobSq (F : Matrix n n ℝ) :
    F.trace ^ 2 ≤ (Fintype.card n : ℝ) * frobSq F := by
  classical
  cases isEmpty_or_nonempty n
  · simp [trace, frobSq]
  · have := card_mul_frobSq_sub_sq_trace F
    have h0 := frobSq_nonneg (F - (F.trace / Fintype.card n) • (1 : Matrix n n ℝ))
    nlinarith [show (0 : ℝ) ≤ Fintype.card n by positivity]

theorem isTight_iff [Nonempty n] (F : Matrix n n ℝ) :
    IsTight F ↔ F = (F.trace / Fintype.card n) • (1 : Matrix n n ℝ) := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨c, rfl⟩
  have hd : (Fintype.card n : ℝ) ≠ 0 := by positivity
  rw [trace_smul, trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hd]

theorem sq_trace_eq_card_mul_frobSq_iff [Nonempty n] (F : Matrix n n ℝ) :
    F.trace ^ 2 = (Fintype.card n : ℝ) * frobSq F ↔ IsTight F := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have h := card_mul_frobSq_sub_sq_trace F
  rw [isTight_iff, ← sub_eq_zero (a := F), ← frobSq_eq_zero_iff]
  constructor
  · intro he
    have : (Fintype.card n : ℝ) *
        frobSq (F - (F.trace / Fintype.card n) • (1 : Matrix n n ℝ)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hd
  · intro he
    rw [he, mul_zero] at h
    linarith

/-! ## Section 3: A-optimality -/

/-- Exact expansion `(F - t)F⁻¹(F - t) = F - 2t + t² F⁻¹` behind the A-criterion. -/
theorem sub_mul_inv_mul_sub {F : Matrix n n ℝ} (hF : F.PosDef) (t : ℝ) :
    (F - t • (1 : Matrix n n ℝ)) * F⁻¹ * (F - t • (1 : Matrix n n ℝ)) =
      F - (2 * t) • (1 : Matrix n n ℝ) + t ^ 2 • F⁻¹ := by
  have h : IsUnit F.det := (isUnit_iff_isUnit_det F).1 hF.isUnit
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mul_nonsing_inv _ h, nonsing_inv_mul _ h, smul_sub, smul_smul]
  module

theorem trace_sub_mul_inv_mul_sub {F : Matrix n n ℝ} (hF : F.PosDef) (t : ℝ) :
    ((F - t • (1 : Matrix n n ℝ)) * F⁻¹ * (F - t • (1 : Matrix n n ℝ))).trace =
      F.trace - 2 * t * Fintype.card n + t ^ 2 * F⁻¹.trace := by
  rw [sub_mul_inv_mul_sub hF, trace_add, trace_sub, trace_smul, trace_smul, trace_one]
  simp [smul_eq_mul]

theorem posSemidef_sub_mul_inv_mul_sub {F : Matrix n n ℝ} (hF : F.PosDef) (t : ℝ) :
    ((F - t • (1 : Matrix n n ℝ)) * F⁻¹ * (F - t • (1 : Matrix n n ℝ))).PosSemidef := by
  have hB : (F - t • (1 : Matrix n n ℝ))ᴴ = F - t • (1 : Matrix n n ℝ) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hF.isHermitian.eq, star_trivial]
  have := hF.inv.posSemidef.conjTranspose_mul_mul_same (F - t • (1 : Matrix n n ℝ))
  rwa [hB] at this

/-- **A-criterion lower bound**: `d² ≤ trace F · trace F⁻¹` for every positive-definite `F`. -/
theorem card_sq_le_trace_mul_trace_inv {F : Matrix n n ℝ} (hF : F.PosDef) :
    (Fintype.card n : ℝ) ^ 2 ≤ F.trace * F⁻¹.trace := by
  cases isEmpty_or_nonempty n
  · simp
  have hd : (0 : ℝ) < Fintype.card n := by positivity
  have htr : 0 < F.trace := hF.trace_pos
  set t := F.trace / Fintype.card n with ht
  have htpos : 0 < t := by positivity
  have h0 := (posSemidef_sub_mul_inv_mul_sub hF t).trace_nonneg
  rw [trace_sub_mul_inv_mul_sub hF] at h0
  have htd : F.trace = t * Fintype.card n := by rw [ht]; field_simp
  rw [htd] at h0 ⊢
  have h1 : (Fintype.card n : ℝ) ≤ t * F⁻¹.trace := by
    have : t * Fintype.card n ≤ t * (t * F⁻¹.trace) := by nlinarith
    exact le_of_mul_le_mul_left this htpos
  nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]

/-- **A-criterion equality case**: `d² = trace F · trace F⁻¹` iff `F` is tight. -/
theorem card_sq_eq_trace_mul_trace_inv_iff [Nonempty n] {F : Matrix n n ℝ} (hF : F.PosDef) :
    (Fintype.card n : ℝ) ^ 2 = F.trace * F⁻¹.trace ↔ IsTight F := by
  have hd : (0 : ℝ) < Fintype.card n := by positivity
  have htr : 0 < F.trace := hF.trace_pos
  constructor
  · intro he
    set t := F.trace / Fintype.card n with ht
    have htd : F.trace = t * Fintype.card n := by rw [ht]; field_simp
    have hM := posSemidef_sub_mul_inv_mul_sub hF t
    have hz : ((F - t • (1 : Matrix n n ℝ)) * F⁻¹ *
        (F - t • (1 : Matrix n n ℝ))).trace = 0 := by
      rw [trace_sub_mul_inv_mul_sub hF]
      rw [htd] at he ⊢
      have h1 : (Fintype.card n : ℝ) = t * F⁻¹.trace := by
        have : (Fintype.card n : ℝ) * Fintype.card n =
            (Fintype.card n : ℝ) * (t * F⁻¹.trace) := by rw [← sq, he]; ring
        exact mul_left_cancel₀ hd.ne' this
      have : t ^ 2 * F⁻¹.trace = t * Fintype.card n := by rw [h1]; ring
      rw [this]; ring
    rw [hM.trace_eq_zero_iff] at hz
    have hu : IsUnit F.det := (isUnit_iff_isUnit_det F).1 hF.isUnit
    have hBB : (F - t • (1 : Matrix n n ℝ)) * (F - t • (1 : Matrix n n ℝ)) = 0 := by
      have := congrArg (F * ·) hz
      simp only [mul_zero] at this
      rw [← this]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        mul_nonsing_inv _ hu, nonsing_inv_mul _ hu]
    have hB : (F - t • (1 : Matrix n n ℝ))ᴴ = F - t • (1 : Matrix n n ℝ) := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hF.isHermitian.eq,
        star_trivial]
    have hBB' : (F - t • (1 : Matrix n n ℝ))ᴴ * (F - t • (1 : Matrix n n ℝ)) = 0 := by
      rw [hB]; exact hBB
    rw [conjTranspose_mul_self_eq_zero, sub_eq_zero] at hBB'
    exact ⟨t, hBB'⟩
  · rintro ⟨c, rfl⟩
    have hc : 0 < c := by
      have := hF.trace_pos
      rw [trace_smul, trace_one, smul_eq_mul] at this
      exact pos_of_mul_pos_left this (by positivity)
    have hinv : (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hinv, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
    field_simp

/-! ## Section 4: spectral form of tightness -/

theorem isTight_of_eigenvalues {F : Matrix n n ℝ} (hF : F.IsHermitian) {c : ℝ}
    (h : ∀ i, hF.eigenvalues i = c) : IsTight F := by
  refine ⟨c, ?_⟩
  have hd : diagonal (RCLike.ofReal ∘ hF.eigenvalues) = c • (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  conv_lhs => rw [hF.spectral_theorem, hd]
  rw [map_smul, map_one]

theorem eigenvalues_of_isTight {F : Matrix n n ℝ} (hF : F.IsHermitian) {c : ℝ}
    (h : F = c • (1 : Matrix n n ℝ)) (i : n) : hF.eigenvalues i = c := by
  have key : ∀ U, Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U F = c • (1 : Matrix n n ℝ) := by
    intro U; rw [h, map_smul, map_one]
  have := hF.conjStarAlgAut_star_eigenvectorUnitary
  rw [key] at this
  have := congrFun (congrFun this i) i
  simpa using this.symm

theorem isTight_iff_eigenvalues {F : Matrix n n ℝ} (hF : F.IsHermitian) :
    IsTight F ↔ ∃ c, ∀ i, hF.eigenvalues i = c :=
  ⟨fun ⟨c, hc⟩ => ⟨c, eigenvalues_of_isTight hF hc⟩, fun ⟨_, hc⟩ => isTight_of_eigenvalues hF hc⟩

theorem trace_eq_sum_eigenvalues_real {F : Matrix n n ℝ} (hF : F.IsHermitian) :
    F.trace = ∑ i, hF.eigenvalues i := by
  simpa using hF.trace_eq_sum_eigenvalues

theorem det_eq_prod_eigenvalues_real {F : Matrix n n ℝ} (hF : F.IsHermitian) :
    F.det = ∏ i, hF.eigenvalues i := by
  simpa using hF.det_eq_prod_eigenvalues

/-! ## Section 5: D-optimality -/

/-- **D-criterion bound**: `det F ≤ (trace F / d)^d` for every positive-semidefinite `F`. -/
theorem det_le_trace_div_card_pow {F : Matrix n n ℝ} (hF : F.PosSemidef) :
    F.det ≤ (F.trace / Fintype.card n) ^ Fintype.card n := by
  cases isEmpty_or_nonempty n
  · simp
  have hd : (0 : ℝ) < Fintype.card n := by positivity
  have hdn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have hl : ∀ i, 0 ≤ hF.isHermitian.eigenvalues i := hF.eigenvalues_nonneg
  have amgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset n)
    (fun _ => (Fintype.card n : ℝ)⁻¹) hF.isHermitian.eigenvalues
    (fun _ _ => inv_nonneg.2 hd.le) (by simp [Finset.card_univ]) (fun i _ => hl i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hl i), ← Finset.mul_sum,
    ← trace_eq_sum_eigenvalues_real, ← det_eq_prod_eigenvalues_real] at amgm
  have hdet : 0 ≤ F.det := by
    rw [det_eq_prod_eigenvalues_real hF.isHermitian]; exact Finset.prod_nonneg fun i _ => hl i
  calc F.det = (F.det ^ ((Fintype.card n : ℝ)⁻¹)) ^ Fintype.card n :=
        (Real.rpow_inv_natCast_pow hdet hdn).symm
    _ ≤ ((Fintype.card n : ℝ)⁻¹ * F.trace) ^ Fintype.card n :=
        pow_le_pow_left₀ (by positivity) amgm _
    _ = (F.trace / Fintype.card n) ^ Fintype.card n := by rw [inv_mul_eq_div]

/-- **D-criterion equality case**: `det F = (trace F / d)^d` iff `F` is tight. -/
theorem det_eq_trace_div_card_pow_iff [Nonempty n] {F : Matrix n n ℝ} (hF : F.PosSemidef) :
    F.det = (F.trace / Fintype.card n) ^ Fintype.card n ↔ IsTight F := by
  have hd : (0 : ℝ) < Fintype.card n := by positivity
  have hdn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have hl : ∀ i, 0 ≤ hF.isHermitian.eigenvalues i := hF.eigenvalues_nonneg
  constructor
  · intro he
    have hdet : 0 ≤ F.det := by
      rw [det_eq_prod_eigenvalues_real hF.isHermitian]; exact Finset.prod_nonneg fun i _ => hl i
    have htr : 0 ≤ F.trace := hF.trace_nonneg
    have hroot : F.det ^ ((Fintype.card n : ℝ)⁻¹) = (Fintype.card n : ℝ)⁻¹ * F.trace := by
      rw [he, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hd.ne', Real.rpow_one, inv_mul_eq_div]
    have amgm := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (Finset.univ : Finset n)
      (fun _ => (Fintype.card n : ℝ)⁻¹) hF.isHermitian.eigenvalues
      (fun _ _ => inv_pos.2 hd) (by simp [Finset.card_univ]) (fun i _ => hl i)).1 (by
        rw [Real.finsetProd_rpow _ _ (fun i _ => hl i), ← Finset.mul_sum,
          ← trace_eq_sum_eigenvalues_real, ← det_eq_prod_eigenvalues_real]
        exact hroot)
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact isTight_of_eigenvalues hF.isHermitian fun i =>
      amgm i (Finset.mem_univ _) i₀ (Finset.mem_univ _)
  · rintro ⟨c, rfl⟩
    rw [det_smul, det_one, mul_one, trace_smul, trace_one, smul_eq_mul,
      mul_div_cancel_right₀ _ hd.ne']

/-! ## Section 6: E-optimality and conditioning -/

/-- Smallest eigenvalue `λ_min(F)` (the E-criterion). -/
def minEig [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hF.eigenvalues

/-- Largest eigenvalue `λ_max(F)`. -/
def maxEig [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hF.eigenvalues

/-- Spectral condition number `κ(F) = λ_max / λ_min`. -/
def condNum [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) : ℝ :=
  maxEig hF / minEig hF

theorem minEig_le [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) (i : n) :
    minEig hF ≤ hF.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_maxEig [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) (i : n) :
    hF.eigenvalues i ≤ maxEig hF :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- **E-criterion bound**: `λ_min(F) ≤ trace F / d`. -/
theorem minEig_le_trace_div_card [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) :
    minEig hF ≤ F.trace / Fintype.card n := by
  have hd : (0 : ℝ) < Fintype.card n := by positivity
  rw [le_div_iff₀ hd, trace_eq_sum_eigenvalues_real hF, mul_comm]
  have := Finset.card_nsmul_le_sum (Finset.univ : Finset n) hF.eigenvalues (minEig hF)
    (fun i _ => minEig_le hF i)
  simpa [Finset.card_univ] using this

theorem eigenvalues_eq_of_sum_eq [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian)
    (h : (Fintype.card n : ℝ) * minEig hF = F.trace) (i : n) : hF.eigenvalues i = minEig hF := by
  rw [trace_eq_sum_eigenvalues_real hF] at h
  have hs : ∑ j, (hF.eigenvalues j - minEig hF) = 0 := by
    rw [Finset.sum_sub_distrib, ← h]; simp [Finset.card_univ]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (minEig_le hF j)).1 hs i
    (Finset.mem_univ i)
  linarith

/-- **E-criterion equality case**: `λ_min(F) = trace F / d` iff `F` is tight. -/
theorem minEig_eq_trace_div_card_iff [Nonempty n] {F : Matrix n n ℝ} (hF : F.IsHermitian) :
    minEig hF = F.trace / Fintype.card n ↔ IsTight F := by
  have hd : (0 : ℝ) < Fintype.card n := by positivity
  constructor
  · intro he
    refine isTight_of_eigenvalues hF (c := minEig hF) fun i => eigenvalues_eq_of_sum_eq hF ?_ i
    rw [he]; field_simp
  · rintro ⟨c, hc⟩
    have hall := eigenvalues_of_isTight hF hc
    have hmin : minEig hF = c := by
      obtain ⟨i₀⟩ := ‹Nonempty n›
      exact le_antisymm (hall i₀ ▸ minEig_le hF i₀) (Finset.le_inf' _ _ fun i _ => (hall i).ge)
    rw [hmin, hc, trace_smul, trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hd.ne']

theorem minEig_pos [Nonempty n] {F : Matrix n n ℝ} (hF : F.PosDef) :
    0 < minEig hF.isHermitian := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hF.isHermitian.eigenvalues
  rw [minEig, hi]; exact hF.eigenvalues_pos i

theorem one_le_condNum [Nonempty n] {F : Matrix n n ℝ} (hF : F.PosDef) :
    1 ≤ condNum hF.isHermitian := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  rw [condNum, one_le_div (minEig_pos hF)]
  exact (minEig_le _ i₀).trans (le_maxEig _ i₀)

/-- **Conditioning**: `κ(F) = 1` iff `F` is tight. -/
theorem condNum_eq_one_iff [Nonempty n] {F : Matrix n n ℝ} (hF : F.PosDef) :
    condNum hF.isHermitian = 1 ↔ IsTight F := by
  have hpos := minEig_pos hF
  rw [condNum, div_eq_one_iff_eq hpos.ne', isTight_iff_eigenvalues hF.isHermitian]
  constructor
  · intro h
    exact ⟨_, fun i => le_antisymm (h ▸ le_maxEig _ i) (minEig_le _ i)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hmin : minEig hF.isHermitian = c :=
      le_antisymm ((minEig_le _ i₀).trans (hc i₀).le) (Finset.le_inf' _ _ fun i _ => (hc i).ge)
    exact le_antisymm (Finset.sup'_le _ _ fun i _ => (hc i).le.trans hmin.ge)
      ((minEig_le _ i₀).trans (le_maxEig _ i₀))

/-! ## Section 7: frames, the frame potential and the Welch bounds -/

/-- Frame operator `S = ∑ⱼ vⱼ vⱼᵀ` of a finite family of sensor directions. -/
def frameOp (v : ι → n → ℝ) : Matrix n n ℝ :=
  ∑ j, vecMulVec (v j) (v j)

omit [Fintype n] [DecidableEq n] in
theorem frameOp_apply (v : ι → n → ℝ) (a b : n) : frameOp v a b = ∑ j, v j a * v j b := by
  simp [frameOp, Matrix.sum_apply, vecMulVec_apply]

omit [Fintype n] [DecidableEq n] in
/-- Rank-one sensors `Aⱼ = vⱼᵀ` with unit weights have Fisher matrix equal to the frame operator. -/
theorem frameOp_eq_fisher (v : ι → n → ℝ) :
    frameOp v = fisher (fun j => replicateRow (Fin 1) (v j)) (fun _ => 1) := by
  ext a b
  simp [frameOp_apply, fisher, Matrix.sum_apply, Matrix.mul_apply, replicateCol_apply,
    replicateRow_apply]

omit [DecidableEq n] in
theorem trace_frameOp (v : ι → n → ℝ) : (frameOp v).trace = ∑ j, v j ⬝ᵥ v j := by
  simp only [trace, Matrix.diag, frameOp_apply, dotProduct]
  exact Finset.sum_comm

omit [DecidableEq n] in
/-- The squared Frobenius norm of the frame operator is the frame potential `∑ⱼₖ ⟨vⱼ, vₖ⟩²`. -/
theorem frobSq_frameOp (v : ι → n → ℝ) :
    frobSq (frameOp v) = ∑ j, ∑ k, (v j ⬝ᵥ v k) ^ 2 := by
  simp only [frobSq, frameOp_apply, dotProduct, sq, Finset.sum_mul_sum]
  calc ∑ a, ∑ b, ∑ j, ∑ k, v j a * v j b * (v k a * v k b)
      = ∑ a, ∑ j, ∑ b, ∑ k, v j a * v j b * (v k a * v k b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ j, ∑ k, ∑ b, v j a * v j b * (v k a * v k b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ k, ∑ b, v j a * v j b * (v k a * v k b) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ a, ∑ b, v j a * v j b * (v k a * v k b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring

omit [DecidableEq n] in
/-- **Welch bound (frame potential)**: `(∑ⱼ ‖vⱼ‖²)² ≤ d ∑ⱼₖ ⟨vⱼ, vₖ⟩²`. -/
theorem welch_frame_potential (v : ι → n → ℝ) :
    (∑ j, v j ⬝ᵥ v j) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ j, ∑ k, (v j ⬝ᵥ v k) ^ 2 := by
  classical
  rw [← trace_frameOp, ← frobSq_frameOp]
  exact sq_trace_le_card_mul_frobSq _

/-- **Welch bound equality case**: equality iff the frame is tight. -/
theorem welch_frame_potential_eq_iff [Nonempty n] (v : ι → n → ℝ) :
    (∑ j, v j ⬝ᵥ v j) ^ 2 = (Fintype.card n : ℝ) * ∑ j, ∑ k, (v j ⬝ᵥ v k) ^ 2 ↔
      IsTight (frameOp v) := by
  rw [← trace_frameOp, ← frobSq_frameOp]
  exact sq_trace_eq_card_mul_frobSq_iff _

omit [DecidableEq n] in
/-- **Welch bound (coherence)**: for `N` unit-norm sensor directions in `ℝ^d` whose pairwise squared
correlations are all at most `μ`, `N - d ≤ d (N - 1) μ`; i.e. `μ ≥ (N - d) / (d (N - 1))`. -/
theorem welch_coherence [Nonempty ι] (v : ι → n → ℝ) (hv : ∀ j, v j ⬝ᵥ v j = 1) {μ : ℝ}
    (hμ : ∀ j k, j ≠ k → (v j ⬝ᵥ v k) ^ 2 ≤ μ) :
    (Fintype.card ι : ℝ) - Fintype.card n ≤
      (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) - 1) * μ := by
  classical
  have hW := welch_frame_potential v
  simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hW
  have hrow : ∀ j, ∑ k, (v j ⬝ᵥ v k) ^ 2 ≤ 1 + ((Fintype.card ι : ℝ) - 1) * μ := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hv, one_pow]
    have hcard : ((Finset.univ.erase j).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have := Finset.sum_le_card_nsmul (Finset.univ.erase j) (fun k => (v j ⬝ᵥ v k) ^ 2) μ
      (fun k hk => hμ j k (Finset.ne_of_mem_erase hk).symm)
    rw [nsmul_eq_mul, hcard] at this
    linarith
  have hsum : ∑ j, ∑ k, (v j ⬝ᵥ v k) ^ 2 ≤
      (Fintype.card ι : ℝ) * (1 + ((Fintype.card ι : ℝ) - 1) * μ) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hrow j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) ≤ Fintype.card n := by positivity
  have key : (Fintype.card ι : ℝ) * Fintype.card ι ≤
      (Fintype.card ι : ℝ) * (Fintype.card n * (1 + ((Fintype.card ι : ℝ) - 1) * μ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum hd]
  have := le_of_mul_le_mul_left key hN
  nlinarith

/-! ## Section 8: witnesses -/

/-- The orthonormal-basis frame `{eᵢ}` in any dimension is tight with `S = 1`. -/
theorem frameOp_stdBasis : frameOp (fun i : n => (Pi.single i (1 : ℝ) : n → ℝ)) = 1 := by
  ext a b
  rw [frameOp_apply]
  by_cases h : a = b
  · subst h; simp [Pi.single_apply]
  · simp [Pi.single_apply, one_apply_ne h, h]

/-- The six-vector frame `(0,1,p), (0,1,-p), (1,p,0), (1,-p,0), (p,0,1), (-p,0,1)` in `ℝ³`. For
`p = φ` (golden ratio) these are the six diagonals of the regular icosahedron. -/
def icosaFrameOf (p : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, p], ![0, 1, -p], ![1, p, 0], ![1, -p, 0], ![p, 0, 1], ![-p, 0, 1]]

open scoped goldenRatio in
/-- The six diagonals of the regular icosahedron in `ℝ³` (one vector per diagonal). -/
def icosaFrame : Fin 6 → Fin 3 → ℝ :=
  icosaFrameOf φ

/-- For every `p` the six-vector frame is tight: `S = 2 (1 + p²) • 1`. -/
theorem frameOp_icosaFrameOf (p : ℝ) :
    frameOp (icosaFrameOf p) = (2 * (1 + p ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext a b
  rw [frameOp_apply]
  fin_cases a <;> fin_cases b <;> simp [icosaFrameOf, Fin.sum_univ_succ] <;> ring

open scoped goldenRatio in
/-- The icosahedral frame is tight: `S = 2 (φ + 2) • 1`. -/
theorem frameOp_icosaFrame :
    frameOp icosaFrame = (2 * (φ + 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [icosaFrame, frameOp_icosaFrameOf, Real.goldenRatio_sq]
  ring_nf

theorem icosaFrameOf_norm_sq (p : ℝ) (j : Fin 6) :
    icosaFrameOf p j ⬝ᵥ icosaFrameOf p j = 1 + p ^ 2 := by
  fin_cases j <;> simp [icosaFrameOf, dotProduct, Fin.sum_univ_succ] <;> ring

theorem icosaFrameOf_equiangular {p : ℝ} (hp : p ^ 2 = p + 1) (j k : Fin 6) (hjk : j ≠ k) :
    5 * (icosaFrameOf p j ⬝ᵥ icosaFrameOf p k) ^ 2 =
      (icosaFrameOf p j ⬝ᵥ icosaFrameOf p j) * (icosaFrameOf p k ⬝ᵥ icosaFrameOf p k) := by
  rw [icosaFrameOf_norm_sq, icosaFrameOf_norm_sq]
  have e1 : (-(p ^ 2) - p + 1) * (p ^ 2 - (p + 1)) = 0 := by rw [hp]; ring
  have e2 : (4 * p ^ 2 + 4 * p - 4) * (p ^ 2 - (p + 1)) = 0 := by rw [hp]; ring
  fin_cases j <;> fin_cases k <;> (try exact absurd rfl hjk) <;>
    simp [icosaFrameOf, dotProduct, Fin.sum_univ_succ] <;> linarith [e1, e2]

open scoped goldenRatio in
/-- The icosahedral frame is **equiangular**: `5 ⟨vⱼ, vₖ⟩² = ‖vⱼ‖² ‖vₖ‖²` for `j ≠ k`, so every
pairwise squared correlation equals `1/5 = (N - d)/(d (N - 1))` (`N = 6`, `d = 3`): equality in the
Welch coherence bound. -/
theorem icosaFrame_equiangular (j k : Fin 6) (hjk : j ≠ k) :
    5 * (icosaFrame j ⬝ᵥ icosaFrame k) ^ 2 =
      (icosaFrame j ⬝ᵥ icosaFrame j) * (icosaFrame k ⬝ᵥ icosaFrame k) :=
  icosaFrameOf_equiangular Real.goldenRatio_sq j k hjk

/-- The Welch coherence ratio `(N - d)/(d (N - 1))` for `N = 6` sensors in `d = 3`. -/
theorem welch_ratio_icosa : ((6 : ℝ) - 3) / (3 * (6 - 1)) = 1 / 5 := by norm_num

/-! ## Section 9: optimal sensor placement at fixed budget -/

/-- **Tight designs are simultaneously A-, D- and E-optimal at a fixed budget.** If `F₀ ≻ 0` is
tight and `F ≻ 0` has the same trace (the same total measurement budget), then
`trace F₀⁻¹ ≤ trace F⁻¹`, `det F ≤ det F₀` and `λ_min(F) ≤ λ_min(F₀)`. -/
theorem tight_isOptimal [Nonempty n] {F₀ F : Matrix n n ℝ} (h₀ : F₀.PosDef) (hF : F.PosDef)
    (ht : IsTight F₀) (hB : F.trace = F₀.trace) :
    F₀⁻¹.trace ≤ F⁻¹.trace ∧ F.det ≤ F₀.det ∧ minEig hF.isHermitian ≤ minEig h₀.isHermitian := by
  have htr : 0 < F₀.trace := h₀.trace_pos
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (card_sq_eq_trace_mul_trace_inv_iff h₀).2 ht
    have h2 := card_sq_le_trace_mul_trace_inv hF
    rw [hB, h1] at h2
    exact le_of_mul_le_mul_left h2 htr
  · calc F.det ≤ (F.trace / Fintype.card n) ^ Fintype.card n :=
          det_le_trace_div_card_pow hF.posSemidef
      _ = F₀.det := by rw [hB]; exact ((det_eq_trace_div_card_pow_iff h₀.posSemidef).2 ht).symm
  · calc minEig hF.isHermitian ≤ F.trace / Fintype.card n := minEig_le_trace_div_card _
      _ = minEig h₀.isHermitian := by
          rw [hB]; exact ((minEig_eq_trace_div_card_iff h₀.isHermitian).2 ht).symm

/-- **Sensor placement**: among weighted sensor designs `(A, w)` and `(A, w')` with the same budget
`∑ⱼ wⱼ ‖Aⱼ‖_F² = ∑ⱼ w'ⱼ ‖Aⱼ‖_F²`, a design whose Fisher matrix is tight beats the other in all three
classical criteria. -/
theorem fisher_tight_isOptimal [Nonempty n] (A : ι → Matrix m n ℝ) {w w' : ι → ℝ}
    (h₀ : (fisher A w).PosDef) (hF : (fisher A w').PosDef) (ht : IsTight (fisher A w))
    (hB : ∑ j, w' j * frobSq (A j) = ∑ j, w j * frobSq (A j)) :
    (fisher A w)⁻¹.trace ≤ (fisher A w')⁻¹.trace ∧ (fisher A w').det ≤ (fisher A w).det ∧
      minEig hF.isHermitian ≤ minEig h₀.isHermitian :=
  tight_isOptimal h₀ hF ht (by rw [trace_fisher, trace_fisher, hB])

/-- **Capstone (T4).** For any positive-definite weighted sensor design `F = ∑ⱼ wⱼ Aⱼᵀ Aⱼ` in
`ℝ^d`: the budget is `trace F = ∑ⱼ wⱼ ‖Aⱼ‖_F²`; the A-, D- and E-criteria obey
`d² ≤ trace F · trace F⁻¹`, `det F ≤ (trace F / d)^d`, `λ_min(F) ≤ trace F / d`, and `κ(F) ≥ 1`; and
equality in each of the four holds iff the design is tight (`F = (trace F / d) • 1`). -/
theorem optimalExperimentalDesignSensorPlacementTomographyND [Nonempty n]
    (A : ι → Matrix m n ℝ) (w : ι → ℝ) (hF : (fisher A w).PosDef) :
    (fisher A w).trace = ∑ j, w j * frobSq (A j) ∧
    (Fintype.card n : ℝ) ^ 2 ≤ (fisher A w).trace * (fisher A w)⁻¹.trace ∧
    (fisher A w).det ≤ ((fisher A w).trace / Fintype.card n) ^ Fintype.card n ∧
    minEig hF.isHermitian ≤ (fisher A w).trace / Fintype.card n ∧
    1 ≤ condNum hF.isHermitian ∧
    ((Fintype.card n : ℝ) ^ 2 = (fisher A w).trace * (fisher A w)⁻¹.trace ↔
      IsTight (fisher A w)) ∧
    ((fisher A w).det = ((fisher A w).trace / Fintype.card n) ^ Fintype.card n ↔
      IsTight (fisher A w)) ∧
    (minEig hF.isHermitian = (fisher A w).trace / Fintype.card n ↔ IsTight (fisher A w)) ∧
    (condNum hF.isHermitian = 1 ↔ IsTight (fisher A w)) :=
  ⟨trace_fisher A w, card_sq_le_trace_mul_trace_inv hF,
    det_le_trace_div_card_pow hF.posSemidef, minEig_le_trace_div_card _, one_le_condNum hF,
    card_sq_eq_trace_mul_trace_inv_iff hF, det_eq_trace_div_card_pow_iff hF.posSemidef,
    minEig_eq_trace_div_card_iff _, condNum_eq_one_iff hF⟩

end MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND
