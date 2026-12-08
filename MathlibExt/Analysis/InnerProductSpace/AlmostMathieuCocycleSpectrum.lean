/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/-!
# Almost Mathieu cocycle: propagation, Wronskian and rational trace–band spectrum

For the almost Mathieu recurrence
`ψ(n + 1) + ψ(n - 1) + 2 λ cos(2 π (θ + n α)) ψ(n) = E ψ(n)` we prove

* `cocycle_mulVec_eq_pair`: the transfer cocycle propagates the pair `(ψ(n), ψ(n - 1))`,
  `(ψ(n + k), ψ(n + k - 1)) = A^{(k)}_E(θ + n α) (ψ(n), ψ(n - 1))`;
* `wronskian_const_of_cocycle`: the Wronskian of two solutions is constant (`det A^{(k)} = 1`);
* `exists_unitCircle_eigenvector_of_det_eq_one`: a real `SL(2)` matrix with `|tr M| ≤ 2` has a
  complex eigenvector whose eigenvalue lies on the unit circle;
* `exists_bloch_solution_of_abs_trace_le_two`: for rational `α = p / q` and
  `|tr A^{(q)}_E(θ)| ≤ 2` there is a bounded nonzero Bloch solution `ψ(n + q) = ζ ψ(n)`;
* `mem_spectrum_almostMathieuCLM_of_abs_trace_le_two`: such an `E` lies in the spectrum of
  `H_{p/q, λ, θ}` (Weyl sequence of truncations of the Bloch solution).
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Complex Matrix

section Propagation

/-- Action of a complexified transfer matrix on a pair. -/
theorem transfer_mulVec (α coupling θ E : ℝ) (n : ℤ) (w : Fin 2 → ℂ) :
    (almostMathieuTransferMatrix α coupling θ E n).map ofReal *ᵥ w =
      ![((E - almostMathieuPotential α coupling θ n : ℝ) : ℂ) * w 0 - w 1, w 0] := by
  ext i
  fin_cases i <;> simp [almostMathieuTransferMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Complexification commutes with matrix products. -/
theorem map_ofReal_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    (M * N).map ofReal = M.map ofReal * N.map ofReal :=
  Matrix.map_mul (f := ofRealHom)

/-- A pair sequence propagated by the transfer matrices yields a solution. -/
theorem recurrence_of_pair_step {α coupling θ E : ℝ} {Φ : ℤ → Fin 2 → ℂ}
    (h : ∀ n, Φ (n + 1) = (almostMathieuTransferMatrix α coupling θ E n).map ofReal *ᵥ Φ n)
    (n : ℤ) : Φ (n + 1) 0 + Φ (n - 1) 0 + (almostMathieuPotential α coupling θ n : ℂ) * Φ n 0 =
      (E : ℂ) * Φ n 0 := by
  have h1 := congrFun (h n) 0
  have h2 := congrFun (h (n - 1)) 1
  rw [transfer_mulVec] at h1 h2
  rw [sub_add_cancel] at h2
  simp only [cons_val_zero, cons_val_one] at h1 h2
  rw [h1, ← h2]
  push_cast
  ring

/-- **Cocycle propagation.** The `k`-step cocycle at phase `θ + n α` maps `(ψ(n), ψ(n - 1))` to
`(ψ(n + k), ψ(n + k - 1))`. -/
theorem cocycle_mulVec_eq_pair {α coupling θ E : ℝ} {ψ : ℤ → ℂ}
    (hψ : ∀ m : ℤ, ψ (m + 1) + ψ (m - 1) + (almostMathieuPotential α coupling θ m : ℂ) * ψ m =
      (E : ℂ) * ψ m) (n : ℤ) (k : ℕ) :
    ![ψ (n + k), ψ (n + k - 1)] =
      (almostMathieuCocycle α coupling (θ + n * α) E k).map ofReal *ᵥ ![ψ n, ψ (n - 1)] := by
  induction k with
  | zero => simp [Matrix.map_one]
  | succ k ih =>
    rw [almostMathieuCocycle_succ, map_ofReal_mul, ← mulVec_mulVec, ← ih, transfer_mulVec]
    have hV : almostMathieuPotential α coupling (θ + n * α) k =
        almostMathieuPotential α coupling θ (n + k) := by
      simp only [almostMathieuPotential]; push_cast; ring_nf
    have hrec := hψ (n + k)
    ext i
    fin_cases i
    · simp only [cons_val_zero, cons_val_one, hV]
      push_cast at hrec ⊢
      rw [show n + (k + 1) = n + k + 1 by ring]
      linear_combination hrec
    · simp only [cons_val_one, cons_val_zero]
      push_cast
      ring_nf

/-- **Wronskian conservation.** For two solutions of the same recurrence the Wronskian
`φ(n) ψ(n - 1) - φ(n - 1) ψ(n)` does not depend on `n`. -/
theorem wronskian_const_of_cocycle {α coupling θ E : ℝ} {φ ψ : ℤ → ℂ}
    (hφ : ∀ m : ℤ, φ (m + 1) + φ (m - 1) + (almostMathieuPotential α coupling θ m : ℂ) * φ m =
      (E : ℂ) * φ m)
    (hψ : ∀ m : ℤ, ψ (m + 1) + ψ (m - 1) + (almostMathieuPotential α coupling θ m : ℂ) * ψ m =
      (E : ℂ) * ψ m) (n : ℤ) (k : ℕ) :
    φ (n + k) * ψ (n + k - 1) - φ (n + k - 1) * ψ (n + k) =
      φ n * ψ (n - 1) - φ (n - 1) * ψ n := by
  have hp := cocycle_mulVec_eq_pair hφ n k
  have hq := cocycle_mulVec_eq_pair hψ n k
  have hdet := det_almostMathieuCocycle α coupling (θ + n * α) E k
  set A := almostMathieuCocycle α coupling (θ + n * α) E k
  rw [det_fin_two] at hdet
  have hdetC : (A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hdet
  have h1 := congrFun hp 0
  have h2 := congrFun hp 1
  have h3 := congrFun hq 0
  have h4 := congrFun hq 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, map_apply, cons_val_zero, cons_val_one]
    at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  linear_combination (φ n * ψ (n - 1) - φ (n - 1) * ψ n) * hdetC

end Propagation

section Elliptic

/-- **Unit-circle eigenvector on the elliptic locus.** A real `2 × 2` matrix with `det M = 1` and
`|tr M| ≤ 2` has a nonzero complex eigenvector with eigenvalue of modulus one. -/
theorem exists_unitCircle_eigenvector_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (htr : |M.trace| ≤ 2) :
    ∃ (ζ : ℂ) (v : Fin 2 → ℂ), ‖ζ‖ = 1 ∧ v ≠ 0 ∧ M.map ofReal *ᵥ v = ζ • v := by
  rw [det_fin_two] at hdet
  rw [trace_fin_two] at htr
  set t : ℝ := (M 0 0 + M 1 1) / 2
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have ht : t ^ 2 ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp htr
    rw [show t = (M 0 0 + M 1 1) / 2 from rfl]
    nlinarith
  have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hsC : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hs
  have hdetC : (M 0 0 : ℂ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast hdet
  have htC : (t : ℂ) = ((M 0 0 : ℂ) + M 1 1) / 2 := by simp [t]
  refine ⟨t + s * I, ?_⟩
  have hnorm : ‖(t : ℂ) + s * I‖ = 1 := by
    rw [norm_add_mul_I, hs, show t ^ 2 + (1 - t ^ 2) = 1 by ring, Real.sqrt_one]
  have hquad : ((t : ℂ) + s * I) ^ 2 - ((M 0 0 : ℂ) + M 1 1) * (t + s * I) + 1 = 0 := by
    rw [show ((M 0 0 : ℂ) + M 1 1) = 2 * t by rw [htC]; ring]
    linear_combination (s : ℂ) ^ 2 * I_sq - hsC
  by_cases hb : M 0 1 = 0
  · rw [hb] at hdet hdetC
    have hsq : (M 0 0 - M 1 1) ^ 2 = 0 := by
      obtain ⟨h1, h2⟩ := abs_le.mp htr
      nlinarith [sq_nonneg (M 0 0 - M 1 1)]
    have had : M 0 0 = M 1 1 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
    have ht' : t = M 1 1 := by simp only [t, had]; ring
    have hs0 : s = 0 := by
      simp only [s, ht', Real.sqrt_eq_zero', sub_nonpos]
      nlinarith
    refine ⟨![0, 1], hnorm, fun h => by simpa using congrFun h 1, ?_⟩
    rw [ht', hs0]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb]
  · refine ⟨![M 0 1, t + s * I - M 0 0], hnorm, fun h => hb (by simpa using congrFun h 0), ?_⟩
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hquad - hdetC

end Elliptic

section Bloch

/-- For rational frequency `p / q` the potential is `q`-periodic in the site. -/
theorem almostMathieuPotential_add_mul (p : ℤ) {q : ℕ} (hq : q ≠ 0) (coupling θ : ℝ) (n k : ℤ) :
    almostMathieuPotential ((p : ℝ) / q) coupling θ (n + q * k) =
      almostMathieuPotential ((p : ℝ) / q) coupling θ n := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have h : 2 * Real.pi * (θ + ((n + q * k : ℤ) : ℝ) * (p / q)) =
      2 * Real.pi * (θ + (n : ℝ) * (p / q)) + ((k * p : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  simp only [almostMathieuPotential, h, Real.cos_add_int_mul_two_pi]

/-- **Bloch solution.** For `α = p / q` and `|tr A^{(q)}_E(θ)| ≤ 2` the recurrence has a bounded
solution, nonzero on `[0, q)`, with `ψ(n + q) = ζ ψ(n)` for some unimodular `ζ`. -/
theorem exists_bloch_solution_of_abs_trace_le_two {p : ℤ} {q : ℕ} {coupling E θ : ℝ}
    (hq : 1 ≤ q) (htr : |(almostMathieuCocycle ((p : ℝ) / q) coupling θ E q).trace| ≤ 2) :
    ∃ (ζ : ℂ) (B : ℝ) (ψ : ℤ → ℂ), ‖ζ‖ = 1 ∧
      (∀ n : ℤ, ψ (n + 1) + ψ (n - 1) +
        (almostMathieuPotential ((p : ℝ) / q) coupling θ n : ℂ) * ψ n = (E : ℂ) * ψ n) ∧
      (∀ n : ℤ, ψ (n + q) = ζ * ψ n) ∧ (∃ r : Fin q, ψ r ≠ 0) ∧ ∀ n : ℤ, ‖ψ n‖ ≤ B := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  set A := almostMathieuCocycle ((p : ℝ) / q) coupling θ E
  have hsucc : ∀ j : ℕ,
      A (j + 1) = almostMathieuTransferMatrix ((p : ℝ) / q) coupling θ E j * A j :=
    fun j => almostMathieuCocycle_succ _ _ _ _ j
  obtain ⟨ζ, v, hζ, hv, hAv⟩ :=
    exists_unitCircle_eigenvector_of_det_eq_one (det_almostMathieuCocycle _ coupling θ E q) htr
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  let Φ : ℤ → Fin 2 → ℂ := fun n => ζ ^ (n / (q : ℤ)) • ((A (n % (q : ℤ)).toNat).map ofReal *ᵥ v)
  have hΦ : ∀ (k : ℤ) (r : ℕ), r ≤ q → Φ (q * k + r) = ζ ^ k • ((A r).map ofReal *ᵥ v) := by
    intro k r hr
    rcases hr.lt_or_eq with hr | hr
    · obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := q * k + r) (r := r) (q := k) hq0).mpr
        ⟨by ring, by positivity, by exact_mod_cast hr⟩
      simp only [Φ, h1, h2, Int.toNat_natCast]
    · rw [hr]
      obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := q * k + q) (r := 0) (q := k + 1) hq0).mpr
        ⟨by ring, le_rfl, hq0⟩
      simp only [Φ, h1, h2, Int.toNat_zero, almostMathieuCocycle_zero, A, hAv, smul_smul,
        zpow_add_one₀ hζ0, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec]
  have hdec : ∀ n : ℤ, ∃ k : ℤ, ∃ r : ℕ, r < q ∧ n = q * k + r := fun n =>
    ⟨n / q, (n % q).toNat, by have := Int.emod_lt_of_pos n hq0; omega, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg n hq0.ne')]; exact (Int.mul_ediv_add_emod n q).symm⟩
  have hstep : ∀ n, Φ (n + 1) =
      (almostMathieuTransferMatrix ((p : ℝ) / q) coupling θ E n).map ofReal *ᵥ Φ n := by
    intro n
    obtain ⟨k, r, hr, rfl⟩ := hdec n
    rw [show q * k + r + 1 = q * k + ((r + 1 : ℕ) : ℤ) by push_cast; ring, hΦ k (r + 1) hr,
      hΦ k r hr.le, hsucc, map_ofReal_mul, ← mulVec_mulVec, mulVec_smul,
      transfer_mulVec, transfer_mulVec, add_comm _ (r : ℤ),
      almostMathieuPotential_add_mul p (by omega)]
  refine ⟨ζ, ∑ r ∈ Finset.range q, ‖((A r).map ofReal *ᵥ v) 0‖, fun n => Φ n 0, hζ,
    recurrence_of_pair_step hstep, fun n => ?_, ?_, fun n => ?_⟩
  · obtain ⟨k, r, hr, rfl⟩ := hdec n
    beta_reduce
    rw [show q * k + r + q = q * (k + 1) + r by ring, hΦ _ _ hr.le, hΦ _ _ hr.le,
      zpow_add_one₀ hζ0]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · by_contra hcon
    push Not at hcon
    apply hv
    have h0 := hcon ⟨0, hq⟩
    have h1 := hcon ⟨q - 1, by omega⟩
    have hq1 := congrFun (hstep ((q : ℤ) - 1)) 1
    rw [sub_add_cancel, transfer_mulVec] at hq1
    have hΦ0 := hΦ 0 0 (by omega)
    have hΦq := hΦ 0 q le_rfl
    simp only [mul_zero, zero_add, zpow_zero, one_smul, Nat.cast_zero, almostMathieuCocycle_zero,
      A, Matrix.map_one _ ofReal_zero ofReal_one, one_mulVec, hAv] at hΦ0 hΦq
    simp only [Nat.cast_zero, Nat.cast_sub hq, Nat.cast_one, hΦ0] at h0 h1
    rw [hΦq] at hq1
    simp only [cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul, h1] at hq1
    ext i
    fin_cases i
    · exact h0
    · exact (mul_eq_zero.mp hq1).resolve_left hζ0
  · obtain ⟨k, r, hr, rfl⟩ := hdec n
    simp only [hΦ k r hr.le, Pi.smul_apply, smul_eq_mul, norm_mul, norm_zpow, hζ,
      _root_.one_zpow, one_mul]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (((A j).map ofReal *ᵥ v) 0))
      (Finset.mem_range.mpr hr)

/-- **Rational trace–band spectral inclusion.** For `α = p / q`, if `|tr A^{(q)}_E(θ)| ≤ 2` then
`E ∈ σ(H_{α, λ, θ})`. -/
theorem mem_spectrum_almostMathieuCLM_of_abs_trace_le_two {p : ℤ} {q : ℕ} {coupling E θ : ℝ}
    (hq : 1 ≤ q) (htr : |(almostMathieuCocycle ((p : ℝ) / q) coupling θ E q).trace| ≤ 2) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM ((p : ℝ) / q) coupling θ) := by
  obtain ⟨ζ, B, ψ, hζ, hψ, hper, ⟨r, hr⟩, hB⟩ := exists_bloch_solution_of_abs_trace_le_two hq htr
  have hnorm : ∀ (j : ℕ) (n : ℤ), ‖ψ (n + q * j)‖ = ‖ψ n‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro n
      rw [show n + q * ((j + 1 : ℕ) : ℤ) = n + q * j + q by push_cast; ring, hper, norm_mul, hζ,
        one_mul, ih]
  set S := ∑ k ∈ Finset.range q, ‖ψ k‖ ^ 2
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m * q), ‖ψ k‖ ^ 2 = m * S := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl fun x _ => by
        rw [show ((m * q + x : ℕ) : ℤ) = x + q * m by push_cast; ring, hnorm]]
      push_cast
      ring
  have hS : 0 < S := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hr) 2)
    (Finset.single_le_sum (f := fun k : ℕ => ‖ψ k‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_range.mpr r.isLt))
  apply mem_spectrum_of_forall_exists_norm_lt
  intro δ hδ
  have hδS : 0 < δ ^ 2 * S := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * B) ^ 2 / (δ ^ 2 * S) + 2)
  have h1 : (4 * B) ^ 2 < m * (δ ^ 2 * S) :=
    (div_lt_iff₀ hδS).mp ((le_add_of_nonneg_right zero_le_two).trans_lt hm)
  have hm2 : 2 ≤ m * q := by
    have : (2 : ℝ) < m :=
      (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hδS.le)).trans_lt hm
    have : 2 < m := by exact_mod_cast this
    nlinarith
  have hv : ‖finVec (window (m * q)) ψ‖ ^ 2 = m * S := by rw [norm_finVec_sq, sum_window, hsum]
  refine ⟨finVec (window (m * q)) ψ, ?_⟩
  rw [almostMathieuCLM_finVec_window _ _ _ _ ψ 0 (fun n => sub_eq_zero.mpr (hψ n)) _ hm2]
  have hsingle : ∀ i j : ℤ, ‖(lp.single 2 i (ψ j) : EllTwo)‖ ≤ B := fun i j => by
    rw [lp.norm_single (by norm_num)]; exact hB j
  calc _ ≤ ‖finVec (window (m * q)) 0‖ + 4 * B :=
        norm_window_tail_le _ _ _ _ _ B (hsingle _ _) (hsingle _ _) (hsingle _ _) (hsingle _ _)
    _ = 4 * B := by simp [finVec]
    _ < δ * ‖finVec (window (m * q)) ψ‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow δ, hv]
      exact h1.trans_eq (by ring)

end Bloch

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
