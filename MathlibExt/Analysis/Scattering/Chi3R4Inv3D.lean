/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3Reflect3D
public import MathlibExt.Analysis.Scattering.Chi3R4Coord3D

/-!
# χ⁽³⁾ Lemma T₂ glue: left-inverse bounds from the block certificates

`cbQ` is a kernel-computable coefficient bound (`norm_peval_le`: `‖p(u)‖ ≤ cbQ p` for `‖u‖ ≤ 1/2`),
and `blk_bound` turns `adj(M_s)·M_s = D_s·I` with `Σ_s |D_s|² ≥ c` into `‖Y_i‖ ≤ K β` from row
bounds `β`. `fcoGP` and `wcolGP` are the polynomial versions of `fco` and `wcol`, for kernel checks
of the certificate rows.
-/

@[expose] public section

open Complex

namespace MathlibExt.Analysis.Scattering.Chi3R4Inv

open MathlibExt.Analysis.Scattering.Chi3Reflect3D MathlibExt.Analysis.Scattering.Chi3R4Coord

/-- Conjugate coefficients. -/
def pconj (p : GP) : GP := p.map fun c => (c.1, -c.2)

theorem toC_conj (c : ℤ × ℤ) : toC (c.1, -c.2) = (starRingEnd ℂ) (toC c) := by
  simp [toC, map_add, map_mul]

theorem peval_pconj (x : ℝ) : ∀ p : GP, peval (x : ℂ) (pconj p) = (starRingEnd ℂ) (peval (x : ℂ) p)
  | [] => by simp [pconj, peval]
  | a :: p => by
      have := peval_pconj x p
      simp only [pconj, List.map_cons, peval] at this ⊢
      rw [this, toC_conj]; simp [map_add, map_mul]

/-- Coefficient bound on `|u| ≤ 1/2`, in `ℚ` (kernel-computable). -/
def cbQ : GP → ℚ
  | [] => 0
  | c :: p => ((|c.1| + |c.2| : ℤ) : ℚ) + cbQ p / 2

theorem norm_toC_le (c : ℤ × ℤ) : ‖toC c‖ ≤ ((|c.1| + |c.2| : ℤ) : ℝ) := by
  simp only [toC]; push_cast
  calc ‖(c.1 : ℂ) + (c.2 : ℂ) * I‖ ≤ ‖(c.1 : ℂ)‖ + ‖(c.2 : ℂ) * I‖ := norm_add_le _ _
    _ = |(c.1 : ℝ)| + |(c.2 : ℝ)| := by simp [Complex.norm_intCast]

theorem norm_peval_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ∀ p : GP, ‖peval u p‖ ≤ (cbQ p : ℝ)
  | [] => by simp [peval, cbQ]
  | c :: p => by
      have ih := norm_peval_le hu p
      have h0 : (0 : ℝ) ≤ cbQ p := (norm_nonneg _).trans ih
      simp only [peval, cbQ]; push_cast
      calc ‖toC c + u * peval u p‖ ≤ ‖toC c‖ + ‖u‖ * ‖peval u p‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ((|c.1| + |c.2| : ℤ) : ℝ) + 1 / 2 * (cbQ p : ℝ) := by
            gcongr
            · exact norm_toC_le c
        _ = _ := by push_cast; ring
theorem list_range_sum (n : ℕ) (f : ℕ → ℂ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- **Left-inverse bound for one block**, from `m` square subsets with `adj(M_s)·M_s = D_s·I`. -/
theorem blk_bound (n m : ℕ) (Ms As : Fin m → ℕ → ℕ → GP) (Ds : Fin m → GP) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (Y : ℕ → ℂ) {β K c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (hid : ∀ s, ∀ i < n, ∀ j < n, ∑ k ∈ Finset.range n, peval x (As s i k) * peval x (Ms s k j) =
      if i = j then peval x (Ds s) else 0)
    (hrow : ∀ s, ∀ k < n, ‖∑ j ∈ Finset.range n, peval x (Ms s k j) * Y j‖ ≤ β)
    (hN : c ≤ ∑ s, ‖peval x (Ds s)‖ ^ 2)
    (hcb : ∀ i < n, ∑ s, ∑ k ∈ Finset.range n, (cbQ (pmul (pconj (Ds s)) (As s i k)) : ℝ) ≤ K * c) :
    ∀ i < n, ‖Y i‖ ≤ K * β := by
  intro i hi
  have hux : ‖(x : ℂ)‖ ≤ 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  -- D_s · Y_i = Σ_k A_ik ℓ_k
  have key : ∀ s, peval x (Ds s) * Y i = ∑ k ∈ Finset.range n, peval x (As s i k) *
      ∑ j ∈ Finset.range n, peval x (Ms s k j) * Y j := by
    intro s
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range n, ∑ k ∈ Finset.range n, peval x (As s i k) * (peval x (Ms s k j) * Y j) =
        (if i = j then peval x (Ds s) else 0) * Y j := by
      intro j hj; rw [← hid s i hi j (Finset.mem_range.mp hj), Finset.sum_mul]
      congr 1; ext k; ring
    rw [Finset.sum_congr rfl this]
    simp [Finset.sum_ite_eq, Finset.mem_range.mpr hi]
  have hNY : ((∑ s, ‖peval x (Ds s)‖ ^ 2 : ℝ) : ℂ) * Y i = ∑ s, (starRingEnd ℂ) (peval x (Ds s)) *
      ∑ k ∈ Finset.range n, peval x (As s i k) * ∑ j ∈ Finset.range n, peval x (Ms s k j) * Y j := by
    push_cast; rw [Finset.sum_mul]; congr 1; ext s; rw [← key s, ← mul_assoc]; congr 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hle : ‖((∑ s, ‖peval x (Ds s)‖ ^ 2 : ℝ) : ℂ) * Y i‖ ≤ β * (K * c) := by
    rw [hNY]
    calc _ ≤ ∑ s, ‖(starRingEnd ℂ) (peval x (Ds s)) * ∑ k ∈ Finset.range n, peval x (As s i k) *
            ∑ j ∈ Finset.range n, peval x (Ms s k j) * Y j‖ := norm_sum_le _ _
      _ ≤ ∑ s, ∑ k ∈ Finset.range n, (cbQ (pmul (pconj (Ds s)) (As s i k)) : ℝ) * β := by
          gcongr with s
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [← mul_assoc, norm_mul]
          have h1 : ‖(starRingEnd ℂ) (peval x (Ds s)) * peval x (As s i k)‖ ≤
              (cbQ (pmul (pconj (Ds s)) (As s i k)) : ℝ) := by
            rw [← peval_pconj, ← peval_pmul]; exact norm_peval_le hux _
          exact mul_le_mul h1 (hrow s k (Finset.mem_range.mp hk)) (norm_nonneg _)
            ((norm_nonneg _).trans h1)
      _ = β * ∑ s, ∑ k ∈ Finset.range n, (cbQ (pmul (pconj (Ds s)) (As s i k)) : ℝ) := by
          rw [Finset.mul_sum]; congr 1; ext s; rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ β * (K * c) := by gcongr; exact hcb i hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  have : c * ‖Y i‖ ≤ c * (K * β) := by
    calc c * ‖Y i‖ ≤ (∑ s, ‖peval x (Ds s)‖ ^ 2) * ‖Y i‖ := by gcongr
      _ ≤ β * (K * c) := hle
      _ = c * (K * β) := by ring
  exact le_of_mul_le_mul_left this hc

/-- `fco` on polynomial vectors (`Fb` has entries `1, ±i, 0`). -/
def fcoGP (P : ℕ → GP) : ℕ → GP
  | 0 => padd (P 0) (pmul [(0, 1)] (P 1))
  | 1 => padd (P 0) (pmul [(0, -1)] (P 1))
  | _ => P 2

/-- The vector of values of a polynomial vector. -/
noncomputable def pv (u : ℂ) (P : ℕ → GP) : Fin 3 → ℂ := fun i => peval u (P i)

theorem peval_fcoGP (u : ℂ) (P : ℕ → GP) (a : Fin 3) :
    peval u (fcoGP P a) = fco (pv u P) a := by
  fin_cases a <;> simp [fcoGP, fco, pv, Fb, Fin.sum_univ_three, peval_padd, peval_pmul, peval, toC] <;> ring

/-- `wcol` on polynomial vectors. -/
def wcolGP (PA PB PC PD : ℕ → GP) (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : GP :=
  pmul (pmul (fcoGP PA t.1) (fcoGP PC t.2.2.1))
    (padd (pmul (fcoGP PB t.2.1) (fcoGP PD t.2.2.2))
      (if t.2.1 = t.2.2.2 then [] else pmul (fcoGP PB t.2.2.2) (fcoGP PD t.2.1)))

theorem peval_wcolGP (u : ℂ) (PA PB PC PD : ℕ → GP) (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    peval u (wcolGP PA PB PC PD t) = wcol (fco (pv u PA)) (fco (pv u PB)) (fco (pv u PC)) (fco (pv u PD)) t := by
  simp only [wcolGP, wcol, peval_pmul, peval_padd, ← peval_fcoGP]
  split_ifs <;> simp [peval_pmul, peval]

theorem list_sum_getD {α : Type*} (L : List α) (d : α) (g : α → ℂ) :
    (L.map g).sum = ∑ j ∈ Finset.range L.length, g (L.getD j d) := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']; simp [add_comm]

end MathlibExt.Analysis.Scattering.Chi3R4Inv
