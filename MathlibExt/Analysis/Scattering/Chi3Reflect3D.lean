/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Tactic

/-!
# Kernel-checked polynomial identities and Bernstein certificates (χ⁽³⁾ Lemma T₂, rung R4)

Two small toolkits for certificates that are too large for `ring` or `linear_combination`.
* `GP = List (ℤ × ℤ)`: polynomials over `ℤ[i]` in one variable, coefficients low to high,
  with `padd`, `pmul`, `pneg`, `psum`, evaluation `peval u : GP → ℂ` and the evaluation
  lemmas `peval_padd`, `peval_pmul`, …. A residual is checked zero by `decide +kernel` on
  `isZero`, then `peval_of_isZero` turns it into an identity in `ℂ`.
* `List ℤ` with `zeval u : List ℤ → ℝ`, and `nonneg_of_cert`: if
  `M · p = Σ_k w_k u^k (1 − 2u)^{n−k}` with `M > 0` and every `w_k ≥ 0`, then `p(u) ≥ 0` on
  `[0, 1/2]` (a Bernstein certificate on that interval).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.Chi3Reflect3D

abbrev GP := List (ℤ × ℤ)

def gadd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
def gmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def padd : GP → GP → GP
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => gadd a b :: padd p q

def pscale (a : ℤ × ℤ) (q : GP) : GP := q.map (gmul a)

def pmul : GP → GP → GP
  | [], _ => []
  | a :: p, q => padd (pscale a q) ((0, 0) :: pmul p q)

def pneg (p : GP) : GP := p.map fun c => (-c.1, -c.2)

def psum (L : List GP) : GP := L.foldr padd []

def isZero (p : GP) : Bool := p.all fun c => c.1 == 0 && c.2 == 0

def toC (c : ℤ × ℤ) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I

def peval (u : ℂ) : GP → ℂ
  | [] => 0
  | a :: p => toC a + u * peval u p

theorem toC_gadd (a b : ℤ × ℤ) : toC (gadd a b) = toC a + toC b := by
  simp [toC, gadd]; ring

theorem toC_gmul (a b : ℤ × ℤ) : toC (gmul a b) = toC a * toC b := by
  simp only [toC, gmul]; push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem peval_padd (u : ℂ) : ∀ p q : GP, peval u (padd p q) = peval u p + peval u q
  | [], q => by simp [padd, peval]
  | a :: p, [] => by simp [padd, peval]
  | a :: p, b :: q => by simp only [padd, peval, toC_gadd, peval_padd u p q]; ring

theorem peval_pscale (u : ℂ) (a : ℤ × ℤ) : ∀ q : GP, peval u (pscale a q) = toC a * peval u q
  | [] => by simp [pscale, peval]
  | b :: q => by
      have := peval_pscale u a q
      simp only [pscale, List.map_cons, peval, toC_gmul] at this ⊢; rw [this]; ring

theorem peval_pmul (u : ℂ) : ∀ p q : GP, peval u (pmul p q) = peval u p * peval u q
  | [], q => by simp [pmul, peval]
  | a :: p, q => by
      simp only [pmul, peval_padd, peval_pscale, peval, peval_pmul u p q]
      simp [toC]; ring

theorem peval_pneg (u : ℂ) : ∀ p : GP, peval u (pneg p) = - peval u p
  | [] => by simp [pneg, peval]
  | a :: p => by
      have := peval_pneg u p
      simp only [pneg, List.map_cons, peval] at this ⊢; rw [this]; simp [toC]; ring

theorem peval_psum (u : ℂ) : ∀ L : List GP, peval u (psum L) = (L.map (peval u)).sum
  | [] => by simp [psum, peval]
  | p :: L => by
      have := peval_psum u L
      simp only [psum, List.foldr_cons, List.map_cons, List.sum_cons] at this ⊢
      rw [peval_padd, this]

theorem peval_of_isZero (u : ℂ) : ∀ p : GP, isZero p = true → peval u p = 0
  | [] => fun _ => by simp [peval]
  | a :: p => fun h => by
      simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have := peval_of_isZero u p h3
      simp [peval, toC, h1, h2, this]

def zadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zadd p q

def zscale (c : ℤ) (q : List ℤ) : List ℤ := q.map (c * ·)

def zmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zadd (zscale a q) (0 :: zmul p q)

def zneg (p : List ℤ) : List ℤ := p.map (- ·)

def mono (k : ℕ) (c : ℤ) : List ℤ := List.replicate k 0 ++ [c]

def sPoly : List ℤ := [1, -2]

def bernAux : ℕ → List ℤ → List ℤ → List ℤ
  | _, R, [] => R
  | k, R, w :: ws => bernAux (k + 1) (zadd (zmul R sPoly) (mono k w)) ws

def bern (w : List ℤ) : List ℤ := bernAux 0 [] w

def allZero (p : List ℤ) : Bool := p.all (· == 0)
def allNonneg (p : List ℤ) : Bool := p.all fun c => decide (0 ≤ c)

def zeval (u : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: p => (a : ℝ) + u * zeval u p

theorem zeval_zadd (u : ℝ) : ∀ p q, zeval u (zadd p q) = zeval u p + zeval u q
  | [], q => by simp [zadd, zeval]
  | a :: p, [] => by simp [zadd, zeval]
  | a :: p, b :: q => by simp only [zadd, zeval, zeval_zadd u p q]; push_cast; ring

theorem zeval_zscale (u : ℝ) (c : ℤ) : ∀ q, zeval u (zscale c q) = c * zeval u q
  | [] => by simp [zscale, zeval]
  | b :: q => by
      have := zeval_zscale u c q
      simp only [zscale, List.map_cons, zeval] at this ⊢; rw [this]; push_cast; ring

theorem zeval_zmul (u : ℝ) : ∀ p q, zeval u (zmul p q) = zeval u p * zeval u q
  | [], q => by simp [zmul, zeval]
  | a :: p, q => by
      simp only [zmul, zeval_zadd, zeval_zscale, zeval, zeval_zmul u p q]; push_cast; ring

theorem zeval_zneg (u : ℝ) : ∀ p, zeval u (zneg p) = - zeval u p
  | [] => by simp [zneg, zeval]
  | a :: p => by
      have := zeval_zneg u p
      simp only [zneg, List.map_cons, zeval] at this ⊢; rw [this]; push_cast; ring

theorem zeval_mono (u : ℝ) (c : ℤ) : ∀ k, zeval u (mono k c) = c * u ^ k
  | 0 => by simp [mono, zeval]
  | k + 1 => by
      have := zeval_mono u c k
      simp only [mono, List.replicate_succ, List.cons_append, zeval] at this ⊢
      rw [this]; push_cast; ring

theorem zeval_of_allZero (u : ℝ) : ∀ p, allZero p = true → zeval u p = 0
  | [] => fun _ => by simp [zeval]
  | a :: p => fun h => by
      simp only [allZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      have := zeval_of_allZero u p h.2
      simp [zeval, h.1, this]

theorem bernAux_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    ∀ (ws : List ℤ) (k : ℕ) (R : List ℤ), 0 ≤ zeval u R → allNonneg ws = true →
      0 ≤ zeval u (bernAux k R ws)
  | [], _, R, hR, _ => by simpa [bernAux] using hR
  | w :: ws, k, R, hR, hw => by
      simp only [allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
      apply bernAux_nonneg hu0 hu1 ws (k + 1)
      · rw [zeval_zadd, zeval_zmul, zeval_mono]
        have hs : 0 ≤ zeval u sPoly := by simp [sPoly, zeval]; linarith
        have hw0 : (0 : ℝ) ≤ w := by exact_mod_cast hw.1
        positivity
      · simpa [allNonneg] using hw.2

/-- The certificate lemma. -/
theorem nonneg_of_cert {p w : List ℤ} {M : ℤ} (hM : 0 < M) (hw : allNonneg w = true)
    (hid : allZero (zadd (zscale M p) (zneg (bern w))) = true) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1 / 2) :
    0 ≤ zeval u p := by
  have h0 := zeval_of_allZero u _ hid
  rw [zeval_zadd, zeval_zscale, zeval_zneg] at h0
  have hb := bernAux_nonneg hu0 hu1 w 0 [] (by simp [zeval]) hw
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : (M : ℝ) * zeval u p = zeval u (bern w) := by linarith
  have hMp : 0 ≤ (M : ℝ) * zeval u p := by rw [this]; exact hb
  exact nonneg_of_mul_nonneg_right hMp hM'

end MathlibExt.Analysis.Scattering.Chi3Reflect3D
