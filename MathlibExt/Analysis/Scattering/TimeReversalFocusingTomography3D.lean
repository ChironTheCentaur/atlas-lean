/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Time-Reversal Focusing Tomography in 3D (DORT)

Board side-work rung J2. The time-reversal operator `T = K† K` of a multistatic response matrix,
DORT (décomposition de l'opérateur de retournement temporel) eigenvector localization of point
scatterers, the Helmholtz–Kirchhoff `Im G` focal spot, SNR stability, and a two-scatterer
witness on the literal 3D outgoing Helmholtz Green's function.

## Model (stated, not derived)

Point scatterers at `y p` with Born strengths `τ p`, probed by an array of transducers at `x i`.
In the **Born (single-scattering) regime** the multistatic response matrix is
`K i j = ∑ p, τ p * G(x i - y p) * G(x j - y p)` with `G z = exp (i k ‖z‖) / (4 π ‖z‖)`.
Multiple scattering between scatterers (Foldy–Lax) is **not** modelled.

## Main results

1. **Abstract response and time-reversal operators** on any complex Hilbert space `E`
   (`responseOp`, `timeReversalOp`): `K = ∑ τ_p |g_p⟩⟨c_p|`, explicit adjoint
   (`adjoint_responseOp`), `T` self-adjoint and positive (`timeReversalOp_isSelfAdjoint`,
   `inner_timeReversalOp_self`), `‖T‖ = ‖K‖²`.
2. **DORT eigen-decomposition** (`timeReversalOp_apply_eigen`): if the receive vectors `g p` are
   pairwise orthogonal and the emit vectors `c p` are pairwise orthogonal (the idealization of
   well-separated scatterers), each `c q` is an eigenvector of `T` with eigenvalue
   `|τ_q|² ‖c_q‖² ‖g_q‖²`, `T` kills the orthogonal complement of the `c`'s, and iterated time
   reversal satisfies `T ^ n (c q) = λ_q ^ n • c q`. For *approximately* separated scatterers
   (all off-diagonal coherences `|⟪c_p, c_q⟫|, |⟪g_p, g_q⟫| ≤ ε`) `c q` is an approximate
   eigenvector with residual `O(ε)`, explicit constant (`timeReversalOp_apply_approx`).
3. **Focusing** (`focus_*`): back-propagating eigenvector `q` gives the field `⟪g q, w⟫` at a probe
   with Green vector `w`; it is bounded by `‖g q‖ ‖w‖`, attains it at `w = g q` (the scatterer),
   attains it **only** for `w ∥ g q`, and vanishes at every other scatterer.
4. **Helmholtz–Kirchhoff focal spot** (`im_greenFn`, `focalSpot_*`,
   `helmholtzKirchhoff_axial`): `Im G z = k/(4π) · sinc (k ‖z‖)`; the spot has its strict
   maximum `k/(4π)` at the focus, vanishes first at `‖z‖ = π/k = λ/2`, is positive inside, and
   decays like `1 / (4π ‖z‖)`; and `Im G z = k/(8π) ∫_{-1}^{1} exp (i k ‖z‖ s) ds`, the axial
   (Archimedes-reduced) form of the plane-wave average over `S²`.
5. **SNR stability** (`norm_noisyTimeReversal_sub_le`, `noisy_*`): for noisy data `K + N` with
   `‖N‖ ≤ δ`, `‖T̃ - T‖ ≤ 2‖K‖δ + δ²`; the DORT eigenvector stays an approximate eigenvector with
   residual `≤ (2‖K‖δ + δ²)‖c_q‖`, and its Rayleigh quotient is within `2‖K‖δ + δ²` of `λ_q`.
6. **Concrete 3D instance and witness** (`dortResponse`, `dortResponse_entry`,
   `dort_concrete`, `twoScatterer_witness`): the Born response matrix on `ℝ³` with the literal
   Green's function, its eigen/focusing theorem, and an explicit two-transducer two-scatterer
   geometry (`k = π/4`, distances 3 and 5) whose Green vectors are exactly orthogonal, with
   distinct positive eigenvalues, focusing on its own scatterer and a null on the other.

## Not claimed

* Eigenvector perturbation (Davis–Kahan): for approximately separated scatterers or noisy data
  only the *residual* of the ideal eigenvector is bounded, not the distance from it to the
  computed eigenvector.
* The Helmholtz–Kirchhoff identity as a surface integral over a sphere `S_R` (or `S²`), and the
  Archimedes reduction from `S²` to `[-1, 1]` (only the reduced axial integral is proved).
* That `w ∥ g q` forces the probe to sit at `y q` (array injectivity).
-/

@[expose] public section

open scoped InnerProduct ComplexConjugate

open Complex

namespace MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D

open ContinuousLinearMap InnerProductSpace

/-! ### Abstract response and time-reversal operators -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}

/-- The response operator `K = ∑_p τ_p |g_p⟩⟨c_p|`: emit `v`, receive `∑ τ_p ⟪c_p, v⟫ g_p`. -/
noncomputable def responseOp (τ : Fin m → ℂ) (g c : Fin m → E) : E →L[ℂ] E :=
  ∑ p, τ p • rankOne ℂ (g p) (c p)

theorem responseOp_apply (τ : Fin m → ℂ) (g c : Fin m → E) (v : E) :
    responseOp τ g c v = ∑ p, (τ p * ⟪c p, v⟫_ℂ) • g p := by
  simp [responseOp, sum_apply, mul_smul]

/-- The adjoint of a response operator is the response operator with conjugated strengths and the
roles of emit and receive vectors exchanged. -/
theorem adjoint_responseOp [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E) :
    (responseOp τ g c)† = responseOp (fun p => conj (τ p)) c g := by
  simp [responseOp, map_sum, map_smulₛₗ]

/-- The time-reversal operator `T = K† K`. -/
noncomputable def timeReversalOp [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E) : E →L[ℂ] E :=
  (responseOp τ g c)† ∘L responseOp τ g c

theorem timeReversalOp_isSelfAdjoint [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E) :
    IsSelfAdjoint (timeReversalOp τ g c) := by
  rw [isSelfAdjoint_iff', timeReversalOp, adjoint_comp, adjoint_adjoint]

/-- `T` is positive: `⟪v, T v⟫ = ‖K v‖²`. -/
theorem inner_timeReversalOp_self [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E) (v : E) :
    ⟪v, timeReversalOp τ g c v⟫_ℂ = ((‖responseOp τ g c v‖ ^ 2 : ℝ) : ℂ) := by
  rw [timeReversalOp, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

theorem re_inner_timeReversalOp_self_nonneg [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E)
    (v : E) :
    0 ≤ (⟪v, timeReversalOp τ g c v⟫_ℂ).re := by
  rw [inner_timeReversalOp_self, ofReal_re]; positivity

theorem norm_timeReversalOp [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E) :
    ‖timeReversalOp τ g c‖ = ‖responseOp τ g c‖ ^ 2 := by
  rw [timeReversalOp, norm_adjoint_comp_self, sq]

theorem norm_responseOp_le (τ : Fin m → ℂ) (g c : Fin m → E) :
    ‖responseOp τ g c‖ ≤ ∑ p, ‖τ p‖ * ‖g p‖ * ‖c p‖ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  rw [responseOp_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, norm_mul]
  have := norm_inner_le_norm (𝕜 := ℂ) (c p) v
  calc ‖τ p‖ * ‖⟪c p, v⟫_ℂ‖ * ‖g p‖ ≤ ‖τ p‖ * (‖c p‖ * ‖v‖) * ‖g p‖ := by gcongr
    _ = ‖τ p‖ * ‖g p‖ * ‖c p‖ * ‖v‖ := by ring

/-! ### DORT: eigenvectors of the time-reversal operator -/

/-- Under orthogonality of the emit vectors, `K c_q = τ_q ‖c_q‖² g_q`. -/
theorem responseOp_apply_emit {τ : Fin m → ℂ} {g c : Fin m → E}
    (hc : Pairwise fun p q => ⟪c p, c q⟫_ℂ = 0) (q : Fin m) :
    responseOp τ g c (c q) = (τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ)) • g q := by
  rw [responseOp_apply, Finset.sum_eq_single q]
  · rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  · intro p _ hpq; rw [hc hpq, mul_zero, zero_smul]
  · simp

/-- Under orthogonality of the receive vectors, `K† g_q = conj τ_q ‖g_q‖² c_q`. -/
theorem adjoint_responseOp_apply_receive [CompleteSpace E] {τ : Fin m → ℂ} {g c : Fin m → E}
    (hg : Pairwise fun p q => ⟪g p, g q⟫_ℂ = 0) (q : Fin m) :
    adjoint (responseOp τ g c) (g q) = (conj (τ q) * ((‖g q‖ ^ 2 : ℝ) : ℂ)) • c q := by
  rw [adjoint_responseOp]; exact responseOp_apply_emit hg q

/-- The DORT eigenvalue `λ_q = |τ_q|² ‖c_q‖² ‖g_q‖²`. -/
noncomputable def dortEigenvalue (τ : Fin m → ℂ) (g c : Fin m → E) (q : Fin m) : ℝ :=
  ‖τ q‖ ^ 2 * ‖c q‖ ^ 2 * ‖g q‖ ^ 2

omit [InnerProductSpace ℂ E] in
theorem dortEigenvalue_nonneg (τ : Fin m → ℂ) (g c : Fin m → E) (q : Fin m) :
    0 ≤ dortEigenvalue τ g c q := by
  unfold dortEigenvalue; positivity

omit [InnerProductSpace ℂ E] in
theorem dortEigenvalue_pos {τ : Fin m → ℂ} {g c : Fin m → E} {q : Fin m}
    (hτ : τ q ≠ 0) (hg : g q ≠ 0) (hc : c q ≠ 0) : 0 < dortEigenvalue τ g c q := by
  unfold dortEigenvalue
  have := norm_pos_iff.2 hτ; have := norm_pos_iff.2 hg; have := norm_pos_iff.2 hc
  positivity

/-- **DORT.** For well-separated scatterers (orthogonal emit and receive vectors) each emit vector
`c q` is an eigenvector of the time-reversal operator with eigenvalue `|τ_q|² ‖c_q‖² ‖g_q‖²`. -/
theorem timeReversalOp_apply_eigen [CompleteSpace E] {τ : Fin m → ℂ} {g c : Fin m → E}
    (hg : Pairwise fun p q => ⟪g p, g q⟫_ℂ = 0) (hc : Pairwise fun p q => ⟪c p, c q⟫_ℂ = 0)
    (q : Fin m) :
    timeReversalOp τ g c (c q) = (dortEigenvalue τ g c q : ℂ) • c q := by
  rw [timeReversalOp, comp_apply, responseOp_apply_emit hc, map_smul,
    adjoint_responseOp_apply_receive hg, smul_smul]
  congr 1
  rw [show τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ) * (conj (τ q) * ((‖g q‖ ^ 2 : ℝ) : ℂ)) =
      τ q * conj (τ q) * ((‖c q‖ ^ 2 : ℝ) : ℂ) * ((‖g q‖ ^ 2 : ℝ) : ℂ) by ring, mul_conj',
    dortEigenvalue]
  push_cast; ring

/-- `T` vanishes on vectors orthogonal to every emit vector. -/
theorem timeReversalOp_apply_of_orthogonal [CompleteSpace E] {τ : Fin m → ℂ} {g c : Fin m → E}
    {v : E}
    (hv : ∀ p, ⟪c p, v⟫_ℂ = 0) : timeReversalOp τ g c v = 0 := by
  rw [timeReversalOp, comp_apply, responseOp_apply]
  simp [hv]

/-- **Iterative time reversal.** `T ^ n (c q) = λ_q ^ n • c q`. -/
theorem timeReversalOp_pow_apply_eigen [CompleteSpace E] {τ : Fin m → ℂ} {g c : Fin m → E}
    (hg : Pairwise fun p q => ⟪g p, g q⟫_ℂ = 0) (hc : Pairwise fun p q => ⟪c p, c q⟫_ℂ = 0)
    (q : Fin m) (n : ℕ) :
    (timeReversalOp τ g c ^ n) (c q) = ((dortEigenvalue τ g c q : ℂ) ^ n) • c q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change timeReversalOp τ g c ((timeReversalOp τ g c ^ n) (c q)) = _
    rw [ih, map_smul, timeReversalOp_apply_eigen hg hc, smul_smul, pow_succ]

/-! ### Approximately separated scatterers -/

/-- Off-diagonal remainder of `K c_q`. -/
theorem responseOp_apply_emit_sub (τ : Fin m → ℂ) (g c : Fin m → E) (q : Fin m) :
    responseOp τ g c (c q) - (τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ)) • g q =
      ∑ p ∈ Finset.univ.erase q, (τ p * ⟪c p, c q⟫_ℂ) • g p := by
  have h : ⟪c q, c q⟫_ℂ = ((‖c q‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [responseOp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ q), h, add_sub_cancel_left]

theorem norm_offDiag_le (τ : Fin m → ℂ) (g c : Fin m → E) (q : Fin m) {ε : ℝ}
    (hε : ∀ p, p ≠ q → ‖⟪c p, c q⟫_ℂ‖ ≤ ε) :
    ‖∑ p ∈ Finset.univ.erase q, (τ p * ⟪c p, c q⟫_ℂ) • g p‖ ≤
      ε * ∑ p ∈ Finset.univ.erase q, ‖τ p‖ * ‖g p‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [norm_smul, norm_mul]
  have := hε p (Finset.ne_of_mem_erase hp)
  have h0 : 0 ≤ ‖τ p‖ := norm_nonneg _
  have h1 : 0 ≤ ‖g p‖ := norm_nonneg _
  calc ‖τ p‖ * ‖⟪c p, c q⟫_ℂ‖ * ‖g p‖ ≤ ‖τ p‖ * ε * ‖g p‖ := by gcongr
    _ = ε * (‖τ p‖ * ‖g p‖) := by ring

/-- **DORT for approximately separated scatterers.** If all off-diagonal emit and receive
coherences are at most `ε`, then `c q` is an approximate eigenvector of `T` with residual at most
`ε (|τ_q| ‖c_q‖² B + ‖K‖ A)`, where `A = ∑_{p ≠ q} |τ_p| ‖g_p‖` and `B = ∑_{p ≠ q} |τ_p| ‖c_p‖`.
(Eigenvector perturbation à la Davis–Kahan is not claimed.) -/
theorem timeReversalOp_apply_approx [CompleteSpace E] (τ : Fin m → ℂ) (g c : Fin m → E)
    (q : Fin m) {ε : ℝ} (hcε : ∀ p, p ≠ q → ‖⟪c p, c q⟫_ℂ‖ ≤ ε)
    (hgε : ∀ p, p ≠ q → ‖⟪g p, g q⟫_ℂ‖ ≤ ε) :
    ‖timeReversalOp τ g c (c q) - (dortEigenvalue τ g c q : ℂ) • c q‖ ≤
      ε * (‖τ q‖ * ‖c q‖ ^ 2 * ∑ p ∈ Finset.univ.erase q, ‖τ p‖ * ‖c p‖ +
        ‖responseOp τ g c‖ * ∑ p ∈ Finset.univ.erase q, ‖τ p‖ * ‖g p‖) := by
  set K := responseOp τ g c
  set r1 := K (c q) - (τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ)) • g q
  set r2 := adjoint K (g q) - (conj (τ q) * ((‖g q‖ ^ 2 : ℝ) : ℂ)) • c q
  have hr1 : ‖r1‖ ≤ ε * ∑ p ∈ Finset.univ.erase q, ‖τ p‖ * ‖g p‖ := by
    simp only [r1, K]; rw [responseOp_apply_emit_sub]; exact norm_offDiag_le τ g c q hcε
  have hr2 : ‖r2‖ ≤ ε * ∑ p ∈ Finset.univ.erase q, ‖conj (τ p)‖ * ‖c p‖ := by
    simp only [r2, K]; rw [adjoint_responseOp, responseOp_apply_emit_sub]
    exact norm_offDiag_le _ c g q hgε
  simp only [RCLike.norm_conj] at hr2
  have hlam : (dortEigenvalue τ g c q : ℂ) =
      τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ) * (conj (τ q) * ((‖g q‖ ^ 2 : ℝ) : ℂ)) := by
    rw [show τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ) * (conj (τ q) * ((‖g q‖ ^ 2 : ℝ) : ℂ)) =
      τ q * conj (τ q) * ((‖c q‖ ^ 2 : ℝ) : ℂ) * ((‖g q‖ ^ 2 : ℝ) : ℂ) by ring, mul_conj',
      dortEigenvalue]
    push_cast; ring
  have key : timeReversalOp τ g c (c q) - (dortEigenvalue τ g c q : ℂ) • c q =
      (τ q * ((‖c q‖ ^ 2 : ℝ) : ℂ)) • r2 + adjoint K r1 := by
    simp only [r1, r2, timeReversalOp, comp_apply, map_sub, map_smul, smul_sub, hlam, mul_smul]
    abel
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hK := le_opNorm (adjoint K) r1
  rw [LinearIsometryEquiv.norm_map] at hK
  have e1 : 0 ≤ ‖τ q‖ * ‖c q‖ ^ 2 := by positivity
  have e2 : 0 ≤ ‖K‖ := norm_nonneg _
  calc ‖τ q‖ * ‖c q‖ ^ 2 * ‖r2‖ + ‖adjoint K r1‖
      ≤ ‖τ q‖ * ‖c q‖ ^ 2 * (ε * ∑ p ∈ Finset.univ.erase q, ‖τ p‖ * ‖c p‖) +
        ‖K‖ * (ε * ∑ p ∈ Finset.univ.erase q, ‖τ p‖ * ‖g p‖) := by
        gcongr; exact hK.trans (mul_le_mul_of_nonneg_left hr1 e2)
    _ = _ := by ring

/-! ### Focusing of the back-propagated eigenvector -/

/-- Cauchy–Schwarz bound on the back-propagated field at any probe. -/
theorem focus_le (gq w : E) : ‖⟪gq, w⟫_ℂ‖ ≤ ‖gq‖ * ‖w‖ := norm_inner_le_norm gq w

/-- At the scatterer itself the field attains the bound. -/
theorem focus_self (gq : E) : ‖⟪gq, gq⟫_ℂ‖ = ‖gq‖ * ‖gq‖ := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

/-- The bound is attained only at probes whose Green vector is parallel to the scatterer's. -/
theorem focus_eq_iff {gq w : E} (hg : gq ≠ 0) (hw : w ≠ 0) :
    ‖⟪gq, w⟫_ℂ‖ = ‖gq‖ * ‖w‖ ↔ ∃ r : ℂ, r ≠ 0 ∧ w = r • gq :=
  norm_inner_eq_norm_iff hg hw

/-- At every other (well-separated) scatterer the back-propagated field vanishes. -/
theorem focus_other {g : Fin m → E} (hg : Pairwise fun p q => ⟪g p, g q⟫_ℂ = 0) {p q : Fin m}
    (hpq : q ≠ p) : ⟪g q, g p⟫_ℂ = 0 := hg hpq

/-! ### SNR stability under noisy response data -/

/-- **Noise on `T`.** If the measured response is `K + N` with `‖N‖ ≤ δ`, the measured
time-reversal operator is within `2‖K‖δ + δ²` of the true one. -/
theorem norm_noisyTimeReversal_sub_le [CompleteSpace E] (K N : E →L[ℂ] E) {δ : ℝ}
    (hN : ‖N‖ ≤ δ) :
    ‖adjoint (K + N) ∘L (K + N) - adjoint K ∘L K‖ ≤ 2 * ‖K‖ * δ + δ ^ 2 := by
  have h : adjoint (K + N) ∘L (K + N) - adjoint K ∘L K =
      adjoint K ∘L N + adjoint N ∘L K + adjoint N ∘L N := by
    rw [map_add, add_comp, comp_add, comp_add]; abel
  have hK : ‖adjoint K‖ = ‖K‖ := LinearIsometryEquiv.norm_map _ _
  have hN' : ‖adjoint N‖ = ‖N‖ := LinearIsometryEquiv.norm_map _ _
  have h1 := opNorm_comp_le (adjoint K) N
  have h2 := opNorm_comp_le (adjoint N) K
  have h3 := opNorm_comp_le (adjoint N) N
  have h0 : 0 ≤ ‖N‖ := norm_nonneg _
  have hK0 : 0 ≤ ‖K‖ := norm_nonneg _
  rw [h]
  refine (norm_add₃_le).trans ?_
  rw [hK, hN'] at *
  nlinarith [mul_le_mul_of_nonneg_left hN hK0, mul_le_mul hN hN h0 (h0.trans hN)]

/-- The noise budget `ε = 2‖K‖δ + δ²` (an inverse SNR, in the units of `T`). -/
noncomputable def noiseBudget (K : E →L[ℂ] E) (δ : ℝ) : ℝ := 2 * ‖K‖ * δ + δ ^ 2

/-- **Residual stability.** A true eigenvector of `T` remains an approximate eigenvector of the
noisy `T̃`, with residual at most `ε ‖v‖`. -/
theorem noisy_residual_le [CompleteSpace E] {K N : E →L[ℂ] E} {δ : ℝ} (hN : ‖N‖ ≤ δ)
    {v : E} {μ : ℝ} (hv : (adjoint K ∘L K) v = (μ : ℂ) • v) :
    ‖(adjoint (K + N) ∘L (K + N)) v - (μ : ℂ) • v‖ ≤ noiseBudget K δ * ‖v‖ := by
  rw [← hv, ← sub_apply]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_noisyTimeReversal_sub_le K N hN) (norm_nonneg _))

/-- **Rayleigh-quotient stability.** The noisy energy back-propagated along a true eigenvector is
within `ε ‖v‖²` of `μ ‖v‖²`. -/
theorem noisy_rayleigh_le [CompleteSpace E] {K N : E →L[ℂ] E} {δ : ℝ} (hN : ‖N‖ ≤ δ)
    {v : E} {μ : ℝ} (hv : (adjoint K ∘L K) v = (μ : ℂ) • v) :
    |(⟪v, (adjoint (K + N) ∘L (K + N)) v⟫_ℂ).re - μ * ‖v‖ ^ 2| ≤ noiseBudget K δ * ‖v‖ ^ 2 := by
  have hμ : (⟪v, (μ : ℂ) • v⟫_ℂ).re = μ * ‖v‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [← hμ, ← sub_re, ← inner_sub_right]
  calc |(⟪v, _⟫_ℂ).re| ≤ ‖⟪v, (adjoint (K + N) ∘L (K + N)) v - (μ : ℂ) • v⟫_ℂ‖ := abs_re_le_norm _
    _ ≤ ‖v‖ * (noiseBudget K δ * ‖v‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (noisy_residual_le hN hv)
        (norm_nonneg _))
    _ = noiseBudget K δ * ‖v‖ ^ 2 := by ring

/-- **Detection at SNR > 1.** If the noise budget is below the eigenvalue, the noisy
time-reversal operator still sends strictly positive energy back along the eigenvector. -/
theorem noisy_rayleigh_pos [CompleteSpace E] {K N : E →L[ℂ] E} {δ : ℝ} (hN : ‖N‖ ≤ δ)
    {v : E} (hv0 : v ≠ 0) {μ : ℝ} (hv : (adjoint K ∘L K) v = (μ : ℂ) • v)
    (hsnr : noiseBudget K δ < μ) :
    0 < (⟪v, (adjoint (K + N) ∘L (K + N)) v⟫_ℂ).re := by
  have h := noisy_rayleigh_le hN hv
  have hv2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv0; positivity
  have := (abs_le.1 h).1
  nlinarith

/-- **Imaging-functional stability.** `|‖(K + N) w‖ - ‖K w‖| ≤ δ ‖w‖`. -/
theorem noisy_image_stable {K N : E →L[ℂ] E} {δ : ℝ} (hN : ‖N‖ ≤ δ) (w : E) :
    |‖(K + N) w‖ - ‖K w‖| ≤ δ * ‖w‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_apply, add_sub_cancel_left]
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))

/-- **Noisy DORT.** With well-separated scatterers and noisy data `K + N`, `‖N‖ ≤ δ`, every DORT
eigenvector `c q` is an approximate eigenvector of the measured time-reversal operator. -/
theorem noisy_dort_residual_le [CompleteSpace E] {τ : Fin m → ℂ} {g c : Fin m → E}
    (hg : Pairwise fun p q => ⟪g p, g q⟫_ℂ = 0) (hc : Pairwise fun p q => ⟪c p, c q⟫_ℂ = 0)
    {N : E →L[ℂ] E} {δ : ℝ} (hN : ‖N‖ ≤ δ) (q : Fin m) :
    ‖(adjoint (responseOp τ g c + N) ∘L (responseOp τ g c + N)) (c q) -
        (dortEigenvalue τ g c q : ℂ) • c q‖ ≤ noiseBudget (responseOp τ g c) δ * ‖c q‖ :=
  noisy_residual_le hN (timeReversalOp_apply_eigen hg hc q)

end Abstract

/-! ### The 3D Green's function and the Helmholtz–Kirchhoff focal spot -/

section Green

/-- Physical space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The outgoing 3D Helmholtz Green's function `G_k z = exp (i k ‖z‖) / (4 π ‖z‖)` (same formula
as `HelmholtzVolumeScattering.helmholtzGreen3D`; restated here to keep this module light). -/
noncomputable def greenFn (k : ℝ) (z : R3) : ℂ :=
  exp (I * k * ‖z‖) / (4 * Real.pi * ‖z‖)

theorem greenFn_sub_comm (k : ℝ) (x z : R3) : greenFn k (x - z) = greenFn k (z - x) := by
  rw [greenFn, greenFn, norm_sub_rev]

theorem greenFn_of_norm {k r : ℝ} {z : R3} (hz : ‖z‖ = r) :
    greenFn k z = exp (I * k * r) / (4 * Real.pi * r) := by
  rw [greenFn, hz]

/-- The radial Helmholtz–Kirchhoff focal-spot profile `k/(4π) · sinc (k r)`. -/
noncomputable def focalSpot (k r : ℝ) : ℝ := k / (4 * Real.pi) * Real.sinc (k * r)

/-- **`Im G` is the focal spot.** `Im G_k z = k/(4π) · sinc (k ‖z‖)` for `z ≠ 0`. -/
theorem im_greenFn (k : ℝ) {z : R3} (hz : z ≠ 0) :
    (greenFn k z).im = focalSpot k ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h4 : (4 * Real.pi * ‖z‖ : ℝ) ≠ 0 := by positivity
  rw [greenFn, show I * (k : ℂ) * ‖z‖ = ((k * ‖z‖ : ℝ) : ℂ) * I by push_cast; ring,
    show (4 * (Real.pi : ℂ) * ‖z‖) = ((4 * Real.pi * ‖z‖ : ℝ) : ℂ) by push_cast; ring,
    div_ofReal_im, exp_ofReal_mul_I_im, focalSpot]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hk hr.ne')]
    field_simp

theorem focalSpot_zero (k : ℝ) : focalSpot k 0 = k / (4 * Real.pi) := by
  simp [focalSpot]

/-- `sinc t < 1` away from the origin. -/
theorem sinc_lt_one {t : ℝ} (ht : t ≠ 0) : Real.sinc t < 1 := by
  wlog h : 0 < t generalizing t
  · rw [← Real.sinc_neg]; exact this (neg_ne_zero.2 ht) (by
      rcases ht.lt_or_gt with h' | h' <;> [linarith; exact absurd h' h])
  rw [Real.sinc_of_ne_zero ht, div_lt_one h]
  exact Real.sin_lt h

theorem abs_focalSpot_le {k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    |focalSpot k r| ≤ k / (4 * Real.pi) := by
  rw [focalSpot, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

/-- **Strict maximum at the focus.** -/
theorem focalSpot_lt {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : r ≠ 0) :
    focalSpot k r < k / (4 * Real.pi) := by
  rw [focalSpot]
  exact mul_lt_of_lt_one_right (by positivity) (sinc_lt_one (mul_ne_zero hk.ne' hr))

/-- **Half-wavelength spot size.** The focal spot first vanishes at `r = π / k = λ / 2`. -/
theorem focalSpot_pi_div {k : ℝ} (hk : 0 < k) : focalSpot k (Real.pi / k) = 0 := by
  rw [focalSpot, mul_div_cancel₀ _ hk.ne', Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi,
    zero_div, mul_zero]

theorem focalSpot_pos {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : |r| < Real.pi / k) :
    0 < focalSpot k r := by
  refine mul_pos (by positivity) (Real.sinc_pos ?_)
  rw [abs_mul, abs_of_pos hk]
  rwa [lt_div_iff₀' hk] at hr

/-- **Far-field decay** `|Im G| ≤ 1 / (4π r)`. -/
theorem abs_focalSpot_le_inv {k : ℝ} (hk : 0 ≤ k) {r : ℝ} (hr : r ≠ 0) :
    |focalSpot k r| ≤ 1 / (4 * Real.pi * |r|) := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [focalSpot, zero_div, zero_mul, abs_zero]; positivity
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have e : focalSpot k r = Real.sin (k * r) / (4 * Real.pi * r) := by
    rw [focalSpot, Real.sinc_of_ne_zero (mul_ne_zero hk.ne' hr)]; field_simp
  rw [e, abs_div, abs_mul, abs_of_pos h4]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- **Helmholtz–Kirchhoff, axial form.** `∫_{-1}^{1} exp (i a s) ds = 2 sinc a`; this is the
plane-wave average `(1/4π) ∫_{S²} exp (i a θ·e) dθ` after the (not formalized) Archimedes reduction
`θ ↦ θ·e`. -/
theorem integral_axial_exp (a : ℝ) :
    ∫ s in (-1 : ℝ)..1, exp (I * a * s) = 2 * (Real.sinc a : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp; norm_num
  have hc : I * (a : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 ha)
  rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero ha]
  have e1 : I * (a : ℂ) * ((1 : ℝ) : ℂ) = (a : ℂ) * I := by push_cast; ring
  have e2 : I * (a : ℂ) * ((-1 : ℝ) : ℂ) = (-(a : ℂ)) * I := by push_cast; ring
  rw [e1, e2, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  push_cast
  field_simp
  ring

/-- `Im G_k z = k/(8π) ∫_{-1}^{1} exp (i k ‖z‖ s) ds`: the focal spot is the axial plane-wave
average. -/
theorem im_greenFn_eq_axial (k : ℝ) {z : R3} (hz : z ≠ 0) :
    (((greenFn k z).im : ℝ) : ℂ) =
      k / (8 * Real.pi) * ∫ s in (-1 : ℝ)..1, exp (I * (k * ‖z‖ : ℝ) * s) := by
  rw [im_greenFn k hz, integral_axial_exp, focalSpot]
  push_cast
  field_simp
  ring

end Green

/-! ### Concrete 3D Born response matrix and DORT -/

section Concrete

variable {N m : ℕ}

/-- Green vector of a point `z` seen by transducers `x i`: `(G_k (x i - z))_i ∈ ℂᴺ`. -/
noncomputable def greenVec (k : ℝ) (x : Fin N → R3) (z : R3) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => greenFn k (x i - z)

/-- Entrywise complex conjugation on `ℂᴺ` (time reversal of a monochromatic signal). -/
noncomputable def conjVec (v : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => conj (v i)

theorem inner_conjVec (a b : EuclideanSpace ℂ (Fin N)) :
    ⟪conjVec a, conjVec b⟫_ℂ = conj ⟪a, b⟫_ℂ := by
  simp [conjVec, PiLp.inner_apply, map_sum]

theorem norm_conjVec (a : EuclideanSpace ℂ (Fin N)) : ‖conjVec a‖ = ‖a‖ := by
  simp [EuclideanSpace.norm_eq, conjVec]

/-- The Born multistatic response operator of point scatterers `y p` (strengths `τ p`) seen by the
array `x`: `K = ∑_p τ_p |g_p⟩⟨conj g_p|` with `g_p = greenVec k x (y p)`. -/
noncomputable def dortResponse (k : ℝ) (τ : Fin m → ℂ) (x : Fin N → R3) (y : Fin m → R3) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  responseOp τ (fun p => greenVec k x (y p)) (fun p => conjVec (greenVec k x (y p)))

/-- **Fidelity anchor.** The matrix of `dortResponse` is the Born response matrix
`K i j = ∑_p τ_p G(x i - y p) G(x j - y p)`. -/
theorem dortResponse_entry (k : ℝ) (τ : Fin m → ℂ) (x : Fin N → R3) (y : Fin m → R3)
    (i j : Fin N) :
    dortResponse k τ x y (EuclideanSpace.single j 1) i =
      ∑ p, τ p * greenFn k (x i - y p) * greenFn k (x j - y p) := by
  simp only [dortResponse, greenVec, conjVec, responseOp_apply, EuclideanSpace.inner_single_right,
    RingHomCompTriple.comp_apply, RingHom.id_apply, one_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Reciprocity.** The Born response matrix is symmetric. -/
theorem dortResponse_entry_symm (k : ℝ) (τ : Fin m → ℂ) (x : Fin N → R3) (y : Fin m → R3)
    (i j : Fin N) :
    dortResponse k τ x y (EuclideanSpace.single j 1) i =
      dortResponse k τ x y (EuclideanSpace.single i 1) j := by
  rw [dortResponse_entry, dortResponse_entry]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The field radiated at `z` when the array emits the signal `v`: `∑_i G_k (z - x i) v_i`. -/
noncomputable def emittedField (k : ℝ) (x : Fin N → R3) (v : EuclideanSpace ℂ (Fin N))
    (z : R3) : ℂ :=
  ∑ i, greenFn k (z - x i) * v i

/-- Emitting the time-reversed Green vector of `y` produces at `z` the field `⟪g_y, g_z⟫`. -/
theorem emittedField_conjVec (k : ℝ) (x : Fin N → R3) (y z : R3) :
    emittedField k x (conjVec (greenVec k x y)) z = ⟪greenVec k x y, greenVec k x z⟫_ℂ := by
  simp only [emittedField, conjVec, greenVec, PiLp.inner_apply, PiLp.toLp_apply,
    RCLike.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [greenFn_sub_comm k z (x i)]

/-- **Concrete DORT theorem.** If the Green vectors of the scatterers are pairwise orthogonal,
then (1) each time-reversed Green vector is an eigenvector of `T = K† K` with eigenvalue
`|τ_q|² ‖g_q‖⁴`; (2) re-emitting it focuses on `y q` with amplitude `‖g_q‖²`, the largest value
allowed at any probe with the same Green-vector norm; (3) the field vanishes at every other
scatterer. -/
theorem dort_concrete (k : ℝ) (τ : Fin m → ℂ) (x : Fin N → R3) (y : Fin m → R3)
    (horth : Pairwise fun p q => ⟪greenVec k x (y p), greenVec k x (y q)⟫_ℂ = 0) (q : Fin m) :
    (adjoint (dortResponse k τ x y) ∘L dortResponse k τ x y) (conjVec (greenVec k x (y q))) =
        ((‖τ q‖ ^ 2 * ‖greenVec k x (y q)‖ ^ 4 : ℝ) : ℂ) • conjVec (greenVec k x (y q)) ∧
      emittedField k x (conjVec (greenVec k x (y q))) (y q) =
        ((‖greenVec k x (y q)‖ ^ 2 : ℝ) : ℂ) ∧
      (∀ z, ‖emittedField k x (conjVec (greenVec k x (y q))) z‖ ≤
        ‖greenVec k x (y q)‖ * ‖greenVec k x z‖) ∧
      ∀ p, p ≠ q → emittedField k x (conjVec (greenVec k x (y q))) (y p) = 0 := by
  have hc : Pairwise fun p q =>
      ⟪conjVec (greenVec k x (y p)), conjVec (greenVec k x (y q))⟫_ℂ = 0 := by
    intro p q hpq; rw [inner_conjVec, horth hpq, map_zero]
  refine ⟨?_, ?_, fun z => ?_, fun p hpq => ?_⟩
  · have := timeReversalOp_apply_eigen (τ := τ) horth hc q
    rw [timeReversalOp, dortEigenvalue, norm_conjVec] at this
    rw [dortResponse, this]
    congr 2; ring
  · rw [emittedField_conjVec, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  · rw [emittedField_conjVec]; exact norm_inner_le_norm _ _
  · rw [emittedField_conjVec]; exact horth (Ne.symm hpq)

end Concrete

/-! ### Multi-scatterer witness -/

section Witness

/-- The pair coupling `conj G_r G_s = exp (i k (s - r)) / (16 π² r s)`. -/
theorem conj_greenFn_mul {k r s : ℝ} {a b : R3} (ha : ‖a‖ = r) (hb : ‖b‖ = s) :
    conj (greenFn k a) * greenFn k b =
      exp (((k * (s - r) : ℝ) : ℂ) * I) / (16 * (Real.pi : ℂ) ^ 2 * r * s) := by
  rw [greenFn_of_norm ha, greenFn_of_norm hb, map_div₀, ← exp_conj]
  simp only [map_mul, conj_I, conj_ofReal, map_ofNat]
  rw [div_mul_div_comm, ← exp_add]
  congr 1
  · congr 1; push_cast; ring
  · ring

/-- Two Green vectors at distances `(r, s)` and `(s, r)` couple through `cos (k (s - r))`. -/
theorem greenFn_pair_coupling {k r s : ℝ} {a b c d : R3} (ha : ‖a‖ = r) (hb : ‖b‖ = s)
    (hc : ‖c‖ = s) (hd : ‖d‖ = r) :
    conj (greenFn k a) * greenFn k b + conj (greenFn k c) * greenFn k d =
      2 * (Real.cos (k * (s - r)) : ℂ) / (16 * (Real.pi : ℂ) ^ 2 * r * s) := by
  rw [conj_greenFn_mul ha hb, conj_greenFn_mul hc hd,
    show 16 * (Real.pi : ℂ) ^ 2 * s * r = 16 * (Real.pi : ℂ) ^ 2 * r * s by ring, ← add_div,
    show k * (r - s) = -(k * (s - r)) by ring, ofReal_neg, ofReal_cos, two_cos]

/-- Witness array: two transducers at the origin and at `(4, 0, 0)`. -/
noncomputable def witnessArray : Fin 2 → R3 := ![0, !₂[4, 0, 0]]

/-- Witness scatterers at `(0, 3, 0)` and `(4, 3, 0)`: distances `3, 5` and `5, 3`. -/
noncomputable def witnessScatterers : Fin 2 → R3 := ![!₂[0, 3, 0], !₂[4, 3, 0]]

/-- Witness strengths `τ = (1, 2)`. -/
def witnessStrengths : Fin 2 → ℂ := ![1, 2]

/-- Witness wavenumber `k = π / 4`, so that `k (5 - 3) = π / 2`. -/
noncomputable def witnessK : ℝ := Real.pi / 4

theorem witness_dist_00 : ‖witnessArray 0 - witnessScatterers 0‖ = 3 := by
  rw [EuclideanSpace.norm_eq]
  simp [witnessArray, witnessScatterers, Fin.sum_univ_three]

theorem witness_dist_10 : ‖witnessArray 1 - witnessScatterers 0‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [witnessArray, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    witnessScatterers, Matrix.cons_val_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_three, sub_zero, zero_sub, even_two, Even.neg_pow, Matrix.cons_val, sub_self,
    ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem witness_dist_01 : ‖witnessArray 0 - witnessScatterers 1‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [witnessArray, Fin.isValue, Matrix.cons_val_zero, witnessScatterers,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, PiLp.neg_apply, norm_neg,
    Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem witness_dist_11 : ‖witnessArray 1 - witnessScatterers 1‖ = 3 := by
  rw [EuclideanSpace.norm_eq]
  simp [witnessArray, witnessScatterers, Fin.sum_univ_three]

theorem norm_greenFn (k : ℝ) (z : R3) : ‖greenFn k z‖ = 1 / (4 * Real.pi * ‖z‖) := by
  rw [greenFn, norm_div, show I * (k : ℂ) * ‖z‖ = ((k * ‖z‖ : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, show (4 * (Real.pi : ℂ) * ‖z‖) = ((4 * Real.pi * ‖z‖ : ℝ) : ℂ) by
      push_cast; ring, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The two witness Green vectors are exactly orthogonal: `cos (π/4 · (5 - 3)) = 0`. -/
theorem witness_orthogonal :
    Pairwise fun p q => ⟪greenVec witnessK witnessArray (witnessScatterers p),
      greenVec witnessK witnessArray (witnessScatterers q)⟫_ℂ = 0 := by
  have h01 : ⟪greenVec witnessK witnessArray (witnessScatterers 0),
      greenVec witnessK witnessArray (witnessScatterers 1)⟫_ℂ = 0 := by
    simp only [greenVec, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
    rw [mul_comm (greenFn witnessK (witnessArray 0 - witnessScatterers 1)),
      mul_comm (greenFn witnessK (witnessArray 1 - witnessScatterers 1)),
      greenFn_pair_coupling witness_dist_00 witness_dist_01 witness_dist_10 witness_dist_11,
      witnessK, show Real.pi / 4 * (5 - 3) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp
  intro p q hpq
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact h01
  · exact inner_eq_zero_symm.1 h01
  · exact absurd rfl hpq

theorem witness_norm_greenVec (q : Fin 2) :
    ‖greenVec witnessK witnessArray (witnessScatterers q)‖ ^ 2 =
      (1 / (4 * Real.pi * 3)) ^ 2 + (1 / (4 * Real.pi * 5)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [greenVec, PiLp.toLp_apply, Fin.sum_univ_two, norm_greenFn]
  fin_cases q
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [witness_dist_00, witness_dist_10]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [witness_dist_01, witness_dist_11]; ring

/-- **Two-scatterer witness.** For the explicit geometry above (`k = π/4`, `τ = (1, 2)`), the
Green vectors are orthogonal; both time-reversed Green vectors are eigenvectors of `T` with
distinct positive eigenvalues (the stronger scatterer dominates, so iterated time reversal selects
it); and re-emitting the first eigenvector gives a nonzero field on scatterer 0 and an exact null
on scatterer 1. -/
theorem twoScatterer_witness :
    let g := fun q => greenVec witnessK witnessArray (witnessScatterers q)
    let T := adjoint (dortResponse witnessK witnessStrengths witnessArray witnessScatterers) ∘L
      dortResponse witnessK witnessStrengths witnessArray witnessScatterers
    let lam := fun q => ‖witnessStrengths q‖ ^ 2 * ‖g q‖ ^ 4
    (Pairwise fun p q => ⟪g p, g q⟫_ℂ = 0) ∧
      (∀ q, T (conjVec (g q)) = ((lam q : ℝ) : ℂ) • conjVec (g q)) ∧
      0 < lam 0 ∧ lam 0 < lam 1 ∧
      emittedField witnessK witnessArray (conjVec (g 0)) (witnessScatterers 0) ≠ 0 ∧
      emittedField witnessK witnessArray (conjVec (g 0)) (witnessScatterers 1) = 0 := by
  intro g T lam
  have hpos : 0 < ‖g 0‖ ^ 2 := by
    rw [witness_norm_greenVec]; positivity
  have heq : ‖g 1‖ ^ 2 = ‖g 0‖ ^ 2 := by
    simp only [g]; rw [witness_norm_greenVec, witness_norm_greenVec]
  have h0 := dort_concrete witnessK witnessStrengths witnessArray witnessScatterers
    witness_orthogonal 0
  have hl0 : lam 0 = ‖g 0‖ ^ 2 * ‖g 0‖ ^ 2 := by
    simp only [lam, witnessStrengths]; simp; ring
  have hl1 : lam 1 = 4 * (‖g 0‖ ^ 2 * ‖g 0‖ ^ 2) := by
    simp only [lam, witnessStrengths, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_ofNat]
    rw [show ‖g 1‖ ^ 4 = (‖g 1‖ ^ 2) ^ 2 by ring, heq]; norm_num; ring
  refine ⟨witness_orthogonal, fun q => (dort_concrete witnessK witnessStrengths witnessArray
    witnessScatterers witness_orthogonal q).1, ?_, ?_, ?_, ?_⟩
  · rw [hl0]; positivity
  · rw [hl0, hl1]; nlinarith [mul_pos hpos hpos]
  · rw [h0.2.1]; exact ofReal_ne_zero.2 hpos.ne'
  · exact h0.2.2.2 1 (by decide)

end Witness

end MathlibExt.Analysis.Scattering.TimeReversalFocusingTomography3D
