/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1i3D
public import MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# Unbounded magnetic stability, MS2 done: Lemma U1(i) for `A_{≤N}` against `W^{s,3}`

`habU1i_slob`: for `1/4 < a < 1/3`, `1 - 2a < s ≤ 1`, `1/3 < s`, `τ ≥ 8`, any frame and any `K`,
`τ |∫ A_{≤2^K} · Q_l u · conj (Q_l v)|`
`  ≤ dyConst · (‖A‖₃ + D_s(A)^{1/3}) · ‖u‖_{X^{1/2}} ‖v‖_{X^{1/2}}`,
with `A_{≤N} = lpLow N A` and `‖A‖₃ + D_s(A)^{1/3}` = MS0's `slobNorm s A`. `dyConst < ∞`
(`dyConst_lt_top`) and does not depend on `K`, `τ`, the frame, `u`, `v`.

Route: `lpLow (2^K) = lpLow 1 + Σ_{k<K} lpPiece (2^{k+1})` (`bumpF_telescope`), `habU1i_uncond` on
each piece (`λ = 2^{k+1}`), `‖lpPiece N A‖₃ ≤ W^{2/3} N^{-s} D^{1/3}`, and two geometric series.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The U1(i) constant at the shell gain of MS1c and the sector constant. -/
def u1C (a : ℝ) : ℝ := u1Const a (10 ^ 5 / (2 - 6 * a)) sectorConst

/-- The two geometric series. -/
def dyGeom (s a : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (1 - 2 * a - s))⁻¹ + (1 - (2 : ℝ) ^ (1 / 3 - s))⁻¹

/-- The constant of `habU1i_slob`. -/
def dyConst (s a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u1C a) * (ENNReal.ofReal 2 * (∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ) +
    ENNReal.ofReal (dyGeom s a) * kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ))

theorem dyConst_lt_top {s a : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) : dyConst s a < ⊤ := by
  have hW : kerW s (𝓕⁻ (dBump : R3 → ℂ)) < ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0 hs1 _
  unfold dyConst
  have h1 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := 2))
    lintegral_fourierInv_lpBump_lt_top
  have h2 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := dyGeom s a))
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hW.ne)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

theorem geom_sum_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ (1 - r)⁻¹ := by
  calc ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ ∑ k ∈ Finset.range K, r ^ k :=
        Finset.sum_le_sum fun k _ => pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ k)
    _ ≤ ∑' k, r ^ k := Summable.sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)
        (summable_geometric_of_lt_one hr0 hr1)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1

theorem two_pow_rpow (k : ℕ) (e : ℝ) : ((2 : ℝ) ^ k) ^ e = ((2 : ℝ) ^ e) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

theorem sum_dyadic_weights_le {s a : ℝ} (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (K : ℕ) :
    ∑ k ∈ Finset.range K, (((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) *
      ((2 : ℝ) ^ (k + 1)) ^ (-s) ≤ dyGeom s a := by
  have hr : ∀ e : ℝ, e < 0 → 0 ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e < 1 := fun e he =>
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he⟩
  have hk : ∀ k : ℕ, (((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) *
      ((2 : ℝ) ^ (k + 1)) ^ (-s) =
      ((2 : ℝ) ^ (1 - 2 * a - s)) ^ (k + 1) + ((2 : ℝ) ^ (1 / 3 - s)) ^ (k + 1) := by
    intro k
    have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    rw [add_mul, ← Real.rpow_add hp, ← Real.rpow_add hp, two_pow_rpow, two_pow_rpow]
    ring_nf
  simp_rw [hk]
  rw [Finset.sum_add_distrib, dyGeom]
  obtain ⟨a0, a1⟩ := hr (1 - 2 * a - s) (by linarith)
  obtain ⟨b0, b1⟩ := hr (1 / 3 - s) (by linarith)
  exact add_le_add (geom_sum_succ_le a0 a1 K) (geom_sum_succ_le b0 b1 K)

/-- The low piece `b(ξ) 𝓕A(ξ)` and the dyadic pieces `d(2^{-(k+1)} ξ) 𝓕A(ξ)`. -/
def lowH (A : R3 → ℂ) : R3 → ℂ := fun ξ => bumpF ((1 : ℝ)⁻¹ • ξ) * 𝓕 A ξ

/-- The `k`-th dyadic piece, at scale `2^{k+1}`. -/
def pieceH (A : R3 → ℂ) (k : ℕ) : R3 → ℂ :=
  fun ξ => dBumpF (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) * 𝓕 A ξ

theorem lpLow_eq_pieces (A : R3 → ℂ) (hA : Integrable A) (K : ℕ) :
    lpLow ((2 : ℝ) ^ K) A = 𝓕⁻ (lowH A) + ∑ k ∈ Finset.range K, 𝓕⁻ (pieceH A k) := by
  have hdec : (fun ξ => bumpF (((2 : ℝ) ^ K)⁻¹ • ξ) * 𝓕 A ξ) =
      lowH A + ∑ k ∈ Finset.range K, pieceH A k := by
    funext ξ
    rw [Pi.add_apply, Finset.sum_apply, bumpF_telescope, add_mul, Finset.sum_mul]
    simp [lowH, pieceH]
  have hlow : Integrable (lowH A) := integrable_piece one_pos lpBump hA
  have hpc : ∀ k, Integrable (pieceH A k) := fun k =>
    integrable_piece (by positivity : (0 : ℝ) < 2 ^ (k + 1)) dBump hA
  rw [lpLow, hdec, fourierInv_add_of_integrable hlow (integrable_finsetSum' _ fun k _ => hpc k),
    fourierInv_finset_sum _ _ fun k _ => hpc k]

theorem memLp_habLowPart (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    MemLp (habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))) 2 :=
  memLp_fourierInv_two ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator (measurableSet_habLow τ F))
    (((𝓕 u : 𝓢(R3, ℂ)).memLp 2).indicator (measurableSet_habLow τ F).nullMeasurableSet)

/-- **MS2 done: Lemma U1(i) for `A_{≤2^K}` against the Slobodeckij norm**, uniformly in `K`,
`τ ≥ 8`, the frame, `u`, `v`. `eLpNorm A 3 + slobD s A ^ (1/3)` is MS0's `slobNorm s A`. -/
theorem habU1i_slob {a s τ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (hτ8 : 8 ≤ τ) (F : HabFrame) {A : R3 → ℂ}
    (hA : Integrable A) (hA3 : MemLp A 3) (hD : slobD s A ≠ ⊤) (K : ℕ) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, lpLow ((2 : ℝ) ^ K) A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      dyConst s a * (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  set f := habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set g := habLowPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set XX := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set U := ENNReal.ofReal (u1C a)
  set Lb := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ
  set Wd := kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  set D3 := slobD s A ^ (1 / 3 : ℝ)
  have hf := memLp_habLowPart τ F u
  have hg := memLp_habLowPart τ F v
  have hlow : Integrable (lowH A) := integrable_piece one_pos lpBump hA
  have hpc : ∀ k, Integrable (pieceH A k) := fun k =>
    integrable_piece (by positivity : (0 : ℝ) < 2 ^ (k + 1)) dBump hA
  have hs0 : -1 < s := by linarith
  have hWd : Wd ≠ ⊤ := by
    have : kerW s (𝓕⁻ (dBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  have hD3 : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  -- the low piece
  have hlowN : eLpNorm (𝓕⁻ (lowH A)) 3 volume ≤ Lb * eLpNorm A 3 volume :=
    eLpNorm_lpLow_le one_pos hA
  have hlowB : ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ (lowH A) x * f x * conj (g x)‖ₑ ≤
      U * ENNReal.ofReal 2 * (Lb * eLpNorm A 3 volume) * XX := by
    have hsupp : ∀ ξ, 2 * (1 : ℝ) < ‖ξ‖ → lowH A ξ = 0 := fun ξ hξ => by
      simp only [lowH, inv_one, one_smul]; rw [bumpF_eq_zero (by linarith), zero_mul]
    have hne : eLpNorm (𝓕⁻ (lowH A)) 3 volume ≠ ⊤ :=
      (hlowN.trans_lt (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3)).ne
    refine (habU1i_uncond ha14 ha3 hτ8 one_pos F hlow hsupp hne u v).trans ?_
    rw [Real.one_rpow, Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num,
      ENNReal.ofReal_mul' (by norm_num)]
    calc _ = U * ENNReal.ofReal 2 * eLpNorm (𝓕⁻ (lowH A)) 3 volume * XX := by
          simp only [U, u1C, XX]; ring
      _ ≤ _ := by gcongr
  -- the dyadic pieces
  have hpcB : ∀ k : ℕ, ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ (pieceH A k) x * f x * conj (g x)‖ₑ ≤
      U * ENNReal.ofReal ((((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) +
        ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ (-s)) * (Wd * D3) * XX := by
    intro k
    set N : ℝ := (2 : ℝ) ^ (k + 1)
    have hN : 0 < N := by positivity
    have hPN : eLpNorm (𝓕⁻ (pieceH A k)) 3 volume ≤ Wd * ENNReal.ofReal (N ^ (-s)) * D3 :=
      eLpNorm_lpPiece_le hs0 hs1 hN hA
    have hsupp : ∀ ξ, 2 * N < ‖ξ‖ → pieceH A k ξ = 0 := fun ξ hξ => by
      simp only [pieceH]
      rw [dBumpF_eq_zero, zero_mul]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, le_inv_mul_iff₀ hN]
      linarith
    have hne : eLpNorm (𝓕⁻ (pieceH A k)) 3 volume ≠ ⊤ :=
      (hPN.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hWd.lt_top ENNReal.ofReal_lt_top)
        hD3.lt_top)).ne
    refine (habU1i_uncond ha14 ha3 hτ8 hN F (hpc k) hsupp hne u v).trans ?_
    rw [ENNReal.ofReal_mul' (by positivity)]
    calc _ = U * ENNReal.ofReal (N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
          eLpNorm (𝓕⁻ (pieceH A k)) 3 volume * XX := by simp only [U, u1C, XX]; ring
      _ ≤ U * ENNReal.ofReal (N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
          (Wd * ENNReal.ofReal (N ^ (-s)) * D3) * XX := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
  -- the sum
  set w : ℕ → ℝ := fun k => (((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) +
    ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) * ((2 : ℝ) ^ (k + 1)) ^ (-s)
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have hwG : ∑ k ∈ Finset.range K, ENNReal.ofReal (w k) ≤ ENNReal.ofReal (dyGeom s a) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hw0 k]
    exact ENNReal.ofReal_le_ofReal (sum_dyadic_weights_le h1 h2 K)
  set lowT := ∫ x, 𝓕⁻ (lowH A) x * f x * conj (g x)
  set pT : ℕ → ℂ := fun k => ∫ x, 𝓕⁻ (pieceH A k) x * f x * conj (g x)
  have hsplit : ∫ x, lpLow ((2 : ℝ) ^ K) A x * f x * conj (g x) =
      lowT + ∑ k ∈ Finset.range K, pT k := by
    rw [lpLow_eq_pieces A hA K]
    simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul]
    rw [integral_add (integrable_triple hlow hf hg)
      (integrable_finsetSum _ fun k _ => integrable_triple (hpc k) hf hg),
      integral_finsetSum _ fun k _ => integrable_triple (hpc k) hf hg]
  rw [hsplit]
  calc ENNReal.ofReal τ * ‖lowT + ∑ k ∈ Finset.range K, pT k‖ₑ
      ≤ ENNReal.ofReal τ * (‖lowT‖ₑ + ∑ k ∈ Finset.range K, ‖pT k‖ₑ) := by
        gcongr
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ = ENNReal.ofReal τ * ‖lowT‖ₑ + ∑ k ∈ Finset.range K, ENNReal.ofReal τ * ‖pT k‖ₑ := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ U * ENNReal.ofReal 2 * (Lb * eLpNorm A 3 volume) * XX +
          ∑ k ∈ Finset.range K, U * ENNReal.ofReal (w k) * (Wd * D3) * XX :=
        add_le_add hlowB (Finset.sum_le_sum fun k _ => hpcB k)
    _ = U * ENNReal.ofReal 2 * (Lb * eLpNorm A 3 volume) * XX +
          U * (∑ k ∈ Finset.range K, ENNReal.ofReal (w k)) * (Wd * D3) * XX := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ ≤ U * ENNReal.ofReal 2 * (Lb * eLpNorm A 3 volume) * XX +
          U * ENNReal.ofReal (dyGeom s a) * (Wd * D3) * XX := by gcongr
    _ ≤ (U * ENNReal.ofReal 2 * (Lb * eLpNorm A 3 volume) * XX +
          U * ENNReal.ofReal (dyGeom s a) * (Wd * D3) * XX) +
          (U * ENNReal.ofReal 2 * (Lb * D3) * XX +
            U * ENNReal.ofReal (dyGeom s a) * (Wd * eLpNorm A 3 volume) * XX) := le_self_add
    _ = _ := by simp only [dyConst, U, Lb, Wd, D3]; ring

/-- **`habU1i_slob` with MS0's `slobNorm`** (the two norms are equal by definition). -/
theorem habU1i_slobNorm {a s τ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (hτ8 : 8 ≤ τ) (F : HabFrame) {A : R3 → ℂ}
    (hA : Integrable A) (hS : UnboundedMagneticStability3D.slobNorm s A ≠ ⊤) (K : ℕ)
    (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, lpLow ((2 : ℝ) ^ K) A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      dyConst s a * UnboundedMagneticStability3D.slobNorm s A *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hS' : eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ) ≠ ⊤ := hS
  have hA3 : MemLp A 3 := memLp_iff.2 (ENNReal.add_ne_top.1 hS').1.lt_top
  have hD : slobD s A ≠ ⊤ := by
    intro h
    exact (ENNReal.add_ne_top.1 hS').2 (by rw [h, ENNReal.top_rpow_of_pos (by norm_num)])
  exact habU1i_slob ha14 ha3 h1 h2 hs1 hτ8 F hA hA3 hD K u v

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
