/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma41Bilinear3D

/-!
# Unbounded magnetic stability (Theorem A), rung MS2: the shell-gain interface

Rung MS2 of stability for the 3D magnetic Calderón problem in Haberman's unbounded class (real
`A`), Lemma U1(i) of `haberman-mag-stab-3d/PAPER_STEP.md` §3 Step 3: the bound
`τ ‖A_λ‖_{τ,U} ≤ C (1 + λ^{1 - 2a}) ‖A_λ‖₃` on **every** frame `U`, from a band Strichartz gain
`a > 1/4`.

This first piece fixes the interface the gain enters through:

* `HabShellGain a C`: Haberman's (12) with gain `(l/τ)^a`, i.e. for every `τ`, every frame and
  every `G` on the dyadic modulation shell `l/2 < m ≤ l` (`8 l ≤ τ`),
  `‖𝓕⁻ G‖₆⁶ ≤ C (l/τ)^{6a} ‖𝓕⁻ G‖⁶_{X^{1/2}_ζ}`. It has exactly the shape of AH81's
  `habLemma33_12`. MS1c (sharper slicing, `HabermanLemma33Sharp3D`) is to prove it for every
  `a < 1/3`.
* `habShellGain_five_twentyfourths`: the AH81 instance `a = 5/24`, `C = 16` (sanity twin: the
  interface is satisfiable, and by the existing theorem).
* `HabShellGain.mono`: smaller gains and larger constants follow.

Wording: the target theorem would be possibly new; this file proves no part of it beyond the
interface facts above.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **The band Strichartz gain `a`** (Haberman 2018 (12), in the form of AH81's
`habLemma33_12`): on every dyadic modulation shell, `‖g‖₆⁶ ≤ C (l/τ)^{6a} ‖g‖⁶_{X^{1/2}_ζ}`, for
every `τ > 0`, every frame and every shell `l` with `8 l ≤ τ`. -/
def HabShellGain (a C : ℝ) : Prop :=
  ∀ (τ l : ℝ) (F : HabFrame) (G : R3 → ℂ), 0 < τ → 0 < l → 8 * l ≤ τ → Measurable G →
    Integrable G → MemLp G 2 →
    (∀ ξ, G ξ ≠ 0 → l / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ l) →
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
      ENNReal.ofReal (C * (l / τ) ^ (6 * a)) * habXHat τ F (1 / 2) G ^ 3

/-- **AH81's instance**: `a = 5/24`, `C = 16` (`habLemma33_12`). -/
theorem habShellGain_five_twentyfourths : HabShellGain (5 / 24) 16 := by
  intro τ l F G hτ hl h8 hGm hG1 hG2 hGE
  have e : (6 : ℝ) * (5 / 24) = 5 / 4 := by norm_num
  rw [e]
  exact habLemma33_12 hτ hl h8 F hGm hG1 hG2 hGE

/-- A gain `a` gives every smaller gain `b ≤ a` (since `l/τ ≤ 1/8 < 1`) and every larger
constant. -/
theorem HabShellGain.mono {a b C D : ℝ} (h : HabShellGain a C) (hba : b ≤ a)
    (hCD : C ≤ D) (hC : 0 ≤ C) : HabShellGain b D := by
  intro τ l F G hτ hl h8 hGm hG1 hG2 hGE
  refine (h τ l F G hτ hl h8 hGm hG1 hG2 hGE).trans ?_
  have hx0 : 0 < l / τ := div_pos hl hτ
  have hx1 : l / τ ≤ 1 := by rw [div_le_one hτ]; linarith
  have key : C * (l / τ) ^ (6 * a) ≤ D * (l / τ) ^ (6 * b) := by
    have h1 : (l / τ) ^ (6 * a) ≤ (l / τ) ^ (6 * b) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have h2 : 0 ≤ (l / τ) ^ (6 * b) := Real.rpow_nonneg hx0.le _
    calc C * (l / τ) ^ (6 * a) ≤ C * (l / τ) ^ (6 * b) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ D * (l / τ) ^ (6 * b) := mul_le_mul_of_nonneg_right hCD h2
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal key) _

/-! ## Case 1 of U1(i): `λ² > μτ`, by the band Strichartz gain (rung MS2b) -/

/-- `‖Q_l u‖₆` from the gain `a`: `‖Q_l u‖₆ ≤ (C (l/τ)^{6a})^{1/6} ‖Q_l u‖_X`. -/
theorem eLpNorm_habQ_six_le_of_gain {a C τ l : ℝ} (hg : HabShellGain a C) (hτ : 0 < τ)
    (hl : 0 < l) (h8 : 8 * l ≤ τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    eLpNorm (habQ τ F l u) 6 volume ≤
      ENNReal.ofReal (C * (l / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) * habQX τ F l u ^ (1 / 2 : ℝ) := by
  have hS := measurableSet_habShell τ F l
  set H : 𝓢(R3, ℂ) := 𝓕 u
  have h := hg τ l F _ hτ hl h8 (H.continuous.measurable.indicator hS)
    (H.integrable.indicator hS) ((H.memLp 2).indicator hS.nullMeasurableSet) (fun ξ h0 => by
      by_contra hc; exact h0 (indicator_of_notMem hc _))
  exact le_of_pow_six_le h

/-- **The case-1 pair weight, on every frame.** For `ν ≥ 1`, `μ = ν 2^{-k}`, `μτ < λ²` and a
gain `a ≤ 1/2`:
`τ · (C (μ/τ)^{6a})^{1/6} · (2/(τν))^{1/2} ≤ √2 C^{1/6} · (2^{-(2a - 1/2)})^k · λ^{1-2a}`.
(Haberman's `(λ/ν)^{1/3}(μ/ν)^{1/12}(μτ/λ²)^{1/6} ≤ λ^{1/3}` at `a = 1/3`; no average.) -/
theorem case1_pair_le {a C τ lam ν : ℝ} (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C)
    (hτ : 0 < τ) (hlam : 0 < lam) (hν : 1 ≤ ν) (k : ℕ)
    (hcase : ν * (1 / 2) ^ k * τ < lam ^ 2) :
    τ * (C * (ν * (1 / 2) ^ k / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) ≤
      (2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ)) * ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k *
        lam ^ (1 - 2 * a) := by
  have hν0 : 0 < ν := by linarith
  set μ := ν * (1 / 2) ^ k with hμ_def
  have hμ : 0 < μ := by positivity
  -- constants out
  have hA : (C * (μ / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) = C ^ (1 / 6 : ℝ) * (μ / τ) ^ a := by
    rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hB : (2 / (τ * ν)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  rw [hA, hB]
  -- the scale part via logarithms
  have hW : τ * (μ / τ) ^ a * (τ * ν) ^ (-(1 / 2) : ℝ) ≤
      ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k * lam ^ (1 - 2 * a) := by
    have hLμ : Real.log μ = Real.log ν - k * Real.log 2 := by
      rw [hμ_def, Real.log_mul hν0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
    have hcase' : Real.log μ + Real.log τ < 2 * Real.log lam := by
      have := Real.log_lt_log (by positivity) hcase
      rw [Real.log_mul hμ.ne' hτ.ne', Real.log_pow] at this
      push_cast at this; linarith
    have hLν : 0 ≤ Real.log ν := Real.log_nonneg hν
    have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e1 : τ * (μ / τ) ^ a * (τ * ν) ^ (-(1 / 2) : ℝ) =
        Real.exp (Real.log τ + a * (Real.log μ - Real.log τ) -
          (1 / 2) * (Real.log τ + Real.log ν)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
        Real.log_div hμ.ne' hτ.ne', Real.log_mul hτ.ne' hν0.ne',
        show τ = Real.exp (Real.log τ) from (Real.exp_log hτ).symm]
      rw [Real.log_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have e2 : ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k * lam ^ (1 - 2 * a) =
        Real.exp (-(k * (2 * a - 1 / 2) * Real.log 2) + (1 - 2 * a) * Real.log lam) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos hlam, ← Real.exp_add, one_div, Real.log_inv]
      congr 1; ring
    rw [e1, e2]
    refine Real.exp_le_exp.2 ?_
    rw [hLμ] at hcase' ⊢
    have h12 : 0 ≤ 1 / 2 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hcase'.le h12, mul_nonneg h12 hLν,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * a) hLν]
  have hc0 : 0 ≤ 2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ) := by positivity
  calc τ * (C ^ (1 / 6 : ℝ) * (μ / τ) ^ a) * (2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))
      = (2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ)) *
          (τ * (μ / τ) ^ a * (τ * ν) ^ (-(1 / 2) : ℝ)) := by ring
    _ ≤ _ := by rw [mul_assoc _ (_ ^ k)]; exact mul_le_mul_of_nonneg_left hW hc0

/-- The case-1 constant `√2 C^{1/6} (1 - 2^{-(2a - 1/2)})⁻¹`. -/
def case1Const (a C : ℝ) : ℝ :=
  2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ) * (1 - (1 / 2 : ℝ) ^ (2 * a - 1 / 2))⁻¹

/-- **Case 1 of Lemma U1(i), summed, on every frame** (`λ² > μτ`, shells `ν ≥ 1`, `μ ≤ ν`):
`Σ τ ‖Q_μ u‖₆ ‖Q_ν v‖₂ ≤ case1Const a C · λ^{1-2a} ‖u‖_{X^{1/2}_ζ} ‖v‖_{X^{1/2}_ζ}`.
The Young step needs `a > 1/4` (the ratio `2^{-(2a-1/2)}` is `< 1`). No average over frames. -/
theorem habCase1_sum {a C τ lam : ℝ} (hg : HabShellGain a C) (ha : 1 / 4 < a) (ha2 : a ≤ 1 / 2)
    (hC : 0 ≤ C) (hτ : 0 < τ) (hlam : 0 < lam) (F : HabFrame) (u v : 𝓢(R3, ℂ)) :
    ∑' j, ∑' k, (if 1 ≤ habLev τ j ∧ habLev τ (j + k) * τ < lam ^ 2 then
        ENNReal.ofReal τ * eLpNorm (habQ τ F (habLev τ (j + k)) u) 6 volume *
          eLpNorm (habQ τ F (habLev τ j) v) 2 volume else 0) ≤
      ENNReal.ofReal (case1Const a C * lam ^ (1 - 2 * a)) *
        habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  set r : ℝ := (1 / 2 : ℝ) ^ (2 * a - 1 / 2)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set K : ℝ := 2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ) * lam ^ (1 - 2 * a)
  have hK : 0 ≤ K := by positivity
  set x : ℕ → ℝ≥0∞ := fun i => habQX τ F (habLev τ i) u ^ (1 / 2 : ℝ)
  set y : ℕ → ℝ≥0∞ := fun i => habQX τ F (habLev τ i) v ^ (1 / 2 : ℝ)
  have hterm : ∀ j k, (if 1 ≤ habLev τ j ∧ habLev τ (j + k) * τ < lam ^ 2 then
      ENNReal.ofReal τ * eLpNorm (habQ τ F (habLev τ (j + k)) u) 6 volume *
        eLpNorm (habQ τ F (habLev τ j) v) 2 volume else 0) ≤
      ENNReal.ofReal K * (ENNReal.ofReal r ^ k * x (j + k) * y j) := by
    intro j k
    split_ifs with hcond
    swap
    · exact zero_le
    obtain ⟨hν1, hcase⟩ := hcond
    have h6 := eLpNorm_habQ_six_le_of_gain hg hτ (habLev_pos hτ (j + k))
      (eight_habLev_le hτ (j + k)) F u
    have h2 := eLpNorm_habQ_two_le hτ (habLev_pos hτ j) (eight_habLev_le hτ j) F v
    rw [habLev_add] at hcase h6
    have hp := case1_pair_le ha2 hC hτ hlam hν1 k hcase
    have hl0 := habLev_pos hτ j
    have hc6 : 0 ≤ C * (habLev τ j * (1 / 2) ^ k / τ) ^ (6 * a) := by positivity
    calc _ ≤ ENNReal.ofReal τ *
          (ENNReal.ofReal (C * (habLev τ j * (1 / 2) ^ k / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) *
            x (j + k)) * (ENNReal.ofReal (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ) * y j) := by
          simp only [x, y]; rw [habLev_add]
          exact mul_le_mul' (mul_le_mul' le_rfl h6) h2
      _ = ENNReal.ofReal (τ * (C * (habLev τ j * (1 / 2) ^ k / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) *
            (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ)) * (x (j + k) * y j) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hc6 (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_mul (mul_nonneg hτ.le (by positivity)), ENNReal.ofReal_mul hτ.le]
          ring
      _ ≤ ENNReal.ofReal (2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ) * r ^ k * lam ^ (1 - 2 * a)) *
            (x (j + k) * y j) := mul_le_mul' (ENNReal.ofReal_le_ofReal hp) le_rfl
      _ = _ := by
          rw [show 2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ) * r ^ k * lam ^ (1 - 2 * a) = K * r ^ k by
              simp only [K]; ring,
            ENNReal.ofReal_mul hK, ← ENNReal.ofReal_pow hr0]
          ring
  have hx : ∑' i, x i ^ 2 ≤ habX τ F (1 / 2) u := by
    refine le_trans (le_of_eq ?_) (tsum_habQX_le hτ F u)
    congr 1; funext i
    simp only [x]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hy : ∑' i, y i ^ 2 ≤ habX τ F (1 / 2) v := by
    refine le_trans (le_of_eq ?_) (tsum_habQX_le hτ F v)
    congr 1; funext i
    simp only [y]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hgeom : (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_inv_of_pos (by linarith)]
  calc _ ≤ ∑' j, ∑' k, ENNReal.ofReal K * (ENNReal.ofReal r ^ k * x (j + k) * y j) :=
        tsum_le_tsum fun j => tsum_le_tsum fun k => hterm j k
    _ = ENNReal.ofReal K * ∑' j, ∑' k, ENNReal.ofReal r ^ k * x (j + k) * y j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal K * ((1 - ENNReal.ofReal r)⁻¹ * (∑' i, x i ^ 2) ^ (1 / 2 : ℝ) *
          (∑' j, y j ^ 2) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl (tsum_tsum_geom_mul_le x y)
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (1 - r)⁻¹ * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        rw [hgeom]
        gcongr
    _ = _ := by
        rw [show case1Const a C * lam ^ (1 - 2 * a) = K * (1 - r)⁻¹ by
            simp only [case1Const, K, r]; ring,
          ENNReal.ofReal_mul hK]
        ring

/-! ### Case 2 (`λ² ≤ μτ`): the sector bound, as a named interface

Haberman splits `E_l` into `M = ⌊(τ/μ)^{1/2}⌋` angular sectors, uses that `A_λ` (frequencies
`≤ 2λ`) couples only neighbouring sectors, and applies Bernstein in each direction of a sector box
`(μτ)^{1/2} × μ × μ`: `‖A_λ R_k Q_μ u‖₂ ≲ λ^{1/3} μ^{2/3} ‖A_λ‖₃ ‖R_k Q_μ u‖₂`.
The interface below is the resulting pair bound (before the X-norm weights); `HabSectorPair`
is proved in a later rung. -/

/-- **Case-2 sector pair bound** with constant `C`: for `A = 𝓕⁻ H` with frequencies `≤ 2λ`, shells
`μ ≤ ν` of the frame with `λ² ≤ μτ`,
`|∫ A · Q_μ u · conj (Q_ν v)| ≤ C λ^{1/3} μ^{2/3} ‖A‖₃ ‖Q_μ u‖₂ ‖Q_ν v‖₂`. -/
def HabSectorPair (C : ℝ) : Prop :=
  ∀ (τ lam : ℝ) (F : HabFrame) (H : R3 → ℂ) (u v : 𝓢(R3, ℂ)) (j k : ℕ), 0 < τ → 0 < lam →
    Integrable H → (∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) → lam ^ 2 ≤ habLev τ (j + k) * τ →
      ‖∫ x, 𝓕⁻ H x * habQ τ F (habLev τ (j + k)) u x * conj (habQ τ F (habLev τ j) v x)‖ₑ ≤
        ENNReal.ofReal (C * lam ^ (1 / 3 : ℝ) * habLev τ (j + k) ^ (2 / 3 : ℝ)) *
          eLpNorm (𝓕⁻ H) 3 volume * eLpNorm (habQ τ F (habLev τ (j + k)) u) 2 volume *
            eLpNorm (habQ τ F (habLev τ j) v) 2 volume

/-- The case-2 pair weight on every frame: with `μ = ν 2^{-k}`, `ν ≥ 1`,
`τ · C λ^{1/3} μ^{2/3} · (2/(τμ))^{1/2} (2/(τν))^{1/2} ≤ 2C (2^{-1/6})^k λ^{1/3}`. -/
theorem case2_pair_le {C τ lam ν : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hlam : 0 < lam) (hν : 1 ≤ ν)
    (k : ℕ) :
    τ * (C * lam ^ (1 / 3 : ℝ) * (ν * (1 / 2) ^ k) ^ (2 / 3 : ℝ)) *
        ((2 / (τ * (ν * (1 / 2) ^ k))) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ)) ≤
      (2 * C) * ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * lam ^ (1 / 3 : ℝ) := by
  have hν0 : 0 < ν := by linarith
  set μ := ν * (1 / 2) ^ k with hμ_def
  have hμ : 0 < μ := by positivity
  have hB1 : (2 / (τ * μ)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * μ) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.2 (mul_pos hτ hμ).le),
      Real.inv_rpow (mul_pos hτ hμ).le, ← Real.rpow_neg (mul_pos hτ hμ).le]
  have hB2 : (2 / (τ * ν)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.2 (mul_pos hτ hν0).le),
      Real.inv_rpow (mul_pos hτ hν0).le, ← Real.rpow_neg (mul_pos hτ hν0).le]
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hB : (2 / (τ * μ)) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) =
      2 * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) := by
    rw [hB1, hB2]
    linear_combination ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) * h2
  rw [hB]
  have hW : τ * μ ^ (2 / 3 : ℝ) * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) ≤
      ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k := by
    have hLμ : Real.log μ = Real.log ν - k * Real.log 2 := by
      rw [hμ_def, Real.log_mul hν0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
      ring
    have hLν : 0 ≤ Real.log ν := Real.log_nonneg hν
    have e1 : τ * μ ^ (2 / 3 : ℝ) * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)) =
        Real.exp (Real.log τ + (2 / 3) * Real.log μ -
          (1 / 2) * (Real.log τ + Real.log μ) - (1 / 2) * (Real.log τ + Real.log ν)) := by
      rw [Real.rpow_def_of_pos hμ, Real.rpow_def_of_pos (by positivity),
        Real.rpow_def_of_pos (by positivity), Real.log_mul hτ.ne' hμ.ne',
        Real.log_mul hτ.ne' hν0.ne', show τ = Real.exp (Real.log τ) from (Real.exp_log hτ).symm]
      rw [Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have e2 : ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k = Real.exp (-(k * (1 / 6) * Real.log 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num),
        one_div, Real.log_inv]
      congr 1; ring
    rw [e1, e2]
    refine Real.exp_le_exp.2 ?_
    rw [hLμ]
    nlinarith
  have hc0 : 0 ≤ 2 * C * lam ^ (1 / 3 : ℝ) := by positivity
  calc τ * (C * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) *
        (2 * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ)))
      = (2 * C * lam ^ (1 / 3 : ℝ)) *
          (τ * μ ^ (2 / 3 : ℝ) * ((τ * μ) ^ (-(1 / 2) : ℝ) * (τ * ν) ^ (-(1 / 2) : ℝ))) := by
        ring
    _ ≤ (2 * C * lam ^ (1 / 3 : ℝ)) * ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hW hc0
    _ = _ := by ring

/-- The case-2 constant `2C (1 - 2^{-1/6})⁻¹`. -/
def case2Const (C : ℝ) : ℝ := 2 * C * (1 - (1 / 2 : ℝ) ^ (1 / 6 : ℝ))⁻¹

/-- **Case 2 of Lemma U1(i), summed, on every frame**, from the sector interface:
`Σ τ |∫ A Q_μ u conj(Q_ν v)| ≤ case2Const C · λ^{1/3} ‖A‖₃ ‖u‖_{X^{1/2}} ‖v‖_{X^{1/2}}` over shells
`μ ≤ ν`, `ν ≥ 1`, `λ² ≤ μτ`. The exponent `1/3` is the paper's (this is where `s > 1/3` comes from).
-/
theorem habCase2_sum {C τ lam : ℝ} (hs : HabSectorPair C) (hC : 0 ≤ C) (hτ : 0 < τ)
    (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ} (hH : Integrable H)
    (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) (u v : 𝓢(R3, ℂ)) :
    ∑' j, ∑' k, (if 1 ≤ habLev τ j ∧ lam ^ 2 ≤ habLev τ (j + k) * τ then
        ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habQ τ F (habLev τ (j + k)) u x *
          conj (habQ τ F (habLev τ j) v x)‖ₑ else 0) ≤
      ENNReal.ofReal (case2Const C * lam ^ (1 / 3 : ℝ)) * eLpNorm (𝓕⁻ H) 3 volume *
        habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 6 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  set K : ℝ := 2 * C * lam ^ (1 / 3 : ℝ)
  have hK : 0 ≤ K := by positivity
  set NA := eLpNorm (𝓕⁻ H) 3 volume
  set x : ℕ → ℝ≥0∞ := fun i => habQX τ F (habLev τ i) u ^ (1 / 2 : ℝ)
  set y : ℕ → ℝ≥0∞ := fun i => habQX τ F (habLev τ i) v ^ (1 / 2 : ℝ)
  have hterm : ∀ j k, (if 1 ≤ habLev τ j ∧ lam ^ 2 ≤ habLev τ (j + k) * τ then
      ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habQ τ F (habLev τ (j + k)) u x *
        conj (habQ τ F (habLev τ j) v x)‖ₑ else 0) ≤
      ENNReal.ofReal K * NA * (ENNReal.ofReal r ^ k * x (j + k) * y j) := by
    intro j k
    split_ifs with hcond
    swap
    · exact zero_le
    obtain ⟨hν1, hcase⟩ := hcond
    have hp0 := hs τ lam F H u v j k hτ hlam hH hHs hcase
    have h2u := eLpNorm_habQ_two_le hτ (habLev_pos hτ (j + k)) (eight_habLev_le hτ (j + k)) F u
    have h2v := eLpNorm_habQ_two_le hτ (habLev_pos hτ j) (eight_habLev_le hτ j) F v
    rw [habLev_add] at hp0 h2u
    have hp := case2_pair_le hC hτ hlam hν1 k
    have hl0 := habLev_pos hτ j
    set μ := habLev τ j * (1 / 2) ^ k
    have hμ0 : 0 < μ := by positivity
    calc _ ≤ ENNReal.ofReal τ * (ENNReal.ofReal (C * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) * NA *
          (ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) * habQX τ F μ u ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ) * y j)) := by
          rw [habLev_add]
          refine mul_le_mul' le_rfl (hp0.trans ?_)
          exact mul_le_mul' (mul_le_mul' le_rfl h2u) h2v
      _ = ENNReal.ofReal (τ * (C * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) *
            ((2 / (τ * μ)) ^ (1 / 2 : ℝ) * (2 / (τ * habLev τ j)) ^ (1 / 2 : ℝ))) * NA *
            (x (j + k) * y j) := by
          simp only [x]; rw [habLev_add]
          have hc1 : 0 ≤ C * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ) := by positivity
          have hP : 0 ≤ (2 / (τ * μ)) ^ (1 / 2 : ℝ) := by positivity
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_mul (mul_nonneg hτ.le hc1), ENNReal.ofReal_mul hτ.le,
            ENNReal.ofReal_mul hP]
          ring
      _ ≤ ENNReal.ofReal (2 * C * r ^ k * lam ^ (1 / 3 : ℝ)) * NA * (x (j + k) * y j) :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) le_rfl) le_rfl
      _ = _ := by
          rw [show 2 * C * r ^ k * lam ^ (1 / 3 : ℝ) = K * r ^ k by simp only [K]; ring,
            ENNReal.ofReal_mul hK, ← ENNReal.ofReal_pow hr0]
          ring
  have hx : ∑' i, x i ^ 2 ≤ habX τ F (1 / 2) u := by
    refine le_trans (le_of_eq ?_) (tsum_habQX_le hτ F u)
    congr 1; funext i
    simp only [x]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hy : ∑' i, y i ^ 2 ≤ habX τ F (1 / 2) v := by
    refine le_trans (le_of_eq ?_) (tsum_habQX_le hτ F v)
    congr 1; funext i
    simp only [y]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hgeom : (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_inv_of_pos (by linarith)]
  calc _ ≤ ∑' j, ∑' k, ENNReal.ofReal K * NA * (ENNReal.ofReal r ^ k * x (j + k) * y j) :=
        tsum_le_tsum fun j => tsum_le_tsum fun k => hterm j k
    _ = ENNReal.ofReal K * NA * ∑' j, ∑' k, ENNReal.ofReal r ^ k * x (j + k) * y j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal K * NA * ((1 - ENNReal.ofReal r)⁻¹ * (∑' i, x i ^ 2) ^ (1 / 2 : ℝ) *
          (∑' j, y j ^ 2) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl (tsum_tsum_geom_mul_le x y)
    _ ≤ ENNReal.ofReal K * NA * (ENNReal.ofReal (1 - r)⁻¹ * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        rw [hgeom]
        gcongr
    _ = _ := by
        rw [show case2Const C * lam ^ (1 / 3 : ℝ) = K * (1 - r)⁻¹ by
            simp only [case2Const, K, r]; ring,
          ENNReal.ofReal_mul hK]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
