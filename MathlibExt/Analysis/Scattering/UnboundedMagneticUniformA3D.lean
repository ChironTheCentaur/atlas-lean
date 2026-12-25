/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma42LowLow3D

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

/-- **Case-2 sector pair bound** with constant `C`: for `A = 𝓕⁻ H` with frequencies `≤ 2λ`, a
`u`-piece with Fourier support in the band `m ≤ μ` (a shell, or the merged low piece) and a
`v`-piece with Fourier support in `E_l`, if `λ² ≤ μτ` then
`|∫ A · f · conj g| ≤ C λ^{1/3} μ^{2/3} ‖A‖₃ ‖f‖₂ ‖g‖₂`, `f = 𝓕⁻(1_S û)`, `g = 𝓕⁻(1_T v̂)`. -/
def HabSectorPair (C : ℝ) : Prop :=
  ∀ (τ lam μ : ℝ) (F : HabFrame) (H : R3 → ℂ) (S T : Set R3) (u v : 𝓢(R3, ℂ)), 0 < τ → 0 < lam →
    0 < μ → 8 * μ ≤ τ → MeasurableSet S → MeasurableSet T →
    S ⊆ {ξ | habMod τ F (freq ξ) ≤ μ} → T ⊆ habLow τ F →
    Integrable H → (∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) → lam ^ 2 ≤ μ * τ →
      ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
          conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
        ENNReal.ofReal (C * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) *
          eLpNorm (𝓕⁻ H) 3 volume * eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume *
            eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume

/-- `HabSectorPair` on two shells of the ladder. -/
theorem HabSectorPair.shells {C : ℝ} (hs : HabSectorPair C) {τ lam : ℝ} (hτ : 0 < τ)
    (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ} (hH : Integrable H)
    (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) (u v : 𝓢(R3, ℂ)) (j k : ℕ)
    (hcase : lam ^ 2 ≤ habLev τ (j + k) * τ) :
    ‖∫ x, 𝓕⁻ H x * habQ τ F (habLev τ (j + k)) u x * conj (habQ τ F (habLev τ j) v x)‖ₑ ≤
      ENNReal.ofReal (C * lam ^ (1 / 3 : ℝ) * habLev τ (j + k) ^ (2 / 3 : ℝ)) *
        eLpNorm (𝓕⁻ H) 3 volume * eLpNorm (habQ τ F (habLev τ (j + k)) u) 2 volume *
          eLpNorm (habQ τ F (habLev τ j) v) 2 volume :=
  hs τ lam _ F H _ _ u v hτ hlam (habLev_pos hτ _) (eight_habLev_le hτ _)
    (measurableSet_habShell τ F _) (measurableSet_habShell τ F _) (fun _ h => h.2)
    (habShell_subset_habLow hτ F j) hH hHs hcase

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
    have hp0 := hs.shells hτ hlam F hH hHs u v j k hcase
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

/-! ### The merged low piece (shells below `1`) -/

section LowPiece
open Real

/-- AH81's bottom piece (`habLemma33_bottom`) with the scale kept: for `m ≤ μ`,
`‖𝓕⁻ G‖₆⁶ ≤ 2 μ³ (μ/τ)^{5/4} ‖G‖³_{X^{1/2}}` (same proof, last step not rounded to `2`). -/
theorem habBottom_le {τ μ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ) (h8 : 8 * μ ≤ τ) (F : HabFrame)
    {G : R3 → ℂ} (hGm : Measurable G)
    (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGE : ∀ ξ, G ξ ≠ 0 → habMod τ F (freq ξ) ≤ μ) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
      ENNReal.ofReal (2 * μ ^ 3 * (μ / τ) ^ (5 / 4 : ℝ)) * habXHat τ F (1 / 2) G ^ 3 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set a := τ / (2 * π) with ha_def
  set δ := μ / (2 * π) with hδ_def
  have hδ : 0 < δ := by positivity
  have haδ : 8 * δ ≤ a := by
    rw [hδ_def, ha_def, mul_div_assoc']; exact div_le_div_of_nonneg_right h8 h2π.le
  set S := {ξ : R3 | ξ - a • F.e2 ∈ habCyl0 F.e1 a δ}
  have hS : MeasurableSet S :=
    (measurableSet_habCyl0 _ _ _).preimage (by fun_prop : Measurable fun ξ : R3 => ξ - a • F.e2)
  have hGS : ∀ ξ, ξ ∉ S → G ξ = 0 := by
    intro ξ hξ
    by_contra h0
    apply hξ
    have hm := sub_mem_habCyl0_of_habMod_le h8 hμ F (hGE ξ h0)
    rw [freq_sub_smul] at hm
    have hm' := mem_habCyl0_of_smul h2π hm
    change ξ - a • F.e2 ∈ habCyl0 F.e1 a δ
    exact hm'
  set K := (ENNReal.ofReal (77 * a * δ ^ 2) * (ENNReal.ofReal (2 * δ) *
    ENNReal.ofReal (4 * a * δ) * ENNReal.ofReal (2 * √(4 * a * δ)))) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal (300 * δ ^ 2 * √a)
  have hKr : K = ENNReal.ofReal (√(77 * a * δ ^ 2 * (2 * δ * (4 * a * δ) *
      (2 * √(4 * a * δ)))) * (300 * δ ^ 2 * √a)) := by
    simp only [K]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (by positivity)]
  have hK : K ≠ ⊤ := by rw [hKr]; exact ENNReal.ofReal_ne_top
  have step := eLpNorm_fourierInv_six_pow_le_habXHat F hS hGm hG1 hG2 hGS hK
    (fun η => tripleConv_habCyl_le F.norm_e1 hδ haδ (a • F.e2) η) hτ
    (fun ξ _ => le_add_of_nonneg_left (norm_nonneg _))
  refine step.trans (mul_le_mul' ?_ le_rfl)
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ τ = x ^ 4 :=
    ⟨τ ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ μ = y ^ 4 :=
    ⟨μ ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; norm_num⟩
  have hc := habConst_le hx hy
  have hρ : 2 * (y ^ 4) ^ 3 * (y ^ 4 / x ^ 4) ^ (5 / 4 : ℝ) = 2 * (y ^ 17 / x ^ 5) := by
    have h5 : ((y / x) ^ 4) ^ (5 / 4 : ℝ) = (y / x) ^ 5 := by
      rw [← Real.rpow_natCast (y / x) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [show y ^ 4 / x ^ 4 = (y / x) ^ 4 by ring, h5]
    field_simp
  rw [hρ, hKr, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set Kr := √(77 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π)) ^ 2 * (2 * (y ^ 4 / (2 * π)) *
        (4 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π))) *
        (2 * √(4 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π)))))) *
      (300 * (y ^ 4 / (2 * π)) ^ 2 * √(x ^ 4 / (2 * π)))
  have hKr0 : 0 ≤ Kr := by positivity
  have e1 : Kr * (1 / x ^ 4) ^ 3 = Kr * (2 / (x ^ 4 * y ^ 4)) ^ 3 * (y ^ 12 / 8) := by
    field_simp; ring
  have e2 : 16 * (y / x) ^ 5 * (y ^ 12 / 8) = 2 * (y ^ 17 / x ^ 5) := by field_simp; ring
  calc Kr * (1 / x ^ 4) ^ 3 = Kr * (2 / (x ^ 4 * y ^ 4)) ^ 3 * (y ^ 12 / 8) := e1
    _ ≤ 16 * (y / x) ^ 5 * (y ^ 12 / 8) := by gcongr
    _ = 2 * (y ^ 17 / x ^ 5) := e2

/-- The bottom level is small enough: `μ ≤ min(1, τ, 1/τ)` gives `2 μ³ (μ/τ)^{5/4} ≤ 2 τ^{-6a}`
for `0 ≤ a ≤ 1/2`. -/
theorem bottom_scale_le {a τ μ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hτ : 0 < τ) (hμ : 0 < μ)
    (h1 : μ ≤ 1) (h2 : μ ≤ τ) (h3 : μ ≤ τ⁻¹) :
    2 * μ ^ 3 * (μ / τ) ^ (5 / 4 : ℝ) ≤ 2 * (τ ^ (-a)) ^ 6 := by
  have hm : Real.log μ ≤ 0 := Real.log_nonpos hμ.le h1
  have hm2 : Real.log μ ≤ Real.log τ := Real.log_le_log hμ h2
  have hm3 : Real.log μ ≤ -Real.log τ := by
    have := Real.log_le_log hμ h3; rwa [Real.log_inv] at this
  have e1 : μ ^ 3 * (μ / τ) ^ (5 / 4 : ℝ) =
      Real.exp (3 * Real.log μ + (5 / 4) * (Real.log μ - Real.log τ)) := by
    rw [Real.rpow_def_of_pos (div_pos hμ hτ), Real.log_div hμ.ne' hτ.ne',
      show μ ^ 3 = Real.exp (3 * Real.log μ) by
        rw [show (3 : ℝ) * Real.log μ = Real.log (μ ^ 3) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)], ← Real.exp_add]
    congr 1; ring
  have e2 : (τ ^ (-a)) ^ 6 = Real.exp (-(6 * a) * Real.log τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, Real.rpow_def_of_pos hτ]
    congr 1; push_cast; ring
  rw [mul_assoc, e1, e2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  rcases le_total 0 (Real.log τ) with ht | ht
  · nlinarith [mul_nonneg ha0 ht, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - a) ht]
  · nlinarith [mul_nonneg ha0 (neg_nonneg.2 ht)]

/-- The merged-low-piece constant `C^{1/6} (1 - 2^{-a})⁻¹ + 2^{1/6}`. -/
def lowConst (a C : ℝ) : ℝ := C ^ (1 / 6 : ℝ) * (1 - (1 / 2 : ℝ) ^ a)⁻¹ + 2 ^ (1 / 6 : ℝ)

/-- **The merged low piece** `Q_{≤1} u = 𝓕⁻(1_{m ≤ ν₀} û)`, `ν₀ = habLev τ J ≤ 1`, has the band
Strichartz bound of a shell of size `1`: `‖Q_{≤1} u‖₆ ≤ lowConst · τ^{-a} ‖u‖_{X^{1/2}}`. Proof: the
shells `ν < ν₀` by the gain (`Σ ν^a ≤ (1 - 2^{-a})⁻¹`), and a bottom piece by `habBottom_le`. -/
theorem eLpNorm_habTail_six_le {a C τ : ℝ} (hg : HabShellGain a C) (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (hC : 0 ≤ C) (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) {J : ℕ} (hJ : habLev τ J ≤ 1) :
    eLpNorm (𝓕⁻ ((habTail τ F J).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (lowConst a C * τ ^ (-a)) *
        habXHat τ F (1 / 2) ((habTail τ F J).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set G : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  set X := habXHat τ F (1 / 2) ((habTail τ F J).indicator G)
  set m : R3 → ℝ := fun ξ => habMod τ F (freq ξ)
  have hmc : Continuous m := continuous_habMod τ F
  set L : ℕ → ℝ := fun i => habLev τ (J + i)
  have hL : ∀ i, L (i + 1) = L i / 2 := fun i => by simp only [L, ← add_assoc, habLev_succ]
  have hL0 : ∀ i, 0 < L i := fun i => habLev_pos hτ _
  have hLle : ∀ i, L i ≤ (1 / 2) ^ i := fun i => by
    simp only [L]; rw [habLev_add]
    calc habLev τ J * (1 / 2) ^ i ≤ 1 * (1 / 2) ^ i := by gcongr
      _ = _ := one_mul _
  -- the bottom level
  set M : ℝ := min 1 (min τ τ⁻¹)
  have hM : 0 < M := lt_min one_pos (lt_min hτ (inv_pos.2 hτ))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hM (by norm_num : (1 / 2 : ℝ) < 1)
  have hLN : L N ≤ M := ((hLle N).trans hN.le)
  set Sb := {ξ | m ξ ≤ L N}
  set Sh : ℕ → Set R3 := fun i => {ξ | L i / 2 < m ξ ∧ m ξ ≤ L i}
  have hSb : MeasurableSet Sb := measurableSet_le hmc.measurable measurable_const
  have hSh : ∀ i, MeasurableSet (Sh i) := fun i =>
    (measurableSet_lt measurable_const hmc.measurable).inter
      (measurableSet_le hmc.measurable measurable_const)
  have hT : habTail τ F J = {ξ | m ξ ≤ L 0} := by simp [habTail, L, m]
  have hdec := indicator_low_eq_sum (m := m) G L hL (fun i => (hL0 i).le) N
  have hint : ∀ S : Set R3, MeasurableSet S → Integrable (S.indicator G) :=
    fun S hS => (𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hS
  have hFI : 𝓕⁻ ((habTail τ F J).indicator G) =
      𝓕⁻ (Sb.indicator G) + ∑ i ∈ Finset.range N, 𝓕⁻ ((Sh i).indicator G) := by
    rw [hT, hdec, fourierInv_add_of_integrable (hint _ hSb)
        (integrable_finsetSum' _ fun i _ => hint _ (hSh i)),
      fourierInv_finset_sum _ _ fun i _ => hint _ (hSh i)]
  have hXP : ∀ S : Set R3, S ⊆ habTail τ F J → habXHat τ F (1 / 2) (S.indicator G) ≤ X :=
    fun S hS => habXHat_mono F fun ξ => norm_indicator_le_of_subset hS G ξ
  have hLanti : ∀ i, L i ≤ L 0 := fun i => habLev_antitone hτ (by omega)
  have hShT : ∀ i, Sh i ⊆ habTail τ F J := fun i ξ hξ => by
    rw [hT]; exact hξ.2.trans (hLanti i)
  have hSbT : Sb ⊆ habTail τ F J := fun ξ hξ => by
    rw [hT]; exact (show m ξ ≤ L N from hξ).trans (hLanti N)
  set r : ℝ := (1 / 2 : ℝ) ^ a
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
  have hτa : 0 ≤ τ ^ (-a) := by positivity
  -- shells
  have hshell : ∀ i, eLpNorm (𝓕⁻ ((Sh i).indicator G)) 6 volume ≤
      ENNReal.ofReal (C ^ (1 / 6 : ℝ) * r ^ i * τ ^ (-a)) * X ^ (1 / 2 : ℝ) := by
    intro i
    have hLi := hL0 i
    have hC6 : 0 ≤ C ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
    have h6 := eLpNorm_habQ_six_le_of_gain hg hτ (hL0 i) (eight_habLev_le hτ _) F u
    have hQX : habQX τ F (L i) u ≤ X := hXP _ (hShT i)
    refine (le_trans (le_of_eq rfl) h6).trans (mul_le_mul' ?_
      (ENNReal.rpow_le_rpow hQX (by norm_num)))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity),
      show 6 * a * (1 / 6) = a by ring, Real.div_rpow (hL0 i).le hτ.le, Real.rpow_neg hτ.le,
      div_eq_mul_inv]
    have hLa : L i ^ a ≤ r ^ i := by
      calc L i ^ a ≤ ((1 / 2 : ℝ) ^ i) ^ a :=
            Real.rpow_le_rpow (hL0 i).le (hLle i) ha0.le
        _ = r ^ i := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have := mul_le_mul_of_nonneg_left hLa hC6
    have hi : 0 ≤ (τ ^ a)⁻¹ := by positivity
    have key := mul_le_mul_of_nonneg_right this hi
    convert key using 1 <;> norm_num [div_eq_mul_inv, mul_assoc]
  -- bottom
  have hbot : eLpNorm (𝓕⁻ (Sb.indicator G)) 6 volume ≤
      ENNReal.ofReal (2 ^ (1 / 6 : ℝ) * τ ^ (-a)) * X ^ (1 / 2 : ℝ) := by
    have hLN0 := hL0 N
    have hLNτ : L N ≤ τ := hLN.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := habBottom_le hτ (hL0 N) (eight_habLev_le hτ _) F
      ((𝓕 u : 𝓢(R3, ℂ)).continuous.measurable.indicator hSb) (hint _ hSb)
      (((𝓕 u : 𝓢(R3, ℂ)).memLp 2).indicator hSb.nullMeasurableSet)
      (fun ξ h => by
        by_contra hc
        exact h (indicator_of_notMem (show ξ ∉ Sb from hc) G))
    refine (le_of_pow_six_le h).trans (mul_le_mul' ?_ (ENNReal.rpow_le_rpow (hXP Sb hSbT)
      (by norm_num)))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := bottom_scale_le ha0.le ha hτ (hL0 N) (hLN.trans (min_le_left _ _)) hLNτ
      (hLN.trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc (2 * L N ^ 3 * (L N / τ) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)
        ≤ (2 * (τ ^ (-a)) ^ 6) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = 2 ^ (1 / 6 : ℝ) * τ ^ (-a) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hτa]
          norm_num
  -- sum
  have hsum : ∑ i ∈ Finset.range N, eLpNorm (𝓕⁻ ((Sh i).indicator G)) 6 volume ≤
      ENNReal.ofReal (C ^ (1 / 6 : ℝ) * (1 - r)⁻¹ * τ ^ (-a)) * X ^ (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum fun i _ => hshell i).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hτa
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _ => by positivity)
  rw [hFI]
  calc eLpNorm (𝓕⁻ (Sb.indicator G) + ∑ i ∈ Finset.range N, 𝓕⁻ ((Sh i).indicator G)) 6 volume
      ≤ eLpNorm (𝓕⁻ (Sb.indicator G)) 6 volume +
          ∑ i ∈ Finset.range N, eLpNorm (𝓕⁻ ((Sh i).indicator G)) 6 volume :=
        (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (eLpNorm_sum_le (by norm_num)))
    _ ≤ ENNReal.ofReal (2 ^ (1 / 6 : ℝ) * τ ^ (-a)) * X ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C ^ (1 / 6 : ℝ) * (1 - r)⁻¹ * τ ^ (-a)) * X ^ (1 / 2 : ℝ) :=
        add_le_add hbot hsum
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        simp only [lowConst, r]; ring

/-- `‖𝓕⁻(1_S û)‖₂ ≤ τ^{-1/2} ‖1_S û‖_{X^{1/2}}`: the weight `|p_ζ| + τ` is at least `τ`. -/
theorem eLpNorm_indicator_two_le_tau {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {S : Set R3}
    (hS : MeasurableSet S) (u : 𝓢(R3, ℂ)) :
    eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (1 / τ) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set H : 𝓢(R3, ℂ) := 𝓕 u
  set G := S.indicator ⇑H
  have hG1 : Integrable G := H.integrable.indicator hS
  have hG2 : MemLp G 2 := (H.memLp 2).indicator hS.nullMeasurableSet
  rw [eLpNorm_fourierInv_two_eq hG1 hG2]
  have hL2 : eLpNorm G 2 volume ^ 2 ≤ ENNReal.ofReal (1 / τ) * habXHat τ F (1 / 2) G := by
    rw [eLpNorm_two_pow hG1.1, habXHat, two_mul_half,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    have h1le : 1 ≤ ENNReal.ofReal (1 / τ) *
        (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
      rw [ENNReal.rpow_one]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / τ) * ENNReal.ofReal τ := by
            rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hτ.ne',
              ENNReal.ofReal_one]
        _ ≤ _ := mul_le_mul' le_rfl le_add_self
    calc ‖G ξ‖ₑ ^ 2 = 1 * ‖G ξ‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl
  have := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    at this
  norm_num at this
  simpa [one_div] using this

/-- The merged piece at a level `ℓ = habLev τ J ∈ [1, 2)`: one shell plus the part below `1`,
`‖𝓕⁻(1_{m ≤ ℓ} û)‖₆ ≤ (C^{1/6} + lowConst) (ℓ/τ)^a ‖1_{m ≤ ℓ} û‖_{X^{1/2}}`. -/
theorem eLpNorm_habTail_six_le_lev {a C τ : ℝ} (hg : HabShellGain a C) (ha0 : 0 < a)
    (ha : a ≤ 1 / 2) (hC : 0 ≤ C) (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) {J : ℕ}
    (hJ1 : 1 ≤ habLev τ J) (hJ2 : habLev τ J ≤ 2) :
    eLpNorm (𝓕⁻ ((habTail τ F J).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal ((C ^ (1 / 6 : ℝ) + lowConst a C) * (habLev τ J / τ) ^ a) *
        habXHat τ F (1 / 2) ((habTail τ F J).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set G : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  set ℓ := habLev τ J
  have hℓ : 0 < ℓ := habLev_pos hτ J
  set X := habXHat τ F (1 / 2) ((habTail τ F J).indicator G)
  have hdec := indicator_low_eq_sum (m := fun ξ => habMod τ F (freq ξ)) G
    (fun i => habLev τ (J + i)) (fun i => by simp only [← add_assoc, habLev_succ])
    (fun i => (habLev_pos hτ _).le) 1
  simp only [Finset.range_one, Finset.sum_singleton, add_zero] at hdec
  have hT0 : habTail τ F J = {ξ | habMod τ F (freq ξ) ≤ habLev τ J} := rfl
  have hT1 : habTail τ F (J + 1) = {ξ | habMod τ F (freq ξ) ≤ habLev τ (J + 1)} := rfl
  have hsh : habShell τ F ℓ = {ξ | habLev τ J / 2 < habMod τ F (freq ξ) ∧
      habMod τ F (freq ξ) ≤ habLev τ J} := rfl
  rw [← hT0, ← hT1, ← hsh] at hdec
  have hint : ∀ S : Set R3, MeasurableSet S → Integrable (S.indicator G) :=
    fun S hS => (𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hS
  have hFI : 𝓕⁻ ((habTail τ F J).indicator G) =
      𝓕⁻ ((habTail τ F (J + 1)).indicator G) + habQ τ F ℓ u := by
    rw [hdec, fourierInv_add_of_integrable (hint _ (measurableSet_habTail τ F _))
      (hint _ (measurableSet_habShell τ F _))]
    rfl
  have hsub1 : habTail τ F (J + 1) ⊆ habTail τ F J := habTail_antitone hτ F (by omega)
  have hsub2 : habShell τ F ℓ ⊆ habTail τ F J := fun ξ h => h.2
  have hX1 : habXHat τ F (1 / 2) ((habTail τ F (J + 1)).indicator G) ≤ X :=
    habXHat_mono F fun ξ => norm_indicator_le_of_subset hsub1 G ξ
  have hX2 : habQX τ F ℓ u ≤ X := habXHat_mono F fun ξ => norm_indicator_le_of_subset hsub2 G ξ
  have hlow := eLpNorm_habTail_six_le hg ha0 ha hC hτ F u (J := J + 1)
    (by rw [habLev_succ]; linarith)
  have hsh6 := eLpNorm_habQ_six_le_of_gain hg hτ hℓ (eight_habLev_le hτ J) F u
  have hC6 : 0 ≤ C ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
  have hlc : 0 ≤ lowConst a C := by
    have hr1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
    exact add_nonneg (mul_nonneg hC6 (inv_nonneg.2 (by linarith))) (by positivity)
  have hτa : τ ^ (-a) ≤ (ℓ / τ) ^ a := by
    rw [Real.div_rpow hℓ.le hτ.le, Real.rpow_neg hτ.le, div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hJ1 ha0.le)
  rw [hFI]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  calc _ ≤ ENNReal.ofReal (lowConst a C * τ ^ (-a)) * X ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (C ^ (1 / 6 : ℝ) * (ℓ / τ) ^ a) * X ^ (1 / 2 : ℝ) := by
        refine add_le_add (hlow.trans (mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow hX1 (by norm_num)))) (hsh6.trans (mul_le_mul' ?_
          (ENNReal.rpow_le_rpow hX2 (by norm_num))))
        have hq : 0 ≤ ℓ / τ := div_nonneg hℓ.le hτ.le
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hq _)) (by norm_num),
          Real.mul_rpow hC (Real.rpow_nonneg hq _), ← Real.rpow_mul hq,
          show 6 * a * (1 / 6) = a by ring]
    _ ≤ ENNReal.ofReal (lowConst a C * (ℓ / τ) ^ a) * X ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (C ^ (1 / 6 : ℝ) * (ℓ / τ) ^ a) * X ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

end LowPiece

/-! ### One pair of pieces, both cases, on every frame -/

theorem sixth_root_mul {K q b : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) :
    (K ^ 6 * q ^ (6 * b)) ^ (1 / 6 : ℝ) = K * q ^ b := by
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq _), ← Real.rpow_mul hq,
    show 6 * b * (1 / 6) = b by ring,
    show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hK (by norm_num)]

/-- The common ratio of the two cases, `2^{-min(2a - 1/2, 1/6)}`. -/
def pairRatio (a : ℝ) : ℝ := (1 / 2 : ℝ) ^ min (2 * a - 1 / 2) (1 / 6)

/-- The pair constant `√2 K₆ + 2 C_s`. -/
def pairConst (K6 Cs : ℝ) : ℝ := 2 ^ (1 / 2 : ℝ) * K6 + 2 * Cs

theorem pow_le_pairRatio_pow {a e : ℝ} (he : min (2 * a - 1 / 2) (1 / 6) ≤ e) (k : ℕ) :
    ((1 / 2 : ℝ) ^ e) ^ k ≤ pairRatio a ^ k :=
  pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he) k

/-- **One pair of pieces** (`u`-piece `f` at the lower level `μ = ν 2^{-k}`, `v`-piece `g` at
level `ν ≥ 1`), from the piece facts: `L⁶` gain and `L²` weight for `f`, `L²` weight for `g`.
Case 1 (`λ² > μτ`) by Hölder, case 2 (`λ² ≤ μτ`) by `HabSectorPair`. -/
theorem habPair_lower_le {a K6 Cs τ lam μ ν : ℝ} {k : ℕ} (ha2 : a ≤ 1 / 2)
    (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hν1 : 1 ≤ ν)
    (hμ : μ = ν * (1 / 2) ^ k) (h8 : 8 * μ ≤ τ) (hs : HabSectorPair Cs) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    {S T : Set R3} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hSb : S ⊆ {ξ | habMod τ F (freq ξ) ≤ μ}) (hTl : T ⊆ habLow τ F) (u v : 𝓢(R3, ℂ))
    (h6 : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (K6 * (μ / τ) ^ a) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2S : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2T : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
      ENNReal.ofReal (pairConst K6 Cs * pairRatio a ^ k *
          (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))) * eLpNorm (𝓕⁻ H) 3 volume *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set f := 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set g := 𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set XS := habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set XT := habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set NA := eLpNorm (𝓕⁻ H) 3 volume
  have hν0 : 0 < ν := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  set W := pairConst K6 Cs * pairRatio a ^ k * (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))
  have hr0 : 0 ≤ pairRatio a := by unfold pairRatio; positivity
  have hW1 : 2 ^ (1 / 2 : ℝ) * K6 * ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k * lam ^ (1 - 2 * a) ≤
      W := by
    have h1 := pow_le_pairRatio_pow (a := a) (min_le_left _ _) k
    simp only [W, pairConst]
    have : 0 ≤ 2 * Cs * pairRatio a ^ k * (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ)) := by positivity
    have h2 : 0 ≤ 2 ^ (1 / 2 : ℝ) * K6 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_nonneg (mul_nonneg h2 (by positivity :
      (0 : ℝ) ≤ pairRatio a ^ k)) (by positivity : (0 : ℝ) ≤ lam ^ (1 / 3 : ℝ)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
        (by positivity : (0 : ℝ) ≤ lam ^ (1 - 2 * a))]
  have hW2 : 2 * Cs * ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * lam ^ (1 / 3 : ℝ) ≤ W := by
    have h1 := pow_le_pairRatio_pow (a := a) (min_le_right _ _) k
    simp only [W, pairConst]
    have h2 : 0 ≤ 2 * Cs := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, mul_nonneg (mul_nonneg h2 (by positivity :
      (0 : ℝ) ≤ pairRatio a ^ k)) (by positivity : (0 : ℝ) ≤ lam ^ (1 - 2 * a)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
        (by positivity : (0 : ℝ) ≤ lam ^ (1 / 3 : ℝ)),
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) * K6)
        (by positivity : (0 : ℝ) ≤ pairRatio a ^ k))
        (by positivity : (0 : ℝ) ≤ lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))]
  rcases lt_or_ge (μ * τ) (lam ^ 2) with hc | hc
  · -- case 1: Hölder `L³ × L⁶ × L²`
    have hAm : AEStronglyMeasurable (𝓕⁻ H) volume :=
      (continuous_fourierInv_of_integrable hH).aestronglyMeasurable
    have hfm : AEStronglyMeasurable f volume :=
      (continuous_fourierInv_of_integrable
        ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hSm)).aestronglyMeasurable
    have hgm : AEStronglyMeasurable (fun x => conj (g x)) volume :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (continuous_fourierInv_of_integrable
          ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hTm)).aestronglyMeasurable
    have hH3 : ‖∫ x, 𝓕⁻ H x * f x * conj (g x)‖ₑ ≤
        NA * eLpNorm f 6 volume * eLpNorm g 2 volume := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [eNorm_mul]
      exact (lintegral_mul3_le hAm hfm hgm).trans_eq (by rw [eLpNorm_conj])
    have hp := case1_pair_le ha2 (by positivity : (0 : ℝ) ≤ K6 ^ 6) hτ hlam hν1 k
      (by rw [← hμ]; exact hc)
    rw [sixth_root_mul hK6 (by positivity), ← hμ,
      show (K6 ^ 6) ^ (1 / 6 : ℝ) = K6 from by
        rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast hK6 (by norm_num)]] at hp
    have hq : 0 ≤ K6 * (μ / τ) ^ a := by positivity
    calc ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * f x * conj (g x)‖ₑ
        ≤ ENNReal.ofReal τ * (NA * (ENNReal.ofReal (K6 * (μ / τ) ^ a) * XS ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (hH3.trans (mul_le_mul' (mul_le_mul' le_rfl h6) h2T))
      _ = ENNReal.ofReal (τ * (K6 * (μ / τ) ^ a) * (2 / (τ * ν)) ^ (1 / 2 : ℝ)) * NA *
            XS ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_mul (mul_nonneg hτ.le hq), ENNReal.ofReal_mul hτ.le]
          ring
      _ ≤ _ := by
          gcongr
          exact (by linarith [hp, hW1] : τ * (K6 * (μ / τ) ^ a) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) ≤ W)
  · -- case 2: the sector bound
    have hp0 := hs τ lam μ F H S T u v hτ hlam hμ0 h8 hSm hTm hSb hTl hH hHs hc
    have hp := case2_pair_le hCs hτ hlam hν1 k
    rw [← hμ] at hp
    calc ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * f x * conj (g x)‖ₑ
        ≤ ENNReal.ofReal τ * (ENNReal.ofReal (Cs * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) * NA *
            (ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) * XS ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (hp0.trans (mul_le_mul' (mul_le_mul' le_rfl h2S) h2T))
      _ = ENNReal.ofReal (τ * (Cs * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ)) *
            ((2 / (τ * μ)) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ))) * NA *
            XS ^ (1 / 2 : ℝ) * XT ^ (1 / 2 : ℝ) := by
          have hc1 : 0 ≤ Cs * lam ^ (1 / 3 : ℝ) * μ ^ (2 / 3 : ℝ) := by positivity
          have hP : 0 ≤ (2 / (τ * μ)) ^ (1 / 2 : ℝ) := by positivity
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_mul (mul_nonneg hτ.le hc1), ENNReal.ofReal_mul hτ.le,
            ENNReal.ofReal_mul hP]
          ring
      _ ≤ _ := by
          gcongr
          linarith [hp, hW2]

/-- **The swapped pair** (`u`-piece `f` at the higher level `ν`, `v`-piece `g` at `μ = ν 2^{-k}`):
by conjugation, `|∫ A f conj g| = |∫ conj A · g · conj f|`, and `conj A = 𝓕⁻(conj H(-·))` has the
same frequency support and `L³` norm. -/
theorem habPair_upper_le {a K6 Cs τ lam μ ν : ℝ} {k : ℕ} (ha2 : a ≤ 1 / 2)
    (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hν1 : 1 ≤ ν)
    (hμ : μ = ν * (1 / 2) ^ k) (h8 : 8 * μ ≤ τ) (hs : HabSectorPair Cs) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    {S T : Set R3} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hTb : T ⊆ {ξ | habMod τ F (freq ξ) ≤ μ}) (hSl : S ⊆ habLow τ F) (u v : 𝓢(R3, ℂ))
    (h6 : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (K6 * (μ / τ) ^ a) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2T : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2S : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
      ENNReal.ofReal (pairConst K6 Cs * pairRatio a ^ k *
          (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))) * eLpNorm (𝓕⁻ H) 3 volume *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) := by
  set H' : R3 → ℂ := fun ξ => conj (H (-ξ))
  have hH' : Integrable H' := Complex.conjLIE.toContinuousLinearMap.integrable_comp hH.comp_neg
  have hH's : ∀ ξ, 2 * lam < ‖ξ‖ → H' ξ = 0 := fun ξ h => by
    simp only [H', hHs (-ξ) (by rwa [norm_neg]), map_zero]
  have hA' : 𝓕⁻ H' = fun x => conj (𝓕⁻ H x) := funext fun x => fourierInv_conj H x
  have key := habPair_lower_le ha2 hK6 hCs hτ hlam hν1 hμ h8 hs F hH' hH's hTm hSm hTb hSl v u
    h6 h2T h2S
  have hint : ∫ x, 𝓕⁻ H' x * 𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x) =
      conj (∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)) := by
    rw [← integral_conj]
    congr 1; funext x
    rw [hA']; simp only [map_mul, Complex.conj_conj]; ring
  have hc : ∀ z : ℂ, ‖conj z‖ₑ = ‖z‖ₑ := fun z => by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  rw [hint, hc, hA', eLpNorm_conj] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-! ### The finite piece family: shells at levels `≥ 1`, then the merged piece -/

/-- Piece `i` of the low region for the cut `J₀`: the shell at `habLev τ i` for `i < J₀`, the
merged piece `m ≤ habLev τ J₀` for `i = J₀`, and empty beyond. -/
def habPieceSet (τ : ℝ) (F : HabFrame) (J0 i : ℕ) : Set R3 :=
  if i < J0 then habShell τ F (habLev τ i) else if i = J0 then habTail τ F J0 else ∅

theorem measurableSet_habPieceSet (τ : ℝ) (F : HabFrame) (J0 i : ℕ) :
    MeasurableSet (habPieceSet τ F J0 i) := by
  unfold habPieceSet
  split_ifs
  · exact measurableSet_habShell τ F _
  · exact measurableSet_habTail τ F _
  · exact MeasurableSet.empty

theorem habPieceSet_subset_band (τ : ℝ) (F : HabFrame) {J0 i : ℕ} (hi : i ≤ J0) :
    habPieceSet τ F J0 i ⊆ {ξ | habMod τ F (freq ξ) ≤ habLev τ i} := by
  unfold habPieceSet
  split_ifs with h1 h2
  · exact fun ξ h => h.2
  · subst h2; exact fun ξ h => h
  · omega

theorem habPieceSet_subset_low {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (J0 i : ℕ) :
    habPieceSet τ F J0 i ⊆ habLow τ F := by
  unfold habPieceSet
  split_ifs
  · exact habShell_subset_habLow hτ F i
  · exact habTail_subset_habLow hτ F J0
  · exact empty_subset _

theorem habPieceSet_disjoint {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (J0 : ℕ) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (habPieceSet τ F J0 i) (habPieceSet τ F J0 j) := by
  have key : ∀ {i : ℕ}, i < J0 → Disjoint (habShell τ F (habLev τ i)) (habTail τ F J0) :=
    fun {i} hi => by
      rw [Set.disjoint_left]
      intro ξ h1 h2
      have hle : habLev τ J0 ≤ habLev τ i / 2 := by
        rw [← habLev_succ]; exact habLev_antitone hτ hi
      have := h1.1
      have := (show habMod τ F (freq ξ) ≤ habLev τ J0 from h2)
      linarith
  unfold habPieceSet
  split_ifs <;> first
    | exact habShell_disjoint hτ F hij
    | exact key (by omega)
    | exact (key (by omega)).symm
    | exact disjoint_empty _
    | exact empty_disjoint _
    | omega

/-- The low part is the finite sum of its pieces. -/
theorem habLowPart_eq_pieces (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) (J0 : ℕ) :
    habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) =
      ∑ i ∈ Finset.range (J0 + 1), 𝓕⁻ ((habPieceSet τ F J0 i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) := by
  rw [habLowPart_eq_sum τ F u J0, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : i < J0 := Finset.mem_range.1 hi
    simp [habQ, habPieceSet, this]
  · simp [habPieceSet]

/-- The pieces carry at most the whole `X^{1/2}` mass. -/
theorem sum_habPieceX_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) (J0 : ℕ) :
    ∑ i ∈ Finset.range (J0 + 1),
        habXHat τ F (1 / 2) ((habPieceSet τ F J0 i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ≤
      habX τ F (1 / 2) u := by
  set G : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  have hm : ∀ i, Measurable fun ξ =>
      (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (2 * (1 / 2 : ℝ)) *
      ‖(habPieceSet τ F J0 i).indicator G ξ‖ₑ ^ 2 := fun i => by
    have hc : Continuous fun ξ : R3 => habSym τ F (freq ξ) := by
      unfold habSym freq; fun_prop
    exact ((hc.eNorm.add continuous_const).measurable.pow_const _).mul
      (((𝓕 u : 𝓢(R3, ℂ)).continuous.measurable.indicator
        (measurableSet_habPieceSet τ F J0 i)).eNorm.pow_const _)
  rw [habX]
  simp only [habXHat]
  rw [← lintegral_finsetSum _ fun i _ => hm i]
  refine lintegral_mono fun ξ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  -- at most one piece contains `ξ`
  by_cases hex : ∃ i ∈ Finset.range (J0 + 1), ξ ∈ habPieceSet τ F J0 i
  · obtain ⟨i, hi, hξ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => by
      have hnot : ξ ∉ habPieceSet τ F J0 j := fun hj =>
        Set.disjoint_left.1 (habPieceSet_disjoint hτ F J0 hji) hj hξ
      simp [indicator_of_notMem hnot]]
    rw [indicator_of_mem hξ]
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj => by simp [indicator_of_notMem (hex j hj)]]
    exact zero_le

theorem habPieceSet_of_lt {τ : ℝ} {F : HabFrame} {J0 i : ℕ} (h : i < J0) :
    habPieceSet τ F J0 i = habShell τ F (habLev τ i) := by simp [habPieceSet, h]

theorem habPieceSet_self (τ : ℝ) (F : HabFrame) (J0 : ℕ) :
    habPieceSet τ F J0 J0 = habTail τ F J0 := by simp [habPieceSet]

/-- The `L⁶` constant of a piece, `C^{1/6} + lowConst a C`. -/
def pieceK6 (a C : ℝ) : ℝ := C ^ (1 / 6 : ℝ) + lowConst a C

/-- `L⁶` gain of every piece `i ≤ J₀` when the cut level `habLev τ J₀` is in `[1, 2]`. -/
theorem habPiece_six_le {a C τ : ℝ} (hg : HabShellGain a C) (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (hC : 0 ≤ C) (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) {J0 i : ℕ} (hi : i ≤ J0)
    (hJ1 : 1 ≤ habLev τ J0) (hJ2 : habLev τ J0 ≤ 2) :
    eLpNorm (𝓕⁻ ((habPieceSet τ F J0 i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (pieceK6 a C * (habLev τ i / τ) ^ a) *
        habXHat τ F (1 / 2) ((habPieceSet τ F J0 i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^
          (1 / 2 : ℝ) := by
  have hC6 : 0 ≤ C ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
  have hlc : 0 ≤ lowConst a C := by
    have hr1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
    exact add_nonneg (mul_nonneg hC6 (inv_nonneg.2 (by linarith))) (by positivity)
  have hq : 0 ≤ habLev τ i / τ := div_nonneg (habLev_pos hτ i).le hτ.le
  rcases lt_or_eq_of_le hi with h | h
  · rw [habPieceSet_of_lt h]
    refine (eLpNorm_habQ_six_le_of_gain hg hτ (habLev_pos hτ i) (eight_habLev_le hτ i) F u).trans
      (mul_le_mul' ?_ le_rfl)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hq _)) (by norm_num),
      Real.mul_rpow hC (Real.rpow_nonneg hq _), ← Real.rpow_mul hq,
      show 6 * a * (1 / 6) = a by ring]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq _))
    simp only [pieceK6]; linarith
  · subst h
    rw [habPieceSet_self]
    exact (eLpNorm_habTail_six_le_lev hg ha0 ha hC hτ F u hJ1 hJ2).trans_eq (by rw [pieceK6])

/-- `L²` weight of every piece `i ≤ J₀` when `habLev τ J₀ ≤ 2`. -/
theorem habPiece_two_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) {J0 i : ℕ}
    (hi : i ≤ J0) (hJ2 : habLev τ J0 ≤ 2) :
    eLpNorm (𝓕⁻ ((habPieceSet τ F J0 i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * habLev τ i)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) ((habPieceSet τ F J0 i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^
          (1 / 2 : ℝ) := by
  rcases lt_or_eq_of_le hi with h | h
  · rw [habPieceSet_of_lt h]
    exact eLpNorm_habQ_two_le hτ (habLev_pos hτ i) (eight_habLev_le hτ i) F u
  · subst h
    refine (eLpNorm_indicator_two_le_tau hτ F (measurableSet_habPieceSet τ F i i) u).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)) le_rfl)
    have hl := habLev_pos hτ i
    rw [div_le_div_iff₀ hτ (by positivity)]
    nlinarith

/-- `Σ'_i [j ≤ i] g i = Σ'_k g (j + k)`. -/
theorem tsum_ite_le_eq (g : ℕ → ℝ≥0∞) (j : ℕ) :
    ∑' i, (if j ≤ i then g i else 0) = ∑' k, g (j + k) := by
  have hinj : Function.Injective (j + ·) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun i => if j ≤ i then g i else 0) (fun i hi => by
    have : j ≤ i := by by_contra h; exact hi (by simp [h])
    exact ⟨i - j, by simp only; omega⟩)]
  simp

/-- **Finite Schur test**, two-sided geometric kernel. -/
theorem finite_schur {r : ℝ≥0∞} (x y : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
        (if i' ≤ i then r ^ (i - i') else r ^ (i' - i)) * x i * y i' ≤
      2 * (1 - r)⁻¹ * (∑ i ∈ Finset.range n, x i ^ 2) ^ (1 / 2 : ℝ) *
        (∑ i ∈ Finset.range n, y i ^ 2) ^ (1 / 2 : ℝ) := by
  set xt : ℕ → ℝ≥0∞ := fun i => if i < n then x i else 0
  set yt : ℕ → ℝ≥0∞ := fun i => if i < n then y i else 0
  set A : ℕ → ℕ → ℝ≥0∞ := fun i i' => if i' ≤ i then r ^ (i - i') * xt i * yt i' else 0
  set B : ℕ → ℕ → ℝ≥0∞ := fun i i' => if i ≤ i' then r ^ (i' - i) * yt i' * xt i else 0
  have hpt : ∀ i ∈ Finset.range n, ∀ i' ∈ Finset.range n,
      (if i' ≤ i then r ^ (i - i') else r ^ (i' - i)) * x i * y i' ≤ A i i' + B i i' := by
    intro i hi i' hi'
    have hx : xt i = x i := by simp [xt, Finset.mem_range.1 hi]
    have hy : yt i' = y i' := by simp [yt, Finset.mem_range.1 hi']
    simp only [A, B, hx, hy]
    split_ifs with h1 h2 h2
    · exact le_self_add
    · exact le_self_add
    · rw [zero_add, mul_comm (r ^ (i' - i) * y i') (x i), ← mul_assoc, mul_comm (x i)]
    · omega
  have hA : ∑' i, ∑' i', A i i' ≤
      (1 - r)⁻¹ * (∑' i, xt i ^ 2) ^ (1 / 2 : ℝ) * (∑' j, yt j ^ 2) ^ (1 / 2 : ℝ) := by
    rw [tsum_comm]
    refine le_trans (le_of_eq ?_) (tsum_tsum_geom_mul_le xt yt)
    congr 1; funext i'
    have h := tsum_ite_le_eq (fun i => r ^ (i - i') * xt i * yt i') i'
    simp only [Nat.add_sub_cancel_left] at h
    exact h
  have hB : ∑' i, ∑' i', B i i' ≤
      (1 - r)⁻¹ * (∑' i, yt i ^ 2) ^ (1 / 2 : ℝ) * (∑' j, xt j ^ 2) ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq ?_) (tsum_tsum_geom_mul_le yt xt)
    congr 1; funext i
    have h := tsum_ite_le_eq (fun i' => r ^ (i' - i) * yt i' * xt i) i
    simp only [Nat.add_sub_cancel_left] at h
    exact h
  have hsx : ∑' i, xt i ^ 2 = ∑ i ∈ Finset.range n, x i ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range n) fun i hi => by
      simp [xt, show ¬ i < n from fun h => hi (Finset.mem_range.2 h)]]
    exact Finset.sum_congr rfl fun i hi => by simp [xt, Finset.mem_range.1 hi]
  have hsy : ∑' i, yt i ^ 2 = ∑ i ∈ Finset.range n, y i ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range n) fun i hi => by
      simp [yt, show ¬ i < n from fun h => hi (Finset.mem_range.2 h)]]
    exact Finset.sum_congr rfl fun i hi => by simp [yt, Finset.mem_range.1 hi]
  rw [hsx, hsy] at hA hB
  calc _ ≤ ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, (A i i' + B i i') :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => hpt i hi i' hi'
    _ = ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, A i i' +
          ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, B i i' := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ ∑' i, ∑' i', A i i' + ∑' i, ∑' i', B i i' := by
        gcongr <;>
        exact (Finset.sum_le_sum fun i _ => sum_le_tsum _).trans (sum_le_tsum _)
    _ ≤ _ := by
        refine (add_le_add hA hB).trans_eq ?_
        ring

/-- The cut: for `τ ≥ 8` some level `habLev τ J₀` lies in `[1, 2]`. -/
theorem exists_cut {τ : ℝ} (hτ8 : 8 ≤ τ) : ∃ J0, 1 ≤ habLev τ J0 ∧ habLev τ J0 ≤ 2 := by
  have hτ : 0 < τ := by linarith
  have hex : ∃ j, habLev τ (j + 1) < 1 := by
    have := (tendsto_habLev (τ := τ)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨N, hN⟩ := this.exists_forall_of_atTop
    exact ⟨N, hN (N + 1) (by omega)⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases hJ : Nat.find hex with _ | m
    · simp only [habLev, pow_zero, mul_one]; rw [le_div_iff₀ (by norm_num)]; linarith
    · have := Nat.find_min hex (show m < Nat.find hex by omega)
      exact not_lt.1 this
  · have h := Nat.find_spec hex
    rw [habLev_succ] at h
    linarith

/-- The constant of Lemma U1(i): `2 (1 - r)⁻¹ (√2 K₆ + 2 C_s)`. -/
def u1Const (a C Cs : ℝ) : ℝ := 2 * (1 - pairRatio a)⁻¹ * pairConst (pieceK6 a C) Cs

theorem pairRatio_lt_one {a : ℝ} (ha : 1 / 4 < a) : pairRatio a < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (lt_min (by linarith) (by norm_num))

/-- **Lemma U1(i) on every frame** (conditional on the two named interfaces): for `τ ≥ 8` and
`A = 𝓕⁻ H` with frequencies `≤ 2λ`,
`τ |∫ A · Q_l u · conj (Q_l v)| ≤ u1Const · (λ^{1-2a} + λ^{1/3}) ‖A‖₃ ‖u‖_{X^{1/2}} ‖v‖_{X^{1/2}}`.
No average over frames: the frame `F` is arbitrary. With `a = 1/3` (MS1c) the rate is `λ^{1/3}`. -/
theorem habU1i {a C Cs τ lam : ℝ} (hg : HabShellGain a C) (ha14 : 1 / 4 < a) (ha2 : a ≤ 1 / 2)
    (hC : 0 ≤ C) (hs : HabSectorPair Cs) (hCs : 0 ≤ Cs) (hτ8 : 8 ≤ τ) (hlam : 0 < lam)
    (F : HabFrame) {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    (hA3 : eLpNorm (𝓕⁻ H) 3 volume ≠ ⊤) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      ENNReal.ofReal (u1Const a C Cs * (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))) *
        eLpNorm (𝓕⁻ H) 3 volume * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  have hτ : 0 < τ := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨J0, hJ1, hJ2⟩ := exists_cut hτ8
  set n := J0 + 1
  set S : ℕ → Set R3 := habPieceSet τ F J0
  set Pu : ℕ → R3 → ℂ := fun i => 𝓕⁻ ((S i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set Pv : ℕ → R3 → ℂ := fun i => 𝓕⁻ ((S i).indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set Xu : ℕ → ℝ≥0∞ := fun i => habXHat τ F (1 / 2) ((S i).indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))
  set Xv : ℕ → ℝ≥0∞ := fun i => habXHat τ F (1 / 2) ((S i).indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))
  set A := 𝓕⁻ H
  set NA := eLpNorm A 3 volume
  set K6 := pieceK6 a C
  have hK6 : 0 ≤ K6 := by
    have hC6 : 0 ≤ C ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
    have hr1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
    exact add_nonneg hC6 (add_nonneg (mul_nonneg hC6 (inv_nonneg.2 (by linarith)))
      (by positivity))
  set r := pairRatio a
  have hr0 : 0 ≤ r := by unfold r pairRatio; positivity
  have hr1 : r < 1 := pairRatio_lt_one ha14
  set Wc := pairConst K6 Cs * (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))
  have hWc : 0 ≤ Wc := by unfold Wc pairConst; positivity
  -- level facts
  have hlev1 : ∀ i, i ≤ J0 → 1 ≤ habLev τ i := fun i hi => hJ1.trans (habLev_antitone hτ hi)
  have hSm : ∀ i, MeasurableSet (S i) := measurableSet_habPieceSet τ F J0
  -- decomposition of the integrand
  have hLu : habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) = ∑ i ∈ Finset.range n, Pu i :=
    habLowPart_eq_pieces τ F u J0
  have hLv : habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) = ∑ i ∈ Finset.range n, Pv i :=
    habLowPart_eq_pieces τ F v J0
  have hAm : AEStronglyMeasurable A volume :=
    (continuous_fourierInv_of_integrable hH).aestronglyMeasurable
  have Pf := fun (w : 𝓢(R3, ℂ)) (i : ℕ) =>
    habPiece_facts hτ F (hSm i) (habPieceSet_subset_low hτ F J0 i) (𝓕 w : 𝓢(R3, ℂ))
  have hI : ∀ i i', Integrable (fun x => A x * Pu i x * conj (Pv i' x)) := fun i i' => by
    have h := integrable_mul_mul hAm hA3 (Pf u i).1
      (ne_top_of_le_ne_top (habK_ne_top _ _) (Pf u i).2.1)
      (Complex.continuous_conj.comp_aestronglyMeasurable (Pf v i').1)
      (by rw [eLpNorm_conj]; exact (Pf v i').2.2)
    exact h.congr (Filter.Eventually.of_forall fun x => by simp only [Pu, Pv, mul_assoc])
  have hint : ∫ x, A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
      conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x) =
      ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, ∫ x, A x * Pu i x * conj (Pv i' x) := by
    have hpt : (fun x => A x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)) =
        fun x => ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, A x * Pu i x * conj (Pv i' x) := by
      funext x
      rw [hLu, hLv, Finset.sum_apply, Finset.sum_apply, map_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hI i i']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hI i i']
  -- one pair
  have hpair : ∀ i ∈ Finset.range n, ∀ i' ∈ Finset.range n,
      ENNReal.ofReal τ * ‖∫ x, A x * Pu i x * conj (Pv i' x)‖ₑ ≤
        ENNReal.ofReal Wc * NA * ((if i' ≤ i then ENNReal.ofReal r ^ (i - i')
          else ENNReal.ofReal r ^ (i' - i)) * Xu i ^ (1 / 2 : ℝ) * Xv i' ^ (1 / 2 : ℝ)) := by
    intro i hi i' hi'
    have hiJ : i ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi'J : i' ≤ J0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    split_ifs with hii
    · obtain ⟨k, rfl⟩ : ∃ k, i = i' + k := ⟨i - i', by omega⟩
      have h := habPair_lower_le ha2 hK6 hCs hτ hlam (hlev1 i' hi'J) (habLev_add τ i' k)
        (eight_habLev_le hτ _) hs F hH hHs (hSm _) (hSm i')
        (habPieceSet_subset_band τ F hiJ) (habPieceSet_subset_low hτ F J0 i') u v
        (habPiece_six_le hg ha0 ha2 hC hτ F u hiJ hJ1 hJ2) (habPiece_two_le hτ F u hiJ hJ2)
        (habPiece_two_le hτ F v hi'J hJ2)
      refine h.trans (le_of_eq ?_)
      rw [Nat.add_sub_cancel_left, show pairConst K6 Cs * r ^ k *
          (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ)) = Wc * r ^ k by simp only [Wc]; ring,
        ENNReal.ofReal_mul hWc, ENNReal.ofReal_pow hr0]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, i' = i + k := ⟨i' - i, by omega⟩
      have h := habPair_upper_le ha2 hK6 hCs hτ hlam (hlev1 i hiJ) (habLev_add τ i k)
        (eight_habLev_le hτ _) hs F hH hHs (hSm i) (hSm _)
        (habPieceSet_subset_band τ F hi'J) (habPieceSet_subset_low hτ F J0 i) u v
        (habPiece_six_le hg ha0 ha2 hC hτ F v hi'J hJ1 hJ2) (habPiece_two_le hτ F v hi'J hJ2)
        (habPiece_two_le hτ F u hiJ hJ2)
      refine h.trans (le_of_eq ?_)
      rw [Nat.add_sub_cancel_left, show pairConst K6 Cs * r ^ k *
          (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ)) = Wc * r ^ k by simp only [Wc]; ring,
        ENNReal.ofReal_mul hWc, ENNReal.ofReal_pow hr0]
      ring
  -- Schur
  have hsch := finite_schur (r := ENNReal.ofReal r) (fun i => Xu i ^ (1 / 2 : ℝ))
    (fun i => Xv i ^ (1 / 2 : ℝ)) n
  have hsq : ∀ (X : ℕ → ℝ≥0∞) i, (X i ^ (1 / 2 : ℝ)) ^ 2 = X i := fun X i => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp only [hsq] at hsch
  have hgeom : (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_inv_of_pos (by linarith)]
  have hXu := sum_habPieceX_le hτ F u J0
  have hXv := sum_habPieceX_le hτ F v J0
  rw [hint]
  calc ENNReal.ofReal τ * ‖∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
        ∫ x, A x * Pu i x * conj (Pv i' x)‖ₑ
      ≤ ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
          ENNReal.ofReal τ * ‖∫ x, A x * Pu i x * conj (Pv i' x)‖ₑ := by
        refine (mul_le_mul' le_rfl ((eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => eNorm_sum_le _ _))).trans (le_of_eq ?_)
        simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n, ENNReal.ofReal Wc * NA *
          ((if i' ≤ i then ENNReal.ofReal r ^ (i - i') else ENNReal.ofReal r ^ (i' - i)) *
            Xu i ^ (1 / 2 : ℝ) * Xv i' ^ (1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => hpair i hi i' hi'
    _ = ENNReal.ofReal Wc * NA * ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
          (if i' ≤ i then ENNReal.ofReal r ^ (i - i') else ENNReal.ofReal r ^ (i' - i)) *
            Xu i ^ (1 / 2 : ℝ) * Xv i' ^ (1 / 2 : ℝ) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal Wc * NA * (2 * ENNReal.ofReal (1 - r)⁻¹ *
          habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul' le_rfl (hsch.trans ?_)
        rw [hgeom]
        gcongr
    _ = _ := by
        rw [show u1Const a C Cs * (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ)) =
            2 * (1 - r)⁻¹ * Wc by simp only [u1Const, Wc, K6, r]; ring,
          ENNReal.ofReal_mul (p := 2 * (1 - r)⁻¹) (q := Wc)
            (mul_nonneg (by norm_num) (inv_nonneg.2 (by linarith))),
          ENNReal.ofReal_mul (p := 2) (q := (1 - r)⁻¹) (by norm_num), ENNReal.ofReal_ofNat]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
