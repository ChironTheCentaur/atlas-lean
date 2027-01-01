/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxOne3D

/-!
# The polar box grid: centres, cover and overlap (tensor rigidity box family, parts 1-2)

The box centres of the family are a grid in scattering scale. Row `n ≥ 1` sits at height
`t_n = 4/(n L)` (so `1/t_n` is spaced by `L/4`), at `w₀ = log(1 + t_n/s₀)`, and its lateral
centres are `w_i = m_i / n` (spacing `t_n L/4`):

`ctrOf r d η L (n, m₁, m₂) = (log(1 + t_n/s₀), m₁/n, m₂/n)`.

## Main results

* `xc_ctrOf`, `ρc_ctrOf`: the centre of row `n` has height exactly `t_n` and `ρ = s₀ + t_n`.
* `exists_ctr_cover` (**the cover**, part 1): every point `w` with `0 < x(w)`, `x(w) L ≤ 4` is in
  the INNER box `Φ_c(boxSet (L/2))` of the centre `k(w) = (⌈4/(L x)⌉₊, round(n w₁), round(n w₂))`,
  with `t ≤ x(w) ≤ 2t`. So the inner bump `φ₀ = 1` at `w` for that box.
* `norm_Ψ_ctr_sq_le` (the level of the centre from the level of a point of its box):
  `‖Ψ c‖² ≤ ‖Ψ w‖² + boxD t L ρ_w (d r) S_w`, the reverse of `norm_Ψ_polarBox_sq_le`.
* `ctr_level_class`: for `w` in the region at level `< r + (l₂ − λ/3) η` (`U_lat`), the centre of
  any box containing `w` with `t ≤ x(w)` lies at level `< r + (l₂ − λ/6) η` (`U_lat⁺`) and in the
  region, under the same two class smallness conditions as `polarBox_mem_region_class`.
* `overlap_subset`, `overlap_ncard_le` (**the overlap**, part 2): the grid centres `k` with
  `w ∈ Φ_k(boxSet L)` lie in an explicit finset of at most `33 · 9 · 9 = 2673` indices
  (`|n − 4/(L x)| ≤ 16`, `|m_i − n w_i| ≤ 4`).

No mathematical novelty is claimed: this is the standard scattering-calculus cover of
Stefanov–Uhlmann–Vasy (J. Anal. Math. 136 (2018), arXiv:1410.5145), with explicit constants.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxCover3D

open Real
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc Ψ s₀ region uhat ρc_eq ρc_pos)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet)
open MathlibExt.Analysis.Scattering.BendPositivity3D (boxD polarBox_lat abs_ρc_polarBox_sub_le
  one_sub_uhat_eq norm_Ψ_sq_sub_le boxD_le_budget budget_le_of_small budK1 budK2 placeP
  placeSig etaY lat_sum_sq_le xc_le_of_region ρc_le_of_region)

variable {r d η : ℝ}

/-! ## 1. The grid -/

/-- The height of row `n`: `t_n = 4/(n L)`. -/
def rowT (L : ℝ) (n : ℕ) : ℝ := 4 / ((n : ℝ) * L)

/-- **The grid centre** `k = (n, m₁, m₂)`: `(log(1 + t_n/s₀), m₁/n, m₂/n)`. -/
def ctrOf (r d η L : ℝ) (k : ℕ × ℤ × ℤ) : E3 :=
  !₂[Real.log (1 + rowT L k.1 / s₀ r d η), (k.2.1 : ℝ) / k.1, (k.2.2 : ℝ) / k.1]

lemma ctrOf_zero (L : ℝ) (k : ℕ × ℤ × ℤ) :
    ctrOf r d η L k 0 = Real.log (1 + rowT L k.1 / s₀ r d η) := by simp [ctrOf]

lemma ctrOf_one (L : ℝ) (k : ℕ × ℤ × ℤ) : ctrOf r d η L k 1 = (k.2.1 : ℝ) / k.1 := by
  simp [ctrOf]

lemma ctrOf_two (L : ℝ) (k : ℕ × ℤ × ℤ) : ctrOf r d η L k 2 = (k.2.2 : ℝ) / k.1 := by
  simp [ctrOf]

lemma rowT_pos {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) : 0 < rowT L n := by
  unfold rowT; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- The centre of row `n` has height exactly `t_n`. -/
theorem xc_ctrOf (hs : 0 < s₀ r d η) {L : ℝ} (k : ℕ × ℤ × ℤ) (ht : 0 ≤ rowT L k.1) :
    xc r d η (ctrOf r d η L k) = rowT L k.1 := by
  unfold xc
  rw [ctrOf_zero, Real.exp_log (by positivity)]
  field_simp
  ring

theorem ρc_ctrOf (hs : 0 < s₀ r d η) {L : ℝ} (k : ℕ × ℤ × ℤ) (ht : 0 ≤ rowT L k.1) :
    ρc r d η (ctrOf r d η L k) = s₀ r d η + rowT L k.1 := by
  rw [ρc_eq, xc_ctrOf hs k ht]

/-! ## 2. The cover (part 1) -/

/-- `w₀ = log(1 + x(w)/s₀)`. -/
lemma coord_zero_eq (hs : 0 < s₀ r d η) (w : E3) :
    w 0 = Real.log (1 + xc r d η w / s₀ r d η) := by
  have : 1 + xc r d η w / s₀ r d η = rexp (w 0) := by
    unfold xc; field_simp; ring
  rw [this, Real.log_exp]

/-- The lateral rounding: `|(a − round(n a)/n)/t_n| ≤ L/2`. -/
lemma lat_round {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    |(a - (round ((n : ℝ) * a) : ℝ) / n) / rowT L n| ≤ L / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := rowT_pos hL hn
  have hr := abs_sub_round ((n : ℝ) * a)
  have e : a - (round ((n : ℝ) * a) : ℝ) / n = ((n : ℝ) * a - round ((n : ℝ) * a)) / n := by
    field_simp
  rw [e, abs_div, abs_div, abs_of_pos hnR, abs_of_pos ht, div_div, div_le_iff₀ (by positivity)]
  have : L / 2 * ((n : ℝ) * rowT L n) = 2 := by unfold rowT; field_simp; ring
  linarith

/-- **The cover**: a point `w` with `0 < x(w)` and `x(w) L ≤ 4` lies in the inner box
`Φ_c(boxSet (L/2))` of the grid centre `c = ctrOf (⌈4/(L x)⌉₊, round(n w₁), round(n w₂))`, whose
height `t` satisfies `t ≤ x(w) ≤ 2 t`. -/
theorem exists_ctr_cover (hs : 0 < s₀ r d η) {L : ℝ} (hL : 0 < L) {w : E3}
    (hx : 0 < xc r d η w) (hxL : xc r d η w * L ≤ 4) :
    ∃ k : ℕ × ℤ × ℤ, 0 < k.1 ∧ rowT L k.1 ≤ xc r d η w ∧ xc r d η w ≤ 2 * rowT L k.1 ∧
      ∃ Z ∈ boxSet (L / 2), polarBox r d η (ctrOf r d η L k) Z = w := by
  set x := xc r d η w with hxdef
  set s := s₀ r d η
  set A : ℝ := 4 / (L * x)
  have hA : 0 < A := by positivity
  set n : ℕ := ⌈A⌉₊
  have hnA : A ≤ n := Nat.le_ceil A
  have hnA1 : (n : ℝ) < A + 1 := Nat.ceil_lt_add_one hA.le
  have hn : 0 < n := Nat.ceil_pos.2 hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set m₁ : ℤ := round ((n : ℝ) * w 1)
  set m₂ : ℤ := round ((n : ℝ) * w 2)
  refine ⟨(n, m₁, m₂), hn, ?_⟩
  set t := rowT L n with htdef
  have ht : 0 < t := rowT_pos hL hn
  have hnLx : 4 ≤ (n : ℝ) * L * x := by
    have : A * (L * x) = 4 := by simp only [A]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hnA (by positivity : (0 : ℝ) ≤ L * x)]
  have hnLx2 : (n : ℝ) * L * x < 4 + L * x := by
    have : A * (L * x) = 4 := by simp only [A]; field_simp
    nlinarith [mul_lt_mul_of_pos_right hnA1 (by positivity : (0 : ℝ) < L * x)]
  have htx : t ≤ x := by
    change 4 / ((n : ℝ) * L) ≤ x
    rw [div_le_iff₀ (by positivity)]; linarith
  have hx2t : x ≤ 2 * t := by
    change x ≤ 2 * (4 / ((n : ℝ) * L))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨htx, hx2t, ?_⟩
  set c := ctrOf r d η L (n, m₁, m₂)
  have hxc : xc r d η c = t := xc_ctrOf hs _ ht.le
  have hρc : ρc r d η c = s + t := ρc_ctrOf hs _ ht.le
  have hρ : 0 < s + t := by positivity
  -- the box coordinates of `w`
  refine ⟨!₂[(w 0 - c 0) * (s + t) / t ^ 2, (w 1 - c 1) / t, (w 2 - c 2) / t], ?_, ?_⟩
  · -- `1/t = n L/4`, `x − t < x t L/4`
    have h1t : (n : ℝ) = 4 / (L * t) := by
      rw [htdef]; unfold rowT; field_simp
    have hxt : x - t ≤ t ^ 2 * L / 2 := by
      -- x - t = x t (1/t - 1/x) and 1/t - 1/x = (n - A) L / 4 < L / 4
      have e : x - t = x * t * ((n : ℝ) * L / 4 - L * A / 4) := by
        rw [h1t]; simp only [A]; field_simp
      have hd : (n : ℝ) * L / 4 - L * A / 4 ≤ L / 4 := by nlinarith
      rw [e]
      calc x * t * ((n : ℝ) * L / 4 - L * A / 4) ≤ x * t * (L / 4) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ ≤ 2 * t * t * (L / 4) := by gcongr
        _ = t ^ 2 * L / 2 := by ring
    intro i
    fin_cases i
    · -- `0 ≤ w₀ − c₀ ≤ (x − t)/(s + t)`
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have hw0 := coord_zero_eq hs w
      have hc0 : c 0 = Real.log (1 + t / s) := by rw [ctrOf_zero]
      have hlog : w 0 - c 0 = Real.log ((s + x) / (s + t)) := by
        rw [hw0, hc0, ← Real.log_div (by positivity) (by positivity)]
        congr 1
        change (1 + x / s) / (1 + t / s) = (s + x) / (s + t)
        field_simp
      have hge : 0 ≤ w 0 - c 0 := by
        rw [hlog]; apply Real.log_nonneg; rw [le_div_iff₀ hρ]; linarith
      have hle : w 0 - c 0 ≤ (x - t) / (s + t) := by
        rw [hlog]
        have := Real.log_le_sub_one_of_pos (show 0 < (s + x) / (s + t) by positivity)
        have e : (s + x) / (s + t) - 1 = (x - t) / (s + t) := by field_simp; ring
        linarith
      have hnn : 0 ≤ (w 0 - c 0) * (s + t) / t ^ 2 := by positivity
      rw [abs_of_nonneg hnn, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hle hρ.le
      rw [div_mul_cancel₀ _ hρ.ne'] at this
      nlinarith
    · simp only [Fin.isValue]
      rw [show c 1 = (m₁ : ℝ) / n from ctrOf_one L _]
      exact lat_round hL hn (w 1)
    · simp only [Fin.isValue]
      rw [show c 2 = (m₂ : ℝ) / n from ctrOf_two L _]
      exact lat_round hL hn (w 2)
  · ext i
    rw [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxMapA_apply]
    fin_cases i <;>
      simp [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxScaleA, hxc, hρc] <;>
      field_simp <;> ring

/-! ## 3. The level of the centre -/

section Level

variable {O : E3 ≃ₗᵢ[ℝ] E3}

/-- `0 ≤ 1 − û₀(w) ≤ 1`. -/
lemma one_sub_uhat_mem (w : E3) : 0 ≤ 1 - uhat w 0 ∧ 1 - uhat w 0 ≤ 1 := by
  rw [one_sub_uhat_eq]
  have h1 : 1 ≤ √(1 + (w 1 ^ 2 + w 2 ^ 2)) := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  have h2 : 0 < (√(1 + (w 1 ^ 2 + w 2 ^ 2)))⁻¹ := by positivity
  have h3 : (√(1 + (w 1 ^ 2 + w 2 ^ 2)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  constructor <;> linarith

/-- Over a box, from the point's side: `| |y_c|² − |y_w|² | ≤ 2 t L (|w₁| + |w₂|) + 2 t² L²`. -/
lemma abs_lat_ctr_sub_le {c Z : E3} {L : ℝ} (ht : 0 ≤ xc r d η c) (hZ : Z ∈ boxSet L) :
    |(c 1 ^ 2 + c 2 ^ 2) - ((polarBox r d η c Z) 1 ^ 2 + (polarBox r d η c Z) 2 ^ 2)| ≤
      2 * xc r d η c * L * (|(polarBox r d η c Z) 1| + |(polarBox r d η c Z) 2|) +
        2 * (xc r d η c ^ 2 * L ^ 2) := by
  have e1 : c 1 = polarBox r d η c Z 1 - xc r d η c * Z 1 := by
    rw [polarBox_lat c Z 1 (by decide)]; ring
  have e2 : c 2 = polarBox r d η c Z 2 - xc r d η c * Z 2 := by
    rw [polarBox_lat c Z 2 (by decide)]; ring
  set t := xc r d η c
  set a := polarBox r d η c Z 1
  set b := polarBox r d η c Z 2
  rw [e1, e2]
  have h1 : |Z 1| ≤ L := hZ 1
  have h2 : |Z 2| ≤ L := hZ 2
  have e : (a - t * Z 1) ^ 2 + (b - t * Z 2) ^ 2 - (a ^ 2 + b ^ 2) =
      -(2 * t * (a * Z 1 + b * Z 2)) + t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2) := by ring
  rw [e]
  have hA : |a * Z 1 + b * Z 2| ≤ L * (|a| + |b|) := by
    calc |a * Z 1 + b * Z 2| ≤ |a| * |Z 1| + |b| * |Z 2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |a| * L + |b| * L := by gcongr
      _ = L * (|a| + |b|) := by ring
  have hB : Z 1 ^ 2 + Z 2 ^ 2 ≤ 2 * L ^ 2 := by
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    linarith
  calc |-(2 * t * (a * Z 1 + b * Z 2)) + t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2)|
      ≤ |-(2 * t * (a * Z 1 + b * Z 2))| + |t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2)| := abs_add_le _ _
    _ = 2 * t * |a * Z 1 + b * Z 2| + t ^ 2 * (Z 1 ^ 2 + Z 2 ^ 2) := by
        rw [abs_neg, abs_mul (2 * t), abs_mul (t ^ 2),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * t),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 2),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ Z 1 ^ 2 + Z 2 ^ 2)]
    _ ≤ 2 * t * (L * (|a| + |b|)) + t ^ 2 * (2 * L ^ 2) := by gcongr
    _ = 2 * t * L * (|a| + |b|) + 2 * (t ^ 2 * L ^ 2) := by ring

/-- **The level of a centre from a point of its box** (reverse of `norm_Ψ_polarBox_sq_le`):
`‖Ψ c‖² ≤ ‖Ψ w‖² + boxD t L ρ_w (d r) S_w`, `w = Φ_c(Z)`, `S_w = |w₁| + |w₂|`. -/
theorem norm_Ψ_ctr_sq_le (hr : 0 ≤ r) (hd : 0 ≤ d) (hs : 0 < s₀ r d η) {c Z : E3} {L : ℝ}
    (ht : 0 < xc r d η c) (htρ : xc r d η c < ρc r d η c) (hL : 0 ≤ L)
    (hsmall : 4 * xc r d η c * L ≤ 1) (hZ : Z ∈ boxSet L) :
    ‖Ψ O r d η c‖ ^ 2 ≤ ‖Ψ O r d η (polarBox r d η c Z)‖ ^ 2 +
      boxD (xc r d η c) L (ρc r d η (polarBox r d η c Z)) (d * r)
        (|(polarBox r d η c Z) 1| + |(polarBox r d η c Z) 2|) := by
  have h0 := norm_Ψ_sq_sub_le (O := O) hr hd hs c (polarBox r d η c Z)
  have hρ := abs_ρc_polarBox_sub_le hs ht htρ hL hsmall hZ
  have hY := abs_lat_ctr_sub_le (r := r) (d := d) (η := η) ht.le hZ
  have hu := one_sub_uhat_mem (polarBox r d η c Z)
  set t := xc r d η c
  set ρ := ρc r d η c
  set w := polarBox r d η c Z
  set ρw := ρc r d η w
  set S := |w 1| + |w 2|
  set e := 2 * (t ^ 2 * L)
  have hρ0 : 0 < ρ := ρc_pos hs c
  have hρw0 : 0 < ρw := ρc_pos hs _
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have he : 0 ≤ e := by positivity
  have hρ' : |ρ - ρw| ≤ e := by rw [abs_sub_comm]; exact hρ
  have hρle : ρ ≤ ρw + e := by linarith [(abs_le.1 hρ').2]
  -- term 1
  have T1 : (ρ - ρw) * (ρ + ρw - 2 * (d * r)) ≤ e * (2 * ρw + e + 2 * (d * r)) := by
    have hq : |ρ + ρw - 2 * (d * r)| ≤ 2 * ρw + e + 2 * (d * r) := by
      rw [abs_le]; constructor <;> linarith
    calc (ρ - ρw) * (ρ + ρw - 2 * (d * r)) ≤ |(ρ - ρw) * (ρ + ρw - 2 * (d * r))| := le_abs_self _
      _ = |ρ - ρw| * |ρ + ρw - 2 * (d * r)| := abs_mul _ _
      _ ≤ e * (2 * ρw + e + 2 * (d * r)) := mul_le_mul hρ' hq (abs_nonneg _) he
  -- term 2
  have T2 : 2 * (d * r) * (ρ - ρw) * (1 - uhat w 0) ≤ 2 * (d * r) * e := by
    have : (ρ - ρw) * (1 - uhat w 0) ≤ e := by
      calc (ρ - ρw) * (1 - uhat w 0) ≤ |ρ - ρw| * (1 - uhat w 0) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hu.1
        _ ≤ e * 1 := mul_le_mul hρ' hu.2 hu.1 he
        _ = e := mul_one e
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (d * r))
    linarith
  -- term 3
  have T3 : d * r * ρ * |(c 1 ^ 2 + c 2 ^ 2) - (w 1 ^ 2 + w 2 ^ 2)| ≤
      d * r * (ρw + e) * (2 * t * L * S + 2 * (t ^ 2 * L ^ 2)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hρle hdr) hY (abs_nonneg _)
    exact mul_nonneg hdr (by positivity)
  have hbd : boxD t L ρw (d * r) S = e * (2 * ρw + e + 2 * (d * r)) + 2 * (d * r) * e +
      d * r * (ρw + e) * (2 * t * L * S + 2 * (t ^ 2 * L ^ 2)) := by
    simp only [boxD, e]
  rw [hbd]
  linarith

end Level

/-! ## 4. Class form: centres of boxes over `U_lat` lie in `U_lat⁺` -/

section Class

variable {O : E3 ≃ₗᵢ[ℝ] E3}

/-- The class lateral bound (the `σ` step of `polarBox_mem_region_class`, stated on its own):
`(|w₁| + |w₂|)² ≤ placeSig · η` on the region. -/
theorem lat_sum_sq_le_class {rlo rhi dlo l₂ : ℝ} (hrlo : 0 < rlo) (hr : rlo ≤ r) (hrhi : r ≤ rhi)
    (hdlo : 0 < dlo) (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂) (hη : 0 ≤ η)
    (hηY : η ≤ etaY rlo dlo l₂) (hηR : η ≤ rlo / 2) {w : E3}
    (hw : w ∈ region O r d η (l₂ * η)) :
    (|w 1| + |w 2|) ^ 2 ≤ placeSig rlo rhi dlo l₂ * η := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have hd0' : 0 < d := lt_of_lt_of_le hdlo hd
  have hηr : η ≤ r := by linarith
  have hs : 0 < s₀ r d η := by unfold s₀; nlinarith
  have hs2 : rlo / 2 ≤ s₀ r d η := by unfold s₀; nlinarith
  have hlat := lat_sum_sq_le (O := O) hrlo hr hdlo hd hd1 hl₂ hη hηY hηr hs hw
  have hsig : 64 * (1 + l₂) * (2 * r + l₂ * η) / (9 * d * r * s₀ r d η) ≤
      placeSig rlo rhi dlo l₂ := by
    unfold placeSig
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 64 * (1 + l₂) * (2 * r + l₂ * η) ≤ 64 * (1 + l₂) * ((2 + l₂) * rhi) := by
      have : 2 * r + l₂ * η ≤ (2 + l₂) * rhi := by nlinarith
      gcongr
    have hdd : 9 * dlo * rlo ^ 2 ≤ 2 * (9 * d * r * s₀ r d η) := by
      have h1' : dlo * rlo ≤ d * r := mul_le_mul hd hr hrlo.le hd0'.le
      have h2' : dlo * rlo * rlo ≤ d * r * (2 * s₀ r d η) :=
        mul_le_mul h1' (by linarith) hrlo.le (by positivity)
      nlinarith
    have hrhi0 : 0 ≤ rhi := hr0.le.trans hrhi
    calc 64 * (1 + l₂) * (2 * r + l₂ * η) * (9 * dlo * rlo ^ 2)
        ≤ 64 * (1 + l₂) * ((2 + l₂) * rhi) * (2 * (9 * d * r * s₀ r d η)) :=
          mul_le_mul hn hdd (by positivity) (by positivity)
      _ = 256 * (1 + l₂) * (2 + l₂) * rhi * (9 * d * r * s₀ r d η) / 2 := by ring
      _ ≤ 256 * (1 + l₂) * (2 + l₂) * rhi * (9 * d * r * s₀ r d η) := by
          have : 0 ≤ 256 * (1 + l₂) * (2 + l₂) * rhi * (9 * d * r * s₀ r d η) := by positivity
          linarith
  exact hlat.trans (mul_le_mul_of_nonneg_right hsig hη)

/-- **Centres over `U_lat` lie in `U_lat⁺`** (class form). Let `w` be in the region at level
`‖Ψ w‖ < r + (l₂ − λ/3) η` and `w = Φ_c(Z)`, `Z ∈ boxSet L`, for a centre `c` of height
`0 < x_c ≤ x_w`. Under the two class smallness conditions of `polarBox_mem_region_class`,
`‖Ψ c‖ < r + (l₂ − λ/6) η` and `c` is in the region. -/
theorem ctr_level_class {rlo rhi dlo l₂ lw L : ℝ} {c Z w : E3} (hrlo : 0 < rlo)
    (hr : rlo ≤ r) (hrhi : r ≤ rhi) (hdlo : 0 < dlo) (hd : dlo ≤ d) (hd1 : d ≤ 1) (hl₂ : 0 ≤ l₂)
    (hlw : 0 ≤ lw) (hlwl : lw ≤ 3 * l₂) (hL : 0 ≤ L) (hη : 0 ≤ η) (hηY : η ≤ etaY rlo dlo l₂)
    (hηR : η ≤ rlo / 2) (hηL : 4 * ((1 + l₂) * η) * L ≤ 1)
    (h1 : η * budK1 (1 + l₂) L (placeP rhi l₂) (rlo / 2) ≤ rlo * lw / 6 / 2)
    (h2 : budK2 (1 + l₂) L (placeP rhi l₂) (rlo / 2) ^ 2 * (placeSig rlo rhi dlo l₂ * η) ≤
      (rlo * lw / 6 / 2) ^ 2)
    (hwZ : polarBox r d η c Z = w) (hw : w ∈ region O r d η (l₂ * η))
    (hlev : ‖Ψ O r d η w‖ < r + l₂ * η - lw * η / 3)
    (ht : 0 < xc r d η c) (htx : xc r d η c ≤ xc r d η w) (hZ : Z ∈ boxSet L) :
    ‖Ψ O r d η c‖ < r + l₂ * η - lw * η / 6 ∧ c ∈ region O r d η (l₂ * η) := by
  have hr0 : 0 < r := lt_of_lt_of_le hrlo hr
  have hd0 : 0 ≤ d := (lt_of_lt_of_le hdlo hd).le
  have hηr : η ≤ r := by linarith
  have hs : 0 < s₀ r d η := by unfold s₀; nlinarith
  have htρ : xc r d η c < ρc r d η c := by rw [ρc_eq]; linarith
  have hxw : xc r d η w ≤ (1 + l₂) * η := by
    have := xc_le_of_region (O := O) hr0.le hd0 hs hw; linarith
  have htT : xc r d η c ≤ (1 + l₂) * η := htx.trans hxw
  have hsmall : 4 * xc r d η c * L ≤ 1 := by
    have : 4 * xc r d η c * L ≤ 4 * ((1 + l₂) * η) * L := by gcongr
    linarith
  have hlev2 := norm_Ψ_ctr_sq_le (O := O) hr0.le hd0 hs ht htρ hL hsmall hZ
  rw [hwZ] at hlev2
  have hρw : ρc r d η w ≤ placeP rhi l₂ := by
    have := ρc_le_of_region (O := O) hr0.le hd0 hs hw
    unfold placeP
    nlinarith [mul_le_mul hd1 hrhi hr0.le zero_le_one]
  have hdrP : d * r ≤ placeP rhi l₂ := by
    unfold placeP; nlinarith [mul_le_mul hd1 hrhi hr0.le zero_le_one]
  have hSσ := lat_sum_sq_le_class (O := O) hrlo hr hrhi hdlo hd hd1 hl₂ hη hηY hηR hw
  have hK2 : 0 ≤ budK2 (1 + l₂) L (placeP rhi l₂) (rlo / 2) := by
    unfold budK2 placeP
    have : 0 ≤ rhi := hr0.le.trans hrhi
    positivity
  have hB := boxD_le_budget (S := |w 1| + |w 2|) ht.le htT (by linarith) hη hηR hL
    (ρc_pos hs w).le hρw (mul_nonneg hd0 hr0.le) hdrP (by positivity)
  have hB2 := budget_le_of_small hη hK2 (by positivity) (by positivity) hSσ h1 h2
  set a := r + l₂ * η - lw * η / 3
  have ha : r ≤ a := by
    simp only [a]; nlinarith [mul_nonneg hη (by linarith : (0 : ℝ) ≤ l₂ - lw / 3)]
  have hw2 : ‖Ψ O r d η w‖ ^ 2 < a ^ 2 := pow_lt_pow_left₀ hlev (norm_nonneg _) two_ne_zero
  have hgap : η * (rlo * lw / 6) ≤ (a + lw * η / 6) ^ 2 - a ^ 2 := by
    have hlη : 0 ≤ lw * η := mul_nonneg hlw hη
    have h3 := mul_le_mul_of_nonneg_right (hr.trans ha) hlη
    have ha0 : 0 ≤ a * (lw * η) := mul_nonneg (hrlo.le.trans (hr.trans ha)) hlη
    have e1 : η * (rlo * lw / 6) = rlo * (lw * η) / 6 := by ring
    have e2 : (a + lw * η / 6) ^ 2 - a ^ 2 = a * (lw * η) / 3 + (lw * η / 6) ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_right hr hlη
    rw [e1, e2]
    linarith [sq_nonneg (lw * η / 6)]
  have hc2 : ‖Ψ O r d η c‖ ^ 2 < (a + lw * η / 6) ^ 2 := by linarith
  have hlt : ‖Ψ O r d η c‖ < a + lw * η / 6 :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith [mul_nonneg hlw hη]) hc2
  have e : a + lw * η / 6 = r + l₂ * η - lw * η / 6 := by simp only [a]; ring
  rw [e] at hlt
  refine ⟨hlt, ?_⟩
  change 0 < xc r d η c ∧ ‖Ψ O r d η c‖ < r + l₂ * η
  exact ⟨ht, by linarith [mul_nonneg hlw hη]⟩

end Class

/-! ## 5. The overlap (part 2) -/

section Overlap

/-- The candidate indices of the boxes through a point `w` of height `x`: rows
`⌈4/(L x) − 16⌉₊ … + 32`, and in row `n` the lateral indices `⌈n w_i − 4⌉ … + 8`. -/
def ovlFinset (L x : ℝ) (w : E3) : Finset (ℕ × ℤ × ℤ) :=
  (Finset.Icc ⌈4 / (L * x) - 16⌉₊ (⌈4 / (L * x) - 16⌉₊ + 32)).biUnion fun n =>
    ({n} : Finset ℕ) ×ˢ (Finset.Icc ⌈(n : ℝ) * w 1 - 4⌉ (⌈(n : ℝ) * w 1 - 4⌉ + 8) ×ˢ
      Finset.Icc ⌈(n : ℝ) * w 2 - 4⌉ (⌈(n : ℝ) * w 2 - 4⌉ + 8))

/-- The overlap number of the grid: `33 · 9 · 9`. -/
def ovlNum : ℕ := 2673

theorem card_ovlFinset_le (L x : ℝ) (w : E3) : (ovlFinset L x w).card ≤ ovlNum := by
  unfold ovlFinset ovlNum
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ n ∈ Finset.Icc ⌈4 / (L * x) - 16⌉₊ (⌈4 / (L * x) - 16⌉₊ + 32),
      (({n} : Finset ℕ) ×ˢ (Finset.Icc ⌈(n : ℝ) * w 1 - 4⌉ (⌈(n : ℝ) * w 1 - 4⌉ + 8) ×ˢ
        Finset.Icc ⌈(n : ℝ) * w 2 - 4⌉ (⌈(n : ℝ) * w 2 - 4⌉ + 8))).card = 81 := by
    intro n _
    have h9 : ∀ a : ℤ, (a - 4 + 8 + 1 - (a - 4)).toNat = 9 := fun a => by omega
    simp [Finset.card_product, Int.card_Icc, h9]
  rw [Finset.sum_congr rfl this]
  simp [Nat.card_Icc]
  omega

/-- **The overlap**: every grid index `k` whose box `Φ_k(boxSet L)` contains `w` (with the box
scalar condition `4 t L ≤ 1`) lies in `ovlFinset L x_w w`. -/
theorem mem_ovlFinset (hs : 0 < s₀ r d η) {L : ℝ} (hL : 0 < L) {w Z : E3} {k : ℕ × ℤ × ℤ}
    (hk : 0 < k.1) (hsmall : 4 * rowT L k.1 * L ≤ 1) (hZ : Z ∈ boxSet L)
    (hwZ : polarBox r d η (ctrOf r d η L k) Z = w) :
    k ∈ ovlFinset L (xc r d η w) w := by
  obtain ⟨n, m₁, m₂⟩ := k
  simp only at hk hsmall
  set t := rowT L n
  set c := ctrOf r d η L (n, m₁, m₂)
  have ht : 0 < t := rowT_pos hL hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hk
  have hxc : xc r d η c = t := xc_ctrOf hs _ ht.le
  have hρ0 : ρc r d η c = s₀ r d η + t := ρc_ctrOf hs _ ht.le
  have htρ : xc r d η c < ρc r d η c := by rw [hxc, hρ0]; linarith
  have hρ := abs_ρc_polarBox_sub_le hs (hxc ▸ ht) htρ hL.le (hxc ▸ hsmall) hZ
  have hmem := MathlibExt.Analysis.Scattering.BendPositivity3D.xc_polarBox_mem hs (hxc ▸ ht)
    htρ hL.le (hxc ▸ hsmall) hZ
  rw [hwZ, hxc] at hmem
  rw [hwZ, hxc] at hρ
  set x := xc r d η w
  have hx : 0 < x := by linarith [hmem.1]
  have hxt : |x - t| ≤ 2 * (t ^ 2 * L) := by
    have : x - t = ρc r d η w - ρc r d η c := by rw [ρc_eq, ρc_eq, hxc]; ring
    rw [this]; exact hρ
  have hn_eq : (n : ℝ) = 4 / (L * t) := by simp only [t]; unfold rowT; field_simp
  -- row bound: |n − 4/(L x)| ≤ 16
  have hrow : |(n : ℝ) - 4 / (L * x)| ≤ 16 := by
    have e : (n : ℝ) - 4 / (L * x) = 4 / L * ((x - t) / (x * t)) := by
      rw [hn_eq]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / L), abs_div,
      abs_of_pos (by positivity : 0 < x * t)]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 4 / L * |x - t| ≤ 4 / L * (2 * (t ^ 2 * L)) :=
      mul_le_mul_of_nonneg_left hxt (by positivity)
    have e2 : 4 / L * (2 * (t ^ 2 * L)) = 8 * t * t := by field_simp; ring
    nlinarith [hmem.1]
  -- lateral bounds: |n w_i − m_i| ≤ 4
  have hlat : ∀ (i : Fin 3) (m : ℤ), i ≠ 0 → c i = (m : ℝ) / n →
      |(n : ℝ) * w i - m| ≤ 4 := by
    intro i m hi hci
    have hwi : w i = c i + t * Z i := by
      rw [← hwZ, MathlibExt.Analysis.Scattering.BendPositivity3D.polarBox_lat c Z i hi, hxc]
    rw [hwi, hci]
    have e : (n : ℝ) * ((m : ℝ) / n + t * Z i) - m = (n : ℝ) * t * Z i := by field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n * t)]
    have hnt : (n : ℝ) * t = 4 / L := by rw [hn_eq]; field_simp
    rw [hnt, mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 4 / L)]
    calc |Z i| ≤ L := hZ i
      _ = 4 / (4 / L) := by field_simp
  have h1 := hlat 1 m₁ (by decide) (ctrOf_one L _)
  have h2 := hlat 2 m₂ (by decide) (ctrOf_two L _)
  have hN0 : ⌈4 / (L * x) - 16⌉₊ ≤ n := Nat.ceil_le.2 (by linarith [(abs_le.1 hrow).1])
  have hN1 : n ≤ ⌈4 / (L * x) - 16⌉₊ + 32 := by
    have := Nat.le_ceil (4 / (L * x) - 16)
    have : (n : ℝ) ≤ (⌈4 / (L * x) - 16⌉₊ : ℝ) + 32 := by linarith [(abs_le.1 hrow).2]
    exact_mod_cast this
  have hM : ∀ (a : ℝ) (m : ℤ), |a - m| ≤ 4 → ⌈a - 4⌉ ≤ m ∧ m ≤ ⌈a - 4⌉ + 8 := by
    intro a m h
    refine ⟨Int.ceil_le.2 (by linarith [(abs_le.1 h).2]), ?_⟩
    have := Int.le_ceil (a - 4)
    have : (m : ℝ) ≤ (⌈a - 4⌉ : ℝ) + 8 := by linarith [(abs_le.1 h).1]
    exact_mod_cast this
  unfold ovlFinset
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_product, Finset.mem_singleton]
  exact ⟨n, ⟨hN0, hN1⟩, rfl, hM _ _ h1, hM _ _ h2⟩

end Overlap

end MathlibExt.Analysis.Scattering.PolarBoxCover3D
