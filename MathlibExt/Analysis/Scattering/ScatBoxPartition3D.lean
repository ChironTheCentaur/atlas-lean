/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# A box partition of unity at the scattering scale (tensor rigidity, rung 4a)

In model coordinates `z = (x, y₁, y₂)` with `x = z 0 > 0` the boundary defining function, the
scattering box at base `(x_j, y_j)` of size `r` is `|x - x_j| ≤ r x_j²`, `|y - y_j| ≤ r x_j`
(`scatBox`), and the scattering gradient is `(x_j² ∂ₓ, x_j ∂_{y₁}, x_j ∂_{y₂})` (`scatGrad`).

## Main result

`exists_scatBoxPartition`: there is an absolute `C` such that for `R ≥ 1` and `δ R ≤ 1/4` there are
countably many `C²` functions `φ_j` with
1. `∑ φ_j² = 1` on `0 < x < δ` (as a `HasSum`);
2. `tsupport φ_j` inside the box of size `2R` at `base j`;
3. every point in at most `64` boxes (`encard`, so the set is also finite; the proof gives `63`);
4. `‖scatGrad φ_j‖ ≤ C / R`;
5. each box inside the band `x_j / 2 ≤ x ≤ 2 x_j`.

Construction: `β(t) = sin(π/2 · ρ(t+1)) cos(π/2 · ρ(t))` (`ρ` the smooth transition) has
`∑_m β(t - m)² = 1`; take `φ_j(z) = β(1/(L x) - k) β(y₁/w - m₁) β(y₂/w - m₂)` with `L = 4R/3`,
`k = n + 3`, `x_k = 1/(L k)`, `w = 2R x_k`.

`not_encard_boxes_le_eight` is the control: at `R = 1` the point `(1/4, 0, 0)` is in nine boxes.

## Deviations from the dispatch

* The gradient constant is `C = (7/3) sup |β'|`, an absolute constant, not the dispatch's `8`
  (Mathlib gives no explicit bound for the derivative of the smooth transition).
* The statement is in model coordinates (`x = z 0`, frame `(x²∂ₓ, x∂_y)`), not over an abstract
  `ScatChart`; a chart's version is the composition `φ_j ∘ κ`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open Set Real

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ScatBoxPartition3D

/-! ## The one-dimensional bump -/

/-- `β t = sin (π/2 · ρ (t + 1)) · cos (π/2 · ρ t)`, `ρ` the smooth transition. -/
def bump (t : ℝ) : ℝ :=
  Real.sin (π / 2 * smoothTransition (t + 1)) * Real.cos (π / 2 * smoothTransition t)

theorem contDiff_bump {n : ℕ∞} : ContDiff ℝ n bump :=
  ((Real.contDiff_sin.comp (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul smoothTransition.contDiff))

theorem bump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  rcases le_abs'.1 ht with h | h
  · simp [bump, smoothTransition.zero_of_nonpos (show t + 1 ≤ 0 by linarith)]
  · simp [bump, smoothTransition.one_of_one_le h]

theorem abs_bump_le (t : ℝ) : |bump t| ≤ 1 := by
  rw [bump, abs_mul]
  calc |Real.sin _| * |Real.cos _| ≤ 1 * 1 :=
        mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On `[0, 1]` the two bumps that meet are `cos θ` and `sin θ`. -/
theorem bump_sq_add_bump_sq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    bump u ^ 2 + bump (u - 1) ^ 2 = 1 := by
  have e1 : bump u = Real.cos (π / 2 * smoothTransition u) := by
    simp [bump, smoothTransition.one_of_one_le (show 1 ≤ u + 1 by linarith)]
  have e2 : bump (u - 1) = Real.sin (π / 2 * smoothTransition u) := by
    simp [bump, smoothTransition.zero_of_nonpos (show u - 1 ≤ 0 by linarith)]
  rw [e1, e2, add_comm]; exact sin_sq_add_cos_sq _

/-- **The bumps square-sum to one** along the integer translates. -/
theorem hasSum_bump_sq (t : ℝ) : HasSum (fun m : ℤ => bump (t - m) ^ 2) 1 := by
  set n := ⌊t⌋ with hn
  have hu0 : 0 ≤ t - n := by rw [hn]; linarith [Int.floor_le t]
  have hu1 : t - n < 1 := by rw [hn]; linarith [Int.lt_floor_add_one t]
  have hz : ∀ m ∉ ({n, n + 1} : Finset ℤ), bump (t - m) ^ 2 = 0 := fun m hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [bump_eq_zero, zero_pow two_ne_zero]
    rcases lt_or_gt_of_ne hm.1 with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (n : ℝ) + 2 ≤ m := by
        have : n + 2 ≤ m := by
          rcases lt_or_gt_of_ne hm.2 with h' | h' <;> omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith
  have : HasSum (fun m : ℤ => bump (t - m) ^ 2)
      (∑ m ∈ ({n, n + 1} : Finset ℤ), bump (t - m) ^ 2) := hasSum_sum_of_ne_finset_zero hz
  rw [Finset.sum_pair (by omega), Int.cast_add, Int.cast_one, show t - (n + 1) = t - n - 1 by ring,
    bump_sq_add_bump_sq hu0 hu1.le] at this
  exact this

theorem hasCompactSupport_bump : HasCompactSupport bump :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht => bump_eq_zero (by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)

/-- `|β'|` is bounded. -/
theorem exists_deriv_bump_le : ∃ C, 0 < C ∧ ∀ t, |deriv bump t| ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((contDiff_bump (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
      hasCompactSupport_bump.deriv
  exact ⟨max C 1, by positivity, fun t => (hC t).trans (le_max_left _ _)⟩

theorem bump_sub_eq_zero {t : ℝ} {m : ℤ} (hm : m ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) :
    bump (t - m) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  apply bump_eq_zero
  rcases lt_or_gt_of_ne hm.1 with h | h
  · have : (m : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith [Int.floor_le t])]; linarith [Int.floor_le t]
  · have : (⌊t⌋ : ℝ) + 2 ≤ m := by
      have : ⌊t⌋ + 2 ≤ m := by rcases lt_or_gt_of_ne hm.2 with h' | h' <;> omega
      exact_mod_cast this
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one t])]; linarith [Int.lt_floor_add_one t]

theorem sum_bump_sq (t : ℝ) :
    ∑ m ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), bump (t - m) ^ 2 = 1 := by
  have h := (hasSum_bump_sq t).unique (hasSum_sum_of_ne_finset_zero fun m hm => by
    rw [bump_sub_eq_zero hm, zero_pow two_ne_zero])
  exact h.symm

theorem card_Icc_ceil_floor_le (a w : ℝ) (hw : 0 ≤ w) :
    ((Finset.Icc ⌈a⌉ ⌊a + w⌋).card : ℝ) ≤ w + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt (⌊a + w⌋ + 1 - ⌈a⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]; simp; linarith
  · have e : ((⌊a + w⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊a + w⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    rw [e]; push_cast
    linarith [Int.floor_le (a + w), Int.le_ceil a]

/-! ## The boxes and the scattering gradient -/

/-- The scattering box at base `b = (x_j, y_j)` of size `r`:
`|x - x_j| ≤ r x_j²`, `|y - y_j| ≤ r x_j`. -/
def scatBox (b : ℝ × (Fin 2 → ℝ)) (r : ℝ) : Set E3 :=
  {z | |z 0 - b.1| ≤ r * b.1 ^ 2 ∧ |z 1 - b.2 0| ≤ r * b.1 ∧ |z 2 - b.2 1| ≤ r * b.1}

theorem isClosed_scatBox (b : ℝ × (Fin 2 → ℝ)) (r : ℝ) : IsClosed (scatBox b r) := by
  have h : ∀ i : Fin 3, Continuous fun z : E3 => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous
  simp only [scatBox, Set.ofPred_and]
  exact (isClosed_le ((h 0).sub continuous_const).abs continuous_const).inter
    ((isClosed_le ((h 1).sub continuous_const).abs continuous_const).inter
      (isClosed_le ((h 2).sub continuous_const).abs continuous_const))

/-- The gradient in the box coordinates `X = (x - x_j)/x_j²`, `Y = (y - y_j)/x_j`:
`(x_j² ∂ₓ f, x_j ∂_{y₁} f, x_j ∂_{y₂} f)`. -/
def scatGrad (b : ℝ × (Fin 2 → ℝ)) (f : E3 → ℝ) (z : E3) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![b.1 ^ 2 * fderiv ℝ f z (EuclideanSpace.single 0 1),
      b.1 * fderiv ℝ f z (EuclideanSpace.single 1 1),
      b.1 * fderiv ℝ f z (EuclideanSpace.single 2 1)]

theorem norm_scatGrad_le (b : ℝ × (Fin 2 → ℝ)) (f : E3 → ℝ) (z : E3) :
    ‖scatGrad b f z‖ ≤ |b.1 ^ 2 * fderiv ℝ f z (EuclideanSpace.single 0 1)| +
      |b.1 * fderiv ℝ f z (EuclideanSpace.single 1 1)| +
      |b.1 * fderiv ℝ f z (EuclideanSpace.single 2 1)| := by
  set v := scatGrad b f z
  have hv : ‖v‖ ≤ ∑ i, ‖v i‖ := by
    rw [EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    calc ∑ i, ‖v i‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
      _ = _ := rfl
  refine hv.trans (le_of_eq ?_)
  simp [v, scatGrad, Fin.sum_univ_three, Real.norm_eq_abs]


theorem deriv_bump_eq_zero {t : ℝ} (ht : 1 < |t|) : deriv bump t = 0 := by
  have h : bump =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
    exact bump_eq_zero hs.le
  rw [h.deriv_eq, deriv_const]

/-! ## The one-dimensional factors -/

/-- The factor in the normal variable: `s ↦ β (1/(L s) - k)`. -/
def xf (L k s : ℝ) : ℝ := bump (1 / (L * s) - k)

/-- The factor in a tangential variable: `y ↦ β (y / w - m)`. -/
def yf (w m y : ℝ) : ℝ := bump (y / w - m)

theorem xf_eq_zero_of_lt {L k s : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (hs : s < 1 / (L * (k + 1))) :
    xf L k s = 0 := by
  apply bump_eq_zero
  rcases le_or_gt s 0 with h | h
  · have : 1 / (L * s) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hL.le h)
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : k + 1 < 1 / (L * s) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hs
      nlinarith
    rw [abs_of_pos (by linarith)]; linarith

theorem xf_ne_zero {L k s : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (h : xf L k s ≠ 0) :
    0 < s ∧ 1 / (L * (k + 1)) < s ∧ s < 1 / (L * (k - 1)) := by
  have ha : |1 / (L * s) - k| < 1 := by
    by_contra hc; exact h (bump_eq_zero (not_lt.1 hc))
  have h1 := (abs_lt.1 ha).1
  have h2 := (abs_lt.1 ha).2
  have hs : 0 < s := by
    by_contra hc
    have : 1 / (L * s) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hL.le (not_lt.1 hc))
    linarith
  refine ⟨hs, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have : 1 / (L * s) < k + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  · rw [lt_div_iff₀ (by nlinarith)]
    have : k - 1 < 1 / (L * s) := by linarith
    rw [lt_div_iff₀ (by positivity)] at this
    linarith

theorem xf_eventually_zero {L k s : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (hs : s < 1 / (L * (k + 1))) :
    xf L k =ᶠ[nhds s] fun _ => (0 : ℝ) := by
  filter_upwards [Iio_mem_nhds hs] with t ht using xf_eq_zero_of_lt hL hk ht

theorem contDiff_xf {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) : ContDiff ℝ 2 (xf L k) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s (1 / (L * (k + 1))) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (xf_eventually_zero hL hk h)
  · have hs : 0 < s := lt_of_lt_of_le (by positivity) h
    have : ContDiffAt ℝ 2 (fun s : ℝ => 1 / (L * s) - k) s :=
      ((contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
        (by positivity))).sub contDiffAt_const
    exact contDiff_bump.contDiffAt.comp s this

theorem contDiff_yf {w m : ℝ} : ContDiff ℝ 2 (yf w m) :=
  contDiff_bump.comp ((contDiff_id.div_const w).sub contDiff_const)

theorem abs_xf_le (L k s : ℝ) : |xf L k s| ≤ 1 := abs_bump_le _

theorem abs_yf_le (w m y : ℝ) : |yf w m y| ≤ 1 := abs_bump_le _

theorem yf_ne_zero {w m y : ℝ} (hw : 0 < w) (h : yf w m y ≠ 0) : |y - m * w| < w := by
  have ha : |y / w - m| < 1 := by
    by_contra hc; exact h (bump_eq_zero (not_lt.1 hc))
  have : y / w - m = (y - m * w) / w := by field_simp
  rw [this, abs_div, abs_of_pos hw, div_lt_one hw] at ha
  exact ha

theorem deriv_yf (w m y : ℝ) : deriv (yf w m) y = deriv bump (y / w - m) * (1 / w) := by
  have h1 : HasDerivAt (fun y : ℝ => y / w - m) (1 / w) y := by
    simpa using ((hasDerivAt_id y).div_const w).sub_const m
  have h2 := (contDiff_bump (n := 1).differentiable one_ne_zero (y / w - m)).hasDerivAt
  exact (h2.comp y h1).deriv

theorem abs_deriv_yf_le {w C : ℝ} (hw : 0 < w) (hC : ∀ t, |deriv bump t| ≤ C) (m y : ℝ) :
    |deriv (yf w m) y| ≤ C / w := by
  rw [deriv_yf, abs_mul, abs_of_pos (by positivity : 0 < 1 / w), mul_one_div]
  exact div_le_div_of_nonneg_right (hC _) hw.le

theorem abs_deriv_xf_le {L k C : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (hC : ∀ t, |deriv bump t| ≤ C)
    (hC0 : 0 ≤ C) (s : ℝ) :
    (1 / (L * k)) ^ 2 * |deriv (xf L k) s| ≤ 16 / 9 * C / L := by
  rcases lt_or_ge s (1 / (L * (k + 1))) with h | h
  · rw [(xf_eventually_zero hL hk h).deriv_eq, deriv_const, abs_zero, mul_zero]; positivity
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h
  have h1 : HasDerivAt (fun s : ℝ => 1 / (L * s) - k) (-(1 / (L * s ^ 2))) s := by
    have := ((hasDerivAt_id s).const_mul L).inv (by positivity : L * s ≠ 0)
    have e : (fun s : ℝ => 1 / (L * s) - k) = fun s => (L * id s)⁻¹ - k := by
      funext t; simp [one_div]
    rw [e]; convert this.sub_const k using 1; simp only [id]; field_simp
  have h2 := (contDiff_bump (n := 1).differentiable one_ne_zero (1 / (L * s) - k)).hasDerivAt
  have hd : deriv (xf L k) s = deriv bump (1 / (L * s) - k) * -(1 / (L * s ^ 2)) :=
    (h2.comp s h1).deriv
  rw [hd]
  rcases lt_or_ge 1 |1 / (L * s) - k| with ha | ha
  · rw [deriv_bump_eq_zero ha, zero_mul, abs_zero, mul_zero]; positivity
  have hv : 1 / (L * s) ≤ k + 1 := by linarith [(abs_le.1 ha).2]
  have hsq : 1 / (L * s ^ 2) = L * (1 / (L * s)) ^ 2 := by field_simp
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (L * s ^ 2)), hsq]
  have hv0 : 0 < 1 / (L * s) := by positivity
  have hk0 : 0 < k := by linarith
  calc (1 / (L * k)) ^ 2 * (|deriv bump (1 / (L * s) - k)| * (L * (1 / (L * s)) ^ 2))
      ≤ (1 / (L * k)) ^ 2 * (C * (L * (k + 1) ^ 2)) := by
        gcongr
        · exact hC _
    _ = (k + 1) ^ 2 / k ^ 2 * C / L := by field_simp
    _ ≤ 16 / 9 * C / L := by
        have hq : (k + 1) ^ 2 / k ^ 2 ≤ 16 / 9 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hC0) hL.le


/-! ## Products of one-dimensional factors -/

theorem fderiv_prod3_single {A B C : ℝ → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (z : E3) :
    fderiv ℝ (fun z : E3 => A (z 0) * B (z 1) * C (z 2)) z (EuclideanSpace.single 0 1) =
        deriv A (z 0) * B (z 1) * C (z 2) ∧
      fderiv ℝ (fun z : E3 => A (z 0) * B (z 1) * C (z 2)) z (EuclideanSpace.single 1 1) =
        A (z 0) * deriv B (z 1) * C (z 2) ∧
      fderiv ℝ (fun z : E3 => A (z 0) * B (z 1) * C (z 2)) z (EuclideanSpace.single 2 1) =
        A (z 0) * B (z 1) * deriv C (z 2) := by
  have h : ∀ (D : ℝ → ℝ) (_ : Differentiable ℝ D) (i : Fin 3),
      HasFDerivAt (fun z : E3 => D (z i)) (deriv D (z i) • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    fun D hD i => (hD (z i)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hF : HasFDerivAt (fun z : E3 => A (z 0) * B (z 1) * C (z 2)) _ z :=
    ((h A hA 0).mul (h B hB 1)).mul (h C hC 2)
  rw [hF.fderiv]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring


/-! ## One box function

Parameters: `L > 0` (normal scale), `k ≥ 3` (normal index), `m₁ m₂ : ℤ` (tangential indices).
The base point is `x_k = 1/(L k)`, the tangential spacing `w = (3L/2) x_k`, and the box size
`3L/2`. With `L = 4R/3` the box size is `2R`. -/

/-- The base height `x_k = 1/(L k)`. -/
def xk (L k : ℝ) : ℝ := 1 / (L * k)

/-- The tangential spacing `w = (3L/2) x_k`. -/
def wk (L k : ℝ) : ℝ := 3 * L / 2 * xk L k

/-- The base point `(x_k, (m₁ w, m₂ w))`. -/
def boxBase (L k : ℝ) (m₁ m₂ : ℤ) : ℝ × (Fin 2 → ℝ) := (xk L k, ![m₁ * wk L k, m₂ * wk L k])

/-- The box function `β(1/(L z₀) - k) β(z₁/w - m₁) β(z₂/w - m₂)`. -/
def boxFun (L k : ℝ) (m₁ m₂ : ℤ) (z : E3) : ℝ :=
  xf L k (z 0) * yf (wk L k) m₁ (z 1) * yf (wk L k) m₂ (z 2)

theorem xk_pos {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) : 0 < xk L k := by
  unfold xk; have : 0 < k := by linarith
  positivity

theorem wk_pos {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) : 0 < wk L k := by
  unfold wk; have := xk_pos hL hk; positivity

/-- `(3L/2) x_k² = (3/(2k)) x_k ≤ x_k / 2`. -/
theorem box_half_width_le {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) :
    3 * L / 2 * xk L k ^ 2 ≤ xk L k / 2 := by
  have hx := xk_pos hL hk
  have e : 3 * L / 2 * xk L k ^ 2 = 3 / (2 * k) * xk L k := by
    unfold xk; have : 0 < k := by linarith
    field_simp
  rw [e]
  have : 3 / (2 * k) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  nlinarith

theorem contDiff_boxFun {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (m₁ m₂ : ℤ) :
    ContDiff ℝ 2 (boxFun L k m₁ m₂) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ 2 fun z : E3 => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  exact (((contDiff_xf hL hk).comp (hp 0)).mul (contDiff_yf.comp (hp 1))).mul
    (contDiff_yf.comp (hp 2))

theorem support_boxFun_subset {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (m₁ m₂ : ℤ) :
    Function.support (boxFun L k m₁ m₂) ⊆ scatBox (boxBase L k m₁ m₂) (3 * L / 2) := by
  intro z hz
  simp only [Function.mem_support, boxFun, mul_ne_zero_iff] at hz
  obtain ⟨⟨h0, h1⟩, h2⟩ := hz
  obtain ⟨-, hlo, hhi⟩ := xf_ne_zero hL hk h0
  have hw := wk_pos hL hk
  have hk0 : 0 < k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [boxBase]
    have e : 3 * L / 2 * xk L k ^ 2 = 3 / (2 * L * k ^ 2) := by unfold xk; field_simp
    rw [e, abs_le]
    have hk1 : 0 < k - 1 := by linarith
    have a1 : 1 / (L * (k - 1)) - 1 / (L * k) ≤ 3 / (2 * L * k ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) hk0.le) (sub_nonneg.2 hk)]
    have a2 : 1 / (L * k) - 1 / (L * (k + 1)) ≤ 3 / (2 * L * k ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) hk0.le) hk0.le, sq_nonneg L,
        mul_pos (mul_pos hL hL) hk0]
    unfold xk; constructor <;> linarith
  · have := yf_ne_zero hw h1
    simpa [boxBase, wk] using this.le
  · have := yf_ne_zero hw h2
    simpa [boxBase, wk] using this.le

theorem tsupport_boxFun_subset {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (m₁ m₂ : ℤ) :
    tsupport (boxFun L k m₁ m₂) ⊆ scatBox (boxBase L k m₁ m₂) (3 * L / 2) :=
  closure_minimal (support_boxFun_subset hL hk m₁ m₂) (isClosed_scatBox _ _)

theorem scatBox_subset_band {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) (m₁ m₂ : ℤ) {z : E3}
    (hz : z ∈ scatBox (boxBase L k m₁ m₂) (3 * L / 2)) :
    xk L k / 2 ≤ z 0 ∧ z 0 ≤ 2 * xk L k := by
  have h := (abs_le.1 hz.1)
  have hb := box_half_width_le hL hk
  have hx := xk_pos hL hk
  simp only [boxBase] at h
  constructor <;> linarith [h.1, h.2]


theorem norm_scatGrad_boxFun_le {L k C : ℝ} (hL : 0 < L) (hk : 3 ≤ k)
    (hC : ∀ t, |deriv bump t| ≤ C) (m₁ m₂ : ℤ) (z : E3) :
    ‖scatGrad (boxBase L k m₁ m₂) (boxFun L k m₁ m₂) z‖ ≤ 28 / 9 * C / L := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hA := (contDiff_xf hL hk).differentiable two_ne_zero
  have hB : ∀ m : ℤ, Differentiable ℝ (yf (wk L k) m) := fun m =>
    contDiff_yf.differentiable two_ne_zero
  obtain ⟨e0, e1, e2⟩ := fderiv_prod3_single hA (hB m₁) (hB m₂) z
  have hF : boxFun L k m₁ m₂ = fun z : E3 => xf L k (z 0) * yf (wk L k) m₁ (z 1) *
      yf (wk L k) m₂ (z 2) := rfl
  refine (norm_scatGrad_le _ _ _).trans ?_
  rw [hF, e0, e1, e2]
  simp only [boxBase]
  have hx := xk_pos hL hk
  have hw := wk_pos hL hk
  have hX := abs_deriv_xf_le hL hk hC hC0 (z 0)
  have hY : ∀ (m : ℤ) (y : ℝ), xk L k * |deriv (yf (wk L k) m) y| ≤ 2 / 3 * C / L := by
    intro m y
    calc xk L k * |deriv (yf (wk L k) m) y| ≤ xk L k * (C / wk L k) :=
          mul_le_mul_of_nonneg_left (abs_deriv_yf_le hw hC m y) hx.le
      _ = 2 / 3 * C / L := by unfold wk; field_simp
  have b0 := abs_xf_le L k (z 0)
  have b1 := abs_yf_le (wk L k) m₁ (z 1)
  have b2 := abs_yf_le (wk L k) m₂ (z 2)
  simp only [abs_mul, abs_of_pos hx, abs_pow]
  have t0 : xk L k ^ 2 * (|deriv (xf L k) (z 0)| * |yf (wk L k) m₁ (z 1)| *
      |yf (wk L k) m₂ (z 2)|) ≤ 16 / 9 * C / L := by
    refine le_trans ?_ hX
    unfold xk at *
    have : |yf (wk L k) m₁ (z 1)| * |yf (wk L k) m₂ (z 2)| ≤ 1 :=
      (mul_le_mul b1 b2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hd := abs_nonneg (deriv (xf L k) (z 0))
    rw [mul_assoc |deriv _ _|]
    gcongr
    nlinarith
  have t1 : xk L k * (|xf L k (z 0)| * |deriv (yf (wk L k) m₁) (z 1)| *
      |yf (wk L k) m₂ (z 2)|) ≤ 2 / 3 * C / L := by
    refine le_trans ?_ (hY m₁ (z 1))
    have hd := abs_nonneg (deriv (yf (wk L k) m₁) (z 1))
    gcongr
    nlinarith [abs_nonneg (xf L k (z 0)), abs_nonneg (yf (wk L k) m₂ (z 2)),
      mul_le_mul b0 b2 (abs_nonneg _) zero_le_one]
  have t2 : xk L k * (|xf L k (z 0)| * |yf (wk L k) m₁ (z 1)| *
      |deriv (yf (wk L k) m₂) (z 2)|) ≤ 2 / 3 * C / L := by
    refine le_trans ?_ (hY m₂ (z 2))
    have hd := abs_nonneg (deriv (yf (wk L k) m₂) (z 2))
    gcongr
    nlinarith [abs_nonneg (xf L k (z 0)), abs_nonneg (yf (wk L k) m₁ (z 1)),
      mul_le_mul b0 b1 (abs_nonneg _) zero_le_one]
  have : 16 / 9 * C / L + 2 / 3 * C / L + 2 / 3 * C / L = 28 / 9 * C / L := by ring
  linarith


/-- A point of a box pins the indices: `|1/(L z₀) - k| ≤ 3` and `|z_i / w - m_i| ≤ 1`. -/
theorem index_near_of_mem_box {L k : ℝ} (hL : 0 < L) (hk : 3 ≤ k) {m₁ m₂ : ℤ} {z : E3}
    (hz : z ∈ scatBox (boxBase L k m₁ m₂) (3 * L / 2)) :
    |1 / (L * z 0) - k| ≤ 3 ∧ |z 1 / wk L k - m₁| ≤ 1 ∧ |z 2 / wk L k - m₂| ≤ 1 := by
  have hx := xk_pos hL hk
  have hw := wk_pos hL hk
  have hk0 : 0 < k := by linarith
  obtain ⟨hb, -⟩ := scatBox_subset_band hL hk m₁ m₂ hz
  have hz0 : 0 < z 0 := by linarith
  obtain ⟨h0, h1, h2⟩ := hz
  simp only [boxBase] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · have e : 1 / (L * z 0) - k = (xk L k - z 0) / (L * z 0 * xk L k) := by
      unfold xk; field_simp
    have e2 : 3 * L / 2 * xk L k ^ 2 = 3 / (2 * k) * xk L k := by unfold xk; field_simp
    have hLx : L * xk L k = 1 / k := by unfold xk; field_simp
    have hp : 0 < L * z 0 * xk L k := mul_pos (mul_pos hL hz0) hx
    rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_sub_comm]
    rw [e2] at h0
    calc |z 0 - xk L k| ≤ 3 / (2 * k) * xk L k := h0
      _ = 3 * (L * (xk L k / 2) * xk L k) := by
          have : 3 / (2 * k) = 3 / 2 * (L * xk L k) := by rw [hLx]; field_simp
          rw [this]; ring
      _ ≤ 3 * (L * z 0 * xk L k) := by gcongr
  · have e : z 1 / wk L k - m₁ = (z 1 - m₁ * wk L k) / wk L k := by field_simp
    rw [e, abs_div, abs_of_pos hw, div_le_one hw]
    simpa [wk] using h1
  · have e : z 2 / wk L k - m₂ = (z 2 - m₂ * wk L k) / wk L k := by field_simp
    rw [e, abs_div, abs_of_pos hw, div_le_one hw]
    simpa [wk] using h2

/-! ## The family -/

/-- The index set: `j = (n, m₁, m₂)`, normal index `k = n + 3`. -/
abbrev Idx := ℕ × ℤ × ℤ

/-- The base of box `j` at normal scale `L`. -/
def baseOf (L : ℝ) (j : Idx) : ℝ × (Fin 2 → ℝ) := boxBase L ((j.1 : ℝ) + 3) j.2.1 j.2.2

/-- The function of box `j` at normal scale `L`. -/
def phiOf (L : ℝ) (j : Idx) : E3 → ℝ := boxFun L ((j.1 : ℝ) + 3) j.2.1 j.2.2

theorem three_le_idx (j : Idx) : (3 : ℝ) ≤ (j.1 : ℝ) + 3 := by
  have := Nat.cast_nonneg (α := ℝ) j.1; linarith

/-- **Bounded overlap**: a point lies in at most `63` boxes. -/
theorem encard_boxes_le {L : ℝ} (hL : 0 < L) (z : E3) :
    {j : Idx | z ∈ scatBox (baseOf L j) (3 * L / 2)}.encard ≤ 63 := by
  set A := {j : Idx | z ∈ scatBox (baseOf L j) (3 * L / 2)}
  set v := 1 / (L * z 0)
  let M : ℤ → Finset (ℤ × ℤ) := fun K =>
    Finset.Icc ⌈z 1 / wk L K - 1⌉ ⌊z 1 / wk L K - 1 + 2⌋ ×ˢ
      Finset.Icc ⌈z 2 / wk L K - 1⌉ ⌊z 2 / wk L K - 1 + 2⌋
  let S : Finset (ℤ × ℤ × ℤ) :=
    (Finset.Icc ⌈v - 3⌉ ⌊v - 3 + 6⌋).biUnion fun K => {K} ×ˢ M K
  let e : Idx → ℤ × ℤ × ℤ := fun j => ((j.1 : ℤ) + 3, j.2.1, j.2.2)
  have he : Function.Injective e := by
    intro a b h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (Prod.ext h.2.1 h.2.2)
  have hmaps : e '' A ⊆ (S : Set (ℤ × ℤ × ℤ)) := by
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨h0, h1, h2⟩ := index_near_of_mem_box hL (three_le_idx j) hj
    have hc : (((j.1 : ℤ) + 3 : ℤ) : ℝ) = (j.1 : ℝ) + 3 := by push_cast; ring
    change |v - _| ≤ 3 at h0
    simp only [S, M, e, Finset.coe_biUnion, Finset.coe_Icc, Set.mem_iUnion, Finset.coe_product,
      Finset.coe_singleton, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc, exists_prop]
    refine ⟨(j.1 : ℤ) + 3, ⟨?_, ?_⟩, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Int.ceil_le, hc]; linarith [(abs_le.1 h0).2]
    · rw [Int.le_floor, hc]; linarith [(abs_le.1 h0).1]
    · rw [Int.ceil_le, hc]; linarith [(abs_le.1 h1).2]
    · rw [Int.le_floor, hc]; linarith [(abs_le.1 h1).1]
    · rw [Int.ceil_le, hc]; linarith [(abs_le.1 h2).2]
    · rw [Int.le_floor, hc]; linarith [(abs_le.1 h2).1]
  have hM : ∀ K, (M K).card ≤ 9 := by
    intro K
    simp only [M, Finset.card_product]
    have a := card_Icc_ceil_floor_le (z 1 / wk L K - 1) 2 (by norm_num)
    have b := card_Icc_ceil_floor_le (z 2 / wk L K - 1) 2 (by norm_num)
    have a' : (Finset.Icc ⌈z 1 / wk L K - 1⌉ ⌊z 1 / wk L K - 1 + 2⌋).card ≤ 3 := by
      have : ((Finset.Icc ⌈z 1 / wk L K - 1⌉ ⌊z 1 / wk L K - 1 + 2⌋).card : ℝ) ≤ 3 := by
        linarith
      exact_mod_cast this
    have b' : (Finset.Icc ⌈z 2 / wk L K - 1⌉ ⌊z 2 / wk L K - 1 + 2⌋).card ≤ 3 := by
      have : ((Finset.Icc ⌈z 2 / wk L K - 1⌉ ⌊z 2 / wk L K - 1 + 2⌋).card : ℝ) ≤ 3 := by
        linarith
      exact_mod_cast this
    exact (Nat.mul_le_mul a' b').trans (by norm_num)
  have hS : S.card ≤ 63 := by
    have k7 : (Finset.Icc ⌈v - 3⌉ ⌊v - 3 + 6⌋).card ≤ 7 := by
      have := card_Icc_ceil_floor_le (v - 3) 6 (by norm_num)
      have : ((Finset.Icc ⌈v - 3⌉ ⌊v - 3 + 6⌋).card : ℝ) ≤ 7 := by linarith
      exact_mod_cast this
    calc S.card ≤ ∑ K ∈ Finset.Icc ⌈v - 3⌉ ⌊v - 3 + 6⌋, ({K} ×ˢ M K).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ K ∈ Finset.Icc ⌈v - 3⌉ ⌊v - 3 + 6⌋, 9 := by
          gcongr with K
          rw [Finset.card_product, Finset.card_singleton, one_mul]; exact hM K
      _ ≤ 63 := by rw [Finset.sum_const, smul_eq_mul]; omega
  calc A.encard = (e '' A).encard := (he.injOn.encard_image).symm
    _ ≤ (S : Set (ℤ × ℤ × ℤ)).encard := Set.encard_le_encard hmaps
    _ = S.card := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ 63 := by exact_mod_cast hS


theorem hasSum_yf_sq (w y : ℝ) : HasSum (fun m : ℤ => yf w m y ^ 2) 1 :=
  hasSum_bump_sq (y / w)

theorem hasSum_yf_sq_mul (w a b : ℝ) :
    HasSum (fun m : ℤ × ℤ => yf w m.1 a ^ 2 * yf w m.2 b ^ 2) 1 := by
  have hn : ∀ y, Summable fun m : ℤ => ‖yf w m y ^ 2‖ := fun y =>
    (hasSum_yf_sq w y).summable.congr fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := HasSum.mul (f := fun m : ℤ => yf w m a ^ 2) (g := fun m : ℤ => yf w m b ^ 2)
    (hasSum_yf_sq w a) (hasSum_yf_sq w b) (summable_mul_of_summable_norm (hn a) (hn b))
  rw [mul_one] at h
  exact h

theorem finite_support_phiOf {L : ℝ} (hL : 0 < L) (z : E3) :
    (Function.support fun j : Idx => phiOf L j z ^ 2).Finite := by
  refine Set.Finite.subset (Set.finite_of_encard_le_coe (encard_boxes_le hL z)) ?_
  intro j hj
  have : phiOf L j z ≠ 0 := fun h => hj (by simp [h])
  exact tsupport_boxFun_subset hL (three_le_idx j) _ _
    (subset_tsupport _ (Function.mem_support.2 this))

/-- **The squares sum to one** where `1/(L z₀) ≥ 3`, that is on `0 < z₀ ≤ 1/(3L)`. -/
theorem hasSum_phiOf_sq {L : ℝ} (hL : 0 < L) {z : E3}
    (hv : 3 ≤ 1 / (L * z 0)) : HasSum (fun j : Idx => phiOf L j z ^ 2) 1 := by
  set v := 1 / (L * z 0)
  have hfin := finite_support_phiOf hL z
  have hS : HasSum (fun j : Idx => phiOf L j z ^ 2) (∑' j, phiOf L j z ^ 2) :=
    (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) (fun j hj => by
      simpa using hj)).summable.hasSum
  have hyy := fun w : ℝ => hasSum_yf_sq_mul w (z 1) (z 2)
  have hfib : ∀ n : ℕ, HasSum (fun m : ℤ × ℤ => phiOf L (n, m) z ^ 2)
      (xf L ((n : ℝ) + 3) (z 0) ^ 2) := by
    intro n
    have := (hyy (wk L ((n : ℝ) + 3))).mul_left (xf L ((n : ℝ) + 3) (z 0) ^ 2)
    simp only [mul_one] at this
    convert this using 2 with m
    simp only [phiOf, boxFun]; ring
  -- the normal sum
  have hx : HasSum (fun n : ℕ => xf L ((n : ℝ) + 3) (z 0) ^ 2) 1 := by
    have h := hasSum_bump_sq v
    let g : ℕ → ℤ := fun n => (n : ℤ) + 3
    have hg : Function.Injective g := fun a b h => by simp only [g] at h; omega
    have hz' : ∀ m : ℤ, m ∉ Set.range g → bump (v - m) ^ 2 = 0 := by
      intro m hm
      have hm2 : m ≤ 2 := by
        by_contra hc
        exact hm ⟨(m - 3).toNat, by simp only [g]; omega⟩
      have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      rw [bump_eq_zero (by rw [abs_of_pos (by linarith)]; linarith), zero_pow two_ne_zero]
    have := (hg.hasSum_iff hz').2 h
    convert this using 2 with n
    simp [xf, g, v]
  have := hS.prod_fiberwise hfib
  rw [this.unique hx] at hS
  exact hS


/-! ## The partition at scale `R` -/

/-- **Rung 4a.** For `R ≥ 1` and `δ R ≤ 1/4` there is a countable family of `C²` functions whose
squares sum to `1` on the slab `0 < z₀ < δ`, each supported in a scattering box of size `2R`, at
most `63 ≤ 64` boxes meeting at any point, scaled gradients `≤ C/R` with `C` absolute, and each box
inside the band `x_j/2 ≤ z₀ ≤ 2 x_j`. -/
theorem exists_scatBoxPartition : ∃ Cg : ℝ, 0 < Cg ∧ ∀ R δ : ℝ, 1 ≤ R → δ * R ≤ 1 / 4 →
    ∃ (ι : Type) (_ : Countable ι) (base : ι → ℝ × (Fin 2 → ℝ)) (φ : ι → E3 → ℝ),
      (∀ j, ContDiff ℝ 2 (φ j)) ∧
      (∀ z : E3, 0 < z 0 → z 0 < δ → HasSum (fun j => φ j z ^ 2) 1) ∧
      (∀ j, tsupport (φ j) ⊆ scatBox (base j) (2 * R)) ∧
      (∀ z : E3, {j | z ∈ scatBox (base j) (2 * R)}.encard ≤ 64) ∧
      (∀ j z, ‖scatGrad (base j) (φ j) z‖ ≤ Cg / R) ∧
      (∀ j, 0 < (base j).1) ∧
      (∀ j, ∀ z ∈ scatBox (base j) (2 * R), (base j).1 / 2 ≤ z 0 ∧ z 0 ≤ 2 * (base j).1) := by
  obtain ⟨Cb, hCb, hC⟩ := exists_deriv_bump_le
  refine ⟨7 / 3 * Cb, by positivity, fun R δ hR hδ => ?_⟩
  set L := 4 * R / 3 with hLdef
  have hL : 0 < L := by positivity
  have h2R : 2 * R = 3 * L / 2 := by rw [hLdef]; ring
  refine ⟨Idx, inferInstance, baseOf L, phiOf L, fun j => contDiff_boxFun hL (three_le_idx j) _ _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hzδ
    apply hasSum_phiOf_sq hL
    rw [le_div_iff₀ (by positivity)]
    have : L * z 0 ≤ L * δ := mul_le_mul_of_nonneg_left hzδ.le hL.le
    rw [hLdef] at this ⊢
    nlinarith
  · intro j; rw [h2R]; exact tsupport_boxFun_subset hL (three_le_idx j) _ _
  · intro z; rw [h2R]; exact (encard_boxes_le hL z).trans (by norm_num)
  · intro j z
    refine (norm_scatGrad_boxFun_le hL (three_le_idx j) hC _ _ z).trans (le_of_eq ?_)
    rw [hLdef]; field_simp; ring
  · intro j; exact xk_pos hL (three_le_idx j)
  · intro j z hz; rw [h2R] at hz; exact scatBox_subset_band hL (three_le_idx j) _ _ hz


/-! ## The overlap bound is not vacuous

At `R = 1` (`L = 4/3`) the point `(1/4, 0, 0)` lies in the nine boxes `(0, m₁, m₂)`,
`m₁, m₂ ∈ {-1, 0, 1}`, so `8` in place of `64` is false. -/

theorem nine_le_encard_boxes :
    9 ≤ {j : Idx |
      (!₂[1 / 4, 0, 0] : E3) ∈ scatBox (baseOf (4 / 3) j) (3 * (4 / 3) / 2)}.encard := by
  let T : Finset Idx := {0} ×ˢ (Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1)
  have hT : T.card = 9 := by decide
  have hsub : (T : Set Idx) ⊆
      {j : Idx | (!₂[1 / 4, 0, 0] : E3) ∈ scatBox (baseOf (4 / 3) j) (3 * (4 / 3) / 2)} := by
    intro j hj
    simp only [T, Finset.coe_product, Finset.coe_singleton, Finset.coe_Icc, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Icc] at hj
    obtain ⟨h0, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hj
    have hm1 : (j.2.1 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    have hm2 : (j.2.2 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by exact_mod_cast b1, by exact_mod_cast b2⟩
    simp only [Set.mem_ofPred_eq, scatBox, baseOf, boxBase, h0, xk, wk, Nat.cast_zero, zero_add]
    norm_num
    refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [hm1.1, hm1.2, hm2.1, hm2.2]
  calc (9 : ℕ∞) = (T : Set Idx).encard := by rw [Set.encard_coe_eq_coe_finsetCard, hT]; rfl
    _ ≤ _ := Set.encard_le_encard hsub

/-- **Control**: the overlap bound with `8` in place of `64` fails for this family. -/
theorem not_encard_boxes_le_eight :
    ¬ ∀ z : E3, {j : Idx | z ∈ scatBox (baseOf (4 / 3) j) (3 * (4 / 3) / 2)}.encard ≤ 8 := by
  intro h
  have := (nine_le_encard_boxes).trans (h _)
  exact absurd this (by decide)

end MathlibExt.Analysis.Scattering.ScatBoxPartition3D
