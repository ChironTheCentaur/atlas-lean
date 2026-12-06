/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Helfrich sphere condition and the Ou-Yang–Helfrich critical pressure

For bending modulus $k_c > 0$, radius $R > 0$, spontaneous curvature $c_0 \in \mathbb{R}$,
surface tension $\lambda \in \mathbb{R}$, and pressure difference $p \in \mathbb{R}$:

* `shapeLHS_sphere_eq_zero_iff`: a round sphere of radius $R$ ($H = -1/R$, $K = 1/R^2$,
  $\nabla^2 H = 0$) satisfies the Helfrich shape equation iff
  $p R^2 + 2\lambda R - k_c c_0 (2 - c_0 R) = 0$.
* `modeCoeff_zero`: the $l = 0$ mode coefficient is $q_0(p) = R(p + 2k_c c_0/R^2)$, nonnegative
  iff $p \ge p_c - 12k_c/R^3$.
* `secondVariation_nonneg_iff`: on linearized volume-preserving perturbations ($a_{00} = 0$),
  $\delta^2 F \ge 0$ iff $p \le p_c = 2k_c(6 - c_0 R)/R^3$.
* `secondVariation_pos_iff`: excluding rigid translations ($a_{1m} = 0$) as well as $a_{00} = 0$,
  $\delta^2 F > 0$ on all nonzero finite perturbations iff $p < p_c$.

## References

* Z. C. Tu and Z. C. Ou-Yang, *Elastic Theory of Low-Dimensional Continua and Its Applications in
  Bio- and Nano-Structures*, Journal of Computational and Theoretical Nanoscience 5 (2008),
  no. 4, pp. 422–448, §III.B.2, p. 431 (spherical mode formula immediately before Eq. (83),
  which gives the critical pressure).
* Ou-Yang Zhong-can and W. Helfrich, *Instability and Deformation of a Spherical Vesicle by
  Pressure*, Physical Review Letters 59 (1987), no. 21, pp. 2486–2488 (original critical-pressure
  result, cited at Eq. (83) in the review).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted

/-- The **mode coefficient** `q_l(p) = (R/2)[l(l+1) - 2]{2k_c [l(l+1) - c₀R]/R³ - p}` of the second
variation on the sphere of radius `R`. -/
noncomputable def modeCoeff (kc c₀ R p : ℝ) (l : ℕ) : ℝ :=
  R / 2 * ((l * (l + 1) : ℝ) - 2) * (2 * kc * ((l * (l + 1) : ℝ) - c₀ * R) / R ^ 3 - p)

/-- The **critical pressure** `p_c = 2k_c(6 - c₀R)/R³`. -/
noncomputable def criticalPressure (kc c₀ R : ℝ) : ℝ :=
  2 * kc * (6 - c₀ * R) / R ^ 3

/-- The left-hand side of the **Helfrich shape equation**
`p - 2λH + k_c (2H + c₀)(2H² - c₀ H - 2K) + 2 k_c ∇²H` at a point with mean curvature `H`,
Gaussian curvature `K` and `∇²H = lapH`. -/
def shapeLHS (p lam kc c₀ H K lapH : ℝ) : ℝ :=
  p - 2 * lam * H + kc * (2 * H + c₀) * (2 * H ^ 2 - c₀ * H - 2 * K) + 2 * kc * lapH

/-- The second variation `δ²F = ∑_{l < L} ∑_{|m| ≤ l} |a_{lm}|² q_l(p)` of the finite expansion
with coefficients `a l m` (`m` ranging over `2l + 1` values). -/
noncomputable def secondVariation (kc c₀ R p : ℝ) (L : ℕ) (a : (l : ℕ) → Fin (2 * l + 1) → ℂ) :
    ℝ :=
  ∑ l ∈ Finset.range L, ∑ m : Fin (2 * l + 1), ‖a l m‖ ^ 2 * modeCoeff kc c₀ R p l

/-- **The `l = 0` mode** (Tu and Ou-Yang 2008, clarified): for `k_c > 0` and `R > 0`,
`q_0(p) = R(p + 2k_c c₀/R²)`, and `q_0(p) ≥ 0` iff `p ≥ p_c - 12k_c/R³`.

Source: Tu and Ou-Yang (2008), second variation on the sphere. -/
theorem modeCoeff_zero (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    modeCoeff kc c₀ R p 0 = R * (p + 2 * kc * c₀ / R ^ 2) ∧
      (0 ≤ modeCoeff kc c₀ R p 0 ↔ criticalPressure kc c₀ R - 12 * kc / R ^ 3 ≤ p) := by
  -- Keep the vesicle model's positive bending modulus; the algebra needs only `hR`.
  have _ := hkc
  have hmode : modeCoeff kc c₀ R p 0 = R * (p + 2 * kc * c₀ / R ^ 2) := by
    simp only [modeCoeff, Nat.cast_zero, zero_mul, zero_sub]
    field_simp [hR.ne']
    ring
  have hthreshold : criticalPressure kc c₀ R - 12 * kc / R ^ 3 = -(2 * kc * c₀ / R ^ 2) := by
    unfold criticalPressure
    field_simp [hR.ne']
    ring
  refine ⟨hmode, ?_⟩
  rw [hmode, hthreshold, mul_nonneg_iff_of_pos_left hR, neg_le_iff_add_nonneg]

/-- **The sphere condition** (Ou-Yang and Helfrich 1987; Tu and Ou-Yang 2008): for `R > 0`, the
round sphere of radius `R` (`H = -1/R`, `K = 1/R²`, `∇²H = 0`) satisfies the shape equation iff
`p R² + 2λR - k_c c₀ (2 - c₀ R) = 0`.

Source: Tu and Ou-Yang (2008), sphere condition; Ou-Yang and Helfrich (1987). -/
theorem shapeLHS_sphere_eq_zero_iff (p lam kc c₀ R : ℝ) (hR : 0 < R) :
    shapeLHS p lam kc c₀ (-1 / R) (1 / R ^ 2) 0 = 0 ↔
      p * R ^ 2 + 2 * lam * R - kc * c₀ * (2 - c₀ * R) = 0 := by
  have hval : shapeLHS p lam kc c₀ (-1 / R) (1 / R ^ 2) 0 =
      (p * R ^ 2 + 2 * lam * R - kc * c₀ * (2 - c₀ * R)) / R ^ 2 := by
    unfold shapeLHS
    field_simp [hR.ne']
    ring
  rw [hval, div_eq_zero_iff]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  simp [hR2]

private lemma modeCoeff_one (kc c₀ R p : ℝ) : modeCoeff kc c₀ R p 1 = 0 := by
  simp only [modeCoeff, Nat.cast_one]
  ring

private lemma modeCoeff_two (kc c₀ R p : ℝ) :
    modeCoeff kc c₀ R p 2 = 2 * R * (criticalPressure kc c₀ R - p) := by
  simp only [modeCoeff, criticalPressure, Nat.cast_ofNat]
  ring

private lemma modeCoeff_nonneg_of_two_le {kc c₀ R p : ℝ} (hkc : 0 < kc) (hR : 0 < R)
    (hp : p ≤ criticalPressure kc c₀ R) {l : ℕ} (hl : 2 ≤ l) :
    0 ≤ modeCoeff kc c₀ R p l := by
  have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl_real : (6 : ℝ) ≤ (l : ℝ) * ((l : ℝ) + 1) := by nlinarith
  have hfactor1 : 0 ≤ R / 2 * ((l * (l + 1) : ℝ) - 2) := by nlinarith
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hdiff : criticalPressure kc c₀ R ≤ 2 * kc * ((l * (l + 1) : ℝ) - c₀ * R) / R ^ 3 := by
    unfold criticalPressure
    exact div_le_div_of_nonneg_right (by nlinarith) hR3.le
  unfold modeCoeff
  exact mul_nonneg hfactor1 (by linarith)

private lemma modeCoeff_pos_of_two_le {kc c₀ R p : ℝ} (hkc : 0 < kc) (hR : 0 < R)
    (hp : p < criticalPressure kc c₀ R) {l : ℕ} (hl : 2 ≤ l) :
    0 < modeCoeff kc c₀ R p l := by
  have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hl_real : (6 : ℝ) ≤ (l : ℝ) * ((l : ℝ) + 1) := by nlinarith
  have hfactor1 : 0 < R / 2 * ((l * (l + 1) : ℝ) - 2) := by nlinarith
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hdiff : criticalPressure kc c₀ R ≤ 2 * kc * ((l * (l + 1) : ℝ) - c₀ * R) / R ^ 3 := by
    unfold criticalPressure
    exact div_le_div_of_nonneg_right (by nlinarith) hR3.le
  unfold modeCoeff
  exact mul_pos hfactor1 (by linarith)

private def testMode (l : ℕ) (m : Fin (2 * l + 1)) : ℂ :=
  if l = 2 ∧ m.1 = 0 then 1 else 0

private lemma secondVariation_testMode (kc c₀ R p : ℝ) :
    secondVariation kc c₀ R p 3 testMode = 2 * R * (criticalPressure kc c₀ R - p) := by
  unfold secondVariation
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have h0 : ∑ m : Fin (2 * 0 + 1), ‖testMode 0 m‖ ^ 2 * modeCoeff kc c₀ R p 0 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [testMode]
  have h1 : ∑ m : Fin (2 * 1 + 1), ‖testMode 1 m‖ ^ 2 * modeCoeff kc c₀ R p 1 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [testMode]
  have h2 : ∑ m : Fin (2 * 2 + 1), ‖testMode 2 m‖ ^ 2 * modeCoeff kc c₀ R p 2 =
      modeCoeff kc c₀ R p 2 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * 2 + 1))]
    · simp [testMode]
    · intro m _ hm
      have hne : m.1 ≠ 0 := fun h => hm (Fin.ext h)
      simp [testMode, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2, zero_add, zero_add, modeCoeff_two]

/-- **Semidefinite stability criterion** (Ou-Yang and Helfrich 1987; Tu and Ou-Yang 2008): for
`k_c > 0` and `R > 0`, the second variation is nonnegative on every finite expansion with
`a_{00} = 0` (linearized volume preservation) iff `p ≤ p_c = 2k_c(6 - c₀R)/R³`.

Source: Tu and Ou-Yang (2008), critical pressure; Ou-Yang and Helfrich (1987). -/
theorem secondVariation_nonneg_iff (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    (∀ (L : ℕ) (a : (l : ℕ) → Fin (2 * l + 1) → ℂ), a 0 0 = 0 →
        0 ≤ secondVariation kc c₀ R p L a) ↔ p ≤ criticalPressure kc c₀ R := by
  constructor
  · intro h
    have htest := h 3 testMode (by simp [testMode])
    rw [secondVariation_testMode] at htest
    nlinarith
  · intro hp L a ha0
    unfold secondVariation
    refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => ?_
    rcases l with _ | _ | l
    · have hm0 : m = 0 := Fin.ext (by omega)
      rw [hm0, ha0]
      simp
    · rw [modeCoeff_one, mul_zero]
    · exact mul_nonneg (sq_nonneg _) (modeCoeff_nonneg_of_two_le hkc hR hp (by omega))

/-- **Strict stability criterion** (Ou-Yang and Helfrich 1987; Tu and Ou-Yang 2008, with the
translations excluded): for `k_c > 0` and `R > 0`, the second variation is positive on every
finite expansion with `a_{00} = 0`, all `l = 1` coefficients zero, and some coefficient `a_{lm}`
with `l < L` nonzero, iff `p < p_c`.

Source: Tu and Ou-Yang (2008), critical pressure; Ou-Yang and Helfrich (1987). -/
theorem secondVariation_pos_iff (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    (∀ (L : ℕ) (a : (l : ℕ) → Fin (2 * l + 1) → ℂ), a 0 0 = 0 → (∀ m, a 1 m = 0) →
        (∃ l < L, ∃ m, a l m ≠ 0) → 0 < secondVariation kc c₀ R p L a) ↔
      p < criticalPressure kc c₀ R := by
  constructor
  · intro h
    have htest := h 3 testMode (by simp [testMode]) (fun m => by simp [testMode])
      ⟨2, by omega, ⟨0, by omega⟩, by simp [testMode]⟩
    rw [secondVariation_testMode] at htest
    nlinarith
  · intro hp L a ha0 ha1 ⟨l₀, hl₀L, m₀, ha₀⟩
    have hl₀ : 2 ≤ l₀ := by
      rcases l₀ with _ | _ | l₀
      · have hm0 : m₀ = 0 := Fin.ext (by omega)
        rw [hm0] at ha₀
        exact absurd ha0 ha₀
      · exact absurd (ha1 m₀) ha₀
      · omega
    unfold secondVariation
    refine Finset.sum_pos' (fun l _ => Finset.sum_nonneg fun m _ => ?_)
      ⟨l₀, Finset.mem_range.mpr hl₀L, Finset.sum_pos' (fun m _ => ?_)
        ⟨m₀, Finset.mem_univ m₀, ?_⟩⟩
    · rcases l with _ | _ | l
      · have hm0 : m = 0 := Fin.ext (by omega)
        rw [hm0, ha0]
        simp
      · rw [modeCoeff_one, mul_zero]
      · exact mul_nonneg (sq_nonneg _) (modeCoeff_nonneg_of_two_le hkc hR hp.le (by omega))
    · exact mul_nonneg (sq_nonneg _) (modeCoeff_nonneg_of_two_le hkc hR hp.le hl₀)
    · exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha₀))
        (modeCoeff_pos_of_two_le hkc hR hp hl₀)

end WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted
