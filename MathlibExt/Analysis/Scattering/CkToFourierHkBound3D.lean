/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D

/-!
# The `C^{2m}` bound of the Fourier `H^{2m}` norm in 3D (BR-12a-2)

This completes the interpolation of `SobolevH2ToSupNormInterp3D` (#1551): its second factor
`∫ (1+‖ξ‖²)^k ‖𝓕u‖²` is bounded, for `k = 2m`, by the `C^{2m}` size of a compactly supported `u`.

With Mathlib's Fourier transform (kernel `e^{-2πi⟨x,ξ⟩}`) and `w(ξ) = 1 + ‖ξ‖²` (`jw`):

* `Lop u = u − (4π²)⁻¹ Δu`, so that `𝓕 (Lop u) = w · 𝓕u` (`fourier_Lop_apply`, from Mathlib's
  `SchwartzMap.laplacian_eq_fourierMultiplierCLM`), and `𝓕 (Lop^[m] u) = w^m · 𝓕u`;
* Plancherel (`SchwartzMap.integral_norm_sq_fourier`):
  `∫ w^{2m} ‖𝓕u‖² = ∫ ‖Lop^[m] u‖²` (`integral_jw_pow_mul_sq_eq`);
* `norm_iteratedLineDerivOp_Lop_iter_le`: if `‖D^k u x‖ ≤ M` for every `k ≤ N` at a point `x`,
  then every iterated line derivative of order `n` in unit directions of `Lop^[j] u` is at most
  `(1 + 3/(4π²))^j M` at `x`, when `n + 2j ≤ N` (no multi-indices: `Δ = ∑ᵢ ∂_{eᵢ}∂_{eᵢ}`);
* `integral_jw_pow_mul_sq_le` (headline 1): for `u` with `tsupport u ⊆ closedBall 0 R` and
  `‖D^k u x‖ ≤ M` for all `k ≤ 2m` and all `x`,
  `∫ (1+‖ξ‖²)^{2m} ‖𝓕u‖² ≤ |B_R| ((1 + 3/(4π²))^m M)²`;
* `norm_le_interp_Ck` (headline 2): for smooth `v` with compact support in `closedBall 0 R`,
  `m ≥ 2`, `a ≥ 0`, `θ = (2m−2)/(2m+a)`, at every `x`,
  `‖v x‖ ≤ π (∫ ‖𝓕v‖²/w^a)^{θ/2} (|B_R| ((1 + 3/(4π²))^m M)²)^{(1−θ)/2}`.
  Instances `norm_le_Hminushalf_interp_C4` (`a = 1/2`, `m = 2`, `θ = 4/9`) and
  `norm_le_Hminusone_interp_C4` (`a = 1`, `m = 2`, `θ = 2/5`), and `norm_le_Hminushalf_interp_C6`
  (`a = 1/2`, `m = 3`, `θ = 8/13`).

Here `D^k u x` is `iteratedFDeriv ℝ k u x` with its operator norm, so `M` bounds every
`∂^α u` with `|α| ≤ 2m`. Conversely `sup_{|α|≤2m} |∂^α u| ≤ M'` gives `‖D^k u‖ ≤ 3^{k/2} M'`, so the
coordinate form holds with the constant multiplied by `3^{2m}`.

## Scope

`u` is smooth with compact support; the constant uses only derivatives of order `≤ 2m`. A `u` that
is only `C^{2m}` would need a density step: NOT done. The constant `(1 + 3/(4π²))^m` is not sharp.
Only even `k = 2m` is covered (odd `k`, e.g. `k = 5`, is not); for `θ > 1/2` at `a = 1/2`
use `m = 3` (`norm_le_Hminushalf_interp_C6`, `θ = 8/13`).
Mathematics classical (Plancherel, Fourier transform of the Laplacian).
-/

@[expose] public section

open scoped FourierTransform SchwartzMap Laplacian ContDiff
open MeasureTheory SchwartzMap LineDeriv Real

namespace MathlibExt.Analysis.Scattering.CkToFourierHkBound3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
  MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D

/-- The constant `(4π²)⁻¹` that turns `−Δ` into the Fourier multiplier `‖ξ‖²`. -/
noncomputable def lapC : ℝ := (4 * Real.pi ^ 2)⁻¹

theorem lapC_nonneg : 0 ≤ lapC := by unfold lapC; positivity

/-- `Lop u = u − (4π²)⁻¹ Δu`, the operator with Fourier multiplier `1 + ‖ξ‖²`. -/
noncomputable def Lop (u : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ) := u - lapC • Δ u

/-- The Fourier transform of the Laplacian, pointwise. -/
theorem fourier_laplacian_apply (f : 𝓢(E3, ℂ)) (ξ : E3) :
    𝓕 (Δ f) ξ = (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) • 𝓕 f ξ := by
  rw [laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply]
  have hg : (fun x : E3 => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  simp [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq,
    smulLeftCLM_apply_apply hg, mul_smul]

/-- `𝓕 (Lop u) = (1 + ‖ξ‖²) 𝓕u`. -/
theorem fourier_Lop_apply (u : 𝓢(E3, ℂ)) (ξ : E3) : 𝓕 (Lop u) ξ = jw ξ • 𝓕 u ξ := by
  have h : 𝓕 (Lop u) = 𝓕 u - lapC • 𝓕 (Δ u) := by
    simp [Lop, FourierTransform.fourier_sub, FourierTransform.fourier_smul]
  rw [h, sub_apply, smul_apply, fourier_laplacian_apply, smul_smul]
  have hc : lapC * (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) = -‖ξ‖ ^ 2 := by
    unfold lapC; field_simp; ring
  rw [hc, jw, add_smul, one_smul, neg_smul, sub_neg_eq_add]

/-- `𝓕 (Lop^[j] u) = (1 + ‖ξ‖²)^j 𝓕u`. -/
theorem fourier_Lop_iter_apply (u : 𝓢(E3, ℂ)) (j : ℕ) (ξ : E3) :
    𝓕 (Lop^[j] u) ξ = jw ξ ^ j • 𝓕 u ξ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', fourier_Lop_apply, ih, smul_smul, pow_succ']

/-- **Plancherel**: `∫ (1+‖ξ‖²)^{2j} ‖𝓕u‖² = ∫ ‖Lop^[j] u‖²`. -/
theorem integral_jw_pow_mul_sq_eq (u : 𝓢(E3, ℂ)) (j : ℕ) :
    ∫ ξ, jw ξ ^ (2 * j) * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 = ∫ x, ‖(Lop^[j] u) x‖ ^ 2 := by
  rw [← integral_norm_sq_fourier]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [fourier_Lop_iter_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg (jw_pos ξ).le _),
    ← SchwartzMap.fourier_coe]
  ring

/-- Iterated line derivatives in unit directions are bounded by the iterated derivative. -/
theorem norm_iteratedLineDerivOp_le {n : ℕ} (m : Fin n → E3) (hm : ∀ i, ‖m i‖ ≤ 1)
    (f : 𝓢(E3, ℂ)) (x : E3) : ‖∂^{m} f x‖ ≤ ‖iteratedFDeriv ℝ n (f : E3 → ℂ) x‖ := by
  rw [iteratedLineDerivOp_eq_iteratedFDeriv]
  refine ((iteratedFDeriv ℝ n (f : E3 → ℂ) x).le_opNorm m).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ n (f : E3 → ℂ) x‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hm i)
    _ = _ := mul_one _

/-- `∂^m (Lop g) = ∂^m g − (4π²)⁻¹ ∑ᵢ ∂^{(m, eᵢ, eᵢ)} g`. -/
theorem iteratedLineDerivOp_Lop {n : ℕ} (m : Fin n → E3) (g : 𝓢(E3, ℂ)) :
    ∂^{m} (Lop g) = ∂^{m} g - lapC • ∑ i, ∂^{Fin.snoc (Fin.snoc m
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i)} g := by
  rw [Lop, sub_eq_add_neg, iteratedLineDerivOp_add, iteratedLineDerivOp_neg,
    iteratedLineDerivOp_smul, laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ),
    iteratedLineDerivOp_sum, sub_eq_add_neg]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedLineDerivOp_succ_right, iteratedLineDerivOp_succ_right]
  simp

/-- **Pointwise derivative bound for `Lop^[j]`**: if `‖D^k f x‖ ≤ M` for all `k ≤ N`, every
iterated line derivative of order `n` (unit directions) of `Lop^[j] f` is at most
`(1 + 3/(4π²))^j M` at `x`, provided `n + 2j ≤ N`. -/
theorem norm_iteratedLineDerivOp_Lop_iter_le (f : 𝓢(E3, ℂ)) (x : E3) {N : ℕ} {M : ℝ}
    (hM : ∀ k ≤ N, ‖iteratedFDeriv ℝ k (f : E3 → ℂ) x‖ ≤ M) (j : ℕ) :
    ∀ {n : ℕ} (m : Fin n → E3), (∀ i, ‖m i‖ ≤ 1) → n + 2 * j ≤ N →
      ‖∂^{m} (Lop^[j] f) x‖ ≤ (1 + 3 * lapC) ^ j * M := by
  induction j with
  | zero =>
    intro n m hm hn
    simpa using (norm_iteratedLineDerivOp_le m hm f x).trans (hM n (by omega))
  | succ j ih =>
    intro n m hm hn
    rw [Function.iterate_succ_apply', iteratedLineDerivOp_Lop]
    have h2 : ∀ i, ‖∂^{Fin.snoc (Fin.snoc m (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (EuclideanSpace.basisFun (Fin 3) ℝ i)} (Lop^[j] f) x‖ ≤ (1 + 3 * lapC) ^ j * M := by
      intro i
      refine ih _ ?_ (by omega)
      intro l
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp
      · simp only [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simp
        · simpa using hm l
    rw [sub_apply, smul_apply, sum_apply]
    calc _ ≤ ‖∂^{m} (Lop^[j] f) x‖ + lapC * ∑ i : Fin 3, ‖∂^{Fin.snoc (Fin.snoc m
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i)}
            (Lop^[j] f) x‖ := by
          have hc := lapC_nonneg
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hc]
          gcongr
          exact norm_sum_le _ _
      _ ≤ (1 + 3 * lapC) ^ j * M + lapC * ∑ _i : Fin 3, (1 + 3 * lapC) ^ j * M := by
          have hc := lapC_nonneg
          have h1 := ih m hm (by omega)
          gcongr with i
          exact h2 i
      _ = _ := by simp; ring

/-- The value bound: `‖(Lop^[j] f) x‖ ≤ (1 + 3/(4π²))^j M` if `‖D^k f x‖ ≤ M` for `k ≤ 2j`. -/
theorem norm_Lop_iter_apply_le (f : 𝓢(E3, ℂ)) (x : E3) {j : ℕ} {M : ℝ}
    (hM : ∀ k ≤ 2 * j, ‖iteratedFDeriv ℝ k (f : E3 → ℂ) x‖ ≤ M) :
    ‖(Lop^[j] f) x‖ ≤ (1 + 3 * lapC) ^ j * M := by
  simpa using norm_iteratedLineDerivOp_Lop_iter_le f x hM j (n := 0) Fin.elim0
    (fun i => i.elim0) (by omega)

/-- `Lop^[j] f` vanishes off `tsupport f`. -/
theorem Lop_iter_apply_eq_zero (f : 𝓢(E3, ℂ)) (j : ℕ) {x : E3} (hx : x ∉ tsupport f) :
    (Lop^[j] f) x = 0 := by
  have h := norm_Lop_iter_apply_le f x (j := j) (M := 0) fun k _ => by
    have : x ∉ Function.support (iteratedFDeriv ℝ k (f : E3 → ℂ)) :=
      fun h => hx (support_iteratedFDeriv_subset k h)
    simp [Function.notMem_support.1 this]
  simpa using h

/-- **`C^{2j}` bound of the Fourier `H^{2j}` norm in 3D** (headline 1): if
`tsupport u ⊆ closedBall 0 R` and `‖D^k u x‖ ≤ M` for all `k ≤ 2j` and all `x`, then
`∫ (1+‖ξ‖²)^{2j} ‖𝓕u‖² ≤ |B_R| ((1 + 3/(4π²))^j M)²`. -/
theorem integral_jw_pow_mul_sq_le (u : 𝓢(E3, ℂ)) {R M : ℝ} {j : ℕ}
    (hR : tsupport u ⊆ Metric.closedBall 0 R)
    (hM : ∀ k ≤ 2 * j, ∀ x, ‖iteratedFDeriv ℝ k (u : E3 → ℂ) x‖ ≤ M) :
    ∫ ξ, jw ξ ^ (2 * j) * ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 ≤
      volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ j * M) ^ 2 := by
  rw [integral_jw_pow_mul_sq_eq, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_closedBall]
  refine integral_mono ((SchwartzMap.memLp (Lop^[j] u) 2 volume).integrable_norm_pow
    (by norm_num)) ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top.ne))) fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : E3) R
  · rw [Set.indicator_of_mem hx]
    have h0 : 0 ≤ ‖(Lop^[j] u) x‖ := norm_nonneg _
    exact pow_le_pow_left₀ h0 (norm_Lop_iter_apply_le u x fun k hk => hM k hk x) 2
  · rw [Set.indicator_of_notMem hx, Lop_iter_apply_eq_zero u j (fun h => hx (hR h))]
    simp

/-- **Interpolation `H^{-a}`–`C^{2m}` → `L^∞` in 3D** (headline 2): for smooth `v` with compact
support in `closedBall 0 R`, `‖D^k v‖ ≤ M` for `k ≤ 2m`, `m ≥ 2`, `a ≥ 0`, `θ = (2m−2)/(2m+a)`:
`‖v x‖ ≤ π (∫ ‖𝓕v‖²/(1+‖ξ‖²)^a)^{θ/2} (|B_R| ((1 + 3/(4π²))^m M)²)^{(1−θ)/2}`. -/
theorem norm_le_interp_Ck {v : E3 → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {R M a : ℝ} {m : ℕ} (hR : tsupport v ⊆ Metric.closedBall 0 R)
    (hM : ∀ k ≤ 2 * m, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ M) (hm : 2 ≤ m) (ha : 0 ≤ a) (x : E3) :
    ‖v x‖ ≤ π * (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / jw ξ ^ a) ^ (interpExp a (2 * m) / 2) *
      (volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ m * M) ^ 2) ^
        ((1 - interpExp a (2 * m)) / 2) := by
  set u : 𝓢(E3, ℂ) := hvc.toSchwartzMap hv with hu
  have huv : (u : E3 → ℂ) = v := rfl
  have hk : (2 : ℝ) < 2 * m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have key := norm_le_interp u ha hk x
  rw [huv] at key
  refine key.trans ?_
  have hθ : 0 ≤ (1 - interpExp a (2 * m)) / 2 := by
    have := interpExp_lt_one ha hk; linarith
  have h := integral_jw_pow_mul_sq_le u (R := R) (M := M) (j := m) (huv ▸ hR) (huv ▸ hM)
  rw [huv] at h
  have hB : ∫ ξ, jw ξ ^ (2 * (m : ℝ)) * ‖𝓕 v ξ‖ ^ 2 ≤
      volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ m * M) ^ 2 := by
    refine le_of_eq_of_le ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hB0 : 0 ≤ ∫ ξ, jw ξ ^ (2 * (m : ℝ)) * ‖𝓕 v ξ‖ ^ 2 :=
    integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (jw_pos ξ).le _) (sq_nonneg _)
  have hA0 : 0 ≤ π * (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / jw ξ ^ a) ^ (interpExp a (2 * m) / 2) :=
    mul_nonneg pi_pos.le (Real.rpow_nonneg (integral_nonneg fun ξ =>
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (jw_pos ξ).le _)) _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0 hB hθ) hA0

/-- `a = 1/2` (the `H^{-1/2}` norm), `m = 2` (`C⁴`): `θ = 4/9`. -/
theorem norm_le_Hminushalf_interp_C4 {v : E3 → ℂ} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) {R M : ℝ} (hR : tsupport v ⊆ Metric.closedBall 0 R)
    (hM : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ M) (x : E3) :
    ‖v x‖ ≤ π * (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ)) ^ (2 / 9 : ℝ) *
      (volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ 2 * M) ^ 2) ^
        (5 / 18 : ℝ) := by
  have h := norm_le_interp_Ck hv hvc (a := 1 / 2) (m := 2) hR hM le_rfl (by norm_num) x
  have hθ : interpExp (1 / 2) (2 * ((2 : ℕ) : ℝ)) = 4 / 9 := by norm_num [interpExp]
  rw [hθ] at h
  convert h using 3 <;> norm_num

/-- `a = 1` (the `H^{-1}` norm), `m = 2` (`C⁴`): `θ = 2/5`. -/
theorem norm_le_Hminusone_interp_C4 {v : E3 → ℂ} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) {R M : ℝ} (hR : tsupport v ⊆ Metric.closedBall 0 R)
    (hM : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ M) (x : E3) :
    ‖v x‖ ≤ π * (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / jw ξ ^ (1 : ℝ)) ^ (1 / 5 : ℝ) *
      (volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ 2 * M) ^ 2) ^
        (3 / 10 : ℝ) := by
  have h := norm_le_interp_Ck hv hvc (a := 1) (m := 2) hR hM le_rfl (by norm_num) x
  have hθ : interpExp 1 (2 * ((2 : ℕ) : ℝ)) = 2 / 5 := by norm_num [interpExp]
  rw [hθ] at h
  convert h using 3 <;> norm_num

/-- `a = 1/2` (the `H^{-1/2}` norm), `m = 3` (`C⁶`): `θ = 8/13 > 1/2`. -/
theorem norm_le_Hminushalf_interp_C6 {v : E3 → ℂ} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) {R M : ℝ} (hR : tsupport v ⊆ Metric.closedBall 0 R)
    (hM : ∀ k ≤ 6, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ M) (x : E3) :
    ‖v x‖ ≤ π * (∫ ξ, ‖𝓕 v ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ)) ^ (4 / 13 : ℝ) *
      (volume.real (Metric.closedBall (0 : E3) R) * ((1 + 3 * lapC) ^ 3 * M) ^ 2) ^
        (5 / 26 : ℝ) := by
  have h := norm_le_interp_Ck hv hvc (a := 1 / 2) (m := 3) hR hM (by norm_num) (by norm_num) x
  have hθ : interpExp (1 / 2) (2 * ((3 : ℕ) : ℝ)) = 8 / 13 := by norm_num [interpExp]
  rw [hθ] at h
  convert h using 3 <;> norm_num

end MathlibExt.Analysis.Scattering.CkToFourierHkBound3D
