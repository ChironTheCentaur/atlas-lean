/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.KernelBounds

/-!
# The boundary (hyperplane) potential solves the heat equation inside

Rung V3b, part 2. Extend the profile products of `KernelBounds.lean` by zero to `τ ≤ 0`
(`extP`). Away from the face `zᵢ = 0` these extensions are bounded, and they vanish to second order
as `τ → 0+` (`kerFam_prod_decay`), so the extension of `Kᵢ` itself is differentiable in `τ`
everywhere (`hasDerivAt_extP_time`); in space the extensions are always differentiable
(`hasFDerivAt_extP_space`).

For a measure `μ` on any parameter space `P`, points `Y p` on the hyperplane `{yᵢ = R}`, times
`S p` and an integrable density `g`, the potential

  `pot i σ μ Y S g x t = ∫ p, extP i σ (x - Y p) (t - S p) * g p ∂μ`

(with `σ = 0` this is `∫ Kᵢ(x - Y p, t - S p) g p dμ(p)` over `S p < t`) can then be differentiated
under the integral sign at every `x` with `xᵢ < R`: `pot_pderiv` (first space derivatives),
`pot_pderiv_pderiv` (second ones), `pot_hasDerivAt_time`, and so it solves the heat equation
`∂ₜ H = Δₓ H` classically in the open half-space `{xᵢ < R}`, for every `t` (`pot_heat_eq`). It is
nonnegative there when `g ≥ 0` (`pot_nonneg`). The hyperplane potential `H_i^R` of the plan is the
instance `P = (Fin (d-1) → ℝ) × ℝ`, `Y p = Fin.insertNth i R p.1`, `S p = p.2`, `μ` = Lebesgue
measure restricted to `univ ×ˢ Icc 0 T`, `g p = z (Y p) (S p)`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory Finset Asymptotics
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Decay at `τ → 0+` -/

/-- **Kernel bound with decay.** Every profile product of `Kᵢ`, times `(1 + τ^{-1/2})^m`, is
bounded uniformly in `τ > 0` and in `zⱼ` (`j ≠ i`) as long as `δ ≤ |zᵢ| ≤ A`. -/
theorem kerFam_prod_bound_pow (i : Fin d) (m : ℕ) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ), 0 < τ → δ ≤ |z i| → |z i| ≤ A →
      |∏ j, kerFam i (σ j) j (z j) τ| * (1 + (√τ)⁻¹) ^ m ≤ C := by
  classical
  obtain ⟨Ch, hCh⟩ := heat1_family_bound
  obtain ⟨Cb, hCb⟩ := bdryKr_family_bound (3 * (d - 1) + m) (A := A) hδ
  refine ⟨|Ch| ^ (d - 1) * Cb, fun σ z τ hτ hz hzA => ?_⟩
  set u := (√τ)⁻¹
  have hu0 : 0 ≤ u := by positivity
  have hi : |kerFam i (σ i) i (z i) τ| * (1 + u) ^ (3 * (d - 1) + m) ≤ Cb := by
    obtain ⟨b0, b1, b2⟩ := hCb (z i) τ hτ hz hzA
    match h : σ i with
    | 0 => simpa [kerFam, kerProf] using b0
    | 1 => simpa [kerFam, kerProf'] using b1
    | 2 => simpa [kerFam, kerProf''] using b2
  have hj : ∀ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ| ≤ |Ch| * (1 + u) ^ 3 := by
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    obtain ⟨b0, b1, b2⟩ := hCh (z j) τ hτ
    have hle : Ch * (1 + u) ^ 3 ≤ |Ch| * (1 + u) ^ 3 := by
      gcongr; exact le_abs_self Ch
    match h : σ j with
    | 0 => simpa [kerFam, kerProf, Function.update_of_ne hji] using b0.trans hle
    | 1 => simpa [kerFam, kerProf', Function.update_of_ne hji] using b1.trans hle
    | 2 => simpa [kerFam, kerProf'', Function.update_of_ne hji] using b2.trans hle
  have hprod : ∏ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ| ≤
      (|Ch| * (1 + u) ^ 3) ^ (d - 1) := by
    calc ∏ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ|
        ≤ ∏ j ∈ univ.erase i, |Ch| * (1 + u) ^ 3 :=
          Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) hj
      _ = (|Ch| * (1 + u) ^ 3) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), abs_mul, Finset.abs_prod]
  have hF : 0 ≤ |kerFam i (σ i) i (z i) τ| := abs_nonneg _
  have hPm : 0 ≤ (1 + u) ^ m := by positivity
  calc (|kerFam i (σ i) i (z i) τ| * ∏ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ|) * (1 + u) ^ m
      ≤ |kerFam i (σ i) i (z i) τ| * (|Ch| * (1 + u) ^ 3) ^ (d - 1) * (1 + u) ^ m := by gcongr
    _ = |Ch| ^ (d - 1) * (|kerFam i (σ i) i (z i) τ| * (1 + u) ^ (3 * (d - 1) + m)) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ |Ch| ^ (d - 1) * Cb := by gcongr

/-- **Second-order vanishing at `τ = 0+`.** Away from the face, every profile product of `Kᵢ` is
`O(τ²)` uniformly. -/
theorem kerFam_prod_decay (i : Fin d) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ), 0 < τ → δ ≤ |z i| → |z i| ≤ A →
      |∏ j, kerFam i (σ j) j (z j) τ| ≤ C * τ ^ 2 := by
  obtain ⟨C, hC⟩ := kerFam_prod_bound_pow i 4 (A := A) hδ
  refine ⟨max C 0, le_max_right _ _, fun σ z τ hτ hz hzA => ?_⟩
  have key := hC σ z τ hτ hz hzA
  set u := (√τ)⁻¹ with hu
  have hs : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hu0 : 0 ≤ u := by positivity
  have hτu : τ ^ 2 * u ^ 4 = 1 := by
    rw [hu, inv_pow, show (√τ) ^ 4 = (√τ ^ 2) ^ 2 by ring, Real.sq_sqrt hτ.le]
    field_simp
  have hle : u ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ hu0 (by linarith) 4
  have hX : 0 ≤ |∏ j, kerFam i (σ j) j (z j) τ| := abs_nonneg _
  have hτ2 : 0 ≤ τ ^ 2 := by positivity
  calc |∏ j, kerFam i (σ j) j (z j) τ|
      = |∏ j, kerFam i (σ j) j (z j) τ| * (τ ^ 2 * u ^ 4) := by rw [hτu, mul_one]
    _ ≤ |∏ j, kerFam i (σ j) j (z j) τ| * (τ ^ 2 * (1 + u) ^ 4) := by gcongr
    _ = (|∏ j, kerFam i (σ j) j (z j) τ| * (1 + u) ^ 4) * τ ^ 2 := by ring
    _ ≤ max C 0 * τ ^ 2 := by gcongr; exact key.trans (le_max_left _ _)

/-! ### Zero extensions -/

/-- The profile product with family indices `σ`, extended by zero to `τ ≤ 0`. -/
noncomputable def extP (i : Fin d) (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ) : ℝ :=
  if 0 < τ then ∏ j, kerFam i (σ j) j (z j) τ else 0

/-- The time derivative of the extended kernel: `∑ₖ` (second derivative in the `k`-th factor). -/
noncomputable def extT (i : Fin d) (z : Fin d → ℝ) (τ : ℝ) : ℝ :=
  ∑ k, extP i (Function.update (fun _ => (0 : Fin 3)) k 2) z τ

/-- The space derivative of the extended product: `∑ₖ` (`k`-th factor one step up) `• eₖ*`. -/
noncomputable def extD (i : Fin d) (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ k, extP i (Function.update σ k (σ k + 1)) z τ • ContinuousLinearMap.proj k

lemma extP_of_pos (i : Fin d) (σ : Fin d → Fin 3) (z : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    extP i σ z τ = ∏ j, kerFam i (σ j) j (z j) τ := by simp [extP, hτ]

lemma extP_of_nonpos (i : Fin d) (σ : Fin d → Fin 3) (z : Fin d → ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    extP i σ z τ = 0 := by simp [extP, not_lt.mpr hτ]

/-- The extension of `Kᵢ` itself. -/
lemma extP_zero_eq (i : Fin d) (z : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    extP i (fun _ => 0) z τ = kerD i z τ := by
  rw [extP_of_pos i _ z hτ]; simp [kerD, kerFam]

lemma extP_zero_nonneg (i : Fin d) {z : Fin d → ℝ} (hz : z i ≤ 0) (τ : ℝ) :
    0 ≤ extP i (fun _ => 0) z τ := by
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [extP_zero_eq i z hτ]; exact kerD_nonneg i hz hτ.le
  · rw [extP_of_nonpos i _ z hτ]

/-- The extensions are bounded away from the face. -/
theorem extP_bound (i : Fin d) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ), δ ≤ |z i| → |z i| ≤ A →
      |extP i σ z τ| ≤ C := by
  obtain ⟨C, hC⟩ := kerFam_prod_bound i (A := A) hδ
  refine ⟨max C 0, le_max_right _ _, fun σ z τ hz hzA => ?_⟩
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [extP_of_pos i σ z hτ]; exact (hC σ z τ hτ hz hzA).trans (le_max_left _ _)
  · rw [extP_of_nonpos i σ z hτ, abs_zero]; exact le_max_right _ _

/-- The extensions are `O(τ²)` away from the face, for all `τ`. -/
theorem extP_decay (i : Fin d) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ), δ ≤ |z i| → |z i| ≤ A →
      |extP i σ z τ| ≤ C * τ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := kerFam_prod_decay i (A := A) hδ
  refine ⟨C, hC0, fun σ z τ hz hzA => ?_⟩
  rcases lt_or_ge 0 τ with hτ | hτ
  · rw [extP_of_pos i σ z hτ]; exact hC σ z τ hτ hz hzA
  · rw [extP_of_nonpos i σ z hτ, abs_zero]; positivity

/-- **The extended kernel is differentiable in `τ` everywhere off the face**, with derivative
`extT` (which is `0` for `τ ≤ 0`). -/
theorem hasDerivAt_extP_time (i : Fin d) {z : Fin d → ℝ} (hz : z i ≠ 0) (τ : ℝ) :
    HasDerivAt (fun τ => extP i (fun _ => 0) z τ) (extT i z τ) τ := by
  classical
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · -- locally zero
    have hT : extT i z τ = 0 := by
      unfold extT; exact Finset.sum_eq_zero fun k _ => extP_of_nonpos i _ z hτ.le
    rw [hT]
    refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hτ] with τ' h' using extP_of_nonpos i _ z (le_of_lt h')
  · -- second-order vanishing at `0`
    have hT : extT i z 0 = 0 := by
      unfold extT; exact Finset.sum_eq_zero fun k _ => extP_of_nonpos i _ z le_rfl
    rw [hT, hasDerivAt_iff_isLittleO_nhds_zero]
    obtain ⟨C, -, hC⟩ := extP_decay i (δ := |z i|) (A := |z i|) (abs_pos.mpr hz)
    have hO : (fun h : ℝ => extP i (fun _ => 0) z h) =O[𝓝 0] fun h => h ^ 2 :=
      IsBigO.of_bound C (Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
        exact hC _ z h le_rfl le_rfl)
    have := hO.trans_isLittleO (isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2))
    simpa [extP_of_nonpos i _ z (le_refl (0 : ℝ))] using this
  · -- the kernel itself
    have h := hasDerivAt_kerD_time i z hτ
    have hT : extT i z τ =
        ∑ k, ∏ j, kerFam i (Function.update (fun _ => (0 : Fin 3)) k 2 j) j (z j) τ := by
      unfold extT; exact Finset.sum_congr rfl fun k _ => extP_of_pos i _ z hτ
    rw [hT]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hτ] with τ' h' using extP_zero_eq i z h'

/-- **Space derivatives of the extensions.** For family indices below `2`, the extended product is
Fréchet differentiable in `x`, with derivative `extD` (no condition on the face). -/
theorem hasFDerivAt_extP_space (i : Fin d) {σ : Fin d → Fin 3} (hσ : ∀ j, σ j ≠ 2)
    (y : Fin d → ℝ) (τ : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun x => extP i σ (x - y) τ) (extD i σ (x - y) τ) x := by
  classical
  rcases le_or_gt τ 0 with hτ | hτ
  · have hD : extD i σ (x - y) τ = 0 := by
      unfold extD; exact Finset.sum_eq_zero fun k _ => by rw [extP_of_nonpos i _ _ hτ, zero_smul]
    rw [hD]
    simp only [extP_of_nonpos i _ _ hτ]
    exact hasFDerivAt_const 0 x
  · simp only [extP_of_pos i _ _ hτ]
    have hg : ∀ j ∈ (univ : Finset (Fin d)),
        HasFDerivAt (fun x : Fin d → ℝ => kerFam i (σ j) j (x j - y j) τ)
          (kerFam i (σ j + 1) j (x j - y j) τ •
            (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
      intro j _
      have h1 := (kerFam_space i (σ j) (hσ j) j (x j - y j) τ).comp_sub_const (x j) (y j)
      exact h1.comp_hasFDerivAt (f := fun x : Fin d → ℝ => x j) x (hasFDerivAt_apply j x)
    refine (HasFDerivAt.finsetProd hg).congr_fderiv ?_
    unfold extD
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [extP_of_pos i _ _ hτ, smul_smul, ← Finset.mul_prod_erase univ _ (mem_univ k)]
    congr 1
    rw [mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Applying `extD` to a coordinate vector. -/
lemma extD_apply_single (i : Fin d) (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ) (k : Fin d) :
    extD i σ z τ (Pi.single k 1) = extP i (Function.update σ k (σ k + 1)) z τ := by
  classical
  unfold extD
  rw [_root_.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · simp

/-- `‖extD‖ ≤ ∑ₖ |coefficients|`. -/
lemma norm_extD_le (i : Fin d) (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ) :
    ‖extD i σ z τ‖ ≤ ∑ k, |extP i (Function.update σ k (σ k + 1)) z τ| := by
  unfold extD
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]; exact norm_le_pi_norm v k

/-! ### Measurability -/

lemma measurable_kerFam (i : Fin d) (n : Fin 3) (j : Fin d) :
    Measurable fun q : ℝ × ℝ => kerFam i n j q.1 q.2 := by
  by_cases h : j = i
  · subst h
    fin_cases n <;>
      simp [kerFam, kerProf, kerProf', kerProf'', bdryKr, bdryKr', bdryKr'', bdryK, heat1] <;>
      fun_prop
  · fin_cases n <;>
      simp [kerFam, kerProf, kerProf', kerProf'', Function.update_of_ne h, heat1', heat1'',
        heat1] <;>
      fun_prop

lemma measurable_extP (i : Fin d) (σ : Fin d → Fin 3) :
    Measurable fun q : (Fin d → ℝ) × ℝ => extP i σ q.1 q.2 := by
  unfold extP
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  refine Finset.measurable_prod _ fun j _ => ?_
  have hm : Measurable fun q : (Fin d → ℝ) × ℝ => (q.1 j, q.2) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  exact (measurable_kerFam i (σ j) j).comp hm

lemma measurable_extT (i : Fin d) :
    Measurable fun q : (Fin d → ℝ) × ℝ => extT i q.1 q.2 := by
  unfold extT
  exact Finset.measurable_sum _ fun k _ => measurable_extP i _

/-- Bound on `extT` away from the face. -/
lemma abs_extT_le (i : Fin d) {C : ℝ} {z : Fin d → ℝ} {τ : ℝ}
    (hC : ∀ σ : Fin d → Fin 3, |extP i σ z τ| ≤ C) : |extT i z τ| ≤ d * C := by
  unfold extT
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |extP i (Function.update (fun _ => (0 : Fin 3)) k 2) z τ| ≤ ∑ _k : Fin d, C :=
        Finset.sum_le_sum fun k _ => hC _
    _ = d * C := by simp

/-- Bound on `extD` away from the face. -/
lemma norm_extD_le_of (i : Fin d) (σ : Fin d → Fin 3) {C : ℝ} {z : Fin d → ℝ} {τ : ℝ}
    (hC : ∀ σ : Fin d → Fin 3, |extP i σ z τ| ≤ C) : ‖extD i σ z τ‖ ≤ d * C := by
  refine (norm_extD_le i σ z τ).trans ?_
  calc ∑ k, |extP i (Function.update σ k (σ k + 1)) z τ| ≤ ∑ _k : Fin d, C :=
        Finset.sum_le_sum fun k _ => hC _
    _ = d * C := by simp

/-! ### The potential and its derivatives -/

variable {P : Type*} [MeasurableSpace P]

/-- Data of a boundary potential on the face `{yᵢ = R}`: measurable foot points `Y` on the face,
measurable times `S` and an integrable density `g`. -/
structure FaceData (i : Fin d) (R : ℝ) (μ : Measure P) (Y : P → Fin d → ℝ) (S : P → ℝ)
    (g : P → ℝ) : Prop where
  measurable_Y : Measurable Y
  measurable_S : Measurable S
  face : ∀ p, Y p i = R
  integrable : Integrable g μ

/-- The boundary potential `∫ p, extP i σ (x - Y p) (t - S p) g(p) dμ(p)`. With `σ = 0` it is
`∫_{S p < t} Kᵢ(x - Y p, t - S p) g(p) dμ(p)`. -/
noncomputable def pot (i : Fin d) (σ : Fin d → Fin 3) (μ : Measure P) (Y : P → Fin d → ℝ)
    (S : P → ℝ) (g : P → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ p, extP i σ (x - Y p) (t - S p) * g p ∂μ

namespace FaceData

variable {i : Fin d} {R : ℝ} {μ : Measure P} {Y : P → Fin d → ℝ} {S : P → ℝ} {g : P → ℝ}

lemma measurable_arg (h : FaceData i R μ Y S g) (x : Fin d → ℝ) (t : ℝ) :
    Measurable fun p => (x - Y p, t - S p) :=
  (measurable_const.sub h.measurable_Y).prodMk (measurable_const.sub h.measurable_S)

lemma aesm_extP (h : FaceData i R μ Y S g) (σ : Fin d → Fin 3) (x : Fin d → ℝ) (t : ℝ) :
    AEStronglyMeasurable (fun p => extP i σ (x - Y p) (t - S p) * g p) μ :=
  ((measurable_extP i σ).comp (h.measurable_arg x t)).aestronglyMeasurable.mul
    h.integrable.aestronglyMeasurable

lemma aesm_extT (h : FaceData i R μ Y S g) (x : Fin d → ℝ) (t : ℝ) :
    AEStronglyMeasurable (fun p => extT i (x - Y p) (t - S p) * g p) μ :=
  ((measurable_extT i).comp (h.measurable_arg x t)).aestronglyMeasurable.mul
    h.integrable.aestronglyMeasurable

lemma aesm_extD (h : FaceData i R μ Y S g) (σ : Fin d → Fin 3) (x : Fin d → ℝ) (t : ℝ) :
    AEStronglyMeasurable (fun p => g p • extD i σ (x - Y p) (t - S p)) μ := by
  refine h.integrable.aestronglyMeasurable.smul ?_
  unfold extD
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  exact (((measurable_extP i _).comp (h.measurable_arg x t)).aestronglyMeasurable).smul_const _

/-- Off the face, at distance `R - xᵢ`, every extension is bounded by one constant. -/
lemma exists_bound (h : FaceData i R μ Y S g) {x0 : Fin d → ℝ} (hx : x0 i < R) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : Fin d → Fin 3) (x : Fin d → ℝ), x ∈ Metric.ball x0 ((R - x0 i) / 2) →
      ∀ p τ, |extP i σ (x - Y p) τ| ≤ C := by
  have hδ : 0 < (R - x0 i) / 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := extP_bound i (A := 3 * ((R - x0 i) / 2)) hδ
  refine ⟨C, hC0, fun σ x hxb p τ => hC σ _ τ ?_ ?_⟩
  · have hxi : |x i - x0 i| < (R - x0 i) / 2 := by
      have := (norm_le_pi_norm (x - x0) i).trans_lt (mem_ball_iff_norm.mp hxb)
      simpa using this
    rw [Pi.sub_apply, h.face p, abs_of_neg (by rw [abs_lt] at hxi; linarith)]
    rw [abs_lt] at hxi; linarith
  · have hxi : |x i - x0 i| < (R - x0 i) / 2 := by
      have := (norm_le_pi_norm (x - x0) i).trans_lt (mem_ball_iff_norm.mp hxb)
      simpa using this
    rw [Pi.sub_apply, h.face p, abs_of_neg (by rw [abs_lt] at hxi; linarith)]
    rw [abs_lt] at hxi; linarith

lemma integrable_extP (h : FaceData i R μ Y S g) (σ : Fin d → Fin 3) {x : Fin d → ℝ}
    (hx : x i < R) (t : ℝ) : Integrable (fun p => extP i σ (x - Y p) (t - S p) * g p) μ := by
  obtain ⟨C, -, hC⟩ := h.exists_bound hx
  refine h.integrable.bdd_mul (c := C)
    ((measurable_extP i σ).comp (h.measurable_arg x t)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hC σ x (Metric.mem_ball_self (by linarith)) p _

/-- **First space derivatives under the integral.** -/
theorem pot_hasFDerivAt (h : FaceData i R μ Y S g) {σ : Fin d → Fin 3} (hσ : ∀ j, σ j ≠ 2)
    {x0 : Fin d → ℝ} (hx : x0 i < R) (t : ℝ) :
    Integrable (fun p => g p • extD i σ (x0 - Y p) (t - S p)) μ ∧
    HasFDerivAt (fun x => pot i σ μ Y S g x t)
      (∫ p, g p • extD i σ (x0 - Y p) (t - S p) ∂μ) x0 := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound hx
  have hball : Metric.ball x0 ((R - x0 i) / 2) ∈ 𝓝 x0 := Metric.ball_mem_nhds _ (by linarith)
  have hbound : ∀ p, ∀ x ∈ Metric.ball x0 ((R - x0 i) / 2),
      ‖g p • extD i σ (x - Y p) (t - S p)‖ ≤ d * C * ‖g p‖ := by
    intro p x hxb
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_extD_le_of i σ fun σ' => hC σ' x hxb p _)
      (norm_nonneg _)
  have hInt : Integrable (fun p => g p • extD i σ (x0 - Y p) (t - S p)) μ :=
    Integrable.mono' (h.integrable.norm.const_mul (d * C)) (h.aesm_extD σ x0 t)
      (Eventually.of_forall fun p => hbound p x0 (Metric.mem_ball_self (by linarith)))
  refine ⟨hInt, ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hball
    (Eventually.of_forall fun x => h.aesm_extP σ x t) (h.integrable_extP σ hx t)
    (h.aesm_extD σ x0 t) (Eventually.of_forall fun p => hbound p)
    (h.integrable.norm.const_mul (d * C)) (Eventually.of_forall fun p x _ => ?_)
  exact (hasFDerivAt_extP_space i hσ (Y p) (t - S p) x).mul_const (g p)

/-- **First space derivatives**: `∂ₖ pot σ = pot (σ with the `k`-th index bumped)` off the face. -/
theorem pot_pderiv (h : FaceData i R μ Y S g) {σ : Fin d → Fin 3} (hσ : ∀ j, σ j ≠ 2)
    {x : Fin d → ℝ} (hx : x i < R) (t : ℝ) (k : Fin d) :
    pderiv k (fun x => pot i σ μ Y S g x t) x =
      pot i (Function.update σ k (σ k + 1)) μ Y S g x t := by
  obtain ⟨hInt, hD⟩ := h.pot_hasFDerivAt hσ hx t
  unfold pderiv
  rw [hD.fderiv, ContinuousLinearMap.integral_apply hInt]
  unfold pot
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [_root_.smul_apply, extD_apply_single, smul_eq_mul, mul_comm]

lemma pot_differentiableAt (h : FaceData i R μ Y S g) {σ : Fin d → Fin 3} (hσ : ∀ j, σ j ≠ 2)
    {x : Fin d → ℝ} (hx : x i < R) (t : ℝ) :
    DifferentiableAt ℝ (fun x => pot i σ μ Y S g x t) x :=
  (h.pot_hasFDerivAt hσ hx t).2.differentiableAt

/-- **Second space derivatives**: `∂ₖ∂ₖ pot 0 = pot (2 at k)` off the face. -/
theorem pot_pderiv_pderiv (h : FaceData i R μ Y S g) {x : Fin d → ℝ} (hx : x i < R) (t : ℝ)
    (k : Fin d) :
    pderiv k (pderiv k (fun x => pot i (fun _ => 0) μ Y S g x t)) x =
      pot i (Function.update (fun _ => (0 : Fin 3)) k 2) μ Y S g x t := by
  classical
  set σ1 : Fin d → Fin 3 := Function.update (fun _ => (0 : Fin 3)) k 1
  have h0 : ∀ j : Fin d, ((fun _ => (0 : Fin 3)) : Fin d → Fin 3) j ≠ 2 := fun _ => by
    simp only; decide
  have h1 : ∀ j, σ1 j ≠ 2 := by
    intro j; by_cases hj : j = k
    · subst hj; simp [σ1]
    · simp [σ1, Function.update_of_ne hj]
  have hopen : IsOpen {x : Fin d → ℝ | x i < R} := isOpen_lt (continuous_apply i) continuous_const
  have heq : pderiv k (fun x => pot i (fun _ => 0) μ Y S g x t) =ᶠ[𝓝 x]
      fun x => pot i σ1 μ Y S g x t := by
    filter_upwards [hopen.mem_nhds hx] with x' hx'
    rw [h.pot_pderiv h0 hx' t k]
    rfl
  have : pderiv k (pderiv k (fun x => pot i (fun _ => 0) μ Y S g x t)) x =
      pderiv k (fun x => pot i σ1 μ Y S g x t) x := by
    conv_lhs => rw [pderiv, heq.fderiv_eq]
    rfl
  rw [this, h.pot_pderiv h1 hx t k]
  congr 1
  simp only [σ1, Function.update_self, Function.update_idem]
  rfl

/-- **Time derivative under the integral** (for every `t`, thanks to the zero extension). -/
theorem pot_hasDerivAt_time (h : FaceData i R μ Y S g) {x : Fin d → ℝ} (hx : x i < R) (t : ℝ) :
    HasDerivAt (fun t => pot i (fun _ => 0) μ Y S g x t)
      (∑ k, pot i (Function.update (fun _ => (0 : Fin 3)) k 2) μ Y S g x t) t := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound hx
  have hxb : x ∈ Metric.ball x ((R - x i) / 2) := Metric.mem_ball_self (by linarith)
  have hz : ∀ p, (x - Y p) i ≠ 0 := fun p => by
    rw [Pi.sub_apply, h.face p]; exact (sub_neg.mpr hx).ne
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t)
    (F := fun t p => extP i (fun _ => 0) (x - Y p) (t - S p) * g p)
    (F' := fun t p => extT i (x - Y p) (t - S p) * g p)
    (bound := fun p => d * C * ‖g p‖) univ_mem
    (Eventually.of_forall fun t => h.aesm_extP _ x t) (h.integrable_extP _ hx t)
    (h.aesm_extT x t)
    (Eventually.of_forall fun p t _ => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_extT_le i fun σ => hC σ x hxb p _) (norm_nonneg _))
    (h.integrable.norm.const_mul (d * C))
    (Eventually.of_forall fun p t _ =>
      (((hasDerivAt_extP_time i (hz p) (t - S p)).comp_sub_const t (S p)).mul_const (g p)))
  refine key.2.congr_deriv ?_
  unfold pot extT
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun k _ => h.integrable_extP _ hx t

/-- **The boundary potential solves the heat equation** `∂ₜ H = Δₓ H` at every point of the open
half-space `{xᵢ < R}`, for every time `t`. -/
theorem pot_heat_eq (h : FaceData i R μ Y S g) {x : Fin d → ℝ} (hx : x i < R) (t : ℝ) :
    deriv (fun t => pot i (fun _ => 0) μ Y S g x t) t =
      divergence (grad fun x => pot i (fun _ => 0) μ Y S g x t) x := by
  rw [(h.pot_hasDerivAt_time hx t).deriv]
  unfold divergence grad
  exact Finset.sum_congr rfl fun k _ => (h.pot_pderiv_pderiv hx t k).symm

/-- **Nonnegativity** of the boundary potential on the closed side `xᵢ ≤ R` for `g ≥ 0`. -/
theorem pot_nonneg (h : FaceData i R μ Y S g) (hg : 0 ≤ᵐ[μ] g) {x : Fin d → ℝ} (hx : x i ≤ R)
    (t : ℝ) : 0 ≤ pot i (fun _ => 0) μ Y S g x t := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg] with p hp
  refine mul_nonneg (extP_zero_nonneg i ?_ _) hp
  rw [Pi.sub_apply, h.face p]; linarith

end FaceData

end MathlibExt.GameTheory.MFGUniqueness
