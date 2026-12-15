/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Sharpness of the Born series radius: an exact rank-one Lippmann–Schwinger model

This module constructs an explicit scalar (rank-one) instance of the abstract Banach-space
`LippmannSchwingerSystem` of `MathlibExt.Analysis.Scattering.InverseBornSeries`, computes its
forward map, its Forward Born Series and its Closed-Form Inverse Born Series **exactly**, and
shows that both linear Born and the Inverse Born Series genuinely fail beyond the Born
threshold. The failure is then contrasted with the closed-form 3D Faddeev CGO recovery of
`MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D`, which has no Born smallness restriction.

## The model

For a coupling constant `g : ℂ`, `rankOneSystem g` is the system on `E = U = F = ℂ` with
`G(η) u = g η u`, `M(η) u = η u` and incident field `u₀ = 1`, so that the Lippmann–Schwinger
equation reads `u = 1 + g η u` and the first-Born operator is `K₁ η = η` (we take `K₁⁺ = id`).

## Main definitions

* `rankOneSystem g`: the scalar Lippmann–Schwinger system described above.
* `linInv`: the exact inverse `K₁⁺ = id` of the first-Born operator of `rankOneSystem g`.
* `invBornFieldClosedForm g ϕ n`: the closed form `1, g ϕ, 0, 0, …` of the inverse Born field
  terms.

## Main theorems

* `norm_G_rankOneSystem`: `‖G‖ = ‖g‖`, so the API's forward Born condition `‖G‖ ‖η‖ < 1` is
  exactly `‖g η‖ < 1`.
* `bornFieldTerm_rankOneSystem`, `forwardMap_rankOneSystem`: `(G η)^n u₀ = (g η)^n` and, for
  `‖g η‖ < 1`, the exact forward map `Φ(η) = η / (1 - g η)`.
* `not_summable_bornTerm_rankOneSystem`: the Forward Born Series diverges for `‖g η‖ ≥ 1`.
* `invBornTerm_rankOneSystem`: the Closed-Form Inverse Born terms are exactly geometric,
  `𝒦_{n+1}(ϕ) = (-g)^n ϕ^(n+1)` (this is `(-g)^(m-1) ϕ^m` with the 1-based index `m = n + 1`).
* `hasSum_invBornTerm_rankOneSystem`: for `‖g ϕ‖ < 1` the series sums to `ϕ / (1 + g ϕ)`.
* `not_tendsto_invBornTerm_rankOneSystem`, `not_summable_invBornTerm_rankOneSystem`: **exact
  divergence** for `‖g ϕ‖ ≥ 1`: the terms do not tend to `0`, so the series is not summable.
* `inverseBorn_recovers_rankOneSystem` / `inverseBorn_fails_rankOneSystem`: for a contrast in
  the forward radius `‖g η‖ < 1` with data `ϕ = Φ(η)`, the Inverse Born Series recovers `η`
  exactly iff the data lies in `‖g ϕ‖ < 1`; otherwise it diverges and `invBornSum = 0 ≠ η`.
* `linearBorn_relErr_rankOneSystem`: the linear Born relative error is
  `‖η_Born - η‖ / ‖η‖ = ‖g η‖ / ‖1 - g η‖ = ‖g ϕ‖`.
* `linearBorn_relErr_data_rankOneSystem`: relative to the data, `‖η_Born - η‖ / ‖ϕ‖ = ‖g η‖`.
* `exists_scalar_born_failure`: for every `B`, a contrast in the forward radius with
  `‖g ϕ‖ > B`, `‖g ϕ‖ ≥ 1`, divergent Inverse Born Series, and linear Born relative error `> B`.
* `scalar_born_failure_and_cgo_recovery`: for every `B > 0`, the conjunction of the scalar
  linear/series Born failure above with
  `FaddeevCGOInversion3D.exists_beyond_born_radius_cgo_recovery_witness`.

## Fidelity notes

* The linear Born reconstruction is `η_Born = K₁⁺ ϕ = ϕ`, and its relative error with respect
  to the true contrast is `‖ϕ - η‖ / ‖η‖ = ‖g η‖ / ‖1 - g η‖`, **not** `‖g η‖` as stated in the
  original task description. The quantity `‖g η‖` is the relative error measured against the
  data, `‖ϕ - η‖ / ‖ϕ‖`; both identities are proved. The error is unbounded as `g η → 1`.
* `totalField`/`forwardMap` are defined in the API as `tsum`s, so their closed forms are only
  proved (and only meaningful) inside the forward radius `‖g η‖ < 1`.
* The contrast theorem proves *scalar* Born failure together with *3D* CGO recovery as a
  conjunction; it does not claim divergence of the 3D Born series.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness

open Filter Topology MeasureTheory FourierTransform Metric Set
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: The rank-one Lippmann–Schwinger system and its forward map -/

section Forward

/-- The scalar (rank-one) Lippmann–Schwinger system `u = 1 + g η u`, `Φ(η) = η u`
on `E = U = F = ℂ`. -/
def rankOneSystem (g : ℂ) : LippmannSchwingerSystem ℂ ℂ ℂ ℂ where
  G := g • ContinuousLinearMap.mul ℂ ℂ
  M := ContinuousLinearMap.mul ℂ ℂ
  u₀ := 1

/-- The exact inverse `K₁⁺ = id` of the first-Born operator `K₁ η = η` of `rankOneSystem g`. -/
def linInv : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ

variable (g : ℂ)

@[simp] lemma rankOneSystem_G_apply (η u : ℂ) : (rankOneSystem g).G η u = g * η * u := by
  simp [rankOneSystem, mul_assoc]

@[simp] lemma rankOneSystem_M_apply (η u : ℂ) : (rankOneSystem g).M η u = η * u := by
  simp [rankOneSystem]

@[simp] lemma rankOneSystem_u₀ : (rankOneSystem g).u₀ = 1 := rfl

@[simp] lemma linInv_apply (ϕ : ℂ) : linInv ϕ = ϕ := rfl

/-- The first-Born operator of `rankOneSystem g` is the identity. -/
@[simp] lemma firstBorn_rankOneSystem (η : ℂ) : (rankOneSystem g).firstBorn η = η := by
  simp

/-- `K₁⁺ = id` is an exact left inverse of the first-Born operator. -/
lemma linInv_firstBorn (η : ℂ) : linInv ((rankOneSystem g).firstBorn η) = η := by
  simp

/-- The operator norm of the coupling map is `‖g‖`, so the API's forward Born condition
`‖G‖ · ‖η‖ < 1` is exactly `‖g η‖ < 1`. -/
theorem norm_G_rankOneSystem : ‖(rankOneSystem g).G‖ = ‖g‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun η => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [rankOneSystem_G_apply, norm_mul, norm_mul]
  · have h1 : ‖(rankOneSystem g).G 1 1‖ ≤ ‖(rankOneSystem g).G‖ * ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ :=
      ((rankOneSystem g).G 1).le_opNorm 1 |>.trans
        (by gcongr; exact (rankOneSystem g).G.le_opNorm 1)
    simpa using h1

/-- The iterated scattering fields are `(G η)^n u₀ = (g η)^n`. -/
theorem bornFieldTerm_rankOneSystem (n : ℕ) (η : ℂ) :
    (rankOneSystem g).bornFieldTerm n η = (g * η) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [LippmannSchwingerSystem.bornFieldTerm_succ, ih,
      rankOneSystem_G_apply, pow_succ']

/-- The Born scattering terms are `M(η) ((G η)^n u₀) = η (g η)^n`. -/
theorem bornTerm_rankOneSystem (n : ℕ) (η : ℂ) :
    (rankOneSystem g).bornTerm n η = η * (g * η) ^ n := by
  rw [LippmannSchwingerSystem.bornTerm, bornFieldTerm_rankOneSystem, rankOneSystem_M_apply]

/-- Exact total field `u(η) = 1 / (1 - g η)` inside the forward radius `‖g η‖ < 1`. -/
theorem totalField_rankOneSystem {η : ℂ} (h : ‖g * η‖ < 1) :
    (rankOneSystem g).totalField η = (1 - g * η)⁻¹ := by
  rw [LippmannSchwingerSystem.totalField]
  simp_rw [bornFieldTerm_rankOneSystem]
  exact tsum_geometric_of_norm_lt_one h

/-- **Exact forward map** `Φ(η) = η / (1 - g η)` inside the forward radius `‖g η‖ < 1`. -/
theorem forwardMap_rankOneSystem {η : ℂ} (h : ‖g * η‖ < 1) :
    (rankOneSystem g).forwardMap η = η / (1 - g * η) := by
  rw [LippmannSchwingerSystem.forwardMap, totalField_rankOneSystem g h, rankOneSystem_M_apply,
    div_eq_mul_inv]

/-- **Divergence of the Forward Born Series** for `‖g η‖ ≥ 1` and `η ≠ 0`. -/
theorem not_summable_bornTerm_rankOneSystem {η : ℂ} (hη : η ≠ 0) (h : 1 ≤ ‖g * η‖) :
    ¬ Summable fun n => (rankOneSystem g).bornTerm n η := by
  intro hs
  have ht := (hs.tendsto_atTop_zero).norm
  rw [norm_zero] at ht
  have hle : ∀ n : ℕ, ‖η‖ ≤ ‖(rankOneSystem g).bornTerm n η‖ := fun n => by
    rw [bornTerm_rankOneSystem, norm_mul, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h)
  have h0 : ‖η‖ ≤ 0 := ge_of_tendsto' ht hle
  exact hη (norm_le_zero_iff.mp h0)

end Forward

/-! ### Section 2: Exact closed form of the Inverse Born Series -/

section Inverse

variable (g : ℂ)

/-- Closed form `1, g ϕ, 0, 0, …` of the inverse Born field terms `u_n(ϕ)`. -/
def invBornFieldClosedForm (ϕ : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else if n = 1 then g * ϕ else 0

@[simp] lemma invBornFieldClosedForm_zero (ϕ : ℂ) : invBornFieldClosedForm g ϕ 0 = 1 := by
  simp [invBornFieldClosedForm]

@[simp] lemma invBornFieldClosedForm_one (ϕ : ℂ) : invBornFieldClosedForm g ϕ 1 = g * ϕ := by
  simp [invBornFieldClosedForm]

lemma invBornFieldClosedForm_of_two_le (ϕ : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    invBornFieldClosedForm g ϕ n = 0 := by
  unfold invBornFieldClosedForm
  split_ifs <;> first | rfl | omega

/-- **Exact closed form of the Closed-Form Inverse Born recursion** for `rankOneSystem g` with
`K₁⁺ = id`: `u_0 = 1`, `u_1 = g ϕ`, `u_n = 0` for `n ≥ 2`, and `𝒦_{n+1}(ϕ) = (-g)^n ϕ^(n+1)`. -/
theorem invBornPair_rankOneSystem (ϕ : ℂ) (n : ℕ) :
    (rankOneSystem g).invBornField linInv ϕ n = invBornFieldClosedForm g ϕ n ∧
      (rankOneSystem g).invBornTerm linInv ϕ n = (-g) ^ n * ϕ ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [invBornFieldClosedForm]
    | succ n =>
      have hu : (rankOneSystem g).invBornField linInv ϕ (n + 1) =
          invBornFieldClosedForm g ϕ (n + 1) := by
        rw [LippmannSchwingerSystem.invBornField_succ]
        rcases n with _ | m
        · simp [invBornFieldClosedForm]
        · rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hrest : ∑ j ∈ Finset.range m, (rankOneSystem g).G
              ((rankOneSystem g).invBornTerm linInv ϕ j)
              ((rankOneSystem g).invBornField linInv ϕ (m + 1 - j)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            rw [(ih (m + 1 - j) (by omega)).1,
              invBornFieldClosedForm_of_two_le g ϕ (m + 1 - j) (by omega), map_zero]
          rw [hrest, zero_add, show m + 1 - m = 1 by omega, Nat.sub_self,
            (ih 1 (by omega)).1, (ih 0 (by omega)).1, (ih m (by omega)).2,
            (ih (m + 1) (by omega)).2, invBornFieldClosedForm_of_two_le g ϕ (m + 1 + 1) (by omega),
            invBornFieldClosedForm_zero, invBornFieldClosedForm_one, rankOneSystem_G_apply,
            rankOneSystem_G_apply]
          ring
      refine ⟨hu, ?_⟩
      rw [LippmannSchwingerSystem.invBornTerm_succ, Finset.sum_range_succ]
      have hrest : ∑ j ∈ Finset.range n, (rankOneSystem g).M
          ((rankOneSystem g).invBornTerm linInv ϕ j)
          ((rankOneSystem g).invBornField linInv ϕ (n + 1 - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hfield : (rankOneSystem g).invBornField linInv ϕ (n + 1 - j) = 0 := by
          by_cases hj0 : j = 0
          · subst hj0
            rw [Nat.sub_zero, hu, invBornFieldClosedForm_of_two_le g ϕ (n + 1) (by omega)]
          · rw [(ih (n + 1 - j) (by omega)).1,
              invBornFieldClosedForm_of_two_le g ϕ (n + 1 - j) (by omega)]
        rw [hfield, map_zero]
      have h1 : (rankOneSystem g).invBornField linInv ϕ 1 = g * ϕ := by
        rcases n with _ | m
        · simpa using hu
        · rw [(ih 1 (by omega)).1, invBornFieldClosedForm_one]
      rw [hrest, zero_add, show n + 1 - n = 1 by omega, h1, (ih n (by omega)).2,
        rankOneSystem_M_apply, linInv_apply]
      ring

/-- **Exact geometric Inverse Born terms:** `𝒦_{n+1}(ϕ) = (-g)^n ϕ^(n+1)`. -/
theorem invBornTerm_rankOneSystem (ϕ : ℂ) (n : ℕ) :
    (rankOneSystem g).invBornTerm linInv ϕ n = (-g) ^ n * ϕ ^ (n + 1) :=
  (invBornPair_rankOneSystem g ϕ n).2

lemma invBornTerm_rankOneSystem_eq_geom (ϕ : ℂ) (n : ℕ) :
    (rankOneSystem g).invBornTerm linInv ϕ n = ϕ * (-(g * ϕ)) ^ n := by
  rw [invBornTerm_rankOneSystem, neg_mul_eq_neg_mul, mul_pow, pow_succ]
  ring

lemma norm_invBornTerm_rankOneSystem (ϕ : ℂ) (n : ℕ) :
    ‖(rankOneSystem g).invBornTerm linInv ϕ n‖ = ‖ϕ‖ * ‖g * ϕ‖ ^ n := by
  rw [invBornTerm_rankOneSystem_eq_geom, norm_mul, norm_pow, norm_neg]

/-- **Convergence inside the threshold:** for `‖g ϕ‖ < 1` the Inverse Born Series sums to
`ϕ / (1 + g ϕ)`. -/
theorem hasSum_invBornTerm_rankOneSystem {ϕ : ℂ} (h : ‖g * ϕ‖ < 1) :
    HasSum (fun n => (rankOneSystem g).invBornTerm linInv ϕ n) (ϕ / (1 + g * ϕ)) := by
  have hgeom := (hasSum_geometric_of_norm_lt_one (ξ := -(g * ϕ)) (by rwa [norm_neg])).mul_left ϕ
  simp_rw [← invBornTerm_rankOneSystem_eq_geom, sub_neg_eq_add] at hgeom
  rwa [div_eq_mul_inv]

/-- **Exact divergence beyond the threshold:** for `‖g ϕ‖ ≥ 1` the Inverse Born terms do not
tend to `0`. -/
theorem not_tendsto_invBornTerm_rankOneSystem {ϕ : ℂ} (h : 1 ≤ ‖g * ϕ‖) :
    ¬ Tendsto (fun n => (rankOneSystem g).invBornTerm linInv ϕ n) atTop (𝓝 0) := by
  intro ht
  have hϕ : ϕ ≠ 0 := by
    rintro rfl
    rw [mul_zero, norm_zero] at h
    linarith
  have htn := ht.norm
  rw [norm_zero] at htn
  have hle : ∀ n : ℕ, ‖ϕ‖ ≤ ‖(rankOneSystem g).invBornTerm linInv ϕ n‖ := fun n => by
    rw [norm_invBornTerm_rankOneSystem]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h)
  have h0 : ‖ϕ‖ ≤ 0 := ge_of_tendsto' htn hle
  exact hϕ (norm_le_zero_iff.mp h0)

/-- **Exact divergence beyond the threshold:** for `‖g ϕ‖ ≥ 1` the Inverse Born Series is not
summable, and hence its `tsum` reconstruction is `0`. -/
theorem not_summable_invBornTerm_rankOneSystem {ϕ : ℂ} (h : 1 ≤ ‖g * ϕ‖) :
    ¬ Summable fun n => (rankOneSystem g).invBornTerm linInv ϕ n := fun hs =>
  not_tendsto_invBornTerm_rankOneSystem g h hs.tendsto_atTop_zero

theorem invBornSum_rankOneSystem_of_one_le {ϕ : ℂ} (h : 1 ≤ ‖g * ϕ‖) :
    (rankOneSystem g).invBornSum linInv ϕ = 0 :=
  tsum_eq_zero_of_not_summable (not_summable_invBornTerm_rankOneSystem g h)

end Inverse

/-! ### Section 3: Recovery versus failure for actual scattering data -/

section Data

variable (g : ℂ)

lemma one_sub_ne_zero_of_norm_lt_one {η : ℂ} (h : ‖g * η‖ < 1) : 1 - g * η ≠ 0 := by
  intro h0
  rw [← sub_eq_zero.mp h0, norm_one] at h
  exact lt_irrefl _ h

/-- The data-side Born parameter: `g Φ(η) = g η / (1 - g η)`. -/
theorem mul_forwardMap_rankOneSystem {η : ℂ} (h : ‖g * η‖ < 1) :
    g * (rankOneSystem g).forwardMap η = g * η / (1 - g * η) := by
  rw [forwardMap_rankOneSystem g h, mul_div_assoc]

/-- **Exact recovery inside the threshold:** if `‖g η‖ < 1` and the data `ϕ = Φ(η)` satisfy
`‖g ϕ‖ < 1`, the Inverse Born Series converges to `η`. -/
theorem inverseBorn_recovers_rankOneSystem {η : ℂ} (h : ‖g * η‖ < 1)
    (hdata : ‖g * (rankOneSystem g).forwardMap η‖ < 1) :
    HasSum (fun n => (rankOneSystem g).invBornTerm linInv ((rankOneSystem g).forwardMap η) n)
      η := by
  have hs := hasSum_invBornTerm_rankOneSystem g hdata
  have h1 := one_sub_ne_zero_of_norm_lt_one g h
  have heq : (rankOneSystem g).forwardMap η / (1 + g * (rankOneSystem g).forwardMap η) = η := by
    rw [forwardMap_rankOneSystem g h]
    have h2 : 1 + g * (η / (1 - g * η)) = (1 - g * η)⁻¹ := by
      field_simp
      ring
    rw [h2, div_inv_eq_mul, div_mul_cancel₀ _ h1]
  rwa [heq] at hs

/-- **Exact failure beyond the threshold:** if `η ≠ 0`, `‖g η‖ < 1` but `‖g Φ(η)‖ ≥ 1`, the
Inverse Born Series of the exact data diverges and its reconstruction `invBornSum` is `0 ≠ η`. -/
theorem inverseBorn_fails_rankOneSystem {η : ℂ} (hη : η ≠ 0)
    (hdata : 1 ≤ ‖g * (rankOneSystem g).forwardMap η‖) :
    ¬ Summable (fun n =>
        (rankOneSystem g).invBornTerm linInv ((rankOneSystem g).forwardMap η) n) ∧
      (rankOneSystem g).invBornSum linInv ((rankOneSystem g).forwardMap η) ≠ η := by
  refine ⟨not_summable_invBornTerm_rankOneSystem g hdata, ?_⟩
  rw [invBornSum_rankOneSystem_of_one_le g hdata]
  exact hη.symm

/-- The linear Born reconstruction `η_Born = K₁⁺ ϕ` is the zeroth Inverse Born term. -/
lemma linearBorn_eq_invBornTerm_zero (ϕ : ℂ) :
    (rankOneSystem g).invBornTerm linInv ϕ 0 = linInv ϕ :=
  LippmannSchwingerSystem.invBornTerm_zero _ _ _

/-- Exact linear Born error: `K₁⁺ Φ(η) - η = g η Φ(η)`. -/
theorem linearBorn_sub_rankOneSystem {η : ℂ} (h : ‖g * η‖ < 1) :
    linInv ((rankOneSystem g).forwardMap η) - η = g * η * (rankOneSystem g).forwardMap η := by
  have h1 := one_sub_ne_zero_of_norm_lt_one g h
  have hϕ : η / (1 - g * η) * (1 - g * η) = η := div_mul_cancel₀ _ h1
  rw [linInv_apply, forwardMap_rankOneSystem g h]
  linear_combination hϕ

/-- **Exact linear Born relative error** (relative to the true contrast):
`‖η_Born - η‖ / ‖η‖ = ‖g η‖ / ‖1 - g η‖ = ‖g Φ(η)‖`. -/
theorem linearBorn_relErr_rankOneSystem {η : ℂ} (hη : η ≠ 0) (h : ‖g * η‖ < 1) :
    ‖linInv ((rankOneSystem g).forwardMap η) - η‖ / ‖η‖ = ‖g * η‖ / ‖1 - g * η‖ ∧
      ‖linInv ((rankOneSystem g).forwardMap η) - η‖ / ‖η‖ =
        ‖g * (rankOneSystem g).forwardMap η‖ := by
  have hn : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
  have hkey : ‖linInv ((rankOneSystem g).forwardMap η) - η‖ / ‖η‖ =
      ‖g * (rankOneSystem g).forwardMap η‖ := by
    rw [linearBorn_sub_rankOneSystem g h, mul_comm g η, mul_assoc, norm_mul,
      mul_div_cancel_left₀ _ hn]
  refine ⟨?_, hkey⟩
  rw [hkey, mul_forwardMap_rankOneSystem g h, norm_div]

/-- **Linear Born relative error measured against the data:** `‖η_Born - η‖ / ‖ϕ‖ = ‖g η‖`.
This is the identity `|η_Born - η| / |·| = |g η|` of the original task description, with the
data `ϕ = η_Born` (not the contrast `η`) in the denominator. -/
theorem linearBorn_relErr_data_rankOneSystem {η : ℂ} (hη : η ≠ 0) (h : ‖g * η‖ < 1) :
    ‖linInv ((rankOneSystem g).forwardMap η) - η‖ / ‖(rankOneSystem g).forwardMap η‖ =
      ‖g * η‖ := by
  have h1 := one_sub_ne_zero_of_norm_lt_one g h
  have hϕ : (rankOneSystem g).forwardMap η ≠ 0 := by
    rw [forwardMap_rankOneSystem g h]
    exact div_ne_zero hη h1
  rw [linearBorn_sub_rankOneSystem g h, norm_mul,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hϕ)]

/-- **Explicit scalar Born failure for every bound `B`:** for every nonzero coupling `g` and every
`B`, there is a nonzero contrast `η` inside the forward radius `‖g η‖ < 1` whose exact data
`ϕ = Φ(η)` satisfy `‖g ϕ‖ > B` and `‖g ϕ‖ ≥ 1`, whose Inverse Born Series diverges with
reconstruction `invBornSum = 0 ≠ η`, and whose linear Born relative error exceeds `B`. -/
theorem exists_scalar_born_failure {g : ℂ} (hg : g ≠ 0) (B : ℝ) :
    ∃ η : ℂ, η ≠ 0 ∧ ‖g * η‖ < 1 ∧
      B < ‖g * (rankOneSystem g).forwardMap η‖ ∧ 1 ≤ ‖g * (rankOneSystem g).forwardMap η‖ ∧
      ¬ Summable (fun n =>
        (rankOneSystem g).invBornTerm linInv ((rankOneSystem g).forwardMap η) n) ∧
      (rankOneSystem g).invBornSum linInv ((rankOneSystem g).forwardMap η) ≠ η ∧
      B < ‖linInv ((rankOneSystem g).forwardMap η) - η‖ / ‖η‖ := by
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = max B 0 + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by have := le_max_right B 0; linarith
  have hbB : B < b := by have := le_max_left B 0; linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = b / (1 + b) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have ht1 : t < 1 := by rw [ht_def, div_lt_one (by linarith)]; linarith
  set η : ℂ := (t : ℂ) / g with hη_def
  have hgη : g * η = (t : ℂ) := by rw [hη_def, mul_div_cancel₀ _ hg]
  have hη0 : η ≠ 0 := div_ne_zero (by exact_mod_cast ht0.ne') hg
  have hnorm : ‖g * η‖ < 1 := by
    rw [hgη, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
  have hreal : t / (1 - t) = b := by
    rw [div_eq_iff (sub_pos.mpr ht1).ne', ht_def]
    have h1b : (1 + b) ≠ 0 := by linarith
    field_simp
    ring
  have hgϕ : g * (rankOneSystem g).forwardMap η = (b : ℂ) := by
    rw [mul_forwardMap_rankOneSystem g hnorm, hgη, ← hreal, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one]
  have hnϕ : ‖g * (rankOneSystem g).forwardMap η‖ = b := by
    rw [hgϕ, Complex.norm_real, Real.norm_of_nonneg hb0.le]
  have hfail := inverseBorn_fails_rankOneSystem g hη0 (by rw [hnϕ]; exact hb1)
  refine ⟨η, hη0, hnorm, by rw [hnϕ]; exact hbB, by rw [hnϕ]; exact hb1, hfail.1, hfail.2, ?_⟩
  rw [(linearBorn_relErr_rankOneSystem g hη0 hnorm).2, hnϕ]
  exact hbB

end Data

/-! ### Section 4: Contrast with closed-form 3D Faddeev CGO recovery -/

section Contrast

/-- **Scalar Born failure versus 3D Faddeev CGO recovery.** For every nonzero coupling `g`,
every nonzero wavenumber `k` and every `B > 0`:
1. (scalar Lippmann–Schwinger model `rankOneSystem g`) there is a nonzero contrast `η` inside
   the forward radius whose exact data `ϕ = Φ(η)` lie strictly beyond the Inverse Born threshold
   (`‖g ϕ‖ > B`, `‖g ϕ‖ ≥ 1`), for which the Inverse Born Series diverges, its reconstruction is
   `0 ≠ η`, and the linear Born relative error exceeds `B`; and
2. (3D Faddeev CGO, `exists_beyond_born_radius_cgo_recovery_witness`) there is an explicit
   3D contrast on `closedBall 0 1` with Born parameter `k² √(1 / (2π)) ‖η₀‖₂ > B` whose Fourier
   transform is recovered in closed form by the CGO scattering transform and which is uniquely
   determined by its CGO data.
Only the scalar Born failure is proved here; no divergence claim is made for the 3D Born
series. -/
theorem scalar_born_failure_and_cgo_recovery {g : ℂ} (hg : g ≠ 0) {k : ℝ} (hk : k ≠ 0)
    {B : ℝ} (hB : 0 < B) :
    (∃ η : ℂ, η ≠ 0 ∧ ‖g * η‖ < 1 ∧
      B < ‖g * (rankOneSystem g).forwardMap η‖ ∧ 1 ≤ ‖g * (rankOneSystem g).forwardMap η‖ ∧
      ¬ Summable (fun n =>
        (rankOneSystem g).invBornTerm linInv ((rankOneSystem g).forwardMap η) n) ∧
      (rankOneSystem g).invBornSum linInv ((rankOneSystem g).forwardMap η) ≠ η ∧
      B < ‖linInv ((rankOneSystem g).forwardMap η) - η‖ / ‖η‖) ∧
    (let X : Set R3 := Metric.closedBall (0 : R3) 1
     let hX : MeasurableSet X := isClosed_closedBall.measurableSet
     ∃ (η₀ : LInfR3 X) (η₀_L2 : SupportedL2 X hX),
      (∀ᵐ x ∂((volume : Measure R3).restrict X), (η₀ : R3 → ℂ) x = (η₀_L2 : L2R 3) x) ∧
      B < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * ‖η₀_L2‖ ∧
      (∀ ξ : R3, Tendsto (fun s : ℝ =>
          ((k ^ 2 : ℝ) : ℂ)⁻¹ *
            cgoScatteringTransform hX zero_lt_one Subset.rfl k η₀ ξ s
              (by norm_num : 2 * (1 : ℝ) < 3))
        atTop (𝓝 (𝓕 (contrastExt X η₀) ((2 * Real.pi)⁻¹ • ξ)))) ∧
      (∀ η₁ : LInfR3 X,
        (∀ ξ : R3, ∀ᶠ s in atTop,
          cgoScatteringTransform hX zero_lt_one Subset.rfl k η₁ ξ s
              (by norm_num : 2 * (1 : ℝ) < 3) =
            cgoScatteringTransform hX zero_lt_one Subset.rfl k η₀ ξ s
              (by norm_num : 2 * (1 : ℝ) < 3)) →
        η₁ = η₀)) :=
  ⟨exists_scalar_born_failure hg B, exists_beyond_born_radius_cgo_recovery_witness hk hB⟩

end Contrast

end MathlibExt.Analysis.Scattering.BornSeriesRadiusSharpness
