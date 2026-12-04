/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardKet

/-!
# The spinning Ward–Casimir identity (P39-C4b)

#116 (`Bootstrap3DHRSpinningWardKet`) built the unique spin-`ℓ` three-point Ward ket
`ψ_n(x)` and named `HRWardCompletenessSpin ℓ`: the pinned Hogervorst–Rychkov rows
`a n m = ∑_j ⟨P_j|P_j⟩ legCoeff j m` (`P_j` the total-spin sectors of `ψ_n(e₃)`) solve the
`d = 3` Casimir equation. This module mirrors the scalar pair #109 → #113 at spin `ℓ`.

## C4b-1: the spinning Ward–Casimir recursion (proved, every level, every point)

* `sum_lRot_lRot`, `casW_apply`, `sum_xW_kP`: the quadratic Casimir on spinning states,
  `∑_μ P_μ K_μ u = (2n(Δ + n - 1) - n(n+1) - ℓ(ℓ+1)) u - ½ casW u` for `u` symmetric traceless of
  degree `n` (`casW = ∑ M_{αβ}²`, `M = L + S`); the `y²∇²` terms cancel between `P·K` and `L²`.
* `wCS_eq` (ket side) and `wQS_add_two` (bra side, the stabiliser `T(e₃)` and
  `[K_β, P_α] = 2(δ(Δ + D) - M_{βα})`) give `Q_{m+2} = A(x) Q_m + S_m` exactly as for the scalar.
* `wardCasimirSpin_recursion`: with #109's Cayley–Hamilton elimination (`A = T(e₃)T(x)`),
  `c_k - e₁ c_{k-2} + e₂ c_{k-4} - e₃ c_{k-6} = ⟨T(x), S-terms⟩`,
  `c_k = (2k(Δ + k - 1) - k(k+1) - ℓ(ℓ+1)) W_k - ½ ⟨ψ_k(e₃)|casW ψ_k(x)⟩`, only `Δ > ℓ + 1` used.

## C4b-2: from the recursion to the Casimir equation

* `casEqn_spin_eq_om_ekPolyS`: the spin-`ℓ` Dolan–Osborn factor (#113's `casEqn_eq_om_ekPoly`
  plus the `ℓ(ℓ+1)` shift of the Casimir eigenvalue).
* `SpinWardAddition ℓ` (**named Prop**): the spinning addition theorem. `ψ_n(e₃)` splits into
  total-spin sectors and, at unit `x = (sin θ, 0, cos θ)`,
  `⟨P_j|ψ_n(x)⟩ = ⟨P_j|P_j⟩ P_j(cos θ)`, `⟨P_j|M_{αβ}ψ_n(x)⟩ = ⟨P_j|P_j⟩ (e₃_α x_β - e₃_β x_α)
  P_j'(cos θ)`. It is SO(3) representation theory only (no Ward or Casimir content); exact sympy
  check at `ℓ = 2`, levels `0, 2`, two rational points, with a sign-flip plant that fails.
* `ekPolyS_eq_zero`, `casEqn_wzA`: under the Prop, the plane recursion is `E_k(cos θ) = 0` for all
  `θ`, hence every Casimir equation holds; `bA_odd_spin`, `bA_odd_level`, `wzA_support`: the
  spin-`ℓ` support (odd spins drop out for even `ℓ`: `ψ_n(-x) = ψ_n(x)`, `P_j(-1) = (-1)^j`);
  `ward0_e3_ne_zero`, `spinBlockA_levelSum_zero_pos`: `levelSum 0 > 0`.
* `hrWardCompletenessSpin_of_addition`: **`HRWardCompletenessSpin ℓ` for every even `ℓ`** from
  `SpinWardAddition ℓ` (no non-resonance used); corollaries `hrVermaCompleteness_of_addition`,
  `radialGegenbauerPositivity_of_addition`, and the `Λ = 7` headline
  `bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_addition`, resting on
  `CasimirFormalB2Exact` (`ℓ ≥ 6`) and `SpinWardAddition ℓ` (even `ℓ ≥ 2`) only.

## Not proved here

`SpinWardAddition ℓ` itself: rotation covariance `ψ_n(Rx) = R ψ_n(x)` (from `spinWardKet_unique`)
plus the fact that a zonal spin-`j` vector `v` has `⟨v|R_θ v⟩ = ⟨v|v⟩ P_j(cos θ)`, and the existence
of the sector decomposition of the zonal state `ψ_n(e₃)`.
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

namespace VermaSpin

open MvPolynomial VermaPoly Function

variable {ℓ : ℕ}

/-! ## A. The quadratic Casimir on spinning states -/

/-- `∑_{αβ} L_{αβ}² f = 2 y² ∇² f - 2 E(E + 1) f` (orbital Casimir). -/
theorem sum_lRot_lRot (f : V) :
    ∑ α : Fin 3, ∑ β : Fin 3, lRot α β (lRot α β f) =
      C 2 * (x2 * lap f) - C 2 * eul (eul f) - C 2 * eul f := by
  simp only [lRot, eul_apply, lap_apply, x2, Fin.sum_univ_three, map_sub, map_add,
    Derivation.leibniz, pderiv_X, smul_eq_mul]
  simp only [Pi.single_apply, Fin.isValue]
  simp (config := { decide := true }) only [ite_true, ite_false, pderiv_comm (1 : Fin 3) 0,
    pderiv_comm (2 : Fin 3) 0, pderiv_comm (2 : Fin 3) 1, map_ofNat]
  ring


/-- `K_μ` on spinning states in the physical normalisation, `K = 2Δ · kW` (`t = 1/(2Δ)`). -/
def kP (Δ : ℝ) (μ : Fin 3) : Module.End ℝ (W ℓ) := (2 * Δ) • kW (1 / (2 * Δ)) μ

theorem kP_apply (Δ : ℝ) (μ : Fin 3) (u : W ℓ) : kP Δ μ u = (2 * Δ) • kW (1 / (2 * Δ)) μ u := rfl

/-- `[K_μ, P_ρ] = 2 δ_{μρ} (Δ + D) - 2 M_{μρ}` on spinning states. -/
theorem kP_xW {Δ : ℝ} (hΔ : Δ ≠ 0) (μ ρ : Fin 3) (u : W ℓ) :
    kP Δ μ (xW ρ u) = xW ρ (kP Δ μ u) + (if μ = ρ then (2 * Δ) • u + (2 : ℝ) • eW u else 0) -
      (2 : ℝ) • mW μ ρ u := by
  have h1 : (2 * Δ) * (2 * (1 / (2 * Δ))) = 2 := by field_simp
  simp only [kP_apply, kW_xW, map_smul, smul_add, smul_sub, smul_smul, h1]
  split_ifs <;> simp only [smul_add, smul_smul, h1, smul_zero]

/-- The Ward identity matrix form: `R_μ = ∑_α T(x)_{μα} P_α`. -/
theorem wRW_eq_sum (x : Fin 3 → ℝ) (μ : Fin 3) (u : W ℓ) :
    wRW x μ u = ∑ α : Fin 3, tW x μ α • xW α u := by
  funext a
  rw [wRW_apply']
  simp only [Finset.sum_apply, Pi.smul_apply, xW_apply, smul_eq_C_mul, tW, xx,
    Fin.sum_univ_three]
  fin_cases μ <;> simp <;> ring

/-- The physical Ward step: `K_μ ψ_{n+2}(x) = R_μ ψ_n(x)`. -/
theorem kP_spinWardKet {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (n : ℕ) (μ : Fin 3) :
    kP Δ μ (spinWardKet (ℓ := ℓ) Δ x (n + 2)) = wRW x μ (spinWardKet Δ x n) := by
  obtain ⟨-, -, -, h2⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  have hΔ0 : Δ ≠ 0 := by have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; exact ne_of_gt (by linarith)
  rw [kP_apply, h2, smul_smul, mul_one_div_cancel (mul_ne_zero two_ne_zero hΔ0), one_smul]

/-- The level below: `ψ_{m-2}(x)` for `m ≥ 2`, else `0`. -/
def wPrevS (Δ : ℝ) (x : Fin 3 → ℝ) (m : ℕ) : W ℓ :=
  if 2 ≤ m then spinWardKet Δ x (m - 2) else 0

theorem wPrevS_add_two (Δ : ℝ) (x : Fin 3 → ℝ) (m : ℕ) :
    wPrevS (ℓ := ℓ) Δ x (m + 2) = spinWardKet Δ x m := by
  simp [wPrevS]

theorem kP_spinWardKet_prev {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (m : ℕ)
    (μ : Fin 3) :
    kP Δ μ (spinWardKet (ℓ := ℓ) Δ x m) = wRW x μ (wPrevS Δ x m) := by
  obtain ⟨-, h0, h1, -⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  rcases m with _ | _ | m
  · simp only [wPrevS, show ¬ 2 ≤ 0 by omega, ite_false, map_zero, h0, kP_apply]
    rw [show ward0 (ℓ := ℓ) x = fun b => C (tens (zh ℓ x) b) from rfl, kW_const, smul_zero]
  · simp only [wPrevS, show ¬ 2 ≤ 0 + 1 by omega, ite_false, map_zero, kP_apply, h1, smul_zero]
  · rw [wPrevS_add_two, kP_spinWardKet hΔ]

/-- The cross term of `(L + S)²`: `∑_{αβ} S_{αβ} L_{αβ} u = 2 ∑_{μν} y_μ S_{μν} ∂_ν u`. -/
theorem sum_sAct_lRot (u : W ℓ) (a : Fin ℓ → Fin 3) :
    ∑ α : Fin 3, ∑ β : Fin 3, sAct α β (fun b => lRot α β (u b)) a =
      2 * ∑ μ : Fin 3, ∑ ν : Fin 3, X μ * sAct μ ν (fun b => pderiv ν (u b)) a := by
  have e : ∀ α β : Fin 3, sAct α β (fun b => lRot α β (u b)) a =
      X α * sAct α β (fun b => pderiv β (u b)) a - X β * sAct α β (fun b => pderiv α (u b)) a :=
    fun α β => by simp only [lRot, sAct_fun_sub, sAct_fun_mul_left]
  simp only [e, Finset.sum_sub_distrib]
  have e2 : ∑ α : Fin 3, ∑ β : Fin 3, X β * sAct α β (fun b => pderiv α (u b)) a =
      -∑ μ : Fin 3, ∑ ν : Fin 3, X μ * sAct μ ν (fun b => pderiv ν (u b)) a := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [sAct_antisymm]; ring
  rw [e2]; ring

/-- **The total rotation Casimir in components:**
`casW = ∑ L² + 4 ∑_{μν} y_μ S_{μν} ∂_ν + ∑ S²`. -/
theorem casW_apply (u : W ℓ) (a : Fin ℓ → Fin 3) :
    casW u a = ∑ α : Fin 3, ∑ β : Fin 3, lRot α β (lRot α β (u a)) +
      4 * ∑ μ : Fin 3, ∑ ν : Fin 3, X μ * sAct μ ν (fun b => pderiv ν (u b)) a +
      ∑ α : Fin 3, ∑ β : Fin 3, sAct α β (sAct α β u) a := by
  have hm : ∀ α β : Fin 3, mW α β u = fun b => lRot α β (u b) + sAct α β u b :=
    fun α β => funext (mW_apply α β u)
  have hl : ∀ α β : Fin 3, lRot α β (sAct α β u a) = sAct α β (fun b => lRot α β (u b)) a :=
    fun α β => (sAct_map (lRotL α β).toAddMonoidHom α β u a).symm
  have hl2 : ∀ α β : Fin 3, lRot α β (lRot α β (u a) + sAct α β u a) =
      lRot α β (lRot α β (u a)) + lRot α β (sAct α β u a) := fun α β => by
    simp only [lRot, map_add]; ring
  simp only [casW, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_apply, mW_apply,
    hm, sAct_fun_add, hl2, hl, Finset.sum_add_distrib, sum_sAct_lRot]
  ring

/-- **The quadratic Casimir on spinning states.** For `u` symmetric traceless of degree `n`,
`∑_μ P_μ K_μ u = (2n(Δ + n - 1) - n(n+1) - ℓ(ℓ+1)) u - ½ casW u`
(`C₂ = D(D - 3) + L_tot² - P·K = Δ(Δ - 3) + ℓ(ℓ+1)` with `L_tot² = -½ casW`). -/
theorem sum_xW_kP {Δ : ℝ} (hΔ : Δ ≠ 0) {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ n) :
    ∑ μ : Fin 3, xW μ (kP Δ μ u) =
      (2 * n * (Δ + n - 1) - n * (n + 1) - ℓ * (ℓ + 1) : ℝ) • u - (1 / 2 : ℝ) • casW u := by
  funext a
  have hh := hu.1 a
  have hk : ∀ μ, C (2 * Δ) * k0 (1 / (2 * Δ)) μ (u a) = kOp Δ μ (u a) := fun μ => by
    rw [k0_eq_kOp (by positivity), ← mul_assoc, ← C_mul,
      show 2 * Δ * (1 / (2 * Δ)) = 1 by field_simp, C_1, one_mul,
      show 1 / (2 * (1 / (2 * Δ))) = Δ by field_simp]
  have hK := sum_X_mul_kOp Δ hh
  have hc := casW_apply u a
  rw [sum_lRot_lRot, eul_of_isHomogeneous hh, eul_C_mul, eul_of_isHomogeneous hh,
    sum_sAct_sAct hu.2] at hc
  have h2 : C (2 * Δ) * C (2 * (1 / (2 * Δ))) = (C 2 : V) := by
    rw [← C_mul, show 2 * Δ * (2 * (1 / (2 * Δ))) = 2 by field_simp]
  have he : (C (1 / 2) : V) * 2 = 1 := by
    rw [show (2 : V) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  simp only [Finset.sum_apply, xW_apply, kP_apply, C_smul_apply, kW_apply, Pi.sub_apply]
  simp only [mul_sub, ← mul_assoc, hk, Finset.sum_sub_distrib] at hK ⊢
  rw [hK]
  have hs : ∀ (i : Fin 3) (S : V), X i * C (2 * Δ) * C (2 * (1 / (2 * Δ))) * S =
      C 2 * (X i * S) := fun i S => by rw [mul_assoc (X i), h2]; ring
  simp only [hs, ← Finset.mul_sum]
  have hY : ∑ i : Fin 3, X i * ∑ ν : Fin 3, sAct i ν (fun b => pderiv ν (u b)) a =
      ∑ μ : Fin 3, ∑ ν : Fin 3, X μ * sAct μ ν (fun b => pderiv ν (u b)) a := by
    simp only [Finset.mul_sum]
  rw [hY]
  simp only [map_sub, map_mul, map_natCast, map_add, map_one, map_ofNat] at hc ⊢
  linear_combination (C (1 / 2) : V) * hc + (x2 * lap (u a) +
    2 * ∑ μ : Fin 3, ∑ ν : Fin 3, X μ * sAct μ ν (fun b => pderiv ν (u b)) a -
    ((n : V) * (n + 1)) * u a - ((ℓ : V) * (ℓ + 1)) * u a) * he

/-! ## The bra/ket objects (spin `ℓ`) -/

theorem qfS_eq (Δ : ℝ) (n : ℕ) (p q : W ℓ) :
    qfS Δ n p q = ((2 * Δ) ^ n • bt (1 / (2 * Δ)) p) q := rfl

/-- `⟨P_ρ p | q⟩_{n+1} = ⟨p | K_ρ q⟩_n`. -/
theorem qfS_xW_left (Δ : ℝ) (n : ℕ) (ρ : Fin 3) (p q : W ℓ) :
    qfS Δ (n + 1) (xW ρ p) q = qfS Δ n p (kP Δ ρ q) := by
  simp only [qfS, bt_xW, kP_apply, map_smul, smul_eq_mul, pow_succ]
  ring

theorem qfS_symm (Δ : ℝ) (n : ℕ) (p q : W ℓ) : qfS Δ n p q = qfS Δ n q p := by
  simp only [qfS, bt_symm]

/-- The constant of the ket Casimir identity:
`2m(Δ + m - 1) - m(m + 1) - ℓ(ℓ + 1)`. -/
def cKS (Δ : ℝ) (ℓ m : ℕ) : ℝ := 2 * m * (Δ + m - 1) - m * (m + 1) - ℓ * (ℓ + 1)

variable (Δ : ℝ) (x : Fin 3 → ℝ)

/-- `W_m(x) = ⟨ψ_m(e₃) | ψ_m(x)⟩` (spin-`ℓ` exchange). -/
def wWS (m : ℕ) : ℝ := qfS Δ m (spinWardKet (ℓ := ℓ) Δ e3 m) (spinWardKet Δ x m)

/-- `⟨ψ_m(e₃) | casW ψ_m(x)⟩` (the total angular part, `casW = -2 L_tot²`). -/
def wCS (m : ℕ) : ℝ := qfS Δ m (spinWardKet (ℓ := ℓ) Δ e3 m) (casW (spinWardKet Δ x m))

/-- `Q_m(x)_{μα} = ⟨ψ_m(e₃) | P_μ P_α ψ_{m-2}(x)⟩`. -/
def wQS (m : ℕ) (μ α : Fin 3) : ℝ :=
  qfS Δ m (spinWardKet (ℓ := ℓ) Δ e3 m) (xW μ (xW α (wPrevS Δ x m)))

/-- `⟨ψ_m(e₃) | M_{αβ} ψ_m(x)⟩` with the total rotation generator `M = L + S`. -/
def wMS (m : ℕ) (α β : Fin 3) : ℝ :=
  qfS Δ m (spinWardKet (ℓ := ℓ) Δ e3 m) (mW α β (spinWardKet Δ x m))

theorem wQS_symm (m : ℕ) (μ α : Fin 3) : wQS (ℓ := ℓ) Δ x m μ α = wQS (ℓ := ℓ) Δ x m α μ := by
  simp only [wQS]
  congr 1
  funext a; simp only [xW_apply]; ring

theorem wQS_zero (μ α : Fin 3) : wQS (ℓ := ℓ) Δ x 0 μ α = 0 := by
  simp [wQS, wPrevS, qfS]

theorem wQS_one (μ α : Fin 3) : wQS (ℓ := ℓ) Δ x 1 μ α = 0 := by
  simp [wQS, wPrevS, qfS]

variable {Δ}

theorem spinWardKet_mem {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (m : ℕ) :
    spinWardKet (ℓ := ℓ) Δ x m ∈ lvl ℓ m :=
  (isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x).1 m

theorem delta_ne_zero {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) : Δ ≠ 0 := by
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  exact ne_of_gt (by linarith)

/-- **(A) The Casimir Ward identity on the spinning ket, paired with `ψ_m(e₃)`:**
`∑ T(x)_{μα} Q_m(x)_{μα} = (2m(Δ + m - 1) - m(m+1) - ℓ(ℓ+1)) W_m - ½ ⟨ψ_m(e₃)|casW ψ_m(x)⟩`. -/
theorem wCS_eq {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (m : ℕ) :
    ∑ μ : Fin 3, ∑ α : Fin 3, tW x μ α * wQS (ℓ := ℓ) Δ x m μ α =
      cKS Δ ℓ m * wWS (ℓ := ℓ) Δ x m - (1 / 2) * wCS (ℓ := ℓ) Δ x m := by
  have h := sum_xW_kP (delta_ne_zero hΔ) (spinWardKet_mem (ℓ := ℓ) hΔ x m)
  simp only [kP_spinWardKet_prev hΔ, wRW_eq_sum, map_sum, map_smul] at h
  have h' := congrArg ((2 * Δ) ^ m • bt (1 / (2 * Δ)) (spinWardKet (ℓ := ℓ) Δ e3 m)) h
  simp only [map_sum, map_smul, map_sub, smul_eq_mul] at h'
  simp only [wQS, wWS, wCS, qfS_eq, cKS]
  rw [h']

/-- `K_β (P_α ψ_m(x))` expanded: `[K_β, P_α] = 2(δ_{αβ}(Δ + D) + M_{αβ})` plus the Ward identity. -/
theorem kP_xW_spinWardKet {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (m : ℕ)
    (α β : Fin 3) :
    kP Δ β (xW α (spinWardKet (ℓ := ℓ) Δ x m)) =
      ∑ γ : Fin 3, tW x β γ • xW α (xW γ (wPrevS Δ x m)) +
      (if α = β then (2 * (Δ + m)) • spinWardKet Δ x m else 0) +
      (2 : ℝ) • mW α β (spinWardKet Δ x m) := by
  have he : eW (spinWardKet (ℓ := ℓ) Δ x m) = (m : ℝ) • spinWardKet Δ x m := by
    funext a
    rw [eW_apply, eul_of_isHomogeneous ((spinWardKet_mem hΔ x m).1 a), Pi.smul_apply,
      smul_eq_C_mul]
  rw [kP_xW (delta_ne_zero hΔ), kP_spinWardKet_prev hΔ, wRW_eq_sum, map_sum, he,
    mW_antisymm]
  simp only [map_smul]
  by_cases h : α = β
  · subst h
    simp only [ite_true, smul_smul, ← add_smul]
    rw [show 2 * Δ + 2 * (m : ℝ) = 2 * (Δ + m) by ring, smul_neg, sub_neg_eq_add]
  · simp only [h, Ne.symm h, ite_false, add_zero, smul_neg, sub_neg_eq_add]

/-- **(B) The bra stabiliser step (spin `ℓ`).**
`Q_{m+2}(x) = T(e₃) [T(x) Q_m(x) + 2(Δ + m) W_m + 2 M W_m]`, exactly as for the scalar. -/
theorem wQS_add_two {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (m : ℕ) (μ α : Fin 3) :
    wQS (ℓ := ℓ) Δ x (m + 2) μ α = ∑ β : Fin 3, tW e3 μ β *
      (∑ γ : Fin 3, tW x β γ * wQS (ℓ := ℓ) Δ x m α γ +
        (if α = β then 2 * (Δ + m) * wWS (ℓ := ℓ) Δ x m else 0) +
        2 * wMS (ℓ := ℓ) Δ x m α β) := by
  unfold wQS
  rw [wPrevS_add_two, qfS_symm, show m + 2 = (m + 1) + 1 from rfl, qfS_xW_left,
    show m + 1 + 1 = m + 2 from rfl, kP_spinWardKet hΔ, wRW_eq_sum]
  simp only [qfS_eq, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [← qfS_eq, qfS_symm, qfS_xW_left, kP_xW_spinWardKet hΔ]
  simp only [qfS_eq, map_add, map_sum, map_smul, smul_eq_mul, wWS, wMS]
  by_cases h : α = β
  · simp only [h, ite_true, map_smul, smul_eq_mul]
  · simp only [h, ite_false, map_zero]

/-! ## Matrix form and the Cayley–Hamilton elimination (spin `ℓ`) -/

/-- `Q_m(x)` as a matrix. -/
def qMS (Δ : ℝ) (x : Fin 3 → ℝ) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (wQS (ℓ := ℓ) Δ x m)

/-- The source of the bra step: `S_m = 2 T(e₃) [(Δ + m) W_m - M W_m]` (entrywise). -/
def sMS (Δ : ℝ) (x : Fin 3 → ℝ) (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun μ α =>
  ∑ β : Fin 3, tW e3 μ β *
    ((if α = β then 2 * (Δ + m) * wWS (ℓ := ℓ) Δ x m else 0) + 2 * wMS (ℓ := ℓ) Δ x m α β)

/-- The bra step in matrix form: `Q_{m+2} = A(x) Q_m + S_m`. -/
theorem qMS_add_two {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (m : ℕ) :
    qMS (ℓ := ℓ) Δ x (m + 2) = aM x * qMS (ℓ := ℓ) Δ x m + sMS (ℓ := ℓ) Δ x m := by
  ext μ α
  have hsym : ∀ γ, wQS (ℓ := ℓ) Δ x m γ α = wQS Δ x m α γ := fun γ => wQS_symm Δ x m γ α
  simp only [qMS, sMS, aM, tM, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    wQS_add_two hΔ, Fin.sum_univ_three, hsym]
  ring

/-- The bra step on the padded sequences at every `k ∈ ℤ` (`Q_0 = Q_1 = 0`). -/
theorem qZS_add_two {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (k : ℤ) :
    padZ (qMS (ℓ := ℓ) Δ x) (k + 2) =
      aM x * padZ (qMS (ℓ := ℓ) Δ x) k + padZ (sMS (ℓ := ℓ) Δ x) k := by
  unfold padZ
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left (by omega), ite_eq_left hk, ite_eq_left hk,
      show (k + 2).toNat = k.toNat + 2 by omega, qMS_add_two hΔ]
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, add_zero]
    split_ifs with h2
    · ext μ α
      have : (k + 2).toNat = 0 ∨ (k + 2).toNat = 1 := by omega
      rcases this with h | h <;> simp [h, qMS, wQS_zero, wQS_one]
    · rfl

/-- The left side of (A), padded: `cKS_k W_k - ½ ⟨ψ_k(e₃)| casW ψ_k(x)⟩` for `k ≥ 0`. -/
def cQS (Δ : ℝ) (x : Fin 3 → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then cKS Δ ℓ k.toNat * wWS (ℓ := ℓ) Δ x k.toNat - (1 / 2) * wCS (ℓ := ℓ) Δ x k.toNat
  else 0

theorem cf_qZS {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (k : ℤ) :
    cf x (padZ (qMS (ℓ := ℓ) Δ x) k) = cQS (ℓ := ℓ) Δ x k := by
  unfold padZ cQS
  split_ifs with hk
  · rw [← wCS_eq hΔ]
    simp only [cf, qMS, Matrix.of_apply]
  · simp [cf]

/-- **The spinning Ward–Casimir recursion (P39-C4b-1, every level, every point).** For
`Δ > ℓ + 1` and every `x ∈ ℝ³`, the spin-`ℓ` level functions `W_k(x) = ⟨ψ_k(e₃)|ψ_k(x)⟩`
satisfy the four-level recursion
`c_k - e₁ c_{k-2} + e₂ c_{k-4} - e₃ c_{k-6} = ⟨T(x), S_{k-2} + (A - e₁) S_{k-4} +
(A² - e₁A + e₂) S_{k-6}⟩` with `c_k = (2k(Δ + k - 1) - k(k+1) - ℓ(ℓ+1)) W_k -
½ ⟨ψ_k(e₃)|casW ψ_k(x)⟩` and sources `S_m = 2 T(e₃)[(Δ + m) W_m - M W_m]` (`M = L + S` the total
rotation generator), zero below level `0`. Same `T(e₃)` stabiliser and Cayley–Hamilton identity
as #109; the spin enters only through the quadratic Casimir `sum_xW_kP`. -/
theorem wardCasimirSpin_recursion {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (k : ℤ) :
    cQS (ℓ := ℓ) Δ x k - cE1 x * cQS (ℓ := ℓ) Δ x (k - 2) + cE2 x * cQS (ℓ := ℓ) Δ x (k - 4) -
        cE3 x * cQS (ℓ := ℓ) Δ x (k - 6) =
      cf x (padZ (sMS (ℓ := ℓ) Δ x) (k - 2)) +
      cf x ((aM x - cE1 x • 1) * padZ (sMS (ℓ := ℓ) Δ x) (k - 4)) +
      cf x ((aM x ^ 2 - cE1 x • aM x + cE2 x • 1) * padZ (sMS (ℓ := ℓ) Δ x) (k - 6)) := by
  have hCH : aM x ^ 3 - (cE1 x • 1) * aM x ^ 2 + (cE2 x • 1) * aM x - cE3 x • 1 = 0 := by
    simpa only [smul_mul_assoc, one_mul] using aM_cayleyHamilton x
  have h := elim_rec (aM x) (cE1 x • 1) (cE2 x • 1) (cE3 x • 1) (padZ (qMS (ℓ := ℓ) Δ x))
    (padZ (sMS (ℓ := ℓ) Δ x)) hCH (qZS_add_two hΔ x) k
  have h' := congrArg (cf x) h
  simp only [cf_add, cf_sub, cf_smul_one_mul, cf_qZS hΔ] at h'
  rw [h']
  simp only [smul_mul_assoc, one_mul]

/-! ## The spin-`ℓ` Dolan–Osborn factor -/

section DolanOsborn

open Polynomial

/-- The spin part of the plane recursion: `W_k - e₁ W_{k-2} + e₂ W_{k-4} - e₃ W_{k-6}` on the
unit circle (`e₁ = e₂ = 4t² - 1`, `e₃ = 1`). -/
def spinPart (Wz : ℤ → ℝ[X]) (k : ℤ) : ℝ[X] :=
  Wz k - (Polynomial.C 4 * (Polynomial.X * (Polynomial.X * Wz (k - 2))) - Wz (k - 2)) +
    (Polynomial.C 4 * (Polynomial.X * (Polynomial.X * Wz (k - 4))) - Wz (k - 4)) - Wz (k - 6)

/-- The plane recursion for spin-`ℓ` exchange: #113's `ekPoly` with every level-`n` ket constant
shifted by `-ℓ(ℓ+1)`. -/
def ekPolyS (Δ : ℝ) (ℓ : ℕ) (Wz : ℤ → ℝ[X]) (k : ℤ) : ℝ[X] :=
  ekPoly Δ Wz k - Polynomial.C ((ℓ : ℝ) * (ℓ + 1)) * spinPart Wz k

/-- `casEqn` at spin `ℓ` is `casEqn` at spin `0` plus `ℓ(ℓ+1)` times the `s`-weighted sum. -/
theorem casEqn_spin_split (Δ : ℝ) (ℓ : ℕ) (a : ℤ → ℤ → ℝ) (N m : ℤ) :
    casEqn Δ ℓ a N m = casEqn Δ 0 a N m + (ℓ : ℝ) * (ℓ + 1) *
      (2 * a (N - 1) (m + 1) - 2 * a (N - 1) (m - 1) - 2 * a (N - 3) (m + 3) +
        2 * a (N - 3) (m - 3) + 2 * a (N - 5) (m + 3) - 2 * a (N - 5) (m - 3) -
        2 * a (N - 7) (m + 1) + 2 * a (N - 7) (m - 1)) := by
  unfold casEqn casTerm casimir3d
  push_cast
  ring

/-- **The spin-`ℓ` Dolan–Osborn factor.** For any polynomials `W_n(t)` with rows
`a n m = om (W_n) m`: `casEqn Δ ℓ a (k + 1) m = 2 (om E_k (m - 1) - om E_k (m + 1))`,
`E_k = ekPolyS Δ ℓ W k`. -/
theorem casEqn_spin_eq_om_ekPolyS (Δ : ℝ) (ℓ : ℕ) (Wz : ℤ → ℝ[X]) (k m : ℤ) :
    casEqn Δ ℓ (fun n m => om (Wz n) m) (k + 1) m =
      2 * (om (ekPolyS Δ ℓ Wz k) (m - 1) - om (ekPolyS Δ ℓ Wz k) (m + 1)) := by
  rw [casEqn_spin_split, casEqn_eq_om_ekPoly]
  simp only [ekPolyS, spinPart, om_sub, om_add, om_C_mul, om_X_mul]
  simp only [show k + 1 - 1 = k by ring, show k + 1 - 3 = k - 2 by ring,
    show k + 1 - 5 = k - 4 by ring, show k + 1 - 7 = k - 6 by ring,
    show m - 1 - 1 = m - 2 by ring, show m - 1 + 1 = m by ring, show m + 1 - 1 = m by ring,
    show m + 1 + 1 = m + 2 by ring, show m - 2 - 1 = m - 3 by ring,
    show m + 2 + 1 = m + 3 by ring, show m - 2 + 1 = m - 1 by ring,
    show m + 2 - 1 = m + 1 by ring]
  ring

end DolanOsborn

/-! ## The spinning addition theorem (named Prop) and the plane recursion -/

section Plane

open Polynomial

/-- **Named Prop (P39-C4b-2, the spinning addition theorem).** For `Δ > ℓ + 1` and every level
`n`, the Ward ket `ψ_n(e₃)` splits into total-spin sectors `P_j` (`casW P_j = -2j(j+1) P_j`), and
for every unit `x = (sin θ, 0, cos θ)` the overlaps of a sector with the ket at `x` are Legendre
functions of `cos θ`: `⟨P_j|ψ_n(x)⟩ = ⟨P_j|P_j⟩ P_j(cos θ)` and
`⟨P_j|M_{αβ} ψ_n(x)⟩ = ⟨P_j|P_j⟩ (e₃_α x_β - e₃_β x_α) P_j'(cos θ)`, `M = L + S`. This is the
spin-`ℓ` form of the addition theorem (`ψ_n(Rx) = R ψ_n(x)`, and a zonal spin-`j` vector has
`⟨v|R v⟩ = ⟨v|v⟩ P_j(cos θ)`); it carries no Ward or Casimir content. Checked in exact sympy
arithmetic at `ℓ = 2`, levels `0, 2`, two rational points (`numerics/addition_check.py`). -/
def SpinWardAddition (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, (ℓ : ℝ) + 1 < Δ → ∀ n : ℕ, ∃ P : ℕ → W ℓ,
    (∀ j, IsSpinSector n j (P j)) ∧
    spinWardKet Δ e3 n = ∑ j ∈ Finset.range (ℓ + n + 1), P j ∧
    ∀ j ∈ Finset.range (ℓ + n + 1), ∀ x : Fin 3 → ℝ, xx x = 1 → x 1 = 0 →
      qfS Δ n (P j) (spinWardKet Δ x n) = qfS Δ n (P j) (P j) * (legP j).eval (x 2) ∧
      ∀ α β : Fin 3, qfS Δ n (P j) (mW α β (spinWardKet Δ x n)) =
        qfS Δ n (P j) (P j) * ((e3 α * x β - e3 β * x α) * (derivative (legP j)).eval (x 2))

variable (hA : SpinWardAddition ℓ) {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ)

include hA hΔ in
/-- The sector components supplied by the named Prop. -/
def secA (n : ℕ) : ℕ → W ℓ := Classical.choose (hA Δ hΔ n)

theorem secA_spec (n : ℕ) :
    (∀ j, IsSpinSector n j (secA hA hΔ n j)) ∧
    spinWardKet Δ e3 n = ∑ j ∈ Finset.range (ℓ + n + 1), secA hA hΔ n j ∧
    ∀ j ∈ Finset.range (ℓ + n + 1), ∀ x : Fin 3 → ℝ, xx x = 1 → x 1 = 0 →
      qfS Δ n (secA hA hΔ n j) (spinWardKet Δ x n) =
        qfS Δ n (secA hA hΔ n j) (secA hA hΔ n j) * (legP j).eval (x 2) ∧
      ∀ α β : Fin 3, qfS Δ n (secA hA hΔ n j) (mW α β (spinWardKet Δ x n)) =
        qfS Δ n (secA hA hΔ n j) (secA hA hΔ n j) *
          ((e3 α * x β - e3 β * x α) * (derivative (legP j)).eval (x 2)) :=
  Classical.choose_spec (hA Δ hΔ n)

/-- `B_{n,j} = ⟨P_j|P_j⟩`, the sector norms of `ψ_n(e₃)`. -/
def bA (n j : ℕ) : ℝ := qfS Δ n (secA hA hΔ n j) (secA hA hΔ n j)

/-- The level polynomial `W_n(t) = ∑_j B_{n,j} P_j(t)` (zero below level `0`). -/
def wzA (n : ℤ) : ℝ[X] :=
  if 0 ≤ n then ∑ j ∈ Finset.range (ℓ + n.toNat + 1), Polynomial.C (bA hA hΔ n.toNat j) * legP j
  else 0

theorem wzA_nat (n : ℕ) :
    wzA hA hΔ n = ∑ j ∈ Finset.range (ℓ + n + 1), Polynomial.C (bA hA hΔ n j) * legP j := by
  simp [wzA]

theorem wzA_neg {n : ℤ} (hn : n < 0) : wzA hA hΔ n = 0 := by
  simp [wzA, not_le.mpr hn]

theorem wzA_eval (n : ℕ) (t : ℝ) :
    (wzA hA hΔ n).eval t = ∑ j ∈ Finset.range (ℓ + n + 1), bA hA hΔ n j * (legP j).eval t := by
  simp [wzA_nat, Polynomial.eval_finsetSum]

theorem wzA_deriv_eval (n : ℕ) (t : ℝ) :
    (derivative (wzA hA hΔ n)).eval t =
      ∑ j ∈ Finset.range (ℓ + n + 1), bA hA hΔ n j * (derivative (legP j)).eval t := by
  simp [wzA_nat, Polynomial.eval_finsetSum]

omit hA hΔ in
theorem qfS_sum_left (Δ : ℝ) (n : ℕ) (s : Finset ℕ) (P : ℕ → W ℓ) (q : W ℓ) :
    qfS Δ n (∑ j ∈ s, P j) q = ∑ j ∈ s, qfS Δ n (P j) q := by
  simp only [qfS, map_sum, LinearMap.sum_apply, Finset.mul_sum]

theorem wWS_eq_sum {x : Fin 3 → ℝ} (hx : xx x = 1) (hx1 : x 1 = 0) (m : ℕ) :
    wWS (ℓ := ℓ) Δ x m = (wzA hA hΔ m).eval (x 2) := by
  obtain ⟨-, hsum, hadd⟩ := secA_spec hA hΔ m
  rw [wzA_eval, wWS, hsum, qfS_sum_left]
  exact Finset.sum_congr rfl fun j hj => (hadd j hj x hx hx1).1

theorem wCS_eq_sum {x : Fin 3 → ℝ} (hx : xx x = 1) (hx1 : x 1 = 0) (m : ℕ) :
    wCS (ℓ := ℓ) Δ x m = -∑ j ∈ Finset.range (ℓ + m + 1),
      bA hA hΔ m j * ((2 * ((j : ℝ) * (j + 1))) * (legP j).eval (x 2)) := by
  obtain ⟨hsec, hsum, hadd⟩ := secA_spec hA hΔ m
  have hc : qfS Δ m (spinWardKet (ℓ := ℓ) Δ e3 m) (casW (spinWardKet Δ x m)) =
      qfS Δ m (casW (spinWardKet (ℓ := ℓ) Δ e3 m)) (spinWardKet Δ x m) := by
    simp only [qfS, bt_casW]
  rw [wCS, hc, hsum, map_sum, qfS_sum_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(hsec j).2, qfS, bt_smul_left, ← mul_assoc, mul_comm _ (-(2 * _)), mul_assoc, ← qfS,
    (hadd j hj x hx hx1).1, bA]
  ring

theorem wMS_eq_sum {x : Fin 3 → ℝ} (hx : xx x = 1) (hx1 : x 1 = 0) (m : ℕ) (α β : Fin 3) :
    wMS (ℓ := ℓ) Δ x m α β = ∑ j ∈ Finset.range (ℓ + m + 1),
      bA hA hΔ m j * ((e3 α * x β - e3 β * x α) * (derivative (legP j)).eval (x 2)) := by
  obtain ⟨-, hsum, hadd⟩ := secA_spec hA hΔ m
  rw [wMS, hsum, qfS_sum_left]
  exact Finset.sum_congr rfl fun j hj => (hadd j hj x hx hx1).2 α β

theorem QQ_evalA (n : ℕ) (t : ℝ) :
    (QQ (wzA hA hΔ) n).eval t =
      -∑ j ∈ Finset.range (ℓ + n + 1), bA hA hΔ n j * (((j : ℝ) * (j + 1)) * (legP j).eval t) := by
  have e : ∀ j, (1 - Polynomial.X ^ 2) * (Polynomial.C (bA hA hΔ n j)
      * derivative (legP j)) =
      Polynomial.C (bA hA hΔ n j) * ((1 - Polynomial.X ^ 2) * derivative (legP j)) :=
    fun j => by ring
  simp only [QQ, PP, wzA_nat, map_sum, Finset.mul_sum, e, derivative_C_mul, legP_ode,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cQS_eqA {x : Fin 3 → ℝ} (hx : xx x = 1) (hx1 : x 1 = 0) (k : ℤ) :
    cQS (ℓ := ℓ) Δ x k = (Polynomial.C ((k : ℝ) * (2 * Δ + k - 3) - (ℓ : ℝ) * (ℓ + 1)) *
      wzA hA hΔ k - QQ (wzA hA hΔ) k).eval (x 2) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp only [cQS, Nat.cast_nonneg, ite_true, Int.toNat_natCast, Int.cast_natCast,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, wzA_eval, QQ_evalA,
      wWS_eq_sum hA hΔ hx hx1, wCS_eq_sum hA hΔ hx hx1, Finset.mul_sum,
      ← Finset.sum_sub_distrib, sub_neg_eq_add, mul_neg,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cKS]
    ring
  · have hk' : k < 0 := not_le.mp hk
    simp [cQS, hk, QQ, PP, wzA_neg hA hΔ hk']

theorem padZ_sMSA {x : Fin 3 → ℝ} (hx : xx x = 1) (hx1 : x 1 = 0) (k : ℤ) :
    padZ (sMS (ℓ := ℓ) Δ x) k = Matrix.of fun μ α => ∑ β : Fin 3, tW e3 μ β *
      ((if α = β then 2 * (Δ + k) * (wzA hA hΔ k).eval (x 2) else 0) +
        2 * ((e3 α * x β - e3 β * x α) * (derivative (wzA hA hΔ k)).eval (x 2))) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    ext μ α
    simp only [padZ, Nat.cast_nonneg, ite_true, Int.toNat_natCast, Int.cast_natCast, sMS,
      Matrix.of_apply, wzA_eval, wzA_deriv_eval, wWS_eq_sum hA hΔ hx hx1,
      wMS_eq_sum hA hΔ hx hx1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum _ _ (e3 α * x β - e3 β * x α)]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hk' : k < 0 := not_le.mp hk
    ext μ α
    simp [padZ, hk, wzA_neg hA hΔ hk']

set_option maxRecDepth 20000 in
/-- **The spinning recursion on the plane** `x = (sin θ, 0, cos θ)`: `E_k(cos θ) = 0`. -/
theorem ekPolyS_eval_eq_zero (k : ℤ) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    (ekPolyS Δ ℓ (wzA hA hΔ) k).eval t = 0 := by
  set s := Real.sqrt (1 - t ^ 2) with hsdef
  have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  set x : Fin 3 → ℝ := ![s, 0, t] with hxdef
  have hx : xx x = 1 := by
    simp only [xx, Fin.sum_univ_three, hxdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hx0 : x 0 = s := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = t := rfl
  have hxe : xx ![(0 : ℝ), 0, 1] = 1 := xx_e3
  have h := wardCasimirSpin_recursion (ℓ := ℓ) hΔ x k
  rw [cQS_eqA hA hΔ hx hx1, cQS_eqA hA hΔ hx hx1, cQS_eqA hA hΔ hx hx1, cQS_eqA hA hΔ hx hx1,
    padZ_sMSA hA hΔ hx hx1, padZ_sMSA hA hΔ hx hx1, padZ_sMSA hA hΔ hx hx1] at h
  simp only [cE1, cE2, cE3, hx, cf, aM, tM, tW, sq, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_three,
    smul_eq_mul, e3, hxe, hx0, hx1, hx2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at h
  simp (config := { decide := true }) only [ite_true, ite_false] at h
  simp only [ekPolyS, spinPart, ekPoly, PP, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Polynomial.eval_one] at h ⊢
  push_cast at h ⊢
  set w1 := (wzA hA hΔ (k - 2)).eval t
  set w2 := (wzA hA hΔ (k - 4)).eval t
  set w3 := (wzA hA hΔ (k - 6)).eval t
  set d1 := (derivative (wzA hA hΔ (k - 2))).eval t
  set d2 := (derivative (wzA hA hΔ (k - 4))).eval t
  set d3 := (derivative (wzA hA hΔ (k - 6))).eval t
  linear_combination h - 4*(4*Δ*s^4*w3 - 8*Δ*s^2*t^2*w3 - 2*Δ*s^2*w2 - 4*Δ*s^2*w3 + 4*Δ*t^4*w3 +
    2*Δ*t^2*w2 - 4*Δ*t^2*w3 + Δ*w1 + Δ*w2 + 2*d1*t - 4*d2*s^2*t - 2*d2*t + 8*d3*s^4*t -
    8*d3*s^2*t^3 + 4*k*s^4*w3 - 8*k*s^2*t^2*w3 - 2*k*s^2*w2 - 4*k*s^2*w3 + 4*k*t^4*w3 +
    2*k*t^2*w2 - 4*k*t^2*w3 + k*w1 + k*w2 - 24*s^4*w3 + 48*s^2*t^2*w3 + 8*s^2*w2 + 24*s^2*w3 -
    24*t^4*w3 - 8*t^2*w2 + 24*t^2*w3 - 2*w1 - 4*w2) * hs

theorem ekPolyS_eq_zero (k : ℤ) : ekPolyS Δ ℓ (wzA hA hΔ) k = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => ?_)
  obtain ⟨h1, h2⟩ := ht
  exact ekPolyS_eval_eq_zero hA hΔ k (by nlinarith)

/-- The pinned spin-`ℓ` rows solve every Casimir equation. -/
theorem casEqn_wzA (N m : ℤ) : casEqn Δ ℓ (fun n m => om (wzA hA hΔ n) m) N m = 0 := by
  have h := casEqn_spin_eq_om_ekPolyS Δ ℓ (wzA hA hΔ) (N - 1) m
  rw [sub_add_cancel, ekPolyS_eq_zero, om_zero, om_zero, sub_zero, mul_zero] at h
  exact h

end Plane

/-! ## Parity, support and the level-zero norm -/

section Parity

/-- `sx (-x) = -sx x`. -/
theorem sx_neg (x : Fin 3 → ℝ) : sx (-x) = -sx x := by
  simp [sx, Finset.sum_neg_distrib]

theorem xx_neg (x : Fin 3 → ℝ) : xx (-x) = xx x := by
  simp [xx]

/-- For even `ℓ` the zonal harmonic is even in its axis. -/
theorem zh_neg {ℓ : ℕ} (hℓ : Even ℓ) (x : Fin 3 → ℝ) : zh ℓ (-x) = zh ℓ x := by
  unfold zh
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 2 * k ≤ ℓ := by have := Finset.mem_range.mp hk; omega
  have he : Even (ℓ - 2 * k) := by
    obtain ⟨r, hr⟩ := hℓ; exact ⟨r - k, by omega⟩
  rw [xx_neg, tm, tm, sx_neg, he.neg_pow]

theorem ward0_neg (hℓ : Even ℓ) (x : Fin 3 → ℝ) : ward0 (ℓ := ℓ) (-x) = ward0 x := by
  change (fun b => C (tens (zh ℓ (-x)) b) : W ℓ) = fun b => C (tens (zh ℓ x) b)
  rw [zh_neg hℓ]

theorem wRW_neg (x : Fin 3 → ℝ) (μ : Fin 3) (u : W ℓ) : wRW (-x) μ u = wRW x μ u := by
  funext a
  rw [wRW_apply', wRW_apply', xx_neg]
  simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]

/-- For even `ℓ` the Ward ket is even in `x` (uniqueness of the Ward ket). -/
theorem spinWardKet_neg (hℓ : Even ℓ) {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) :
    spinWardKet (ℓ := ℓ) Δ (-x) = spinWardKet Δ x := by
  obtain ⟨hm, h0, h1, h2⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  refine (spinWardKet_unique hΔ (-x) ⟨hm, ?_, h1, fun n μ => ?_⟩).symm
  · rw [h0, ward0_neg hℓ]
  · rw [h2, wRW_neg]

theorem legP_eval_neg_one : ∀ j : ℕ, (legP j).eval (-1) = (-1) ^ j
  | 0 => by simp [legP_zero]
  | 1 => by simp [legP_one]
  | (j + 2) => by
    have h := congrArg (Polynomial.eval (-1)) (legP_rec j)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      legP_eval_neg_one (j + 1), legP_eval_neg_one j] at h
    have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    rw [h]; ring

variable (hA : SpinWardAddition ℓ) {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ)

theorem e3_one : e3 1 = 0 := by simp [e3]
theorem e3_two : e3 2 = 1 := by simp [e3]

/-- `⟨P_j|ψ_n(e₃)⟩ = B_{n,j}`. -/
theorem qfS_secA_e3 (n j : ℕ) (hj : j ∈ Finset.range (ℓ + n + 1)) :
    qfS Δ n (secA hA hΔ n j) (spinWardKet Δ e3 n) = bA hA hΔ n j := by
  rw [((secA_spec hA hΔ n).2.2 j hj e3 xx_e3 e3_one).1, e3_two, legP_eval_one, mul_one, bA]

/-- Odd levels carry no sectors. -/
theorem bA_odd_level {n : ℕ} (hn : Odd n) (j : ℕ) (hj : j ∈ Finset.range (ℓ + n + 1)) :
    bA hA hΔ n j = 0 := by
  obtain ⟨r, rfl⟩ := hn
  rw [← qfS_secA_e3 hA hΔ _ j hj, spinWardKet_odd hΔ]
  simp [qfS]

/-- For even `ℓ`, odd spins do not occur (the ket is even in `x`, `P_j(-1) = (-1)^j`). -/
theorem bA_odd_spin (hℓ : Even ℓ) (n : ℕ) {j : ℕ} (hj : j ∈ Finset.range (ℓ + n + 1))
    (hodd : Odd j) : bA hA hΔ n j = 0 := by
  have hx : xx (-e3) = 1 := by rw [xx_neg, xx_e3]
  have hx1 : (-e3) 1 = 0 := by simp [e3]
  have h := ((secA_spec hA hΔ n).2.2 j hj (-e3) hx hx1).1
  rw [spinWardKet_neg hℓ hΔ, qfS_secA_e3 hA hΔ n j hj,
    show (-e3) 2 = -1 by simp [e3], legP_eval_neg_one, hodd.neg_one_pow] at h
  unfold bA at h ⊢
  linarith

theorem bA_parity (hℓ : Even ℓ) {n j : ℕ} (hj : j ∈ Finset.range (ℓ + n + 1))
    (h : bA hA hΔ n j ≠ 0) : Even n ∧ Even j := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact h (bA_odd_level hA hΔ (Nat.not_even_iff_odd.mp hn) j hj)
  · by_contra hn
    exact h (bA_odd_spin hA hΔ hℓ n hj (Nat.not_even_iff_odd.mp hn))

theorem om_wzA_nat (n : ℕ) (m : ℤ) :
    om (wzA hA hΔ n) m = ∑ j ∈ Finset.range (ℓ + n + 1), bA hA hΔ n j * legCoeff j m := by
  simp only [wzA_nat, om_sum, om_C_mul, om_legP]

theorem wzA_support (hℓ : Even ℓ) (n m : ℤ) (h : om (wzA hA hΔ n) m ≠ 0) :
    0 ≤ n ∧ -((ℓ : ℤ) + n) ≤ m ∧ m ≤ (ℓ : ℤ) + n ∧ (n + m) % 2 = 0 := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [om_wzA_nat] at h
    obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ := bA_parity hA hΔ hℓ hj (left_ne_zero_of_mul hj0)
    have hjn := Finset.mem_range.mp hj
    have hl : -(j : ℤ) ≤ m ∧ m ≤ j ∧ (j + m) % 2 = 0 := by
      by_contra hc
      exact right_ne_zero_of_mul hj0 (legCoeff_eq_zero_of hc)
    omega
  · exact absurd (by rw [wzA_neg hA hΔ (not_le.mp hn), om_zero]) h

/-- The pinned spin-`ℓ` Hogervorst–Rychkov series as a formal Casimir solution. -/
def spinBlockA (hℓ : Even ℓ) : CasimirFormalBlock Δ ℓ where
  a n m := om (wzA hA hΔ n) m
  support := wzA_support hA hΔ hℓ
  eqn := casEqn_wzA hA hΔ

end Parity

/-! ## `ψ₀ ≠ 0` and the level-zero sum -/

section LevelZero

/-- A homogeneous polynomial of degree `n` all of whose `n`-th derivatives vanish at `0` is
zero (Euler + induction). -/
theorem eq_zero_of_tens_eq_zero : ∀ (n : ℕ) {h : V}, h.IsHomogeneous n →
    (∀ a : Fin n → Fin 3, tens (ℓ := n) h a = 0) → h = 0
  | 0, h, hh, ht => by
    have h0 := ht Fin.elim0
    simp only [tens, dIt_zero] at h0
    rw [eq_C_of_isHomogeneous_zero hh, ← constantCoeff_eq, h0, map_zero]
  | n + 1, h, hh, ht => by
    have hd : ∀ ν : Fin 3, pderiv ν h = 0 := fun ν => by
      refine eq_zero_of_tens_eq_zero n (by simpa using hh.pderiv (i := ν)) fun a => ?_
      have := ht (Fin.cons ν a)
      simp only [tens, dIt_cons] at this
      simpa only [tens, dIt_pderiv] using this
    have he := eul_of_isHomogeneous hh
    rw [eul_apply] at he
    simp only [hd, mul_zero, Finset.sum_const_zero] at he
    have hc : (C ((n + 1 : ℕ) : ℝ) : V) ≠ 0 := by
      rw [Ne, C_eq_zero]; positivity
    exact (mul_eq_zero.mp he.symm).resolve_left hc

theorem isHomogeneous_zh (ℓ : ℕ) (x : Fin 3 → ℝ) : (zh ℓ x).IsHomogeneous ℓ := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : 2 * k ≤ ℓ := by have := Finset.mem_range.mp hk; omega
  have := (isHomogeneous_tm x (ℓ - 2 * k) k).C_mul (zc ℓ k * xx x ^ k)
  rwa [show ℓ - 2 * k + 2 * k = ℓ by omega] at this

theorem zc_ne_zero (ℓ : ℕ) : ∀ k : ℕ, 2 * k ≤ ℓ → zc ℓ k ≠ 0
  | 0, _ => by simp [zc]
  | k + 1, hk => by
    have ih := zc_ne_zero ℓ k (by omega)
    have h1 : ((ℓ : ℝ) - 2 * k) ≠ 0 := by
      have : (2 * k + 2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 * k + 2 ≤ ℓ by omega)
      linarith
    have h2 : ((ℓ : ℝ) - 2 * k - 1) ≠ 0 := by
      have : (2 * k + 2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 * k + 2 ≤ ℓ by omega)
      linarith
    have h3 : (2 * ((k : ℝ) + 1) * (2 * (ℓ : ℝ) - 2 * k - 1)) ≠ 0 := by
      have : (2 * k + 2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 * k + 2 ≤ ℓ by omega)
      have : (0 : ℝ) < 2 * (ℓ : ℝ) - 2 * k - 1 := by linarith
      positivity
    simp only [zc]
    rw [neg_mul]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ih (mul_ne_zero h1 h2))) h3

/-- `e₁`. -/
def e1v : Fin 3 → ℝ := ![1, 0, 0]

/-- For even `ℓ` the zonal harmonic about `e₃` is nonzero: its value at `e₁` is `c_{ℓ/2}`. -/
theorem zh_e3_ne_zero {ℓ : ℕ} (hℓ : Even ℓ) : zh ℓ e3 ≠ 0 := by
  intro h0
  have hv := congrArg (MvPolynomial.eval e1v) h0
  have hsx : MvPolynomial.eval e1v (sx e3) = 0 := by simp [sx, e3, e1v, Fin.sum_univ_three]
  have hx2 : MvPolynomial.eval e1v (x2 : V) = 1 := by simp [x2, e1v, Fin.sum_univ_three]
  simp only [zh, tm, map_sum, map_mul, MvPolynomial.eval_C, map_pow, hsx, hx2, xx_e3, one_pow,
    mul_one, map_zero] at hv
  obtain ⟨r, hr⟩ := hℓ
  rw [Finset.sum_eq_single r] at hv
  · rw [show ℓ - 2 * r = 0 by omega, pow_zero, mul_one] at hv
    exact zc_ne_zero ℓ r (by omega) hv
  · intro k hk hne
    have : ℓ - 2 * k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    rw [zero_pow this, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- `ψ₀(e₃) ≠ 0` for even `ℓ`. -/
theorem ward0_e3_ne_zero {ℓ : ℕ} (hℓ : Even ℓ) : ward0 (ℓ := ℓ) e3 ≠ 0 := by
  intro h0
  refine zh_e3_ne_zero hℓ (eq_zero_of_tens_eq_zero ℓ (isHomogeneous_zh ℓ e3) fun a => ?_)
  have := congrFun h0 a
  exact C_injective (Fin 3) ℝ (by simpa [ward0] using this)

theorem legAlpha_pos (k : ℕ) : 0 < legAlpha k := by
  unfold legAlpha
  have := Nat.choose_pos (show k ≤ 2 * k by omega)
  positivity

theorem legCoeff_self_neg_pos (j : ℕ) : 0 < legCoeff j (-(j : ℤ)) := by
  unfold legCoeff
  rw [ite_eq_left ⟨by simp, by simp⟩]
  exact mul_pos (legAlpha_pos _) (legAlpha_pos _)

variable (hA : SpinWardAddition ℓ) {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ)

theorem bA_nonneg (n j : ℕ) : 0 ≤ bA hA hΔ n j := by
  unfold bA qfS
  by_cases h : secA hA hΔ n j = 0
  · simp [h]
  · exact mul_nonneg (pow_nonneg (by have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; linarith) _)
      (bt_lvl_pos hΔ ((secA_spec hA hΔ n).1 j).1 h).le

/-- At level `0` the only sector is `ψ₀` itself, with positive norm. -/
theorem bA_zero_self_pos (hℓ : Even ℓ) : 0 < bA hA hΔ 0 ℓ := by
  obtain ⟨⟨hS, hsum⟩, -, -⟩ := hrWardBlockSpin_rows_zero_one (ℓ := ℓ) hΔ
  obtain ⟨hsec, hsumA, -⟩ := secA_spec hA hΔ 0
  have hu := sector_unique hΔ hsec hS (hsumA.symm.trans hsum) ℓ
    (Finset.mem_range.mpr (by omega))
  unfold bA qfS
  rw [hu, ward0Sec, ite_eq_left rfl, pow_zero, one_mul]
  exact bt_lvl_pos hΔ (ward0_mem e3) (ward0_e3_ne_zero hℓ)

theorem spinBlockA_levelSum_zero_pos (hℓ : Even ℓ) : 0 < (spinBlockA hA hΔ hℓ).levelSum 0 := by
  unfold CasimirFormalBlock.levelSum
  change 0 < ∑ k ∈ Finset.range (ℓ + 0 + 1), om (wzA hA hΔ ((0 : ℕ) : ℤ)) _
  simp only [om_wzA_nat]
  have hnn : ∀ k ∈ Finset.range (ℓ + 0 + 1), 0 ≤ ∑ j ∈ Finset.range (ℓ + 0 + 1),
      bA hA hΔ 0 j * legCoeff j (2 * (k : ℤ) - ((ℓ : ℤ) + ((0 : ℕ) : ℤ))) := fun k _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (bA_nonneg hA hΔ 0 j) (legCoeff_nonneg _ _)
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : 0 < ℓ + 0 + 1)))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (bA_nonneg hA hΔ 0 j)
    (legCoeff_nonneg _ _)) (Finset.mem_range.mpr (by omega : ℓ < ℓ + 0 + 1)))
  have := legCoeff_self_neg_pos ℓ
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub] at this ⊢
  exact mul_pos (bA_zero_self_pos hA hΔ hℓ) this

end LevelZero

/-! ## Assembly -/

/-- **P39-C4b: the pinned spinning block from the addition theorem.** For even `ℓ` and
`Δ > ℓ + 1`, the named Prop `SpinWardAddition ℓ` gives `HRWardBlockSpin Δ ℓ`: the rows
`∑_j ⟨P_j|P_j⟩ legCoeff j m` solve every `d = 3` Casimir equation (no non-resonance used). -/
theorem hrWardBlockSpin_of_addition (hℓ : Even ℓ) (hA : SpinWardAddition ℓ) {Δ : ℝ}
    (hΔ : (ℓ : ℝ) + 1 < Δ) : HRWardBlockSpin Δ ℓ := by
  refine ⟨spinBlockA hA hΔ hℓ, spinBlockA_levelSum_zero_pos hA hΔ hℓ, fun n =>
    ⟨secA hA hΔ n, (secA_spec hA hΔ n).1, (secA_spec hA hΔ n).2.1, fun m => ?_⟩⟩
  change om (wzA hA hΔ (n : ℤ)) m = _
  rw [om_wzA_nat]
  rfl

/-- **`HRWardCompletenessSpin ℓ` (#116's named Prop) from the addition theorem**, every even
`ℓ`. -/
theorem hrWardCompletenessSpin_of_addition (hℓ : Even ℓ) (hA : SpinWardAddition ℓ) :
    HRWardCompletenessSpin ℓ := fun _ hΔ _ => hrWardBlockSpin_of_addition hℓ hA hΔ

/-- #101's completeness Prop for spin `ℓ ≥ 1` from the addition theorem. -/
theorem hrVermaCompleteness_of_addition {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hA : SpinWardAddition ℓ) :
    HRVermaCompleteness ℓ := by
  rintro Δ (⟨h0, -⟩ | ⟨-, hev, hΔ⟩) hres
  · omega
  · have hΔ' : (ℓ : ℝ) + 1 < Δ :=
      lt_of_le_of_ne hΔ fun h => hres (h ▸ casimirResonant_succ hℓ)
    obtain ⟨D, -⟩ := exists_vermaGramData_of_spinWardBlock hΔ'
      (hrWardBlockSpin_of_addition hev hA hΔ')
    exact ⟨D⟩

/-- `RadialGegenbauerPositivity ℓ` (`ℓ ≥ 1`) from the addition theorem and #107's unitarity. -/
theorem radialGegenbauerPositivity_of_addition {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hA : SpinWardAddition ℓ) :
    RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_verma (hrVermaCompleteness_of_addition hℓ hA) fun Δ hu hres => by
    rcases hu with ⟨h0, -⟩ | ⟨-, -, hΔ⟩
    · omega
    · exact vermaGramPositive_of_nonresonant hℓ hΔ hres

/-- **Headline (`Δ_ε < 73/50`, `ν < 50/77`)** with the spinning Ward/Casimir content proved: what
remains is the Casimir recursion `CasimirFormalB2Exact` (`ℓ ≥ 6`) and the spinning addition
theorem `SpinWardAddition ℓ` (even `ℓ ≥ 2`), which carries no Ward or Casimir content. -/
theorem bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_addition
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hA : ∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ → SpinWardAddition ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  VermaPoly.bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spinning_inputs hP
    (fun ℓ hℓ => by
      rintro Δ (⟨h0, -⟩ | ⟨-, hev, hΔ⟩) hres
      · omega
      · exact hrVermaCompleteness_of_addition (by omega) (hA ℓ hℓ hev) Δ
          (Or.inr ⟨hℓ, hev, hΔ⟩) hres)
    (fun _ _ h2 _ hΔ hres => vermaGramPositive_of_nonresonant (by omega) hΔ hres) S

end VermaSpin

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
