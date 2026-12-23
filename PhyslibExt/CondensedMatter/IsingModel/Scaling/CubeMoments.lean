/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalBlockMGF

/-!
# Moments of Critical Magnetizations of Translated Cubes

For a translated cube `D = a + [0, L)^d` in `ℤ^d`, `d ≥ 3`, in the critical infinite-volume free
state, with `B_L² = L^d χ_L` and `χ_L = ∑_{‖x‖_∞ ≤ L} G x`:

* `critical_cubeMagnetization_sq_le`: `⟨M_D²⟩ ≤ B_L²`;
* `critical_cubeMagnetization_mgf_le`: `⟨exp (t M_D)⟩ ≤ exp (t² B_L² / 2)` for every real `t`;
* `critical_cubeMagnetization_moment_le`: `⟨|M_D|^p⟩ ≤ 2 (√(p B_L²))^p` for every real `p > 0`,
  i.e. `‖M_D‖_p ≤ 2^{1/p} √p B_L`, uniformly in the corner `a` and the side `L ≥ 1`.

The last bound is the lattice hypothesis of Z. Qiu, *Rotational invariance of all moments of
cubic spin fields* (arXiv:2612.26587), Proposition "Unweighted cubes", eq. (unweighted):
`‖U_D‖_p ≤ C p^γ B_L` for all translated cubes `D` of side `L`, here with `γ = 1/2` and `C = 2`.
The normalisation `B_L = (L³ χ_L)^{1/2}` with `χ_L` summed over `[-L, L]³` is Qiu's.

The `p`-th moment bound is the standard sub-Gaussian-to-moment step: for `t > 0`,
`|x|^p ≤ (p / (e t))^p (e^{t x} + e^{-t x})`, evaluated at `t = √(p / B_L²)`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling

open Finset MeasureTheory
open StatMech.Lattice StatMech.Percolation StatMech.Ising StatMech.Ising.Infrared
open StatMech.Ising.Triviality StatMech.Ising.Criticality

variable {d : ℕ}

/-- The translated cube `a + [0, L)^d`. -/
def cubeAt (a : Fin d → ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  (cube d L).map (addLeftEmbedding a)

lemma mem_cubeAt {a x : Fin d → ℤ} {L : ℕ} :
    x ∈ cubeAt a L ↔ ∀ i, a i ≤ x i ∧ x i < a i + L := by
  unfold cubeAt
  simp only [Finset.mem_map, addLeftEmbedding_apply, mem_cube]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    have := hu i
    simp only [Pi.add_apply]
    constructor <;> linarith [this.1, this.2]
  · intro hx
    refine ⟨x - a, fun i => ?_, by simp⟩
    have := hx i
    simp only [Pi.sub_apply]
    constructor <;> linarith [this.1, this.2]

lemma card_cubeAt (a : Fin d → ℤ) (L : ℕ) : (cubeAt a L).card = L ^ d := by
  rw [cubeAt, card_map, card_cube]

/-- Qiu's block scale `B_L² = L^d χ_L`. -/
noncomputable def cubeScale (d L : ℕ) : ℝ := (L : ℝ) ^ d * boxSum (critG d) L

lemma cubeScale_pos (hd : 2 ≤ d) {L : ℕ} (hL : 1 ≤ L) : 0 < cubeScale d L := by
  have := critical_boxSum_pos (d := d) hd L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold cubeScale
  positivity

/-- **Second moment of a translated critical cube.** `⟨M_D²⟩_{β_c} ≤ L^d χ_L` for
`D = a + [0, L)^d`. -/
theorem critical_cubeMagnetization_sq_le (hd : 2 < d) (a : Fin d → ℤ) (L : ℕ) :
    ∫ ω, latticeMagnetization (cubeAt a L) ω ^ 2
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      cubeScale d L := by
  rw [critical_magnetization_sq_eq hd]
  have htr : ∑ x ∈ cubeAt a L, ∑ y ∈ cubeAt a L, critG d (x - y) =
      ∑ u ∈ cube d L, ∑ v ∈ cube d L, critG d (u - v) := by
    unfold cubeAt
    rw [sum_map]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_map]
    refine sum_congr rfl fun v _ => ?_
    simp only [addLeftEmbedding_apply, add_sub_add_left_eq_sub]
  rw [htr]
  exact cube_self_le (critG_nonneg (by omega)) L

/-- **Sub-Gaussian bound for a translated critical cube.** -/
theorem critical_cubeMagnetization_mgf_le (hd : 2 < d) (a : Fin d → ℤ) (L : ℕ) (t : ℝ) :
    ∫ ω, Real.exp (t * latticeMagnetization (cubeAt a L) ω)
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      Real.exp (t ^ 2 * cubeScale d L / 2) := by
  refine (freeState_mgf_le (ising_betaC_pos (by omega : 2 ≤ d)).le (cubeAt a L) t).trans ?_
  refine Real.exp_le_exp.mpr ?_
  have := critical_cubeMagnetization_sq_le hd a L
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-! ## From exponential moments to `p`-th moments -/

/-- `y ≤ (p / (e t)) e^{t y / p}` for `t, p > 0`, from `u ≤ e^{u - 1}`. -/
lemma le_mul_exp_div {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (y : ℝ) :
    y ≤ p / (Real.exp 1 * t) * Real.exp (t * y / p) := by
  have h := Real.add_one_le_exp (t * y / p - 1)
  have he : Real.exp (t * y / p - 1) = Real.exp (t * y / p) / Real.exp 1 := by
    rw [Real.exp_sub]
  rw [he, sub_add_cancel] at h
  have he1 := Real.exp_pos 1
  rw [le_div_iff₀ he1] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : t * y / p * Real.exp 1 * p = y * (Real.exp 1 * t) := by field_simp
  nlinarith [this]

/-- `|x|^p ≤ (p / (e t))^p (e^{t x} + e^{-t x})` for `t, p > 0`. -/
lemma abs_rpow_le_exp_add_exp {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (x : ℝ) :
    |x| ^ p ≤ (p / (Real.exp 1 * t)) ^ p * (Real.exp (t * x) + Real.exp (-t * x)) := by
  have hc : 0 ≤ p / (Real.exp 1 * t) := by positivity
  have h1 : |x| ^ p ≤ (p / (Real.exp 1 * t) * Real.exp (t * |x| / p)) ^ p :=
    Real.rpow_le_rpow (abs_nonneg x) (le_mul_exp_div hp ht |x|) hp.le
  rw [Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul,
    div_mul_cancel₀ _ hp.ne'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc p))
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
  · rw [hx]; linarith [Real.exp_pos (-t * x)]
  · rw [hx]
    have : t * -x = -t * x := by ring
    rw [this]; linarith [Real.exp_pos (t * x)]

/-- **`p`-th moments of a translated critical cube.** For `d ≥ 3`, every corner `a`, every side
`L ≥ 1` and every real `p > 0`, `⟨|M_D|^p⟩_{β_c} ≤ 2 (√(p L^d χ_L))^p`. Equivalently
`‖M_D‖_p ≤ 2^{1/p} √p B_L`: Qiu's eq. (unweighted) (arXiv:2612.26587) with `γ = 1/2`. -/
theorem critical_cubeMagnetization_moment_le (hd : 2 < d) (a : Fin d → ℤ) {L : ℕ}
    (hL : 1 ≤ L) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |latticeMagnetization (cubeAt a L) ω| ^ p
        ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) ≤
      2 * Real.sqrt (p * cubeScale d L) ^ p := by
  set μ := (freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d)))
  set S := cubeScale d L
  set M := latticeMagnetization (cubeAt a L)
  have hS : 0 < S := cubeScale_pos (by omega) hL
  set s := Real.sqrt (p * S)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = p * S := Real.sq_sqrt (by positivity)
  set t := p / s
  have ht : 0 < t := by positivity
  have hM := continuous_latticeMagnetization (d := d) (cubeAt a L)
  have hI1 : Integrable (fun ω => Real.exp (t * M ω)) μ :=
    freeState_integrable_of_continuous ((continuous_const.mul hM).rexp)
  have hI2 : Integrable (fun ω => Real.exp (-t * M ω)) μ :=
    freeState_integrable_of_continuous ((continuous_const.mul hM).rexp)
  set c := (p / (Real.exp 1 * t)) ^ p
  have hstep : ∫ ω, |M ω| ^ p ∂μ ≤ ∫ ω, c * (Real.exp (t * M ω) + Real.exp (-t * M ω)) ∂μ :=
    integral_mono (freeState_integrable_of_continuous ((hM.abs).rpow_const fun _ => Or.inr hp.le))
      ((hI1.add hI2).const_mul c) fun ω => abs_rpow_le_exp_add_exp hp ht (M ω)
  rw [integral_const_mul, integral_add hI1 hI2] at hstep
  have h1 := critical_cubeMagnetization_mgf_le hd a L t
  have h2 := critical_cubeMagnetization_mgf_le hd a L (-t)
  rw [neg_sq] at h2
  have htS : t ^ 2 * S / 2 = p / 2 := by
    simp only [t]; rw [div_pow, hs2]; field_simp
  rw [htS] at h1 h2
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) p
  have hc : c = s ^ p / Real.exp p := by
    simp only [c, t]
    have : p / (Real.exp 1 * (p / s)) = s / Real.exp 1 := by field_simp
    rw [this, Real.div_rpow hs.le (Real.exp_pos 1).le, Real.exp_one_rpow]
  calc ∫ ω, |M ω| ^ p ∂μ
      ≤ c * (Real.exp (p / 2) + Real.exp (p / 2)) := by
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hc0)
        exact add_le_add h1 h2
    _ = 2 * s ^ p * (Real.exp (p / 2) / Real.exp p) := by rw [hc]; ring
    _ ≤ 2 * s ^ p * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith)
    _ = 2 * s ^ p := mul_one _

end StatMech.Ising.Scaling
