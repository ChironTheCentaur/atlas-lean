/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPlane3D

/-!
# The 64-phase average (Kerr line, rung R3, algebraic part of Lemma P_K)

For `θ ∈ (Fin 4)³` put `v_θ := i^{θa} Ea + i^{θb} Eb + i^{θc} Ec`. The average
`(1/64) Σ_θ i^{−θa+θb−θc} |v_θ|² (v_θ·E0)` keeps exactly the monomials `λa λ̄b λc`, so
it equals `(Ea·Ēb)(Ec·E0) + (Ec·Ēb)(Ea·E0)` (`phase_avg`), pointwise; integrated against `q` it is
the four-linear form `IK` (`phase_avg_IK`). Checked in `phase_avg_check.py`; with two phases
(`θ ∈ {0, π}³`) the average aliases and the identity fails (plant in the gate).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- The phase `i^m`. -/
def phI (m : Fin 4) : ℂ := Complex.I ^ (m : ℕ)

lemma phI_0 : phI 0 = 1 := by simp [phI]
lemma phI_1 : phI 1 = Complex.I := by simp [phI]
lemma phI_2 : phI 2 = -1 := by simp [phI]
lemma phI_3 : phI 3 = -Complex.I := by
  rw [phI, show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_succ, Complex.I_sq]; ring

/-- `v_θ = i^{θa} Ea + i^{θb} Eb + i^{θc} Ec`. -/
def vTh (Ea Eb Ec : Fin 3 → ℂ) (θ : Fin 4 × Fin 4 × Fin 4) : Fin 3 → ℂ := fun i =>
  phI θ.1 * Ea i + phI θ.2.1 * Eb i + phI θ.2.2 * Ec i

/-- The weight `e^{−i(θa − θb + θc)} = conj(i^{θa}) i^{θb} conj(i^{θc})`. -/
def wTh (θ : Fin 4 × Fin 4 × Fin 4) : ℂ := star (phI θ.1) * phI θ.2.1 * star (phI θ.2.2)

/-- The cubic data kernel `|v|² (v·E0)`. -/
def cubK (v E0 : Fin 3 → ℂ) : ℂ := (nsq v : ℂ) * dotC v E0

/-- Scalar form: with `A_ij = Eᵢ·Ēⱼ`, `B_l = E_l·E0`, `|v|²(v·E0) = Σ λᵢλ̄ⱼλ_l A_ij B_l`. -/
lemma cubK_vTh (Ea Eb Ec E0 : Fin 3 → ℂ) (θ : Fin 4 × Fin 4 × Fin 4) :
    cubK (vTh Ea Eb Ec θ) E0 =
      (phI θ.1 * star (phI θ.1) * dotC Ea (conjV Ea) +
        phI θ.1 * star (phI θ.2.1) * dotC Ea (conjV Eb) +
        phI θ.1 * star (phI θ.2.2) * dotC Ea (conjV Ec) +
        phI θ.2.1 * star (phI θ.1) * dotC Eb (conjV Ea) +
        phI θ.2.1 * star (phI θ.2.1) * dotC Eb (conjV Eb) +
        phI θ.2.1 * star (phI θ.2.2) * dotC Eb (conjV Ec) +
        phI θ.2.2 * star (phI θ.1) * dotC Ec (conjV Ea) +
        phI θ.2.2 * star (phI θ.2.1) * dotC Ec (conjV Eb) +
        phI θ.2.2 * star (phI θ.2.2) * dotC Ec (conjV Ec)) *
      (phI θ.1 * dotC Ea E0 + phI θ.2.1 * dotC Eb E0 + phI θ.2.2 * dotC Ec E0) := by
  rw [cubK, nsq_eq_dotC]
  simp only [dotC, conjV, vTh, Fin.sum_univ_three, star_add, star_mul']
  ring

lemma sI : star Complex.I = -Complex.I := Complex.conj_I
lemma I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
lemma I6 : Complex.I ^ 6 = -1 := by
  rw [show 6 = 4 + 2 from rfl, pow_add, I4, Complex.I_sq, one_mul]

/-- **The 64-phase average** isolates `(Ea·Ēb)(Ec·E0) + (Ec·Ēb)(Ea·E0)`. -/
theorem phase_avg (Ea Eb Ec E0 : Fin 3 → ℂ) :
    (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4, wTh θ * cubK (vTh Ea Eb Ec θ) E0 =
      dotC Ea (conjV Eb) * dotC Ec E0 + dotC Ec (conjV Eb) * dotC Ea E0 := by
  simp only [cubK_vTh]
  generalize dotC Ea (conjV Ea) = Aaa; generalize dotC Ea (conjV Eb) = Aab
  generalize dotC Ea (conjV Ec) = Aac; generalize dotC Eb (conjV Ea) = Aba
  generalize dotC Eb (conjV Eb) = Abb; generalize dotC Eb (conjV Ec) = Abc
  generalize dotC Ec (conjV Ea) = Aca; generalize dotC Ec (conjV Eb) = Acb
  generalize dotC Ec (conjV Ec) = Acc; generalize dotC Ea E0 = Ba
  generalize dotC Eb E0 = Bb; generalize dotC Ec E0 = Bc
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, wTh, phI_0, phI_1, phI_2, phI_3,
    star_one, star_neg, sI]
  ring_nf
  simp only [I4, I6, Complex.I_sq]
  ring_nf


/-- **The 64-phase average, integrated**:
`(1/64) Σ_θ w_θ ∫_Q q |v_θ|²(v_θ·E0) = IK q Ea Eb Ec E0`. -/
theorem phase_avg_IK (q : R3 → ℝ) (Ea Eb Ec E0 : VF)
    (hi : ∀ θ, IntegrableOn
      (fun x => (q x : ℂ) * cubK (vTh (Ea x) (Eb x) (Ec x) θ) (E0 x)) cubeQ) :
    (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4,
        wTh θ * ∫ x in cubeQ, (q x : ℂ) * cubK (vTh (Ea x) (Eb x) (Ec x) θ) (E0 x) =
      IK q Ea Eb Ec E0 := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun θ _ => (hi θ).const_mul _, ← integral_const_mul, IK]
  congr 1
  funext x
  rw [← phase_avg (Ea x) (Eb x) (Ec x) (E0 x), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  ring

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
