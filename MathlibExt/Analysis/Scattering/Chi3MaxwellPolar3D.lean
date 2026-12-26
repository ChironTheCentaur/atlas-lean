/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPolar3D
public import MathlibExt.Analysis.Scattering.Chi3MaxwellUnique3D

/-!
# Polarization with a χ⁽³⁾ tensor (χ⁽³⁾ line, rung R3)

Theorem K's Lemmas G_K, E_K and P_K (`KerrMaxwellGreen3D`, `KerrMaxwellPolar3D`) with the
Kerr term replaced by `P(u)ᵢ = Σⱼₖₗ χᵢⱼₖₗ uⱼ ūₖ uₗ`.

* `phase_avg3`, `phase_avgT`: the 64-phase average `(1/64) Σ_θ w_θ P(v_θ)·E₀` equals
  `symTx = Σᵢⱼₖₗ χᵢⱼₖₗ E₀ᵢ (Eaⱼ Ecₗ + Ecⱼ Eaₗ) Ēbₖ` (compare `symT` in the R4 export).
* `greenT_data`, `norm_greenT_data_le_of_maxData`: Lemma G with `P`.
* `exists_sharp_sizeT`: small solutions are within `C₃ ρ³` of their datum (R1 + R2).
* `norm_polT_sub_le`: `‖P(a) − P(b)‖ ≤ 81 Λ s² ‖a − b‖` when every `|χᵢⱼₖₗ| ≤ Λ`.
* `lemmaET`: `|∫_Q (P(u) − P(v))·v₀| ≤ E₃ ρ⁵ S₀`.
* `phase_avg_IT`, `lemmaPT`: `|IT χ − IT χ′| ≤ ε² E (1 + (3m)⁵) B`, where `IT` is the integral of
  the R4 export's symbol `symT` (slot `b` conjugated) and `B` is the test datum's size.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-! ### The 64-phase average with a tensor -/

/-- `λ·X = i^{θa} Xa + i^{θb} Xb + i^{θc} Xc`. -/
def lamDot (X : Fin 3 → ℂ) (θ : Fin 4 × Fin 4 × Fin 4) : ℂ :=
  phI θ.1 * X 0 + phI θ.2.1 * X 1 + phI θ.2.2 * X 2

/-- **The scalar 64-phase average**:
`(1/64) Σ_θ w_θ (λ·X) conj(λ·Y) (λ·Z) = Xa Ȳb Zc + Xc Ȳb Za`. -/
theorem phase_avg3 (X Y Z : Fin 3 → ℂ) :
    (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4,
        wTh θ * (lamDot X θ * star (lamDot Y θ) * lamDot Z θ) =
      X 0 * star (Y 1) * Z 2 + X 2 * star (Y 1) * Z 0 := by
  simp only [lamDot, star_add, star_mul']
  generalize X 0 = x0; generalize X 1 = x1; generalize X 2 = x2
  generalize star (Y 0) = y0; generalize star (Y 1) = y1; generalize star (Y 2) = y2
  generalize Z 0 = z0; generalize Z 1 = z1; generalize Z 2 = z2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, wTh, phI_0, phI_1, phI_2, phI_3,
    star_one, star_neg, sI]
  ring_nf
  simp only [I4, I6, Complex.I_sq]
  ring_nf

/-- The symbol `Σᵢⱼₖₗ χᵢⱼₖₗ E₀ᵢ (Eaⱼ Ecₗ + Ecⱼ Eaₗ) Ēbₖ` at `x`
(compare `symT` in the R4 export). -/
def symTx (χ : Tens4) (x : R3) (Ea Eb Ec E0 : Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E0 i * (Ea j * Ec l + Ec j * Ea l) * star (Eb k)

/-- **The 64-phase average with a tensor** isolates `symTx`. -/
theorem phase_avgT (χ : Tens4) (x : R3) (Ea Eb Ec E0 : Fin 3 → ℂ) :
    (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4, wTh θ * dotC (polT χ x (vTh Ea Eb Ec θ)) E0 =
      symTx χ x Ea Eb Ec E0 := by
  have hv : ∀ θ j, vTh Ea Eb Ec θ j = lamDot ![Ea j, Eb j, Ec j] θ := fun θ j => by
    simp [vTh, lamDot]
  have e : ∀ θ, wTh θ * dotC (polT χ x (vTh Ea Eb Ec θ)) E0 =
      ∑ i, ∑ j, ∑ k, ∑ l, (χ x i j k l : ℂ) * E0 i * (wTh θ * (lamDot ![Ea j, Eb j, Ec j] θ *
        star (lamDot ![Ea k, Eb k, Ec k] θ) * lamDot ![Ea l, Eb l, Ec l] θ)) := fun θ => by
    simp only [dotC, polT, hv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := phase_avg3 ![Ea j, Eb j, Ec j] ![Ea k, Eb k, Ec k] ![Ea l, Eb l, Ec l]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  rw [← Finset.mul_sum]
  calc (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4, (χ x i j k l : ℂ) * E0 i *
        (wTh θ * (lamDot ![Ea j, Eb j, Ec j] θ * star (lamDot ![Ea k, Eb k, Ec k] θ) *
          lamDot ![Ea l, Eb l, Ec l] θ))
      = (χ x i j k l : ℂ) * E0 i * ((1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4,
          wTh θ * (lamDot ![Ea j, Eb j, Ec j] θ * star (lamDot ![Ea k, Eb k, Ec k] θ) *
            lamDot ![Ea l, Eb l, Ec l] θ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        ring
    _ = _ := by rw [h]; simp only [Matrix.vecHead, Matrix.vecTail]; simp; ring

end MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/-! ### Lemma G with a tensor -/

/-- **Lemma G, data form, with a tensor.** If `u, u′` solve the equation for `χ, χ′` with the
same tangential trace, and `∇×∇×v₀ = k²v₀` in `Q`, then
`∫_Q (P_χ(u) − P_χ′(u′))·v₀ = −Σ_faces ∫ (ν×∇×(u−u′))·v₀`. -/
theorem greenT_data {χ χ' : Tens4} {k r₀ r₀' : ℝ} {v u u' v₀ : VF}
    (h : IsSmallSolT χ k r₀ v u) (h' : IsSmallSolT χ' k r₀' v u')
    (hv₀ : ContDiffOn ℝ 2 v₀ cubeQc)
    (hH : ∀ x ∈ cubeQ, curlW (curlW v₀) x = ((k ^ 2 : ℝ) : ℂ) • v₀ x) :
    ∫ x in cubeQ, dotC (polT χ x (u x) - polT χ' x (u' x)) (v₀ x) =
      -∑ i : Fin 3,
        ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW (fun x => u x - u' x) (Fin.insertNth i π y))
              (v₀ (Fin.insertNth i π y)) i) -
          ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW (fun x => u x - u' x) (Fin.insertNth i 0 y))
              (v₀ (Fin.insertNth i 0 y)) i) := by
  set w : VF := fun x => u x - u' x
  have hw : ContDiffOn ℝ 2 w cubeQc := h.1.sub h'.1
  have g := greenK hw hv₀
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have hbulk : ∀ x ∈ cubeQ, dotC (curlW (curlW w) x) (v₀ x) - dotC (w x) (curlW (curlW v₀) x) =
      -dotC (polT χ x (u x) - polT χ' x (u' x)) (v₀ x) := by
    intro x hx
    rw [curlW_curlW_sub h.1 h'.1 (cubeQ_subset_cubeQc hx), hH x hx]
    have e1 : ∀ l, curlW (curlW u) x l =
        ((k ^ 2 : ℝ) : ℂ) * u x l - polT χ x (u x) l := fun l => by
      have := congrFun (h.2.1 x hx) l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    have e2 : ∀ l, curlW (curlW u') x l =
        ((k ^ 2 : ℝ) : ℂ) * u' x l - polT χ' x (u' x) l := fun l => by
      have := congrFun (h'.2.1 x hx) l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    simp only [dotC, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1, e2, w]
    ring
  rw [setIntegral_congr_fun hmeas hbulk, integral_neg] at g
  rw [← neg_eq_iff_eq_neg.mpr g.symm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hface : ∀ c : ℝ, c ∈ Icc 0 π → (c = 0 ∨ c = π) →
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gK w v₀ i (Fin.insertNth i c y) =
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          crossC (curlW w (Fin.insertNth i c y)) (v₀ (Fin.insertNth i c y)) i := by
    intro c hc hc'
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => gK_face i fun j hj => ?_
    have hx := insertNth_mem_cubeQc i hc hy
    have hxi : (Fin.insertNth i c y : R3) i = 0 ∨ (Fin.insertNth i c y : R3) i = π := by
      simpa using hc'
    change u _ j - u' _ j = 0
    rw [h.2.2.1 _ hx i hxi j hj, h'.2.2.1 _ hx i hxi j hj, sub_self]
  rw [hface π ⟨Real.pi_pos.le, le_rfl⟩ (Or.inr rfl), hface 0 ⟨le_rfl, Real.pi_pos.le⟩ (Or.inl rfl)]

/-- **Lemma G, bound, with a tensor.**
`|∫_Q (P_χ(u) − P_χ′(u′))·v₀| ≤ ‖ν×∇×(u−u′)‖_{L²(∂Q)} ‖ν×v₀‖_{L²(∂Q)}`. -/
theorem norm_greenT_data_le {χ χ' : Tens4} {k r₀ r₀' : ℝ} {v u u' v₀ : VF}
    (h : IsSmallSolT χ k r₀ v u) (h' : IsSmallSolT χ' k r₀' v u')
    (hv₀ : ContDiffOn ℝ 2 v₀ cubeQc)
    (hH : ∀ x ∈ cubeQ, curlW (curlW v₀) x = ((k ^ 2 : ℝ) : ℂ) • v₀ x) :
    ‖∫ x in cubeQ, dotC (polT χ x (u x) - polT χ' x (u' x)) (v₀ x)‖ ≤
      √(tanCurlSq (fun x => u x - u' x)) * √(tanSqV v₀) := by
  rw [greenT_data h h' hv₀ hH, norm_neg]
  set w : VF := fun x => u x - u' x
  have hcw : ContinuousOn (curlW w) cubeQc := (differentiableOn_curlW (h.1.sub h'.1)).continuousOn
  have hcv : ContinuousOn v₀ cubeQc := hv₀.continuousOn
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  refine le_sqrt_mul_sqrt_of_forall (tanCurlSq_nonneg w) (tanSqV_nonneg v₀) fun t ht => ?_
  have hf := fun i c (hc : c ∈ Icc 0 π) =>
    two_norm_integral_face_le (continuousOn_face hcw i hc) (continuousOn_face hcv i hc) i ht
  calc 2 * ‖∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i π y)) (v₀ (Fin.insertNth i π y)) i) -
          ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i 0 y)) (v₀ (Fin.insertNth i 0 y)) i)‖
      ≤ ∑ i : Fin 3, (2 * ‖∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i π y)) (v₀ (Fin.insertNth i π y)) i‖ +
          2 * ‖∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i 0 y)) (v₀ (Fin.insertNth i 0 y)) i‖) := by
        have := (norm_sum_le Finset.univ _).trans
          (Finset.sum_le_sum fun (i : Fin 3) _ => norm_sub_le
            (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              crossC (curlW w (Fin.insertNth i π y)) (v₀ (Fin.insertNth i π y)) i)
            (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              crossC (curlW w (Fin.insertNth i 0 y)) (v₀ (Fin.insertNth i 0 y)) i))
        rw [mul_add_sum_two]
        linarith
    _ ≤ ∑ i : Fin 3, ((t * (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖curlW w (Fin.insertNth i π y) j‖ ^ 2) +
            (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖v₀ (Fin.insertNth i π y) j‖ ^ 2) / t) +
          (t * (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖curlW w (Fin.insertNth i 0 y) j‖ ^ 2) +
            (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖v₀ (Fin.insertNth i 0 y) j‖ ^ 2) / t)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hf i π hπ) (hf i 0 h0)
    _ = t * tanCurlSq w + tanSqV v₀ / t := by
        simp only [tanCurlSq, tanSqV, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Data fields `v₀ ∈ 𝓗` are admissible test fields in Lemma G with a tensor. -/
theorem norm_greenT_data_le_of_maxData {χ χ' : Tens4} {k r₀ r₀' : ℝ} {v u u' v₀ : VF}
    (h : IsSmallSolT χ k r₀ v u) (h' : IsSmallSolT χ' k r₀' v u') (hv₀ : IsMaxData k v₀) :
    ‖∫ x in cubeQ, dotC (polT χ x (u x) - polT χ' x (u' x)) (v₀ x)‖ ≤
      √(tanCurlSq (fun x => u x - u' x)) * √(tanSqV v₀) :=
  norm_greenT_data_le h h' (hv₀.1.contDiffOn.of_le (by norm_num)) fun x hx => by
    rw [curlW_curlW_eq v₀ hx, hv₀.2 x]

/-! ### Sharp size -/

/-- On `Q`, a small solution is within `r₀` of its datum. -/
theorem norm_sub_le_of_isSmallSolT {χ : Tens4} {k r₀ : ℝ} {v u : VF} (hv : IsMaxData k v)
    (hu : IsSmallSolT χ k r₀ v u) {x : R3} (hx : x ∈ cubeQ) : ‖u x - v x‖ ≤ r₀ := by
  have hvC : ContinuousOn v cubeQc := hv.1.continuous.continuousOn
  refine (norm_le_sum_norm _).trans ?_
  exact sum_norm_le_of_w2PNormLe (w := fun x => u x - v x) (hu.1.continuousOn.sub hvC)
    (fun x hx i hi j hj => by simp [hu.2.2.1 x hx i hi j hj]) hu.2.2.2 hx

lemma isSmallSolT_mono {χ : Tens4} {k r₀ r₀' : ℝ} {v u : VF} (hu : IsSmallSolT χ k r₀ v u)
    (hr : r₀ ≤ r₀') : IsSmallSolT χ k r₀' v u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, w2PNormLe_mono hu.2.2.2 hr⟩

/-- **Sharp size, with a tensor.** Below a radius `r₁`, every small solution for a datum with
`‖v‖_{C⁴(Q̄)} ≤ ρ` is within `C₃ ρ³` of `v` on `Q`. -/
theorem exists_sharp_sizeT {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ C₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 ≤ C₃ ∧ ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u : VF, IsSmallSolT χ k r₀ v u → ∀ x ∈ cubeQ, ‖u x - v x‖ ≤ C₃ * ρ ^ 3 := by
  obtain ⟨r₁u, hr₁u, hU⟩ := isSmallSolC_unique ha ha2 M hk hk2
  obtain ⟨Cd, hCd0, hC⟩ := exists_isSmallSolC_C4_radius ha ha2 M hk hk2
  set L := ck k * (16 * CW * |M|) with hLdef
  have hL : 0 ≤ L := by have := CW_nonneg; have := ck_pos k; positivity
  set cχ := chiSizeK a
  have hχ0 : 0 ≤ cχ := wSize2_nonneg _
  set C₃ := 48 * L * Cd ^ 3 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set A := 16 * (L * cχ + 1) * (Cd + 1) with hA
  have hA1 : 1 ≤ A := by
    have : 1 ≤ (L * cχ + 1) * (Cd + 1) := one_le_mul_of_one_le_of_one_le
      (by have := mul_nonneg hL hχ0; linarith) (by linarith)
    linarith
  set r₁ := min (min 1 r₁u) (min (1 / A) (r₁u / (C₃ + 1)))
  have h1 : r₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r₁ ≤ r₁u := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r₁ ≤ 1 / A := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : r₁ ≤ r₁u / (C₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hr₁ : 0 < r₁ := by
    have : 0 < A := by linarith
    positivity
  refine ⟨r₁, C₃, hr₁, h1, hC₃0, fun ρ r₀ hρ hr hρ₁ hr₀₁ χ hχ v hv hvρ u hu x hx => ?_⟩
  have hsm : L * cχ * (Cd * ρ) ^ 2 ≤ 1 / 192 := by
    have hA0 : 0 < A := by linarith
    have hb : (Cd + 1) * ρ * (16 * (L * cχ + 1)) ≤ 1 := by
      have : ρ * A ≤ 1 := by
        calc ρ * A ≤ 1 / A * A := by gcongr; exact hρ₁.trans h3
          _ = 1 := by field_simp
      calc (Cd + 1) * ρ * (16 * (L * cχ + 1)) = ρ * A := by rw [hA]; ring
        _ ≤ 1 := this
    have hc : Cd * ρ ≤ (Cd + 1) * ρ := by nlinarith
    have hd : 0 ≤ Cd * ρ := by positivity
    have he : (Cd * ρ * (16 * (L * cχ + 1))) ^ 2 ≤ 1 := by
      have : Cd * ρ * (16 * (L * cχ + 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 16 * (L * cχ + 1))
        linarith
      have h0 : 0 ≤ Cd * ρ * (16 * (L * cχ + 1)) := by positivity
      nlinarith
    have hLc : 0 ≤ L * cχ := mul_nonneg hL hχ0
    have : L * cχ * (Cd * ρ) ^ 2 * (256 * (L * cχ + 1) ^ 2) ≤ (L * cχ + 1) ^ 2 * 1 := by
      have e : L * cχ * (Cd * ρ) ^ 2 * (256 * (L * cχ + 1) ^ 2) =
          L * cχ * (Cd * ρ * (16 * (L * cχ + 1))) ^ 2 := by ring
      rw [e]
      calc L * cχ * (Cd * ρ * (16 * (L * cχ + 1))) ^ 2 ≤ L * cχ * 1 := by gcongr
        _ ≤ (L * cχ + 1) ^ 2 * 1 := by nlinarith
    have hpos : 0 < 256 * (L * cχ + 1) ^ 2 := by positivity
    have := (le_div_iff₀ hpos).2 this
    calc L * cχ * (Cd * ρ) ^ 2 ≤ (L * cχ + 1) ^ 2 * 1 / (256 * (L * cχ + 1) ^ 2) := this
      _ = 1 / 256 := by field_simp
      _ ≤ 1 / 192 := by norm_num
  obtain ⟨u₀, hu₀⟩ := hC ρ hρ hsm χ hχ v hv hvρ
  have hsize : 48 * ck k * (16 * CW * |M|) * (Cd * ρ) ^ 3 = C₃ * ρ ^ 3 := by
    rw [hC₃, hLdef]; ring
  rw [hsize] at hu₀
  have hρ1 : ρ ≤ 1 := hρ₁.trans h1
  have hρ3 : ρ ^ 3 ≤ ρ := by nlinarith [pow_le_one₀ hρ hρ1 (n := 2)]
  have hR : C₃ * ρ ^ 3 ≤ r₁u := by
    calc C₃ * ρ ^ 3 ≤ (C₃ + 1) * ρ := by nlinarith
      _ ≤ (C₃ + 1) * (r₁u / (C₃ + 1)) := by gcongr; exact hρ₁.trans h4
      _ = r₁u := by field_simp
  set R := max r₀ (C₃ * ρ ^ 3)
  have hRle : R ≤ r₁u := max_le (hr₀₁.trans h2) hR
  have heq := hU ρ R hρ (le_max_of_le_left hr) (hρ₁.trans h2) hRle χ hχ v hv hvρ u u₀
    (isSmallSolT_mono hu (le_max_left _ _)) (isSmallSolT_mono hu₀ (le_max_right _ _))
  rw [heq (cubeQ_subset_cubeQc hx)]
  exact norm_sub_le_of_isSmallSolT hv hu₀ hx

/-! ### Lemma E with a tensor -/

/-- `‖aⱼ āₖ aₗ − bⱼ b̄ₖ bₗ‖ ≤ 3 s² ‖a − b‖`. -/
lemma norm_tri_sub_le (a b : Fin 3 → ℂ) {s : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (j k l : Fin 3) :
    ‖a j * conj (a k) * a l - b j * conj (b k) * b l‖ ≤ 3 * s ^ 2 * ‖a - b‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  have hd : ∀ m, ‖a m - b m‖ ≤ ‖a - b‖ := fun m => by simpa using norm_le_pi_norm (a - b) m
  have hA : ∀ m, ‖a m‖ ≤ s := fun m => (norm_le_pi_norm a m).trans ha
  have hB : ∀ m, ‖b m‖ ≤ s := fun m => (norm_le_pi_norm b m).trans hb
  have e : a j * conj (a k) * a l - b j * conj (b k) * b l =
      (a j - b j) * conj (a k) * a l + b j * conj (a k - b k) * a l +
        b j * conj (b k) * (a l - b l) := by
    rw [map_sub]; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  have := norm_nonneg (a - b)
  calc ‖a j - b j‖ * ‖a k‖ * ‖a l‖ + ‖b j‖ * ‖a k - b k‖ * ‖a l‖ + ‖b j‖ * ‖b k‖ * ‖a l - b l‖
      ≤ ‖a - b‖ * s * s + s * ‖a - b‖ * s + s * s * ‖a - b‖ := by
        gcongr <;> first | exact hd _ | exact hA _ | exact hB _
    _ = 3 * s ^ 2 * ‖a - b‖ := by ring

/-- **Lipschitz bound for `P`**: if every `|χᵢⱼₖₗ(x)| ≤ Λ`, then
`‖P(a) − P(b)‖ ≤ 81 Λ s² ‖a − b‖` in the sup norm of `ℂ³`. -/
lemma norm_polT_sub_le (χ : Tens4) (x : R3) {Λ : ℝ} (hχ : ∀ i j k l, |χ x i j k l| ≤ Λ)
    (a b : Fin 3 → ℂ) {s : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) :
    ‖polT χ x a - polT χ x b‖ ≤ 81 * Λ * s ^ 2 * ‖a - b‖ := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hχ 0 0 0 0)
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e : (polT χ x a - polT χ x b) i = ∑ j, ∑ k, ∑ l,
      (χ x i j k l : ℂ) * (a j * conj (a k) * a l - b j * conj (b k) * b l) := by
    simp only [Pi.sub_apply, polT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  have ht : ∀ j k l, ‖(χ x i j k l : ℂ) * (a j * conj (a k) * a l - b j * conj (b k) * b l)‖ ≤
      Λ * (3 * s ^ 2 * ‖a - b‖) := fun j k l => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hχ i j k l) (norm_tri_sub_le a b ha hb j k l) (norm_nonneg _) hΛ
  calc ‖∑ j, ∑ k, ∑ l,
        (χ x i j k l : ℂ) * (a j * conj (a k) * a l - b j * conj (b k) * b l)‖
      ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, ∑ _l : Fin 3, Λ * (3 * s ^ 2 * ‖a - b‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ht j k l)
    _ = 81 * Λ * s ^ 2 * ‖a - b‖ := by simp; ring

/-- **Lemma E with a tensor (third-order expansion).** Below a radius `r₁`, for `χ ∈ 𝒯(a, M)`,
a datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ`, a small solution `u` and any `v₀` with `|v₀| ≤ S₀` on `Q`,
`|∫_Q (P(u) − P(v))·v₀| ≤ E₃ ρ⁵ S₀`. -/
theorem lemmaET {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ E₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 ≤ E₃ ∧ ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u : VF, IsSmallSolT χ k r₀ v u → ∀ (v₀ : VF) (S₀ : ℝ), (∀ x ∈ cubeQ, ‖v₀ x‖ ≤ S₀) →
          ‖∫ x in cubeQ, dotC (polT χ x (u x) - polT χ x (v x)) (v₀ x)‖ ≤
            E₃ * ρ ^ 5 * S₀ := by
  obtain ⟨r₁, C₃, hr₁, hr₁1, hC₃, hS⟩ := exists_sharp_sizeT ha ha2 M hk hk2
  set Λ := 16 * CW * |M|
  have hΛ : 0 ≤ Λ := by have := CW_nonneg; positivity
  set V := volume.real cubeQ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨r₁, 243 * Λ * (1 + C₃) ^ 2 * C₃ * V, hr₁, hr₁1,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) (sq_nonneg _)) hC₃) hV,
    fun ρ r₀ hρ hr hρ₁ hr₀₁ χ hχ v hv hvρ u hu v₀ S₀ hv₀ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ₁.trans hr₁1
  have hpt : ∀ x ∈ cubeQ, ‖dotC (polT χ x (u x) - polT χ x (v x)) (v₀ x)‖ ≤
      243 * Λ * (1 + C₃) ^ 2 * C₃ * ρ ^ 5 * S₀ := by
    intro x hx
    have hS0 : 0 ≤ S₀ := (norm_nonneg _).trans (hv₀ x hx)
    have hw := hS ρ r₀ hρ hr hρ₁ hr₀₁ χ hχ v hv hvρ u hu x hx
    have hvx : ‖v x‖ ≤ ρ := by
      have := hvρ x (cubeQ_subset_cubeQc hx) 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have hρ3 : C₃ * ρ ^ 3 ≤ C₃ * ρ := by
      gcongr; nlinarith [pow_le_one₀ hρ hρ1 (n := 2)]
    have hux : ‖u x‖ ≤ (1 + C₃) * ρ := by
      have : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
        simpa using norm_add_le (v x) (u x - v x)
      nlinarith
    have hvx' : ‖v x‖ ≤ (1 + C₃) * ρ := by nlinarith
    have hc := norm_polT_sub_le χ x (fun i j k l => abs_le_of_kClass ha (hχ.2 i j k l) x)
      (u x) (v x) hux hvx'
    refine (norm_dotC_le _ _).trans ?_
    calc 3 * ‖polT χ x (u x) - polT χ x (v x)‖ * ‖v₀ x‖
        ≤ 3 * (81 * Λ * ((1 + C₃) * ρ) ^ 2 * (C₃ * ρ ^ 3)) * S₀ := by
          gcongr
          · exact hc.trans (by gcongr)
          · exact hv₀ x hx
      _ = 243 * Λ * (1 + C₃) ^ 2 * C₃ * ρ ^ 5 * S₀ := by ring
  refine (norm_setIntegral_le_of_norm_le_const volume_cubeQ_lt_top hpt).trans (le_of_eq ?_)
  ring

/-! ### Lemma P with a tensor -/

/-- The tensor four-linear form `∫_Q Σᵢⱼₖₗ χᵢⱼₖₗ E₀ᵢ (Eaⱼ Ecₗ + Ecⱼ Eaₗ) Ēbₖ`. -/
def IT (χ : Tens4) (Ea Eb Ec E0 : VF) : ℂ :=
  ∫ x in cubeQ, symTx χ x (Ea x) (Eb x) (Ec x) (E0 x)

/-- **The 64-phase average, integrated, with a tensor**:
`(1/64) Σ_θ w_θ ∫_Q P(v_θ)·E0 = IT χ Ea Eb Ec E0`. -/
theorem phase_avg_IT (χ : Tens4) (Ea Eb Ec E0 : VF)
    (hi : ∀ θ, IntegrableOn
      (fun x => dotC (polT χ x (vTh (Ea x) (Eb x) (Ec x) θ)) (E0 x)) cubeQ) :
    (1 / 64 : ℂ) * ∑ θ : Fin 4 × Fin 4 × Fin 4,
        wTh θ * ∫ x in cubeQ, dotC (polT χ x (vTh (Ea x) (Eb x) (Ec x) θ)) (E0 x) =
      IT χ Ea Eb Ec E0 := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun θ _ => (hi θ).const_mul _, ← integral_const_mul, IT]
  congr 1
  funext x
  rw [← phase_avgT χ x (Ea x) (Eb x) (Ec x) (E0 x)]

/-- `P(εw) = ε³ P(w)` for real `ε`. -/
lemma polT_smul (χ : Tens4) (x : R3) (ε : ℝ) (w : Fin 3 → ℂ) :
    polT χ x ((ε : ℂ) • w) = ((ε : ℂ) ^ 3) • polT χ x w := by
  funext i
  simp only [polT, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

lemma dotC_smul_left (c : ℂ) (a b : Fin 3 → ℂ) : dotC (c • a) b = c * dotC a b := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma continuousOn_polT {χ : Tens4} (hχ : ∀ i j k l, Continuous fun x => χ x i j k l)
    {f : VF} {s : Set R3} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => polT χ x (f x)) s := by
  have hfj : ∀ j, ContinuousOn (fun x => f x j) s := fun j =>
    (continuous_apply j).comp_continuousOn hf
  refine continuousOn_pi.2 fun i => ?_
  simp only [polT]
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
    continuousOn_finsetSum _ fun l _ => ?_
  exact (((Complex.continuous_ofReal.comp (hχ i j k l)).continuousOn.mul (hfj j)).mul
    (Complex.continuous_conj.comp_continuousOn (hfj k))).mul (hfj l)

lemma integrableOn_polT {χ : Tens4} (hχ : ∀ i j k l, Continuous fun x => χ x i j k l)
    {f g : VF} (hf : ContinuousOn f cubeQc) (hg : ContinuousOn g cubeQc) :
    IntegrableOn (fun x => dotC (polT χ x (f x)) (g x)) cubeQ :=
  ((continuous_dotC.comp_continuousOn ((continuousOn_polT hχ hf).prodMk hg)).integrableOn_compact
    isCompact_cubeQc).mono_set cubeQ_subset_cubeQc

lemma continuous_of_tClass {a M : ℝ} {χ : Tens4} (hχ : TClass a M χ) (i j k l : Fin 3) :
    Continuous fun x => χ x i j k l :=
  (hχ.2 i j k l).1.continuous

/-- **Lemma P with a tensor** (Kerr's `lemmaPK` with `IK` replaced by `IT`). With R0's data
hypothesis `TDataClose` at level `δ = ε⁵`, data `Ea, Eb, Ec` of `C⁴` size `m` and a test datum
`E0` of `C⁴` size `B` (any size, independent of `m`),
`|IT χ − IT χ′| ≤ ε² E (1 + (3m)⁵) B`. -/
theorem lemmaPT {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χ' : Tens4, TClass a M χ → TClass a M χ' →
      ∀ δ : ℝ, 0 < δ → TDataClose k ρ₀ r₀ δ χ χ' →
      ∀ ε : ℝ, 0 < ε → ε ^ 5 = δ →
      ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec → IsMaxData k E0 →
      ∀ m B : ℝ, C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
      3 * ε * m ≤ ρ₀ → 3 * ε * m ≤ ρ₁ →
      ‖IT χ Ea Eb Ec E0 - IT χ' Ea Eb Ec E0‖ ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * B := by
  obtain ⟨r₁, E₃, hr₁, hr₁1, hE₃, hEK⟩ := lemmaET ha ha2 M hk hk2
  have hfA := faceA_nonneg
  refine ⟨r₁, hr₁, r₁, hr₁, √(12 * faceA) + 2 * E₃, by positivity, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀₁ hr₀₁ χ χ' hχ hχ' δ hδ hD ε hε hεδ Ea Eb Ec E0 hEa hEb hEc hE0 m B
    hma hmb hmc hB h3 h3'
  have hm0 : 0 ≤ m := nonneg_of_c4LeV hma
  have hB0 : 0 ≤ B := nonneg_of_c4LeV hB
  have hE0B : ∀ x ∈ cubeQc, ‖E0 x‖ ≤ B := fun x hx => norm_le_of_c4LeV hB hx
  have hE0c : ContinuousOn E0 cubeQc := hE0.1.continuous.continuousOn
  set ρ := 3 * ε * m with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set J : Tens4 → (Fin 4 × Fin 4 × Fin 4) → ℂ := fun p θ =>
    ∫ x in cubeQ, dotC (polT p x (vTh (Ea x) (Eb x) (Ec x) θ)) (E0 x) with hJdef
  have hint : ∀ p : Tens4, (∀ i j k l, Continuous fun x => p x i j k l) → ∀ θ, IntegrableOn
      (fun x => dotC (polT p x (vTh (Ea x) (Eb x) (Ec x) θ)) (E0 x)) cubeQ := fun p hp θ =>
    integrableOn_polT hp
      (continuous_vTh hEa.1.continuous hEb.1.continuous hEc.1.continuous θ).continuousOn hE0c
  have hqc := continuous_of_tClass hχ
  have hqc' := continuous_of_tClass hχ'
  have hsq : √(tanSqV E0) ≤ B * √(12 * faceA) := by
    calc √(tanSqV E0) ≤ √(12 * (B ^ 2 * faceA)) := Real.sqrt_le_sqrt (tanSqV_le hE0B)
      _ = B * √(12 * faceA) := by
          rw [show 12 * (B ^ 2 * faceA) = B ^ 2 * (12 * faceA) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]
  have hθ : ∀ θ, ‖J χ θ - J χ' θ‖ ≤
      ε ^ 2 * (√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B := by
    intro θ
    set W := dTh ε Ea Eb Ec θ
    have hW : IsMaxData k W := isMaxData_dTh hEa hEb hEc θ
    have hWc : C4LeV W ρ := c4LeV_dTh hε.le hEa hEb hEc hma hmb hmc θ
    obtain ⟨u, u', hu, hu', hδ2⟩ := hD W hW (c4LeV_mono hWc h3)
    have hWo : ContinuousOn W cubeQc := hW.1.continuous.continuousOn
    have huo : ContinuousOn u cubeQc := hu.1.continuousOn
    have huo' : ContinuousOn u' cubeQc := hu'.1.continuousOn
    set T : Tens4 → VF → ℂ := fun p f =>
      ∫ x in cubeQ, dotC (polT p x (f x)) (E0 x) with hTdef
    have hTsub : ∀ p p' : Tens4, (∀ i j k l, Continuous fun x => p x i j k l) →
        (∀ i j k l, Continuous fun x => p' x i j k l) → ∀ f f' : VF,
        ContinuousOn f cubeQc → ContinuousOn f' cubeQc →
        ∫ x in cubeQ, dotC (polT p x (f x) - polT p' x (f' x)) (E0 x) = T p f - T p' f' := by
      intro p p' hp hp' f f' hf hf'
      simp only [hTdef, dotC_sub_left]
      exact integral_sub (integrableOn_polT hp hf hE0c) (integrableOn_polT hp' hf' hE0c)
    have hJ : ∀ p : Tens4, (ε : ℂ) ^ 3 * J p θ = T p W := by
      intro p
      simp only [hJdef, hTdef, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [W, dTh_apply, polT_smul, dotC_smul_left]
    have hA : ‖T χ u - T χ' u'‖ ≤ δ * √(tanSqV E0) := by
      rw [← hTsub χ χ' hqc hqc' u u' huo huo']
      refine (norm_greenT_data_le_of_maxData hu hu' hE0).trans ?_
      gcongr
      calc √(tanCurlSq fun x => u x - u' x) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt hδ2
        _ = δ := Real.sqrt_sq hδ.le
    have hE0Q : ∀ x ∈ cubeQ, ‖E0 x‖ ≤ B := fun x hx => hE0B x (cubeQ_subset_cubeQc hx)
    have hBq : ‖T χ u - T χ W‖ ≤ E₃ * ρ ^ 5 * B := by
      rw [← hTsub χ χ hqc hqc u W huo hWo]
      exact hEK ρ r₀ hρ0 hr₀.le h3' hr₀₁ χ hχ W hW hWc u hu E0 B hE0Q
    have hBq' : ‖T χ' u' - T χ' W‖ ≤ E₃ * ρ ^ 5 * B := by
      rw [← hTsub χ' χ' hqc' hqc' u' W huo' hWo]
      exact hEK ρ r₀ hρ0 hr₀.le h3' hr₀₁ χ' hχ' W hW hWc u' hu' E0 B hE0Q
    have hkey : (ε : ℂ) ^ 3 * (J χ θ - J χ' θ) =
        (T χ u - T χ' u') - (T χ u - T χ W) + (T χ' u' - T χ' W) := by
      rw [mul_sub, hJ, hJ]; ring
    have hn : ε ^ 3 * ‖J χ θ - J χ' θ‖ ≤ δ * √(tanSqV E0) + 2 * (E₃ * ρ ^ 5 * B) := by
      have := congrArg norm hkey
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le] at this
      rw [this]
      have h1 := norm_add_le (T χ u - T χ' u' - (T χ u - T χ W)) (T χ' u' - T χ' W)
      have h2 := norm_sub_le (T χ u - T χ' u') (T χ u - T χ W)
      linarith
    have hε3 : 0 < ε ^ 3 := by positivity
    have hX : 0 ≤ (3 * m) ^ 5 := by positivity
    have hS0 : 0 ≤ √(12 * faceA) := Real.sqrt_nonneg _
    rw [← hεδ] at hn
    have hρ5 : ρ ^ 5 = ε ^ 5 * (3 * m) ^ 5 := by rw [hρdef]; ring
    rw [hρ5] at hn
    have h2 : ε ^ 3 * ‖J χ θ - J χ' θ‖ ≤
        ε ^ 3 * (ε ^ 2 * ((√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B)) := by
      refine hn.trans ?_
      have : ε ^ 5 * √(tanSqV E0) ≤ ε ^ 5 * (B * √(12 * faceA)) := by gcongr
      have e : ε ^ 3 * (ε ^ 2 * ((√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B)) =
          ε ^ 5 * (B * √(12 * faceA)) + 2 * (E₃ * (ε ^ 5 * (3 * m) ^ 5) * B) +
            ε ^ 5 * B * (√(12 * faceA) * (3 * m) ^ 5 + 2 * E₃) := by ring
      rw [e]
      have : 0 ≤ ε ^ 5 * B * (√(12 * faceA) * (3 * m) ^ 5 + 2 * E₃) := by positivity
      linarith
    have := le_of_mul_le_mul_left h2 hε3
    linarith
  rw [← phase_avg_IT χ Ea Eb Ec E0 (hint χ hqc), ← phase_avg_IT χ' Ea Eb Ec E0 (hint χ' hqc'),
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  simp only [norm_mul, norm_wTh, one_mul]
  calc ‖(1 / 64 : ℂ)‖ * ∑ θ : Fin 4 × Fin 4 × Fin 4, ‖J χ θ - J χ' θ‖
      ≤ ‖(1 / 64 : ℂ)‖ * ∑ _θ : Fin 4 × Fin 4 × Fin 4,
          ε ^ 2 * (√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B := by
        gcongr with θ; exact hθ θ
    _ = ε ^ 2 * (√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B := by
        have h64 : ‖(1 / 64 : ℂ)‖ = 1 / 64 := by simp
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, h64]
        push_cast; ring

end MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D
